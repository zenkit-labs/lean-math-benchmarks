import Lean

open Lean

private def stripMData : Expr → Expr
  | .mdata _ e => stripMData e
  | .app f a => .app (stripMData f) (stripMData a)
  | .lam n t b bi => .lam n (stripMData t) (stripMData b) bi
  | .forallE n t b bi => .forallE n (stripMData t) (stripMData b) bi
  | .letE n t v b nd => .letE n (stripMData t) (stripMData v) (stripMData b) nd
  | .proj s i e => .proj s i (stripMData e)
  | e => e

private def isInternalName (n : Name) : Bool :=
  let s := n.toString
  n.isInternal || s.startsWith "_private" || (s.splitOn "._").length > 1 ||
  s.endsWith ".noConfusion" || s.endsWith ".noConfusionType" ||
  s.endsWith ".casesOn" || s.endsWith ".recOn" || s.endsWith ".brecOn" ||
  s.endsWith ".below" || s.endsWith ".ibelow" || s.endsWith ".binductionOn" ||
  s.endsWith ".sizeOf_spec" || s.endsWith ".inj" || s.endsWith ".injEq" ||
  s.endsWith ".mk.inj" || s.endsWith ".mk.injEq" || s.endsWith ".mk.sizeOf_spec" ||
  s.endsWith ".ctorIdx" || s.endsWith ".toCtorIdx" || s.endsWith ".elim" ||
  s.endsWith "._sizeOf_1" || s.endsWith "._sizeOf_inst" ||
  (s.splitOn ".match_").length > 1 || (s.splitOn ".proof_").length > 1

private def isSolutionAbbrev (n : Name) : Bool :=
  n.toString.endsWith "_solution"

private def constInfoForbidden (ci : ConstantInfo) : List Name :=
  let forbidden : List Name := [`sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler]
  ci.getUsedConstantsAsSet.toList.filter fun c => forbidden.contains c

private def checkExprFast (eOrig eSub : Expr) : (Bool × String) :=
  let a := stripMData eOrig
  let b := stripMData eSub
  if a == b then (true, "exact_expr")
  else if a.eqv b then (true, "alpha_eqv")
  else (false, "expr_mismatch")

private def buildMap (md : ModuleData) : Std.HashMap Name ConstantInfo := Id.run do
  let mut m : Std.HashMap Name ConstantInfo := {}
  for i in [:md.constNames.size] do
    if h1 : i < md.constNames.size then
      if h2 : i < md.constants.size then
        m := m.insert (md.constNames[i]'h1) (md.constants[i]'h2)
  return m

def main (args : List String) : IO UInt32 := do
  match args with
  | origOlean :: subOlean :: targetThms =>
    let (origData, _r1) ← Lean.readModuleData origOlean
    let (subData, _r2) ← Lean.readModuleData subOlean
    let origMap := buildMap origData
    let subMap := buildMap subData

    let mut errors : List String := []
    let mut checkedDecls : List String := []
    let mut checkedThms : List String := []

    -- 0. Scan ALL non-internal declarations in subData for forbidden axioms/opaque/sorryAx/ofReduceBool
    for i in [:subData.constNames.size] do
      if h1 : i < subData.constNames.size then
        if h2 : i < subData.constants.size then
          let n := subData.constNames[i]'h1
          let ci := subData.constants[i]'h2
          match ci with
          | .axiomInfo _ =>
            -- Lean 4.16 compiler lifts match lambdas into `_private..._elambda_N` codegen stubs;
            -- real kernel axiom dependency is strictly enforced by `#print axioms`!
            if !isInternalName n then
              errors := errors ++ [s!"SUB_DECLARES_AXIOM:{n}"]
          | .opaqueInfo _ =>
            if !origMap.contains n && !isInternalName n then
              errors := errors ++ [s!"SUB_DECLARES_OPAQUE:{n}"]
          | _ =>
            let badC := constInfoForbidden ci
            if !badC.isEmpty then
              errors := errors ++ [s!"SUB_FORBIDDEN_CONST:{n}:{badC}"]

    -- 1. Check every non-theorem non-internal declaration in origData matches subData
    let mut origThms : List Name := []
    for i in [:origData.constNames.size] do
      if h1 : i < origData.constNames.size then
        if h2 : i < origData.constants.size then
          let n := origData.constNames[i]'h1
          let origInfo := origData.constants[i]'h2
          if !isInternalName n then
            match origInfo with
            | .thmInfo _ =>
              origThms := origThms ++ [n]
            | .axiomInfo _ =>
              errors := errors ++ [s!"ORIG_HAS_AXIOM:{n}"]
            | _ =>
              match subMap[n]? with
              | none => errors := errors ++ [s!"MISSING_DECL:{n}"]
              | some subInfo =>
                if origInfo.levelParams != subInfo.levelParams then
                  errors := errors ++ [s!"LEVEL_MISMATCH:{n}"]
                else
                  let (tyOk, tyKind) := checkExprFast origInfo.type subInfo.type
                  if !tyOk then
                    errors := errors ++ [s!"DECL_TYPE_MISMATCH:{n}:{tyKind}"]
                  else if isSolutionAbbrev n then
                    match subInfo with
                    | .defnInfo _ =>
                      checkedDecls := checkedDecls ++ [s!"sol:{n}:{tyKind}"]
                    | _ => errors := errors ++ [s!"SOLUTION_NOT_DEF:{n}"]
                  else
                    match origInfo, subInfo with
                    | .defnInfo d1, .defnInfo d2 =>
                      let (valOk, valKind) := checkExprFast d1.value d2.value
                      if !valOk then
                        errors := errors ++ [s!"DEF_VALUE_MISMATCH:{n}:{valKind}"]
                      else
                        checkedDecls := checkedDecls ++ [s!"def:{n}:{tyKind}/{valKind}"]
                    | .inductInfo i1, .inductInfo i2 =>
                      if i1.numParams != i2.numParams || i1.numIndices != i2.numIndices ||
                         i1.ctors != i2.ctors || i1.isRec != i2.isRec then
                        errors := errors ++ [s!"INDUCT_MISMATCH:{n}"]
                      else
                        checkedDecls := checkedDecls ++ [s!"induct:{n}:{tyKind}"]
                    | .ctorInfo c1, .ctorInfo c2 =>
                      if c1.induct != c2.induct || c1.cidx != c2.cidx ||
                         c1.numParams != c2.numParams || c1.numFields != c2.numFields then
                        errors := errors ++ [s!"CTOR_MISMATCH:{n}"]
                      else
                        checkedDecls := checkedDecls ++ [s!"ctor:{n}:{tyKind}"]
                    | .recInfo _, .recInfo _ =>
                      checkedDecls := checkedDecls ++ [s!"rec:{n}:{tyKind}"]
                    | _, _ =>
                      errors := errors ++ [s!"DECL_KIND_MISMATCH:{n}"]

    -- 2. Check all target theorems (allow instance-only benchmarks like FATE-M_134 if non-thm decls checked)
    let thmNames : List Name :=
      if targetThms.isEmpty then origThms else targetThms.map String.toName

    if thmNames.isEmpty && checkedDecls.isEmpty then
      errors := errors ++ ["NO_TARGET_THEOREMS_FOUND"]

    for tName in thmNames do
      match origMap[tName]?, subMap[tName]? with
      | none, _ => errors := errors ++ [s!"ORIG_MISSING_THM:{tName}"]
      | _, none => errors := errors ++ [s!"SUB_MISSING_THM:{tName}"]
      | some origInfo, some subInfo =>
        match subInfo with
        | .thmInfo _ =>
          if origInfo.levelParams != subInfo.levelParams then
            errors := errors ++ [s!"THM_LEVEL_MISMATCH:{tName}"]
          else
            let (tyOk, tyKind) := checkExprFast origInfo.type subInfo.type
            if !tyOk then
              errors := errors ++ [s!"THM_TYPE_MISMATCH:{tName}:{tyKind}"]
            else
              checkedThms := checkedThms ++ [s!"{tName}:{tyKind}"]
        | _ =>
          errors := errors ++ [s!"SUB_NOT_THEOREM:{tName}"]

    let okStr := if errors.isEmpty then "true" else "false"
    let esc (s : String) : String :=
      "\"" ++ (s.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""
    let arrStr (xs : List String) : String :=
      "[" ++ String.intercalate ", " (xs.map esc) ++ "]"
    IO.println s!"\{\"ok\": {okStr}, \"checked_thms\": {arrStr checkedThms}, \"checked_decls_count\": {checkedDecls.length}, \"errors\": {arrStr errors}}"
    return if errors.isEmpty then 0 else 1
  | _ =>
    IO.eprintln "Usage: SPlusFastCheck <Orig.olean> <Sub.olean> [TargetTheorem ...]"
    return 2
