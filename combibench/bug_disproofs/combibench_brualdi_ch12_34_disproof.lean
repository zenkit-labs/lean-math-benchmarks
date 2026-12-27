import Mathlib

/-- Formal disproof of `combibench::brualdi_ch12_34`:
The statement omits `[Nonempty V]`. On `V = Empty` with `G = ⊥`, `¬ G.Connected` holds
(since `SimpleGraph.Connected` requires `Nonempty V`), yet `Gᶜ.Connected` is also false. -/
theorem brualdi_ch12_34_disproof :
    ¬ (∀ {V : Type} (G : SimpleGraph V), ¬ G.Connected → Gᶜ.Connected) := by
  intro h
  have hnot : ¬ (⊥ : SimpleGraph Empty).Connected := fun hc => IsEmpty.false hc.nonempty.some
  have hcomp : ((⊥ : SimpleGraph Empty)ᶜ).Connected := h ⊥ hnot
  exact IsEmpty.false hcomp.nonempty.some

#print axioms brualdi_ch12_34_disproof
