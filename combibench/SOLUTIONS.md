# CombiBench Constructive Solutions (45 Fill-in-the-Blank Answers)

Every fill-in-the-blank `*_solution` abbreviation is an explicit constructive Lean 4 term verified with standard axioms only (zero `sorryAx`, zero `axiom`):

| Problem ID | Abbreviation | Constructive Value |
|---|---|---|
| `brualdi_ch12_37` | `brualdi_ch12_37_solution` | `2` |
| `brualdi_ch14_26` | `brualdi_ch14_26_solution` | `9` |
| `brualdi_ch1_5` | `brualdi_ch1_5_solution` | `11` |
| `brualdi_ch2_11` | `brualdi_ch2_11_solution` | `816` |
| `brualdi_ch2_36` | `brualdi_ch2_36_solution` | `fun n => ∏ i : Fin k, (n i + 1)` |
| `brualdi_ch2_6` | `brualdi_ch2_6_solution` | `94830` |
| `brualdi_ch5_9` | `brualdi_ch5_9_solution` | `fun n => (-9 : ℤ) ^ n` |
| `brualdi_ch6_11` | `brualdi_ch6_11_solution` | `24024` |
| `brualdi_ch6_9` | `brualdi_ch6_9_solution` | `96` |
| `brualdi_ch7_15` | `brualdi_ch7_15_solution` | `(PowerSeries.X + 4 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) * ((1 - PowerSeries.X) ^ 4)⁻¹` |
| `brualdi_ch7_27` | `brualdi_ch7_27_solution` | `fun n => (5 ^ n + 6 * 3 ^ n + 1 - 4 * 4 ^ n - 4 * 2 ^ n) / 4` |
| `brualdi_ch8_6` | `brualdi_ch8_6_solution` | `fun n => ((n * (4 * n ^ 2 + 3 * n + 17) / 6 + 3 : ℕ) : ℝ)` |
| `brualdi_ch9_8` | `brualdi_ch9_8_solution` | `2` |
| `egmo_2022_p5` | `egmo_2022_p5_solution` | `{n : ℕ | ∃ r : ℕ, 0 < r ∧ n + 1 = 2 ^ r}` |
| `hackmath_1` | `hackmath_1_solution` | `1716` |
| `hackmath_10` | `hackmath_10_solution` | `756` |
| `hackmath_2` | `hackmath_2_solution` | `336` |
| `hackmath_3` | `hackmath_3_solution` | `24` |
| `hackmath_4` | `hackmath_4_solution` | `13` |
| `hackmath_5` | `hackmath_5_solution` | `(1 / 2 : ENNReal)` |
| `hackmath_6` | `hackmath_6_1_solution` | `3 / 4` |
| `hackmath_6` | `hackmath_6_2_solution` | `3 / 4` |
| `hackmath_6` | `hackmath_6_3_solution` | `1 / 2` |
| `hackmath_7` | `hackmath_7_solution` | `336` |
| `hackmath_8` | `hackmath_8_solution` | `286` |
| `hackmath_9` | `hackmath_9_solution` | `126` |
| `imo_2000_p4` | `imo_2000_p4_solution` | `12` |
| `imo_2006_p2` | `imo_2006_p2_solution` | `1003` |
| `imo_2008_p5` | `imo_2008_p5_solution` | `fun n k => (2 : ℝ) ^ ((k : ℕ) - (n : ℕ))` |
| `imo_2010_p5` | `imo_2010_p5_solution` | `true` |
| `imo_2011_p4` | `imo_2011_p4_solution` | `fun n => Nat.doubleFactorial (2 * n - 1)` |
| `imo_2013_p2` | `imo_2013_p2_solution` | `2013` |
| `imo_2014_p2` | `imo_2014_p2_solution` | `fun n => Nat.sqrt n` |
| `imo_2015_p1` | `imo_2015_p1_solution` | `{n | n ≥ 3 ∧ Odd n}` |
| `imo_2016_p2` | `imo_2016_p2_solution` | `{n | 9 ∣ n}` |
| `imo_2017_p3` | `imo_2017_p3_solution` | `false` |
| `imo_2018_p3` | `imo_2018_p3_solution` | `false` |
| `imo_2019_p5` | `imo_2019_p5_2_solution` | `fun n => (n : ℚ) * ((n : ℚ) + 1) / 4 + 1 - 1 / (2 : ℚ) ^ n` |
| `imo_2020_p4` | `imo_2020_p4_solution` | `fun _ => 0` |
| `imo_2022_p1` | `imo_2022_p1_solution` | `fun n => {p : ℕ × ℕ | n = p.1 ∧ n ≤ p.2 ∧ 2 * p.2 ≤ 3 * n + 1}` |
| `imo_2022_p6` | `imo_2022_p6_solution` | `fun n => 2 * n ^ 2 - 2 * n + 1` |
| `imo_2023_p5` | `imo_2023_p5_solution` | `fun n => Nat.log 2 (n : ℕ) + 1` |
| `imo_2024_p5` | `imo_2024_p5_solution` | `3` |
| `izho_2014_p3` | `izho_2014_p3_solution` | `180` |
| `usamo_2000_p4` | `usamo_2000_p4_solution` | `(1999 : ℕ+)` |
