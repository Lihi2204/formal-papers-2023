module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Bixuan Li, Nikita Shulga,
   "Metrical properties of the product of partial quotients with geometric mean in continued
   fractions", arXiv:2309.00353, https://arxiv.org/abs/2309.00353. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.ConsecutiveProductDim
public import PaperLib.Algebra.ContinuedFractions.CylinderBounds
public import PaperLib.Algebra.ContinuedFractions.Pressure
public import Papers.arxiv_2309_00353.Section6
public import Papers.arxiv_2309_00353.Errata

/-!
# Main Theorems and 1-to-1 Compiled Claim Recall for `arXiv:2309.00353v1`

This module provides the top-level main theorems and 1-to-1 recalls of every compiled numbered
theorem, proposition, and lemma in `main.tex`
(`arXiv:2309.00353v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Introduction (`§1`)**:
  - **Theorem 1.1** (Wang--Wu, 2008; `main.tex` L469–484):
    `wangWu_dimH_singleQuotientSet`
  - **Theorem 1.2** (Huang--Wu--Xu, 2020, Theorem 1.7; `main.tex` L499–525):
    `huangWuXu_dimH_consecutiveProdSet`
  - **Theorem 1.3** (`main.tex` L565–578): `dimH_geomMeanSet_eq` (finite
    exponential regime `1 ≤ B < ∞` and super-exponential regimes `B = ∞`, `b ∈ [1, ∞]`)
  - **Theorem 1.4** (`main.tex` L604–606): `dimH_constBaseSet_thm2`
  - **Remark 1.5** (`main.tex` L607–609, formalized in `Section6.lean`):
    `dimH_constBaseSet_indep_offset`, `critDim_rpow_inv_strictMono_gap`,
    `superExpDim_rpow_inv_strictMono_gap`
- **Preliminaries (`§2`)**:
  - **Proposition 2.1** (`main.tex` L810–823, `\eqref{length}`):
    `khinchin_cylinder_eq`, `khinchin_cylinder_length`
  - **Lemma 2.2** (`main.tex` L825–829): `khinchin_den_delete_bounds`
  - **Lemma 2.3** (`main.tex` L830–837): `khinchin_den_append_bounds`
  - **Proposition 2.4** (`main.tex` L844–849): `falconer_mass_distribution`
  - **Proposition 2.5** (`main.tex` L863–865, Li--Wang--Wu--Xu):
    `liWangWuXu_pressure_limit`
  - **Proposition 2.6** (`main.tex` L867–870, Hanus--Mauldin--Urbański):
    `hanusMauldinUrbanski_pressure_sup`
  - **Proposition 2.7** (`main.tex` L882–887): `levelCritDim_tendsto_critDim`
  - **Proposition 2.8** (`main.tex` L890–893): `critDim_continuousOn_strictAntiOn`
- **Sections 3–6**:
  - **Proposition 3.1** (`main.tex` L968–975): `optMinPotTerm_sup_eq`
  - **Lemma 3.2** (`main.tex` L977–986, Huang--Wu--Xu Lemma 2.12): `hwx_section_iSup_eq`
  - **Lemma 5.1** (`main.tex` L1730–1735, Huang--Wu--Xu Lemma 4.8, repaired):
    `hwx_bounded_prod_rpow_sum_le`
  - **Proposition 5.2** (`main.tex` L1784–1785): `upperLimCritDim_eq_seriesCritDim`
  - **Lemma 6.1** (`main.tex` L1810–1812, Łuczak): `luczak_superExp_dimH`
-/

public section

namespace Papers.arxiv_2309_00353

open Filter GenContFract MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: Cited Background Theorems (1.1, 1.2) and Main Theorems (1.3, 1.4) -/

/-- **Theorem 1.1 (Wang--Wu, 2008; `main.tex` L469–484)** —
Hausdorff dimension of `singleQuotientSet ψ = {x ∈ [0, 1) | ∃ᶠ n, ψ n ≤ cfDigit x n}` across the
finite exponential regime `expGrowthRate ψ = log B` (`1 ≤ B < ∞`) and the super-exponential
regimes `expGrowthRate ψ = ⊤` (`b > 1`, `b ≤ 1`, and `b = ∞`). -/
theorem wangWu_dimH_singleQuotientSet {ψ : ℕ → ℝ} (hψ : ∀ᶠ n in atTop, 0 < ψ n) :
    (∀ {B : ℝ}, 1 ≤ B → expGrowthRate ψ = (Real.log B : EReal) →
      dimH (singleQuotientSet ψ) = ENNReal.ofReal (hwxCritDim 1 (Ici 1) B)) ∧
    (∀ {b : ℝ}, 1 < b → doubleExpGrowthRate ψ = (Real.log b : EReal) →
      dimH (singleQuotientSet ψ) = ENNReal.ofReal (1 / (1 + b))) ∧
    (expGrowthRate ψ = ⊤ → doubleExpGrowthRate ψ ≤ 0 →
      dimH (singleQuotientSet ψ) = ENNReal.ofReal (1 / 2)) ∧
    (doubleExpGrowthRate ψ = ⊤ → dimH (singleQuotientSet ψ) = 0) :=
  ⟨fun hB hB_eq ↦ dimH_singleQuotientSet_of_expGrowthRate_eq hψ hB hB_eq,
   fun hb hd ↦ dimH_singleQuotientSet_of_doubleExp_gt_one hb hd,
   fun hexp hd ↦ dimH_singleQuotientSet_of_doubleExp_le_zero hψ hexp hd,
   fun hd ↦ dimH_singleQuotientSet_of_doubleExp_top hd⟩

/-- **Theorem 1.2 (Huang--Wu--Xu, 2020, Theorem 1.7; `main.tex` L499–525)** —
Hausdorff dimension of the consecutive partial-quotient product set
`consecutiveProdSet m ψ = {x ∈ [0, 1) | ∃ᶠ n, ψ n ≤ ∏_{i=1}^m cfDigit x (n + i)}` for `m ≥ 1`
in both the finite exponential and super-exponential regimes, with iterative potential factor
`hwxFactor`. -/
theorem huangWuXu_dimH_consecutiveProdSet {m : ℕ} (hm : 1 ≤ m) {ψ : ℕ → ℝ}
    (hψ : ∀ᶠ n in atTop, 0 < ψ n) :
    (∀ {B : ℝ}, 1 ≤ B → expGrowthRate ψ = (Real.log B : EReal) →
      dimH (consecutiveProdSet m ψ) = ENNReal.ofReal (hwxCritDim m (Ici 1) B)) ∧
    (∀ {b : ℝ}, 1 < b → doubleExpGrowthRate ψ = (Real.log b : EReal) →
      dimH (consecutiveProdSet m ψ) = ENNReal.ofReal (1 / (1 + b))) ∧
    (expGrowthRate ψ = ⊤ → doubleExpGrowthRate ψ ≤ 0 →
      dimH (consecutiveProdSet m ψ) = ENNReal.ofReal (1 / 2)) ∧
    (doubleExpGrowthRate ψ = ⊤ → dimH (consecutiveProdSet m ψ) = 0) :=
  ⟨fun hB hB_eq ↦ dimH_consecutiveProdSet_of_expGrowthRate_eq hm hψ hB hB_eq,
   fun hb hd ↦ dimH_consecutiveProdSet_of_doubleExp_gt_one hm hb hd,
   fun hexp hd ↦ dimH_consecutiveProdSet_of_doubleExp_le_zero hm hψ hexp hd,
   fun hd ↦ dimH_consecutiveProdSet_of_doubleExp_top hm hd⟩

/-- **Theorem 1.3 (`main.tex` L565–578)** — Complete Hausdorff dimension formula
for the linear-gap geometric-mean continued-fraction set `geomMeanSet d t ψ`:
for every `1 ≤ d`, `t : ℕ`, and eventually positive `ψ : ℕ → ℝ` with exponential growth rate
`log B = logB d ψ` and double-logarithmic growth rate `log b = logb d ψ`:
1. If `1 ≤ B < ∞` (`logB d ψ = Real.log B`), then
   `dimH (geomMeanSet d t ψ) = ENNReal.ofReal (critDim (Ici 1) B)`.
2. If `B = ∞` and `1 < b < ∞` (`logb d ψ = Real.log b`), then
   `dimH (geomMeanSet d t ψ) = ENNReal.ofReal (1 / (1 + b))`.
3. If `B = ∞` and `b ≤ 1` (`logB d ψ = ⊤` and `logb d ψ ≤ 0`), then
   `dimH (geomMeanSet d t ψ) = ENNReal.ofReal (1 / 2)`.
4. If `B = ∞` and `b = ∞` (`logb d ψ = ⊤`), then
   `dimH (geomMeanSet d t ψ) = 0`. -/
theorem dimH_geomMeanSet_eq {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {ψ : ℕ → ℝ}
    (hψ : ∀ᶠ n in atTop, 0 < ψ n) :
    (∀ {B : ℝ}, 1 ≤ B → logB d ψ = (Real.log B : EReal) →
      dimH (geomMeanSet d t ψ) = ENNReal.ofReal (critDim (Ici 1) B)) ∧
    (∀ {b : ℝ}, 1 < b → logb d ψ = (Real.log b : EReal) →
      dimH (geomMeanSet d t ψ) = ENNReal.ofReal (1 / (1 + b))) ∧
    (logB d ψ = ⊤ → logb d ψ ≤ 0 →
      dimH (geomMeanSet d t ψ) = ENNReal.ofReal (1 / 2)) ∧
    (logb d ψ = ⊤ → dimH (geomMeanSet d t ψ) = 0) :=
  ⟨fun hB hlogB ↦ dimH_geomMeanSet_of_logB_eq hd t hψ hB hlogB,
   fun hb hlogb ↦ dimH_geomMeanSet_of_logb_gt_one hd t hψ hb hlogb,
   fun hlogB hlogb ↦ dimH_geomMeanSet_of_logb_le_zero hd t hψ hlogB hlogb,
   fun hlogb ↦ dimH_geomMeanSet_of_logb_top hd t hlogb⟩

/-- **Theorem 1.4 (`main.tex` L604–606)** — Hausdorff dimension of the constant-base
set `E_B = constBaseSet d t B`: for every `1 ≤ d`, `t : ℕ`, and `1 ≤ B < ∞`,
`dimH (constBaseSet d t B) = ENNReal.ofReal (critDim (Ici 1) B)`. -/
theorem dimH_constBaseSet_thm2 {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    dimH (constBaseSet d t B) = ENNReal.ofReal (critDim (Ici 1) B) :=
  dimH_constBaseSet_eq hd t hB

/-! ### Section 2: Preliminaries (Continued Fractions, Mass Distribution, Pressure) -/

/-- **Proposition 2.1 (`main.tex` L810–823, Khinchin Cylinder Formula)** —
Endpoint representation of the order-`n` continued-fraction cylinder `cylinder a n` for `n ≥ 1`. -/
theorem khinchin_cylinder_eq (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    cylinder a n =
      if Even n then
        Ico ((cfNumSeqInt 0 a n : ℝ) / cfDenSeq a n)
          (((cfNumSeqInt 0 a n : ℝ) + (cfNumSeqInt 0 a (n - 1) : ℝ)) /
            ((cfDenSeq a n : ℝ) + (cfDenSeq a (n - 1) : ℝ)))
      else
        Ioc (((cfNumSeqInt 0 a n : ℝ) + (cfNumSeqInt 0 a (n - 1) : ℝ)) /
            ((cfDenSeq a n : ℝ) + (cfDenSeq a (n - 1) : ℝ)))
          ((cfNumSeqInt 0 a n : ℝ) / cfDenSeq a n) := by
  split_ifs with he
  · exact cylinder_of_even_pos a hn he
  · exact cylinder_of_odd a (Nat.not_even_iff_odd.mp he)

/-- **Proposition 2.1 / Equation `\eqref{length}` (`main.tex` L820–822, Khinchin Cylinder Length)**
— Exact length `1 / (q_n (q_n + q_{n-1}))` of the order-`n` continued-fraction cylinder for
`a_1, ..., a_n ≥ 1`. -/
theorem khinchin_cylinder_length {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    Metric.diam (cylinder a n) =
      1 / ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenSeq a (n - 1) : ℝ))) :=
  diam_cylinder_of_pos ha hn

/-- **Lemma 2.2 (`main.tex` L825–829, Khinchin Single-Coordinate Deletion)** —
For `1 ≤ k ≤ n` and `a_1, ..., a_n ≥ 1`, deleting `a_k` changes the continuant denominator by a
factor in `[(a_k + 1) / 2, a_k + 1]`. -/
theorem khinchin_den_delete_bounds {a : ℕ → ℕ} {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    (a k + 1) * cfDenSeq (fun j ↦ if j < k then a j else a (j + 1)) (n - 1) ≤ 2 * cfDenSeq a n ∧
      cfDenSeq a n ≤ (a k + 1) * cfDenSeq (fun j ↦ if j < k then a j else a (j + 1)) (n - 1) :=
  ⟨mul_cfDenSeq_delete_le ha hk1 hkn, cfDenSeq_le_mul_cfDenSeq_delete ha hk1 hkn⟩

/-- **Lemma 2.3 (`main.tex` L830–837, Khinchin Concatenation)** —
For `m, k ≥ 0` and positive digits,
`q_m(a_1, ..., a_m) * q_k(a_{m+1}, ..., a_{m+k}) ≤ q_{m+k}(a_1, ..., a_{m+k}) ≤ 2 * q_m * q_k`. -/
theorem khinchin_den_append_bounds {a : ℕ → ℕ} {m k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ m + k → 1 ≤ a j) :
    cfDenSeq a m * cfDenSeq (fun i ↦ a (m + i)) k ≤ cfDenSeq a (m + k) ∧
      cfDenSeq a (m + k) ≤ 2 * (cfDenSeq a m * cfDenSeq (fun i ↦ a (m + i)) k) :=
  ⟨cfDenSeq_mul_le a m k, cfDenSeq_add_le_two_mul ha⟩

/-- **Proposition 2.4 (`main.tex` L844–849, Mass Distribution Principle)** —
If `μ` is a finite Borel measure on `ℝ` with `μ E ≠ 0` and `μ (closedBall x r) ≤ C * r ^ s` for
all `x ∈ ℝ` and `0 < r ≤ r₀` with `C < ∞`, then `ENNReal.ofReal s ≤ dimH E`. -/
theorem falconer_mass_distribution (μ : Measure ℝ) {s : ℝ} {C : ℝ≥0∞} {r₀ : ℝ≥0}
    (hr₀ : 0 < r₀) (hC : C ≠ ⊤)
    (hball : ∀ x : ℝ, ∀ r : ℝ≥0, r ≤ r₀ → μ (Metric.closedBall x r) ≤ C * (r : ℝ≥0∞) ^ s)
    {E : Set ℝ} (hμE : μ E ≠ 0) :
    ENNReal.ofReal s ≤ dimH E :=
  (isFrostmanMeasure_of_closedBall_le hr₀ hC hball).ofReal_le_dimH hμE

/-- **Proposition 2.5 (`main.tex` L863–865, Li--Wang--Wu--Xu Pressure Limit)** —
For `A ⊆ Ici 1` with `gaussCylinderVar φ 1 < ⊤`, `gaussCylinderVar φ n → 0`, and any base point
`x₀ ∈ gaussSubshift A`, the pressure limit exists and coincides with the no-supremum pointwise
partition-sum pressure limit. -/
theorem liWangWuXu_pressure_limit {A : Set ℕ} {φ : ℝ → ℝ} (hA : A ⊆ Ici 1)
    (hvar1 : gaussCylinderVar φ 1 < ⊤) (hvar0 : Tendsto (gaussCylinderVar φ) atTop (𝓝 0))
    {x₀ : ℝ} (hx₀ : x₀ ∈ gaussSubshift A) :
    Tendsto (fun n : ℕ ↦ gaussPressureRatio (gaussPartitionSum A φ n) n)
        atTop (𝓝 (gaussSubsystemPressure A φ)) ∧
      Tendsto (fun n : ℕ ↦ gaussPressureRatio (gaussPointwisePartitionSum A φ n x₀) n)
        atTop (𝓝 (gaussSubsystemPressure A φ)) :=
  ⟨tendsto_gaussSubsystemPressure hA
      ⟨cfDigit x₀ 1, (mem_gaussSubshift_iff.mp hx₀).2 1 le_rfl⟩ hvar1,
   tendsto_gaussPointwisePartitionSum hA hvar1 hvar0 hx₀⟩

/-- **Proposition 2.6 (`main.tex` L867–870, Hanus--Mauldin--Urbański)** —
The full-shift pressure `gaussPressure φ` equals the supremum of subsystem pressures over finite
nonempty subsets `F ⊆ Ici 1`. -/
theorem hanusMauldinUrbanski_pressure_sup {φ : ℝ → ℝ} (hvar1 : gaussCylinderVar φ 1 < ⊤)
    (hvar0 : Tendsto (gaussCylinderVar φ) atTop (𝓝 0)) :
    gaussPressure φ =
      ⨆ (F : Finset ℕ) (_ : F.Nonempty) (_ : (F : Set ℕ) ⊆ Ici 1),
        gaussSubsystemPressure (F : Set ℕ) φ :=
  gaussPressure_eq_iSup_finset hvar1 hvar0

/-- **Proposition 2.7 (`main.tex` L882–887, Finite-Alphabet Threshold Convergence)**
— For `1 ≤ d`, `t : ℕ`, `M : ℕ`, and `1 ≤ B`, `s_B(n) → s_B`, `s_B(M, n) → s_B(M)` as `n → ∞`,
and `s_B(M) → s_B` as `M → ∞`. -/
theorem levelCritDim_tendsto_critDim {d : ℕ} (hd : 1 ≤ d) (t M : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    Tendsto (levelCritDim d t (Ici 1) B) atTop (𝓝 (critDim (Ici 1) B)) ∧
      Tendsto (levelCritDim d t (Icc 1 M) B) atTop (𝓝 (critDim (Icc 1 M) B)) ∧
      Tendsto (fun K : ℕ ↦ critDim (Icc 1 K) B) atTop (𝓝 (critDim (Ici 1) B)) :=
  ⟨tendsto_levelCritDim_Ici_one hd t hB,
   tendsto_levelCritDim_Icc hd t M hB,
   tendsto_critDim_Icc hB⟩

/-- **Proposition 2.8 (`main.tex` L890–893, Continuity, Strict Decrease, and Asymptotics of `s_B`)**
— As a function of `B`, `critDim (Ici 1) B` is continuous and strictly decreasing on `(1, ∞)`, with
`critDim (Ici 1) B → 1` as `B → 1⁺` and `critDim (Ici 1) B → 1 / 2` as `B → ∞`. -/
theorem critDim_continuousOn_strictAntiOn :
    ContinuousOn (critDim (Ici 1)) (Ioi 1) ∧
      StrictAntiOn (critDim (Ici 1)) (Ioi 1) ∧
      Tendsto (critDim (Ici 1)) (𝓝[>] 1) (𝓝 1) ∧
      Tendsto (critDim (Ici 1)) atTop (𝓝 (1 / 2)) :=
  ⟨continuousOn_critDim, strictAntiOn_critDim,
   tendsto_critDim_nhdsWithin_one, tendsto_critDim_atTop⟩

/-! ### Sections 3–6: Minimax Optimization, Upper Series Equivalence, and Łuczak Lemma -/

/-- **Proposition 3.1 (`main.tex` L968–975)** —
For `n ≥ 2`, `1 ≤ B`, and `0 < s < 1`, the minimax value over `1 ≤ α_1, ..., α_{n-1} ≤ B^{d n}`
equals `(B ^ (d * n)) ^ (-hRec s n)` and is attained at `optAlpha`. -/
theorem optMinPotTerm_sup_eq {B : ℝ} (hB : 1 ≤ B) (d : ℕ) {n : ℕ} (hn : 2 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (⨆ α : {α : Fin (n - 1) → ℝ | ∀ k, α k ∈ Icc 1 (B ^ (d * n))}, minPotTerm B d n s α.1) =
      (B ^ (d * n)) ^ (-hRec s n) ∧
      minPotTerm B d n s (fun k ↦ optAlpha B d n s (k.1 + 1)) = (B ^ (d * n)) ^ (-hRec s n) :=
  ⟨iSup_minPotTerm_eq hB d (by omega) hs0 hs1, minPotTerm_optAlpha_eq hB d (by omega) hs0 hs1⟩

/-- **Lemma 3.2 (`main.tex` L977–986, Huang--Wu--Xu Lemma 2.12)** —
Iterated section supremum and commutation of `⨆` with `min (·) b` on nonempty bounded sets. -/
theorem hwx_section_iSup_eq {α β : Type*} {G : Set (α × β)} (hG : G.Nonempty)
    {g : α × β → ℝ} (hbdd : BddAbove (g '' G)) (h : β → ℝ) :
    (⨆ p : G, g p.1) =
        (⨆ y : Prod.snd '' G, ⨆ x : {x : α | (x, y.1) ∈ G}, g (x.1, y.1)) ∧
      (⨆ p : G, min (g p.1) (h p.1.2)) =
        ⨆ y : Prod.snd '' G, min (⨆ x : {x : α | (x, y.1) ∈ G}, g (x.1, y.1)) (h y.1) :=
  ⟨hwx_iSup_prod hG hbdd, hwx_iSup_prod_min hG hbdd h⟩

/-- **Lemma 5.1 (`main.tex` L1730–1735, Huang--Wu--Xu Lemma 4.8, repaired)** —
Unconditional reciprocal power sum bound over tuples with `∏_{i=1}^k a_i < φ n` using
`(1 + Real.log (φ n)) ^ (k - 1)` for `φ n ≥ 1`, and the sharp
`2 ^ (k - 1) * (Real.log (φ n)) ^ (k - 1)` bound for `φ n ≥ exp 1` (see `Errata.lean` for the
boundary counterexample near `φ n = 1`). -/
theorem hwx_bounded_prod_rpow_sum_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {φ : ℕ → ℝ} {n k : ℕ}
    (hk : 1 ≤ k) (hφ1 : 1 ≤ φ n) (S : Finset (Fin k → ℕ))
    (hS : ∀ a ∈ S, (∀ i, 1 ≤ a i) ∧ ∏ i, (a i : ℝ) < φ n) :
    ∑ a ∈ S, (∏ i : Fin k, (a i : ℝ)) ^ (-s) ≤
      (1 - s)⁻¹ * φ n ^ (1 - s) * (1 + Real.log (φ n)) ^ (k - 1) := by
  simpa [one_div] using
    Nat.sum_inv_rpow_le_of_forall_mem_strictBoundedProdTuples hs0 hs1 hφ1 hk S hS

/-- **Proposition 5.2 (`main.tex` L1784–1785)** —
Equality `s_0 = s_0'` between the pressure-limit critical exponent and the series-convergence
critical exponent for `1 ≤ d`, `1 < B`, and any `N : ℕ`. -/
theorem upperLimCritDim_eq_seriesCritDim {d : ℕ} (hd : 1 ≤ d) (t : ℕ) {B : ℝ} (hB : 1 < B)
    (N : ℕ) :
    upperLimCritDim d t B = upperSeriesCritDim d t B N :=
  upperLimCritDim_eq_upperSeriesCritDim hd t hB N

/-- **Lemma 6.1 (`main.tex` L1810–1812, Łuczak)** —
For any `b > 1` and `c > 1`, both `{x ∈ [0, 1) | ∃ᶠ n, c ^ (b ^ n) ≤ a_n(x)}`
(`superExpSingleSet b c`) and `{x ∈ [0, 1) \ ℚ | ∀ᶠ n, c ^ (b ^ n) ≤ a_n(x)}` have Hausdorff
dimension `1 / (b + 1)`. -/
theorem luczak_superExp_dimH {b c : ℝ} (hb : 1 < b) (hc : 1 < c) :
    dimH (superExpSingleSet b c) = ENNReal.ofReal (1 / (b + 1)) ∧
      dimH {x ∈ Ico (0 : ℝ) 1 |
        Irrational x ∧ ∀ᶠ n in atTop, c ^ (b ^ n) ≤ (cfDigit x n : ℝ)} =
        ENNReal.ofReal (1 / (b + 1)) := by
  refine ⟨dimH_superExpSingleSet hb hc, le_antisymm ?_ ?_⟩
  · have hsub :
        {x ∈ Ico (0 : ℝ) 1 |
          Irrational x ∧ ∀ᶠ n in atTop, c ^ (b ^ n) ≤ (cfDigit x n : ℝ)} ⊆
          superExpSingleSet b c := fun _ ⟨hx01, _, hev⟩ ↦
      mem_superExpSingleSet_iff.mpr ⟨hx01, hev.frequently⟩
    exact (dimH_mono hsub).trans (dimH_superExpSingleSet hb hc).le
  · have hsub :
        allSuperExpSingleSet b c ⊆
          {x ∈ Ico (0 : ℝ) 1 |
            Irrational x ∧ ∀ᶠ n in atTop, c ^ (b ^ n) ≤ (cfDigit x n : ℝ)} :=
      fun _ hx ↦
        ⟨(mem_allSuperExpSingleSet_iff.mp hx).1,
          irrational_of_mem_allSuperExpSingleSet (zero_lt_one.trans hc) hx,
          Filter.eventually_atTop.mpr ⟨1, (mem_allSuperExpSingleSet_iff.mp hx).2⟩⟩
    exact (dimH_allSuperExpSingleSet hb hc).symm.le.trans (dimH_mono hsub)

end Papers.arxiv_2309_00353
