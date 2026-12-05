module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey,
   "Connectivity of random graphs after centrality-based vertex removal", arXiv:2303.16596,
   https://arxiv.org/abs/2303.16596, DOI: https://doi.org/10.1017/jpr.2023.106. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ConfigurationModel.GiantComponent
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Degree Regularity Conditions, $\alpha$-Sequences, and Degree Quantiles

Degree-distribution moments, vertex-removal $\alpha$-sequences, empirical regularity conditions,
and top/bottom degree quantiles for configuration models under degree-based vertex removal from
Remco van der Hofstad and Manish Pandey, *Connectivity of random graphs after centrality-based
vertex removal* (`arXiv:2303.16596v1`), proved under standard Lean axioms on canonical carriers
`degreeCount`, `pmfMean`, `IsSupercriticalPMF`, and `IsRegularDegreeSeq` from
`PaperLib.Probability.ConfigurationModel.GiantComponent`.

## Main declarations

- `summable_pmf_toReal`, `tsum_pmf_toReal`, `pmfMean_nonneg`, `pmfMean_ge_one`, `pmfMean_pos`,
  `IsRemovalSeq`, `nuENNReal`, `nuOrigENNReal`, `nuReal`, `nuOrigReal`, `one_lt_nuENNReal_iff`,
  `one_lt_nuOrigENNReal_iff_isSupercriticalPMF`: moments and supercriticality parameters.
- `empiricalDegreeProp`, `DegreeConditions`, `DegreeConditions.isRegularDegreeSeq`,
  `expectedRemoval`, `expectedDegRemoval`, `IsAlphaSeq`, `rSet`: regularity and $\alpha$-sequences.
- `probLt`, `probLe`, `probGt`, `probGe`, `topAlphaQuantile`, `bottomAlphaQuantile`,
  `topRemovalSeq`, `bottomRemovalSeq`, `isAlphaSeq_topRemovalSeq`, `isAlphaSeq_bottomRemovalSeq`,
  `one_lt_nuENNReal_topRemovalSeq_iff`: degree quantiles and top/bottom removal sequences.

## Source correspondence

- `new.tex` (`arXiv:2303.16596v1`): Condition 1.1, $\alpha$-sequences, $\boldsymbol{r}$-sets,
  supercriticality parameter $\nu_{\boldsymbol{r}}$, and degree centrality quantiles
  (lines 188–325).
-/

public section

namespace Papers.arxiv_2303_16596

open Filter Topology ProbabilityTheory.ConfigurationModel
open scoped BigOperators ENNReal NNReal

/-! ### 1. Positive-Degree PMF Moments, Removal Sequences, and Supercriticality -/

theorem summable_pmf_toReal (p : PMF ℕ) : Summable (fun j : ℕ ↦ (p j).toReal) :=
  ENNReal.summable_toReal p.tsum_coe_ne_top

@[simp] theorem tsum_pmf_toReal (p : PMF ℕ) : (∑' j : ℕ, (p j).toReal) = 1 := by
  have h1 : ENNReal.ofReal (∑' j : ℕ, (p j).toReal) = 1 := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (summable_pmf_toReal p)]
    simp_rw [ENNReal.ofReal_toReal (p.apply_ne_top _)]; exact p.tsum_coe
  simpa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg)] using
    congrArg ENNReal.toReal h1

theorem pmfMean_nonneg (p : PMF ℕ) : 0 ≤ pmfMean p := by
  rw [pmfMean_def]; exact tsum_nonneg fun _ ↦ by positivity

/-- A positive-degree distribution (`p 0 = 0`) with summable mean satisfies `1 ≤ pmfMean p`. -/
theorem pmfMean_ge_one {p : PMF ℕ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) : 1 ≤ pmfMean p := by
  rw [← tsum_pmf_toReal p, pmfMean_def]
  refine (summable_pmf_toReal p).tsum_le_tsum (fun j ↦ ?_) hmean
  rcases eq_or_ne j 0 with rfl | hj; · simp [hp0]
  · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
    nlinarith [ENNReal.toReal_nonneg (a := p j)]

/-- A positive-degree distribution (`p 0 = 0`) with summable mean satisfies `0 < pmfMean p`. -/
theorem pmfMean_pos {p : PMF ℕ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) : 0 < pmfMean p :=
  lt_of_lt_of_le zero_lt_one (pmfMean_ge_one hp0 hmean)

theorem tsum_ennreal_mul_pmf_eq_ofReal_pmfMean {p : PMF ℕ}
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) :
    (∑' j : ℕ, (j : ℝ≥0∞) * p j) = ENNReal.ofReal (pmfMean p) := by
  rw [pmfMean_def, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hmean]
  exact tsum_congr fun j ↦ by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg j), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal (p.apply_ne_top j)]

/-- Degree-based vertex-removal sequence predicate: `r j ∈ [0, 1]` for every `j ≥ 1`. -/
def IsRemovalSeq (r : ℕ → ℝ) : Prop := ∀ j : ℕ, 1 ≤ j → r j ∈ Set.Icc (0 : ℝ) 1
@[simp] theorem isRemovalSeq_iff {r : ℕ → ℝ} :
    IsRemovalSeq r ↔ ∀ j : ℕ, 1 ≤ j → r j ∈ Set.Icc (0 : ℝ) 1 := by unfold IsRemovalSeq; rfl
theorem IsRemovalSeq.nonneg {r : ℕ → ℝ} (hr : IsRemovalSeq r) {j : ℕ} (hj : 1 ≤ j) : 0 ≤ r j :=
  ((isRemovalSeq_iff.mp hr) j hj).1
theorem IsRemovalSeq.le_one {r : ℕ → ℝ} (hr : IsRemovalSeq r) {j : ℕ} (hj : 1 ≤ j) : r j ≤ 1 :=
  ((isRemovalSeq_iff.mp hr) j hj).2
theorem IsRemovalSeq.one_sub_nonneg {r : ℕ → ℝ} (hr : IsRemovalSeq r) {j : ℕ} (hj : 1 ≤ j) :
    0 ≤ 1 - r j := sub_nonneg.mpr (hr.le_one hj)
theorem IsRemovalSeq.one_sub_le_one {r : ℕ → ℝ} (hr : IsRemovalSeq r) {j : ℕ} (hj : 1 ≤ j) :
    1 - r j ≤ 1 := sub_le_self 1 (hr.nonneg hj)
theorem isRemovalSeq_zero : IsRemovalSeq (fun _ ↦ 0) :=
  isRemovalSeq_iff.mpr fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
theorem isRemovalSeq_one : IsRemovalSeq (fun _ ↦ 1) :=
  isRemovalSeq_iff.mpr fun _ _ ↦ ⟨zero_le_one, le_rfl⟩

/-- Supercriticality ratio $\nu_{\boldsymbol{r}}$ in `ℝ≥0∞`. -/
noncomputable def nuENNReal (p : PMF ℕ) (r : ℕ → ℝ) : ℝ≥0∞ :=
  (∑' j : ℕ, ENNReal.ofReal ((j : ℝ) * ((j : ℝ) - 1) * (1 - r j)) * p j) /
    (∑' j : ℕ, (j : ℝ≥0∞) * p j)
theorem nuENNReal_def (p : PMF ℕ) (r : ℕ → ℝ) :
    nuENNReal p r = (∑' j : ℕ, ENNReal.ofReal ((j : ℝ) * ((j : ℝ) - 1) * (1 - r j)) * p j) /
      (∑' j : ℕ, (j : ℝ≥0∞) * p j) := by unfold nuENNReal; rfl
/-- Unremoved supercriticality parameter $\nu = \mathbb{E}[D(D - 1)] / \mathbb{E}[D]$ in `ℝ≥0∞`. -/
noncomputable def nuOrigENNReal (p : PMF ℕ) : ℝ≥0∞ := nuENNReal p (fun _ ↦ 0)
theorem nuOrigENNReal_def (p : PMF ℕ) : nuOrigENNReal p = nuENNReal p (fun _ ↦ 0) := by
  unfold nuOrigENNReal; rfl
/-- Real supercriticality parameter $\nu_{\boldsymbol{r}}$ when summable in `ℝ`. -/
noncomputable def nuReal (p : PMF ℕ) (r : ℕ → ℝ) : ℝ :=
  (∑' j : ℕ, (j : ℝ) * ((j : ℝ) - 1) * (1 - r j) * (p j).toReal) / pmfMean p
theorem nuReal_def (p : PMF ℕ) (r : ℕ → ℝ) :
    nuReal p r = (∑' j : ℕ, (j : ℝ) * ((j : ℝ) - 1) * (1 - r j) * (p j).toReal) / pmfMean p := by
  unfold nuReal; rfl
/-- Unremoved real supercriticality parameter $\nu = \mathbb{E}[D(D - 1)] / \mathbb{E}[D]$. -/
noncomputable def nuOrigReal (p : PMF ℕ) : ℝ := nuReal p (fun _ ↦ 0)
theorem nuOrigReal_def (p : PMF ℕ) : nuOrigReal p = nuReal p (fun _ ↦ 0) := by
  unfold nuOrigReal; rfl

theorem nu_coef_nonneg {r : ℕ → ℝ} (hr : IsRemovalSeq r) (j : ℕ) :
    0 ≤ (j : ℝ) * ((j : ℝ) - 1) * (1 - r j) := by
  rcases eq_or_ne j 0 with rfl | hj; · simp
  · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.mpr (by exact_mod_cast hj1)))
      (hr.one_sub_nonneg hj1)
theorem summable_nu_term_of_secondMoment {p : PMF ℕ} {r : ℕ → ℝ} (hr : IsRemovalSeq r)
    (h2 : Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * (p j).toReal)) :
    Summable (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 1) * (1 - r j) * (p j).toReal) := by
  refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (nu_coef_nonneg hr j) ENNReal.toReal_nonneg)
    (fun j ↦ ?_) h2
  rcases eq_or_ne j 0 with rfl | hj; · simp
  · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    have hle1 : (j : ℝ) * ((j : ℝ) - 1) * (1 - r j) ≤ (j : ℝ) * ((j : ℝ) - 1) :=
      mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg j)
        (sub_nonneg.mpr (by exact_mod_cast hj1))) (hr.one_sub_le_one hj1)
    exact mul_le_mul_of_nonneg_right (hle1.trans (by nlinarith)) ENNReal.toReal_nonneg
theorem summable_nu_term_of_eventually_eq_one {p : PMF ℕ} {r : ℕ → ℝ}
    (hev : ∀ᶠ j in atTop, r j = 1) :
    Summable (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 1) * (1 - r j) * (p j).toReal) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  exact summable_of_ne_finset_zero (s := Finset.range N) fun j hj ↦ by
    rw [Finset.mem_range, not_lt] at hj; simp [hN j hj]
theorem nuENNReal_eq_ofReal_nuReal {p : PMF ℕ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r)
    (hsum : Summable (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 1) * (1 - r j) * (p j).toReal)) :
    nuENNReal p r = ENNReal.ofReal (nuReal p r) := by
  rw [nuENNReal_def, nuReal_def, tsum_ennreal_mul_pmf_eq_ofReal_pmfMean hmean,
    ENNReal.ofReal_div_of_pos (pmfMean_pos hp0 hmean),
    ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (nu_coef_nonneg hr j) ENNReal.toReal_nonneg)
      hsum]
  exact congrArg (· / _) (tsum_congr fun j ↦ by
    rw [ENNReal.ofReal_mul (nu_coef_nonneg hr j), ENNReal.ofReal_toReal (p.apply_ne_top j)])
theorem one_lt_nuENNReal_iff {p : PMF ℕ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r)
    (hsum : Summable (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 1) * (1 - r j) * (p j).toReal)) :
    (1 : ℝ≥0∞) < nuENNReal p r ↔ 1 < nuReal p r := by
  rw [nuENNReal_eq_ofReal_nuReal hp0 hmean hr hsum, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one]
theorem one_lt_nuENNReal_iff_of_secondMoment {p : PMF ℕ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r)
    (h2 : Summable (fun j : ℕ ↦ (j : ℝ) ^ 2 * (p j).toReal)) :
    (1 : ℝ≥0∞) < nuENNReal p r ↔ 1 < nuReal p r :=
  one_lt_nuENNReal_iff hp0 hmean hr (summable_nu_term_of_secondMoment hr h2)

/-- For any degree distribution `q : PMF ℕ` with finite first moment, `1 < nuOrigENNReal q` is
equivalent to the canonical Janson–Luczak supercriticality condition `IsSupercriticalPMF q`. -/
theorem one_lt_nuOrigENNReal_iff_isSupercriticalPMF {q : PMF ℕ}
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (q j).toReal)) :
    (1 : ℝ≥0∞) < nuOrigENNReal q ↔ IsSupercriticalPMF q := by
  let B : ℝ≥0∞ := ∑' j : ℕ, if 2 ≤ j then (j : ℝ≥0∞) * q j else 0
  let T : ℝ≥0∞ := ∑' j : ℕ, if 3 ≤ j then ((j * (j - 2) : ℕ) : ℝ≥0∞) * q j else 0
  have hA_eq : (∑' j : ℕ, (j : ℝ≥0∞) * q j) = q 1 + B := by
    rw [tsum_congr (fun j ↦ by rcases j with _ | _ | j <;> simp : ∀ j : ℕ, (j : ℝ≥0∞) * q j =
      (if j = 1 then q 1 else 0) + (if 2 ≤ j then (j : ℝ≥0∞) * q j else 0)), tsum_add, tsum_ite_eq]
  have hC_eq : (∑' j : ℕ, ENNReal.ofReal ((j : ℝ) * ((j : ℝ) - 1) * (1 - 0)) * q j) = T + B := by
    refine (tsum_congr fun j ↦ ?_).trans tsum_add
    rcases j with _ | _ | _ | j; · simp
    · simp
    · norm_num
    · simp only [show 3 ≤ j + 3 by omega, ↓reduceIte, show 2 ≤ j + 3 by omega, sub_zero, mul_one]
      have hnat : ((j + 3 : ℕ) : ℝ) * (((j + 3 : ℕ) : ℝ) - 1) =
          (((j + 3) * (j + 1) + (j + 3) : ℕ) : ℝ) := by push_cast; ring
      rw [hnat, ENNReal.ofReal_natCast, show j + 3 - 2 = j + 1 by omega, Nat.cast_add, add_mul]
  have hA_top : (∑' j : ℕ, (j : ℝ≥0∞) * q j) ≠ ⊤ := by
    rw [tsum_ennreal_mul_pmf_eq_ofReal_pmfMean hmean]; exact ENNReal.ofReal_ne_top
  have hB_top : B ≠ ⊤ := ne_top_of_le_ne_top hA_top (by rw [hA_eq]; exact le_add_self)
  rw [nuOrigENNReal_def, nuENNReal_def, isSupercriticalPMF_iff]
  change (1 : ℝ≥0∞) < (∑' j : ℕ, ENNReal.ofReal (↑j * (↑j - 1) * (1 - 0)) * q j) /
      (∑' j : ℕ, (j : ℝ≥0∞) * q j) ↔ q 1 < T
  rcases eq_or_ne (∑' j : ℕ, (j : ℝ≥0∞) * q j) 0 with hA0 | hA0
  · rcases add_eq_zero.mp (hA_eq.symm.trans hA0) with ⟨hq1, hB0⟩
    have hT0 : T = 0 := tsum_eq_zero_iff.mpr fun j ↦ by
      split_ifs with hj; swap; · rfl
      have hj0 := tsum_eq_zero_iff.mp hB0 j
      simp only [show 2 ≤ j by omega, ↓reduceIte, mul_eq_zero, Nat.cast_eq_zero] at hj0
      simp [hj0.resolve_left (by omega)]
    rw [hC_eq, hA0, hq1, hB0, hT0]; simp
  · rw [ENNReal.lt_div_iff_mul_lt (Or.inl hA0) (Or.inl hA_top), one_mul, hA_eq, hC_eq]
    exact ENNReal.add_lt_add_iff_right hB_top

/-! ### 2. Empirical Degree Regularity and $\alpha$-Sequences -/

/-- Empirical proportion $n_j / n$ of vertices of degree `j` in `d : W → ℕ`. -/
noncomputable def empiricalDegreeProp {W : Type*} [Fintype W] (d : W → ℕ) (j : ℕ) : ℝ :=
  (degreeCount d j : ℝ) / (Fintype.card W : ℝ)
theorem empiricalDegreeProp_def {W : Type*} [Fintype W] (d : W → ℕ) (j : ℕ) :
    empiricalDegreeProp d j = (degreeCount d j : ℝ) / (Fintype.card W : ℝ) := by
  unfold empiricalDegreeProp; rfl
private lemma degreeCount_eq_zero_of_notMem {W : Type*} [Fintype W] (d : W → ℕ) {j : ℕ}
    (hj : j ∉ Finset.univ.image d) : degreeCount d j = 0 := by
  rw [degreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun v _ hdv ↦ hj (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hdv⟩)
theorem empiricalDegreeProp_nonneg {W : Type*} [Fintype W] (d : W → ℕ) (j : ℕ) :
    0 ≤ empiricalDegreeProp d j := by rw [empiricalDegreeProp_def]; positivity
theorem summable_mul_empiricalDegreeProp {W : Type*} [Fintype W] (d : W → ℕ) (f : ℕ → ℝ) :
    Summable (fun j : ℕ ↦ f j * empiricalDegreeProp d j) :=
  summable_of_ne_finset_zero (s := Finset.univ.image d) fun j hj ↦ by
    simp [empiricalDegreeProp_def, degreeCount_eq_zero_of_notMem d hj]
theorem tsum_empiricalDegreeProp {W : Type*} [Fintype W] [Nonempty W] (d : W → ℕ) :
    (∑' j : ℕ, empiricalDegreeProp d j) = 1 := by
  classical
  rw [tsum_eq_sum (s := Finset.univ.image d) fun j hj ↦ by
    simp [empiricalDegreeProp_def, degreeCount_eq_zero_of_notMem d hj]]
  simp_rw [empiricalDegreeProp_def]
  rw [← Finset.sum_div, show (∑ j ∈ Finset.univ.image d, (degreeCount d j : ℝ)) = Fintype.card W
    by exact_mod_cast sum_degreeCount d]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
theorem tsum_mul_empiricalDegreeProp {W : Type*} [Fintype W] (d : W → ℕ) :
    (∑' j : ℕ, (j : ℝ) * empiricalDegreeProp d j) =
      (degreeSequenceSum d : ℝ) / (Fintype.card W : ℝ) := by
  classical
  rw [tsum_eq_sum (s := Finset.univ.image d) fun j hj ↦ by
    simp [empiricalDegreeProp_def, degreeCount_eq_zero_of_notMem d hj]]
  simp_rw [empiricalDegreeProp_def, mul_div_assoc']
  rw [← Finset.sum_div,
    show (∑ j ∈ Finset.univ.image d, (j : ℝ) * (degreeCount d j : ℝ)) = degreeSequenceSum d
      by exact_mod_cast sum_mul_degreeCount d]

/-- Degree regularity conditions on finite degree assignments `d n : V n → ℕ` with positive-degree
limiting distribution `p : PMF ℕ`. -/
structure DegreeConditions {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (d : ∀ n, V n → ℕ) (p : PMF ℕ) : Prop where
  /-- Limiting degree zero has probability zero (`p 0 = 0`). -/
  p_zero : p 0 = 0
  /-- The limiting degree distribution has finite first moment. -/
  summable_mean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)
  /-- Empirical proportions `n_j / n` converge to `(p j).toReal` for all `j ≥ 1`. -/
  tendsto_prop : ∀ j : ℕ, 1 ≤ j →
    Tendsto (fun n ↦ empiricalDegreeProp (d n) j) atTop (𝓝 (p j).toReal)
  /-- Empirical average degree converges to `pmfMean p`. -/
  tendsto_mean :
    Tendsto (fun n ↦ ∑' j : ℕ, (j : ℝ) * empiricalDegreeProp (d n) j) atTop (𝓝 (pmfMean p))

theorem DegreeConditions.eventually_card_pos {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {d : ∀ n, V n → ℕ} {p : PMF ℕ} (hc : DegreeConditions d p) :
    ∀ᶠ n in atTop, 0 < Fintype.card (V n) := by
  have hex : ∃ j : ℕ, 1 ≤ j ∧ 0 < (p j).toReal := by
    by_contra! h
    have hz : ∀ j : ℕ, (p j).toReal = 0 := fun j ↦ by
      rcases eq_or_ne j 0 with rfl | hj; · simp [hc.p_zero]
      · exact le_antisymm (h j (Nat.one_le_iff_ne_zero.mpr hj)) ENNReal.toReal_nonneg
    have h1 := tsum_pmf_toReal p; simp [hz] at h1
  rcases hex with ⟨j, hj1, hpos⟩
  filter_upwards [(hc.tendsto_prop j hj1).eventually (lt_mem_nhds hpos)] with n hn
  by_contra! hcard; rw [empiricalDegreeProp_def, Nat.le_zero.mp hcard] at hn; norm_num at hn

theorem DegreeConditions.tendsto_prop_all {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {d : ∀ n, V n → ℕ} {p : PMF ℕ} (hc : DegreeConditions d p) (j : ℕ) :
    Tendsto (fun n ↦ empiricalDegreeProp (d n) j) atTop (𝓝 (p j).toReal) := by
  rcases eq_or_ne j 0 with rfl | hj; swap; · exact hc.tendsto_prop j (Nat.one_le_iff_ne_zero.mpr hj)
  rw [hc.p_zero, ENNReal.toReal_zero, Metric.tendsto_atTop]; intro ε hε
  have hlim : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, (p i).toReal) atTop (𝓝 1) := by
    simpa [tsum_pmf_toReal p] using (summable_pmf_toReal p).hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (half_pos hε)
  have hsum_pos : Tendsto (fun n ↦ ∑ i ∈ (Finset.range N).erase 0, empiricalDegreeProp (d n) i)
      atTop (𝓝 (∑ i ∈ (Finset.range N).erase 0, (p i).toReal)) :=
    tendsto_finsetSum _ fun i hi ↦
      hc.tendsto_prop i (Nat.one_le_iff_ne_zero.mpr (Finset.ne_of_mem_erase hi))
  have hp_eq : ∑ i ∈ (Finset.range N).erase 0, (p i).toReal =
      ∑ i ∈ Finset.range N, (p i).toReal := by
    by_cases h0 : 0 ∈ Finset.range N
    · rw [Finset.sum_erase_eq_sub h0, hc.p_zero, ENNReal.toReal_zero, sub_zero]
    · rw [Finset.erase_eq_of_notMem h0]
  have hgt : 1 - ε < ∑ i ∈ (Finset.range N).erase 0, (p i).toReal := by
    have hd := hN N le_rfl; rw [Real.dist_eq, abs_lt] at hd; linarith
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hc.eventually_card_pos.and
    (hsum_pos.eventually (lt_mem_nhds hgt)))
  refine ⟨M, fun n hn ↦ ?_⟩; rcases hM n hn with ⟨hcard, hsub⟩
  have : Nonempty (V n) := Fintype.card_pos_iff.mp hcard
  have hu := (summable_mul_empiricalDegreeProp (d n) (fun _ ↦ 1)).sum_le_tsum
    (insert 0 ((Finset.range N).erase 0)) (fun _ _ ↦ by simpa using empiricalDegreeProp_nonneg _ _)
  simp only [one_mul, tsum_empiricalDegreeProp (d n),
    Finset.sum_insert (Finset.notMem_erase 0 _)] at hu
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (empiricalDegreeProp_nonneg (d n) 0)]; linarith

/-- Bridge from `DegreeConditions` to the canonical Janson–Luczak `IsRegularDegreeSeq` predicate. -/
theorem DegreeConditions.isRegularDegreeSeq {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {d : ∀ n, V n → ℕ} {p : PMF ℕ} (hc : DegreeConditions d p)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) : IsRegularDegreeSeq d p :=
  ⟨hcard, heven, hc.summable_mean,
    fun j ↦ by simp_rw [← empiricalDegreeProp_def]; exact hc.tendsto_prop_all j,
    by simp_rw [← tsum_mul_empiricalDegreeProp, ← pmfMean_def]; exact hc.tendsto_mean⟩

/-- Bridge from `IsRegularDegreeSeq` to `DegreeConditions` when `p 0 = 0`. -/
theorem IsRegularDegreeSeq.degreeConditions {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {d : ∀ n, V n → ℕ} {p : PMF ℕ} (hreg : IsRegularDegreeSeq d p) (hp0 : p 0 = 0) :
    DegreeConditions d p :=
  ⟨hp0, hreg.summable_mean,
    fun j _ ↦ by simp_rw [empiricalDegreeProp_def]; exact hreg.tendsto_prop j,
    by simp_rw [tsum_mul_empiricalDegreeProp, pmfMean_def]; exact hreg.tendsto_mean⟩

/-- Expected vertex-removal proportion $\mathbb{E}[r_D] = \sum_{j \ge 0} p_j r_j$. -/
noncomputable def expectedRemoval (p : PMF ℕ) (r : ℕ → ℝ) : ℝ := ∑' j : ℕ, (p j).toReal * r j
theorem expectedRemoval_def (p : PMF ℕ) (r : ℕ → ℝ) :
    expectedRemoval p r = ∑' j : ℕ, (p j).toReal * r j := by unfold expectedRemoval; rfl
/-- Expected stub-removal rate $\mathbb{E}[D r_D] = \sum_{j \ge 0} j p_j r_j$. -/
noncomputable def expectedDegRemoval (p : PMF ℕ) (r : ℕ → ℝ) : ℝ :=
  ∑' j : ℕ, (j : ℝ) * (p j).toReal * r j
theorem expectedDegRemoval_def (p : PMF ℕ) (r : ℕ → ℝ) :
    expectedDegRemoval p r = ∑' j : ℕ, (j : ℝ) * (p j).toReal * r j := by
  unfold expectedDegRemoval; rfl

/-- Predicate that `r` is an $\alpha$-sequence with respect to `p`. -/
def IsAlphaSeq (p : PMF ℕ) (α : ℝ) (r : ℕ → ℝ) : Prop :=
  α ∈ Set.Ioo (0 : ℝ) 1 ∧ IsRemovalSeq r ∧ expectedRemoval p r = α
@[simp] theorem isAlphaSeq_iff {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ} :
    IsAlphaSeq p α r ↔ α ∈ Set.Ioo (0 : ℝ) 1 ∧ IsRemovalSeq r ∧ expectedRemoval p r = α := by
  unfold IsAlphaSeq; rfl
theorem IsAlphaSeq.alpha_mem {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ} (h : IsAlphaSeq p α r) :
    α ∈ Set.Ioo (0 : ℝ) 1 := (isAlphaSeq_iff.mp h).1
theorem IsAlphaSeq.alpha_pos {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ} (h : IsAlphaSeq p α r) : 0 < α :=
  h.alpha_mem.1
theorem IsAlphaSeq.alpha_lt_one {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ} (h : IsAlphaSeq p α r) : α < 1 :=
  h.alpha_mem.2
theorem IsAlphaSeq.isRemovalSeq {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ} (h : IsAlphaSeq p α r) :
    IsRemovalSeq r := (isAlphaSeq_iff.mp h).2.1
theorem IsAlphaSeq.expectedRemoval_eq {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ} (h : IsAlphaSeq p α r) :
    expectedRemoval p r = α := (isAlphaSeq_iff.mp h).2.2

private lemma pmf_weight_bounds {p : PMF ℕ} (hp0 : p 0 = 0) {w : ℕ → ℝ}
    (hw : ∀ j, 1 ≤ j → w j ∈ Set.Icc (0 : ℝ) 1) (j : ℕ) :
    0 ≤ (p j).toReal * w j ∧ (p j).toReal * w j ≤ (p j).toReal := by
  rcases eq_or_ne j 0 with rfl | hj; · simp [hp0]
  · rcases hw j (Nat.one_le_iff_ne_zero.mpr hj) with ⟨h0, h1⟩
    exact ⟨mul_nonneg ENNReal.toReal_nonneg h0, mul_le_of_le_one_right ENNReal.toReal_nonneg h1⟩
theorem summable_expectedRemoval {p : PMF ℕ} {r : ℕ → ℝ} (hp0 : p 0 = 0) (hr : IsRemovalSeq r) :
    Summable (fun j : ℕ ↦ (p j).toReal * r j) :=
  Summable.of_nonneg_of_le (fun j ↦ (pmf_weight_bounds hp0 (isRemovalSeq_iff.mp hr) j).1)
    (fun j ↦ (pmf_weight_bounds hp0 (isRemovalSeq_iff.mp hr) j).2) (summable_pmf_toReal p)
theorem summable_one_sub_mul_pmf {p : PMF ℕ} {r : ℕ → ℝ} (hp0 : p 0 = 0) (hr : IsRemovalSeq r) :
    Summable (fun j : ℕ ↦ (1 - r j) * (p j).toReal) :=
  (Summable.of_nonneg_of_le
    (fun k ↦ (pmf_weight_bounds hp0 (fun _ hm ↦ ⟨hr.one_sub_nonneg hm, hr.one_sub_le_one hm⟩) k).1)
    (fun k ↦ (pmf_weight_bounds hp0 (fun _ hm ↦ ⟨hr.one_sub_nonneg hm, hr.one_sub_le_one hm⟩) k).2)
    (summable_pmf_toReal p)).congr fun _ ↦ mul_comm _ _
theorem expectedRemoval_nonneg {p : PMF ℕ} {r : ℕ → ℝ} (hp0 : p 0 = 0) (hr : IsRemovalSeq r) :
    0 ≤ expectedRemoval p r :=
  tsum_nonneg fun j ↦ (pmf_weight_bounds hp0 (isRemovalSeq_iff.mp hr) j).1
theorem expectedRemoval_le_one {p : PMF ℕ} {r : ℕ → ℝ} (hp0 : p 0 = 0) (hr : IsRemovalSeq r) :
    expectedRemoval p r ≤ 1 :=
  tsum_pmf_toReal p ▸ (summable_expectedRemoval hp0 hr).tsum_le_tsum
    (fun j ↦ (pmf_weight_bounds hp0 (isRemovalSeq_iff.mp hr) j).2) (summable_pmf_toReal p)
theorem tsum_one_sub_mul_pmf {p : PMF ℕ} {r : ℕ → ℝ} (hp0 : p 0 = 0) (hr : IsRemovalSeq r) :
    (∑' j : ℕ, (1 - r j) * (p j).toReal) = 1 - expectedRemoval p r := by
  have hsub := (summable_pmf_toReal p).tsum_sub (summable_expectedRemoval hp0 hr)
  rw [tsum_pmf_toReal p, ← expectedRemoval_def] at hsub
  exact (tsum_congr fun j ↦ by ring).trans hsub
theorem summable_expectedDegRemoval {p : PMF ℕ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal * r j) :=
  Summable.of_nonneg_of_le
    (fun k ↦ (mul_assoc (k : ℝ) (p k).toReal (r k)).symm ▸ mul_nonneg (Nat.cast_nonneg k)
      (pmf_weight_bounds hp0 (isRemovalSeq_iff.mp hr) k).1)
    (fun k ↦ (mul_assoc (k : ℝ) (p k).toReal (r k)).symm ▸ mul_le_mul_of_nonneg_left
      (pmf_weight_bounds hp0 (isRemovalSeq_iff.mp hr) k).2 (Nat.cast_nonneg k)) hmean
theorem summable_deg_mul_one_sub_pmf {p : PMF ℕ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    Summable (fun j : ℕ ↦ (j : ℝ) * (1 - r j) * (p j).toReal) :=
  (Summable.of_nonneg_of_le
    (fun k ↦ (mul_assoc (k : ℝ) (p k).toReal (1 - r k)).symm ▸ mul_nonneg (Nat.cast_nonneg k)
      (pmf_weight_bounds hp0 (fun _ hm ↦ ⟨hr.one_sub_nonneg hm, hr.one_sub_le_one hm⟩) k).1)
    (fun k ↦ (mul_assoc (k : ℝ) (p k).toReal (1 - r k)).symm ▸ mul_le_mul_of_nonneg_left
      (pmf_weight_bounds hp0 (fun _ hm ↦ ⟨hr.one_sub_nonneg hm, hr.one_sub_le_one hm⟩) k).2
      (Nat.cast_nonneg k)) hmean).congr fun _ ↦ by ring
theorem tsum_deg_mul_one_sub_pmf {p : PMF ℕ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    (∑' j : ℕ, (j : ℝ) * (1 - r j) * (p j).toReal) = pmfMean p - expectedDegRemoval p r := by
  have hsub := hmean.tsum_sub (summable_expectedDegRemoval hp0 hmean hr)
  rw [← pmfMean_def, ← expectedDegRemoval_def] at hsub
  exact (tsum_congr fun j ↦ by ring).trans hsub
theorem expectedRemoval_le_expectedDegRemoval {p : PMF ℕ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    expectedRemoval p r ≤ expectedDegRemoval p r := by
  refine (summable_expectedRemoval hp0 hr).tsum_le_tsum (fun j ↦ ?_)
    (summable_expectedDegRemoval hp0 hmean hr)
  rcases eq_or_ne j 0 with rfl | hj; · simp [hp0]
  · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
    nlinarith [(pmf_weight_bounds hp0 (isRemovalSeq_iff.mp hr) j).1]
theorem expectedDegRemoval_nonneg {p : PMF ℕ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    0 ≤ expectedDegRemoval p r :=
  (expectedRemoval_nonneg hp0 hr).trans (expectedRemoval_le_expectedDegRemoval hp0 hmean hr)
theorem one_sub_expectedRemoval_le_pmfMean_sub {p : PMF ℕ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    1 - expectedRemoval p r ≤ pmfMean p - expectedDegRemoval p r := by
  rw [← tsum_one_sub_mul_pmf hp0 hr, ← tsum_deg_mul_one_sub_pmf hp0 hmean hr]
  refine (summable_one_sub_mul_pmf hp0 hr).tsum_le_tsum (fun j ↦ ?_)
    (summable_deg_mul_one_sub_pmf hp0 hmean hr)
  rcases eq_or_ne j 0 with rfl | hj; · simp [hp0]
  · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
    nlinarith [mul_nonneg (hr.one_sub_nonneg (Nat.one_le_iff_ne_zero.mpr hj))
      (ENNReal.toReal_nonneg (a := p j))]
theorem expectedDegRemoval_le_pmfMean {p : PMF ℕ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hr : IsRemovalSeq r) :
    expectedDegRemoval p r ≤ pmfMean p := by
  linarith [one_sub_expectedRemoval_le_pmfMean_sub hp0 hmean hr, expectedRemoval_le_one hp0 hr]
theorem exists_pos_one_sub_mul_pmf {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ} (hp0 : p 0 = 0)
    (h : IsAlphaSeq p α r) : ∃ i : ℕ, 1 ≤ i ∧ 0 < (1 - r i) * (p i).toReal := by
  by_contra! hall
  have hz : ∀ i : ℕ, (1 - r i) * (p i).toReal = 0 := fun i ↦ by
    rcases eq_or_ne i 0 with rfl | hi; · simp [hp0]
    · exact le_antisymm (hall i (Nat.one_le_iff_ne_zero.mpr hi))
        (mul_nonneg (h.isRemovalSeq.one_sub_nonneg (Nat.one_le_iff_ne_zero.mpr hi))
          ENNReal.toReal_nonneg)
  have hs := tsum_one_sub_mul_pmf hp0 h.isRemovalSeq
  simp [hz, h.expectedRemoval_eq] at hs; linarith [h.alpha_lt_one]

/-- Under `DegreeConditions`, $\sum_j r_j (n_j / n) \to \mathbb{E}[r_D]$ for every removal
sequence `r`. -/
theorem DegreeConditions.tendsto_empiricalRemoval {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {d : ∀ n, V n → ℕ} {p : PMF ℕ} (hc : DegreeConditions d p) {r : ℕ → ℝ} (hr : IsRemovalSeq r) :
    Tendsto (fun n ↦ ∑' j : ℕ, r j * empiricalDegreeProp (d n) j) atTop
      (𝓝 (expectedRemoval p r)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hlim : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, (p i).toReal) atTop (𝓝 1) := by
    simpa [tsum_pmf_toReal p] using (summable_pmf_toReal p).hasSum.tendsto_sum_nat
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 4) (by linarith)
  let N := max N0 1
  have hN1 : 1 ≤ N := le_max_right N0 1
  have htail_p : 1 - ∑ i ∈ Finset.range N, (p i).toReal < ε / 4 := by
    have hd := hN0 N (le_max_left N0 1); rw [Real.dist_eq, abs_lt] at hd; linarith
  have hfin_r : Tendsto (fun n ↦ ∑ i ∈ Finset.range N, r i * empiricalDegreeProp (d n) i) atTop
      (𝓝 (∑ i ∈ Finset.range N, (p i).toReal * r i)) := by
    simpa [mul_comm (r _)] using
      tendsto_finsetSum (Finset.range N) fun i _ ↦ (hc.tendsto_prop_all i).const_mul (r i)
  have hfin_1 : Tendsto (fun n ↦ ∑ i ∈ Finset.range N, empiricalDegreeProp (d n) i) atTop
      (𝓝 (∑ i ∈ Finset.range N, (p i).toReal)) :=
    tendsto_finsetSum _ fun i _ ↦ hc.tendsto_prop_all i
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hc.eventually_card_pos.and <|
    (hfin_r.eventually (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 4))).and
      (hfin_1.eventually (lt_mem_nhds (by linarith : 1 - ε / 2 < ∑ i ∈ Finset.range N,
        (p i).toReal))))
  refine ⟨M, fun n hn ↦ ?_⟩; rcases hM n hn with ⟨hcard, hdist_r, hgt_1⟩
  have : Nonempty (V n) := Fintype.card_pos_iff.mp hcard
  have hsplit_n := (summable_mul_empiricalDegreeProp (d n) r).sum_add_tsum_nat_add N
  have htn_nn : 0 ≤ ∑' i : ℕ, r (i + N) * empiricalDegreeProp (d n) (i + N) :=
    tsum_nonneg fun i ↦ mul_nonneg (hr.nonneg (by omega)) (empiricalDegreeProp_nonneg _ _)
  have htn_le : (∑' i : ℕ, r (i + N) * empiricalDegreeProp (d n) (i + N)) ≤
      1 - ∑ i ∈ Finset.range N, empiricalDegreeProp (d n) i := by
    have hsum1 : Summable (fun j : ℕ ↦ empiricalDegreeProp (d n) j) := by
      simpa using summable_mul_empiricalDegreeProp (d n) (fun _ ↦ 1)
    have hsplit_1 := hsum1.sum_add_tsum_nat_add N
    have hle := ((summable_nat_add_iff N).mpr
        (summable_mul_empiricalDegreeProp (d n) r)).tsum_le_tsum
      (fun i ↦ mul_le_of_le_one_left (empiricalDegreeProp_nonneg _ _) (hr.le_one (by omega)))
      ((summable_nat_add_iff N).mpr hsum1)
    linarith [tsum_empiricalDegreeProp (d n)]
  have hsplit_p := (summable_expectedRemoval hc.p_zero hr).sum_add_tsum_nat_add N
  have hsplit_p1 := (summable_pmf_toReal p).sum_add_tsum_nat_add N
  have htp_nn : 0 ≤ ∑' i : ℕ, (p (i + N)).toReal * r (i + N) :=
    tsum_nonneg fun i ↦ mul_nonneg ENNReal.toReal_nonneg (hr.nonneg (by omega))
  have htp_le : (∑' i : ℕ, (p (i + N)).toReal * r (i + N)) ≤
      1 - ∑ i ∈ Finset.range N, (p i).toReal := by
    have hle := ((summable_nat_add_iff N).mpr (summable_expectedRemoval hc.p_zero hr)).tsum_le_tsum
      (fun i ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (hr.le_one (by omega)))
      ((summable_nat_add_iff N).mpr (summable_pmf_toReal p))
    linarith [tsum_pmf_toReal p]
  rw [Real.dist_eq, abs_lt] at hdist_r
  rw [Real.dist_eq, ← hsplit_n, expectedRemoval_def, ← hsplit_p, abs_lt]
  constructor <;> linarith

theorem DegreeConditions.tendsto_empiricalRemoval_of_isAlphaSeq {V : ℕ → Type*}
    [∀ n, Fintype (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} (hc : DegreeConditions d p) {α : ℝ}
    {r : ℕ → ℝ} (hr : IsAlphaSeq p α r) :
    Tendsto (fun n ↦ ∑' j : ℕ, r j * empiricalDegreeProp (d n) j) atTop (𝓝 α) :=
  hr.expectedRemoval_eq ▸ hc.tendsto_empiricalRemoval hr.isRemovalSeq

/-- The $\boldsymbol{r}$-set $S(\boldsymbol{r})$ of sequences of removal sequences converging
componentwise to `r` on positive degrees. -/
def rSet (r : ℕ → ℝ) : Set (ℕ → ℕ → ℝ) :=
  {rn | (∀ n, IsRemovalSeq (rn n)) ∧ ∀ i : ℕ, 1 ≤ i → Tendsto (fun n ↦ rn n i) atTop (𝓝 (r i))}
@[simp] theorem mem_rSet_iff {r : ℕ → ℝ} {rn : ℕ → ℕ → ℝ} :
    rn ∈ rSet r ↔
      (∀ n, IsRemovalSeq (rn n)) ∧ ∀ i : ℕ, 1 ≤ i → Tendsto (fun n ↦ rn n i) atTop (𝓝 (r i)) := by
  unfold rSet; rfl
theorem const_mem_rSet {r : ℕ → ℝ} (hr : IsRemovalSeq r) : (fun _ : ℕ ↦ r) ∈ rSet r :=
  mem_rSet_iff.mpr ⟨fun _ ↦ hr, fun _ _ ↦ tendsto_const_nhds⟩

/-! ### 3. Degree Centrality Quantiles and Top/Bottom Removal Sequences -/

/-- Strict lower tail probability $\mathbb{P}(D < l) = \sum_{j < l} p_j$. -/
noncomputable def probLt (p : PMF ℕ) (l : ℕ) : ℝ := ∑ j ∈ Finset.range l, (p j).toReal
theorem probLt_def (p : PMF ℕ) (l : ℕ) : probLt p l = ∑ j ∈ Finset.range l, (p j).toReal := by
  unfold probLt; rfl
/-- Weak lower tail probability $\mathbb{P}(D \le l) = \sum_{j \le l} p_j$. -/
noncomputable def probLe (p : PMF ℕ) (l : ℕ) : ℝ := ∑ j ∈ Finset.range (l + 1), (p j).toReal
theorem probLe_def (p : PMF ℕ) (l : ℕ) : probLe p l = ∑ j ∈ Finset.range (l + 1), (p j).toReal := by
  unfold probLe; rfl
/-- Strict upper tail probability $\mathbb{P}(D > k) = 1 - \mathbb{P}(D \le k)$. -/
noncomputable def probGt (p : PMF ℕ) (k : ℕ) : ℝ := 1 - probLe p k
theorem probGt_def (p : PMF ℕ) (k : ℕ) : probGt p k = 1 - probLe p k := by unfold probGt; rfl
/-- Weak upper tail probability $\mathbb{P}(D \ge k) = 1 - \mathbb{P}(D < k)$. -/
noncomputable def probGe (p : PMF ℕ) (k : ℕ) : ℝ := 1 - probLt p k
theorem probGe_def (p : PMF ℕ) (k : ℕ) : probGe p k = 1 - probLt p k := by unfold probGe; rfl
theorem probLe_eq_probLt_add (p : PMF ℕ) (k : ℕ) : probLe p k = probLt p k + (p k).toReal :=
  Finset.sum_range_succ _ k
theorem probGe_eq_probGt_add (p : PMF ℕ) (k : ℕ) : probGe p k = probGt p k + (p k).toReal := by
  rw [probGe_def, probGt_def, probLe_eq_probLt_add]; ring
theorem probGt_eq_tsum (p : PMF ℕ) (k : ℕ) :
    probGt p k = ∑' j : ℕ, if k < j then (p j).toReal else 0 := by
  have hsplit := (summable_pmf_toReal p).sum_add_tsum_nat_add (k + 1)
  rw [tsum_pmf_toReal p] at hsplit
  have hs : Summable (fun j : ℕ ↦ if k < j then (p j).toReal else 0) :=
    Summable.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity)
      (fun j ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
      (summable_pmf_toReal p)
  have hs2 := hs.sum_add_tsum_nat_add (k + 1)
  have h0 : ∑ j ∈ Finset.range (k + 1), (if k < j then (p j).toReal else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr (by rw [Finset.mem_range] at hj; omega)
  rw [h0, zero_add] at hs2
  have htail : (∑' i : ℕ, (p (i + (k + 1))).toReal) =
      ∑' j : ℕ, if k < j then (p j).toReal else 0 :=
    (tsum_congr fun i ↦ (ite_eq_left_iff.mpr fun h ↦ by omega).symm).trans hs2
  rw [probGt_def, probLe_def]; linarith

/-- Top $\alpha$-quantile $k_\alpha$ with
$\mathbb{P}(D > k_\alpha) < \alpha \le \mathbb{P}(D \ge k_\alpha)$. -/
noncomputable def topAlphaQuantile (p : PMF ℕ) (α : ℝ) : ℕ := sInf {k : ℕ | 1 - α < probLe p k}
theorem topAlphaQuantile_def (p : PMF ℕ) (α : ℝ) :
    topAlphaQuantile p α = sInf {k : ℕ | 1 - α < probLe p k} := by unfold topAlphaQuantile; rfl
/-- Bottom $\alpha$-quantile $l_\alpha$ with
$\mathbb{P}(D < l_\alpha) < \alpha \le \mathbb{P}(D \le l_\alpha)$. -/
noncomputable def bottomAlphaQuantile (p : PMF ℕ) (α : ℝ) : ℕ := sInf {l : ℕ | α ≤ probLe p l}
theorem bottomAlphaQuantile_def (p : PMF ℕ) (α : ℝ) :
    bottomAlphaQuantile p α = sInf {l : ℕ | α ≤ probLe p l} := by unfold bottomAlphaQuantile; rfl

private lemma exists_probLe_gt (p : PMF ℕ) {c : ℝ} (hc : c < 1) : ∃ k : ℕ, c < probLe p k := by
  have hlim : Tendsto (fun k ↦ probLe p k) atTop (𝓝 1) := (tendsto_add_atTop_iff_nat 1).mpr
    (by simpa [probLe_def, tsum_pmf_toReal p] using
      (summable_pmf_toReal p).hasSum.tendsto_sum_nat)
  exact (hlim.eventually (lt_mem_nhds hc)).exists

/-- Defining inequalities and positive point mass at `topAlphaQuantile p α`. -/
theorem topAlphaQuantile_spec {p : PMF ℕ} {α : ℝ} (hp0 : p 0 = 0) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    1 ≤ topAlphaQuantile p α ∧ probGt p (topAlphaQuantile p α) < α ∧
      α ≤ probGe p (topAlphaQuantile p α) ∧ 0 < (p (topAlphaQuantile p α)).toReal := by
  obtain ⟨k0, hk0_gt⟩ := exists_probLe_gt p (by linarith [hα.1] : 1 - α < 1)
  have hmem : 1 - α < probLe p (topAlphaQuantile p α) :=
    Nat.sInf_mem (s := {k : ℕ | 1 - α < probLe p k}) ⟨k0, hk0_gt⟩
  have hk0 : topAlphaQuantile p α ≠ 0 := fun h0 ↦ by
    rw [h0, probLe_def, Finset.sum_range_one, hp0, ENNReal.toReal_zero] at hmem; linarith [hα.2]
  have hk1 : 1 ≤ topAlphaQuantile p α := Nat.one_le_iff_ne_zero.mpr hk0
  have hprev : probLe p (topAlphaQuantile p α - 1) ≤ 1 - α := by
    by_contra! h; exact (Nat.sub_lt hk1 zero_lt_one).not_ge (Nat.sInf_le h)
  have hlt_eq : probLt p (topAlphaQuantile p α) = probLe p (topAlphaQuantile p α - 1) := by
    rw [probLt_def, probLe_def, Nat.sub_add_cancel hk1]
  have hgt : probGt p (topAlphaQuantile p α) < α := by rw [probGt_def]; linarith
  have hge : α ≤ probGe p (topAlphaQuantile p α) := by rw [probGe_def, hlt_eq]; linarith
  exact ⟨hk1, hgt, hge, by linarith [probGe_eq_probGt_add p (topAlphaQuantile p α)]⟩
theorem topAlphaQuantile_unique {p : PMF ℕ} {α : ℝ} (hp0 : p 0 = 0) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {k : ℕ} (hgt : probGt p k < α) (hge : α ≤ probGe p k) : k = topAlphaQuantile p α := by
  obtain ⟨_, hgt0, hge0, _⟩ := topAlphaQuantile_spec hp0 hα
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hm := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlt)
      fun i _ _ ↦ ENNReal.toReal_nonneg (a := p i)
    rw [← probLe_def, ← probLt_def] at hm; rw [probGt_def] at hgt; rw [probGe_def] at hge0; linarith
  · have hm := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlt)
      fun i _ _ ↦ ENNReal.toReal_nonneg (a := p i)
    rw [← probLe_def, ← probLt_def] at hm; rw [probGt_def] at hgt0; rw [probGe_def] at hge; linarith

/-- Defining inequalities and positive point mass at `bottomAlphaQuantile p α`. -/
theorem bottomAlphaQuantile_spec {p : PMF ℕ} {α : ℝ} (hp0 : p 0 = 0)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    1 ≤ bottomAlphaQuantile p α ∧ probLt p (bottomAlphaQuantile p α) < α ∧
      α ≤ probLe p (bottomAlphaQuantile p α) ∧ 0 < (p (bottomAlphaQuantile p α)).toReal := by
  obtain ⟨k, hk⟩ := exists_probLe_gt p hα.2
  have hmem : α ≤ probLe p (bottomAlphaQuantile p α) :=
    Nat.sInf_mem (s := {l : ℕ | α ≤ probLe p l}) ⟨k, hk.le⟩
  have hl0 : bottomAlphaQuantile p α ≠ 0 := fun h0 ↦ by
    rw [h0, probLe_def, Finset.sum_range_one, hp0, ENNReal.toReal_zero] at hmem; linarith [hα.1]
  have hl1 : 1 ≤ bottomAlphaQuantile p α := Nat.one_le_iff_ne_zero.mpr hl0
  have hprev : probLe p (bottomAlphaQuantile p α - 1) < α := by
    by_contra! h; exact (Nat.sub_lt hl1 zero_lt_one).not_ge (Nat.sInf_le h)
  have hlt : probLt p (bottomAlphaQuantile p α) < α := by
    rwa [probLt_def, ← Nat.sub_add_cancel hl1, ← probLe_def]
  exact ⟨hl1, hlt, hmem, by linarith [probLe_eq_probLt_add p (bottomAlphaQuantile p α)]⟩
theorem bottomAlphaQuantile_unique {p : PMF ℕ} {α : ℝ} (hp0 : p 0 = 0)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {l : ℕ} (hlt : probLt p l < α) (hle : α ≤ probLe p l) :
    l = bottomAlphaQuantile p α := by
  obtain ⟨_, hlt0, hle0, _⟩ := bottomAlphaQuantile_spec hp0 hα
  by_contra hne; rcases lt_or_gt_of_ne hne with h | h
  · have hm := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
      fun i _ _ ↦ ENNReal.toReal_nonneg (a := p i)
    rw [← probLe_def, ← probLt_def] at hm; linarith
  · have hm := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
      fun i _ _ ↦ ENNReal.toReal_nonneg (a := p i)
    rw [← probLe_def, ← probLt_def] at hm; linarith

/-- Top $\alpha$-removal sequence $\bar{\boldsymbol{r}}(\alpha)$. -/
noncomputable def topRemovalSeq (p : PMF ℕ) (α : ℝ) (j : ℕ) : ℝ :=
  if j < topAlphaQuantile p α then 0 else if j = topAlphaQuantile p α then
    (α - probGt p (topAlphaQuantile p α)) / (p (topAlphaQuantile p α)).toReal else 1
theorem topRemovalSeq_def (p : PMF ℕ) (α : ℝ) : topRemovalSeq p α = fun j : ℕ ↦
    if j < topAlphaQuantile p α then 0 else if j = topAlphaQuantile p α then
      (α - probGt p (topAlphaQuantile p α)) / (p (topAlphaQuantile p α)).toReal else 1 := by
  unfold topRemovalSeq; rfl
@[simp] theorem topRemovalSeq_apply (p : PMF ℕ) (α : ℝ) (j : ℕ) : topRemovalSeq p α j =
    if j < topAlphaQuantile p α then 0 else if j = topAlphaQuantile p α then
      (α - probGt p (topAlphaQuantile p α)) / (p (topAlphaQuantile p α)).toReal else 1 := by
  unfold topRemovalSeq; rfl
/-- Bottom $\alpha$-removal sequence $\underline{\boldsymbol{r}}(\alpha)$. -/
noncomputable def bottomRemovalSeq (p : PMF ℕ) (α : ℝ) (j : ℕ) : ℝ :=
  if j < bottomAlphaQuantile p α then 1 else if j = bottomAlphaQuantile p α then
    (α - probLt p (bottomAlphaQuantile p α)) / (p (bottomAlphaQuantile p α)).toReal else 0
theorem bottomRemovalSeq_def (p : PMF ℕ) (α : ℝ) : bottomRemovalSeq p α = fun j : ℕ ↦
    if j < bottomAlphaQuantile p α then 1 else if j = bottomAlphaQuantile p α then
      (α - probLt p (bottomAlphaQuantile p α)) / (p (bottomAlphaQuantile p α)).toReal else 0 := by
  unfold bottomRemovalSeq; rfl
@[simp] theorem bottomRemovalSeq_apply (p : PMF ℕ) (α : ℝ) (j : ℕ) : bottomRemovalSeq p α j =
    if j < bottomAlphaQuantile p α then 1 else if j = bottomAlphaQuantile p α then
      (α - probLt p (bottomAlphaQuantile p α)) / (p (bottomAlphaQuantile p α)).toReal else 0 := by
  unfold bottomRemovalSeq; rfl

/-- The top $\alpha$-removal sequence $\bar{\boldsymbol{r}}(\alpha)$ is an $\alpha$-sequence. -/
theorem isAlphaSeq_topRemovalSeq {p : PMF ℕ} {α : ℝ} (hp0 : p 0 = 0)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) : IsAlphaSeq p α (topRemovalSeq p α) := by
  obtain ⟨_, hgt, hge, hpk⟩ := topAlphaQuantile_spec hp0 hα; set k := topAlphaQuantile p α
  have hr : IsRemovalSeq (topRemovalSeq p α) := isRemovalSeq_iff.mpr fun j _ ↦ by
    rw [topRemovalSeq_apply]; split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨div_nonneg (by linarith) hpk.le,
        (div_le_one hpk).mpr (by linarith [probGe_eq_probGt_add p k])⟩
    · exact ⟨zero_le_one, le_rfl⟩
  refine isAlphaSeq_iff.mpr ⟨hα, hr, ?_⟩
  rw [expectedRemoval_def, ← (summable_expectedRemoval hp0 hr).sum_add_tsum_nat_add (k + 1),
    Finset.sum_range_succ]
  have hlow : ∑ j ∈ Finset.range k, (p j).toReal * topRemovalSeq p α j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [k, Finset.mem_range.mp hj]
  have hmid : (p k).toReal * topRemovalSeq p α k = α - probGt p k := by
    simp [k, mul_div_cancel₀ _ hpk.ne']
  have hhigh : (∑' i : ℕ, (p (i + (k + 1))).toReal * topRemovalSeq p α (i + (k + 1))) =
      probGt p k := by
    have h1 := (summable_pmf_toReal p).sum_add_tsum_nat_add (k + 1); rw [tsum_pmf_toReal p] at h1
    have hc : (∑' i : ℕ, (p (i + (k + 1))).toReal * topRemovalSeq p α (i + (k + 1))) =
        ∑' i : ℕ, (p (i + (k + 1))).toReal := tsum_congr fun i ↦ by
      rw [topRemovalSeq_apply]; split_ifs <;> [omega; omega; exact mul_one _]
    rw [hc, probGt_def, probLe_def]; linarith
  linarith

/-- The bottom $\alpha$-removal sequence $\underline{\boldsymbol{r}}(\alpha)$ is an
$\alpha$-sequence. -/
theorem isAlphaSeq_bottomRemovalSeq {p : PMF ℕ} {α : ℝ} (hp0 : p 0 = 0)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) : IsAlphaSeq p α (bottomRemovalSeq p α) := by
  obtain ⟨_, hlt, hle, hpl⟩ := bottomAlphaQuantile_spec hp0 hα; set l := bottomAlphaQuantile p α
  have hr : IsRemovalSeq (bottomRemovalSeq p α) := isRemovalSeq_iff.mpr fun j _ ↦ by
    rw [bottomRemovalSeq_apply]; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨div_nonneg (by linarith) hpl.le,
        (div_le_one hpl).mpr (by linarith [probLe_eq_probLt_add p l])⟩
    · exact ⟨le_rfl, zero_le_one⟩
  refine isAlphaSeq_iff.mpr ⟨hα, hr, ?_⟩
  rw [expectedRemoval_def, tsum_eq_sum (s := Finset.range (l + 1)) fun j hj ↦ by
    rw [Finset.mem_range, not_lt] at hj
    rw [bottomRemovalSeq_apply]; split_ifs <;> [omega; omega; exact mul_zero _],
    Finset.sum_range_succ]
  have hlow : ∑ j ∈ Finset.range l, (p j).toReal * bottomRemovalSeq p α j = probLt p l :=
    Finset.sum_congr rfl fun j hj ↦ by simp [l, Finset.mem_range.mp hj]
  have hmid : (p l).toReal * bottomRemovalSeq p α l = α - probLt p l := by
    simp [l, mul_div_cancel₀ _ hpl.ne']
  linarith

/-- Equivalence of `1 < nuENNReal p (topRemovalSeq p α)` and `1 < nuReal p (topRemovalSeq p α)`
without second-moment assumptions. -/
theorem one_lt_nuENNReal_topRemovalSeq_iff {p : PMF ℕ} {α : ℝ} (hp0 : p 0 = 0)
    (hmean : Summable (fun j : ℕ ↦ (j : ℝ) * (p j).toReal)) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (1 : ℝ≥0∞) < nuENNReal p (topRemovalSeq p α) ↔ 1 < nuReal p (topRemovalSeq p α) :=
  one_lt_nuENNReal_iff hp0 hmean (isAlphaSeq_topRemovalSeq hp0 hα).isRemovalSeq <|
    summable_nu_term_of_eventually_eq_one <| by
      filter_upwards [eventually_gt_atTop (topAlphaQuantile p α)] with j hj
      rw [topRemovalSeq_apply]; split_ifs <;> [omega; omega; rfl]

end Papers.arxiv_2303_16596

end
