module

/- Source paper attribution (adapted work):
   Adapted from: Gabriela Ileana Sebe, Dan Lascu, and Bilel Selmi,
   "On the Extreme Value Behavior of vartheta-Expansions" (preprint TeX:
   "Some extreme value theory for theta-expansions", G. I. Sebe and D. Lascu),
   arXiv:2309.12654, https://arxiv.org/abs/2309.12654.
   Copyright (c) 2023-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2309_12654.Cylinders

import PaperLib.Analysis.SpecificLimits.KummerRaabe
import Mathlib.Analysis.PSeries

/-!
# Borel--Bernstein Theorem for $\theta$-Expansions

Formalization of Section 3 (`th.B-B` and `cor.3.2`) of Sebe, Lascu, and Selmi
(`arXiv:2309.12654`) on top of `Papers.«arxiv-2309.12654».Cylinders`:

1. **Borel--Bernstein set and domain bridges**: `thetaBorelBernsteinSet m φ`, measurability,
   monotonicity in `φ`, exact coincidence with the `[0, thetaParam m]` and `(0, thetaParam m)`
   $\limsup$ loci when `∀ n, 1 ≤ n → 0 < φ n`, and `a.e.` equivalence with the
   `paperIrrationalSet m` locus under `thetaLebesgueMeasure m` and `thetaGaussMeasure m`.
2. **Borel--Bernstein zero--one law**: convergent half
   (`thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_zero`), divergent half
   (`thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_one`), dichotomy, `iff` characterizations,
   `paperIrrationalSet m` and `[0, thetaParam m]` formulations, `thetaGaussMeasure m` transfers,
   and almost-everywhere asymptotic statements.
3. **Logarithmic growth corollary**: Bertrand-series divergence and convergence helpers
   (`not_summable_one_div_nat_mul_log`, `summable_one_div_nat_mul_log_rpow`) via `KummerRaabe`,
   and the sharp simultaneous almost-everywhere growth dichotomy (`theta_borelBernstein_log_cor`)
   under `thetaLebesgueMeasure m`, `thetaGaussMeasure m`, and
   `volume.restrict (Icc 0 (thetaParam m))`, plus single-`ε` corollaries.

## Main declarations (in `Papers.«arxiv-2309.12654».ThetaExpansion`)

- `thetaBorelBernsteinSet`,
  `thetaBorelBernsteinSet_def`,
  `mem_thetaBorelBernsteinSet_iff`,
  `measurableSet_thetaBorelBernsteinSet`,
  `thetaBorelBernsteinSet_antitone`,
  `thetaBorelBernsteinSet_eq_Icc`,
  `paperIrrationalSet_borelBernstein_ae_eq`.
- `thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_zero`,
  `thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_one`,
  `thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_zero_or_one`,
  `thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_zero_iff`,
  `thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_one_iff`,
  `thetaGaussMeasure_thetaBorelBernsteinSet_eq_zero_iff`,
  `thetaGaussMeasure_thetaBorelBernsteinSet_eq_one_iff`,
  `ae_eventually_thetaDigit_le_of_summable`,
  `ae_frequently_lt_thetaDigit_of_not_summable`.
- `not_summable_one_div_nat_mul_log`,
  `summable_one_div_nat_mul_log_rpow`,
  `theta_borelBernstein_log_cor`,
  `theta_borelBernstein_log_cor_thetaGaussMeasure`,
  `theta_borelBernstein_log_cor_volume`.

## Source correspondence

- `main.tex` (Section 3, lines 299--408):
  - Theorem `th.B-B`:
    `thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_zero`,
    `thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_one`,
    `thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_zero_iff`,
    `thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_one_iff`.
  - Corollary `cor.3.2`: `theta_borelBernstein_log_cor` and
    its `thetaGaussMeasure`
    and `volume.restrict` counterparts.

-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2309_12654.ThetaExpansion

/-! ### 1. Borel--Bernstein Set and Basic API -/

section BorelBernsteinSet

/-- The Borel--Bernstein $\limsup$ set of points $x \in \Omega_\theta$ satisfying
`φ n < (thetaDigit m x n : ℝ)` for infinitely many $n \in \mathbb{N}_+$. -/
noncomputable def thetaBorelBernsteinSet (m : ℕ) (φ : ℕ → ℝ) : Set ℝ :=
  {x ∈ thetaIrrationalSet m | ∃ᶠ n : ℕ in atTop, φ n < (thetaDigit m x n : ℝ)}

/-- Definitional unfolding of `thetaBorelBernsteinSet`. -/
theorem thetaBorelBernsteinSet_def (m : ℕ) (φ : ℕ → ℝ) : thetaBorelBernsteinSet m φ =
    {x ∈ thetaIrrationalSet m | ∃ᶠ n : ℕ in atTop, φ n < (thetaDigit m x n : ℝ)} := rfl
/-- Membership characterization for
`thetaBorelBernsteinSet`. -/
@[simp, grind =] theorem mem_thetaBorelBernsteinSet_iff {m : ℕ} {φ : ℕ → ℝ} {x : ℝ} :
    x ∈ thetaBorelBernsteinSet m φ ↔
      x ∈ thetaIrrationalSet m ∧ ∃ᶠ n : ℕ in atTop, φ n < (thetaDigit m x n : ℝ) := Iff.rfl
/-- Every point of `thetaBorelBernsteinSet m φ` lies in `thetaIrrationalSet m`. -/
theorem thetaBorelBernsteinSet_subset_thetaIrrationalSet (m : ℕ) (φ : ℕ → ℝ) :
    thetaBorelBernsteinSet m φ ⊆ thetaIrrationalSet m := fun _ hx ↦ hx.1
/-- Every point of `thetaBorelBernsteinSet m φ` lies in `(0, thetaParam m)`. -/
theorem thetaBorelBernsteinSet_subset_Ioo (m : ℕ) (φ : ℕ → ℝ) :
    thetaBorelBernsteinSet m φ ⊆ Ioo (0 : ℝ) (thetaParam m) := fun _ hx ↦ hx.1.1
/-- Every point of `thetaBorelBernsteinSet m φ` lies in `[0, thetaParam m]`. -/
theorem thetaBorelBernsteinSet_subset_Icc (m : ℕ) (φ : ℕ → ℝ) :
    thetaBorelBernsteinSet m φ ⊆ Icc (0 : ℝ) (thetaParam m) :=
  (thetaBorelBernsteinSet_subset_Ioo m φ).trans Ioo_subset_Icc_self
/-- Borel measurability of `thetaBorelBernsteinSet m φ`. -/
theorem measurableSet_thetaBorelBernsteinSet (m : ℕ) (φ : ℕ → ℝ) :
    MeasurableSet (thetaBorelBernsteinSet m φ) := by
  have heq : thetaBorelBernsteinSet m φ = thetaIrrationalSet m ∩
      ⋂ N : ℕ, ⋃ n ∈ Ici N, {x : ℝ | φ n < (thetaDigit m x n : ℝ)} := by
    ext x; simp only [mem_thetaBorelBernsteinSet_iff, mem_inter_iff, mem_iInter, mem_iUnion,
      mem_Ici, mem_ofPred_eq, exists_prop, frequently_atTop]
  rw [heq]; refine (measurableSet_thetaIrrationalSet m).inter <|
    MeasurableSet.iInter fun _ ↦ MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ ?_
  exact measurableSet_lt measurable_const
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_thetaDigit m n))
/-- Eventual monotonicity (antitonicity): if `φ n ≤ ψ n` eventually, then
`thetaBorelBernsteinSet m ψ ⊆ thetaBorelBernsteinSet m φ`. -/
theorem thetaBorelBernsteinSet_subset_of_eventually_le {m : ℕ} {φ ψ : ℕ → ℝ}
    (h : ∀ᶠ n : ℕ in atTop, φ n ≤ ψ n) :
    thetaBorelBernsteinSet m ψ ⊆ thetaBorelBernsteinSet m φ := fun _ ⟨hx, hf⟩ ↦
  ⟨hx, (hf.and_eventually h).mono fun _ ⟨hlt, hle⟩ ↦ hle.trans_lt hlt⟩
/-- Antitonicity of `thetaBorelBernsteinSet m` in the threshold function `φ`. -/
theorem thetaBorelBernsteinSet_antitone (m : ℕ) : Antitone (thetaBorelBernsteinSet m) :=
  fun _ _ hle ↦ thetaBorelBernsteinSet_subset_of_eventually_le (Eventually.of_forall hle)
/-- Eventual congruence of `thetaBorelBernsteinSet m` under `φ =ᶠ[atTop] ψ`. -/
theorem thetaBorelBernsteinSet_congr_eventually {m : ℕ} {φ ψ : ℕ → ℝ}
    (h : ∀ᶠ n : ℕ in atTop, φ n = ψ n) : thetaBorelBernsteinSet m φ = thetaBorelBernsteinSet m ψ :=
  Subset.antisymm (thetaBorelBernsteinSet_subset_of_eventually_le (h.mono fun _ h ↦ h.ge))
    (thetaBorelBernsteinSet_subset_of_eventually_le (h.mono fun _ h ↦ h.le))
private lemma thetaMap_at_thetaParam {m : ℕ} (hm : 1 ≤ m) : thetaMap m (thetaParam m) = 0 := by
  rw [thetaMap_eq_mul_genGaussMap_div hm, div_self (thetaParam_ne_zero hm),
    GenContFract.genGaussMap_def, div_one, ← Int.cast_natCast m, Int.fract_intCast, mul_zero]
/-- For `1 ≤ m` and `2 ≤ n`, the `n`-th $\theta$-expansion digit at `thetaParam m` vanishes. -/
theorem thetaDigit_at_thetaParam {m : ℕ} (hm : 1 ≤ m) {n : ℕ} (hn : 2 ≤ n) :
    thetaDigit m (thetaParam m) n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 2 = (k + 1) + 1 by omega, thetaDigit_succ, Function.iterate_succ_apply,
    thetaMap_at_thetaParam hm, Function.iterate_fixed (thetaMap_zero m) k, zero_mul, inv_zero,
    Int.floor_zero, Int.toNat_zero]

private lemma thetaDigit_eventually_zero_of_notMem_thetaIrrationalSet {m : ℕ} (hm : 1 ≤ m)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (thetaParam m)) (hnot : x ∉ thetaIrrationalSet m) :
    ∀ᶠ n : ℕ in atTop, thetaDigit m x n = 0 := by
  by_cases hx0 : x = 0
  · subst hx0; exact Eventually.of_forall fun n ↦ thetaDigit_at_zero m n
  by_cases hxθ : x = thetaParam m
  · subst hxθ; exact eventually_atTop.mpr ⟨2, fun _ hn ↦ thetaDigit_at_thetaParam hm hn⟩
  have hxIoo : x ∈ Ioo (0 : ℝ) (thetaParam m) :=
    ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hxθ⟩
  have hnot_all : ¬ ∀ n : ℕ, (thetaMap m)^[n] x ≠ 0 := fun hall ↦
    hnot ((thetaIrrationalSet_iff_forall_ne_zero hm hxIoo).mpr hall)
  push Not at hnot_all; obtain ⟨N, hN⟩ := hnot_all
  refine eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + (N + 1) = (k + N) + 1 by omega, thetaDigit_succ, Function.iterate_add_apply, hN,
    Function.iterate_fixed (thetaMap_zero m) k, zero_mul, inv_zero, Int.floor_zero,
    Int.toNat_zero]

/-- Exact set coincidence on `[0, thetaParam m]` when `φ n > 0` for all `n ≥ 1`. -/
theorem thetaBorelBernsteinSet_eq_Icc {m : ℕ} (hm : 1 ≤ m) {φ : ℕ → ℝ}
    (hφ : ∀ n, 1 ≤ n → 0 < φ n) :
    {x ∈ Icc (0 : ℝ) (thetaParam m) | ∃ᶠ n : ℕ in atTop, φ n < (thetaDigit m x n : ℝ)} =
      thetaBorelBernsteinSet m φ := by
  ext x; simp only [mem_ofPred_eq, mem_thetaBorelBernsteinSet_iff]
  refine ⟨fun ⟨hxIcc, hfreq⟩ ↦ ⟨?_, hfreq⟩,
    fun ⟨hxIrr, hfreq⟩ ↦ ⟨Ioo_subset_Icc_self hxIrr.1, hfreq⟩⟩
  by_contra hnot
  have hzero := thetaDigit_eventually_zero_of_notMem_thetaIrrationalSet hm hxIcc hnot
  have hbad : ∃ᶠ n : ℕ in atTop,
      1 ≤ n ∧ thetaDigit m x n = 0 ∧ φ n < (thetaDigit m x n : ℝ) :=
    (hfreq.and_eventually ((eventually_ge_atTop (1 : ℕ)).and hzero)).mono
      fun _ ⟨hlt, h1, h0⟩ ↦ ⟨h1, h0, hlt⟩
  obtain ⟨n, hn1, hn0, hlt⟩ := hbad.exists
  rw [hn0, Nat.cast_zero] at hlt; linarith [hφ n hn1]

/-- Exact set coincidence on `(0, thetaParam m)` when `φ n > 0` for all `n ≥ 1`. -/
theorem thetaBorelBernsteinSet_eq_Ioo {m : ℕ} (hm : 1 ≤ m) {φ : ℕ → ℝ}
    (hφ : ∀ n, 1 ≤ n → 0 < φ n) :
    {x ∈ Ioo (0 : ℝ) (thetaParam m) | ∃ᶠ n : ℕ in atTop, φ n < (thetaDigit m x n : ℝ)} =
      thetaBorelBernsteinSet m φ :=
  Subset.antisymm
    (by rw [← thetaBorelBernsteinSet_eq_Icc hm hφ]; exact fun _ ⟨hx, hf⟩ ↦
      ⟨Ioo_subset_Icc_self hx, hf⟩)
    fun _ ⟨hx, hf⟩ ↦ ⟨hx.1, hf⟩

/-- Exact set characterization of the `paperIrrationalSet m` $\limsup$ locus when `φ n > 0` for
all `n ≥ 1`. -/
theorem paperIrrationalSet_borelBernstein_eq_inter {m : ℕ} (hm : 1 ≤ m) {φ : ℕ → ℝ}
    (hφ : ∀ n, 1 ≤ n → 0 < φ n) :
    {x ∈ paperIrrationalSet m | ∃ᶠ n : ℕ in atTop, φ n < (thetaDigit m x n : ℝ)} =
      thetaBorelBernsteinSet m φ ∩ paperIrrationalSet m := by
  ext x; simp only [mem_ofPred_eq, mem_inter_iff]
  refine ⟨fun ⟨hxP, hf⟩ ↦ ⟨?_, hxP⟩, fun ⟨hxBB, hxP⟩ ↦ ⟨hxP, hxBB.2⟩⟩
  rw [← thetaBorelBernsteinSet_eq_Icc hm hφ]; exact ⟨Ioo_subset_Icc_self hxP.1, hf⟩

private lemma ae_eq_paperIrrationalSet_of_full {m : ℕ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h1 : μ (thetaIrrationalSet m) = 1)
    (h2 : μ (paperIrrationalSet m) = 1) (P : ℝ → Prop) :
    {x ∈ paperIrrationalSet m | P x} =ᵐ[μ] {x ∈ thetaIrrationalSet m | P x} := by
  have hae1 : ∀ᵐ x ∂μ, x ∈ thetaIrrationalSet m := by
    rw [ae_iff]; exact (prob_compl_eq_zero_iff (measurableSet_thetaIrrationalSet m)).mpr h1
  have hae2 : ∀ᵐ x ∂μ, x ∈ paperIrrationalSet m := by
    rw [ae_iff]; exact (prob_compl_eq_zero_iff (measurableSet_paperIrrationalSet m)).mpr h2
  filter_upwards [hae1, hae2] with _ hx1 hx2
  exact ⟨fun h ↦ ⟨hx1, h.2⟩, fun h ↦ ⟨hx2, h.2⟩⟩

/-- Almost-everywhere coincidence of the `paperIrrationalSet m` $\limsup$ locus and
`thetaBorelBernsteinSet m φ` under `thetaLebesgueMeasure m`. -/
theorem paperIrrationalSet_borelBernstein_ae_eq {m : ℕ} (hm : 1 ≤ m) (φ : ℕ → ℝ) :
    {x ∈ paperIrrationalSet m | ∃ᶠ n : ℕ in atTop, φ n < (thetaDigit m x n : ℝ)} =ᵐ[
      thetaLebesgueMeasure m] thetaBorelBernsteinSet m φ := by
  have hP := isProbabilityMeasure_thetaLebesgueMeasure hm
  exact ae_eq_paperIrrationalSet_of_full (thetaLebesgueMeasure_thetaIrrationalSet_eq_one hm)
    (thetaLebesgueMeasure_paperIrrationalSet_eq_one hm) _

/-- Almost-everywhere coincidence of the `paperIrrationalSet m` $\limsup$ locus and
`thetaBorelBernsteinSet m φ` under `thetaGaussMeasure m`. -/
theorem paperIrrationalSet_borelBernstein_ae_eq_thetaGaussMeasure {m : ℕ} (hm : 1 ≤ m)
    (φ : ℕ → ℝ) :
    {x ∈ paperIrrationalSet m | ∃ᶠ n : ℕ in atTop, φ n < (thetaDigit m x n : ℝ)} =ᵐ[
      thetaGaussMeasure m] thetaBorelBernsteinSet m φ := by
  have hP := isProbabilityMeasure_thetaGaussMeasure hm
  exact ae_eq_paperIrrationalSet_of_full (thetaGaussMeasure_thetaIrrationalSet_eq_one hm)
    (thetaGaussMeasure_paperIrrationalSet_eq_one hm) _

end BorelBernsteinSet

/-! ### 2. Borel--Bernstein Theorem (`th.B-B`) -/

section BorelBernsteinTheorem

private lemma tsum_inv_nat_add_sq_le {L : ℕ} (hL : 1 ≤ L) :
    (∑' j : ℕ, (1 : ℝ) / ((L + 1 + j : ℕ) : ℝ) ^ 2) ≤ 1 / (L : ℝ) := by
  have hs1 : Summable (fun j : ℕ ↦ (1 : ℝ) / ((L + 1 + j : ℕ) : ℝ) ^ 2) :=
    ((_root_.summable_nat_add_iff (L + 1)).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr
      fun j ↦ by rw [add_comm j (L + 1)]
  refine hs1.tsum_le_of_sum_le fun s ↦ ?_
  obtain ⟨N, hN⟩ := s.exists_nat_subset_range
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg hN
    fun j _ _ ↦ (by positivity : (0 : ℝ) ≤ (1 : ℝ) / ((L + 1 + j : ℕ) : ℝ) ^ 2)
  have hterm : ∀ j : ℕ, (1 : ℝ) / ((L + 1 + j : ℕ) : ℝ) ^ 2 ≤
      1 / ((L + j : ℕ) : ℝ) - 1 / ((L + j + 1 : ℕ) : ℝ) := fun j ↦ by
    have ha : (0 : ℝ) < ((L + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ L + j)
    have hb : (0 : ℝ) < ((L + j + 1 : ℕ) : ℝ) := by positivity
    rw [div_sub_div _ _ ha.ne' hb.ne',
      show (1 : ℝ) * ((L + j + 1 : ℕ) : ℝ) - ((L + j : ℕ) : ℝ) * 1 = 1 by push_cast; ring]
    refine one_div_le_one_div_of_le (mul_pos ha hb) ?_
    rw [show ((L + j + 1 : ℕ) : ℝ) = ((L + 1 + j : ℕ) : ℝ) by exact_mod_cast (by omega), sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : L + j ≤ L + 1 + j))
      (by positivity)
  have htel : (∑ j ∈ Finset.range N, (1 / ((L + j : ℕ) : ℝ) - 1 / ((L + j + 1 : ℕ) : ℝ))) =
      1 / (L : ℝ) - 1 / ((L + N : ℕ) : ℝ) := by
    simpa [add_assoc] using Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((L + k : ℕ) : ℝ)) N
  have hposN : (0 : ℝ) ≤ 1 / ((L + N : ℕ) : ℝ) := by positivity
  exact hsub.trans (by linarith [(Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq htel])

private lemma thetaLebesgueMeasure_real_digit_gt_le {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {c : ℝ}
    (hc : (m : ℝ) ≤ c) :
    (thetaLebesgueMeasure m).real {x ∈ thetaIrrationalSet m | c < (thetaDigit m x (n + 1) : ℝ)} ≤
      2 * ((m : ℝ) + 1) / c := by
  have hP := isProbabilityMeasure_thetaLebesgueMeasure hm
  have hcpos : 0 < c := lt_of_lt_of_le (Nat.cast_pos.mpr hm) hc
  let L : ℕ := ⌊c⌋₊
  have hL1 : 1 ≤ L := Nat.le_floor ((by exact_mod_cast hm : ((1 : ℕ) : ℝ) ≤ m).trans hc)
  have hLm : m ≤ L := Nat.le_floor hc
  let D : ℕ → Set ℝ := fun j ↦ {x ∈ thetaIrrationalSet m | thetaDigit m x (n + 1) = L + 1 + j}
  have hunion : {x ∈ thetaIrrationalSet m | c < (thetaDigit m x (n + 1) : ℝ)} = ⋃ j : ℕ, D j := by
    ext x; simp only [D, mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨thetaDigit m x (n + 1) - (L + 1), hx, by
        have := (Nat.floor_lt hcpos.le).mpr hlt; omega⟩,
      fun ⟨j, hx, heq⟩ ↦ ⟨hx, (Nat.floor_lt hcpos.le).mp (by omega)⟩⟩
  have hdisj : Pairwise (Disjoint on D) := fun _ _ hne ↦ by
    change Disjoint (D _) (D _); rw [disjoint_left]; rintro _ ⟨_, h1⟩ ⟨_, h2⟩; exact hne (by omega)
  have hmeas : ∀ j : ℕ, MeasurableSet (D j) := fun j ↦ (measurableSet_thetaIrrationalSet m).inter
    ((measurable_thetaDigit m (n + 1)) (measurableSet_singleton (L + 1 + j)))
  have hreal_eq : (thetaLebesgueMeasure m).real
        {x ∈ thetaIrrationalSet m | c < (thetaDigit m x (n + 1) : ℝ)} =
      ∑' j : ℕ, (thetaLebesgueMeasure m).real (D j) := by
    rw [hunion, measureReal_def, measure_iUnion hdisj hmeas,
      ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)]; rfl
  have hsum_lhs : Summable fun j : ℕ ↦ (thetaLebesgueMeasure m).real (D j) :=
    ENNReal.summable_toReal <| by rw [← measure_iUnion hdisj hmeas]; exact measure_ne_top _ _
  have hsum_rhs : Summable fun j : ℕ ↦ ((m : ℝ) + 1) / ((L + 1 + j : ℕ) : ℝ) ^ 2 :=
    (((_root_.summable_nat_add_iff (L + 1)).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left ((m : ℝ) + 1)).congr
        fun j ↦ by rw [mul_one_div, add_comm j (L + 1)]
  have hpt : ∀ j : ℕ, (thetaLebesgueMeasure m).real (D j) ≤
      ((m : ℝ) + 1) / ((L + 1 + j : ℕ) : ℝ) ^ 2 := fun j ↦
    (thetaLebesgueMeasure_real_thetaDigit_eq_bounds hm n (by omega : m ≤ L + 1 + j)).2.le
  have hfac : (∑' j : ℕ, ((m : ℝ) + 1) / ((L + 1 + j : ℕ) : ℝ) ^ 2) =
      ((m : ℝ) + 1) * ∑' j : ℕ, (1 : ℝ) / ((L + 1 + j : ℕ) : ℝ) ^ 2 := by
    simp_rw [one_div, div_eq_mul_inv, tsum_mul_left]
  have hinv_le : 1 / (L : ℝ) ≤ 2 / c := by
    have hc_lt : c < (L : ℝ) + 1 := Nat.lt_floor_add_one c
    have hL2 : (L : ℝ) + 1 ≤ 2 * (L : ℝ) := by
      have : (1 : ℝ) ≤ L := by exact_mod_cast hL1
      linarith
    rw [div_le_div_iff₀ (by exact_mod_cast hL1 : (0 : ℝ) < L) hcpos]; linarith
  calc (thetaLebesgueMeasure m).real {x ∈ thetaIrrationalSet m | c < (thetaDigit m x (n + 1) : ℝ)}
      = ∑' j : ℕ, (thetaLebesgueMeasure m).real (D j) := hreal_eq
    _ ≤ ∑' j : ℕ, ((m : ℝ) + 1) / ((L + 1 + j : ℕ) : ℝ) ^ 2 := hsum_lhs.tsum_le_tsum hpt hsum_rhs
    _ = ((m : ℝ) + 1) * ∑' j : ℕ, (1 : ℝ) / ((L + 1 + j : ℕ) : ℝ) ^ 2 := hfac
    _ ≤ ((m : ℝ) + 1) * (1 / (L : ℝ)) :=
        mul_le_mul_of_nonneg_left (tsum_inv_nat_add_sq_le hL1) (by positivity)
    _ ≤ ((m : ℝ) + 1) * (2 / c) := mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = 2 * ((m : ℝ) + 1) / c := by ring

private lemma tsum_ennreal_ne_top_of_summable_real {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {C : ℕ → Set ℝ} (hs : Summable fun n : ℕ ↦ μ.real (C n)) : (∑' n : ℕ, μ (C n)) ≠ ∞ := by
  have hofReal : ∀ n : ℕ, μ (C n) = ENNReal.ofReal (μ.real (C n)) := fun n ↦ by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  simp_rw [hofReal]; rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hs]
  exact ENNReal.ofReal_ne_top

/-- Convergent half of the Borel--Bernstein theorem (`th.B-B`): if `1 ≤ m`, `φ n > 0` for all
`n ≥ 1`, and `∑' n, 1 / φ (n + 1)` converges, then
`thetaLebesgueMeasure m (thetaBorelBernsteinSet m φ) = 0`. -/
theorem thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_zero {m : ℕ} (hm : 1 ≤ m) {φ : ℕ → ℝ}
    (hφ : ∀ n, 1 ≤ n → 0 < φ n) (hs : Summable fun n ↦ 1 / φ (n + 1)) :
    thetaLebesgueMeasure m (thetaBorelBernsteinSet m φ) = 0 := by
  have hP := isProbabilityMeasure_thetaLebesgueMeasure hm
  let A : ℕ → Set ℝ := fun n ↦ {x ∈ thetaIrrationalSet m | φ n < (thetaDigit m x n : ℝ)}
  have hset : thetaBorelBernsteinSet m φ = {x : ℝ | ∃ᶠ n : ℕ in atTop, x ∈ A n} := by
    ext x; simp only [A, mem_thetaBorelBernsteinSet_iff, mem_ofPred_eq]
    refine ⟨fun ⟨hx, hf⟩ ↦ hf.mono fun _ hlt ↦ ⟨hx, hlt⟩, fun hf ↦ ?_⟩
    obtain ⟨_, hx, _⟩ := hf.exists; exact ⟨hx, hf.mono fun _ h ↦ h.2⟩
  have hm_ev : ∀ᶠ n : ℕ in atTop, (m : ℝ) ≤ φ (n + 1) :=
    (hs.tendsto_atTop_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (m : ℝ)))).mono
      fun n hn ↦ ((one_div_lt_one_div (hφ (n + 1) (by omega)) (Nat.cast_pos.mpr hm)).mp hn).le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hm_ev
  have hs_shift : Summable fun k : ℕ ↦ (thetaLebesgueMeasure m).real (A (N + k + 1)) := by
    have hs_tail : Summable fun k : ℕ ↦ (2 * ((m : ℝ) + 1)) * (1 / φ (N + k + 1)) :=
      (((_root_.summable_nat_add_iff N).mpr hs).mul_left (2 * ((m : ℝ) + 1))).congr
        fun k ↦ by rw [add_comm k N, add_assoc]
    exact hs_tail.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) fun k ↦
      (thetaLebesgueMeasure_real_digit_gt_le hm (N + k) (hN (N + k) (by omega))).trans_eq
        (by rw [add_assoc]; ring)
  have hs_real : Summable fun n : ℕ ↦ (thetaLebesgueMeasure m).real (A (n + 1)) :=
    (_root_.summable_nat_add_iff N).mp (hs_shift.congr fun k ↦ by rw [add_comm N k, add_assoc])
  rw [hset]
  exact theta_borelCantelli_frequently (thetaLebesgueMeasure m) A
    (tsum_ennreal_ne_top_of_summable_real hs_real)

private def snocWordEquiv (α : Type*) (n : ℕ) : (Fin (n + 1) → α) ≃ (Fin n → α) × α where
  toFun w := (Fin.init w, w (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv w := Fin.snoc_init_self w
  right_inv p := by ext <;> simp

private lemma thetaCylinder_snoc {m n : ℕ} (w : Fin n → {k : ℕ // m ≤ k})
    (k : {k : ℕ // m ≤ k}) :
    thetaCylinder m (thetaWord m (Fin.snoc w k)) (n + 1) =
      thetaCylinder m (Function.update (thetaWord m w) (n + 1) k.1) (n + 1) := by
  refine thetaCylinder_congr fun j hj1 hjn ↦ ?_
  rw [thetaWord_apply m (Fin.snoc w k) hj1 hjn]
  by_cases hj : j = n + 1
  · subst hj; simp only [Function.update_self]
    rw [show (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n from Fin.ext (by simp),
      Fin.snoc_last]
  · simp only [Function.update_of_ne hj]; rw [thetaWord_apply m w hj1 (by omega)]
    rw [show (⟨j - 1, by omega⟩ : Fin (n + 1)) = (⟨j - 1, by omega⟩ : Fin n).castSucc from
      Fin.ext rfl, Fin.snoc_castSucc]

private lemma tsum_thetaLebesgueMeasure_real_thetaCylinder_succ {m : ℕ} (hm : 1 ≤ m) {n : ℕ}
    (w : Fin n → {k : ℕ // m ≤ k}) :
    Summable (fun k : {k : ℕ // m ≤ k} ↦ (thetaLebesgueMeasure m).real
        (thetaCylinder m (Function.update (thetaWord m w) (n + 1) k.1) (n + 1))) ∧
      (∑' k : {k : ℕ // m ≤ k}, (thetaLebesgueMeasure m).real
        (thetaCylinder m (Function.update (thetaWord m w) (n + 1) k.1) (n + 1))) =
        (thetaLebesgueMeasure m).real (thetaCylinder m (thetaWord m w) n) := by
  have hP := isProbabilityMeasure_thetaLebesgueMeasure hm
  let D : {k : ℕ // m ≤ k} → Set ℝ := fun k ↦
    thetaDigitCylinder m (Function.update (thetaWord m w) (n + 1) k.1) (n + 1)
  have hdisj : Pairwise (Disjoint on D) := fun k₁ k₂ hne ↦ by
    refine disjoint_thetaDigitCylinder_of_exists_ne ⟨n + 1, by omega, le_rfl, ?_⟩
    simp only [Function.update_self]; exact fun heq ↦ hne (Subtype.ext heq)
  have hunion : (⋃ k : {k : ℕ // m ≤ k}, D k) = thetaDigitCylinder m (thetaWord m w) n := by
    ext x; simp only [D, mem_iUnion, thetaDigitCylinder_def, mem_ofPred_eq]; constructor
    · rintro ⟨k, hx, hdig⟩
      exact ⟨hx, fun r hr1 hrn ↦ by
        simpa [Function.update_of_ne (by omega : r ≠ n + 1)] using hdig r hr1 (by omega)⟩
    · rintro ⟨hx, hdig⟩
      refine ⟨⟨thetaDigit m x (n + 1),
        (thetaIrrationalSet_iff_forall_le_thetaDigit hm hx.1).mp hx (n + 1) (by omega)⟩,
        hx, fun r hr1 _ ↦ ?_⟩
      by_cases hr : r = n + 1
      · subst hr; simp
      · simp only [Function.update_of_ne hr]; exact hdig r hr1 (by omega)
  have h_enn : (∑' k : {k : ℕ // m ≤ k}, thetaLebesgueMeasure m (D k)) =
      thetaLebesgueMeasure m (thetaDigitCylinder m (thetaWord m w) n) := by
    rw [← measure_iUnion hdisj (fun _ ↦ measurableSet_thetaDigitCylinder _ _ _), hunion]
  have h_ae_child : ∀ k : {k : ℕ // m ≤ k}, thetaLebesgueMeasure m (D k) = thetaLebesgueMeasure m
        (thetaCylinder m (Function.update (thetaWord m w) (n + 1) k.1) (n + 1)) := fun k ↦
    measure_congr (thetaDigitCylinder_ae_eq_thetaCylinder hm fun r _ _ ↦ by
      by_cases hr : r = n + 1
      · subst hr; simpa using k.2
      · simp only [Function.update_of_ne hr]; exact le_thetaWord m w r)
  have h_ae_parent := measure_congr (thetaDigitCylinder_ae_eq_thetaCylinder hm (n := n)
    fun r _ _ ↦ le_thetaWord m w r)
  simp_rw [h_ae_child] at h_enn; rw [h_ae_parent] at h_enn
  refine ⟨ENNReal.summable_toReal (by rw [h_enn]; exact measure_ne_top _ _), ?_⟩
  simp_rw [measureReal_def]; rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _), h_enn]

private lemma tsum_inv_mul_succ (K : ℕ) (hK : 1 ≤ K) :
    (∑' r : ℕ, (1 : ℝ) / (((K + r : ℕ) : ℝ) * ((K + r + 1 : ℕ) : ℝ))) = 1 / (K : ℝ) := by
  let f : ℕ → ℝ := fun r ↦ 1 / ((K + r : ℕ) : ℝ)
  have hterm : ∀ r : ℕ,
      (1 : ℝ) / (((K + r : ℕ) : ℝ) * ((K + r + 1 : ℕ) : ℝ)) = f r - f (r + 1) := fun r ↦ by
    have ha : (0 : ℝ) < ((K + r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + r)
    have hb : (0 : ℝ) < ((K + r + 1 : ℕ) : ℝ) := by positivity
    dsimp only [f]; push_cast; field_simp [ha.ne', hb.ne']; ring
  simp_rw [hterm]
  have hf0 : Tendsto f atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat K).congr fun r ↦ add_comm r K))
  have hsum_tendsto :
      Tendsto (fun N : ℕ ↦ ∑ r ∈ Finset.range N, (f r - f (r + 1))) atTop (𝓝 (1 / (K : ℝ))) := by
    rw [show (fun N : ℕ ↦ ∑ r ∈ Finset.range N, (f r - f (r + 1))) = fun N ↦ f 0 - f N from
      funext fun N ↦ Finset.sum_range_sub' f N]
    simpa [f] using tendsto_const_nhds.sub hf0
  exact ((hasSum_iff_tendsto_nat_of_nonneg (fun r ↦ by rw [← hterm r]; positivity) _).mpr
    hsum_tendsto).tsum_eq

private lemma tail_branch_sum_le {m : ℕ} (hm : 1 ≤ m) {n : ℕ}
    (w : Fin n → {k : ℕ // m ≤ k}) {c : ℝ} (hc : (m : ℝ) ≤ c) :
    (∑' k : {k : ℕ // m ≤ k}, {k : {k : ℕ // m ≤ k} | (k.1 : ℝ) ≤ c}.indicator (fun k ↦
        (thetaLebesgueMeasure m).real
          (thetaCylinder m (Function.update (thetaWord m w) (n + 1) k.1) (n + 1))) k) ≤
      (1 - 1 / (12 * c)) * (thetaLebesgueMeasure m).real (thetaCylinder m (thetaWord m w) n) := by
  classical
  let g : {k : ℕ // m ≤ k} → ℝ := fun k ↦ (thetaLebesgueMeasure m).real
    (thetaCylinder m (Function.update (thetaWord m w) (n + 1) k.1) (n + 1))
  obtain ⟨hg_sum, hg_tsum⟩ := tsum_thetaLebesgueMeasure_real_thetaCylinder_succ hm w
  let g_le := {k : {k : ℕ // m ≤ k} | (k.1 : ℝ) ≤ c}.indicator g
  let g_gt := {k : {k : ℕ // m ≤ k} | c < (k.1 : ℝ)}.indicator g
  have hsplit : ∀ k, g_le k + g_gt k = g k := fun k ↦ by
    dsimp only [g_le, g_gt]; simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases hk : (k.1 : ℝ) ≤ c <;> simp [hk, not_lt.mpr, not_le.mp]
  have hs_le : Summable g_le := hg_sum.indicator _
  have hs_gt : Summable g_gt := hg_sum.indicator _
  have hadd : (∑' k, g_le k) + (∑' k, g_gt k) =
      (thetaLebesgueMeasure m).real (thetaCylinder m (thetaWord m w) n) := by
    rw [← hs_le.tsum_add hs_gt]; simp_rw [hsplit]; exact hg_tsum
  let K : ℕ := ⌊c⌋₊ + 1
  have hc_pos : 0 < c := lt_of_lt_of_le (Nat.cast_pos.mpr hm) hc
  have hmK : m < K := by have := Nat.le_floor hc; omega
  have hK1 : 1 ≤ K := by omega
  let e : ℕ → {k : ℕ // m ≤ k} := fun r ↦ ⟨K + r, by omega⟩
  have he_inj : Function.Injective e := fun _ _ h ↦ by
    have := congrArg Subtype.val h; dsimp only [e] at this; omega
  let par := (thetaLebesgueMeasure m).real (thetaCylinder m (thetaWord m w) n)
  let p : ℕ → ℝ := fun r ↦ (1 / (6 * (((K + r : ℕ) : ℝ) * ((K + r + 1 : ℕ) : ℝ)))) * par
  have hp_sum : Summable p := by
    have h0 : Summable fun r : ℕ ↦
        (1 : ℝ) / (((K + r : ℕ) : ℝ) * ((K + r + 1 : ℕ) : ℝ)) := by
      refine ((_root_.summable_nat_add_iff K).mpr
        (Real.summable_one_div_nat_pow.mpr one_lt_two)).of_nonneg_of_le
        (fun _ ↦ by positivity) fun r ↦ ?_
      rw [add_comm r K]
      have ha : (0 : ℝ) < ((K + r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + r)
      refine one_div_le_one_div_of_le (sq_pos_of_pos ha) ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : K + r ≤ K + r + 1)) ha.le
    exact ((h0.mul_left (1 / 6 : ℝ)).mul_right par).congr fun r ↦ by dsimp only [p]; ring
  have hpt : ∀ r : ℕ, p r ≤ g_gt (e r) := fun r ↦ by
    have hr_gt : c < ((e r).1 : ℝ) := by
      have h1 : c < (⌊c⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one c
      have h2 : (⌊c⌋₊ : ℝ) + 1 ≤ ((⌊c⌋₊ + 1 + r : ℕ) : ℝ) := by
        exact_mod_cast (by omega : ⌊c⌋₊ + 1 ≤ ⌊c⌋₊ + 1 + r)
      dsimp only [e, K]; linarith
    dsimp only [g_gt]; rw [Set.indicator_of_mem hr_gt g]
    have hbd := thetaLebesgueMeasure_real_thetaCylinder_succ_div_bounds hm (n := n)
      (fun j _ _ ↦ le_thetaWord m w j) (by omega : m ≤ K + r)
    have hpar_pos : 0 < par := by
      dsimp only [par]
      rw [thetaLebesgueMeasure_real_thetaCylinder hm fun j _ _ ↦ le_thetaWord m w j]
      have hq := thetaDen_pos hm (n := n) fun j _ _ ↦ hm.trans (le_thetaWord m w j)
      have hqp := (thetaDen_nonneg m (thetaWord m w) n).2; have hθ := thetaParam_pos hm; positivity
    have hcmp : 1 / (6 * (((K + r : ℕ) : ℝ) * ((K + r + 1 : ℕ) : ℝ))) ≤
        1 / (6 * ((K + r : ℕ) : ℝ) ^ 2) := by
      have ha : (0 : ℝ) < ((K + r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + r)
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [sq]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by exact_mod_cast (by omega : K + r ≤ K + r + 1)) ha.le) (by norm_num)
    exact (mul_le_mul_of_nonneg_right hcmp hpar_pos.le).trans ((lt_div_iff₀ hpar_pos).mp hbd.1).le
  have htsum_p := hp_sum.tsum_le_tsum_of_inj e he_inj
    (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ measureReal_nonneg) _) hpt hs_gt
  have hp_eq : (∑' r : ℕ, p r) = (1 / (6 * (K : ℝ))) * par := by
    simp_rw [show ∀ r : ℕ, p r =
      ((1 / 6 : ℝ) * par) * (1 / (((K + r : ℕ) : ℝ) * ((K + r + 1 : ℕ) : ℝ))) from
      fun r ↦ by dsimp only [p]; ring]
    rw [tsum_mul_left, tsum_inv_mul_succ K hK1]; ring
  have hK_le : 1 / (12 * c) ≤ 1 / (6 * (K : ℝ)) := by
    have hKc : (K : ℝ) ≤ c + 1 := by
      have := Nat.floor_le hc_pos.le; dsimp only [K]; push_cast; linarith
    have hc1 : (1 : ℝ) ≤ c := (by exact_mod_cast hm : (1 : ℝ) ≤ m).trans hc
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hgt_lb : (1 / (12 * c)) * par ≤ ∑' k, g_gt k :=
    (mul_le_mul_of_nonneg_right hK_le measureReal_nonneg).trans (hp_eq ▸ htsum_p)
  change (∑' k, g_le k) ≤ (1 - 1 / (12 * c)) * par; linarith

private lemma prod_one_sub_le_exp_neg_sum (f : ℕ → ℝ) (hf_le_one : ∀ i, f i ≤ 1) (ℓ : ℕ) :
    (∏ i ∈ Finset.range ℓ, (1 - f i)) ≤ Real.exp (- ∑ i ∈ Finset.range ℓ, f i) := by
  have hprod : (∏ i ∈ Finset.range ℓ, (1 - f i)) ≤ ∏ i ∈ Finset.range ℓ, Real.exp (-f i) :=
    Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr (hf_le_one i)) fun i _ ↦
      Real.one_sub_le_exp_neg (f i)
  rwa [← Real.exp_sum, Finset.sum_neg_distrib] at hprod

private lemma tendsto_sum_range_atTop_of_nonneg_of_not_summable {f : ℕ → ℝ}
    (hnn : ∀ i, 0 ≤ f i) (hns : ¬ Summable f) :
    Tendsto (fun ℓ : ℕ ↦ ∑ i ∈ Finset.range ℓ, f i) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro B; by_contra hnot; push Not at hnot
  exact hns (summable_of_sum_range_le hnn fun n ↦ by
    obtain ⟨a, hna, ha⟩ := hnot n
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hna)
      fun _ _ _ ↦ hnn _).trans ha.le)

private def borelBernsteinPrefix (m j ℓ : ℕ) (φ : ℕ → ℝ)
    (w : Fin (j + ℓ) → {k : ℕ // m ≤ k}) : Prop :=
  ∀ i : Fin ℓ, ((w ⟨j + i.1, by omega⟩).1 : ℝ) ≤ φ (j + i.1 + 1)

private noncomputable def borelBernsteinWordSum (m j ℓ : ℕ) (φ : ℕ → ℝ) : ℝ :=
  ∑' w : Fin (j + ℓ) → {k : ℕ // m ≤ k},
    {w | borelBernsteinPrefix m j ℓ φ w}.indicator
      (fun w ↦ (thetaLebesgueMeasure m).real (thetaCylinder m (thetaWord m w) (j + ℓ))) w

private lemma borelBernsteinPrefix_snoc_iff {m j ℓ : ℕ} {φ : ℕ → ℝ}
    (w : Fin (j + ℓ) → {k : ℕ // m ≤ k}) (k : {k : ℕ // m ≤ k}) :
    borelBernsteinPrefix m j (ℓ + 1) φ (Fin.snoc w k) ↔
      borelBernsteinPrefix m j ℓ φ w ∧ (k.1 : ℝ) ≤ φ (j + ℓ + 1) := by
  dsimp only [borelBernsteinPrefix]; constructor
  · intro h; refine ⟨fun i ↦ ?_, ?_⟩
    · have hi := h ⟨i.1, by omega⟩
      rwa [show (⟨j + i.1, by omega⟩ : Fin (j + ℓ + 1)) =
          (⟨j + i.1, by omega⟩ : Fin (j + ℓ)).castSucc from Fin.ext rfl,
        Fin.snoc_castSucc (α := fun _ ↦ {k : ℕ // m ≤ k}) k w ⟨j + i.1, by omega⟩] at hi
    · have hi := h ⟨ℓ, Nat.lt_succ_self ℓ⟩
      rwa [show (⟨j + ℓ, by omega⟩ : Fin (j + ℓ + 1)) = Fin.last (j + ℓ) from Fin.ext rfl,
        Fin.snoc_last (α := fun _ ↦ {k : ℕ // m ≤ k}) k w] at hi
  · rintro ⟨hw, hk⟩ i; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.2) with hilt | hieq
    · rw [show (⟨j + i.1, by omega⟩ : Fin (j + ℓ + 1)) =
          (⟨j + i.1, by omega⟩ : Fin (j + ℓ)).castSucc from Fin.ext rfl,
        Fin.snoc_castSucc (α := fun _ ↦ {k : ℕ // m ≤ k}) k w ⟨j + i.1, by omega⟩]
      exact hw ⟨i.1, hilt⟩
    · rw [show (⟨j + i.1, by omega⟩ : Fin (j + ℓ + 1)) = Fin.last (j + ℓ) from
          Fin.ext (by simp [hieq]),
        Fin.snoc_last (α := fun _ ↦ {k : ℕ // m ≤ k}) k w, hieq]; exact hk

private lemma borelBernsteinWordSum_succ_le {m j ℓ : ℕ} (hm : 1 ≤ m) {φ : ℕ → ℝ}
    (hφ : (m : ℝ) ≤ φ (j + ℓ + 1)) :
    borelBernsteinWordSum m j (ℓ + 1) φ ≤
      (1 - 1 / (12 * φ (j + ℓ + 1))) * borelBernsteinWordSum m j ℓ φ := by
  classical
  let W := fun n : ℕ ↦ Fin n → {k : ℕ // m ≤ k}
  let c : ∀ n : ℕ, W n → ℝ := fun n w ↦
    (thetaLebesgueMeasure m).real (thetaCylinder m (thetaWord m w) n)
  have hc_sum : ∀ n : ℕ, Summable (c n) := fun n ↦ ENNReal.summable_toReal <| by
    rw [tsum_thetaLebesgueMeasure_thetaCylinder hm n]; exact ENNReal.one_ne_top
  let e := snocWordEquiv {k : ℕ // m ≤ k} (j + ℓ)
  have hsumm : Summable fun p : W (j + ℓ) × {k : ℕ // m ≤ k} ↦
      {w | borelBernsteinPrefix m j (ℓ + 1) φ w}.indicator (c (j + ℓ + 1)) (e.symm p) :=
    e.symm.summable_iff.mpr ((hc_sum (j + ℓ + 1)).indicator _)
  let outer_lhs : W (j + ℓ) → ℝ := fun w ↦ if borelBernsteinPrefix m j ℓ φ w then
      ∑' k : {k : ℕ // m ≤ k}, {k : {k : ℕ // m ≤ k} | (k.1 : ℝ) ≤ φ (j + ℓ + 1)}.indicator
        (fun k ↦ (thetaLebesgueMeasure m).real
          (thetaCylinder m (Function.update (thetaWord m w) (j + ℓ + 1) k.1) (j + ℓ + 1))) k
    else 0
  let outer_rhs : W (j + ℓ) → ℝ := fun w ↦ (1 - 1 / (12 * φ (j + ℓ + 1))) *
    ({w | borelBernsteinPrefix m j ℓ φ w}.indicator (c (j + ℓ)) w)
  have hS_rew : borelBernsteinWordSum m j (ℓ + 1) φ = ∑' w, outer_lhs w := by
    have hS_def : borelBernsteinWordSum m j (ℓ + 1) φ = ∑' w : W (j + ℓ + 1),
        {w | borelBernsteinPrefix m j (ℓ + 1) φ w}.indicator (c (j + ℓ + 1)) w := rfl
    have he_symm : ∀ w k, e.symm (w, k) = Fin.snoc w k := fun _ _ ↦ rfl
    rw [hS_def, ← Equiv.tsum_eq e.symm, hsumm.tsum_prod]; refine tsum_congr fun w ↦ ?_
    by_cases hw : borelBernsteinPrefix m j ℓ φ w
    · simp only [outer_lhs, hw, ↓reduceIte]; refine tsum_congr fun k ↦ ?_
      rw [he_symm]; dsimp only [c]; simp only [Set.indicator_apply, Set.mem_ofPred_eq,
        borelBernsteinPrefix_snoc_iff w k, hw, true_and, thetaCylinder_snoc w k]
    · simp only [outer_lhs, hw, ↓reduceIte]; refine (tsum_congr fun k ↦ ?_).trans tsum_zero
      rw [he_symm]; simp only [Set.indicator_apply, Set.mem_ofPred_eq,
        borelBernsteinPrefix_snoc_iff w k, hw, false_and, ↓reduceIte]
  have hpt_outer : ∀ w : W (j + ℓ), outer_lhs w ≤ outer_rhs w := fun w ↦ by
    dsimp only [outer_lhs, outer_rhs]; by_cases hw : borelBernsteinPrefix m j ℓ φ w
    · have hw' : w ∈ {w | borelBernsteinPrefix m j ℓ φ w} := hw
      simp only [hw, ↓reduceIte, Set.indicator_of_mem hw']; exact tail_branch_sum_le hm w hφ
    · have hw' : w ∉ {w | borelBernsteinPrefix m j ℓ φ w} := hw
      simp only [hw, ↓reduceIte, Set.indicator_of_notMem hw', mul_zero, le_rfl]
  have hs_rhs : Summable outer_rhs := ((hc_sum (j + ℓ)).indicator _).mul_left _
  have hs_lhs : Summable outer_lhs := hs_rhs.of_nonneg_of_le (fun w ↦ by
    dsimp only [outer_lhs]; split_ifs
    · exact tsum_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ measureReal_nonneg) _
    · exact le_rfl) hpt_outer
  rw [hS_rew]; exact (hs_lhs.tsum_le_tsum hpt_outer hs_rhs).trans_eq
    (by dsimp only [borelBernsteinWordSum, outer_rhs, c]; exact tsum_mul_left)

private lemma borelBernsteinWordSum_tendsto_zero {m j : ℕ} (hm : 1 ≤ m) {φ : ℕ → ℝ}
    (hφ : ∀ n, 1 ≤ n → 0 < φ n) (hj : ∀ i, 1 ≤ i → (m : ℝ) ≤ φ (j + i))
    (hns : ¬ Summable fun i ↦ 1 / φ (j + i + 1)) :
    Tendsto (fun ℓ : ℕ ↦ borelBernsteinWordSum m j ℓ φ) atTop (𝓝 0) := by
  have hS0 : borelBernsteinWordSum m j 0 φ = 1 := by
    dsimp only [borelBernsteinWordSum]
    have hP0 : ∀ w : Fin (j + 0) → {k : ℕ // m ≤ k},
        w ∈ {w | borelBernsteinPrefix m j 0 φ w} := fun _ i ↦ Fin.elim0 i
    simp_rw [Set.indicator_of_mem (hP0 _)]; exact tsum_thetaLebesgueMeasure_real_thetaCylinder hm _
  have hS_nn : ∀ ℓ : ℕ, 0 ≤ borelBernsteinWordSum m j ℓ φ := fun _ ↦
    tsum_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ measureReal_nonneg) _
  have hS_prod : ∀ ℓ : ℕ,
      borelBernsteinWordSum m j ℓ φ ≤ ∏ i ∈ Finset.range ℓ, (1 - 1 / (12 * φ (j + i + 1))) := by
    intro ℓ; induction ℓ with
    | zero => simp [hS0]
    | succ ℓ ih =>
      have hm_le : (1 : ℝ) ≤ φ (j + ℓ + 1) :=
        (by exact_mod_cast hm : (1 : ℝ) ≤ m).trans (hj (ℓ + 1) (by omega))
      have hfac_nn : 0 ≤ 1 - 1 / (12 * φ (j + ℓ + 1)) :=
        sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
      calc borelBernsteinWordSum m j (ℓ + 1) φ
          ≤ (1 - 1 / (12 * φ (j + ℓ + 1))) * borelBernsteinWordSum m j ℓ φ :=
            borelBernsteinWordSum_succ_le hm (hj (ℓ + 1) (by omega))
        _ ≤ (1 - 1 / (12 * φ (j + ℓ + 1))) *
            ∏ i ∈ Finset.range ℓ, (1 - 1 / (12 * φ (j + i + 1))) :=
          mul_le_mul_of_nonneg_left ih hfac_nn
        _ = ∏ i ∈ Finset.range (ℓ + 1), (1 - 1 / (12 * φ (j + i + 1))) := by
          rw [Finset.prod_range_succ, mul_comm]
  have hf_nn : ∀ i : ℕ, 0 ≤ 1 / (12 * φ (j + i + 1)) :=
    fun i ↦ div_nonneg zero_le_one (mul_nonneg (by norm_num) (hφ (j + i + 1) (by omega)).le)
  have hf_le : ∀ i : ℕ, 1 / (12 * φ (j + i + 1)) ≤ 1 := fun i ↦ by
    have : (1 : ℝ) ≤ φ (j + i + 1) :=
      (by exact_mod_cast hm : (1 : ℝ) ≤ m).trans (hj (i + 1) (by omega))
    rw [div_le_one (by positivity)]; linarith
  have hns_12 : ¬ Summable fun i : ℕ ↦ 1 / (12 * φ (j + i + 1)) := fun hs ↦ hns <|
    (hs.mul_left 12).congr fun i ↦ by
      have hpos : (0 : ℝ) < φ (j + i + 1) := hφ (j + i + 1) (by omega); field_simp [hpos.ne']
  have hexp_zero : Tendsto (fun ℓ : ℕ ↦
      Real.exp (- ∑ i ∈ Finset.range ℓ, 1 / (12 * φ (j + i + 1)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_sum_range_atTop_of_nonneg_of_not_summable hf_nn hns_12))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_zero hS_nn fun ℓ ↦
    (hS_prod ℓ).trans (prod_one_sub_le_exp_neg_sum _ hf_le ℓ)

private lemma thetaLebesgueMeasure_tail_le_eq_zero {m : ℕ} (hm : 1 ≤ m) {φ : ℕ → ℝ}
    (hφ : ∀ n, 1 ≤ n → 0 < φ n) (j : ℕ) (hj : ∀ i, 1 ≤ i → (m : ℝ) ≤ φ (j + i))
    (hns : ¬ Summable fun i ↦ 1 / φ (j + i + 1)) :
    thetaLebesgueMeasure m
        {x ∈ thetaIrrationalSet m | ∀ n, j + 1 ≤ n → (thetaDigit m x n : ℝ) ≤ φ n} = 0 := by
  classical
  have hP := isProbabilityMeasure_thetaLebesgueMeasure hm
  let E := {x ∈ thetaIrrationalSet m | ∀ n, j + 1 ≤ n → (thetaDigit m x n : ℝ) ≤ φ n}
  have hE_le : ∀ ℓ : ℕ, (thetaLebesgueMeasure m).real E ≤ borelBernsteinWordSum m j ℓ φ := by
    intro ℓ
    let D : (Fin (j + ℓ) → {k : ℕ // m ≤ k}) → Set ℝ := fun w ↦
      if borelBernsteinPrefix m j ℓ φ w then thetaDigitCylinder m (thetaWord m w) (j + ℓ) else ∅
    have hE_sub : E ⊆ ⋃ w, D w := fun x ⟨hx, hdig⟩ ↦ by
      have hm_dig := (thetaIrrationalSet_iff_forall_le_thetaDigit hm hx.1).mp hx
      let w : Fin (j + ℓ) → {k : ℕ // m ≤ k} :=
        fun r ↦ ⟨thetaDigit m x (r.1 + 1), hm_dig (r.1 + 1) (by omega)⟩
      have hw : borelBernsteinPrefix m j ℓ φ w := fun i ↦ hdig (j + i.1 + 1) (by omega)
      refine mem_iUnion.mpr ⟨w, ?_⟩; simp only [D, hw, ↓reduceIte, thetaDigitCylinder_def]
      refine ⟨hx, fun r hr1 hrn ↦ ?_⟩
      rw [thetaWord_apply m w hr1 hrn]; dsimp only [w]; congr 1; omega
    have hdisj : Pairwise (Disjoint on D) := fun w₁ w₂ hne ↦ by
      change Disjoint (D w₁) (D w₂); dsimp only [D]; split_ifs
      · obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
        refine disjoint_thetaDigitCylinder_of_exists_ne ⟨r.1 + 1, by omega, by omega, ?_⟩
        rw [thetaWord_apply m w₁ (by omega) (by omega),
          thetaWord_apply m w₂ (by omega) (by omega)]
        exact fun heq ↦ hr (Subtype.ext (by simpa using heq))
      · exact disjoint_empty _
      · exact empty_disjoint _
      · exact empty_disjoint _
    have hmeas : ∀ w, MeasurableSet (D w) := fun w ↦ by
      dsimp only [D]; split_ifs <;>
        [exact measurableSet_thetaDigitCylinder _ _ _; exact MeasurableSet.empty]
    have hD_real : ∀ w, (thetaLebesgueMeasure m).real (D w) =
        {w | borelBernsteinPrefix m j ℓ φ w}.indicator (fun w ↦
          (thetaLebesgueMeasure m).real (thetaCylinder m (thetaWord m w) (j + ℓ))) w := fun w ↦ by
      dsimp only [D]; by_cases hw : borelBernsteinPrefix m j ℓ φ w
      · have hw' : w ∈ {w | borelBernsteinPrefix m j ℓ φ w} := hw
        simp only [hw, ↓reduceIte, Set.indicator_of_mem hw']
        rw [measureReal_def, measure_congr (thetaDigitCylinder_ae_eq_thetaCylinder hm
          fun r _ _ ↦ le_thetaWord m w r), ← measureReal_def]
      · have hw' : w ∉ {w | borelBernsteinPrefix m j ℓ φ w} := hw
        simp only [hw, ↓reduceIte, Set.indicator_of_notMem hw', measureReal_empty]
    have hsum_D : (thetaLebesgueMeasure m).real (⋃ w, D w) = borelBernsteinWordSum m j ℓ φ := by
      rw [measureReal_def, measure_iUnion hdisj hmeas,
        ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)]
      dsimp only [borelBernsteinWordSum]
      exact tsum_congr fun w ↦ by rw [← measureReal_def, hD_real w]
    exact (measureReal_mono hE_sub (measure_ne_top _ _)).trans_eq hsum_D
  have hE_real_zero : (thetaLebesgueMeasure m).real E = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
      (borelBernsteinWordSum_tendsto_zero hm hφ hj hns) (Eventually.of_forall hE_le))
      measureReal_nonneg
  rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)] at
    hE_real_zero

/-- Divergent half of the Borel--Bernstein theorem (`th.B-B`): if `1 ≤ m`, `φ n > 0` for all
`n ≥ 1`, and `∑' n, 1 / φ (n + 1)` diverges, then
`thetaLebesgueMeasure m (thetaBorelBernsteinSet m φ) = 1`. -/
theorem thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_one {m : ℕ} (hm : 1 ≤ m) {φ : ℕ → ℝ}
    (hφ : ∀ n, 1 ≤ n → 0 < φ n) (hns : ¬ Summable fun n ↦ 1 / φ (n + 1)) :
    thetaLebesgueMeasure m (thetaBorelBernsteinSet m φ) = 1 := by
  have hP := isProbabilityMeasure_thetaLebesgueMeasure hm
  by_cases hev : ∀ᶠ n : ℕ in atTop, (m : ℝ) ≤ φ n
  · obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp hev
    have hsub : (thetaBorelBernsteinSet m φ)ᶜ ⊆ (thetaIrrationalSet m)ᶜ ∪
        ⋃ r : ℕ, {x ∈ thetaIrrationalSet m |
          ∀ n, (j₀ + r) + 1 ≤ n → (thetaDigit m x n : ℝ) ≤ φ n} := by
      intro x hx; by_cases hxIrr : x ∈ thetaIrrationalSet m
      · right; have hnot : ¬ (∃ᶠ n : ℕ in atTop, φ n < (thetaDigit m x n : ℝ)) :=
          fun hf ↦ hx ⟨hxIrr, hf⟩
        rw [not_frequently] at hnot; obtain ⟨N, hN⟩ := eventually_atTop.mp hnot
        exact mem_iUnion.mpr ⟨N, hxIrr, fun n hn ↦ not_lt.mp (hN n (by omega))⟩
      · exact Or.inl hxIrr
    have hnull_irr : thetaLebesgueMeasure m (thetaIrrationalSet m)ᶜ = 0 :=
      (prob_compl_eq_zero_iff (measurableSet_thetaIrrationalSet m)).mpr
        (thetaLebesgueMeasure_thetaIrrationalSet_eq_one hm)
    have hnull_tail : ∀ r : ℕ, thetaLebesgueMeasure m {x ∈ thetaIrrationalSet m |
        ∀ n, (j₀ + r) + 1 ≤ n → (thetaDigit m x n : ℝ) ≤ φ n} = 0 := fun r ↦
      thetaLebesgueMeasure_tail_le_eq_zero hm hφ (j₀ + r) (fun i hi ↦ hj₀ _ (by omega))
        fun hs ↦ hns ((_root_.summable_nat_add_iff (j₀ + r)).mp
          (hs.congr fun i ↦ by rw [add_comm i (j₀ + r), add_assoc]))
    exact (prob_compl_eq_zero_iff (measurableSet_thetaBorelBernsteinSet m φ)).mp
      (measure_mono_null hsub (measure_union_null hnull_irr (measure_iUnion_null hnull_tail)))
  · have hfreq : ∃ᶠ n : ℕ in atTop, φ n < (m : ℝ) := by
      simpa only [not_eventually, not_le] using hev
    have heq : thetaBorelBernsteinSet m φ = thetaIrrationalSet m :=
      Subset.antisymm (thetaBorelBernsteinSet_subset_thetaIrrationalSet m φ) fun x hx ↦
        ⟨hx, (hfreq.and_eventually (eventually_ge_atTop (1 : ℕ))).mono fun n ⟨hlt, hn1⟩ ↦
          hlt.trans_le (by exact_mod_cast
            (thetaIrrationalSet_iff_forall_le_thetaDigit hm hx.1).mp hx n hn1)⟩
    rw [heq, thetaLebesgueMeasure_thetaIrrationalSet_eq_one hm]

/-- Zero--one dichotomy for `thetaLebesgueMeasure m (thetaBorelBernsteinSet m φ)`. -/
theorem thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_zero_or_one {m : ℕ} (hm : 1 ≤ m)
    {φ : ℕ → ℝ} (hφ : ∀ n, 1 ≤ n → 0 < φ n) :
    thetaLebesgueMeasure m (thetaBorelBernsteinSet m φ) = 0 ∨
      thetaLebesgueMeasure m (thetaBorelBernsteinSet m φ) = 1 :=
  (em (Summable fun n ↦ 1 / φ (n + 1))).imp
    (thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_zero hm hφ)
    (thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_one hm hφ)
/-- `iff` characterization for measure zero in Theorem `th.B-B`. -/
theorem thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_zero_iff {m : ℕ} (hm : 1 ≤ m)
    {φ : ℕ → ℝ} (hφ : ∀ n, 1 ≤ n → 0 < φ n) :
    thetaLebesgueMeasure m (thetaBorelBernsteinSet m φ) = 0 ↔ Summable fun n ↦ 1 / φ (n + 1) :=
  ⟨fun hz ↦ by
    by_contra hns; have h1 := thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_one hm hφ hns
    exact zero_ne_one (hz.symm.trans h1), thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_zero hm hφ⟩
/-- `iff` characterization for measure one in Theorem `th.B-B`. -/
theorem thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_one_iff {m : ℕ} (hm : 1 ≤ m)
    {φ : ℕ → ℝ} (hφ : ∀ n, 1 ≤ n → 0 < φ n) :
    thetaLebesgueMeasure m (thetaBorelBernsteinSet m φ) = 1 ↔ ¬ Summable fun n ↦ 1 / φ (n + 1) :=
  ⟨fun h1 hs ↦ zero_ne_one
    ((thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_zero hm hφ hs).symm.trans h1),
    thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_one hm hφ⟩

/-- `thetaGaussMeasure m` convergent half of Theorem `th.B-B`. -/
theorem thetaGaussMeasure_thetaBorelBernsteinSet_eq_zero {m : ℕ} (hm : 1 ≤ m) {φ : ℕ → ℝ}
    (hφ : ∀ n, 1 ≤ n → 0 < φ n) (hs : Summable fun n ↦ 1 / φ (n + 1)) :
    thetaGaussMeasure m (thetaBorelBernsteinSet m φ) = 0 :=
  absolutelyContinuous_thetaGauss_thetaLebesgue hm
    (thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_zero hm hφ hs)
/-- `thetaGaussMeasure m` divergent half of Theorem `th.B-B`. -/
theorem thetaGaussMeasure_thetaBorelBernsteinSet_eq_one {m : ℕ} (hm : 1 ≤ m) {φ : ℕ → ℝ}
    (hφ : ∀ n, 1 ≤ n → 0 < φ n) (hns : ¬ Summable fun n ↦ 1 / φ (n + 1)) :
    thetaGaussMeasure m (thetaBorelBernsteinSet m φ) = 1 := by
  have hP_lam := isProbabilityMeasure_thetaLebesgueMeasure hm
  have hP_gam := isProbabilityMeasure_thetaGaussMeasure hm
  exact (prob_compl_eq_zero_iff (measurableSet_thetaBorelBernsteinSet m φ)).mp
    (absolutelyContinuous_thetaGauss_thetaLebesgue hm
      ((prob_compl_eq_zero_iff (measurableSet_thetaBorelBernsteinSet m φ)).mpr
        (thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_one hm hφ hns)))
/-- `thetaGaussMeasure m` dichotomy in Theorem `th.B-B`. -/
theorem thetaGaussMeasure_thetaBorelBernsteinSet_eq_zero_or_one {m : ℕ} (hm : 1 ≤ m)
    {φ : ℕ → ℝ} (hφ : ∀ n, 1 ≤ n → 0 < φ n) :
    thetaGaussMeasure m (thetaBorelBernsteinSet m φ) = 0 ∨
      thetaGaussMeasure m (thetaBorelBernsteinSet m φ) = 1 :=
  (em (Summable fun n ↦ 1 / φ (n + 1))).imp
    (thetaGaussMeasure_thetaBorelBernsteinSet_eq_zero hm hφ)
    (thetaGaussMeasure_thetaBorelBernsteinSet_eq_one hm hφ)
/-- `thetaGaussMeasure m` measure-zero `iff` criterion in Theorem `th.B-B`. -/
theorem thetaGaussMeasure_thetaBorelBernsteinSet_eq_zero_iff {m : ℕ} (hm : 1 ≤ m)
    {φ : ℕ → ℝ} (hφ : ∀ n, 1 ≤ n → 0 < φ n) :
    thetaGaussMeasure m (thetaBorelBernsteinSet m φ) = 0 ↔ Summable fun n ↦ 1 / φ (n + 1) :=
  ⟨fun hz ↦ (thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_zero_iff hm hφ).mp
    (absolutelyContinuous_thetaLebesgue_thetaGauss hm hz),
    thetaGaussMeasure_thetaBorelBernsteinSet_eq_zero hm hφ⟩
/-- `thetaGaussMeasure m` measure-one `iff` criterion in Theorem `th.B-B`. -/
theorem thetaGaussMeasure_thetaBorelBernsteinSet_eq_one_iff {m : ℕ} (hm : 1 ≤ m)
    {φ : ℕ → ℝ} (hφ : ∀ n, 1 ≤ n → 0 < φ n) :
    thetaGaussMeasure m (thetaBorelBernsteinSet m φ) = 1 ↔ ¬ Summable fun n ↦ 1 / φ (n + 1) :=
  ⟨fun h1 hs ↦ zero_ne_one
    ((thetaGaussMeasure_thetaBorelBernsteinSet_eq_zero hm hφ hs).symm.trans h1),
    thetaGaussMeasure_thetaBorelBernsteinSet_eq_one hm hφ⟩

/-- `[0, thetaParam m]` form of Theorem `th.B-B` measure-zero `iff`. -/
theorem thetaLebesgueMeasure_Icc_borelBernstein_eq_zero_iff {m : ℕ} (hm : 1 ≤ m) {φ : ℕ → ℝ}
    (hφ : ∀ n, 1 ≤ n → 0 < φ n) : thetaLebesgueMeasure m {x ∈ Icc (0 : ℝ) (thetaParam m) |
      ∃ᶠ n : ℕ in atTop, φ n < (thetaDigit m x n : ℝ)} = 0 ↔ Summable fun n ↦ 1 / φ (n + 1) := by
  rw [thetaBorelBernsteinSet_eq_Icc hm hφ]
  exact thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_zero_iff hm hφ
/-- `[0, thetaParam m]` form of Theorem `th.B-B` measure-one `iff`. -/
theorem thetaLebesgueMeasure_Icc_borelBernstein_eq_one_iff {m : ℕ} (hm : 1 ≤ m) {φ : ℕ → ℝ}
    (hφ : ∀ n, 1 ≤ n → 0 < φ n) : thetaLebesgueMeasure m {x ∈ Icc (0 : ℝ) (thetaParam m) |
      ∃ᶠ n : ℕ in atTop, φ n < (thetaDigit m x n : ℝ)} = 1 ↔ ¬ Summable fun n ↦ 1 / φ (n + 1) := by
  rw [thetaBorelBernsteinSet_eq_Icc hm hφ]
  exact thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_one_iff hm hφ
/-- `paperIrrationalSet m` form of Theorem `th.B-B` measure-zero `iff` under
`thetaLebesgueMeasure m`. -/
theorem thetaLebesgueMeasure_paperIrrationalSet_borelBernstein_eq_zero_iff {m : ℕ} (hm : 1 ≤ m)
    {φ : ℕ → ℝ} (hφ : ∀ n, 1 ≤ n → 0 < φ n) : thetaLebesgueMeasure m {x ∈ paperIrrationalSet m |
      ∃ᶠ n : ℕ in atTop, φ n < (thetaDigit m x n : ℝ)} = 0 ↔ Summable fun n ↦ 1 / φ (n + 1) := by
  rw [measure_congr (paperIrrationalSet_borelBernstein_ae_eq hm φ)]
  exact thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_zero_iff hm hφ
/-- `paperIrrationalSet m` form of Theorem `th.B-B` measure-one `iff` under
`thetaLebesgueMeasure m`. -/
theorem thetaLebesgueMeasure_paperIrrationalSet_borelBernstein_eq_one_iff {m : ℕ} (hm : 1 ≤ m)
    {φ : ℕ → ℝ} (hφ : ∀ n, 1 ≤ n → 0 < φ n) : thetaLebesgueMeasure m {x ∈ paperIrrationalSet m |
      ∃ᶠ n : ℕ in atTop, φ n < (thetaDigit m x n : ℝ)} = 1 ↔ ¬ Summable fun n ↦ 1 / φ (n + 1) := by
  rw [measure_congr (paperIrrationalSet_borelBernstein_ae_eq hm φ)]
  exact thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_one_iff hm hφ
/-- `paperIrrationalSet m` form of Theorem `th.B-B` measure-zero `iff` under
`thetaGaussMeasure m`. -/
theorem thetaGaussMeasure_paperIrrationalSet_borelBernstein_eq_zero_iff {m : ℕ} (hm : 1 ≤ m)
    {φ : ℕ → ℝ} (hφ : ∀ n, 1 ≤ n → 0 < φ n) : thetaGaussMeasure m {x ∈ paperIrrationalSet m |
      ∃ᶠ n : ℕ in atTop, φ n < (thetaDigit m x n : ℝ)} = 0 ↔ Summable fun n ↦ 1 / φ (n + 1) := by
  rw [measure_congr (paperIrrationalSet_borelBernstein_ae_eq_thetaGaussMeasure hm φ)]
  exact thetaGaussMeasure_thetaBorelBernsteinSet_eq_zero_iff hm hφ
/-- `paperIrrationalSet m` form of Theorem `th.B-B` measure-one `iff` under
`thetaGaussMeasure m`. -/
theorem thetaGaussMeasure_paperIrrationalSet_borelBernstein_eq_one_iff {m : ℕ} (hm : 1 ≤ m)
    {φ : ℕ → ℝ} (hφ : ∀ n, 1 ≤ n → 0 < φ n) : thetaGaussMeasure m {x ∈ paperIrrationalSet m |
      ∃ᶠ n : ℕ in atTop, φ n < (thetaDigit m x n : ℝ)} = 1 ↔ ¬ Summable fun n ↦ 1 / φ (n + 1) := by
  rw [measure_congr (paperIrrationalSet_borelBernstein_ae_eq_thetaGaussMeasure hm φ)]
  exact thetaGaussMeasure_thetaBorelBernsteinSet_eq_one_iff hm hφ

/-- Almost-everywhere upper bound under `thetaLebesgueMeasure m` when `∑' n, 1 / φ (n + 1)`
converges. -/
theorem ae_eventually_thetaDigit_le_of_summable {m : ℕ} (hm : 1 ≤ m) {φ : ℕ → ℝ}
    (hφ : ∀ n, 1 ≤ n → 0 < φ n) (hs : Summable fun n ↦ 1 / φ (n + 1)) :
    ∀ᵐ x ∂thetaLebesgueMeasure m, ∀ᶠ n : ℕ in atTop, (thetaDigit m x n : ℝ) ≤ φ n := by
  have hP := isProbabilityMeasure_thetaLebesgueMeasure hm
  have hae_irr : ∀ᵐ x ∂thetaLebesgueMeasure m, x ∈ thetaIrrationalSet m := by
    rw [ae_iff]; exact (prob_compl_eq_zero_iff (measurableSet_thetaIrrationalSet m)).mpr
      (thetaLebesgueMeasure_thetaIrrationalSet_eq_one hm)
  have hae_nbb : ∀ᵐ x ∂thetaLebesgueMeasure m, x ∉ thetaBorelBernsteinSet m φ := by
    rw [ae_iff]; simp only [not_not]
    exact thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_zero hm hφ hs
  filter_upwards [hae_irr, hae_nbb] with x hx_irr hx_nbb
  have hnot : ¬ (∃ᶠ n : ℕ in atTop, φ n < (thetaDigit m x n : ℝ)) := fun hf ↦ hx_nbb ⟨hx_irr, hf⟩
  rw [not_frequently] at hnot; exact hnot.mono fun _ hn ↦ not_lt.mp hn
/-- Almost-everywhere upper bound under `thetaGaussMeasure m` when `∑' n, 1 / φ (n + 1)`
converges. -/
theorem ae_eventually_thetaDigit_le_of_summable_thetaGaussMeasure {m : ℕ} (hm : 1 ≤ m)
    {φ : ℕ → ℝ} (hφ : ∀ n, 1 ≤ n → 0 < φ n) (hs : Summable fun n ↦ 1 / φ (n + 1)) :
    ∀ᵐ x ∂thetaGaussMeasure m, ∀ᶠ n : ℕ in atTop, (thetaDigit m x n : ℝ) ≤ φ n :=
  (absolutelyContinuous_thetaGauss_thetaLebesgue hm).ae_le
    (ae_eventually_thetaDigit_le_of_summable hm hφ hs)
/-- Almost-everywhere infinitely-often lower bound under `thetaLebesgueMeasure m` when
`∑' n, 1 / φ (n + 1)` diverges. -/
theorem ae_frequently_lt_thetaDigit_of_not_summable {m : ℕ} (hm : 1 ≤ m) {φ : ℕ → ℝ}
    (hφ : ∀ n, 1 ≤ n → 0 < φ n) (hns : ¬ Summable fun n ↦ 1 / φ (n + 1)) :
    ∀ᵐ x ∂thetaLebesgueMeasure m, ∃ᶠ n : ℕ in atTop, φ n < (thetaDigit m x n : ℝ) := by
  have hP := isProbabilityMeasure_thetaLebesgueMeasure hm
  have hae_bb : ∀ᵐ x ∂thetaLebesgueMeasure m, x ∈ thetaBorelBernsteinSet m φ := by
    rw [ae_iff]; exact (prob_compl_eq_zero_iff (measurableSet_thetaBorelBernsteinSet m φ)).mpr
      (thetaLebesgueMeasure_thetaBorelBernsteinSet_eq_one hm hφ hns)
  exact hae_bb.mono fun _ hx ↦ hx.2
/-- Almost-everywhere infinitely-often lower bound under `thetaGaussMeasure m` when
`∑' n, 1 / φ (n + 1)` diverges. -/
theorem ae_frequently_lt_thetaDigit_of_not_summable_thetaGaussMeasure {m : ℕ} (hm : 1 ≤ m)
    {φ : ℕ → ℝ} (hφ : ∀ n, 1 ≤ n → 0 < φ n) (hns : ¬ Summable fun n ↦ 1 / φ (n + 1)) :
    ∀ᵐ x ∂thetaGaussMeasure m, ∃ᶠ n : ℕ in atTop, φ n < (thetaDigit m x n : ℝ) :=
  (absolutelyContinuous_thetaGauss_thetaLebesgue hm).ae_le
    (ae_frequently_lt_thetaDigit_of_not_summable hm hφ hns)
end BorelBernsteinTheorem

/-! ### 3. Logarithmic Growth Corollary (`cor.3.2`) -/

section LogarithmicCorollary

/-- Divergence of the critical logarithmic series `∑' n : ℕ, 1 / ((n : ℝ) * Real.log (n : ℝ))`. -/
theorem not_summable_one_div_nat_mul_log :
    ¬ Summable fun n : ℕ ↦ 1 / ((n : ℝ) * Real.log (n : ℝ)) := fun hs ↦
  Real.not_summable_one_div_add_two_mul_log
    (((_root_.summable_nat_add_iff 2).mpr hs).congr fun _ ↦ by push_cast; rfl)
/-- Convergence of the Bertrand logarithmic `p`-series
`∑' n : ℕ, 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ (1 + ε))` for `0 < ε`. -/
theorem summable_one_div_nat_mul_log_rpow {ε : ℝ} (hε : 0 < ε) :
    Summable fun n : ℕ ↦ 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ (1 + ε)) :=
  (_root_.summable_nat_add_iff 2).mp
    ((Real.summable_bertrand_iff.mpr (by linarith : (1 : ℝ) < 1 + ε)).congr
      fun _ ↦ by push_cast; rfl)
private noncomputable def logThreshold (n : ℕ) : ℝ :=
  if n ≤ 1 then 1 else (n : ℝ) * Real.log (n : ℝ)
private noncomputable def logRpowThreshold (ε : ℝ) (n : ℕ) : ℝ :=
  if n ≤ 1 then 1 else (n : ℝ) * (Real.log (n : ℝ)) ^ (1 + ε)
private lemma logThreshold_pos {n : ℕ} (_ : 1 ≤ n) : 0 < logThreshold n := by
  dsimp only [logThreshold]; split_ifs
  · exact zero_lt_one
  · have := Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n); positivity
private lemma logRpowThreshold_pos (ε : ℝ) {n : ℕ} (_ : 1 ≤ n) :
    0 < logRpowThreshold ε n := by
  dsimp only [logRpowThreshold]; split_ifs
  · exact zero_lt_one
  · have := Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n); positivity
private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg] at hhalf; have hpos := (Real.exp_pos (1 / 2 : ℝ)).le
  have hle2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [le_inv_comm₀ (by positivity) (Real.exp_pos _)] at hhalf; linarith
  rw [show Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) by
    rw [← Real.exp_add]; norm_num]
  nlinarith
private lemma one_lt_log_of_five_le {n : ℕ} (hn : 5 ≤ n) : 1 < Real.log (n : ℝ) := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1)
    (lt_of_le_of_lt exp_one_le_four (by exact_mod_cast (by omega : 4 < n)))
/-- Sharp simultaneous logarithmic growth corollary (`cor.3.2`) under `thetaLebesgueMeasure m`:
for `thetaLebesgueMeasure m`-a.e. `x`, `n * Real.log n < a_n(x)` infinitely often while
simultaneously, for every `ε > 0`, `a_n(x) < n * (Real.log n) ^ (1 + ε)` for all sufficiently
large `n`. -/
theorem theta_borelBernstein_log_cor {m : ℕ} (hm : 1 ≤ m) :
    ∀ᵐ x ∂thetaLebesgueMeasure m,
      (∃ᶠ n : ℕ in atTop, (n : ℝ) * Real.log (n : ℝ) < (thetaDigit m x n : ℝ)) ∧
        ∀ ε : ℝ, 0 < ε →
          ∀ᶠ n : ℕ in atTop, (thetaDigit m x n : ℝ) < (n : ℝ) * (Real.log (n : ℝ)) ^ (1 + ε) := by
  have hnot : ¬ Summable fun n : ℕ ↦ 1 / logThreshold (n + 1) := fun hs ↦
    Real.not_summable_one_div_add_two_mul_log
      (((_root_.summable_nat_add_iff 1).mpr hs).congr fun n ↦ by
        simp only [logThreshold, show ¬ (n + 1 + 1 ≤ 1) by omega, ↓reduceIte]
        rw [show ((n + 1 + 1 : ℕ) : ℝ) = (n + 2 : ℝ) by push_cast; ring])
  have hae_freq : ∀ᵐ x ∂thetaLebesgueMeasure m,
      ∃ᶠ n : ℕ in atTop, (n : ℝ) * Real.log (n : ℝ) < (thetaDigit m x n : ℝ) := by
    filter_upwards [ae_frequently_lt_thetaDigit_of_not_summable hm
      (fun _ hn ↦ logThreshold_pos hn) hnot] with x hx
    refine (hx.and_eventually (eventually_ge_atTop (2 : ℕ))).mono fun n ⟨hlt, hn2⟩ ↦ ?_
    simpa only [logThreshold, show ¬ (n ≤ 1) by omega, ↓reduceIte] using hlt
  have hae_k : ∀ k : ℕ, ∀ᵐ x ∂thetaLebesgueMeasure m, ∀ᶠ n : ℕ in atTop,
      (thetaDigit m x n : ℝ) ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ (1 + 1 / ((k : ℝ) + 1)) := by
    intro k; have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hs_k : Summable fun n : ℕ ↦ 1 / logRpowThreshold (1 / ((k : ℝ) + 1)) (n + 1) :=
      (_root_.summable_nat_add_iff 1).mp ((Real.summable_bertrand_iff.mpr
        (by linarith : (1 : ℝ) < 1 + 1 / ((k : ℝ) + 1))).congr fun n ↦ by
        simp only [logRpowThreshold, show ¬ (n + 1 + 1 ≤ 1) by omega, ↓reduceIte]
        rw [show ((n + 1 + 1 : ℕ) : ℝ) = (n + 2 : ℝ) by push_cast; ring])
    filter_upwards [ae_eventually_thetaDigit_le_of_summable hm
      (fun _ hn ↦ logRpowThreshold_pos _ hn) hs_k] with x hx
    refine (hx.and (eventually_ge_atTop (2 : ℕ))).mono fun n ⟨h1, hn2⟩ ↦ ?_
    simpa only [logRpowThreshold, show ¬ (n ≤ 1) by omega, ↓reduceIte] using h1
  rw [← ae_all_iff] at hae_k
  filter_upwards [hae_freq, hae_k] with x hx_freq hx_all
  refine ⟨hx_freq, fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ((hx_all k).and (eventually_ge_atTop (5 : ℕ))).mono fun n ⟨hle, hn5⟩ ↦ ?_
  have hrpow := Real.rpow_lt_rpow_of_exponent_lt (one_lt_log_of_five_le hn5)
    (by linarith : 1 + 1 / ((k : ℝ) + 1) < 1 + ε)
  exact hle.trans_lt (mul_lt_mul_of_pos_left hrpow (by exact_mod_cast (by omega : 0 < n)))
/-- Simultaneous logarithmic growth corollary (`cor.3.2`) under `thetaGaussMeasure m`. -/
theorem theta_borelBernstein_log_cor_thetaGaussMeasure {m : ℕ} (hm : 1 ≤ m) :
    ∀ᵐ x ∂thetaGaussMeasure m,
      (∃ᶠ n : ℕ in atTop, (n : ℝ) * Real.log (n : ℝ) < (thetaDigit m x n : ℝ)) ∧
        ∀ ε : ℝ, 0 < ε →
          ∀ᶠ n : ℕ in atTop, (thetaDigit m x n : ℝ) < (n : ℝ) * (Real.log (n : ℝ)) ^ (1 + ε) :=
  (absolutelyContinuous_thetaGauss_thetaLebesgue hm).ae_le (theta_borelBernstein_log_cor hm)
/-- Simultaneous logarithmic growth corollary (`cor.3.2`) under
`volume.restrict (Icc 0 (thetaParam m))`. -/
theorem theta_borelBernstein_log_cor_volume {m : ℕ} (hm : 1 ≤ m) :
    ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) (thetaParam m)),
      (∃ᶠ n : ℕ in atTop, (n : ℝ) * Real.log (n : ℝ) < (thetaDigit m x n : ℝ)) ∧
        ∀ ε : ℝ, 0 < ε →
          ∀ᶠ n : ℕ in atTop, (thetaDigit m x n : ℝ) < (n : ℝ) * (Real.log (n : ℝ)) ^ (1 + ε) := by
  have hae := theta_borelBernstein_log_cor hm
  have hne : ENNReal.ofReal (thetaParam m)⁻¹ ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (thetaParam_pos hm))
  rw [ae_iff, thetaLebesgueMeasure_def, smul_apply, smul_eq_mul, mul_eq_zero] at hae
  rw [ae_iff]; exact hae.resolve_left hne
/-- Single-`ε` logarithmic upper bound corollary under `thetaLebesgueMeasure m`. -/
theorem ae_eventually_thetaDigit_lt_mul_log_rpow {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂thetaLebesgueMeasure m,
      ∀ᶠ n : ℕ in atTop, (thetaDigit m x n : ℝ) < (n : ℝ) * (Real.log (n : ℝ)) ^ (1 + ε) :=
  (theta_borelBernstein_log_cor hm).mono fun _ hx ↦ hx.2 ε hε
/-- Single-`ε` logarithmic upper bound corollary under `thetaGaussMeasure m`. -/
theorem ae_eventually_thetaDigit_lt_mul_log_rpow_thetaGaussMeasure {m : ℕ} (hm : 1 ≤ m)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂thetaGaussMeasure m,
      ∀ᶠ n : ℕ in atTop, (thetaDigit m x n : ℝ) < (n : ℝ) * (Real.log (n : ℝ)) ^ (1 + ε) :=
  (theta_borelBernstein_log_cor_thetaGaussMeasure hm).mono fun _ hx ↦ hx.2 ε hε
end LogarithmicCorollary
end Papers.arxiv_2309_12654.ThetaExpansion
