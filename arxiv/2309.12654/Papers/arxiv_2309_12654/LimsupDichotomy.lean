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

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Papers.arxiv_2309_12654.BorelBernstein

import Mathlib.Analysis.PSeries

/-!
# Exceedance Zero--One Law and $\limsup$ Dichotomy for Partial Maxima of $\theta$-Expansions

Formalization of Theorem 5.3 (`\label{th.5.3}`, `(5.5)`--`(5.6)`) and Corollary 5.4
(`\label{cor.5.4}`, `(5.7)`) from Section 5 of Sebe, Lascu, and Selmi (`arXiv:2309.12654`, lines
965--1006) on top of `Papers.«arxiv-2309.12654».BorelBernstein` under standard Lean axioms:
1. **Exceedance locus and series preliminaries**: `thetaMaxDigitExceedanceSet m φ`, measurability,
   bounded-above divergence (`main.tex` line 982), and `φ n → ∞` when `∑' n, 1 / φ (n + 1) < ∞`.
2. **Exceedance zero--one law (`th.5.3`)**: for `1 ≤ m` and positive nondecreasing `{φ(n)}_{n ≥ 1}`,
   `L_N(x) > φ(N)` has finitely or infinitely many solutions `N ≥ 1` a.e. (under
   `thetaLebesgueMeasure m`, `thetaGaussMeasure m`, and `volume.restrict (Icc 0 (thetaParam m))`)
   according as `∑' n, 1 / φ (n + 1)` converges or diverges.
3. **Zero--infinity $\limsup$ dichotomy (`cor.5.4`)**: Abel--Dini slow multipliers in both the
   convergent (`α_n ↗ ∞`, `∑ α_n / φ(n) < ∞`, `φ(n) / α_n` nondecreasing) and divergent
   (`α_n ↘ 0`, `∑ α_n / φ(n) = ∞`) cases, giving `limsup_{N → ∞} L_N(x) / φ(N) ∈ {0, ⊤}` a.e.
4. **Concrete non-vacuity witnesses**: explicit evaluations at `m = 1, 2` for `φ n = n ^ 2` and `n`.
- **Source correspondence**: `main.tex`, lines 965--1006.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2309_12654.ThetaExpansion

/-! ### 1. Exceedance Set, Measure Transfers, and Series Preliminaries -/

section ExceedancePreliminaries
/-- Points $x \in \Omega_\theta$ satisfying `φ N < L_N(x)` for infinitely many horizons $N$. -/
noncomputable def thetaMaxDigitExceedanceSet (m : ℕ) (φ : ℕ → ℝ) : Set ℝ :=
  {x ∈ thetaIrrationalSet m | ∃ᶠ N : ℕ in atTop, φ N < (thetaMaxDigit m N x : ℝ)}
/-- Unapplied definitional identity for `thetaMaxDigitExceedanceSet`. -/
theorem thetaMaxDigitExceedanceSet_def (m : ℕ) (φ : ℕ → ℝ) : thetaMaxDigitExceedanceSet m φ =
    {x ∈ thetaIrrationalSet m | ∃ᶠ N : ℕ in atTop, φ N < (thetaMaxDigit m N x : ℝ)} := by rfl
/-- Membership characterization for `thetaMaxDigitExceedanceSet`. -/
@[simp, grind =] theorem mem_thetaMaxDigitExceedanceSet_iff {m : ℕ} {φ : ℕ → ℝ} {x : ℝ} :
    x ∈ thetaMaxDigitExceedanceSet m φ ↔
      x ∈ thetaIrrationalSet m ∧ ∃ᶠ N : ℕ in atTop, φ N < (thetaMaxDigit m N x : ℝ) := by rfl
/-- Borel measurability of `thetaMaxDigitExceedanceSet m φ`. -/
theorem measurableSet_thetaMaxDigitExceedanceSet (m : ℕ) (φ : ℕ → ℝ) :
    MeasurableSet (thetaMaxDigitExceedanceSet m φ) := by
  have heq : thetaMaxDigitExceedanceSet m φ = thetaIrrationalSet m ∩
      ⋂ M : ℕ, ⋃ N ∈ Ici M, {x : ℝ | φ N < (thetaMaxDigit m N x : ℝ)} := by
    ext x; simp [mem_thetaMaxDigitExceedanceSet_iff, frequently_atTop]
  rw [heq]; exact (measurableSet_thetaIrrationalSet m).inter <| MeasurableSet.iInter fun _ ↦
    MeasurableSet.biUnion (Set.to_countable _) fun N _ ↦ measurableSet_lt measurable_const
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_thetaMaxDigit m N))
private lemma ae_thetaGaussMeasure_iff {m : ℕ} (hm : 1 ≤ m) {P : ℝ → Prop} :
    (∀ᵐ x ∂thetaGaussMeasure m, P x) ↔ (∀ᵐ x ∂thetaLebesgueMeasure m, P x) :=
  ⟨fun h ↦ absolutelyContinuous_thetaLebesgue_thetaGauss hm h,
   fun h ↦ absolutelyContinuous_thetaGauss_thetaLebesgue hm h⟩
private lemma ae_volume_restrict_Icc_iff {m : ℕ} (hm : 1 ≤ m) {P : ℝ → Prop} :
    (∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) (thetaParam m)), P x) ↔
      (∀ᵐ x ∂thetaLebesgueMeasure m, P x) := by
  have hne := ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (thetaParam_pos hm))
  simp only [ae_iff, thetaLebesgueMeasure_def, smul_apply, smul_eq_mul, mul_eq_zero]
  exact ⟨Or.inr, fun h ↦ h.resolve_left hne⟩
private lemma thetaLebesgueMeasure_Icc_eq_one {m : ℕ} (hm : 1 ≤ m) :
    thetaLebesgueMeasure m (Icc (0 : ℝ) (thetaParam m)) = 1 := by
  have := isProbabilityMeasure_thetaLebesgueMeasure hm
  exact le_antisymm prob_le_one <| (thetaLebesgueMeasure_thetaIrrationalSet_eq_one hm).symm.trans_le
    (measure_mono fun _ hx ↦ Ioo_subset_Icc_self hx.1)
private lemma lebesgue_exceedance_congr {m : ℕ} (hm : 1 ≤ m) {S : Set ℝ} (hS : MeasurableSet S)
    (h1 : thetaLebesgueMeasure m S = 1) (φ : ℕ → ℝ) :
    thetaLebesgueMeasure m {x ∈ S | ∃ᶠ N : ℕ in atTop, φ N < (thetaMaxDigit m N x : ℝ)} =
      thetaLebesgueMeasure m (thetaMaxDigitExceedanceSet m φ) := by
  have := isProbabilityMeasure_thetaLebesgueMeasure hm
  have hae1 : ∀ᵐ x ∂thetaLebesgueMeasure m, x ∈ S :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hS).mpr h1)
  have hae2 : ∀ᵐ x ∂thetaLebesgueMeasure m, x ∈ thetaIrrationalSet m := ae_iff.mpr <|
    (prob_compl_eq_zero_iff (measurableSet_thetaIrrationalSet m)).mpr
      (thetaLebesgueMeasure_thetaIrrationalSet_eq_one hm)
  rw [thetaMaxDigitExceedanceSet_def]; exact measure_congr <| (hae1.and hae2).mono fun _ ⟨h1, h2⟩ ↦
    ⟨fun h ↦ ⟨h2, h.2⟩, fun h ↦ ⟨h1, h.2⟩⟩
/-- If `φ n > 0` for `n ≥ 1` and `{φ (n + 1)}` is bounded above, `∑' n, 1 / φ (n + 1)` diverges. -/
theorem not_summable_one_div_of_bddAbove {φ : ℕ → ℝ} (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n)
    (hbdd : BddAbove (Set.range fun n : ℕ ↦ φ (n + 1))) :
    ¬ Summable fun n : ℕ ↦ 1 / φ (n + 1) := by
  obtain ⟨M, hM⟩ := hbdd; intro hs
  have hM_pos : 0 < M := (hφ_pos 1 le_rfl).trans_le (hM ⟨0, rfl⟩)
  obtain ⟨n, hn⟩ := (hs.tendsto_atTop_zero.eventually (gt_mem_nhds (one_div_pos.mpr hM_pos))).exists
  linarith [one_div_le_one_div_of_le (hφ_pos (n + 1) (by omega)) (hM ⟨n, rfl⟩)]
/-- If `φ n > 0` for `n ≥ 1` and `∑' n, 1 / φ (n + 1)` converges, then `φ n → +∞` as `n → ∞`. -/
theorem tendsto_atTop_of_pos_of_summable_one_div {φ : ℕ → ℝ} (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n)
    (hs : Summable fun n : ℕ ↦ 1 / φ (n + 1)) : Tendsto φ atTop atTop := by
  rw [tendsto_atTop_atTop]; intro b
  have hM_pos : 0 < max b 1 := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hs.tendsto_atTop_zero.eventually (gt_mem_nhds (one_div_pos.mpr hM_pos)))
  exact ⟨N + 1, fun n hn ↦ (le_max_left b 1).trans ((one_div_lt_one_div (hφ_pos n (by omega))
    hM_pos).mp (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hN (n - 1) (by omega))).le⟩
private lemma finite_exceedance_iff_eventually_le {m : ℕ} {φ : ℕ → ℝ} {x : ℝ} :
    {N : ℕ | 1 ≤ N ∧ φ N < (thetaMaxDigit m N x : ℝ)}.Finite ↔
      ∀ᶠ N : ℕ in atTop, (thetaMaxDigit m N x : ℝ) ≤ φ N := by
  classical
  rw [← not_not (a := Set.Finite _), ← Set.Infinite, ← Nat.frequently_atTop_iff_infinite,
    not_frequently]
  exact ⟨fun h ↦ (h.and (eventually_ge_atTop 1)).mono fun _ ⟨hn, h1⟩ ↦ not_lt.mp fun hlt ↦
    hn ⟨h1, hlt⟩, fun h ↦ h.mono fun _ hle ⟨_, hlt⟩ ↦ not_lt_of_ge hle hlt⟩
private lemma infinite_exceedance_iff_frequently_lt {m : ℕ} {φ : ℕ → ℝ} {x : ℝ} :
    {N : ℕ | 1 ≤ N ∧ φ N < (thetaMaxDigit m N x : ℝ)}.Infinite ↔
      ∃ᶠ N : ℕ in atTop, φ N < (thetaMaxDigit m N x : ℝ) := by
  rw [← Nat.frequently_atTop_iff_infinite]
  exact ⟨fun h ↦ h.mono fun _ hN ↦ hN.2,
    fun h ↦ (h.and_eventually (eventually_ge_atTop 1)).mono fun _ ⟨hlt, h1⟩ ↦ ⟨h1, hlt⟩⟩
private lemma eventually_thetaMaxDigit_le_of_eventually_thetaDigit_le {m : ℕ} {φ : ℕ → ℝ}
    (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j) (hφ_top : Tendsto φ atTop atTop)
    {x : ℝ} (hx : ∀ᶠ n : ℕ in atTop, (thetaDigit m x n : ℝ) ≤ φ n) :
    ∀ᶠ N : ℕ in atTop, (thetaMaxDigit m N x : ℝ) ≤ φ N := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hx.and (eventually_ge_atTop 1))
  obtain ⟨N₁, hN₁⟩ := (tendsto_atTop_atTop.mp hφ_top) (thetaMaxDigit m N₀ x : ℝ)
  refine eventually_atTop.mpr ⟨max N₀ (max N₁ 1), fun N hN ↦ ?_⟩
  have h1N : 1 ≤ N := (le_max_right N₁ 1).trans ((le_max_right N₀ _).trans hN)
  obtain ⟨n, hn_mem, hn_sup⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 N)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h1N⟩⟩ (thetaDigit m x)
  rw [thetaMaxDigit_def, hn_sup]; obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn_mem
  rcases le_or_gt n N₀ with hnN₀ | hN₀n
  · exact (by exact_mod_cast thetaDigit_le_thetaMaxDigit x hn1 hnN₀ :
      (thetaDigit m x n : ℝ) ≤ thetaMaxDigit m N₀ x).trans
        (hN₁ N ((le_max_left N₁ 1).trans ((le_max_right N₀ _).trans hN)))
  · exact (hN₀ n hN₀n.le).1.trans (hφ_mono hn1 hnN)
private lemma frequently_lt_thetaMaxDigit_of_frequently_lt_thetaDigit {m : ℕ} {φ : ℕ → ℝ} {x : ℝ}
    (hx : ∃ᶠ n : ℕ in atTop, φ n < (thetaDigit m x n : ℝ)) :
    ∃ᶠ N : ℕ in atTop, φ N < (thetaMaxDigit m N x : ℝ) :=
  (hx.and_eventually (eventually_ge_atTop 1)).mono fun _ ⟨hlt, h1⟩ ↦
    hlt.trans_le (by exact_mod_cast thetaDigit_le_thetaMaxDigit x h1 le_rfl)
end ExceedancePreliminaries
/-! ### 2. Exceedance Zero--One Law for Partial Maxima -/
section ExceedanceZeroOneLaw
variable {m : ℕ} {φ : ℕ → ℝ}

/-- Convergent-series upper bound for partial maxima under `thetaLebesgueMeasure m`. -/
theorem ae_eventually_thetaMaxDigit_le_of_summable (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j)
    (hs : Summable fun n : ℕ ↦ 1 / φ (n + 1)) :
    ∀ᵐ x ∂thetaLebesgueMeasure m, ∀ᶠ N : ℕ in atTop, (thetaMaxDigit m N x : ℝ) ≤ φ N :=
  (ae_eventually_thetaDigit_le_of_summable hm hφ_pos hs).mono fun _ ↦
    eventually_thetaMaxDigit_le_of_eventually_thetaDigit_le hφ_mono
      (tendsto_atTop_of_pos_of_summable_one_div hφ_pos hs)
/-- Convergent-series upper bound for partial maxima under `thetaGaussMeasure m`. -/
theorem ae_eventually_thetaMaxDigit_le_of_summable_thetaGaussMeasure (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j)
    (hs : Summable fun n : ℕ ↦ 1 / φ (n + 1)) :
    ∀ᵐ x ∂thetaGaussMeasure m, ∀ᶠ N : ℕ in atTop, (thetaMaxDigit m N x : ℝ) ≤ φ N :=
  (ae_thetaGaussMeasure_iff hm).mpr
    (ae_eventually_thetaMaxDigit_le_of_summable hm hφ_pos hφ_mono hs)
/-- Convergent-series upper bound under `volume.restrict (Icc 0 (thetaParam m))`. -/
theorem ae_eventually_thetaMaxDigit_le_of_summable_volume (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j)
    (hs : Summable fun n : ℕ ↦ 1 / φ (n + 1)) :
    ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) (thetaParam m)),
      ∀ᶠ N : ℕ in atTop, (thetaMaxDigit m N x : ℝ) ≤ φ N :=
  (ae_volume_restrict_Icc_iff hm).mpr
    (ae_eventually_thetaMaxDigit_le_of_summable hm hφ_pos hφ_mono hs)
/-- Convergent-series finite-exceedance law under `thetaLebesgueMeasure m`. -/
theorem ae_finite_thetaMaxDigit_gt_of_summable (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j)
    (hs : Summable fun n : ℕ ↦ 1 / φ (n + 1)) :
    ∀ᵐ x ∂thetaLebesgueMeasure m, {N : ℕ | 1 ≤ N ∧ φ N < (thetaMaxDigit m N x : ℝ)}.Finite :=
  (ae_eventually_thetaMaxDigit_le_of_summable hm hφ_pos hφ_mono hs).mono fun _ ↦
    finite_exceedance_iff_eventually_le.mpr
/-- Convergent-series finite-exceedance law under `thetaGaussMeasure m`. -/
theorem ae_finite_thetaMaxDigit_gt_of_summable_thetaGaussMeasure (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j)
    (hs : Summable fun n : ℕ ↦ 1 / φ (n + 1)) :
    ∀ᵐ x ∂thetaGaussMeasure m, {N : ℕ | 1 ≤ N ∧ φ N < (thetaMaxDigit m N x : ℝ)}.Finite :=
  (ae_thetaGaussMeasure_iff hm).mpr (ae_finite_thetaMaxDigit_gt_of_summable hm hφ_pos hφ_mono hs)
/-- Convergent-series finite-exceedance law under `volume.restrict (Icc 0 (thetaParam m))`. -/
theorem ae_finite_thetaMaxDigit_gt_of_summable_volume (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j)
    (hs : Summable fun n : ℕ ↦ 1 / φ (n + 1)) :
    ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) (thetaParam m)),
      {N : ℕ | 1 ≤ N ∧ φ N < (thetaMaxDigit m N x : ℝ)}.Finite :=
  (ae_volume_restrict_Icc_iff hm).mpr (ae_finite_thetaMaxDigit_gt_of_summable hm hφ_pos hφ_mono hs)
/-- Divergent-series infinitely-often exceedance law under `thetaLebesgueMeasure m`. -/
theorem ae_frequently_lt_thetaMaxDigit_of_not_summable (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hns : ¬ Summable fun n : ℕ ↦ 1 / φ (n + 1)) :
    ∀ᵐ x ∂thetaLebesgueMeasure m, ∃ᶠ N : ℕ in atTop, φ N < (thetaMaxDigit m N x : ℝ) :=
  (ae_frequently_lt_thetaDigit_of_not_summable hm hφ_pos hns).mono fun _ ↦
    frequently_lt_thetaMaxDigit_of_frequently_lt_thetaDigit
/-- Divergent-series infinitely-often exceedance law under `thetaGaussMeasure m`. -/
theorem ae_frequently_lt_thetaMaxDigit_of_not_summable_thetaGaussMeasure (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hns : ¬ Summable fun n : ℕ ↦ 1 / φ (n + 1)) :
    ∀ᵐ x ∂thetaGaussMeasure m, ∃ᶠ N : ℕ in atTop, φ N < (thetaMaxDigit m N x : ℝ) :=
  (ae_thetaGaussMeasure_iff hm).mpr (ae_frequently_lt_thetaMaxDigit_of_not_summable hm hφ_pos hns)
/-- Divergent-series infinitely-often law under `volume.restrict (Icc 0 (thetaParam m))`. -/
theorem ae_frequently_lt_thetaMaxDigit_of_not_summable_volume (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hns : ¬ Summable fun n : ℕ ↦ 1 / φ (n + 1)) :
    ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) (thetaParam m)),
      ∃ᶠ N : ℕ in atTop, φ N < (thetaMaxDigit m N x : ℝ) :=
  (ae_volume_restrict_Icc_iff hm).mpr (ae_frequently_lt_thetaMaxDigit_of_not_summable hm hφ_pos hns)
/-- Divergent-series infinite-exceedance law under `thetaLebesgueMeasure m`. -/
theorem ae_infinite_thetaMaxDigit_gt_of_not_summable (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hns : ¬ Summable fun n : ℕ ↦ 1 / φ (n + 1)) :
    ∀ᵐ x ∂thetaLebesgueMeasure m, {N : ℕ | 1 ≤ N ∧ φ N < (thetaMaxDigit m N x : ℝ)}.Infinite :=
  (ae_frequently_lt_thetaMaxDigit_of_not_summable hm hφ_pos hns).mono fun _ ↦
    infinite_exceedance_iff_frequently_lt.mpr
/-- Divergent-series infinite-exceedance law under `thetaGaussMeasure m`. -/
theorem ae_infinite_thetaMaxDigit_gt_of_not_summable_thetaGaussMeasure (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hns : ¬ Summable fun n : ℕ ↦ 1 / φ (n + 1)) :
    ∀ᵐ x ∂thetaGaussMeasure m, {N : ℕ | 1 ≤ N ∧ φ N < (thetaMaxDigit m N x : ℝ)}.Infinite :=
  (ae_thetaGaussMeasure_iff hm).mpr (ae_infinite_thetaMaxDigit_gt_of_not_summable hm hφ_pos hns)
/-- Divergent-series infinite-exceedance law under `volume.restrict (Icc 0 (thetaParam m))`. -/
theorem ae_infinite_thetaMaxDigit_gt_of_not_summable_volume (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hns : ¬ Summable fun n : ℕ ↦ 1 / φ (n + 1)) :
    ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) (thetaParam m)),
      {N : ℕ | 1 ≤ N ∧ φ N < (thetaMaxDigit m N x : ℝ)}.Infinite :=
  (ae_volume_restrict_Icc_iff hm).mpr (ae_infinite_thetaMaxDigit_gt_of_not_summable hm hφ_pos hns)
private lemma thetaLebesgueMeasure_exceedance_zero_and_one (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j) :
    (Summable (fun n : ℕ ↦ 1 / φ (n + 1)) →
      thetaLebesgueMeasure m (thetaMaxDigitExceedanceSet m φ) = 0) ∧
    (¬ Summable (fun n : ℕ ↦ 1 / φ (n + 1)) →
      thetaLebesgueMeasure m (thetaMaxDigitExceedanceSet m φ) = 1) := by
  have := isProbabilityMeasure_thetaLebesgueMeasure hm
  refine ⟨fun hs ↦ ?_, fun hns ↦ ?_⟩
  · have hsub : thetaMaxDigitExceedanceSet m φ ⊆
        {x : ℝ | ¬ ∀ᶠ N : ℕ in atTop, (thetaMaxDigit m N x : ℝ) ≤ φ N} := fun _ hx hev ↦ by
      obtain ⟨_, h1, h2⟩ := ((mem_thetaMaxDigitExceedanceSet_iff.mp hx).2.and_eventually hev).exists
      exact not_lt_of_ge h2 h1
    exact measure_mono_null hsub
      (ae_iff.mp (ae_eventually_thetaMaxDigit_le_of_summable hm hφ_pos hφ_mono hs))
  · have hae_irr : ∀ᵐ x ∂thetaLebesgueMeasure m, x ∈ thetaIrrationalSet m := ae_iff.mpr <|
      (prob_compl_eq_zero_iff (measurableSet_thetaIrrationalSet m)).mpr
        (thetaLebesgueMeasure_thetaIrrationalSet_eq_one hm)
    exact (prob_compl_eq_zero_iff (measurableSet_thetaMaxDigitExceedanceSet m φ)).mp <| ae_iff.mp <|
      (hae_irr.and (ae_frequently_lt_thetaMaxDigit_of_not_summable hm hφ_pos hns)).mono fun _ h ↦
        mem_thetaMaxDigitExceedanceSet_iff.mpr h
/-- Measure-zero criterion for `thetaMaxDigitExceedanceSet m φ` under `thetaLebesgueMeasure m`. -/
theorem thetaLebesgueMeasure_thetaMaxDigit_frequently_gt_eq_zero_iff (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j) :
    thetaLebesgueMeasure m (thetaMaxDigitExceedanceSet m φ) = 0 ↔
      Summable fun n : ℕ ↦ 1 / φ (n + 1) :=
  have h01 := thetaLebesgueMeasure_exceedance_zero_and_one hm hφ_pos hφ_mono
  ⟨fun hz ↦ Classical.byContradiction fun hns ↦ zero_ne_one (hz.symm.trans (h01.2 hns)), h01.1⟩
/-- Measure-one criterion for `thetaMaxDigitExceedanceSet m φ` under `thetaLebesgueMeasure m`. -/
theorem thetaLebesgueMeasure_thetaMaxDigit_frequently_gt_eq_one_iff (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j) :
    thetaLebesgueMeasure m (thetaMaxDigitExceedanceSet m φ) = 1 ↔
      ¬ Summable fun n : ℕ ↦ 1 / φ (n + 1) :=
  have h01 := thetaLebesgueMeasure_exceedance_zero_and_one hm hφ_pos hφ_mono
  ⟨fun h1 hs ↦ zero_ne_one ((h01.1 hs).symm.trans h1), h01.2⟩
/-- Measure-zero characterization on `paperIrrationalSet m` under `thetaLebesgueMeasure m`. -/
theorem thetaLebesgueMeasure_paperIrrationalSet_thetaMaxDigit_frequently_gt_eq_zero_iff (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j) :
    thetaLebesgueMeasure m
        {x ∈ paperIrrationalSet m | ∃ᶠ N : ℕ in atTop, φ N < (thetaMaxDigit m N x : ℝ)} = 0 ↔
      Summable fun n : ℕ ↦ 1 / φ (n + 1) := by
  rw [lebesgue_exceedance_congr hm (measurableSet_paperIrrationalSet m)
    (thetaLebesgueMeasure_paperIrrationalSet_eq_one hm)]
  exact thetaLebesgueMeasure_thetaMaxDigit_frequently_gt_eq_zero_iff hm hφ_pos hφ_mono
/-- Measure-one characterization on `paperIrrationalSet m` under `thetaLebesgueMeasure m`. -/
theorem thetaLebesgueMeasure_paperIrrationalSet_thetaMaxDigit_frequently_gt_eq_one_iff (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j) :
    thetaLebesgueMeasure m
        {x ∈ paperIrrationalSet m | ∃ᶠ N : ℕ in atTop, φ N < (thetaMaxDigit m N x : ℝ)} = 1 ↔
      ¬ Summable fun n : ℕ ↦ 1 / φ (n + 1) := by
  rw [lebesgue_exceedance_congr hm (measurableSet_paperIrrationalSet m)
    (thetaLebesgueMeasure_paperIrrationalSet_eq_one hm)]
  exact thetaLebesgueMeasure_thetaMaxDigit_frequently_gt_eq_one_iff hm hφ_pos hφ_mono
/-- Measure-zero characterization on `Icc 0 (thetaParam m)` under `thetaLebesgueMeasure m`. -/
theorem thetaLebesgueMeasure_Icc_thetaMaxDigit_frequently_gt_eq_zero_iff (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j) :
    thetaLebesgueMeasure m
        {x ∈ Icc (0 : ℝ) (thetaParam m) | ∃ᶠ N : ℕ in atTop, φ N < (thetaMaxDigit m N x : ℝ)} = 0 ↔
      Summable fun n : ℕ ↦ 1 / φ (n + 1) := by
  rw [lebesgue_exceedance_congr hm measurableSet_Icc (thetaLebesgueMeasure_Icc_eq_one hm)]
  exact thetaLebesgueMeasure_thetaMaxDigit_frequently_gt_eq_zero_iff hm hφ_pos hφ_mono
/-- Measure-one characterization on `Icc 0 (thetaParam m)` under `thetaLebesgueMeasure m`. -/
theorem thetaLebesgueMeasure_Icc_thetaMaxDigit_frequently_gt_eq_one_iff (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j) :
    thetaLebesgueMeasure m
        {x ∈ Icc (0 : ℝ) (thetaParam m) | ∃ᶠ N : ℕ in atTop, φ N < (thetaMaxDigit m N x : ℝ)} = 1 ↔
      ¬ Summable fun n : ℕ ↦ 1 / φ (n + 1) := by
  rw [lebesgue_exceedance_congr hm measurableSet_Icc (thetaLebesgueMeasure_Icc_eq_one hm)]
  exact thetaLebesgueMeasure_thetaMaxDigit_frequently_gt_eq_one_iff hm hφ_pos hφ_mono
/-- Measure-zero criterion for `thetaMaxDigitExceedanceSet m φ` under `thetaGaussMeasure m`. -/
theorem thetaGaussMeasure_thetaMaxDigit_frequently_gt_eq_zero_iff (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j) :
    thetaGaussMeasure m (thetaMaxDigitExceedanceSet m φ) = 0 ↔
      Summable fun n : ℕ ↦ 1 / φ (n + 1) :=
  ⟨fun hz ↦ (thetaLebesgueMeasure_thetaMaxDigit_frequently_gt_eq_zero_iff hm hφ_pos hφ_mono).mp
      (absolutelyContinuous_thetaLebesgue_thetaGauss hm hz),
   fun hs ↦ absolutelyContinuous_thetaGauss_thetaLebesgue hm
      ((thetaLebesgueMeasure_thetaMaxDigit_frequently_gt_eq_zero_iff hm hφ_pos hφ_mono).mpr hs)⟩
/-- Measure-one criterion for `thetaMaxDigitExceedanceSet m φ` under `thetaGaussMeasure m`. -/
theorem thetaGaussMeasure_thetaMaxDigit_frequently_gt_eq_one_iff (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j) :
    thetaGaussMeasure m (thetaMaxDigitExceedanceSet m φ) = 1 ↔
      ¬ Summable fun n : ℕ ↦ 1 / φ (n + 1) := by
  have := isProbabilityMeasure_thetaLebesgueMeasure hm
  have := isProbabilityMeasure_thetaGaussMeasure hm
  rw [← prob_compl_eq_zero_iff (measurableSet_thetaMaxDigitExceedanceSet m φ),
    ← thetaLebesgueMeasure_thetaMaxDigit_frequently_gt_eq_one_iff hm hφ_pos hφ_mono,
    ← prob_compl_eq_zero_iff (measurableSet_thetaMaxDigitExceedanceSet m φ)]
  exact ⟨fun hz ↦ absolutelyContinuous_thetaLebesgue_thetaGauss hm hz,
    fun hz ↦ absolutelyContinuous_thetaGauss_thetaLebesgue hm hz⟩
/-- Complete finitely-vs-infinitely-many characterization under `thetaLebesgueMeasure m`. -/
theorem ae_thetaMaxDigit_gt_finite_or_infinite_iff (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j) :
    ((∀ᵐ x ∂thetaLebesgueMeasure m,
        {N : ℕ | 1 ≤ N ∧ φ N < (thetaMaxDigit m N x : ℝ)}.Finite) ↔
      Summable fun n : ℕ ↦ 1 / φ (n + 1)) ∧
    ((∀ᵐ x ∂thetaLebesgueMeasure m,
        {N : ℕ | 1 ≤ N ∧ φ N < (thetaMaxDigit m N x : ℝ)}.Infinite) ↔
      ¬ Summable fun n : ℕ ↦ 1 / φ (n + 1)) := by
  have := isProbabilityMeasure_thetaLebesgueMeasure hm
  refine ⟨⟨fun hfin ↦ Classical.byContradiction fun hns ↦ ?_,
      ae_finite_thetaMaxDigit_gt_of_summable hm hφ_pos hφ_mono⟩,
    ⟨fun hinf hs ↦ ?_, ae_infinite_thetaMaxDigit_gt_of_not_summable hm hφ_pos⟩⟩
  · obtain ⟨_, h1, h2⟩ :=
      (hfin.and (ae_infinite_thetaMaxDigit_gt_of_not_summable hm hφ_pos hns)).exists
    exact h2 h1
  · obtain ⟨_, h1, h2⟩ :=
      ((ae_finite_thetaMaxDigit_gt_of_summable hm hφ_pos hφ_mono hs).and hinf).exists
    exact h2 h1
/-- Complete finitely-vs-infinitely-many characterization under `thetaGaussMeasure m`. -/
theorem ae_thetaMaxDigit_gt_finite_or_infinite_iff_thetaGaussMeasure (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j) :
    ((∀ᵐ x ∂thetaGaussMeasure m, {N : ℕ | 1 ≤ N ∧ φ N < (thetaMaxDigit m N x : ℝ)}.Finite) ↔
      Summable fun n : ℕ ↦ 1 / φ (n + 1)) ∧
    ((∀ᵐ x ∂thetaGaussMeasure m, {N : ℕ | 1 ≤ N ∧ φ N < (thetaMaxDigit m N x : ℝ)}.Infinite) ↔
      ¬ Summable fun n : ℕ ↦ 1 / φ (n + 1)) := by
  rw [ae_thetaGaussMeasure_iff hm, ae_thetaGaussMeasure_iff hm]
  exact ae_thetaMaxDigit_gt_finite_or_infinite_iff hm hφ_pos hφ_mono
/-- Complete finitely-vs-infinitely-many characterization on `Icc 0 (thetaParam m)`. -/
theorem ae_thetaMaxDigit_gt_finite_or_infinite_iff_volume (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j) :
    ((∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) (thetaParam m)),
        {N : ℕ | 1 ≤ N ∧ φ N < (thetaMaxDigit m N x : ℝ)}.Finite) ↔
      Summable fun n : ℕ ↦ 1 / φ (n + 1)) ∧
    ((∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) (thetaParam m)),
        {N : ℕ | 1 ≤ N ∧ φ N < (thetaMaxDigit m N x : ℝ)}.Infinite) ↔
      ¬ Summable fun n : ℕ ↦ 1 / φ (n + 1)) := by
  rw [ae_volume_restrict_Icc_iff hm, ae_volume_restrict_Icc_iff hm]
  exact ae_thetaMaxDigit_gt_finite_or_infinite_iff hm hφ_pos hφ_mono
end ExceedanceZeroOneLaw

/-! ### 3. Abel--Dini Slow Multipliers and the Zero--Infinity $\limsup$ Dichotomy -/

section LimsupDichotomy

private def thresholdSet (M : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun j ↦ M j ≤ n
private lemma mem_thresholdSet_iff {M : ℕ → ℕ} (hM : StrictMono M) {n j : ℕ} :
    j ∈ thresholdSet M n ↔ M j ≤ n := by
  simp only [thresholdSet, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.lt_succ_of_le ((hM.id_le j).trans h), h⟩⟩
private lemma monotone_card_thresholdSet {M : ℕ → ℕ} (hM : StrictMono M) :
    Monotone fun n ↦ (thresholdSet M n).card := fun _ _ hle ↦
  Finset.card_le_card fun _ hj ↦
    (mem_thresholdSet_iff hM).mpr (((mem_thresholdSet_iff hM).mp hj).trans hle)
private lemma tendsto_card_thresholdSet_atTop {M : ℕ → ℕ} (hM : StrictMono M) :
    Tendsto (fun n : ℕ ↦ ((thresholdSet M n).card : ℝ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun B ↦ ⟨M ⌈max B 0⌉₊, fun n hn ↦ by
    have hsub : Finset.range (⌈max B 0⌉₊ + 1) ⊆ thresholdSet M n := fun j hj ↦
      (mem_thresholdSet_iff hM).mpr
        ((hM.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans hn)
    have hcard : ⌈max B 0⌉₊ + 1 ≤ (thresholdSet M n).card := by simpa using Finset.card_le_card hsub
    exact ((le_max_left B 0).trans (Nat.le_ceil _)).trans (Nat.cast_le.mpr (by omega))⟩
private lemma tendsto_tsum_tail_zero_of_summable {u : ℕ → ℝ} (hu : Summable u) :
    Tendsto (fun M : ℕ ↦ ∑' k : ℕ, u (M + k)) atTop (𝓝 0) := by
  have heq : ∀ M : ℕ, (∑' k : ℕ, u (M + k)) = (∑' k : ℕ, u k) - ∑ k ∈ Finset.range M, u k :=
    fun M ↦ by have h := hu.sum_add_tsum_nat_add M; simp_rw [add_comm _ M] at h; linarith
  simp_rw [heq]
  simpa [sub_self] using (tendsto_const_nhds (x := ∑' k : ℕ, u k)).sub hu.hasSum.tendsto_sum_nat

private lemma exists_raw_slow_divergent_multiplier {u : ℕ → ℝ} (hu_nn : ∀ n, 0 ≤ u n)
    (hu : Summable u) : ∃ β : ℕ → ℝ, (∀ n, 1 ≤ β n) ∧ Monotone β ∧ Tendsto β atTop atTop ∧
      Summable fun n : ℕ ↦ β (n + 1) * u n := by
  have hex : ∀ prev j : ℕ, ∃ m : ℕ, prev < m ∧ (∑' k : ℕ, u (m + k)) ≤ (1 / 2 : ℝ) ^ j :=
    fun prev j ↦ ((eventually_gt_atTop prev).and ((tendsto_tsum_tail_zero_of_summable hu).eventually
      (ge_mem_nhds (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ j)))).exists
  have hexM : ∃ M : ℕ → ℕ, StrictMono M ∧ ∀ j : ℕ, (∑' k : ℕ, u (M j + k)) ≤ (1 / 2 : ℝ) ^ j := by
    let M : ℕ → ℕ := fun j ↦ Nat.rec (motive := fun _ ↦ ℕ) (Classical.choose (hex 0 0))
      (fun r prev ↦ Classical.choose (hex prev (r + 1))) j
    refine ⟨M, strictMono_nat_of_lt_succ fun j ↦ (Classical.choose_spec (hex (M j) (j + 1))).1, ?_⟩
    rintro (_ | j) <;> [exact (Classical.choose_spec (hex 0 0)).2;
      exact (Classical.choose_spec (hex (M j) (j + 1))).2]
  obtain ⟨M, hM_strict, hM_tail⟩ := hexM
  have hcard_sum : Summable fun n : ℕ ↦ ((thresholdSet M n).card : ℝ) * u n := by
    refine summable_of_sum_range_le (c := 2) (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (hu_nn n))
      fun L ↦ ?_
    have hterm : ∀ n ∈ Finset.range L, ((thresholdSet M n).card : ℝ) * u n =
        ∑ j ∈ Finset.range L, (if M j ≤ n then u n else 0) := fun n hnL ↦ by
      have hS_eq : thresholdSet M n = (Finset.range L).filter (fun j ↦ M j ≤ n) := by
        ext j; simp only [mem_thresholdSet_iff hM_strict, Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h ↦ ⟨((hM_strict.id_le j).trans h).trans_lt (Finset.mem_range.mp hnL), h⟩,
          fun h ↦ h.2⟩
      rw [hS_eq, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_mul,
        Finset.sum_filter]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    have hblock : ∀ j : ℕ, (∑ n ∈ Finset.range L, (if M j ≤ n then u n else 0)) ≤
        (1 / 2 : ℝ) ^ j := fun j ↦ by
      have hshift_j : Summable fun k : ℕ ↦ u (M j + k) :=
        ((_root_.summable_nat_add_iff (M j)).mpr hu).congr fun k ↦ congrArg u (add_comm k (M j))
      let T := (Finset.range L).filter fun n ↦ M j ≤ n
      have hinj : Set.InjOn (fun n ↦ n - M j) (T : Set ℕ) := fun a ha b hb h ↦ by
        dsimp only at h
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
      rw [← Finset.sum_filter, show ∑ n ∈ T, u n = ∑ n ∈ T, u (M j + (n - M j)) from
        Finset.sum_congr rfl fun n hn ↦ congrArg u
          (Nat.add_sub_of_le (Finset.mem_filter.mp hn).2).symm,
        ← Finset.sum_image (f := fun k ↦ u (M j + k)) hinj]
      exact (hshift_j.sum_le_tsum _ fun _ _ ↦ hu_nn _).trans (hM_tail j)
    exact (Finset.sum_le_sum fun j _ ↦ hblock j).trans <|
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum
        (Finset.range L) fun _ _ ↦ by positivity).trans_eq tsum_geometric_two
  let γ : ℕ → ℝ := fun n ↦ 1 + ((thresholdSet M n).card : ℝ)
  have hγ_top : Tendsto γ atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (tendsto_card_thresholdSet_atTop hM_strict)
  exact ⟨fun n ↦ γ (n - 1), fun _ ↦ le_add_of_nonneg_right (Nat.cast_nonneg _),
    fun _ _ h ↦ add_le_add_right
      (Nat.cast_le.mpr (monotone_card_thresholdSet hM_strict (Nat.sub_le_sub_right h 1))) 1,
    hγ_top.comp (tendsto_sub_atTop_nat 1),
    (hu.add hcard_sum).congr fun n ↦ by simp only [γ, Nat.add_sub_cancel]; ring⟩

private lemma mono_from_one {f : ℕ → ℝ} (h : ∀ k, f (k + 1) ≤ f (k + 2)) ⦃i j : ℕ⦄ (hi : 1 ≤ i)
    (hij : i ≤ j) : f i ≤ f j := by
  induction hij with
  | refl => exact le_rfl
  | @step r hir ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (hi.trans hir); exact ih.trans (h k)
private noncomputable def smoothSlowMultiplierAux (φ β : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1 | 1 => 1
  | n + 2 => min (β (n + 2)) (smoothSlowMultiplierAux φ β (n + 1) * (φ (n + 2) / φ (n + 1)))
private lemma exists_convergent_slow_multiplier {φ : ℕ → ℝ} (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n)
    (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j) (hs : Summable fun n : ℕ ↦ 1 / φ (n + 1)) :
    ∃ α : ℕ → ℝ, (∀ n, 1 ≤ n → 0 < α n) ∧ (∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → α i ≤ α j) ∧
      (∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i / α i ≤ φ j / α j) ∧
      Tendsto α atTop atTop ∧ Summable fun n : ℕ ↦ α (n + 1) / φ (n + 1) := by
  have hφ_top := tendsto_atTop_of_pos_of_summable_one_div hφ_pos hs
  obtain ⟨β, hβ_ge_one, hβ_mono, hβ_top, hβ_sum⟩ := exists_raw_slow_divergent_multiplier
    (fun n ↦ (one_div_pos.mpr (hφ_pos (n + 1) (by omega))).le) hs
  let α : ℕ → ℝ := smoothSlowMultiplierAux φ β
  have hα_ge_one : ∀ n : ℕ, 1 ≤ α n := fun n ↦ by
    induction n using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | k <;> [exact le_rfl; exact le_rfl; skip]
    have h1 : 1 ≤ α (k + 1) := ih (k + 1) (by omega)
    have h2 : 1 ≤ φ (k + 2) / φ (k + 1) :=
      (one_le_div (hφ_pos (k + 1) (by omega))).mpr (hφ_mono (by omega) (by omega))
    exact le_min (hβ_ge_one (k + 2)) (by nlinarith)
  have hα_pos : ∀ n : ℕ, 0 < α n := fun n ↦ zero_lt_one.trans_le (hα_ge_one n)
  have hα_le_β : ∀ n : ℕ, α n ≤ β n := by
    rintro (_ | _ | k) <;> [exact hβ_ge_one 0; exact hβ_ge_one 1; exact min_le_left _ _]
  have hα_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → α i ≤ α j := mono_from_one fun k ↦
    le_min ((hα_le_β (k + 1)).trans (hβ_mono (Nat.le_succ _))) <| le_mul_of_one_le_right
      (hα_pos (k + 1)).le
      ((one_le_div (hφ_pos (k + 1) (by omega))).mpr (hφ_mono (by omega) (by omega)))
  have hquot_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i / α i ≤ φ j / α j :=
    mono_from_one (f := fun n ↦ φ n / α n) fun k ↦ by
      have hle : α (k + 2) ≤ α (k + 1) * (φ (k + 2) / φ (k + 1)) := min_le_right _ _
      have h1 := hφ_pos (k + 1) (by omega)
      rw [div_le_div_iff₀ (hα_pos (k + 1)) (hα_pos (k + 2))]
      have hmul := mul_le_mul_of_nonneg_right hle h1.le
      rw [mul_assoc, div_mul_cancel₀ _ h1.ne'] at hmul; linarith
  have hα_lb : ∀ m : ℕ, 1 ≤ m → ∀ n : ℕ, m ≤ n → min (β m) (α m * (φ n / φ m)) ≤ α n := by
    intro m hm n hmn; induction n, hmn using Nat.le_induction with
    | base => rw [div_self (hφ_pos m hm).ne', mul_one, min_eq_right (hα_le_β m)]
    | succ n hmn ih =>
      have hn1 : 1 ≤ n := hm.trans hmn
      have hstep_eq : α (n + 1) = min (β (n + 1)) (α n * (φ (n + 1) / φ n)) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1; rfl
      rw [hstep_eq]; refine le_min ((min_le_left _ _).trans (hβ_mono (Nat.le_succ_of_le hmn))) ?_
      have hrg : 1 ≤ φ (n + 1) / φ n :=
        (one_le_div (hφ_pos n hn1)).mpr (hφ_mono hn1 (Nat.le_succ n))
      have hrnn : 0 ≤ φ (n + 1) / φ n := zero_le_one.trans hrg
      have hstep1 : min (β m) (α m * (φ (n + 1) / φ m)) ≤
          min (β m * (φ (n + 1) / φ n)) ((α m * (φ n / φ m)) * (φ (n + 1) / φ n)) := by
        refine le_min ((min_le_left _ _).trans
          (le_mul_of_one_le_right (zero_le_one.trans (hβ_ge_one m)) hrg))
          ((min_le_right _ _).trans_eq ?_)
        have hnen := (hφ_pos n hn1).ne'; have hnem := (hφ_pos m hm).ne'; field_simp [hnen, hnem]
      rw [← min_mul_of_nonneg _ _ hrnn] at hstep1
      exact hstep1.trans (mul_le_mul_of_nonneg_right ih hrnn)
  have hα_top : Tendsto α atTop atTop := tendsto_atTop_atTop.mpr fun B ↦ by
    obtain ⟨m₀, hm₀⟩ := tendsto_atTop_atTop.mp hβ_top B
    let m : ℕ := max m₀ 1; have hm1 : 1 ≤ m := le_max_right m₀ 1
    have hφm := hφ_pos m hm1; have hαm := hα_pos m
    obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.mp hφ_top (B * (φ m / α m))
    refine ⟨max m N₀, fun n hn ↦ (le_min (hm₀ m (le_max_left m₀ 1)) ?_).trans
      (hα_lb m hm1 n ((le_max_left m N₀).trans hn))⟩
    have h2 := mul_le_mul_of_nonneg_left
      ((div_le_div_iff_of_pos_right hφm).mpr (hN₀ n ((le_max_right m N₀).trans hn))) hαm.le
    have hsimp : α m * (B * (φ m / α m) / φ m) = B := by field_simp [hφm.ne', hαm.ne']
    rwa [hsimp] at h2
  have hβ_div : Summable fun n : ℕ ↦ β (n + 1) / φ (n + 1) :=
    hβ_sum.congr fun n ↦ mul_one_div (β (n + 1)) (φ (n + 1))
  exact ⟨α, fun n _ ↦ hα_pos n, hα_mono, hquot_mono, hα_top, hβ_div.of_nonneg_of_le
    (fun n ↦ div_nonneg (hα_pos (n + 1)).le (hφ_pos (n + 1) (by omega)).le) fun n ↦
    div_le_div_of_nonneg_right (hα_le_β (n + 1)) (hφ_pos (n + 1) (by omega)).le⟩
private lemma exists_divergent_slow_multiplier {φ : ℕ → ℝ} (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n)
    (hns : ¬ Summable fun n : ℕ ↦ 1 / φ (n + 1)) :
    ∃ α : ℕ → ℝ, (∀ n, 1 ≤ n → 0 < α n) ∧ (∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → α j ≤ α i) ∧
      Tendsto α atTop (𝓝 0) ∧ ¬ Summable fun n : ℕ ↦ α (n + 1) / φ (n + 1) := by
  let u : ℕ → ℝ := fun n ↦ 1 / φ (n + 1)
  have hu_nn : ∀ n : ℕ, 0 ≤ u n := fun n ↦ (one_div_pos.mpr (hφ_pos (n + 1) (by omega))).le
  have hex : ∀ prev : ℕ, ∃ next : ℕ, prev < next ∧
      1 ≤ ∑ r ∈ Finset.range (next - prev), u (prev + r) := fun prev ↦ by
    have hns_shift : ¬ Summable fun r : ℕ ↦ u (prev + r) := fun hs ↦ hns <|
      (_root_.summable_nat_add_iff prev).mp
        (hs.congr fun r ↦ by dsimp only [u]; rw [add_comm prev r])
    have hnb : ¬ ∀ ℓ : ℕ, (∑ r ∈ Finset.range ℓ, u (prev + r)) ≤ 1 := fun hle ↦
      hns_shift (summable_of_sum_range_le (fun r ↦ hu_nn (prev + r)) hle)
    push Not at hnb; obtain ⟨ℓ, hℓ⟩ := hnb
    have hℓ_pos : 0 < ℓ := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hℓ; linarith
    exact ⟨prev + ℓ, by omega, by simpa using hℓ.le⟩
  have hexN : ∃ Nseq : ℕ → ℕ, Nseq 0 = 0 ∧ (∀ k, Nseq k < Nseq (k + 1)) ∧
      ∀ k, 1 ≤ ∑ r ∈ Finset.range (Nseq (k + 1) - Nseq k), u (Nseq k + r) := by
    let Nseq : ℕ → ℕ :=
      fun k ↦ Nat.rec (motive := fun _ ↦ ℕ) 0 (fun _ prev ↦ Classical.choose (hex prev)) k
    exact ⟨Nseq, rfl, fun k ↦ (Classical.choose_spec (hex (Nseq k))).1,
      fun k ↦ (Classical.choose_spec (hex (Nseq k))).2⟩
  obtain ⟨Nseq, hN0, hN_lt, hN_sum⟩ := hexN
  have hN_strict : StrictMono Nseq := strictMono_nat_of_lt_succ hN_lt
  have hS_pos : ∀ n : ℕ, 1 ≤ (thresholdSet Nseq n).card := fun n ↦
    Finset.card_pos.mpr ⟨0, (mem_thresholdSet_iff hN_strict).mpr (by omega)⟩
  let δ : ℕ → ℝ := fun n ↦ 1 / ((thresholdSet Nseq n).card : ℝ)
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ one_div_pos.mpr (by exact_mod_cast hS_pos n)
  have hδ_anti : Antitone δ := fun n₁ n₂ hle ↦ one_div_le_one_div_of_le
    (by exact_mod_cast hS_pos n₁) (Nat.cast_le.mpr (monotone_card_thresholdSet hN_strict hle))
  have hδ_ns : ¬ Summable fun n : ℕ ↦ δ n * u n := fun hs_δ ↦ by
    have hblock_lb : ∀ K : ℕ, (∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1)) ≤
        ∑ n ∈ Finset.range (Nseq K), δ n * u n := fun K ↦ by
      induction K with
      | zero => simp [hN0]
      | succ K ih =>
        rw [Finset.sum_range_succ, show Nseq (K + 1) = Nseq K + (Nseq (K + 1) - Nseq K) from
          (Nat.add_sub_of_le (hN_lt K).le).symm, Finset.sum_range_add]
        refine add_le_add ih ((le_mul_of_one_le_right (by positivity) (hN_sum K)).trans
          ((Finset.mul_sum _ _ _).trans_le (Finset.sum_le_sum fun r hr ↦ ?_)))
        have hn_lt : Nseq K + r < Nseq (K + 1) := by have := Finset.mem_range.mp hr; omega
        have hsub : thresholdSet Nseq (Nseq K + r) ⊆ Finset.range (K + 1) := fun j hj ↦
          Finset.mem_range.mpr
            (hN_strict.lt_iff_lt.mp (((mem_thresholdSet_iff hN_strict).mp hj).trans_lt hn_lt))
        have hc : (thresholdSet Nseq (Nseq K + r)).card ≤ K + 1 := by
          simpa using Finset.card_le_card hsub
        exact mul_le_mul_of_nonneg_right
          (one_div_le_one_div_of_le (by exact_mod_cast hS_pos _) (by exact_mod_cast hc)) (hu_nn _)
    have hharm_sum : Summable fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) :=
      summable_of_sum_range_le (c := ∑' n : ℕ, δ n * u n) (fun _ ↦ by positivity) fun K ↦
        (hblock_lb K).trans
          (hs_δ.sum_le_tsum (Finset.range (Nseq K)) fun n _ ↦ mul_nonneg (hδ_pos n).le (hu_nn n))
    exact Real.not_summable_natCast_inv (((_root_.summable_nat_add_iff 1).mp
      (hharm_sum.congr fun _ ↦ by push_cast; rfl)).congr fun k ↦ one_div (k : ℝ))
  exact ⟨fun n ↦ δ (n - 1), fun n _ ↦ hδ_pos (n - 1),
    fun _ _ _ hij ↦ hδ_anti (Nat.sub_le_sub_right hij 1),
    (tendsto_const_nhds.div_atTop (tendsto_card_thresholdSet_atTop hN_strict)).comp
      (tendsto_sub_atTop_nat 1),
    fun hs ↦ hδ_ns (hs.congr fun n ↦ (mul_one_div (δ n) (φ (n + 1))).symm)⟩
private lemma ereal_eq_top_of_forall_coe_le {z : EReal} (hz : ∀ B : ℝ, (B : EReal) ≤ z) :
    z = ⊤ := by
  induction z using EReal.rec with
  | bot => exact absurd (hz 0) (by simp)
  | coe r => linarith [EReal.coe_le_coe_iff.mp (hz (r + 1))]
  | top => rfl
variable {m : ℕ} {φ : ℕ → ℝ}
/-- Convergent-series zero-limit law for `L_N(x) / φ N` under `thetaLebesgueMeasure m`. -/
theorem ae_tendsto_thetaMaxDigit_div_zero_of_summable (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j)
    (hs : Summable fun n : ℕ ↦ 1 / φ (n + 1)) : ∀ᵐ x ∂thetaLebesgueMeasure m,
      Tendsto (fun N : ℕ ↦ (thetaMaxDigit m N x : ℝ) / φ N) atTop (𝓝 0) := by
  obtain ⟨α, hα_pos, _, hψ_mono, hα_top, hα_sum⟩ :=
    exists_convergent_slow_multiplier hφ_pos hφ_mono hs
  let ψ : ℕ → ℝ := fun n ↦ φ n / α n
  have hψ_pos : ∀ n, 1 ≤ n → 0 < ψ n := fun n hn ↦ div_pos (hφ_pos n hn) (hα_pos n hn)
  have hs_ψ : Summable fun n : ℕ ↦ 1 / ψ (n + 1) :=
    hα_sum.congr fun n ↦ by dsimp only [ψ]; rw [one_div_div]
  filter_upwards [ae_eventually_thetaMaxDigit_le_of_summable hm hψ_pos hψ_mono hs_ψ] with x hx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hα_top)
    ((eventually_ge_atTop 1).mono fun N h1 ↦ div_nonneg (Nat.cast_nonneg _) (hφ_pos N h1).le) ?_
  refine (hx.and (eventually_ge_atTop 1)).mono fun N ⟨hle, h1⟩ ↦ ?_
  have hφN := hφ_pos N h1
  exact (div_le_div_of_nonneg_right hle hφN.le).trans_eq
    (by dsimp only [ψ]; field_simp [hφN.ne', (hα_pos N h1).ne'])
/-- Convergent-series zero-limit law for `L_N(x) / φ N` under `thetaGaussMeasure m`. -/
theorem ae_tendsto_thetaMaxDigit_div_zero_of_summable_thetaGaussMeasure (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j)
    (hs : Summable fun n : ℕ ↦ 1 / φ (n + 1)) :
    ∀ᵐ x ∂thetaGaussMeasure m, Tendsto (fun N : ℕ ↦ (thetaMaxDigit m N x : ℝ) / φ N) atTop (𝓝 0) :=
  (ae_thetaGaussMeasure_iff hm).mpr
    (ae_tendsto_thetaMaxDigit_div_zero_of_summable hm hφ_pos hφ_mono hs)
/-- Convergent-series zero-limit law under `volume.restrict (Icc 0 (thetaParam m))`. -/
theorem ae_tendsto_thetaMaxDigit_div_zero_of_summable_volume (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j)
    (hs : Summable fun n : ℕ ↦ 1 / φ (n + 1)) : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) (thetaParam m)),
      Tendsto (fun N : ℕ ↦ (thetaMaxDigit m N x : ℝ) / φ N) atTop (𝓝 0) :=
  (ae_volume_restrict_Icc_iff hm).mpr
    (ae_tendsto_thetaMaxDigit_div_zero_of_summable hm hφ_pos hφ_mono hs)
/-- Convergent-series zero-$\limsup$ law in `EReal` under `thetaLebesgueMeasure m`. -/
theorem ae_limsup_thetaMaxDigit_div_eq_zero_of_summable (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j)
    (hs : Summable fun n : ℕ ↦ 1 / φ (n + 1)) : ∀ᵐ x ∂thetaLebesgueMeasure m,
      limsup (fun N : ℕ ↦ (((thetaMaxDigit m N x : ℝ) / φ N : ℝ) : EReal)) atTop = 0 := by
  filter_upwards [ae_tendsto_thetaMaxDigit_div_zero_of_summable hm hφ_pos hφ_mono hs] with x hx
  exact (by simpa only [EReal.coe_zero, Function.comp_def] using
    (continuous_coe_real_ereal.tendsto (0 : ℝ)).comp hx :
      Tendsto _ atTop (𝓝 (0 : EReal))).limsup_eq
/-- Convergent-series zero-$\limsup$ law under `thetaGaussMeasure m`. -/
theorem ae_limsup_thetaMaxDigit_div_eq_zero_of_summable_thetaGaussMeasure (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j)
    (hs : Summable fun n : ℕ ↦ 1 / φ (n + 1)) : ∀ᵐ x ∂thetaGaussMeasure m,
      limsup (fun N : ℕ ↦ (((thetaMaxDigit m N x : ℝ) / φ N : ℝ) : EReal)) atTop = 0 :=
  (ae_thetaGaussMeasure_iff hm).mpr
    (ae_limsup_thetaMaxDigit_div_eq_zero_of_summable hm hφ_pos hφ_mono hs)
/-- Convergent-series zero-$\limsup$ law under `volume.restrict (Icc 0 (thetaParam m))`. -/
theorem ae_limsup_thetaMaxDigit_div_eq_zero_of_summable_volume (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j)
    (hs : Summable fun n : ℕ ↦ 1 / φ (n + 1)) : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) (thetaParam m)),
      limsup (fun N : ℕ ↦ (((thetaMaxDigit m N x : ℝ) / φ N : ℝ) : EReal)) atTop = 0 :=
  (ae_volume_restrict_Icc_iff hm).mpr
    (ae_limsup_thetaMaxDigit_div_eq_zero_of_summable hm hφ_pos hφ_mono hs)
/-- Divergent-series infinite-$\limsup$ law in `EReal` under `thetaLebesgueMeasure m`. -/
theorem ae_limsup_thetaMaxDigit_div_eq_top_of_not_summable (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j)
    (hns : ¬ Summable fun n : ℕ ↦ 1 / φ (n + 1)) : ∀ᵐ x ∂thetaLebesgueMeasure m,
      limsup (fun N : ℕ ↦ (((thetaMaxDigit m N x : ℝ) / φ N : ℝ) : EReal)) atTop = ⊤ := by
  obtain ⟨α, hα_pos, hα_anti, hα_zero, hα_ns⟩ := exists_divergent_slow_multiplier hφ_pos hns
  let ψ : ℕ → ℝ := fun n ↦ φ n / α n
  have hψ_pos : ∀ n, 1 ≤ n → 0 < ψ n := fun n hn ↦ div_pos (hφ_pos n hn) (hα_pos n hn)
  have hψ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → ψ i ≤ ψ j := fun i j hi hij ↦
    div_le_div₀ (hφ_pos j (hi.trans hij)).le (hφ_mono hi hij) (hα_pos j (hi.trans hij))
      (hα_anti hi hij)
  have hns_ψ : ¬ Summable fun n : ℕ ↦ 1 / ψ (n + 1) := fun hs ↦
    hα_ns (hs.congr fun n ↦ by dsimp only [ψ]; rw [one_div_div])
  have hinv_top : Tendsto (fun N : ℕ ↦ 1 / α N) atTop atTop := tendsto_atTop_atTop.mpr fun B ↦ by
    have hM_pos : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      ((hα_zero.eventually (gt_mem_nhds (one_div_pos.mpr hM_pos))).and (eventually_ge_atTop 1))
    exact ⟨N₀, fun N hN ↦ (le_max_left B 1).trans
      (((lt_one_div (hα_pos N (hN₀ N hN).2) hM_pos).mp (hN₀ N hN).1).le)⟩
  filter_upwards [((ae_thetaMaxDigit_gt_finite_or_infinite_iff hm hψ_pos hψ_mono).2.mpr hns_ψ).mono
    fun _ ↦ infinite_exceedance_iff_frequently_lt.mp] with x hx
  refine ereal_eq_top_of_forall_coe_le fun B ↦ le_limsup_of_frequently_le <| (hx.and_eventually
    ((hinv_top.eventually (eventually_ge_atTop B)).and (eventually_ge_atTop 1))).mono
    fun N ⟨hlt, hB, h1⟩ ↦ EReal.coe_le_coe_iff.mpr ?_
  have hφN := hφ_pos N h1; have hlt' := (div_lt_div_iff_of_pos_right hφN).mpr hlt
  have heq : ψ N / φ N = 1 / α N := by dsimp only [ψ]; field_simp [hφN.ne']
  rw [heq] at hlt'; exact hB.trans hlt'.le
/-- Divergent-series infinite-$\limsup$ law under `thetaGaussMeasure m`. -/
theorem ae_limsup_thetaMaxDigit_div_eq_top_of_not_summable_thetaGaussMeasure (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j)
    (hns : ¬ Summable fun n : ℕ ↦ 1 / φ (n + 1)) : ∀ᵐ x ∂thetaGaussMeasure m,
      limsup (fun N : ℕ ↦ (((thetaMaxDigit m N x : ℝ) / φ N : ℝ) : EReal)) atTop = ⊤ :=
  (ae_thetaGaussMeasure_iff hm).mpr
    (ae_limsup_thetaMaxDigit_div_eq_top_of_not_summable hm hφ_pos hφ_mono hns)
/-- Divergent-series infinite-$\limsup$ law under `volume.restrict (Icc 0 (thetaParam m))`. -/
theorem ae_limsup_thetaMaxDigit_div_eq_top_of_not_summable_volume (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j)
    (hns : ¬ Summable fun n ↦ 1 / φ (n + 1)) : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) (thetaParam m)),
      limsup (fun N : ℕ ↦ (((thetaMaxDigit m N x : ℝ) / φ N : ℝ) : EReal)) atTop = ⊤ :=
  (ae_volume_restrict_Icc_iff hm).mpr
    (ae_limsup_thetaMaxDigit_div_eq_top_of_not_summable hm hφ_pos hφ_mono hns)
/-- Almost-everywhere zero-$\limsup$ `iff` characterization under `thetaLebesgueMeasure m`. -/
theorem ae_limsup_thetaMaxDigit_div_eq_zero_iff (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j) :
    (∀ᵐ x ∂thetaLebesgueMeasure m,
        limsup (fun N : ℕ ↦ (((thetaMaxDigit m N x : ℝ) / φ N : ℝ) : EReal)) atTop = 0) ↔
      Summable fun n : ℕ ↦ 1 / φ (n + 1) := by
  have := isProbabilityMeasure_thetaLebesgueMeasure hm
  refine ⟨fun h0 ↦ Classical.byContradiction fun hns ↦ ?_,
    ae_limsup_thetaMaxDigit_div_eq_zero_of_summable hm hφ_pos hφ_mono⟩
  obtain ⟨_, h1, h2⟩ :=
    (h0.and (ae_limsup_thetaMaxDigit_div_eq_top_of_not_summable hm hφ_pos hφ_mono hns)).exists
  exact EReal.zero_ne_top (h1.symm.trans h2)
/-- Almost-everywhere infinite-$\limsup$ `iff` characterization under `thetaLebesgueMeasure m`. -/
theorem ae_limsup_thetaMaxDigit_div_eq_top_iff (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j) :
    (∀ᵐ x ∂thetaLebesgueMeasure m,
        limsup (fun N : ℕ ↦ (((thetaMaxDigit m N x : ℝ) / φ N : ℝ) : EReal)) atTop = ⊤) ↔
      ¬ Summable fun n : ℕ ↦ 1 / φ (n + 1) := by
  have := isProbabilityMeasure_thetaLebesgueMeasure hm
  refine ⟨fun htop hs ↦ ?_, ae_limsup_thetaMaxDigit_div_eq_top_of_not_summable hm hφ_pos hφ_mono⟩
  obtain ⟨_, h1, h2⟩ :=
    ((ae_limsup_thetaMaxDigit_div_eq_zero_of_summable hm hφ_pos hφ_mono hs).and htop).exists
  exact EReal.zero_ne_top (h1.symm.trans h2)
/-- Deterministic zero--infinity dichotomy under `thetaLebesgueMeasure m`. -/
theorem ae_limsup_thetaMaxDigit_div_eq_zero_or_top_deterministic (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j) :
    (∀ᵐ x ∂thetaLebesgueMeasure m,
        limsup (fun N : ℕ ↦ (((thetaMaxDigit m N x : ℝ) / φ N : ℝ) : EReal)) atTop = 0) ∨
      (∀ᵐ x ∂thetaLebesgueMeasure m,
        limsup (fun N : ℕ ↦ (((thetaMaxDigit m N x : ℝ) / φ N : ℝ) : EReal)) atTop = ⊤) :=
  (em (Summable fun n : ℕ ↦ 1 / φ (n + 1))).imp
    (ae_limsup_thetaMaxDigit_div_eq_zero_of_summable hm hφ_pos hφ_mono)
    (ae_limsup_thetaMaxDigit_div_eq_top_of_not_summable hm hφ_pos hφ_mono)
/-- Deterministic zero--infinity dichotomy under `thetaGaussMeasure m`. -/
theorem ae_limsup_thetaMaxDigit_div_eq_zero_or_top_deterministic_thetaGaussMeasure (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j) :
    (∀ᵐ x ∂thetaGaussMeasure m,
        limsup (fun N : ℕ ↦ (((thetaMaxDigit m N x : ℝ) / φ N : ℝ) : EReal)) atTop = 0) ∨
      (∀ᵐ x ∂thetaGaussMeasure m,
        limsup (fun N : ℕ ↦ (((thetaMaxDigit m N x : ℝ) / φ N : ℝ) : EReal)) atTop = ⊤) :=
  (ae_limsup_thetaMaxDigit_div_eq_zero_or_top_deterministic hm hφ_pos hφ_mono).imp
    (ae_thetaGaussMeasure_iff hm).mpr (ae_thetaGaussMeasure_iff hm).mpr
/-- Deterministic zero--infinity dichotomy under `volume.restrict (Icc 0 (thetaParam m))`. -/
theorem ae_limsup_thetaMaxDigit_div_eq_zero_or_top_deterministic_volume (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j) :
    (∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) (thetaParam m)),
        limsup (fun N : ℕ ↦ (((thetaMaxDigit m N x : ℝ) / φ N : ℝ) : EReal)) atTop = 0) ∨
      (∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) (thetaParam m)),
        limsup (fun N : ℕ ↦ (((thetaMaxDigit m N x : ℝ) / φ N : ℝ) : EReal)) atTop = ⊤) :=
  (ae_limsup_thetaMaxDigit_div_eq_zero_or_top_deterministic hm hφ_pos hφ_mono).imp
    (ae_volume_restrict_Icc_iff hm).mpr (ae_volume_restrict_Icc_iff hm).mpr
/-- Pointwise almost-everywhere zero--infinity dichotomy under `thetaLebesgueMeasure m`. -/
theorem ae_limsup_thetaMaxDigit_div_eq_zero_or_top (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j) :
    ∀ᵐ x ∂thetaLebesgueMeasure m,
      limsup (fun N : ℕ ↦ (((thetaMaxDigit m N x : ℝ) / φ N : ℝ) : EReal)) atTop = 0 ∨
        limsup (fun N : ℕ ↦ (((thetaMaxDigit m N x : ℝ) / φ N : ℝ) : EReal)) atTop = ⊤ :=
  (ae_limsup_thetaMaxDigit_div_eq_zero_or_top_deterministic hm hφ_pos hφ_mono).elim
    (fun h0 ↦ h0.mono fun _ hx ↦ Or.inl hx) (fun htop ↦ htop.mono fun _ hx ↦ Or.inr hx)
/-- Pointwise almost-everywhere zero--infinity dichotomy under `thetaGaussMeasure m`. -/
theorem ae_limsup_thetaMaxDigit_div_eq_zero_or_top_thetaGaussMeasure (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j) :
    ∀ᵐ x ∂thetaGaussMeasure m,
      limsup (fun N : ℕ ↦ (((thetaMaxDigit m N x : ℝ) / φ N : ℝ) : EReal)) atTop = 0 ∨
        limsup (fun N : ℕ ↦ (((thetaMaxDigit m N x : ℝ) / φ N : ℝ) : EReal)) atTop = ⊤ :=
  (ae_thetaGaussMeasure_iff hm).mpr (ae_limsup_thetaMaxDigit_div_eq_zero_or_top hm hφ_pos hφ_mono)
/-- Pointwise almost-everywhere zero--infinity dichotomy on `Icc 0 (thetaParam m)`. -/
theorem ae_limsup_thetaMaxDigit_div_eq_zero_or_top_volume (hm : 1 ≤ m)
    (hφ_pos : ∀ n, 1 ≤ n → 0 < φ n) (hφ_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → φ i ≤ φ j) :
    ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) (thetaParam m)),
      limsup (fun N : ℕ ↦ (((thetaMaxDigit m N x : ℝ) / φ N : ℝ) : EReal)) atTop = 0 ∨
        limsup (fun N : ℕ ↦ (((thetaMaxDigit m N x : ℝ) / φ N : ℝ) : EReal)) atTop = ⊤ :=
  (ae_volume_restrict_Icc_iff hm).mpr
    (ae_limsup_thetaMaxDigit_div_eq_zero_or_top hm hφ_pos hφ_mono)
end LimsupDichotomy

/-! ### 4. Concrete Non-Vacuity Witnesses (`m = 1` and `m = 2`) -/

section NonVacuityWitnesses
private lemma ae_thetaMaxDigit_sq_witness {m : ℕ} (hm : 1 ≤ m) : ∀ᵐ x ∂thetaLebesgueMeasure m,
    {N : ℕ | 1 ≤ N ∧ (N : ℝ) ^ 2 < (thetaMaxDigit m N x : ℝ)}.Finite ∧
      limsup (fun N : ℕ ↦ (((thetaMaxDigit m N x : ℝ) / (N : ℝ) ^ 2 : ℝ) : EReal)) atTop = 0 := by
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < (n : ℝ) ^ 2 := fun _ hn ↦ sq_pos_of_pos (Nat.cast_pos.mpr hn)
  have hmono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → (i : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := fun i _ _ hij ↦
    pow_le_pow_left₀ (Nat.cast_nonneg i) (Nat.cast_le.mpr hij) 2
  have hs : Summable fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2 :=
    (_root_.summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  exact (ae_finite_thetaMaxDigit_gt_of_summable hm hpos hmono hs).and
    (ae_limsup_thetaMaxDigit_div_eq_zero_of_summable hm hpos hmono hs)
private lemma ae_thetaMaxDigit_linear_witness {m : ℕ} (hm : 1 ≤ m) : ∀ᵐ x ∂thetaLebesgueMeasure m,
    {N : ℕ | 1 ≤ N ∧ (N : ℝ) < (thetaMaxDigit m N x : ℝ)}.Infinite ∧
      limsup (fun N : ℕ ↦ (((thetaMaxDigit m N x : ℝ) / (N : ℝ) : ℝ) : EReal)) atTop = ⊤ := by
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < (n : ℝ) := fun _ hn ↦ Nat.cast_pos.mpr hn
  have hmono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → (i : ℝ) ≤ (j : ℝ) := fun _ _ _ hij ↦
    Nat.cast_le.mpr hij
  have hns : ¬ Summable fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) := fun hs ↦
    Real.not_summable_natCast_inv
      (((_root_.summable_nat_add_iff 1).mp hs).congr fun n ↦ one_div (n : ℝ))
  exact (ae_infinite_thetaMaxDigit_gt_of_not_summable hm hpos hns).and
    (ae_limsup_thetaMaxDigit_div_eq_top_of_not_summable hm hpos hmono hns)
/-- Concrete convergent-regime witness at `m = 1` (`θ = 1`) for `φ n = n ^ 2`. -/
theorem ae_thetaMaxDigit_sq_witness_one : ∀ᵐ x ∂thetaLebesgueMeasure 1,
    {N : ℕ | 1 ≤ N ∧ (N : ℝ) ^ 2 < (thetaMaxDigit 1 N x : ℝ)}.Finite ∧
      limsup (fun N : ℕ ↦ (((thetaMaxDigit 1 N x : ℝ) / (N : ℝ) ^ 2 : ℝ) : EReal)) atTop = 0 :=
  ae_thetaMaxDigit_sq_witness le_rfl
/-- Concrete convergent-regime witness at `m = 2` (`θ = 1 / √2`) for `φ n = n ^ 2`. -/
theorem ae_thetaMaxDigit_sq_witness_two : ∀ᵐ x ∂thetaLebesgueMeasure 2,
    {N : ℕ | 1 ≤ N ∧ (N : ℝ) ^ 2 < (thetaMaxDigit 2 N x : ℝ)}.Finite ∧
      limsup (fun N : ℕ ↦ (((thetaMaxDigit 2 N x : ℝ) / (N : ℝ) ^ 2 : ℝ) : EReal)) atTop = 0 :=
  ae_thetaMaxDigit_sq_witness (by omega)
/-- Concrete divergent-regime witness at `m = 1` (`θ = 1`) for `φ n = n`. -/
theorem ae_thetaMaxDigit_linear_witness_one : ∀ᵐ x ∂thetaLebesgueMeasure 1,
    {N : ℕ | 1 ≤ N ∧ (N : ℝ) < (thetaMaxDigit 1 N x : ℝ)}.Infinite ∧
      limsup (fun N : ℕ ↦ (((thetaMaxDigit 1 N x : ℝ) / (N : ℝ) : ℝ) : EReal)) atTop = ⊤ :=
  ae_thetaMaxDigit_linear_witness le_rfl
/-- Concrete divergent-regime witness at `m = 2` (`θ = 1 / √2`) for `φ n = n`. -/
theorem ae_thetaMaxDigit_linear_witness_two : ∀ᵐ x ∂thetaLebesgueMeasure 2,
    {N : ℕ | 1 ≤ N ∧ (N : ℝ) < (thetaMaxDigit 2 N x : ℝ)}.Infinite ∧
      limsup (fun N : ℕ ↦ (((thetaMaxDigit 2 N x : ℝ) / (N : ℝ) : ℝ) : EReal)) atTop = ⊤ :=
  ae_thetaMaxDigit_linear_witness (by omega)
end NonVacuityWitnesses
end Papers.arxiv_2309_12654.ThetaExpansion
