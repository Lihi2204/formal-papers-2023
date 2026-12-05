module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
R. M. Khakimov, M. T. Makhammadaliev, and F. H. Haydarov, "New class of Gibbs measures for two
state Hard-Core model on a Cayley tree", arXiv:2306.03429 (v1), https://arxiv.org/abs/2306.03429.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2306_03429.AlternatingSystem
public import Papers.arxiv_2306_03429.HardCoreModel
public import Papers.arxiv_2306_03429.KestenLemma
public import Papers.arxiv_2306_03429.SplittingGibbsMeasure

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Alternating Gibbs Measures and Boundary Case `m + r = k - 2` Classification

This module bridges the algebraic alternating fixed-point system `AltSol` to measure-theoretic
Splitting Gibbs Measures on `HalfTree` and proves the complete phase-transition classification in
the boundary regime `m + r = k - 2` (`k ≥ 2`, Subsection 3.1 and Theorem 6 of `arXiv:2306.03429v1`).

## Main declarations

* `AltSolSet`, `tiGibbsMeasure`, `altMeasure`, `AltMeasureSet`: the set of positive solutions of
  `AltSol`, the unique translation-invariant Splitting Gibbs Measure `μ₀`, the alternating `(m, r)`
  Splitting Gibbs Measures, and their family `AltMeasureSet`.
* `altMeasure_isHCGibbsMeasure`, `isTranslationInvariantMeasure_altMeasure_iff`,
  `altMeasure_injective`, `altMeasure_ncard_eq`: DLR Gibbs property, translation-invariance
  criterion, injectivity in `(h, l)` for `m < k`, and cardinality equality
  `(AltMeasureSet k m r hm hr hlam).ncard = (AltSolSet k m r lam).ncard`.
* `altMeasureSet_eq_singleton_of_add_ge_sub_one`, `add_le_sub_two_of_exists_altMeasure_not_ti`,
  `exists_altMeasure_not_ti_of_gt_threshold`, `exists_three_altMeasure_of_eq_of_gt_crit`:
  measure-level Theorem 1, its Consequence, repaired Statement 1, and Theorem 5.
* `altCritLambda`, `altParamFn`, `altSol_iff_of_add_eq_sub_two`, `hasDerivAt_altParamFn`,
  `strictAntiOn_altParamFn`, `strictMonoOn_altParamFn`, `altCritLambda_le_altParamFn`,
  `choose_lt_altCritLambda_le_two_pow`, `tendsto_altParamFn_nhdsGT_zero`,
  `tendsto_altParamFn_atTop`, `existsUnique_altParamFn_eq_of_gt_crit`: parametric reduction and
  exact calculus in the boundary case `m + r = k - 2`.
* `altSolSet_eq_singleton_of_lt_crit`, `altMeasureSet_eq_singleton_of_lt_crit`,
  `altSolSet_eq_singleton_of_eq_of_eq_crit`, `altMeasureSet_eq_singleton_of_eq_of_eq_crit`,
  `altSolSet_ncard_eq_two_of_ne_of_eq_crit`, `altMeasureSet_ncard_eq_two_of_ne_of_eq_crit`,
  `altSolSet_ncard_eq_two_of_ne_of_eq_two_pow`, `altMeasureSet_ncard_eq_two_of_ne_of_eq_two_pow`,
  `altSolSet_ncard_eq_three_of_gt_crit_ne_two_pow`,
  `altMeasureSet_ncard_eq_three_of_gt_crit_ne_two_pow`: exact Theorem 6 classification across all
  parameter regimes.

## Source correspondence

Formalizes measure-level Section 2 (Theorem 1, Consequence, Statement 1), Section 3 (Theorem 5),
and Subsection 3.1 (`\label{e18}`, and Theorem 6, lines 690–771) of
`arXiv:2306.03429v1` (`HC-2-AGM.tex`).

## Formalization Notes

Theorem 6(4) of `arXiv:2306.03429v1` asserts that for all `λ > λ_{cr}` there are three Gibbs
measures (`μ₀` and two non-TI AGMs). When `m ≠ r`, we have `λ_{cr} < 2^k`
(`altCritLambda_lt_two_pow_iff`), and at the isolated activity `λ = 2^k` one of the two positive
roots of `altParamFn k m u = 2^k` is `u = 1`, whose parametric pair `(2⁻¹ ^ k, 2⁻¹ ^ k)` coincides
with the diagonal translation-invariant solution `(tiSol k (2 ^ k), tiSol k (2 ^ k))`
(`altParamSol_one_eq_tiSol`). Consequently, at `λ = 2^k` for `m ≠ r` there are exactly two
alternating Gibbs measures (`altMeasureSet_ncard_eq_two_of_ne_of_eq_two_pow`), whereas for all
`λ > λ_{cr}` with `λ ≠ 2^k` (in particular for all `λ > λ_{cr}` when `m = r`) there are indeed
exactly three (`altMeasureSet_ncard_eq_three_of_gt_crit_ne_two_pow`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2306_03429

/-! ### Section 1: Alternating Gibbs Measures and Measure-Level Theorems -/

/-- Set of positive solution pairs `(x, y)` of the `(k, m, r)` alternating Hard-Core fixed-point
system at activity parameter `lam`. -/
def AltSolSet (k m r : ℕ) (lam : ℝ) : Set (ℝ × ℝ) :=
  {p | AltSol k m r lam p.1 p.2}

/-- Definitional expansion of `AltSolSet`. -/
theorem altSolSet_def (k m r : ℕ) (lam : ℝ) :
    AltSolSet k m r lam = {p | AltSol k m r lam p.1 p.2} :=
  rfl

/-- Membership in `AltSolSet k m r lam` is equivalent to `AltSol k m r lam p.1 p.2`. -/
@[simp, grind =]
theorem mem_altSolSet (k m r : ℕ) (lam : ℝ) (p : ℝ × ℝ) :
    p ∈ AltSolSet k m r lam ↔ AltSol k m r lam p.1 p.2 :=
  Iff.rfl

/-- The constant function `fun _ ↦ tiSol k lam` is a valid Hard-Core boundary field for
`lam > 0`. -/
theorem isBoundaryField_const_tiSol (k : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    IsBoundaryField k lam (fun _ ↦ tiSol k lam) := by
  rw [isBoundaryField_iff]
  refine ⟨fun _ ↦ tiSol_pos hlam, fun x ↦ ?_⟩
  rw [Finset.prod_const, card_halfSucc, ← tiSol_eq hlam]

/-- The unique translation-invariant Splitting Gibbs Measure `μ₀` on `HalfTree k → Bool` at
activity `lam > 0`, induced by the constant boundary field `fun _ ↦ tiSol k lam`. -/
noncomputable def tiGibbsMeasure (k : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    Measure (HalfTree k → Bool) :=
  splittingGibbsMeasure k lam (fun _ ↦ tiSol k lam) hlam (isBoundaryField_const_tiSol k hlam)

/-- Definitional expansion of `tiGibbsMeasure`. -/
theorem tiGibbsMeasure_def (k : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    tiGibbsMeasure k hlam =
      splittingGibbsMeasure k lam (fun _ ↦ tiSol k lam) hlam
        (isBoundaryField_const_tiSol k hlam) :=
  rfl

/-- `tiGibbsMeasure k hlam` is a probability measure on `HalfTree k → Bool`. -/
instance instIsProbabilityMeasureTiGibbsMeasure {k : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (tiGibbsMeasure k hlam) := by
  rw [tiGibbsMeasure_def]
  infer_instance

/-- `tiGibbsMeasure k hlam` is a Hard-Core Gibbs measure at activity `lam`. -/
theorem tiGibbsMeasure_isHCGibbsMeasure {k : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    IsHCGibbsMeasure k lam (tiGibbsMeasure k hlam) := by
  rw [tiGibbsMeasure_def]
  exact splittingGibbsMeasure_isHCGibbsMeasure hlam _

/-- `tiGibbsMeasure k hlam` is translation-invariant. -/
theorem isTranslationInvariantMeasure_tiGibbsMeasure {k : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    IsTranslationInvariantMeasure hlam (tiGibbsMeasure k hlam) :=
  ⟨fun _ ↦ tiSol k lam, isBoundaryField_const_tiSol k hlam,
    (isTranslationInvariantField_iff _).mpr ⟨tiSol k lam, fun _ ↦ rfl⟩,
    tiGibbsMeasure_def k hlam⟩

/-- Characterization of translation-invariant Splitting Gibbs Measures: `tiGibbsMeasure k hlam`
is the unique translation-invariant Splitting Gibbs Measure at activity `lam > 0`. -/
theorem isTranslationInvariantMeasure_iff_eq_tiGibbsMeasure {k : ℕ} {lam : ℝ}
    (hlam : 0 < lam) (μ : Measure (HalfTree k → Bool)) :
    IsTranslationInvariantMeasure hlam μ ↔ μ = tiGibbsMeasure k hlam := by
  constructor
  · rintro ⟨z, hz, hti, rfl⟩
    obtain ⟨c, hc⟩ := (isTranslationInvariantField_iff z).mp hti
    obtain ⟨hzpos, hzeq⟩ := (isBoundaryField_iff k lam z).mp hz
    have hc_pos : 0 < c := hc [] ▸ hzpos []
    have hc_fix : TiFixedEq k lam c := by
      rw [tiFixedEq_iff]
      refine ⟨hc_pos, ?_⟩
      have hroot := hzeq []
      simp only [hc, Finset.prod_const, card_halfSucc] at hroot
      exact hroot
    have hc_ti : c = tiSol k lam := tiSol_unique hlam hc_fix
    have hz_eq : z = fun _ ↦ tiSol k lam := funext fun x ↦ (hc x).trans hc_ti
    subst hz_eq
    rfl
  · rintro rfl
    exact isTranslationInvariantMeasure_tiGibbsMeasure hlam

/-- The alternating `(m, r)` Splitting Gibbs Measure on `HalfTree k → Bool` associated with a
positive solution `(h, l)` of `AltSol k m r lam` at activity `lam > 0`. -/
noncomputable def altMeasure (k m r : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hm : m ≤ k) (hr : r ≤ k) (h l : ℝ) (hsol : AltSol k m r lam h l) :
    Measure (HalfTree k → Bool) :=
  splittingGibbsMeasure k lam (altField k m r true h l) hlam
    (isBoundaryField_altField hm hr hsol.1 hsol.2.1 hsol.2.2.1 hsol.2.2.2)

/-- Definitional expansion of `altMeasure`. -/
theorem altMeasure_def (k m r : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hm : m ≤ k) (hr : r ≤ k) (h l : ℝ) (hsol : AltSol k m r lam h l) :
    altMeasure k m r hlam hm hr h l hsol =
      splittingGibbsMeasure k lam (altField k m r true h l) hlam
        (isBoundaryField_altField hm hr hsol.1 hsol.2.1 hsol.2.2.1 hsol.2.2.2) :=
  rfl

/-- Every alternating Splitting Gibbs Measure `altMeasure` is a probability measure. -/
instance instIsProbabilityMeasureAltMeasure {k m r : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hm : m ≤ k) (hr : r ≤ k) (h l : ℝ) (hsol : AltSol k m r lam h l) :
    IsProbabilityMeasure (altMeasure k m r hlam hm hr h l hsol) := by
  rw [altMeasure_def]
  infer_instance

/-- Set of alternating `(m, r)` Splitting Gibbs Measures on `HalfTree k → Bool` at activity
`lam > 0` (rooted at color `true`). -/
def AltMeasureSet (k m r : ℕ) {lam : ℝ} (hm : m ≤ k) (hr : r ≤ k) (hlam : 0 < lam) :
    Set (Measure (HalfTree k → Bool)) :=
  {μ | ∃ h l : ℝ, ∃ hsol : AltSol k m r lam h l, μ = altMeasure k m r hlam hm hr h l hsol}

/-- Definitional expansion of `AltMeasureSet`. -/
theorem altMeasureSet_def (k m r : ℕ) {lam : ℝ} (hm : m ≤ k) (hr : r ≤ k) (hlam : 0 < lam) :
    AltMeasureSet k m r hm hr hlam =
      {μ | ∃ h l : ℝ, ∃ hsol : AltSol k m r lam h l,
        μ = altMeasure k m r hlam hm hr h l hsol} :=
  rfl

/-- Membership criterion for `AltMeasureSet`. -/
@[simp, grind =]
theorem mem_altMeasureSet {k m r : ℕ} {lam : ℝ} (hm : m ≤ k) (hr : r ≤ k) (hlam : 0 < lam)
    (μ : Measure (HalfTree k → Bool)) :
    μ ∈ AltMeasureSet k m r hm hr hlam ↔
      ∃ h l : ℝ, ∃ hsol : AltSol k m r lam h l, μ = altMeasure k m r hlam hm hr h l hsol :=
  Iff.rfl

/-- Every alternating Splitting Gibbs Measure `altMeasure` satisfies the Hard-Core DLR equations
(`IsHCGibbsMeasure`). -/
theorem altMeasure_isHCGibbsMeasure {k m r : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hm : m ≤ k) (hr : r ≤ k) (h l : ℝ) (hsol : AltSol k m r lam h l) :
    IsHCGibbsMeasure k lam (altMeasure k m r hlam hm hr h l hsol) := by
  rw [altMeasure_def]
  exact splittingGibbsMeasure_isHCGibbsMeasure hlam _

/-- At the diagonal solution `(tiSol k lam, tiSol k lam)`, `altMeasure` coincides with the unique
translation-invariant Splitting Gibbs Measure `tiGibbsMeasure k hlam`. -/
@[simp, grind =]
theorem altMeasure_tiSol_eq_tiGibbsMeasure {k m r : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hm : m ≤ k) (hr : r ≤ k) (hsol : AltSol k m r lam (tiSol k lam) (tiSol k lam)) :
    altMeasure k m r hlam hm hr (tiSol k lam) (tiSol k lam) hsol = tiGibbsMeasure k hlam := by
  rw [altMeasure_def, tiGibbsMeasure_def]
  have hz : altField k m r true (tiSol k lam) (tiSol k lam) = fun _ ↦ tiSol k lam := by
    funext x
    simp [altField_def]
  exact splittingGibbsMeasure_unique hlam _ fun n σ_n ↦ by
    rw [splittingGibbsMeasure_cylinder]
    simp_rw [hz]

/-- The unique translation-invariant Splitting Gibbs Measure belongs to `AltMeasureSet`. -/
theorem tiGibbsMeasure_mem_altMeasureSet {k m r : ℕ} {lam : ℝ}
    (hm : m ≤ k) (hr : r ≤ k) (hlam : 0 < lam) :
    tiGibbsMeasure k hlam ∈ AltMeasureSet k m r hm hr hlam :=
  ⟨tiSol k lam, tiSol k lam, (altSol_diag_iff_eq_tiSol hm hr hlam).mpr rfl,
    (altMeasure_tiSol_eq_tiGibbsMeasure hlam hm hr _).symm⟩

/-- For `m < k`, the alternating Splitting Gibbs Measure `altMeasure` is translation-invariant if
and only if `h = l`. -/
@[simp, grind =]
theorem isTranslationInvariantMeasure_altMeasure_iff {k m r : ℕ} {lam : ℝ}
    {hm' : m ≤ k} {hr : r ≤ k} (hm : m < k) (hlam : 0 < lam)
    (h l : ℝ) (hsol : AltSol k m r lam h l) :
    IsTranslationInvariantMeasure hlam (altMeasure k m r hlam hm' hr h l hsol) ↔ h = l := by
  rw [altMeasure_def]
  exact isTranslationInvariantMeasure_altField_iff hm hlam _

/-- For `m < k`, distinct parameter pairs `(h₁, l₁)` and `(h₂, l₂)` in `AltSol` induce distinct
Splitting Gibbs Measures `altMeasure`. -/
theorem altMeasure_injective {k m r : ℕ} {lam : ℝ} {hm₁ hm₂ : m ≤ k} {hr₁ hr₂ : r ≤ k}
    (hm : m < k) (hlam : 0 < lam) {h₁ l₁ h₂ l₂ : ℝ}
    (hsol₁ : AltSol k m r lam h₁ l₁) (hsol₂ : AltSol k m r lam h₂ l₂)
    (heq : altMeasure k m r hlam hm₁ hr₁ h₁ l₁ hsol₁ =
      altMeasure k m r hlam hm₂ hr₂ h₂ l₂ hsol₂) :
    h₁ = h₂ ∧ l₁ = l₂ := by
  rw [altMeasure_def, altMeasure_def] at heq
  exact altField_injective hm (splittingGibbsMeasure_injective hlam _ _ heq)

/-- Equality criterion for `altMeasure` when `m < k`. -/
@[simp, grind =]
theorem altMeasure_eq_iff {k m r : ℕ} {lam : ℝ} {hm₁ hm₂ : m ≤ k} {hr₁ hr₂ : r ≤ k}
    (hm : m < k) (hlam : 0 < lam) {h₁ l₁ h₂ l₂ : ℝ}
    (hsol₁ : AltSol k m r lam h₁ l₁) (hsol₂ : AltSol k m r lam h₂ l₂) :
    altMeasure k m r hlam hm₁ hr₁ h₁ l₁ hsol₁ =
      altMeasure k m r hlam hm₂ hr₂ h₂ l₂ hsol₂ ↔ h₁ = h₂ ∧ l₁ = l₂ := by
  refine ⟨altMeasure_injective hm hlam hsol₁ hsol₂, ?_⟩
  rintro ⟨rfl, rfl⟩
  rfl

/-- For `m < k`, the cardinality of `AltMeasureSet` equals the cardinality of `AltSolSet`. -/
theorem altMeasure_ncard_eq {k m r : ℕ} {lam : ℝ} {hm' : m ≤ k}
    (hm : m < k) (hr : r ≤ k) (hlam : 0 < lam) :
    (AltMeasureSet k m r hm' hr hlam).ncard = (AltSolSet k m r lam).ncard := by
  symm
  refine Set.ncard_congr
    (fun p hp ↦ altMeasure k m r hlam hm' hr p.1 p.2 hp)
    (fun p hp ↦ ⟨p.1, p.2, hp, rfl⟩)
    (fun ⟨h₁, l₁⟩ ⟨h₂, l₂⟩ hp₁ hp₂ heq ↦ ?_)
    (fun μ hμ ↦ ?_)
  · obtain ⟨rfl, rfl⟩ := altMeasure_injective hm hlam hp₁ hp₂ heq
    rfl
  · rcases hμ with ⟨h, l, hsol, rfl⟩
    exact ⟨(h, l), hsol, rfl⟩

/-- When `m + r ≥ k - 1`, `AltMeasureSet` consists solely of the unique translation-invariant
Splitting Gibbs Measure `tiGibbsMeasure k hlam`. -/
theorem altMeasureSet_eq_singleton_of_add_ge_sub_one {k m r : ℕ} {lam : ℝ}
    (hm : m ≤ k) (hr : r ≤ k) (hkmr : k - 1 ≤ m + r) (hlam : 0 < lam) :
    AltMeasureSet k m r hm hr hlam = {tiGibbsMeasure k hlam} := by
  ext μ
  rw [mem_altMeasureSet, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, l, hsol, rfl⟩
    obtain ⟨hhl, hh⟩ := altSol_eq_of_add_ge_sub_one hm hr hkmr hlam hsol
    have hl : l = tiSol k lam := hhl.symm.trans hh
    subst hh hl
    exact altMeasure_tiSol_eq_tiGibbsMeasure hlam hm hr hsol
  · rintro rfl
    exact tiGibbsMeasure_mem_altMeasureSet hm hr hlam

/-- If there exists an alternating `(m, r)` Splitting Gibbs Measure that is not
translation-invariant, then `m + r ≤ k - 2`. -/
theorem add_le_sub_two_of_exists_altMeasure_not_ti {k m r : ℕ} {lam : ℝ}
    (hm : m ≤ k) (hr : r ≤ k) (hlam : 0 < lam)
    (hex : ∃ μ ∈ AltMeasureSet k m r hm hr hlam, ¬ IsTranslationInvariantMeasure hlam μ) :
    m + r ≤ k - 2 := by
  obtain ⟨μ, hμ, hnot_ti⟩ := hex
  by_contra hlt
  have hkmr : k - 1 ≤ m + r := by omega
  rw [altMeasureSet_eq_singleton_of_add_ge_sub_one hm hr hkmr hlam, Set.mem_singleton_iff] at hμ
  exact hnot_ti (hμ ▸ isTranslationInvariantMeasure_tiGibbsMeasure hlam)

/-- When `2 ≤ k` and `m + r ≤ k - 2`, for every
`lam > ((k - m - r) / (k - m - r - 1)) ^ k / (k - m - r - 1)` there exists a non-translation-
invariant Hard-Core Gibbs measure in `AltMeasureSet`. -/
theorem exists_altMeasure_not_ti_of_gt_threshold {k m r : ℕ} {lam : ℝ}
    (hk : 2 ≤ k) (hm : m ≤ k) (hr : r ≤ k) (hmr : m + r ≤ k - 2) (hlam_pos : 0 < lam)
    (hlam : ((k - m - r : ℝ) / (k - m - r - 1 : ℝ)) ^ k / (k - m - r - 1 : ℝ) < lam) :
    ∃ μ ∈ AltMeasureSet k m r hm hr hlam_pos,
      IsHCGibbsMeasure k lam μ ∧ ¬ IsTranslationInvariantMeasure hlam_pos μ := by
  obtain ⟨x, y, hxy, hsol⟩ := exists_altSol_ne_of_gt_threshold hk hmr hlam
  have hm_lt : m < k := by omega
  refine ⟨altMeasure k m r hlam_pos hm hr x y hsol, ⟨x, y, hsol, rfl⟩,
    altMeasure_isHCGibbsMeasure hlam_pos hm hr x y hsol, ?_⟩
  rw [isTranslationInvariantMeasure_altMeasure_iff hm_lt hlam_pos]
  exact hxy.ne

/-- In the symmetric case `m = r` with `2 ≤ k` and `2 * m ≤ k - 2`, for every
`lam > thm5CritLambda k m` there exist at least three distinct Hard-Core Gibbs measures in
`AltMeasureSet`, one translation-invariant (`μ₀`) and two non-translation-invariant (`μ₁, μ₂`). -/
theorem exists_three_altMeasure_of_eq_of_gt_crit {k m : ℕ} {lam : ℝ}
    (hk : 2 ≤ k) (hm_le : m ≤ k) (hm : 2 * m ≤ k - 2) (hlam_pos : 0 < lam)
    (hlam : thm5CritLambda k m < lam) :
    ∃ μ₀ μ₁ μ₂ : Measure (HalfTree k → Bool),
      μ₀ ∈ AltMeasureSet k m m hm_le hm_le hlam_pos ∧
      μ₁ ∈ AltMeasureSet k m m hm_le hm_le hlam_pos ∧
      μ₂ ∈ AltMeasureSet k m m hm_le hm_le hlam_pos ∧
      μ₀ ≠ μ₁ ∧ μ₀ ≠ μ₂ ∧ μ₁ ≠ μ₂ ∧
      IsTranslationInvariantMeasure hlam_pos μ₀ ∧
      ¬ IsTranslationInvariantMeasure hlam_pos μ₁ ∧
      ¬ IsTranslationInvariantMeasure hlam_pos μ₂ := by
  obtain ⟨x, y, hxy, hx_ti, hy_ti, hsol_xy, hsol_yx, hsol_ti⟩ :=
    exists_three_altSol_of_eq_of_gt_crit hk hm hlam
  have hm_lt : m < k := by omega
  let μ₀ := altMeasure k m m hlam_pos hm_le hm_le (tiSol k lam) (tiSol k lam) hsol_ti
  let μ₁ := altMeasure k m m hlam_pos hm_le hm_le x y hsol_xy
  let μ₂ := altMeasure k m m hlam_pos hm_le hm_le y x hsol_yx
  refine ⟨μ₀, μ₁, μ₂, ⟨_, _, hsol_ti, rfl⟩, ⟨x, y, hsol_xy, rfl⟩, ⟨y, x, hsol_yx, rfl⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (altMeasure_eq_iff hm_lt hlam_pos hsol_ti hsol_xy).not.mpr fun h ↦ hx_ti h.1.symm
  · exact (altMeasure_eq_iff hm_lt hlam_pos hsol_ti hsol_yx).not.mpr fun h ↦ hy_ti h.1.symm
  · exact (altMeasure_eq_iff hm_lt hlam_pos hsol_xy hsol_yx).not.mpr fun h ↦ hxy.ne h.1
  · exact (isTranslationInvariantMeasure_altMeasure_iff hm_lt hlam_pos _ _ hsol_ti).mpr rfl
  · exact (isTranslationInvariantMeasure_altMeasure_iff hm_lt hlam_pos x y hsol_xy).not.mpr hxy.ne
  · exact (isTranslationInvariantMeasure_altMeasure_iff hm_lt hlam_pos y x hsol_yx).not.mpr
      hxy.ne.symm

/-! ### Section 2: Subsection 3.1 (`m + r = k - 2`, `k ≥ 2`) — Parametric Reduction and Calculus -/

/-- Critical activity parameter `λ_{cr} = k^k / ((m + 1)^{m + 1} (k - m - 1)^{k - m - 1})` for
the boundary regime `m + r = k - 2` (`k ≥ 2`). -/
noncomputable def altCritLambda (k m : ℕ) : ℝ :=
  (k : ℝ) ^ k / (((m + 1 : ℕ) : ℝ) ^ (m + 1) * ((k - m - 1 : ℕ) : ℝ) ^ (k - m - 1))

/-- Definitional expansion of `altCritLambda`. -/
theorem altCritLambda_def (k m : ℕ) :
    altCritLambda k m =
      (k : ℝ) ^ k / (((m + 1 : ℕ) : ℝ) ^ (m + 1) * ((k - m - 1 : ℕ) : ℝ) ^ (k - m - 1)) :=
  rfl

/-- Parametric curve `u ↦ (1 + u)^k / u^{k - m - 1}` governing positive solutions of
`(1 + λ x)^k - λ^{k - m} x^{k - m - 1} = 0` via `u = λ x` when `m + r = k - 2`. -/
noncomputable def altParamFn (k m : ℕ) (u : ℝ) : ℝ :=
  (1 + u) ^ k / u ^ (k - m - 1)

/-- Definitional expansion of `altParamFn`. -/
theorem altParamFn_def (k m : ℕ) (u : ℝ) :
    altParamFn k m u = (1 + u) ^ k / u ^ (k - m - 1) :=
  rfl

private lemma natCast_self_pow_pos (n : ℕ) : 0 < (n : ℝ) ^ n := by
  cases n with
  | zero => simp
  | succ n' => positivity

/-- The critical activity `altCritLambda k m` is strictly positive for all `k, m : ℕ`. -/
theorem altCritLambda_pos (k m : ℕ) : 0 < altCritLambda k m := by
  rw [altCritLambda_def]
  exact div_pos (natCast_self_pow_pos k)
    (mul_pos (natCast_self_pow_pos (m + 1)) (natCast_self_pow_pos (k - m - 1)))

/-- Value of `altParamFn k m` at `u = 1`: `altParamFn k m 1 = 2 ^ k`. -/
@[simp, grind =]
theorem altParamFn_one (k m : ℕ) : altParamFn k m 1 = (2 : ℝ) ^ k := by
  rw [altParamFn_def]
  norm_num

/-- At the critical point `u_* = (k - m - 1) / (m + 1)`, `altParamFn k m` attains `altCritLambda`
whenever `m < k`. -/
theorem altParamFn_crit {k m : ℕ} (hm : m < k) :
    altParamFn k m (((k - m - 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) = altCritLambda k m := by
  rw [altParamFn_def, altCritLambda_def]
  set a : ℝ := ((m + 1 : ℕ) : ℝ)
  set b : ℝ := ((k - m - 1 : ℕ) : ℝ)
  have ha_pos : 0 < a := by positivity
  have hab : a + b = (k : ℝ) := by
    dsimp [a, b]
    exact_mod_cast (show (m + 1) + (k - m - 1) = k by omega)
  have h1 : 1 + b / a = (k : ℝ) / a := by
    rw [← hab]
    field_simp [ha_pos.ne']
  rw [h1, div_pow, div_pow]
  cases hb : k - m - 1 with
  | zero =>
    have hmk : m + 1 = k := by omega
    rw [hmk]
    simp
  | succ d =>
    have hb_pos : 0 < b := by dsimp [b]; rw [hb]; positivity
    have hpow_a : a ^ k = a ^ (m + 1) * a ^ (d + 1) := by
      rw [← pow_add, show (m + 1) + (d + 1) = k by omega]
    rw [hpow_a]
    field_simp [ha_pos.ne', hb_pos.ne']

/-- Exact parametric equivalence for non-diagonal solutions of `AltSol k m r lam` in the boundary
case `m + r = k - 2` (`k ≥ 2`, `lam > 0`). -/
theorem altSol_iff_of_add_eq_sub_two {k m r : ℕ} {lam x y : ℝ}
    (hk : 2 ≤ k) (hmr : m + r = k - 2) (hlam : 0 < lam) :
    AltSol k m r lam x y ∧ x ≠ y ↔
      let u := lam * x
      0 < u ∧ u ≠ 1 ∧ altParamFn k m u = lam ∧
        x = u ^ (r + 2) / (1 + u) ^ k ∧ y = u ^ r / (1 + u) ^ k := by
  have hm_le : m ≤ k := by omega
  have hr_le : r ≤ k := by omega
  have hkm : k - m = r + 2 := by omega
  have hkr : k - r = m + 2 := by omega
  have hkm1 : k - m - 1 = r + 1 := by omega
  constructor
  · rintro ⟨hsol, hne⟩
    have hrat := altSol_ratio_le hm_le hr_le (by omega : m + r ≤ k) hlam hsol
    rw [show k - m - r = 2 by omega] at hrat
    have hsub := sub_mul_altRatioPoly 2 lam x y
    rw [altRatioPoly_two, sub_eq_zero.mpr hrat] at hsub
    have hxy_prod : lam ^ 2 * x * y = 1 := by
      have h0 : lam ^ 2 * x * y - 1 = 0 :=
        (mul_eq_zero.mp hsub.symm).resolve_left (sub_ne_zero.mpr hne.symm)
      linarith
    obtain ⟨hx_pos, hy_pos, hx_eq, hy_eq⟩ := (altSol_iff k m r lam x y).mp hsol
    dsimp only
    set u : ℝ := lam * x
    have hu_pos : 0 < u := mul_pos hlam hx_pos
    have hu1_pos : 0 < 1 + u := by linarith
    have hly : lam * y = u⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      dsimp [u]
      linarith
    have hu_ne : u ≠ 1 := by
      intro hu1
      have hlx : lam * x = 1 := hu1
      have hly1 : lam * y = 1 := by rw [hly, hu1, inv_one]
      exact hne (mul_left_cancel₀ hlam.ne' (hlx.trans hly1.symm))
    have h1ly : (1 + lam * y)⁻¹ = u / (1 + u) := by
      rw [hly]
      field_simp [hu_pos.ne', hu1_pos.ne']
      ring
    have hx_val : x = u ^ (r + 2) / (1 + u) ^ k := by
      rw [hx_eq, h1ly, hkm, inv_pow, div_pow,
        show (1 + u) ^ k = (1 + u) ^ m * (1 + u) ^ (r + 2) by
          rw [← pow_add, show m + (r + 2) = k by omega]]
      field_simp [hu1_pos.ne']
    have hy_val : y = u ^ r / (1 + u) ^ k := by
      rw [hy_eq, h1ly, hkr, inv_pow, div_pow,
        show (1 + u) ^ k = (1 + u) ^ r * (1 + u) ^ (m + 2) by
          rw [← pow_add, show r + (m + 2) = k by omega]]
      field_simp [hu1_pos.ne']
    have hparam : altParamFn k m u = lam := by
      rw [altParamFn_def, hkm1]
      have hlx : lam * (u ^ (r + 2) / (1 + u) ^ k) = u := by rw [← hx_val]
      have hpow_u : u ^ (r + 2) = u ^ (r + 1) * u := by rw [pow_succ]
      rw [hpow_u] at hlx
      field_simp [hu_pos.ne', hu1_pos.ne'] at hlx ⊢
      linarith
    exact ⟨hu_pos, hu_ne, hparam, hx_val, hy_val⟩
  · dsimp only
    rintro ⟨hu_pos, hu_ne, hparam, hx_val, hy_val⟩
    set u : ℝ := lam * x
    have hu1_pos : 0 < 1 + u := by linarith
    have hlam_eq : lam = (1 + u) ^ k / u ^ (r + 1) := by
      rw [← hparam, altParamFn_def, hkm1]
    have hx_pos : 0 < x := by rw [hx_val]; positivity
    have hy_pos : 0 < y := by rw [hy_val]; positivity
    have hly : lam * y = u⁻¹ := by
      rw [hlam_eq, hy_val, pow_succ]
      field_simp [hu_pos.ne', hu1_pos.ne']
    have h1ly : (1 + lam * y)⁻¹ = u / (1 + u) := by
      rw [hly]
      field_simp [hu_pos.ne', hu1_pos.ne']
      ring
    have hne : x ≠ y := by
      intro hxy
      have hlxy : u = u⁻¹ := by
        calc u = lam * x := rfl
          _ = lam * y := by rw [hxy]
          _ = u⁻¹ := hly
      have hu_sq : u ^ 2 = 1 := by
        field_simp [hu_pos.ne'] at hlxy
        linarith
      have hu1 : u = 1 := by nlinarith
      exact hu_ne hu1
    refine ⟨(altSol_iff k m r lam x y).mpr ⟨hx_pos, hy_pos, ?_, ?_⟩, hne⟩
    · rw [show lam * x = u from rfl, h1ly, hkm, hx_val, inv_pow, div_pow,
        show (1 + u) ^ k = (1 + u) ^ m * (1 + u) ^ (r + 2) by
          rw [← pow_add, show m + (r + 2) = k by omega]]
      field_simp [hu1_pos.ne']
    · rw [show lam * x = u from rfl, h1ly, hkr, hy_val, inv_pow, div_pow,
        show (1 + u) ^ k = (1 + u) ^ r * (1 + u) ^ (m + 2) by
          rw [← pow_add, show r + (m + 2) = k by omega]]
      field_simp [hu1_pos.ne']

/-- At `u = 1` (where `altParamFn k m 1 = 2 ^ k`), the parametric point
`(u ^ (r + 2) / (1 + u) ^ k, u ^ r / (1 + u) ^ k)` equals `(2⁻¹ ^ k, 2⁻¹ ^ k)`, which coincides
with the diagonal translation-invariant solution `(tiSol k (2 ^ k), tiSol k (2 ^ k))`. -/
theorem altParamSol_one_eq_tiSol (k r : ℕ) :
    ((1 : ℝ) ^ (r + 2) / (1 + 1) ^ k, (1 : ℝ) ^ r / (1 + 1) ^ k) =
      ((2 : ℝ)⁻¹ ^ k, (2 : ℝ)⁻¹ ^ k) ∧
    ((2 : ℝ)⁻¹ ^ k, (2 : ℝ)⁻¹ ^ k) = (tiSol k (2 ^ k), tiSol k (2 ^ k)) := by
  refine ⟨?_, by rw [tiSol_two_pow]⟩
  rw [one_pow, one_pow, show (1 + 1 : ℝ) = 2 by norm_num, inv_pow, one_div]

/-- Derivative of `altParamFn k m` at any nonzero `u` when `m < k`. -/
theorem hasDerivAt_altParamFn {k m : ℕ} (hm : m < k) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (altParamFn k m)
      ((1 + u) ^ (k - 1) * (((m + 1 : ℕ) : ℝ) * u - ((k - m - 1 : ℕ) : ℝ)) / u ^ (k - m)) u := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 u := by
    simpa using (hasDerivAt_id u).const_add (1 : ℝ)
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ k) ((k : ℝ) * (1 + u) ^ (k - 1) * 1) u :=
    hlin.pow k
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ (k - m - 1))
      (((k - m - 1 : ℕ) : ℝ) * u ^ (k - m - 1 - 1)) u :=
    hasDerivAt_pow (k - m - 1) u
  have hdiv : HasDerivAt (altParamFn k m) _ u := h1.fun_div h2 (pow_ne_zero _ hu)
  refine hdiv.congr_deriv ?_
  cases hb : k - m - 1 with
  | zero =>
    have hkm : k - m = 1 := by omega
    have hmk : m + 1 = k := by omega
    rw [hkm, hmk]
    simp only [Nat.cast_zero, zero_mul, mul_zero, sub_zero, pow_zero, mul_one, one_pow, div_one,
      pow_one]
    field_simp [hu]
  | succ d =>
    have hkm : k - m = d + 2 := by omega
    have hk1 : 1 ≤ k := by omega
    have hpow1 : (1 + u) ^ k = (1 + u) ^ (k - 1) * (1 + u) := by
      rw [← pow_succ, Nat.sub_add_cancel hk1]
    have hk_cast : (k : ℝ) = ((m + 1 : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show k = (m + 1) + (d + 1) by omega)
    rw [hkm, Nat.add_sub_cancel, hpow1, hk_cast]
    have hpow_d1 : u ^ (d + 1) = u ^ d * u := pow_succ u d
    have hpow_d2 : u ^ (d + 2) = u ^ d * u ^ 2 := by rw [pow_add]
    rw [hpow_d1, hpow_d2]
    have hud : u ^ d ≠ 0 := pow_ne_zero d hu
    field_simp [hu, hud]
    ring

private lemma continuousOn_altParamFn_Ioi (k m : ℕ) :
    ContinuousOn (altParamFn k m) (Set.Ioi 0) :=
  ((continuous_const.add continuous_id).pow k).continuousOn.div
    (continuous_id.pow (k - m - 1)).continuousOn fun _ hx ↦ pow_ne_zero _ (ne_of_gt hx)

/-- `altParamFn k m` is strictly decreasing on `(0, (k - m - 1) / (m + 1)]` when `m < k`. -/
theorem strictAntiOn_altParamFn {k m : ℕ} (hm : m < k) :
    StrictAntiOn (altParamFn k m)
      (Set.Ioc 0 (((k - m - 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))) := by
  set u₀ : ℝ := ((k - m - 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 u₀) ?_ ?_
  · exact (continuousOn_altParamFn_Ioi k m).mono fun x hx ↦ hx.1
  · rw [interior_Ioc]
    intro x hx
    have hu_pos : 0 < x := hx.1
    rw [(hasDerivAt_altParamFn hm hu_pos.ne').deriv]
    have ha_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hnum_neg : ((m + 1 : ℕ) : ℝ) * x - ((k - m - 1 : ℕ) : ℝ) < 0 := by
      have hlt : ((m + 1 : ℕ) : ℝ) * x < ((k - m - 1 : ℕ) : ℝ) := by
        rw [mul_comm, ← lt_div_iff₀ ha_pos]
        exact hx.2
      linarith
    have h1u : 0 < (1 + x) ^ (k - 1) := by positivity
    have hxu : 0 < x ^ (k - m) := pow_pos hu_pos _
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1u hnum_neg) hxu

/-- `altParamFn k m` is strictly increasing on `[(k - m - 1) / (m + 1), ∞)` when `m + 2 ≤ k`. -/
theorem strictMonoOn_altParamFn {k m : ℕ} (hm : m + 2 ≤ k) :
    StrictMonoOn (altParamFn k m)
      (Set.Ici (((k - m - 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))) := by
  set u₀ : ℝ := ((k - m - 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
  have hu₀_pos : 0 < u₀ := by
    dsimp [u₀]
    have hb : (0 : ℝ) < ((k - m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - m - 1 by omega)
    positivity
  refine strictMonoOn_of_deriv_pos (convex_Ici u₀) ?_ ?_
  · exact (continuousOn_altParamFn_Ioi k m).mono fun x hx ↦ lt_of_lt_of_le hu₀_pos hx
  · rw [interior_Ici]
    intro x hx
    have hx_gt : u₀ < x := hx
    have hu_pos : 0 < x := lt_trans hu₀_pos hx_gt
    rw [(hasDerivAt_altParamFn (by omega : m < k) hu_pos.ne').deriv]
    have ha_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hnum_pos : 0 < ((m + 1 : ℕ) : ℝ) * x - ((k - m - 1 : ℕ) : ℝ) := by
      have hgt : ((k - m - 1 : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) * x := by
        rw [mul_comm, ← div_lt_iff₀ ha_pos]
        exact hx_gt
      linarith
    have h1u : 0 < (1 + x) ^ (k - 1) := by positivity
    have hxu : 0 < x ^ (k - m) := pow_pos hu_pos _
    exact div_pos (mul_pos h1u hnum_pos) hxu

/-- Global minimum of `altParamFn k m` on `(0, ∞)`: for all `u > 0` (with `m + 2 ≤ k`),
`altCritLambda k m ≤ altParamFn k m u`, with equality if and only if
`u = (k - m - 1) / (m + 1)`. -/
theorem altCritLambda_le_altParamFn {k m : ℕ} (hm : m + 2 ≤ k) {u : ℝ} (hu : 0 < u) :
    altCritLambda k m ≤ altParamFn k m u ∧
      (altParamFn k m u = altCritLambda k m ↔
        u = ((k - m - 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
  set u₀ : ℝ := ((k - m - 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
  have hu₀_pos : 0 < u₀ := by
    dsimp [u₀]
    have hb : (0 : ℝ) < ((k - m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - m - 1 by omega)
    positivity
  have hcrit : altParamFn k m u₀ = altCritLambda k m := altParamFn_crit (by omega : m < k)
  rcases lt_trichotomy u u₀ with hlt | rfl | hgt
  · have hstrict : altCritLambda k m < altParamFn k m u := by
      rw [← hcrit]
      exact strictAntiOn_altParamFn (by omega : m < k) ⟨hu, hlt.le⟩ ⟨hu₀_pos, le_rfl⟩ hlt
    exact ⟨hstrict.le, ⟨fun h ↦ absurd h hstrict.ne', fun h ↦ absurd h hlt.ne⟩⟩
  · exact ⟨hcrit.symm.le, ⟨fun _ ↦ rfl, fun _ ↦ hcrit⟩⟩
  · have hstrict : altCritLambda k m < altParamFn k m u := by
      rw [← hcrit]
      exact strictMonoOn_altParamFn hm le_rfl hgt.le hgt
    exact ⟨hstrict.le, ⟨fun h ↦ absurd h hstrict.ne', fun h ↦ absurd h hgt.ne'⟩⟩

/-- Bounds on `altCritLambda k m` when `m + 2 ≤ k`:
`(k.choose (m + 1) : ℝ) < altCritLambda k m ≤ 2 ^ k`. -/
theorem choose_lt_altCritLambda_le_two_pow {k m : ℕ} (hm : m + 2 ≤ k) :
    (k.choose (m + 1) : ℝ) < altCritLambda k m ∧ altCritLambda k m ≤ (2 : ℝ) ^ k := by
  refine ⟨?_, ?_⟩
  · rw [altCritLambda_def]
    set a : ℝ := ((m + 1 : ℕ) : ℝ)
    set b : ℝ := ((k - m - 1 : ℕ) : ℝ)
    have ha_pos : 0 < a := by positivity
    have hb_pos : 0 < b := by dsimp [b]; exact_mod_cast (show 0 < k - m - 1 by omega)
    have hden_pos : 0 < a ^ (m + 1) * b ^ (k - m - 1) := by positivity
    rw [lt_div_iff₀ hden_pos]
    have hab : a + b = (k : ℝ) := by
      dsimp [a, b]
      exact_mod_cast (show (m + 1) + (k - m - 1) = k by omega)
    rw [← hab, add_pow]
    let f : ℕ → ℝ := fun j ↦ a ^ j * b ^ (k - j) * (k.choose j : ℝ)
    have hf_nonneg : ∀ j ∈ Finset.range (k + 1), 0 ≤ f j := fun j _ ↦ by dsimp [f]; positivity
    have h0_mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hm1_mem : m + 1 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hsub : ({0, m + 1} : Finset ℕ) ⊆ Finset.range (k + 1) := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact h0_mem
      · exact Finset.mem_singleton.mp hj' ▸ hm1_mem
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦ hf_nonneg j hj
    rw [Finset.sum_pair (by omega : 0 ≠ m + 1)] at hsum_le
    have hf0 : 0 < f 0 := by
      dsimp [f]
      simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
      positivity
    have hfm1 : f (m + 1) = (k.choose (m + 1) : ℝ) * (a ^ (m + 1) * b ^ (k - m - 1)) := by
      dsimp [f]
      rw [show k - (m + 1) = k - m - 1 by omega]
      ring
    linarith
  · rw [← altParamFn_one k m]
    exact (altCritLambda_le_altParamFn hm zero_lt_one).1

/-- In the boundary regime `2 ≤ k` and `m + r = k - 2`, `altCritLambda k m = 2 ^ k` if and only
if `m = r`. -/
theorem altCritLambda_eq_two_pow_iff {k m r : ℕ} (hk : 2 ≤ k) (hmr : m + r = k - 2) :
    altCritLambda k m = (2 : ℝ) ^ k ↔ m = r := by
  have hm : m + 2 ≤ k := by omega
  rw [eq_comm, ← altParamFn_one k m, (altCritLambda_le_altParamFn hm zero_lt_one).2]
  have ha_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [eq_div_iff ha_pos.ne', one_mul, show k - m - 1 = r + 1 by omega]
  norm_cast
  omega

/-- In the boundary regime `2 ≤ k` and `m + r = k - 2`, `altCritLambda k m < 2 ^ k` if and only
if `m ≠ r`. -/
theorem altCritLambda_lt_two_pow_iff {k m r : ℕ} (hk : 2 ≤ k) (hmr : m + r = k - 2) :
    altCritLambda k m < (2 : ℝ) ^ k ↔ m ≠ r := by
  have hle := (choose_lt_altCritLambda_le_two_pow (by omega : m + 2 ≤ k)).2
  rw [lt_iff_le_and_ne, ← not_iff_not]
  push Not
  exact ⟨fun h ↦ (altCritLambda_eq_two_pow_iff hk hmr).mp ( h hle),
    fun h _ ↦ (altCritLambda_eq_two_pow_iff hk hmr).mpr h⟩

/-- As `u → 0⁺`, `altParamFn k m u → +∞` whenever `m + 2 ≤ k`. -/
theorem tendsto_altParamFn_nhdsGT_zero {k m : ℕ} (hm : m + 2 ≤ k) :
    Tendsto (altParamFn k m) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ tendsto_inv_nhdsGT_zero
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u ⟨hu0, hu1⟩
  rw [altParamFn_def]
  have hub : u ^ (k - m - 1) ≤ u := by
    simpa only [pow_one] using pow_le_pow_of_le_one hu0.le hu1.le (by omega : 1 ≤ k - m - 1)
  have hub_pos : 0 < u ^ (k - m - 1) := pow_pos hu0 _
  have h1u : (1 : ℝ) ≤ (1 + u) ^ k := one_le_pow₀ (by linarith)
  calc u⁻¹ = 1 / u := inv_eq_one_div u
    _ ≤ 1 / u ^ (k - m - 1) := one_div_le_one_div_of_le hub_pos hub
    _ ≤ (1 + u) ^ k / u ^ (k - m - 1) := div_le_div_of_nonneg_right h1u hub_pos.le

/-- As `u → +∞`, `altParamFn k m u → +∞` whenever `m < k`. -/
theorem tendsto_altParamFn_atTop {k m : ℕ} (hm : m < k) :
    Tendsto (altParamFn k m) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu1
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hub_pos : 0 < u ^ (k - m - 1) := pow_pos hu0 _
  rw [altParamFn_def]
  have hpow_k : u ^ k ≤ (1 + u) ^ k := pow_le_pow_left₀ hu0.le (by linarith) k
  have hpow_split : u ^ k / u ^ (k - m - 1) = u ^ (m + 1) := by
    have hsum : u ^ k = u ^ (m + 1) * u ^ (k - m - 1) := by
      rw [← pow_add, show (m + 1) + (k - m - 1) = k by omega]
    rw [hsum, mul_div_cancel_right₀ _ hub_pos.ne']
  have hum : u ≤ u ^ (m + 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hu1 (by omega : 1 ≤ m + 1)
  calc id u = u := rfl
    _ ≤ u ^ (m + 1) := hum
    _ = u ^ k / u ^ (k - m - 1) := hpow_split.symm
    _ ≤ (1 + u) ^ k / u ^ (k - m - 1) := div_le_div_of_nonneg_right hpow_k hub_pos.le

/-- For `m + 2 ≤ k` and `lam > altCritLambda k m`, the equation `altParamFn k m u = lam` has a
unique root `u₁` in `(0, u_*)` and a unique root `u₂` in `(u_*, ∞)`, where
`u_* = (k - m - 1) / (m + 1)`. -/
theorem existsUnique_altParamFn_eq_of_gt_crit {k m : ℕ} {lam : ℝ}
    (hm : m + 2 ≤ k) (hlam : altCritLambda k m < lam) :
    (∃! u₁ : ℝ,
        u₁ ∈ Set.Ioo 0 (((k - m - 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ∧
          altParamFn k m u₁ = lam) ∧
      (∃! u₂ : ℝ,
        ((k - m - 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) < u₂ ∧
          altParamFn k m u₂ = lam) := by
  set u₀ : ℝ := ((k - m - 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
  have hu₀_pos : 0 < u₀ := by
    dsimp [u₀]
    have hb : (0 : ℝ) < ((k - m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - m - 1 by omega)
    positivity
  have hcrit : altParamFn k m u₀ = altCritLambda k m := altParamFn_crit (by omega : m < k)
  constructor
  · have hev0 : ∀ᶠ u in 𝓝[>] (0 : ℝ), lam < altParamFn k m u :=
      (tendsto_altParamFn_nhdsGT_zero hm).eventually (Filter.eventually_gt_atTop lam)
    have hmem_nhds : {u : ℝ | u ∈ Set.Ioo 0 u₀ ∧ lam < altParamFn k m u} ∈ 𝓝[>] (0 : ℝ) :=
      Filter.inter_mem (Ioo_mem_nhdsGT hu₀_pos) hev0
    obtain ⟨a, ⟨ha_pos, ha_lt⟩, ha_gt⟩ := Filter.nonempty_of_mem hmem_nhds
    have hcont_left : ContinuousOn (altParamFn k m) (Set.Icc a u₀) :=
      (continuousOn_altParamFn_Ioi k m).mono fun u hu ↦ lt_of_lt_of_le ha_pos hu.1
    have hivt_left : lam ∈ Set.Icc (altParamFn k m u₀) (altParamFn k m a) :=
      ⟨by linarith [hcrit], ha_gt.le⟩
    obtain ⟨u₁, hu₁_Icc, hu₁_eq⟩ := intermediate_value_Icc' ha_lt.le hcont_left hivt_left
    have hu₁_lt : u₁ < u₀ := lt_of_le_of_ne hu₁_Icc.2 fun h ↦ by linarith [h ▸ hu₁_eq, hcrit]
    have hu₁_pos : 0 < u₁ := lt_of_lt_of_le ha_pos hu₁_Icc.1
    refine ⟨u₁, ⟨⟨hu₁_pos, hu₁_lt⟩, hu₁_eq⟩, fun v ⟨hv_Ioo, hv_eq⟩ ↦ ?_⟩
    exact (strictAntiOn_altParamFn (by omega : m < k)).injOn
      ⟨hv_Ioo.1, hv_Ioo.2.le⟩ ⟨hu₁_pos, hu₁_lt.le⟩ (hv_eq.trans hu₁_eq.symm)
  · have hev_top : ∀ᶠ u in atTop, u₀ < u ∧ lam < altParamFn k m u :=
      (Filter.eventually_gt_atTop u₀).and
        ((tendsto_altParamFn_atTop (by omega : m < k)).eventually (Filter.eventually_gt_atTop lam))
    obtain ⟨b, hb_gt_u₀, hb_gt_lam⟩ := hev_top.exists
    have hcont_right : ContinuousOn (altParamFn k m) (Set.Icc u₀ b) :=
      (continuousOn_altParamFn_Ioi k m).mono fun u hu ↦ lt_of_lt_of_le hu₀_pos hu.1
    have hivt_right : lam ∈ Set.Icc (altParamFn k m u₀) (altParamFn k m b) :=
      ⟨by linarith [hcrit], hb_gt_lam.le⟩
    obtain ⟨u₂, hu₂_Icc, hu₂_eq⟩ := intermediate_value_Icc hb_gt_u₀.le hcont_right hivt_right
    have hu₂_gt : u₀ < u₂ := lt_of_le_of_ne hu₂_Icc.1 fun h ↦ by linarith [h ▸ hu₂_eq, hcrit]
    refine ⟨u₂, ⟨hu₂_gt, hu₂_eq⟩, fun v ⟨hv_gt, hv_eq⟩ ↦ ?_⟩
    exact (strictMonoOn_altParamFn hm).injOn hv_gt.le hu₂_gt.le (hv_eq.trans hu₂_eq.symm)

/-! ### Section 3: Theorem 6 — Exact Classification for `m + r = k - 2`, `k ≥ 2` -/

private noncomputable def altParamPair (k r : ℕ) (u : ℝ) : ℝ × ℝ :=
  (u ^ (r + 2) / (1 + u) ^ k, u ^ r / (1 + u) ^ k)

private def altParamRootSet (k m : ℕ) (lam : ℝ) : Set ℝ :=
  {u : ℝ | 0 < u ∧ u ≠ 1 ∧ altParamFn k m u = lam}

private lemma altParamPair_fst_mul {k m r : ℕ} {lam u : ℝ}
    (hk : 2 ≤ k) (hmr : m + r = k - 2) (hu : 0 < u) (hparam : altParamFn k m u = lam) :
    lam * (altParamPair k r u).1 = u := by
  rw [← hparam, altParamFn_def, altParamPair, show k - m - 1 = r + 1 by omega, pow_succ _ (r + 1)]
  have hu1 : 0 < 1 + u := by linarith
  field_simp [hu.ne', hu1.ne']

private lemma altSolSet_eq_insert_image {k m r : ℕ} {lam : ℝ}
    (hk : 2 ≤ k) (hmr : m + r = k - 2) (hlam : 0 < lam) :
    AltSolSet k m r lam =
      insert (tiSol k lam, tiSol k lam) (altParamPair k r '' altParamRootSet k m lam) := by
  have hm_le : m ≤ k := by omega
  have hr_le : r ≤ k := by omega
  ext ⟨x, y⟩
  simp only [mem_altSolSet, Set.mem_insert_iff, Prod.mk.injEq, Set.mem_image, altParamRootSet,
    Set.mem_ofPred_eq]
  constructor
  · intro hsol
    by_cases hxy : x = y
    · subst hxy
      exact Or.inl ⟨(altSol_diag_iff_eq_tiSol hm_le hr_le hlam).mp hsol,
        (altSol_diag_iff_eq_tiSol hm_le hr_le hlam).mp hsol⟩
    · obtain ⟨hu0, hu1, hfn, hx, hy⟩ :=
        (altSol_iff_of_add_eq_sub_two hk hmr hlam).mp ⟨hsol, hxy⟩
      exact Or.inr ⟨lam * x, ⟨hu0, hu1, hfn⟩, Prod.ext hx.symm hy.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨u, ⟨hu0, hu1, hfn⟩, hpair⟩)
    · exact (altSol_diag_iff_eq_tiSol hm_le hr_le hlam).mpr rfl
    · injection hpair with hx hy
      have hx' : x = u ^ (r + 2) / (1 + u) ^ k := hx.symm
      have hy' : y = u ^ r / (1 + u) ^ k := hy.symm
      have hlx : lam * x = u := by
        rw [hx']
        exact altParamPair_fst_mul hk hmr hu0 hfn
      exact ((altSol_iff_of_add_eq_sub_two hk hmr hlam).mpr
        (by dsimp only; rw [hlx]; exact ⟨hu0, hu1, hfn, hx', hy'⟩)).1

private lemma ncard_altSolSet_eq_succ {k m r : ℕ} {lam : ℝ}
    (hk : 2 ≤ k) (hmr : m + r = k - 2) (hlam : 0 < lam)
    (hfin : (altParamRootSet k m lam).Finite) :
    (AltSolSet k m r lam).ncard = (altParamRootSet k m lam).ncard + 1 := by
  rw [altSolSet_eq_insert_image hk hmr hlam]
  have hnot_mem : (tiSol k lam, tiSol k lam) ∉ altParamPair k r '' altParamRootSet k m lam := by
    rintro ⟨u, ⟨hu0, hu1, hfn⟩, hpair⟩
    have hlx : lam * (altParamPair k r u).1 = u := altParamPair_fst_mul hk hmr hu0 hfn
    have hsol_ne : AltSol k m r lam (altParamPair k r u).1 (altParamPair k r u).2 ∧
        (altParamPair k r u).1 ≠ (altParamPair k r u).2 :=
      (altSol_iff_of_add_eq_sub_two hk hmr hlam).mpr
        (by dsimp only; rw [hlx]; exact ⟨hu0, hu1, hfn, rfl, rfl⟩)
    injection hpair with h1 h2
    exact hsol_ne.2 (h1.trans h2.symm)
  have hinj : Set.InjOn (altParamPair k r) (altParamRootSet k m lam) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 := altParamPair_fst_mul hk hmr hu₁.1 hu₁.2.2
    have h2 := altParamPair_fst_mul hk hmr hu₂.1 hu₂.2.2
    rw [heq] at h1
    exact h1.symm.trans h2
  rw [Set.ncard_insert_of_notMem hnot_mem (hfin.image _), hinj.ncard_image]

private lemma pos_altParamFn_roots_of_gt_crit {k m : ℕ} {lam : ℝ}
    (hm : m + 2 ≤ k) (hlam : altCritLambda k m < lam) :
    ∃ u₁ u₂ : ℝ, u₁ ≠ u₂ ∧
      {u : ℝ | 0 < u ∧ altParamFn k m u = lam} = {u₁, u₂} := by
  obtain ⟨⟨u₁, ⟨hu₁_Ioo, hu₁_eq⟩, hu₁_uniq⟩, ⟨u₂, ⟨hu₂_gt, hu₂_eq⟩, hu₂_uniq⟩⟩ :=
    existsUnique_altParamFn_eq_of_gt_crit hm hlam
  refine ⟨u₁, u₂, (lt_trans hu₁_Ioo.2 hu₂_gt).ne, ?_⟩
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hu_pos, hu_eq⟩
    set u₀ : ℝ := ((k - m - 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
    rcases lt_trichotomy u u₀ with hlt | heq | hgt
    · exact Or.inl (hu₁_uniq u ⟨⟨hu_pos, hlt⟩, hu_eq⟩)
    · exfalso
      have hcrit : altParamFn k m u₀ = altCritLambda k m := altParamFn_crit (by omega : m < k)
      rw [← heq, hu_eq] at hcrit
      exact hlam.ne hcrit.symm
    · exact Or.inr (hu₂_uniq u ⟨hgt, hu_eq⟩)
  · rintro (rfl | rfl)
    · exact ⟨hu₁_Ioo.1, hu₁_eq⟩
    · have hu₀_nonneg : (0 : ℝ) ≤ ((k - m - 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
      exact ⟨lt_of_le_of_lt hu₀_nonneg hu₂_gt, hu₂_eq⟩

/-- Involution parity for the symmetric alternating system (`m = r`): whenever
`AltSolSet k m m lam` is finite (`m ≤ k`, `lam > 0`), its cardinality cannot equal `2`
(its cardinality is odd). -/
theorem ncard_altSolSet_symm_ne_two {k m : ℕ} {lam : ℝ}
    (hm : m ≤ k) (hlam : 0 < lam) (hfin : (AltSolSet k m m lam).Finite) :
    (AltSolSet k m m lam).ncard ≠ 2 := by
  classical
  let g : ℝ → ℝ := fun x ↦ if x ∈ Prod.fst '' AltSolSet k m m lam then
      symmReducedMap k m lam x else tiSol k lam
  have hpair_iff : ∀ x y : ℝ, AltSol k m m lam x y ↔
      0 < x ∧ y = symmReducedMap k m lam x ∧ symmReducedMap k m lam y = x := by
    intro x y
    constructor
    · intro hsol
      obtain ⟨hx_pos, hy_pos, hx_eq, hy_eq⟩ := (altSol_iff k m m lam x y).mp hsol
      have hax : 0 < 1 + lam * x := by nlinarith
      have hay : 0 < 1 + lam * y := by nlinarith
      have hy_mul : y * (1 + lam * y) ^ m = (1 + lam * x)⁻¹ ^ (k - m) := by
        calc y * (1 + lam * y) ^ m
            = ((1 + lam * y)⁻¹ ^ m * (1 + lam * x)⁻¹ ^ (k - m)) * (1 + lam * y) ^ m := by
              rw [← hy_eq]
          _ = ((1 + lam * y)⁻¹ ^ m * (1 + lam * y) ^ m) * (1 + lam * x)⁻¹ ^ (k - m) := by ring
          _ = (1 + lam * x)⁻¹ ^ (k - m) := by
              rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero m hay.ne'), one_mul]
      have hx_mul : x * (1 + lam * x) ^ m = (1 + lam * y)⁻¹ ^ (k - m) := by
        calc x * (1 + lam * x) ^ m
            = ((1 + lam * x)⁻¹ ^ m * (1 + lam * y)⁻¹ ^ (k - m)) * (1 + lam * x) ^ m := by
              rw [← hx_eq]
          _ = ((1 + lam * x)⁻¹ ^ m * (1 + lam * x) ^ m) * (1 + lam * y)⁻¹ ^ (k - m) := by ring
          _ = (1 + lam * y)⁻¹ ^ (k - m) := by
              rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero m hax.ne'), one_mul]
      have hy_map := symmReducedMap_unique hlam hx_pos.le hy_pos hy_mul
      have hx_map := symmReducedMap_unique hlam hy_pos.le hx_pos hx_mul
      exact ⟨hx_pos, hy_map, hy_map ▸ hx_map.symm⟩
    · rintro ⟨hx_pos, rfl, hgx⟩
      obtain ⟨hy_pos, hy_mul⟩ := symmReducedMap_spec (k := k) (m := m) hlam hx_pos.le
      obtain ⟨_, hx_mul⟩ := symmReducedMap_spec (k := k) (m := m) hlam hy_pos.le
      rw [hgx] at hx_mul
      have hax : 0 < 1 + lam * x := by nlinarith
      have hay : 0 < 1 + lam * symmReducedMap k m lam x := by nlinarith
      refine (altSol_iff k m m lam x (symmReducedMap k m lam x)).mpr ⟨hx_pos, hy_pos, ?_, ?_⟩
      · calc x = (x * (1 + lam * x) ^ m) * (1 + lam * x)⁻¹ ^ m := by
              rw [inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hax.ne'), mul_one]
          _ = (1 + lam * x)⁻¹ ^ m * (1 + lam * symmReducedMap k m lam x)⁻¹ ^ (k - m) := by
              rw [hx_mul, mul_comm]
      · calc symmReducedMap k m lam x
            = (symmReducedMap k m lam x * (1 + lam * symmReducedMap k m lam x) ^ m) *
                (1 + lam * symmReducedMap k m lam x)⁻¹ ^ m := by
              rw [inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hay.ne'), mul_one]
          _ = (1 + lam * symmReducedMap k m lam x)⁻¹ ^ m * (1 + lam * x)⁻¹ ^ (k - m) := by
              rw [hy_mul, mul_comm]
  have hti_mem : tiSol k lam ∈ Prod.fst '' AltSolSet k m m lam :=
    ⟨(tiSol k lam, tiSol k lam), (altSol_diag_iff_eq_tiSol hm hm hlam).mpr rfl, rfl⟩
  have hg_ti : g (tiSol k lam) = tiSol k lam := by
    simp only [g, hti_mem, ↓reduceIte, symmReducedMap_tiSol hm hlam]
  have hfix_comp : {x : ℝ | g (g x) = x} = Prod.fst '' AltSolSet k m m lam := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hgg
      by_cases hx : x ∈ Prod.fst '' AltSolSet k m m lam
      · exact hx
      · have hgx : g x = tiSol k lam := by simp only [g, hx, ↓reduceIte]
        rw [hgx, hg_ti] at hgg
        exact hgg ▸ hti_mem
    · rintro ⟨⟨x', y⟩, hsol, rfl⟩
      dsimp only at hsol ⊢
      have hx_mem : x' ∈ Prod.fst '' AltSolSet k m m lam := ⟨(x', y), hsol, rfl⟩
      have hy_mem : y ∈ Prod.fst '' AltSolSet k m m lam :=
        ⟨(y, x'), altSol_symm_of_eq hsol, rfl⟩
      obtain ⟨_, rfl, hgx⟩ := (hpair_iff x' y).mp hsol
      simp only [g, hx_mem, hy_mem, ↓reduceIte, hgx]
  have huniq_fix : ∃! x : ℝ, g x = x := by
    refine ⟨tiSol k lam, hg_ti, fun x hx ↦ ?_⟩
    by_cases hmem : x ∈ Prod.fst '' AltSolSet k m m lam
    · have hgx : symmReducedMap k m lam x = x := by simpa only [g, hmem, ↓reduceIte] using hx
      rcases hmem with ⟨⟨x', y⟩, hsol, rfl⟩
      dsimp only at hgx hsol ⊢
      obtain ⟨hx_pos, _, _⟩ := (hpair_iff x' y).mp hsol
      have hdiag : AltSol k m m lam x' x' := (hpair_iff x' x').mpr ⟨hx_pos, hgx.symm, hgx⟩
      exact (altSol_diag_iff_eq_tiSol hm hm hlam).mp hdiag
    · simpa only [g, hmem, ↓reduceIte] using hx.symm
  have hinj_fst : Set.InjOn Prod.fst (AltSolSet k m m lam) := by
    rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ (rfl : x₁ = x₂)
    obtain ⟨_, hy₁, _⟩ := (hpair_iff x₁ y₁).mp h₁
    obtain ⟨_, hy₂, _⟩ := (hpair_iff x₁ y₂).mp h₂
    exact Prod.ext rfl (hy₁.trans hy₂.symm)
  rw [← hinj_fst.ncard_image, ← hfix_comp]
  exact exists_eq_of_ncard_comp_self_eq_two (hfix_comp ▸ hfin.image Prod.fst) huniq_fix

/-- When `2 ≤ k`, `m + r = k - 2`, and `0 < lam < altCritLambda k m`, the alternating system has
the unique solution `(tiSol k lam, tiSol k lam)`. -/
theorem altSolSet_eq_singleton_of_lt_crit {k m r : ℕ} {lam : ℝ}
    (hk : 2 ≤ k) (hmr : m + r = k - 2) (hlam_pos : 0 < lam) (hlam : lam < altCritLambda k m) :
    AltSolSet k m r lam = {(tiSol k lam, tiSol k lam)} := by
  rw [altSolSet_eq_insert_image hk hmr hlam_pos]
  have hemp : altParamRootSet k m lam = ∅ := by
    ext u
    simp only [altParamRootSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hu0, _, hfn⟩
    have hge := (altCritLambda_le_altParamFn (by omega : m + 2 ≤ k) hu0).1
    linarith
  simp [hemp]

/-- When `2 ≤ k`, `m + r = k - 2`, and `0 < lam < altCritLambda k m`, there is a unique alternating
Splitting Gibbs Measure, coinciding with `tiGibbsMeasure k hlam_pos`. -/
theorem altMeasureSet_eq_singleton_of_lt_crit {k m r : ℕ} {lam : ℝ}
    (hk : 2 ≤ k) (hm : m ≤ k) (hr : r ≤ k) (hmr : m + r = k - 2)
    (hlam_pos : 0 < lam) (hlam : lam < altCritLambda k m) :
    AltMeasureSet k m r hm hr hlam_pos = {tiGibbsMeasure k hlam_pos} := by
  ext μ
  rw [mem_altMeasureSet, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, l, hsol, rfl⟩
    have hmem : (h, l) ∈ AltSolSet k m r lam := hsol
    rw [altSolSet_eq_singleton_of_lt_crit hk hmr hlam_pos hlam, Set.mem_singleton_iff,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact altMeasure_tiSol_eq_tiGibbsMeasure hlam_pos hm hr hsol
  · rintro rfl
    exact tiGibbsMeasure_mem_altMeasureSet hm hr hlam_pos

/-- When `2 ≤ k`, `m + r = k - 2`, `m = r`, and `lam = altCritLambda k m`, the alternating system
has the unique solution `(tiSol k lam, tiSol k lam)`. -/
theorem altSolSet_eq_singleton_of_eq_of_eq_crit {k m r : ℕ} {lam : ℝ}
    (hk : 2 ≤ k) (hmr : m + r = k - 2) (heq : m = r) (hlam : lam = altCritLambda k m) :
    AltSolSet k m r lam = {(tiSol k lam, tiSol k lam)} := by
  have hlam_pos : 0 < lam := hlam ▸ altCritLambda_pos k m
  rw [altSolSet_eq_insert_image hk hmr hlam_pos]
  have hu0_one : ((k - m - 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 := by
    have hsub : k - m - 1 = m + 1 := by omega
    rw [hsub, div_self (by positivity)]
  have hemp : altParamRootSet k m lam = ∅ := by
    ext u
    simp only [altParamRootSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hu0, hu1, hfn⟩
    rw [hlam, (altCritLambda_le_altParamFn (by omega : m + 2 ≤ k) hu0).2, hu0_one] at hfn
    exact hu1 hfn
  simp [hemp]

/-- When `2 ≤ k`, `m + r = k - 2`, `m = r`, and `lam = altCritLambda k m`, there is a unique
alternating Splitting Gibbs Measure, coinciding with `tiGibbsMeasure k hlam_pos`. -/
theorem altMeasureSet_eq_singleton_of_eq_of_eq_crit {k m r : ℕ} {lam : ℝ}
    (hk : 2 ≤ k) (hm : m ≤ k) (hr : r ≤ k) (hmr : m + r = k - 2) (heq : m = r)
    (hlam_pos : 0 < lam) (hlam : lam = altCritLambda k m) :
    AltMeasureSet k m r hm hr hlam_pos = {tiGibbsMeasure k hlam_pos} := by
  ext μ
  rw [mem_altMeasureSet, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, l, hsol, rfl⟩
    have hmem : (h, l) ∈ AltSolSet k m r lam := hsol
    rw [altSolSet_eq_singleton_of_eq_of_eq_crit hk hmr heq hlam, Set.mem_singleton_iff,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact altMeasure_tiSol_eq_tiGibbsMeasure hlam_pos hm hr hsol
  · rintro rfl
    exact tiGibbsMeasure_mem_altMeasureSet hm hr hlam_pos

/-- When `2 ≤ k`, `m + r = k - 2`, `m ≠ r`, and `lam = altCritLambda k m`, `AltSolSet k m r lam`
has cardinality `2` (the diagonal TI solution and one non-diagonal solution). -/
theorem altSolSet_ncard_eq_two_of_ne_of_eq_crit {k m r : ℕ} {lam : ℝ}
    (hk : 2 ≤ k) (hmr : m + r = k - 2) (hne : m ≠ r) (hlam : lam = altCritLambda k m) :
    (AltSolSet k m r lam).ncard = 2 := by
  have hlam_pos : 0 < lam := hlam ▸ altCritLambda_pos k m
  set u₀ : ℝ := ((k - m - 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
  have hu₀_pos : 0 < u₀ := by
    dsimp [u₀]
    have hb : (0 : ℝ) < ((k - m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - m - 1 by omega)
    positivity
  have hu₀_ne : u₀ ≠ 1 := by
    intro hu1
    dsimp [u₀] at hu1
    rw [div_eq_iff (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0), one_mul,
      show k - m - 1 = r + 1 by omega] at hu1
    have hrm : r + 1 = m + 1 := by exact_mod_cast hu1
    omega
  have hroot_eq : altParamRootSet k m lam = {u₀} := by
    ext u
    simp only [altParamRootSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hu0, _, hfn⟩
      rwa [hlam, (altCritLambda_le_altParamFn (by omega : m + 2 ≤ k) hu0).2] at hfn
    · rintro rfl
      exact ⟨hu₀_pos, hu₀_ne, hlam ▸ altParamFn_crit (by omega : m < k)⟩
  rw [ncard_altSolSet_eq_succ hk hmr hlam_pos (hroot_eq ▸ Set.finite_singleton u₀), hroot_eq,
    Set.ncard_singleton]

/-- When `2 ≤ k`, `m + r = k - 2`, `m ≠ r`, and `lam = altCritLambda k m`, `AltMeasureSet` has
cardinality `2` (the TIGM `μ₀` and one non-TI alternating Splitting Gibbs Measure). -/
theorem altMeasureSet_ncard_eq_two_of_ne_of_eq_crit {k m r : ℕ} {lam : ℝ}
    (hk : 2 ≤ k) (hm : m ≤ k) (hr : r ≤ k) (hmr : m + r = k - 2) (hne : m ≠ r)
    (hlam_pos : 0 < lam) (hlam : lam = altCritLambda k m) :
    (AltMeasureSet k m r hm hr hlam_pos).ncard = 2 := by
  rw [altMeasure_ncard_eq (by omega : m < k) hr hlam_pos]
  exact altSolSet_ncard_eq_two_of_ne_of_eq_crit hk hmr hne hlam

/-- When `2 ≤ k`, `m + r = k - 2`, `m ≠ r`, and `lam = 2 ^ k` (which satisfies
`altCritLambda k m < lam`), `AltSolSet k m r lam` has cardinality `2`, because the `u = 1` root
collapses onto the diagonal TI solution. -/
theorem altSolSet_ncard_eq_two_of_ne_of_eq_two_pow {k m r : ℕ} {lam : ℝ}
    (hk : 2 ≤ k) (hmr : m + r = k - 2) (hne : m ≠ r) (hlam : lam = (2 : ℝ) ^ k) :
    (AltSolSet k m r lam).ncard = 2 := by
  have hcrit_lt : altCritLambda k m < lam :=
    hlam ▸ (altCritLambda_lt_two_pow_iff hk hmr).mpr hne
  have hlam_pos : 0 < lam := lt_trans (altCritLambda_pos k m) hcrit_lt
  obtain ⟨u₁, u₂, hu_ne, hroots⟩ :=
    pos_altParamFn_roots_of_gt_crit (by omega : m + 2 ≤ k) hcrit_lt
  have hroot_sdiff : altParamRootSet k m lam = {u₁, u₂} \ {1} := by
    ext u
    simp only [altParamRootSet, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, ← hroots]
    tauto
  have h1_mem : (1 : ℝ) ∈ ({u₁, u₂} : Set ℝ) := by
    rw [← hroots]
    exact ⟨zero_lt_one, (altParamFn_one k m).trans hlam.symm⟩
  have hfin_pair : ({u₁, u₂} : Set ℝ).Finite := (Set.finite_singleton u₂).insert u₁
  have hfin_root : (altParamRootSet k m lam).Finite := hroot_sdiff ▸ hfin_pair.sdiff
  have hncard_sdiff : (altParamRootSet k m lam).ncard + 1 = 2 := by
    rw [hroot_sdiff, Set.ncard_sdiff_singleton_add_one h1_mem hfin_pair, Set.ncard_pair hu_ne]
  rw [ncard_altSolSet_eq_succ hk hmr hlam_pos hfin_root, hncard_sdiff]

/-- When `2 ≤ k`, `m + r = k - 2`, `m ≠ r`, and `lam = 2 ^ k` (`> altCritLambda k m`),
`AltMeasureSet` has cardinality `2`. -/
theorem altMeasureSet_ncard_eq_two_of_ne_of_eq_two_pow {k m r : ℕ} {lam : ℝ}
    (hk : 2 ≤ k) (hm : m ≤ k) (hr : r ≤ k) (hmr : m + r = k - 2) (hne : m ≠ r)
    (hlam_pos : 0 < lam) (hlam : lam = (2 : ℝ) ^ k) :
    (AltMeasureSet k m r hm hr hlam_pos).ncard = 2 := by
  rw [altMeasure_ncard_eq (by omega : m < k) hr hlam_pos]
  exact altSolSet_ncard_eq_two_of_ne_of_eq_two_pow hk hmr hne hlam

/-- When `2 ≤ k`, `m + r = k - 2`, `altCritLambda k m < lam`, and `lam ≠ 2 ^ k`,
`AltSolSet k m r lam` has cardinality `3` (the diagonal TI solution and two distinct non-diagonal
solutions). -/
theorem altSolSet_ncard_eq_three_of_gt_crit_ne_two_pow {k m r : ℕ} {lam : ℝ}
    (hk : 2 ≤ k) (hmr : m + r = k - 2) (hlam : altCritLambda k m < lam)
    (hne : lam ≠ (2 : ℝ) ^ k) :
    (AltSolSet k m r lam).ncard = 3 := by
  have hlam_pos : 0 < lam := lt_trans (altCritLambda_pos k m) hlam
  obtain ⟨u₁, u₂, hu_ne, hroots⟩ :=
    pos_altParamFn_roots_of_gt_crit (by omega : m + 2 ≤ k) hlam
  have hroot_eq : altParamRootSet k m lam = {u₁, u₂} := by
    ext u
    simp only [altParamRootSet, Set.mem_ofPred_eq, ← hroots]
    refine ⟨fun ⟨hu0, _, hfn⟩ ↦ ⟨hu0, hfn⟩, fun ⟨hu0, hfn⟩ ↦ ⟨hu0, ?_, hfn⟩⟩
    rintro rfl
    exact hne (hfn.symm.trans (altParamFn_one k m))
  have hfin_root : (altParamRootSet k m lam).Finite :=
    hroot_eq ▸ (Set.finite_singleton u₂).insert u₁
  rw [ncard_altSolSet_eq_succ hk hmr hlam_pos hfin_root, hroot_eq, Set.ncard_pair hu_ne]

/-- When `2 ≤ k`, `m + r = k - 2`, `altCritLambda k m < lam`, and `lam ≠ 2 ^ k`, `AltMeasureSet`
has cardinality `3` (the TIGM `μ₀` and two distinct non-TI alternating Splitting Gibbs Measures).
-/
theorem altMeasureSet_ncard_eq_three_of_gt_crit_ne_two_pow {k m r : ℕ} {lam : ℝ}
    (hk : 2 ≤ k) (hm : m ≤ k) (hr : r ≤ k) (hmr : m + r = k - 2) (hlam_pos : 0 < lam)
    (hlam : altCritLambda k m < lam) (hne : lam ≠ (2 : ℝ) ^ k) :
    (AltMeasureSet k m r hm hr hlam_pos).ncard = 3 := by
  rw [altMeasure_ncard_eq (by omega : m < k) hr hlam_pos]
  exact altSolSet_ncard_eq_three_of_gt_crit_ne_two_pow hk hmr hlam hne

/-- When `2 ≤ k`, `m + r = k - 2`, `m = r`, and `altCritLambda k m < lam` (here
`altCritLambda k m = 2 ^ k`), `AltMeasureSet` has cardinality `3` for all
`lam > altCritLambda k m`. -/
theorem altMeasureSet_ncard_eq_three_of_eq_of_gt_crit {k m r : ℕ} {lam : ℝ}
    (hk : 2 ≤ k) (hm : m ≤ k) (hr : r ≤ k) (hmr : m + r = k - 2) (heq : m = r)
    (hlam_pos : 0 < lam) (hlam : altCritLambda k m < lam) :
    (AltMeasureSet k m r hm hr hlam_pos).ncard = 3 := by
  have hcrit_eq : altCritLambda k m = (2 : ℝ) ^ k :=
    (altCritLambda_eq_two_pow_iff hk hmr).mpr heq
  exact altMeasureSet_ncard_eq_three_of_gt_crit_ne_two_pow hk hm hr hmr hlam_pos hlam
    (hcrit_eq ▸ hlam).ne'

end Papers.arxiv_2306_03429
