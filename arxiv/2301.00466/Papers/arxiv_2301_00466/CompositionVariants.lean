module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhiyong Sun, "A gathering of Barbalat's lemmas and their (unsung) cousins", arXiv:2301.00466
   (v1), https://arxiv.org/abs/2301.00466v1. Original paper copyright (c) 2023 Zhiyong Sun,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2301_00466.HalfLineLp

import PaperLib.Analysis.ODE.BarbalatSplit
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Barbalat-Like Lemmas Under Nonlinear Function Compositions

This module formalizes Section 5 of Zhiyong Sun, *A gathering of Barbalat's lemmas and their
(unsung) cousins* (`arXiv:2301.00466v1`):

1. **Comparison and positive-definite predicates**: `IsHalfLineComparison`,
   `IsPositiveDefiniteOn`, and `IsPositiveDefinite` with power-composition APIs (`s ↦ s ^ p`,
   `z ↦ ‖z‖ ^ p`).
2. **Comparison-composition convergence (Lemma 8 / Teel 1999 & Remark 4, Bullet 1)**: uniform
   continuity on `[0, ∞)` with `α (f t) ∈ L^1` (or `α ‖f t‖ ∈ L^1`, `α |f t| ∈ L^1`) implies
   `f t → 0`.
3. **Positive-definite composition convergence on bounded trajectories (Lemma 9 / Hou et al.
   2010)**: uniform continuity and boundedness in `{z | ‖z‖ ≤ r}` (or `f ∈ L^∞_n` with globally
   continuous positive-definite `M`) with `M (f t) ∈ L^1` implies `f t → 0`.
4. **$L^p$ relaxations (Remark 4, Bullet 2)**: relaxing `L^1` composition integrability to
   `L^p([0, ∞))` for all `0 < p < ∞`.

## Main declarations

* `Papers.arxiv_2301_00466.IsHalfLineComparison`,
  `Papers.arxiv_2301_00466.IsPositiveDefiniteOn`,
  `Papers.arxiv_2301_00466.IsPositiveDefinite` and their `_def`, `_iff`, and `.rpow` APIs.
* `Papers.arxiv_2301_00466.tendsto_zero_of_continuousOn_monotoneOn_comp_integrableOn_real`,
  `Papers.arxiv_2301_00466.tendsto_zero_of_isHalfLineComparison_comp_integrableOn_real`,
  `Papers.arxiv_2301_00466.tendsto_zero_of_isHalfLineComparison_norm_comp_integrableOn`,
  `tendsto_zero_of_isHalfLineComparison_norm_comp_integrableOn_euclidean`,
  `Papers.arxiv_2301_00466.tendsto_zero_of_isHalfLineComparison_abs_comp_integrableOn_real`.
* `Papers.arxiv_2301_00466.tendsto_zero_of_isPositiveDefiniteOn_closedBall_comp_integrableOn`,
  `Papers.arxiv_2301_00466.tendsto_zero_of_posDef_closedBall_comp_integrableOn_euclidean`,
  `Papers.arxiv_2301_00466.tendsto_zero_of_isPositiveDefiniteOn_closedBall_supNorm_euclidean`,
  `Papers.arxiv_2301_00466.tendsto_zero_of_isPositiveDefinite_of_isBoundedOnHalfLine_euclidean`,
  `tendsto_zero_of_isPositiveDefinite_of_memLp_top_comp_integrableOn_euclidean`.
* `Papers.arxiv_2301_00466.tendsto_zero_of_isHalfLineComparison_norm_comp_memLp`,
  `Papers.arxiv_2301_00466.tendsto_zero_of_isHalfLineComparison_comp_memLp_real`,
  `Papers.arxiv_2301_00466.tendsto_zero_of_isPositiveDefiniteOn_closedBall_comp_memLp`,
  `Papers.arxiv_2301_00466.tendsto_zero_of_isPositiveDefiniteOn_closedBall_comp_memLp_euclidean`,
  `tendsto_zero_of_isPositiveDefinite_of_isBoundedOnHalfLine_comp_memLp_euclidean`.

## Source correspondence

* `arXiv:2301.00466v1`, Section 5, Lemma 8 (, lines 203–205), Lemma 9 (lines
  208–210), and Remark 4, Bullets 1–2 (lines 214–215).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_00466

open Filter MeasureTheory Set Topology ODE
open scoped ENNReal

/-! ### Half-line comparison functions and positive-definite functions -/

section ComparisonAndPositiveDefinite

/-- A half-line comparison function on `[0, ∞)`: a function `α : ℝ → ℝ` that is continuous on
`[0, ∞)`, nonnegative on `[0, ∞)`, equal to `0` on `[0, ∞)` if and only if its argument is `0`,
and nondecreasing (`MonotoneOn`) on `[0, ∞)`. -/
def IsHalfLineComparison (α : ℝ → ℝ) : Prop :=
  ContinuousOn α (Set.Ici 0) ∧ (∀ s ≥ 0, 0 ≤ α s) ∧ (∀ s ≥ 0, α s = 0 ↔ s = 0) ∧
    MonotoneOn α (Set.Ici 0)

/-- Definitional unfolding of `IsHalfLineComparison`. -/
theorem isHalfLineComparison_def (α : ℝ → ℝ) :
    IsHalfLineComparison α = (ContinuousOn α (Set.Ici 0) ∧ (∀ s ≥ 0, 0 ≤ α s) ∧
      (∀ s ≥ 0, α s = 0 ↔ s = 0) ∧ MonotoneOn α (Set.Ici 0)) := by
  rfl

@[grind =]
theorem isHalfLineComparison_iff {α : ℝ → ℝ} :
    IsHalfLineComparison α ↔ ContinuousOn α (Set.Ici 0) ∧ (∀ s ≥ 0, 0 ≤ α s) ∧
      (∀ s ≥ 0, α s = 0 ↔ s = 0) ∧ MonotoneOn α (Set.Ici 0) := by
  rfl

namespace IsHalfLineComparison

/-- A half-line comparison function is continuous on `[0, ∞)`. -/
theorem continuousOn {α : ℝ → ℝ} (hα : IsHalfLineComparison α) :
    ContinuousOn α (Set.Ici 0) := by
  exact hα.1

/-- A half-line comparison function takes nonnegative values on `[0, ∞)`. -/
theorem nonneg {α : ℝ → ℝ} (hα : IsHalfLineComparison α) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ α s := by
  exact hα.2.1 s hs

/-- On `[0, ∞)`, a half-line comparison function vanishes if and only if its argument is `0`. -/
theorem zero_iff {α : ℝ → ℝ} (hα : IsHalfLineComparison α) {s : ℝ} (hs : 0 ≤ s) :
    α s = 0 ↔ s = 0 := by
  exact hα.2.2.1 s hs

/-- Any half-line comparison function maps `0` to `0`. -/
theorem apply_zero {α : ℝ → ℝ} (hα : IsHalfLineComparison α) : α 0 = 0 :=
  (hα.zero_iff le_rfl).mpr rfl

/-- A half-line comparison function is strictly positive at every strictly positive argument. -/
theorem pos_of_pos {α : ℝ → ℝ} (hα : IsHalfLineComparison α) {s : ℝ} (hs : 0 < s) :
    0 < α s :=
  lt_of_le_of_ne (hα.nonneg hs.le) (Ne.symm ((hα.zero_iff hs.le).not.mpr hs.ne'))

/-- A half-line comparison function is monotone nondecreasing on `[0, ∞)`. -/
theorem monotoneOn {α : ℝ → ℝ} (hα : IsHalfLineComparison α) :
    MonotoneOn α (Set.Ici 0) := by
  exact hα.2.2.2

/-- Raising a half-line comparison function to any positive real power `p > 0` yields a half-line
comparison function. -/
theorem rpow {α : ℝ → ℝ} {p : ℝ} (hp : 0 < p) (hα : IsHalfLineComparison α) :
    IsHalfLineComparison (fun s ↦ α s ^ p) := by
  refine ⟨hα.continuousOn.rpow_const fun _ _ ↦ Or.inr hp.le,
    fun s hs ↦ Real.rpow_nonneg (hα.nonneg hs) p, fun s hs ↦ ?_,
    fun _ hx _ hy hxy ↦ Real.rpow_le_rpow (hα.nonneg hx) (hα.monotoneOn hx hy hxy) hp.le⟩
  refine ⟨fun h0 ↦ ?_, fun hs0 ↦ by simp [hs0, hα.apply_zero, Real.zero_rpow hp.ne']⟩
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rfl
  · exact absurd h0 (Real.rpow_pos_of_pos (hα.pos_of_pos hs_pos) p).ne'

end IsHalfLineComparison

/-- The identity function on `ℝ` is a half-line comparison function on `[0, ∞)`. -/
theorem isHalfLineComparison_id : IsHalfLineComparison id := by
  exact ⟨continuousOn_id, fun _ hs ↦ hs, fun _ _ ↦ Iff.rfl, monotoneOn_id⟩

/-- For every `p > 0`, `s ↦ s ^ p` is a half-line comparison function on `[0, ∞)`. -/
theorem isHalfLineComparison_rpow {p : ℝ} (hp : 0 < p) :
    IsHalfLineComparison (fun s ↦ s ^ p) :=
  isHalfLineComparison_id.rpow hp

/-- A real-valued function `M : E → ℝ` on a pointed type `E` is positive definite on `s ⊆ E` if
`M 0 = 0` and `0 < M z` for every nonzero `z ∈ s`. -/
def IsPositiveDefiniteOn {E : Type*} [Zero E] (M : E → ℝ) (s : Set E) : Prop :=
  M 0 = 0 ∧ ∀ z ∈ s, z ≠ 0 → 0 < M z

/-- Definitional unfolding of `IsPositiveDefiniteOn`. -/
theorem isPositiveDefiniteOn_def {E : Type*} [Zero E] (M : E → ℝ) (s : Set E) :
    IsPositiveDefiniteOn M s = (M 0 = 0 ∧ ∀ z ∈ s, z ≠ 0 → 0 < M z) := by
  rfl

@[grind =]
theorem isPositiveDefiniteOn_iff {E : Type*} [Zero E] {M : E → ℝ} {s : Set E} :
    IsPositiveDefiniteOn M s ↔ M 0 = 0 ∧ ∀ z ∈ s, z ≠ 0 → 0 < M z := by
  rfl

/-- A real-valued function `M : E → ℝ` on a pointed type `E` is globally positive definite if
`M 0 = 0` and `0 < M z` for every `z ≠ 0`. -/
def IsPositiveDefinite {E : Type*} [Zero E] (M : E → ℝ) : Prop :=
  M 0 = 0 ∧ ∀ z ≠ 0, 0 < M z

/-- Definitional unfolding of `IsPositiveDefinite`. -/
theorem isPositiveDefinite_def {E : Type*} [Zero E] (M : E → ℝ) :
    IsPositiveDefinite M = (M 0 = 0 ∧ ∀ z ≠ 0, 0 < M z) := by
  rfl

@[grind =]
theorem isPositiveDefinite_iff {E : Type*} [Zero E] {M : E → ℝ} :
    IsPositiveDefinite M ↔ M 0 = 0 ∧ ∀ z ≠ 0, 0 < M z := by
  rfl

@[simp]
theorem isPositiveDefiniteOn_univ_iff {E : Type*} [Zero E] {M : E → ℝ} :
    IsPositiveDefiniteOn M Set.univ ↔ IsPositiveDefinite M := by
  simp only [isPositiveDefiniteOn_def, isPositiveDefinite_def, mem_univ, forall_true_left]

namespace IsPositiveDefiniteOn

/-- A function positive definite on `s` vanishes at `0`. -/
theorem apply_zero {E : Type*} [Zero E] {M : E → ℝ} {s : Set E}
    (hM : IsPositiveDefiniteOn M s) : M 0 = 0 := by
  exact hM.1

/-- A function positive definite on `s` is strictly positive on nonzero elements of `s`. -/
theorem pos_of_ne_zero {E : Type*} [Zero E] {M : E → ℝ} {s : Set E}
    (hM : IsPositiveDefiniteOn M s) {z : E} (hz : z ∈ s) (hne : z ≠ 0) :
    0 < M z := by
  exact hM.2 z hz hne

/-- Monotonicity of `IsPositiveDefiniteOn` with respect to subset inclusion. -/
theorem mono {E : Type*} [Zero E] {M : E → ℝ} {s t : Set E}
    (hst : s ⊆ t) (hM : IsPositiveDefiniteOn M t) : IsPositiveDefiniteOn M s := by
  exact ⟨hM.1, fun z hz hne ↦ hM.2 z (hst hz) hne⟩

/-- A function positive definite on `s` is nonnegative at every point of `s`. -/
theorem nonneg {E : Type*} [Zero E] {M : E → ℝ} {s : Set E}
    (hM : IsPositiveDefiniteOn M s) {z : E} (hz : z ∈ s) : 0 ≤ M z := by
  rcases eq_or_ne z 0 with rfl | hne
  · exact hM.apply_zero.ge
  · exact (hM.pos_of_ne_zero hz hne).le

/-- Raising a function positive definite on `s` to any positive real power `p > 0` yields a
function positive definite on `s`. -/
theorem rpow {E : Type*} [Zero E] {M : E → ℝ} {s : Set E} {p : ℝ}
    (hp : 0 < p) (hM : IsPositiveDefiniteOn M s) :
    IsPositiveDefiniteOn (fun z ↦ M z ^ p) s := by
  exact ⟨by simp [hM.1, Real.zero_rpow hp.ne'],
    fun z hz hne ↦ Real.rpow_pos_of_pos (hM.2 z hz hne) p⟩

end IsPositiveDefiniteOn

namespace IsPositiveDefinite

/-- A globally positive-definite function vanishes at `0`. -/
theorem apply_zero {E : Type*} [Zero E] {M : E → ℝ} (hM : IsPositiveDefinite M) : M 0 = 0 := by
  exact hM.1

/-- A globally positive-definite function is strictly positive at every nonzero point. -/
theorem pos_of_ne_zero {E : Type*} [Zero E] {M : E → ℝ} (hM : IsPositiveDefinite M)
    {z : E} (hne : z ≠ 0) : 0 < M z := by
  exact hM.2 z hne

/-- Any globally positive-definite function is positive definite on every subset `s ⊆ E`. -/
theorem isPositiveDefiniteOn {E : Type*} [Zero E] {M : E → ℝ} (hM : IsPositiveDefinite M)
    (s : Set E) : IsPositiveDefiniteOn M s := by
  exact ⟨hM.1, fun z _ hne ↦ hM.2 z hne⟩

/-- Any globally positive-definite function is everywhere nonnegative. -/
theorem nonneg {E : Type*} [Zero E] {M : E → ℝ} (hM : IsPositiveDefinite M) (z : E) : 0 ≤ M z :=
  (hM.isPositiveDefiniteOn Set.univ).nonneg (mem_univ z)

/-- Raising a globally positive-definite function to any positive real power `p > 0` yields a
globally positive-definite function. -/
theorem rpow {E : Type*} [Zero E] {M : E → ℝ} {p : ℝ}
    (hp : 0 < p) (hM : IsPositiveDefinite M) : IsPositiveDefinite (fun z ↦ M z ^ p) :=
  isPositiveDefiniteOn_univ_iff.mp ((hM.isPositiveDefiniteOn Set.univ).rpow hp)

end IsPositiveDefinite

/-- On any normed group `E`, `z ↦ ‖z‖ ^ p` is globally positive definite for every `p > 0`. -/
theorem isPositiveDefinite_norm_rpow {E : Type*} [NormedAddCommGroup E] {p : ℝ} (hp : 0 < p) :
    IsPositiveDefinite (fun z : E ↦ ‖z‖ ^ p) := by
  exact ⟨by simp [Real.zero_rpow hp.ne'], fun _ hne ↦ Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) p⟩

end ComparisonAndPositiveDefinite

/-! ### Comparison-composition Barbalat theorems (Teel 1999) and vector extensions -/

section ComparisonComposition

/-- **Comparison-composition Barbalat theorem** (scalar unpacked-binders form): if `α : ℝ → ℝ` is
continuous, nonnegative, zero only at `0`, and nondecreasing on `[0, ∞)`, and `f : ℝ → ℝ` is
nonnegative and uniformly continuous on `[0, ∞)` with `t ↦ α (f t)` integrable on `[0, ∞)`, then
`f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_continuousOn_monotoneOn_comp_integrableOn_real {α f : ℝ → ℝ}
    (hα_cont : ContinuousOn α (Set.Ici 0)) (hα_nonneg : ∀ s ≥ 0, 0 ≤ α s)
    (hα_zero : ∀ s ≥ 0, α s = 0 ↔ s = 0) (hα_mono : MonotoneOn α (Set.Ici 0))
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t) (hf_uc : UniformContinuousOn f (Set.Ici 0))
    (h_int : IntegrableOn (fun t ↦ α (f t)) (Set.Ici 0) volume) :
    Tendsto f atTop (𝓝 0) := by
  let w : ℝ → ℝ := fun t ↦ min (f t) 1
  let g : ℝ → ℝ := fun t ↦ α (w t)
  have hw_uc : UniformContinuousOn w (Set.Ici 0) :=
    (LipschitzWith.id.min (LipschitzWith.const (1 : ℝ))).uniformContinuous.comp_uniformContinuousOn
      hf_uc
  have hw_maps : Set.MapsTo w (Set.Ici 0) (Set.Icc 0 1) :=
    fun t ht ↦ ⟨le_min (hf_nonneg t ht) zero_le_one, min_le_right _ _⟩
  have hα_uc : UniformContinuousOn α (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hα_cont.mono Icc_subset_Ici_self)
  have hg_uc : UniformContinuousOn g (Set.Ici 0) := hα_uc.comp hw_uc hw_maps
  have hg_int : IntegrableOn g (Set.Ici 0) volume := by
    refine Integrable.mono' h_int (hg_uc.continuousOn.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have hw0 : 0 ≤ w t := le_min (hf_nonneg t ht) zero_le_one
    rw [Real.norm_of_nonneg (hα_nonneg (w t) hw0)]
    exact hα_mono hw0 (hf_nonneg t ht) (min_le_left _ _)
  have hg_lim : Tendsto g atTop (𝓝 0) :=
    tendsto_zero_of_integrableOn_of_uniformContinuousOn hg_int hg_uc
  rw [Metric.tendsto_atTop]
  intro ε hε
  let r : ℝ := min (ε / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hε) (by norm_num)
  have hαr_pos : 0 < α r :=
    lt_of_le_of_ne (hα_nonneg r hr_pos.le) (Ne.symm ((hα_zero r hr_pos.le).not.mpr hr_pos.ne'))
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hg_lim (α r) hαr_pos
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left T 0).trans ht
  have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
  have hw0 : 0 ≤ w t := le_min (hf_nonneg t ht0) zero_le_one
  have hg_lt : g t < α r := by
    have h1 := hT t htT
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hα_nonneg (w t) hw0)] at h1
  have hw_lt : w t < r := by
    by_contra hge
    exact hg_lt.not_ge (hα_mono hr_pos.le hw0 (not_lt.mp hge))
  have hw_lt_one : w t < 1 := hw_lt.trans_le ((min_le_right _ _).trans (by norm_num))
  have hw_eq : w t = f t := min_eq_left_of_lt (by
    by_contra hge
    have h1 : w t = 1 := min_eq_right (not_lt.mp hge)
    linarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nonneg t ht0), ← hw_eq]
  exact hw_lt.trans_le ((min_le_left _ _).trans (half_le_self hε.le))

/-- **Comparison-composition Barbalat theorem** (`IsHalfLineComparison` form): if `α` is a half-line
comparison function and `f : ℝ → ℝ` is nonnegative and uniformly continuous on `[0, ∞)` with
`t ↦ α (f t)` integrable on `[0, ∞)`, then `f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_isHalfLineComparison_comp_integrableOn_real {α f : ℝ → ℝ}
    (hα : IsHalfLineComparison α) (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t)
    (hf_uc : UniformContinuousOn f (Set.Ici 0))
    (h_int : IntegrableOn (fun t ↦ α (f t)) (Set.Ici 0) volume) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_of_continuousOn_monotoneOn_comp_integrableOn_real hα.continuousOn
    (fun _ hs ↦ hα.nonneg hs) (fun _ hs ↦ hα.zero_iff hs) hα.monotoneOn hf_nonneg hf_uc h_int

/-- **Normed-space comparison-composition Barbalat theorem**: if `α` is a half-line comparison
function and `f : ℝ → E` into a normed group is uniformly continuous on `[0, ∞)` with
`t ↦ α ‖f t‖` integrable on `[0, ∞)`, then `f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_isHalfLineComparison_norm_comp_integrableOn {E : Type*}
    [NormedAddCommGroup E] {α : ℝ → ℝ} {f : ℝ → E}
    (hα : IsHalfLineComparison α) (hf_uc : UniformContinuousOn f (Set.Ici 0))
    (h_int : IntegrableOn (fun t ↦ α ‖f t‖) (Set.Ici 0) volume) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_zero_of_isHalfLineComparison_comp_integrableOn_real hα
      (fun t _ ↦ norm_nonneg (f t)) (uniformContinuous_norm.comp_uniformContinuousOn hf_uc) h_int)

/-- **Euclidean vector comparison-composition Barbalat theorem**: if `α` is a half-line comparison
function and `f : ℝ → EuclideanSpace ℝ (Fin n)` is uniformly continuous on `[0, ∞)` with
`t ↦ α ‖f t‖` integrable on `[0, ∞)`, then `f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_isHalfLineComparison_norm_comp_integrableOn_euclidean {n : ℕ}
    {α : ℝ → ℝ} {f : ℝ → EuclideanSpace ℝ (Fin n)}
    (hα : IsHalfLineComparison α) (hf_uc : UniformContinuousOn f (Set.Ici 0))
    (h_int : IntegrableOn (fun t ↦ α ‖f t‖) (Set.Ici 0) volume) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_of_isHalfLineComparison_norm_comp_integrableOn hα hf_uc h_int

/-- **Signed scalar comparison-composition Barbalat theorem**: if `α` is a half-line comparison
function and `f : ℝ → ℝ` is uniformly continuous on `[0, ∞)` with `t ↦ α |f t|` integrable on
`[0, ∞)`, then `f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_isHalfLineComparison_abs_comp_integrableOn_real {α f : ℝ → ℝ}
    (hα : IsHalfLineComparison α) (hf_uc : UniformContinuousOn f (Set.Ici 0))
    (h_int : IntegrableOn (fun t ↦ α |f t|) (Set.Ici 0) volume) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_of_isHalfLineComparison_norm_comp_integrableOn hα hf_uc
    (by simpa only [Real.norm_eq_abs] using h_int)

end ComparisonComposition

/-! ### Positive-definite composition Barbalat theorems on bounded trajectories (Hou et al. 2010) -/

section PositiveDefiniteComposition

private lemma tendsto_zero_of_posDef_closedBall_comp_integrableOn_aux
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {f : ℝ → E} {M : E → ℝ} {r : ℝ}
    (hM_cont : ContinuousOn M (Metric.closedBall 0 r)) (hM0 : M 0 = 0)
    (hM_pos : ∀ z ∈ Metric.closedBall 0 r, z ≠ 0 → 0 < M z)
    (hf_uc : UniformContinuousOn f (Set.Ici 0))
    (hf_ball : ∀ t ≥ 0, f t ∈ Metric.closedBall 0 r)
    (h_int : IntegrableOn (fun t ↦ M (f t)) (Set.Ici 0) volume) :
    Tendsto f atTop (𝓝 0) := by
  have hM_nonneg : ∀ t ≥ 0, 0 ≤ M (f t) := fun t ht ↦ by
    rcases eq_or_ne (f t) 0 with h0 | hne
    · simp [h0, hM0]
    · exact (hM_pos (f t) (hf_ball t ht) hne).le
  have htail : Tendsto (fun n : ℕ ↦ ∫ x in Set.Ici (n : ℝ), M (f x)) atTop (𝓝 0) := by
    have hL : Tendsto (fun n : ℕ ↦ ∫ x in Set.Ici (n : ℝ), M (f x)) atTop
        (𝓝 (∫ x in ⋂ n : ℕ, Set.Ici (n : ℝ), M (f x))) :=
      tendsto_setIntegral_of_antitone (fun _ ↦ measurableSet_Ici)
        (fun _ _ hmn ↦ Ici_subset_Ici.mpr (Nat.cast_le.mpr hmn)) ⟨0, by simpa using h_int⟩
    have hinter : (⋂ n : ℕ, Set.Ici (n : ℝ)) = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_gt x
      have hx' : (n : ℝ) ≤ x := mem_iInter.mp hx n
      linarith
    simpa [hinter] using hL
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K : Set E := Metric.closedBall 0 r ∩ {z : E | ε / 2 ≤ ‖z‖}
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : E) r).inter_right (isClosed_le continuous_const continuous_norm)
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨0, fun t ht ↦ ?_⟩
    have hnotMem : f t ∉ K := by simp [hK_empty]
    have hlt : ‖f t‖ < ε / 2 := not_le.mp fun hge ↦ hnotMem ⟨hf_ball t ht, hge⟩
    exact dist_zero_right (f t) ▸ hlt.trans (half_lt_self hε)
  · obtain ⟨z₀, hz₀K, hz₀_min⟩ :=
      hK_comp.exists_isMinOn hK_ne (hM_cont.mono inter_subset_left)
    have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
      have h1 : ε / 2 ≤ ‖(0 : E)‖ := h0 ▸ hz₀K.2
      rw [norm_zero] at h1; linarith
    have hc_pos : 0 < M z₀ := hM_pos z₀ hz₀K.1 hz₀_ne
    obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp hf_uc (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := (tendsto_order.1 htail).2 (M z₀ * δ / 4) (by positivity) |>.exists
    refine ⟨(N : ℝ), fun t ht ↦ ?_⟩
    by_contra hnot
    have hge : ε ≤ ‖f t‖ := not_lt.mp (by simpa [dist_zero_right] using hnot)
    have ht0 : 0 ≤ t := (Nat.cast_nonneg N).trans ht
    have hsub_N : Set.Icc t (t + δ / 2) ⊆ Set.Ici (N : ℝ) := fun s hs ↦ ht.trans hs.1
    have hsub_0 : Set.Icc t (t + δ / 2) ⊆ Set.Ici (0 : ℝ) := fun s hs ↦ ht0.trans hs.1
    have hlb : ∀ s ∈ Set.Icc t (t + δ / 2), M z₀ ≤ M (f s) := fun s hs ↦ by
      have hdist : dist s t < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
      have hclose : ‖f s - f t‖ < ε / 2 := by
        simpa [dist_eq_norm] using huc s (hsub_0 hs) t ht0 hdist
      have htri : ‖f t‖ ≤ ‖f s‖ + ‖f s - f t‖ :=
        (congrArg norm (sub_sub_cancel (f s) (f t))).symm.trans_le (norm_sub_le _ _)
      exact hz₀_min ⟨hf_ball s (hsub_0 hs), show ε / 2 ≤ ‖f s‖ by linarith⟩
    have hle_int : M z₀ * δ / 2 ≤ ∫ s in Set.Icc t (t + δ / 2), M (f s) := by
      have hmono := setIntegral_mono_on (integrableOn_const (by simp))
        (h_int.mono_set hsub_0) measurableSet_Icc hlb
      have hval : ∫ _ in Set.Icc t (t + δ / 2), M z₀ = M z₀ * δ / 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
          add_sub_cancel_left, ENNReal.toReal_ofReal (by positivity)]; ring
      linarith
    have hint_le : ∫ s in Set.Icc t (t + δ / 2), M (f s) ≤ ∫ s in Set.Ici (N : ℝ), M (f s) :=
      setIntegral_mono_set (h_int.mono_set (Ici_subset_Ici.mpr (Nat.cast_nonneg N)))
        ((ae_restrict_iff' measurableSet_Ici).mpr
          (Eventually.of_forall fun s hs ↦ hM_nonneg s ((Nat.cast_nonneg N).trans hs)))
        hsub_N.eventuallySubset
    have hpos_mul : 0 < M z₀ * δ := mul_pos hc_pos hδ_pos
    linarith

/-- **Positive-definite composition Barbalat theorem on a closed ball** (`[ProperSpace E]`): if
`M : E → ℝ` is continuous and positive definite on `Metric.closedBall 0 r`, `f : ℝ → E` is
uniformly continuous on `[0, ∞)` and takes values in `Metric.closedBall 0 r` on `[0, ∞)`, and
`t ↦ M (f t)` is integrable on `[0, ∞)`, then `f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_isPositiveDefiniteOn_closedBall_comp_integrableOn
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {f : ℝ → E} {M : E → ℝ} {r : ℝ}
    (hM_cont : ContinuousOn M (Metric.closedBall 0 r))
    (hM_pd : IsPositiveDefiniteOn M (Metric.closedBall 0 r))
    (hf_uc : UniformContinuousOn f (Set.Ici 0))
    (hf_ball : ∀ t ≥ 0, f t ∈ Metric.closedBall 0 r)
    (h_int : IntegrableOn (fun t ↦ M (f t)) (Set.Ici 0) volume) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_of_posDef_closedBall_comp_integrableOn_aux hM_cont hM_pd.apply_zero
    (fun _ hz hne ↦ hM_pd.pos_of_ne_zero hz hne) hf_uc hf_ball h_int

/-- **Positive-definite composition Barbalat theorem on a closed ball in Euclidean space**
(unpacked-binders form): if `M : EuclideanSpace ℝ (Fin n) → ℝ` is continuous on `{z | ‖z‖ ≤ r}`
with `M 0 = 0` and `0 < M z` for all nonzero `z` with `‖z‖ ≤ r`, and `f` is uniformly continuous
on `[0, ∞)` with `‖f t‖ ≤ r` on `[0, ∞)` and `t ↦ M (f t)` integrable on `[0, ∞)`, then
`f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_posDef_closedBall_comp_integrableOn_euclidean
    {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)} {M : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℝ}
    (hM_cont : ContinuousOn M (Metric.closedBall 0 r)) (hM0 : M 0 = 0)
    (hM_pos : ∀ z ∈ Metric.closedBall 0 r, z ≠ 0 → 0 < M z)
    (hf_uc : UniformContinuousOn f (Set.Ici 0)) (hf_ball : ∀ t ≥ 0, ‖f t‖ ≤ r)
    (h_int : IntegrableOn (fun t ↦ M (f t)) (Set.Ici 0) volume) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_of_posDef_closedBall_comp_integrableOn_aux hM_cont hM0 hM_pos hf_uc
    (fun t ht ↦ mem_closedBall_zero_iff.mpr (hf_ball t ht)) h_int

/-- **Positive-definite composition Barbalat theorem for bounded Euclidean signals**
(`halfLineSupNorm` ball form): if `f : ℝ → EuclideanSpace ℝ (Fin n)` is uniformly continuous and
bounded on `[0, ∞)`, `M` is continuous and positive definite on `{z | ‖z‖ ≤ halfLineSupNorm f}`,
and `t ↦ M (f t)` is integrable on `[0, ∞)`, then `f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_isPositiveDefiniteOn_closedBall_supNorm_euclidean
    {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)} {M : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_uc : UniformContinuousOn f (Set.Ici 0)) (hf_bdd : IsBoundedOnHalfLine f)
    (hM_cont : ContinuousOn M (Metric.closedBall 0 (halfLineSupNorm f)))
    (hM_pd : IsPositiveDefiniteOn M (Metric.closedBall 0 (halfLineSupNorm f)))
    (h_int : IntegrableOn (fun t ↦ M (f t)) (Set.Ici 0) volume) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_of_isPositiveDefiniteOn_closedBall_comp_integrableOn hM_cont hM_pd hf_uc
    (fun _ ht ↦ mem_closedBall_zero_iff.mpr (norm_le_halfLineSupNorm hf_bdd ht)) h_int

/-- **Positive-definite composition Barbalat theorem for globally positive-definite `M`**
(`IsBoundedOnHalfLine` form): if `M : EuclideanSpace ℝ (Fin n) → ℝ` is continuous and globally
positive definite and `f` is uniformly continuous and bounded on `[0, ∞)` with `t ↦ M (f t)`
integrable on `[0, ∞)`, then `f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_isPositiveDefinite_of_isBoundedOnHalfLine_euclidean
    {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)} {M : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM_cont : Continuous M) (hM_pd : IsPositiveDefinite M)
    (hf_uc : UniformContinuousOn f (Set.Ici 0)) (hf_bdd : IsBoundedOnHalfLine f)
    (h_int : IntegrableOn (fun t ↦ M (f t)) (Set.Ici 0) volume) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_of_isPositiveDefiniteOn_closedBall_supNorm_euclidean hf_uc
    hf_bdd hM_cont.continuousOn (hM_pd.isPositiveDefiniteOn _) h_int

/-- **Positive-definite composition Barbalat theorem for globally positive-definite `M`**
(`MemLp f ∞` form): if `M : EuclideanSpace ℝ (Fin n) → ℝ` is continuous and globally positive
definite and `f` is uniformly continuous on `[0, ∞)` with `f ∈ L^∞([0, ∞))` and `t ↦ M (f t)`
integrable on `[0, ∞)`, then `f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_isPositiveDefinite_of_memLp_top_comp_integrableOn_euclidean
    {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)} {M : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM_cont : Continuous M) (hM_pd : IsPositiveDefinite M)
    (hf_uc : UniformContinuousOn f (Set.Ici 0))
    (hf_bdd : MemLp f ∞ (volume.restrict (Set.Ici 0)))
    (h_int : IntegrableOn (fun t ↦ M (f t)) (Set.Ici 0) volume) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_of_isPositiveDefinite_of_isBoundedOnHalfLine_euclidean hM_cont
    hM_pd hf_uc ((isBoundedOnHalfLine_iff_memLp_top_of_continuousOn hf_uc.continuousOn).mpr hf_bdd)
    h_int

end PositiveDefiniteComposition

/-! ### $L^p([0, \infty))$ relaxations for $0 < p < \infty$ -/

section LpRelaxations

private lemma integrableOn_rpow_of_memLp_of_nonneg {g : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (h_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ g t)
    (h_lp : MemLp g (ENNReal.ofReal p) (volume.restrict (Set.Ici 0))) :
    IntegrableOn (fun t ↦ g t ^ p) (Set.Ici 0) volume := by
  have h_int_q : IntegrableOn (fun t ↦ ‖g t‖ ^ (ENNReal.ofReal p).toReal) (Set.Ici 0) volume :=
    h_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  exact h_int_q.congr_fun
    (fun t ht ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg (h_nonneg t ht)])
    measurableSet_Ici

/-- **$L^p$ relaxation of the normed-space comparison-composition Barbalat theorem** (`0 < p < ∞`):
if `α` is a half-line comparison function, `f : ℝ → E` is uniformly continuous on `[0, ∞)`, and
`t ↦ α ‖f t‖` belongs to `L^p([0, ∞))` for some `p > 0`, then `f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_isHalfLineComparison_norm_comp_memLp
    {E : Type*} [NormedAddCommGroup E] {α : ℝ → ℝ} {f : ℝ → E} {p : ℝ}
    (hp : 0 < p) (hα : IsHalfLineComparison α) (hf_uc : UniformContinuousOn f (Set.Ici 0))
    (h_lp : MemLp (fun t ↦ α ‖f t‖) (ENNReal.ofReal p) (volume.restrict (Set.Ici 0))) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_of_isHalfLineComparison_norm_comp_integrableOn (hα.rpow hp) hf_uc
    (integrableOn_rpow_of_memLp_of_nonneg hp (fun t _ ↦ hα.nonneg (norm_nonneg (f t))) h_lp)

/-- **$L^p$ relaxation of the scalar comparison-composition Barbalat theorem** (`0 < p < ∞`): if
`α` is a half-line comparison function and `f : ℝ → ℝ` is nonnegative and uniformly continuous on
`[0, ∞)` with `t ↦ α (f t)` in `L^p([0, ∞))` for some `p > 0`, then `f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_isHalfLineComparison_comp_memLp_real
    {α f : ℝ → ℝ} {p : ℝ} (hp : 0 < p) (hα : IsHalfLineComparison α)
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t) (hf_uc : UniformContinuousOn f (Set.Ici 0))
    (h_lp : MemLp (fun t ↦ α (f t)) (ENNReal.ofReal p) (volume.restrict (Set.Ici 0))) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_of_isHalfLineComparison_comp_integrableOn_real (hα.rpow hp) hf_nonneg hf_uc
    (integrableOn_rpow_of_memLp_of_nonneg hp (fun t ht ↦ hα.nonneg (hf_nonneg t ht)) h_lp)

/-- **$L^p$ relaxation of the positive-definite closed-ball Barbalat theorem** (`0 < p < ∞`,
`[ProperSpace E]`): if `M : E → ℝ` is continuous and positive definite on `Metric.closedBall 0 r`
and `f : ℝ → E` is uniformly continuous on `[0, ∞)`, maps `[0, ∞)` into `Metric.closedBall 0 r`,
and satisfies `M ∘ f ∈ L^p([0, ∞))` for some `p > 0`, then `f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_isPositiveDefiniteOn_closedBall_comp_memLp
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {f : ℝ → E} {M : E → ℝ} {r p : ℝ}
    (hp : 0 < p) (hM_cont : ContinuousOn M (Metric.closedBall 0 r))
    (hM_pd : IsPositiveDefiniteOn M (Metric.closedBall 0 r))
    (hf_uc : UniformContinuousOn f (Set.Ici 0))
    (hf_ball : ∀ t ≥ 0, f t ∈ Metric.closedBall 0 r)
    (h_lp : MemLp (fun t ↦ M (f t)) (ENNReal.ofReal p) (volume.restrict (Set.Ici 0))) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_of_isPositiveDefiniteOn_closedBall_comp_integrableOn
    (hM_cont.rpow_const fun _ _ ↦ Or.inr hp.le) (hM_pd.rpow hp) hf_uc hf_ball
    (integrableOn_rpow_of_memLp_of_nonneg hp (fun t ht ↦ hM_pd.nonneg (hf_ball t ht)) h_lp)

/-- **$L^p$ relaxation of the positive-definite closed-ball Barbalat theorem in Euclidean space**
(`0 < p < ∞`): if `M : EuclideanSpace ℝ (Fin n) → ℝ` is continuous and positive definite on
`Metric.closedBall 0 r` and `f` is uniformly continuous on `[0, ∞)` with `‖f t‖ ≤ r` on `[0, ∞)`
and `M ∘ f ∈ L^p([0, ∞))` for some `p > 0`, then `f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_isPositiveDefiniteOn_closedBall_comp_memLp_euclidean
    {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)} {M : EuclideanSpace ℝ (Fin n) → ℝ} {r p : ℝ}
    (hp : 0 < p) (hM_cont : ContinuousOn M (Metric.closedBall 0 r))
    (hM_pd : IsPositiveDefiniteOn M (Metric.closedBall 0 r))
    (hf_uc : UniformContinuousOn f (Set.Ici 0)) (hf_ball : ∀ t ≥ 0, ‖f t‖ ≤ r)
    (h_lp : MemLp (fun t ↦ M (f t)) (ENNReal.ofReal p) (volume.restrict (Set.Ici 0))) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_of_isPositiveDefiniteOn_closedBall_comp_memLp hp hM_cont hM_pd hf_uc
    (fun t ht ↦ mem_closedBall_zero_iff.mpr (hf_ball t ht)) h_lp

/-- **$L^p$ relaxation for globally positive-definite `M` and bounded Euclidean signals**
(`0 < p < ∞`): if `M : EuclideanSpace ℝ (Fin n) → ℝ` is continuous and globally positive
definite, `f` is uniformly continuous and bounded on `[0, ∞)`, and `M ∘ f ∈ L^p([0, ∞))` for
some `p > 0`, then `f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_isPositiveDefinite_of_isBoundedOnHalfLine_comp_memLp_euclidean
    {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)} {M : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ}
    (hp : 0 < p) (hM_cont : Continuous M) (hM_pd : IsPositiveDefinite M)
    (hf_uc : UniformContinuousOn f (Set.Ici 0)) (hf_bdd : IsBoundedOnHalfLine f)
    (h_lp : MemLp (fun t ↦ M (f t)) (ENNReal.ofReal p) (volume.restrict (Set.Ici 0))) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_of_isPositiveDefinite_of_isBoundedOnHalfLine_euclidean
    (hM_cont.rpow_const fun _ ↦ Or.inr hp.le) (hM_pd.rpow hp) hf_uc hf_bdd
    (integrableOn_rpow_of_memLp_of_nonneg hp (fun t _ ↦ hM_pd.nonneg (f t)) h_lp)

end LpRelaxations

end Papers.arxiv_2301_00466
