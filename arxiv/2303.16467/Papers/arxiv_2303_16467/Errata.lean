module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis,
"A complex analogue of the Goodman-Pollack-Wenger theorem",
arXiv:2303.16467 (arXiv:2303.16467v1), https://arxiv.org/abs/2303.16467.
Original paper copyright (c) 2023 Daniel McGinnis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Geometry.Convex.HyperplaneTransversal
public import Papers.arxiv_2303_16467.DependencyConsistency
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Compactness Counterexample for the Complex Transversal Theorem

This module constructs an explicit counterexample in `ℂ^1` (`EuclideanSpace ℂ (Fin 1)`) showing
that the compactness hypothesis on the member sets cannot be omitted from the main theorem of
Daniel McGinnis, *A complex analogue of the Goodman-Pollack-Wenger theorem* (`arXiv:2303.16467v1`),
even when every member set is nonempty, `ℝ`-convex, and bounded.

In `ℂ^1`, we define three nonempty, bounded, `ℝ`-convex sets:
- `errataSet₁ := conv(B(i, 1) ∪ (0, 1))`,
- `errataSet₂ := conv(B(i, 1) ∪ (-1, 0))`,
- `errataSet₃ := (-1, 1)`,
and form `errataFamily := {errataSet₁, errataSet₂, errataSet₃}`. We prove that `errataFamily` is
dependency-consistent with `{0} ⊆ ℂ^0` yet admits no complex `0`-transversal in `ℂ^1`, verified
entirely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_16467.errataSet₁`, `Papers.arxiv_2303_16467.errataSet₂`,
  `Papers.arxiv_2303_16467.errataSet₃`, `Papers.arxiv_2303_16467.errataFamily`: the three
  nonempty, bounded, `ℝ`-convex sets in `ℂ^1` and their 3-element family.
- `Papers.arxiv_2303_16467.errataSet₁_def`, `Papers.arxiv_2303_16467.errataSet₂_def`,
  `Papers.arxiv_2303_16467.errataSet₃_def`, `Papers.arxiv_2303_16467.errataFamily_def`,
  `Papers.arxiv_2303_16467.mem_errataFamily`, `Papers.arxiv_2303_16467.mem_errataSet₃`:
  unfolding and membership API lemmas.
- `Papers.arxiv_2303_16467.errataSet₁_ne_errataSet₂`,
  `Papers.arxiv_2303_16467.errataSet₁_ne_errataSet₃`,
  `Papers.arxiv_2303_16467.errataSet₂_ne_errataSet₃`: pairwise distinctness of the three sets.
- `Papers.arxiv_2303_16467.errataFamily_nonempty`,
  `Papers.arxiv_2303_16467.errataFamily_convex`,
  `Papers.arxiv_2303_16467.errataFamily_isBounded`: every member of `errataFamily` is nonempty,
  `ℝ`-convex, and bounded.
- `Papers.arxiv_2303_16467.errataFamily_isDependencyConsistent`: `errataFamily` is
  dependency-consistent with `{0} ⊆ ℂ^0`.
- `Papers.arxiv_2303_16467.not_mem_errataSet_inter`,
  `Papers.arxiv_2303_16467.errataFamily_not_hasTransversal`: the three sets have empty triple
  intersection and `errataFamily` admits no `0`-transversal over `ℂ`.
- `Papers.arxiv_2303_16467.counterexample_thm_main_without_compactness`: existential
  counterexample to the uncompactified statement in `ℂ^1` (`0`-transversals; see
  `Papers.arxiv_2303_16467.ErrataDimTwo` for the `ℂ^2` `1`-transversal counterexample).

## Source correspondence

- `\label{thm:main}` (`main.tex`, lines 196–199,
  `arXiv:2303.16467v1`): `Papers.arxiv_2303_16467.counterexample_thm_main_without_compactness`.

## Formalization Notes

In `\label{thm:main}` (`main.tex`, lines 196–199,
`arXiv:2303.16467v1`), the statement omits a compactness hypothesis on the convex sets in `𝓕`.
The proof relies on nearest-point projections to compact convex sets (and their continuity) and
fails for non-compact bounded convex sets, as witnessed by `errataFamily` in `ℂ^1` (and by its
four-set lift in `Papers.arxiv_2303_16467.ErrataDimTwo` in `ℂ^2`).
-/

public section

namespace Papers.arxiv_2303_16467

/-- First set of the non-compact counterexample family in `ℂ^1`: the real convex hull of the open
unit disk around `i` together with the open real segment `(0, 1)`. -/
noncomputable def errataSet₁ : Set (EuclideanSpace ℂ (Fin 1)) :=
  convexHull ℝ
    (Metric.ball (EuclideanSpace.single (0 : Fin 1) Complex.I) 1 ∪
      ((fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) (t : ℂ)) '' Set.Ioo 0 1))

/-- Second set of the non-compact counterexample family in `ℂ^1`: the real convex hull of the
open unit disk around `i` together with the open real segment `(-1, 0)`. -/
noncomputable def errataSet₂ : Set (EuclideanSpace ℂ (Fin 1)) :=
  convexHull ℝ
    (Metric.ball (EuclideanSpace.single (0 : Fin 1) Complex.I) 1 ∪
      ((fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) (t : ℂ)) '' Set.Ioo (-1) 0))

/-- Third set of the non-compact counterexample family in `ℂ^1`: the open real segment
`(-1, 1)` along the real axis. -/
noncomputable def errataSet₃ : Set (EuclideanSpace ℂ (Fin 1)) :=
  (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) (t : ℂ)) '' Set.Ioo (-1) 1

/-- Finite family of three bounded, nonempty, `ℝ`-convex subsets of `ℂ^1` witnessing the necessity
of compactness for complex `0`-transversals. -/
noncomputable def errataFamily : Finset (Set (EuclideanSpace ℂ (Fin 1))) :=
  {errataSet₁, errataSet₂, errataSet₃}

/-- Definitional unfolding of `errataSet₁`. -/
theorem errataSet₁_def :
    errataSet₁ =
      convexHull ℝ
        (Metric.ball (EuclideanSpace.single (0 : Fin 1) Complex.I) 1 ∪
          ((fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) (t : ℂ)) '' Set.Ioo 0 1)) := by
  rfl

/-- Definitional unfolding of `errataSet₂`. -/
theorem errataSet₂_def :
    errataSet₂ =
      convexHull ℝ
        (Metric.ball (EuclideanSpace.single (0 : Fin 1) Complex.I) 1 ∪
          ((fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) (t : ℂ)) '' Set.Ioo (-1) 0)) := by
  rfl

/-- Definitional unfolding of `errataSet₃`. -/
theorem errataSet₃_def :
    errataSet₃ =
      ((fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) (t : ℂ)) '' Set.Ioo (-1) 1) := by
  rfl

/-- Definitional unfolding of `errataFamily`. -/
theorem errataFamily_def :
    errataFamily = ({errataSet₁, errataSet₂, errataSet₃} : Finset _) := by
  rfl

/-- Membership characterization for `errataFamily`. -/
theorem mem_errataFamily {F : Set (EuclideanSpace ℂ (Fin 1))} :
    F ∈ errataFamily ↔ F = errataSet₁ ∨ F = errataSet₂ ∨ F = errataSet₃ := by
  simp [errataFamily_def]

/-- Membership characterization for `errataSet₃`. -/
theorem mem_errataSet₃ {z : EuclideanSpace ℂ (Fin 1)} :
    z ∈ errataSet₃ ↔
      ∃ t ∈ Set.Ioo (-1 : ℝ) 1, EuclideanSpace.single (0 : Fin 1) (t : ℂ) = z := by
  rw [errataSet₃_def]
  rfl

private lemma norm_euclideanSpace_fin_one (x : EuclideanSpace ℂ (Fin 1)) : ‖x‖ = ‖x 0‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq (norm_nonneg (x 0))]

private lemma eq_single_euclideanSpace_fin_one (x : EuclideanSpace ℂ (Fin 1)) :
    x = EuclideanSpace.single (0 : Fin 1) (x 0) := by
  ext i
  fin_cases i
  simp [PiLp.single_eq_same]

private lemma single_zero_add (a b : ℂ) :
    EuclideanSpace.single (0 : Fin 1) (a + b) =
      EuclideanSpace.single (0 : Fin 1) a + EuclideanSpace.single (0 : Fin 1) b := by
  ext i
  fin_cases i
  simp [PiLp.single_eq_same]

private lemma single_zero_smul (a b : ℂ) :
    EuclideanSpace.single (0 : Fin 1) (a * b) = a • EuclideanSpace.single (0 : Fin 1) b := by
  ext i
  fin_cases i
  simp [PiLp.single_eq_same]

private lemma single_mem_ball_iff {z : ℂ} :
    EuclideanSpace.single (0 : Fin 1) z ∈
        Metric.ball (EuclideanSpace.single (0 : Fin 1) Complex.I) 1 ↔
      Complex.normSq (z - Complex.I) < 1 := by
  rw [Metric.mem_ball, dist_eq_norm, norm_euclideanSpace_fin_one]
  simp only [PiLp.sub_apply, PiLp.single_eq_same]
  have hsq : Complex.normSq (z - Complex.I) = ‖z - Complex.I‖ ^ 2 :=
    Complex.normSq_eq_norm_sq _
  rw [hsq]
  constructor
  · intro h
    nlinarith [norm_nonneg (z - Complex.I)]
  · intro h
    nlinarith [norm_nonneg (z - Complex.I)]

private lemma single_mem_errataSet₁_of_ball {z : ℂ} (hz : Complex.normSq (z - Complex.I) < 1) :
    EuclideanSpace.single (0 : Fin 1) z ∈ errataSet₁ :=
  subset_convexHull ℝ _ (Or.inl (single_mem_ball_iff.mpr hz))

private lemma single_mem_errataSet₂_of_ball {z : ℂ} (hz : Complex.normSq (z - Complex.I) < 1) :
    EuclideanSpace.single (0 : Fin 1) z ∈ errataSet₂ :=
  subset_convexHull ℝ _ (Or.inl (single_mem_ball_iff.mpr hz))

private lemma single_mem_errataSet₁_of_Ioo {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    EuclideanSpace.single (0 : Fin 1) (t : ℂ) ∈ errataSet₁ :=
  subset_convexHull ℝ _ (Or.inr ⟨t, ht, rfl⟩)

private lemma single_mem_errataSet₂_of_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-1) 0) :
    EuclideanSpace.single (0 : Fin 1) (t : ℂ) ∈ errataSet₂ :=
  subset_convexHull ℝ _ (Or.inr ⟨t, ht, rfl⟩)

private lemma single_mem_errataSet₃_of_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-1) 1) :
    EuclideanSpace.single (0 : Fin 1) (t : ℂ) ∈ errataSet₃ :=
  ⟨t, ht, rfl⟩

private lemma errataSet₁_subset_upperOrPos :
    errataSet₁ ⊆ {z : EuclideanSpace ℂ (Fin 1) |
      0 < (z 0).im ∨ ((z 0).im = 0 ∧ 0 < (z 0).re)} := by
  refine convexHull_min ?_ ?_
  · rintro z (hz | ⟨t, ht, rfl⟩)
    · left
      rw [eq_single_euclideanSpace_fin_one z] at hz
      have hsq := single_mem_ball_iff.mp hz
      rw [Complex.normSq_apply] at hsq
      simp only [Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, sub_zero] at hsq
      nlinarith
    · right
      simp only [Set.mem_Ioo] at ht
      simp [PiLp.single_eq_same, ht.1]
  · intro z hz w hw a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hw
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simpa using hz
    change 0 < ((a • z + b • w) 0).im ∨
      (((a • z + b • w) 0).im = 0 ∧ 0 < ((a • z + b • w) 0).re)
    simp only [PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.add_re,
      Complex.mul_re, sub_zero]
    rcases hz with hzim | ⟨hzim, hzre⟩ <;> rcases hw with hwim | ⟨hwim, hwre⟩
    · left; nlinarith
    · left; nlinarith [hwim]
    · left; nlinarith [hzim]
    · right; exact ⟨by nlinarith, by nlinarith⟩

private lemma errataSet₂_subset_upperOrNeg :
    errataSet₂ ⊆ {z : EuclideanSpace ℂ (Fin 1) |
      0 < (z 0).im ∨ ((z 0).im = 0 ∧ (z 0).re < 0)} := by
  refine convexHull_min ?_ ?_
  · rintro z (hz | ⟨t, ht, rfl⟩)
    · left
      rw [eq_single_euclideanSpace_fin_one z] at hz
      have hsq := single_mem_ball_iff.mp hz
      rw [Complex.normSq_apply] at hsq
      simp only [Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, sub_zero] at hsq
      nlinarith
    · right
      simp only [Set.mem_Ioo] at ht
      simp [PiLp.single_eq_same, ht.2]
  · intro z hz w hw a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hw
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simpa using hz
    change 0 < ((a • z + b • w) 0).im ∨
      (((a • z + b • w) 0).im = 0 ∧ ((a • z + b • w) 0).re < 0)
    simp only [PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.add_re,
      Complex.mul_re, sub_zero]
    rcases hz with hzim | ⟨hzim, hzre⟩ <;> rcases hw with hwim | ⟨hwim, hwre⟩
    · left; nlinarith
    · left; nlinarith [hwim]
    · left; nlinarith [hzim]
    · right; exact ⟨by nlinarith, by nlinarith⟩

/-- `errataSet₁` and `errataSet₂` are distinct. -/
theorem errataSet₁_ne_errataSet₂ : errataSet₁ ≠ errataSet₂ := by
  intro heq
  have hmem : EuclideanSpace.single (0 : Fin 1) ((1 / 2 : ℝ) : ℂ) ∈ errataSet₁ :=
    single_mem_errataSet₁_of_Ioo ⟨by norm_num, by norm_num⟩
  rw [heq] at hmem
  have hS := errataSet₂_subset_upperOrNeg hmem
  simp only [Set.mem_ofPred_eq, PiLp.single_eq_same, Complex.ofReal_im, Complex.ofReal_re] at hS
  rcases hS with h | ⟨_, h⟩ <;> linarith

/-- `errataSet₁` and `errataSet₃` are distinct. -/
theorem errataSet₁_ne_errataSet₃ : errataSet₁ ≠ errataSet₃ := by
  intro heq
  have hmem : EuclideanSpace.single (0 : Fin 1) Complex.I ∈ errataSet₁ :=
    single_mem_errataSet₁_of_ball (by simp)
  rw [heq, mem_errataSet₃] at hmem
  rcases hmem with ⟨t, _, ht⟩
  have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 1) ↦ (x 0).im) ht
  simp [PiLp.single_eq_same] at h0

/-- `errataSet₂` and `errataSet₃` are distinct. -/
theorem errataSet₂_ne_errataSet₃ : errataSet₂ ≠ errataSet₃ := by
  intro heq
  have hmem : EuclideanSpace.single (0 : Fin 1) Complex.I ∈ errataSet₂ :=
    single_mem_errataSet₂_of_ball (by simp)
  rw [heq, mem_errataSet₃] at hmem
  rcases hmem with ⟨t, _, ht⟩
  have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 1) ↦ (x 0).im) ht
  simp [PiLp.single_eq_same] at h0

/-- Every member of `errataFamily` is nonempty. -/
theorem errataFamily_nonempty : ∀ F ∈ errataFamily, F.Nonempty := by
  intro F hF
  rcases (mem_errataFamily.mp hF) with rfl | rfl | rfl
  · exact ⟨EuclideanSpace.single (0 : Fin 1) Complex.I, single_mem_errataSet₁_of_ball (by simp)⟩
  · exact ⟨EuclideanSpace.single (0 : Fin 1) Complex.I, single_mem_errataSet₂_of_ball (by simp)⟩
  · exact ⟨EuclideanSpace.single (0 : Fin 1) ((0 : ℝ) : ℂ),
      single_mem_errataSet₃_of_Ioo ⟨by norm_num, by norm_num⟩⟩

/-- Every member of `errataFamily` is `ℝ`-convex. -/
theorem errataFamily_convex : ∀ F ∈ errataFamily, Convex ℝ F := by
  intro F hF
  rcases (mem_errataFamily.mp hF) with rfl | rfl | rfl
  · exact convex_convexHull ℝ _
  · exact convex_convexHull ℝ _
  · let f : ℝ →ₗ[ℝ] EuclideanSpace ℂ (Fin 1) :=
      { toFun := fun t ↦ EuclideanSpace.single (0 : Fin 1) (t : ℂ)
        map_add' := fun x y ↦ by ext i; fin_cases i; simp [PiLp.single_eq_same]
        map_smul' := fun c x ↦ by
          ext i
          fin_cases i
          simp [PiLp.single_eq_same, Complex.real_smul] }
    exact (convex_Ioo (-1 : ℝ) 1).linear_image f

/-- Every member of `errataFamily` is bounded in `ℂ^1`. -/
theorem errataFamily_isBounded : ∀ F ∈ errataFamily, Bornology.IsBounded F := by
  have hball_sub :
      Metric.ball (EuclideanSpace.single (0 : Fin 1) Complex.I) 1 ⊆
        Metric.closedBall (0 : EuclideanSpace ℂ (Fin 1)) 2 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_ball] at hz
    have hi : ‖EuclideanSpace.single (0 : Fin 1) Complex.I‖ = 1 := by
      rw [norm_euclideanSpace_fin_one, PiLp.single_eq_same]
      simp
    have htri : ‖z‖ ≤ dist z (EuclideanSpace.single (0 : Fin 1) Complex.I) +
        ‖EuclideanSpace.single (0 : Fin 1) Complex.I‖ := by
      simpa [dist_eq_norm] using norm_add_le (z - EuclideanSpace.single (0 : Fin 1) Complex.I)
        (EuclideanSpace.single (0 : Fin 1) Complex.I)
    linarith
  have hIoo_sub : ∀ {a b : ℝ}, -1 ≤ a → b ≤ 1 →
      ((fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) (t : ℂ)) '' Set.Ioo a b) ⊆
        Metric.closedBall (0 : EuclideanSpace ℂ (Fin 1)) 2 := by
    rintro a b ha hb _ ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_euclideanSpace_fin_one, PiLp.single_eq_same,
      Complex.norm_real, Real.norm_eq_abs]
    have habs : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    linarith
  intro F hF
  refine (Metric.isBounded_closedBall :
    Bornology.IsBounded (Metric.closedBall (0 : EuclideanSpace ℂ (Fin 1)) 2)).subset ?_
  rcases (mem_errataFamily.mp hF) with rfl | rfl | rfl
  · exact convexHull_min (Set.union_subset hball_sub (hIoo_sub (by norm_num) le_rfl))
      (convex_closedBall (0 : EuclideanSpace ℂ (Fin 1)) 2)
  · exact convexHull_min (Set.union_subset hball_sub (hIoo_sub le_rfl (by norm_num)))
      (convex_closedBall (0 : EuclideanSpace ℂ (Fin 1)) 2)
  · exact hIoo_sub le_rfl le_rfl

private lemma errata_pair_witness (a₁ a₂ : ℂ) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    ∃ (p₁ p₂ : EuclideanSpace ℂ (Fin 1)),
      p₁ ∈ errataSet₁ ∧ p₂ ∈ errataSet₂ ∧ a₁ • p₁ + a₂ • p₂ = 0 := by
  let w : ℂ := -a₁ / a₂
  have hw : w ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha₁) ha₂
  suffices h : ∃ z₁ z₂ : ℂ,
      EuclideanSpace.single (0 : Fin 1) z₁ ∈ errataSet₁ ∧
      EuclideanSpace.single (0 : Fin 1) z₂ ∈ errataSet₂ ∧
      z₂ = w * z₁ by
    rcases h with ⟨z₁, z₂, hz₁, hz₂, hzw⟩
    refine ⟨EuclideanSpace.single (0 : Fin 1) z₁, EuclideanSpace.single (0 : Fin 1) z₂,
      hz₁, hz₂, ?_⟩
    rw [← single_zero_smul, ← single_zero_smul, ← single_zero_add, hzw]
    have hcoeff : a₁ * z₁ + a₂ * (w * z₁) = 0 := by
      have haw : a₁ + a₂ * w = 0 := by
        simp only [w]
        field_simp [ha₂]
        ring
      linear_combination z₁ * haw
    simp [hcoeff]
  rcases lt_trichotomy w.im 0 with hwim_neg | hwim_zero | hwim_pos
  · let ε : ℝ := min (1 / 2) ((-w.im) / (4 * (|w.re| + Complex.normSq w + 1)))
    have hden_pos : 0 < 4 * (|w.re| + Complex.normSq w + 1) := by
      have h1 : 0 ≤ |w.re| := abs_nonneg _
      have h2 : 0 ≤ Complex.normSq w := Complex.normSq_nonneg _
      linarith
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) hden_pos)
    have hε_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_bound : ε ≤ (-w.im) / (4 * (|w.re| + Complex.normSq w + 1)) := min_le_right _ _
    let z₁ : ℂ := ((-ε : ℝ) : ℂ) + (ε ^ 2 : ℝ) * Complex.I
    refine ⟨z₁, w * z₁, single_mem_errataSet₁_of_ball ?_, single_mem_errataSet₂_of_ball ?_, rfl⟩
    · rw [Complex.normSq_apply]
      simp only [z₁, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        sub_zero, Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add]
      have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith [sq_pos_of_pos hε_pos]
    · have hnorm_z₁ : Complex.normSq z₁ = ε ^ 2 + ε ^ 4 := by
        rw [Complex.normSq_apply]
        simp only [z₁, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
          Complex.mul_im, zero_add]
        ring
      have him_wz₁ : (w * z₁).im = ε ^ 2 * w.re - ε * w.im := by
        simp only [z₁, Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
          Complex.add_im, zero_add]
        ring
      have hsubI : ∀ u : ℂ, Complex.normSq (u - Complex.I) = Complex.normSq u - 2 * u.im + 1 := by
        intro u
        rw [Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, sub_zero]
        ring
      rw [hsubI, Complex.normSq_mul, hnorm_z₁, him_wz₁]
      have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
      have hε_sq : ε ^ 4 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
      have hre_abs : -w.re ≤ |w.re| := neg_le_abs w.re
      have h1 : Complex.normSq w * (ε ^ 2 + ε ^ 4) ≤ 2 * ε ^ 2 * Complex.normSq w := by
        nlinarith [Complex.normSq_nonneg w]
      have h2 : -(2 * (ε ^ 2 * w.re - ε * w.im)) ≤ 2 * ε ^ 2 * |w.re| + 2 * ε * w.im := by
        nlinarith [sq_nonneg ε]
      have h3 : ε * (|w.re| + Complex.normSq w + 1) ≤ (-w.im) / 4 := by
        have hmul := (le_div_iff₀ hden_pos).mp hε_bound
        linarith
      have h4 : ε * (|w.re| + Complex.normSq w) ≤ (-w.im) / 4 := by nlinarith
      nlinarith
  · have hwre_ne : w.re ≠ 0 := by
      intro h0
      apply hw
      exact Complex.ext h0 hwim_zero
    have hw_eq : w = (w.re : ℂ) := Complex.ext rfl hwim_zero
    rcases lt_or_gt_of_ne hwre_ne with hwre_neg | hwre_pos
    · let δ : ℝ := 1 / (2 * (1 + |w.re|))
      have hden_pos : 0 < 2 * (1 + |w.re|) := by linarith [abs_nonneg w.re]
      have hδ_pos : 0 < δ := div_pos zero_lt_one hden_pos
      have hδ_lt : δ < 1 := (div_lt_one hden_pos).mpr (by linarith [abs_nonneg w.re])
      have hwδ_neg : w.re * δ < 0 := mul_neg_of_neg_of_pos hwre_neg hδ_pos
      have hwδ_gt : -1 < w.re * δ := by
        have h1 : -w.re = |w.re| := (abs_of_neg hwre_neg).symm
        have h2 : |w.re| * δ < 1 := by
          rw [← mul_div_assoc, mul_one, div_lt_one hden_pos]
          linarith [abs_nonneg w.re]
        have h3 : w.re * δ = -(|w.re| * δ) := by
          rw [← h1]
          ring
        linarith
      refine ⟨(δ : ℂ), ((w.re * δ : ℝ) : ℂ),
        single_mem_errataSet₁_of_Ioo ⟨hδ_pos, hδ_lt⟩,
        single_mem_errataSet₂_of_Ioo ⟨hwδ_gt, hwδ_neg⟩, ?_⟩
      conv_rhs => rw [hw_eq]
      rw [Complex.ofReal_mul]
    · let c : ℝ := 1 / (2 * (1 + w.re))
      have hden_pos : 0 < 2 * (1 + w.re) := by linarith
      have hc_pos : 0 < c := div_pos zero_lt_one hden_pos
      have hc_lt : c < 1 := (div_lt_one hden_pos).mpr (by linarith)
      have hwc_pos : 0 < w.re * c := mul_pos hwre_pos hc_pos
      have hwc_lt : w.re * c < 1 := by
        rw [← mul_div_assoc, mul_one, div_lt_one hden_pos]
        linarith
      have hball : ∀ s : ℝ, 0 < s → s < 1 →
          Complex.normSq ((s : ℂ) * Complex.I - Complex.I) < 1 := by
        intro s hs0 hs1
        rw [Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Complex.sub_im,
          Complex.mul_im, zero_add]
        nlinarith
      refine ⟨(c : ℂ) * Complex.I, ((w.re * c : ℝ) : ℂ) * Complex.I,
        single_mem_errataSet₁_of_ball (hball c hc_pos hc_lt),
        single_mem_errataSet₂_of_ball (hball (w.re * c) hwc_pos hwc_lt), ?_⟩
      conv_rhs => rw [hw_eq]
      rw [Complex.ofReal_mul, mul_assoc]
  · have hnsq_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
    let δ : ℝ := min (1 / 2) (w.im / Complex.normSq w)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hwim_pos hnsq_pos)
    have hδ_lt : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hδ_le : δ ≤ w.im / Complex.normSq w := min_le_right _ _
    refine ⟨(δ : ℂ), w * (δ : ℂ), single_mem_errataSet₁_of_Ioo ⟨hδ_pos, hδ_lt⟩,
      single_mem_errataSet₂_of_ball ?_, rfl⟩
    have hsubI : Complex.normSq (w * (δ : ℂ) - Complex.I) =
        δ ^ 2 * Complex.normSq w - 2 * δ * w.im + 1 := by
      rw [Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, Complex.I_re, Complex.sub_im, Complex.mul_im, zero_add, Complex.I_im]
      ring
    rw [hsubI]
    have hδ_mul : δ * Complex.normSq w ≤ w.im := (le_div_iff₀ hnsq_pos).mp hδ_le
    nlinarith

/-- `errataFamily` is dependency-consistent with `{0} ⊆ ℂ^0`. -/
theorem errataFamily_isDependencyConsistent :
    IsDependencyConsistent errataFamily
      ({(0 : EuclideanSpace ℂ (Fin 0))} : Set (EuclideanSpace ℂ (Fin 0))) := by
  classical
  rw [isDependencyConsistent_iff]
  refine ⟨fun _ ↦ 0, fun _ ↦ Set.mem_singleton _, fun 𝓕' a ha_ne ha_sum _ ↦ ?_⟩
  let F₁ : ↥errataFamily := ⟨errataSet₁, by simp [errataFamily_def]⟩
  let F₂ : ↥errataFamily := ⟨errataSet₂, by simp [errataFamily_def]⟩
  let F₃ : ↥errataFamily := ⟨errataSet₃, by simp [errataFamily_def]⟩
  have hF₁₂ : F₁ ≠ F₂ := fun h ↦ errataSet₁_ne_errataSet₂ (congrArg Subtype.val h)
  have hF₁₃ : F₁ ≠ F₃ := fun h ↦ errataSet₁_ne_errataSet₃ (congrArg Subtype.val h)
  have hF₂₃ : F₂ ≠ F₃ := fun h ↦ errataSet₂_ne_errataSet₃ (congrArg Subtype.val h)
  have hF_cases : ∀ F : ↥errataFamily, F = F₁ ∨ F = F₂ ∨ F = F₃ := by
    rintro ⟨F, hF⟩
    rcases mem_errataFamily.mp hF with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have huniv : (Finset.univ : Finset ↥errataFamily) = {F₁, F₂, F₃} := by
    ext F
    simp [hF_cases F]
  let a' : ↥errataFamily → ℂ := fun F ↦ if F ∈ 𝓕' then a F else 0
  have ha'_sum : a' F₁ + a' F₂ + a' F₃ = 0 := by
    have hsum1 : ∑ F ∈ 𝓕', a F = ∑ F : ↥errataFamily, a' F := by
      rw [← Finset.sum_subset (Finset.subset_univ 𝓕')]
      · refine Finset.sum_congr rfl fun F hF ↦ ?_
        simp [a', hF]
      · intro F _ hF
        simp [a', hF]
    have hsum2 : ∑ F : ↥errataFamily, a' F = a' F₁ + a' F₂ + a' F₃ := by
      rw [huniv, Finset.sum_insert, Finset.sum_pair hF₂₃]
      · ring
      · simp [hF₁₂, hF₁₃]
    rw [← hsum2, ← hsum1]
    exact ha_sum
  have ha'_ne : a' F₁ ≠ 0 ∨ a' F₂ ≠ 0 ∨ a' F₃ ≠ 0 := by
    rcases ha_ne with ⟨F, hF_mem, hF_ne⟩
    rcases hF_cases F with rfl | rfl | rfl
    · exact Or.inl (by simp [a', hF_mem, hF_ne])
    · exact Or.inr (Or.inl (by simp [a', hF_mem, hF_ne]))
    · exact Or.inr (Or.inr (by simp [a', hF_mem, hF_ne]))
  have hexists_triple :
      ∃ (r₁ r₂ r₃ : ℝ) (p₁ p₂ p₃ : EuclideanSpace ℂ (Fin 1)),
        0 ≤ r₁ ∧ 0 ≤ r₂ ∧ 0 ≤ r₃ ∧
        p₁ ∈ errataSet₁ ∧ p₂ ∈ errataSet₂ ∧ p₃ ∈ errataSet₃ ∧
        ((r₁ : ℂ) * a' F₁ ≠ 0 ∨ (r₂ : ℂ) * a' F₂ ≠ 0 ∨ (r₃ : ℂ) * a' F₃ ≠ 0) ∧
        (r₁ : ℂ) * a' F₁ + (r₂ : ℂ) * a' F₂ + (r₃ : ℂ) * a' F₃ = 0 ∧
        ((r₁ : ℂ) * a' F₁) • p₁ + ((r₂ : ℂ) * a' F₂) • p₂ + ((r₃ : ℂ) * a' F₃) • p₃ = 0 := by
    let q₁₂ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single (0 : Fin 1) Complex.I
    let q₁₃ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single (0 : Fin 1) ((1 / 2 : ℝ) : ℂ)
    let q₂₃ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single (0 : Fin 1) ((-1 / 2 : ℝ) : ℂ)
    let q₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single (0 : Fin 1) ((0 : ℝ) : ℂ)
    have hq₁₂₁ : q₁₂ ∈ errataSet₁ := single_mem_errataSet₁_of_ball (by simp)
    have hq₁₂₂ : q₁₂ ∈ errataSet₂ := single_mem_errataSet₂_of_ball (by simp)
    have hq₁₃₁ : q₁₃ ∈ errataSet₁ := single_mem_errataSet₁_of_Ioo ⟨by norm_num, by norm_num⟩
    have hq₁₃₃ : q₁₃ ∈ errataSet₃ := single_mem_errataSet₃_of_Ioo ⟨by norm_num, by norm_num⟩
    have hq₂₃₂ : q₂₃ ∈ errataSet₂ := single_mem_errataSet₂_of_Ioo ⟨by norm_num, by norm_num⟩
    have hq₂₃₃ : q₂₃ ∈ errataSet₃ := single_mem_errataSet₃_of_Ioo ⟨by norm_num, by norm_num⟩
    have hq₀₃ : q₀ ∈ errataSet₃ := single_mem_errataSet₃_of_Ioo ⟨by norm_num, by norm_num⟩
    by_cases h3 : a' F₃ = 0
    · have h1 : a' F₁ ≠ 0 := by
        intro h1z
        have h2z : a' F₂ = 0 := by linear_combination ha'_sum - h1z - h3
        rcases ha'_ne with h | h | h <;> contradiction
      have h12 : a' F₁ + a' F₂ = 0 := by linear_combination ha'_sum - h3
      refine ⟨1, 1, 0, q₁₂, q₁₂, q₀, zero_le_one, zero_le_one, le_rfl, hq₁₂₁, hq₁₂₂, hq₀₃,
        Or.inl (by simpa using h1), ?_, ?_⟩
      · simp [h3, h12]
      · simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, zero_smul,
          add_zero]
        rw [← add_smul, h12, zero_smul]
    · by_cases h2 : a' F₂ = 0
      · have h1 : a' F₁ ≠ 0 := by
          intro h1z
          apply h3
          linear_combination ha'_sum - h1z - h2
        have h13 : a' F₁ + a' F₃ = 0 := by linear_combination ha'_sum - h2
        refine ⟨1, 0, 1, q₁₃, q₁₂, q₁₃, zero_le_one, le_rfl, zero_le_one, hq₁₃₁, hq₁₂₂, hq₁₃₃,
          Or.inl (by simpa using h1), ?_, ?_⟩
        · simp [h2, h13]
        · simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, zero_smul,
            add_zero]
          rw [← add_smul, h13, zero_smul]
      · by_cases h1 : a' F₁ = 0
        · have h23 : a' F₂ + a' F₃ = 0 := by linear_combination ha'_sum - h1
          refine ⟨0, 1, 1, q₁₂, q₂₃, q₂₃, le_rfl, zero_le_one, zero_le_one, hq₁₂₁, hq₂₃₂, hq₂₃₃,
            Or.inr (Or.inl (by simpa using h2)), ?_, ?_⟩
          · simp [h1, h23]
          · simp only [Complex.ofReal_zero, zero_mul, zero_smul, zero_add, Complex.ofReal_one,
              one_mul]
            rw [← add_smul, h23, zero_smul]
        · obtain ⟨p₁, p₂, hp₁, hp₂, hp12⟩ := errata_pair_witness (a' F₁) (a' F₂) h1 h2
          refine ⟨1, 1, 1, p₁, p₂, q₀, zero_le_one, zero_le_one, zero_le_one, hp₁, hp₂, hq₀₃,
            Or.inl (by simpa using h1), ?_, ?_⟩
          · simpa using ha'_sum
          · have hq₀_zero : q₀ = 0 := by
              ext i
              fin_cases i
              simp [q₀, PiLp.single_eq_same]
            simp only [Complex.ofReal_one, one_mul, hq₀_zero, smul_zero, add_zero]
            exact hp12
  rcases hexists_triple with
    ⟨r₁, r₂, r₃, p₁, p₂, p₃, hr₁, hr₂, hr₃, hp₁, hp₂, hp₃, hne, hsum, hcomb⟩
  let r : ↥errataFamily → ℝ := fun F ↦
    if F = F₁ then r₁ else if F = F₂ then r₂ else r₃
  let p : ↥errataFamily → EuclideanSpace ℂ (Fin 1) := fun F ↦
    if F = F₁ then p₁ else if F = F₂ then p₂ else p₃
  have hr_eq1 : r F₁ = r₁ := by simp [r]
  have hr_eq2 : r F₂ = r₂ := by simp [r, hF₁₂.symm]
  have hr_eq3 : r F₃ = r₃ := by simp [r, hF₁₃.symm, hF₂₃.symm]
  have hp_eq1 : p F₁ = p₁ := by simp [p]
  have hp_eq2 : p F₂ = p₂ := by simp [p, hF₁₂.symm]
  have hp_eq3 : p F₃ = p₃ := by simp [p, hF₁₃.symm, hF₂₃.symm]
  refine ⟨r, p, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _
    rcases hF_cases F with rfl | rfl | rfl
    · simpa [hr_eq1] using hr₁
    · simpa [hr_eq2] using hr₂
    · simpa [hr_eq3] using hr₃
  · intro F _
    rcases hF_cases F with rfl | rfl | rfl
    · simpa [hp_eq1] using hp₁
    · simpa [hp_eq2] using hp₂
    · simpa [hp_eq3] using hp₃
  · rcases hne with hne1 | hne2 | hne3
    · have hF1_mem : F₁ ∈ 𝓕' := by
        by_contra hnot
        simp [a', hnot] at hne1
      exact ⟨F₁, hF1_mem, by simpa [hr_eq1, a', hF1_mem] using hne1⟩
    · have hF2_mem : F₂ ∈ 𝓕' := by
        by_contra hnot
        simp [a', hnot] at hne2
      exact ⟨F₂, hF2_mem, by simpa [hr_eq2, a', hF2_mem] using hne2⟩
    · have hF3_mem : F₃ ∈ 𝓕' := by
        by_contra hnot
        simp [a', hnot] at hne3
      exact ⟨F₃, hF3_mem, by simpa [hr_eq3, a', hF3_mem] using hne3⟩
  · have hs1 : ∑ F ∈ 𝓕', (r F : ℂ) * a F = ∑ F : ↥errataFamily, (r F : ℂ) * a' F := by
      rw [← Finset.sum_subset (Finset.subset_univ 𝓕')]
      · refine Finset.sum_congr rfl fun F hF ↦ ?_
        simp [a', hF]
      · intro F _ hF
        simp [a', hF]
    rw [hs1, huniv, Finset.sum_insert, Finset.sum_pair hF₂₃, hr_eq1, hr_eq2, hr_eq3, ← add_assoc]
    · exact hsum
    · simp [hF₁₂, hF₁₃]
  · have hc1 :
        ∑ F ∈ 𝓕', ((r F : ℂ) * a F) • p F =
          ∑ F : ↥errataFamily, ((r F : ℂ) * a' F) • p F := by
      rw [← Finset.sum_subset (Finset.subset_univ 𝓕')]
      · refine Finset.sum_congr rfl fun F hF ↦ ?_
        simp [a', hF]
      · intro F _ hF
        simp [a', hF]
    rw [hc1, huniv, Finset.sum_insert, Finset.sum_pair hF₂₃, hr_eq1, hr_eq2, hr_eq3,
      hp_eq1, hp_eq2, hp_eq3, ← add_assoc]
    · exact hcomb
    · simp [hF₁₂, hF₁₃]

/-- The three sets `errataSet₁`, `errataSet₂`, and `errataSet₃` have empty triple intersection. -/
theorem not_mem_errataSet_inter {z : EuclideanSpace ℂ (Fin 1)}
    (h₁ : z ∈ errataSet₁) (h₂ : z ∈ errataSet₂) (h₃ : z ∈ errataSet₃) : False := by
  obtain ⟨t, _, rfl⟩ := mem_errataSet₃.mp h₃
  have hS1 := errataSet₁_subset_upperOrPos h₁
  have hS2 := errataSet₂_subset_upperOrNeg h₂
  simp only [Set.mem_ofPred_eq, PiLp.single_eq_same, Complex.ofReal_im,
    Complex.ofReal_re] at hS1 hS2
  rcases hS1 with h | ⟨_, h1⟩ <;> rcases hS2 with h' | ⟨_, h2⟩ <;> linarith

/-- `errataFamily` admits no complex `0`-transversal in `ℂ^1`. -/
theorem errataFamily_not_hasTransversal :
    ¬ AffineSubspace.HasTransversal ℂ 0
      (errataFamily : Set (Set (EuclideanSpace ℂ (Fin 1)))) := by
  rw [AffineSubspace.hasTransversal_iff]
  rintro ⟨T, hT⟩
  rw [AffineSubspace.isTransversal_iff] at hT
  rcases hT with ⟨⟨z₀, hz₀⟩, -, hdim, hinter⟩
  have hbot : T.direction = ⊥ := Submodule.finrank_eq_zero.mp hdim
  have huniq : ∀ z ∈ (T : Set (EuclideanSpace ℂ (Fin 1))), z = z₀ := by
    intro z hz
    have hmem : z -ᵥ z₀ ∈ T.direction := T.vsub_mem_direction hz hz₀
    rw [hbot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hmem
    exact hmem
  have hz₀_1 : z₀ ∈ errataSet₁ := by
    obtain ⟨z, hzT, hz1⟩ := hinter errataSet₁ (by simp [errataFamily_def])
    exact huniq z hzT ▸ hz1
  have hz₀_2 : z₀ ∈ errataSet₂ := by
    obtain ⟨z, hzT, hz2⟩ := hinter errataSet₂ (by simp [errataFamily_def])
    exact huniq z hzT ▸ hz2
  have hz₀_3 : z₀ ∈ errataSet₃ := by
    obtain ⟨z, hzT, hz3⟩ := hinter errataSet₃ (by simp [errataFamily_def])
    exact huniq z hzT ▸ hz3
  exact not_mem_errataSet_inter hz₀_1 hz₀_2 hz₀_3

/-- Counterexample showing that the complex Goodman-Pollack-Wenger theorem fails without the
compactness hypothesis: there exist a finite family `𝓕` of nonempty, bounded, `ℝ`-convex subsets
of `ℂ^1` and a subset `P ⊆ ℂ^0` such that `𝓕` is dependency-consistent with `P`, yet `𝓕` admits
no complex `0`-transversal. -/
theorem counterexample_thm_main_without_compactness :
    ∃ (𝓕 : Finset (Set (EuclideanSpace ℂ (Fin 1))))
      (P : Set (EuclideanSpace ℂ (Fin 0))),
      (∀ F ∈ 𝓕, F.Nonempty) ∧
      (∀ F ∈ 𝓕, Convex ℝ F) ∧
      (∀ F ∈ 𝓕, Bornology.IsBounded F) ∧
      IsDependencyConsistent 𝓕 P ∧
      ¬ AffineSubspace.HasTransversal ℂ 0 (𝓕 : Set (Set (EuclideanSpace ℂ (Fin 1)))) :=
  ⟨errataFamily, {(0 : EuclideanSpace ℂ (Fin 0))}, errataFamily_nonempty, errataFamily_convex,
    errataFamily_isBounded, errataFamily_isDependencyConsistent, errataFamily_not_hasTransversal⟩

end Papers.arxiv_2303_16467
