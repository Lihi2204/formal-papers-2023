module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Haider, Martin Ehler, Peter Balazs,
   "Convex Geometry of ReLU-layers, Injectivity on the Ball and Local Reconstruction",
   arXiv:2307.09672 (v1), https://arxiv.org/abs/2307.09672. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Frame

import Mathlib.Analysis.Normed.Module.Convex

/-!
# Frame Operators, ReLU-Layers, and Ball Injectivity

Formalization of finite frame operators, ReLU-layers, active index sets, the `α`-rectifying
condition, ball injectivity, normalization and radius scaling, and the repaired image-ball
bounds for ReLU-layers from Haider, Ehler, and Balazs (`arXiv:2307.09672v1`), proved under
standard Lean axioms.

## Main declarations

* ReLU and ReLU-layer: `relu`, `reluLayer`, `activeIndices`, `subframe`,
  `nonnegOrthant`, `nonnegClosedBall`.
* Finite frame API: `isFrame_subframe_iff_span`, `isFrame_subframe_mono`,
  `isFrame_iff_injective_analysisMap`, `isFrame_iff_surjective_synthesisMap`,
  `bijective_frameOp_of_isFrame`, `canonicalDual_eq_ringInverse_apply`,
  `canonical_frame_decomposition`, `synthesisMap_canonicalDual_analysisMap`.
* Rectifying frames and ball injectivity: `IsAlphaRectifying`, `IsAlphaRectifying.injOn_reluLayer`,
  `IsAlphaRectifying.mono`, `isAlphaRectifying_normalize_iff`,
  `normalization_scaling_counterexample`, `isAlphaRectifying_neg_radius_closedBall`,
  `isAlphaRectifying_basis_closedBall_iff`, `not_isAlphaRectifying_univ_of_basis`,
  `isAlphaRectifying_stdBasis_nonnegOrthant`, `isAlphaRectifying_stdBasis_nonnegClosedBall`,
  `isAlphaRectifying_smul_closedBall_iff`, `isAlphaRectifying_smul_nonnegClosedBall_iff`,
  `radius_scaling_counterexample`.
* Repaired image-ball estimates and counterexamples: `optimalUpperBound`,
  `maxOptimalUpperBound`, `reluLayer_mapsTo_nonnegClosedBall_of_nonneg`,
  `reluLayer_mapsTo_nonnegClosedBall_repaired`, `reluLayer_norm_sq_le_repaired`,
  `reluFrame_upper_bound_counterexample`, `lem_image_counterexample`.

## Source correspondence

Corresponds to `camera_ready.tex` (`arXiv:2307.09672v1`,
Sections 2.1–2.3, 3, 4.1–4.2, and Appendix A.1): Eq. (1), Eq. (2),
Eq. (3), Eq. (4), Definition 3.1, Theorem 3.2,
Eq. (6), Section 3 (*Bias-radius interplay*), and Lemma 4.5.

## Formalization Notes

* Weight normalization (`camera_ready.tex:328`): the true bias scaling under `X_i ↦ ‖X_i‖⁻¹ X_i`
  is `‖X_i‖⁻¹ * α_i`, not `α_i * ‖X_i‖` (`isAlphaRectifying_normalize_iff`,
  `normalization_scaling_counterexample`).
* Ball-radius scaling (`camera_ready.tex:494, 797`): scaling `B_1` to `B_r` scales `α` to `r • α`,
  not `r⁻¹ • α` (`isAlphaRectifying_smul_closedBall_iff`, `radius_scaling_counterexample`).
* Upper frame bound Eq. (6) (`camera_ready.tex:305`) and Lemma 4.5
  (`camera_ready.tex:697`): when `∃ i, α_i < 0`, `‖C_α(0)‖² > 0` refutes `≤ B₀ ‖x‖²` and
  `C_α(B_r) ⊆ B_{r√B₀}^+`; the repaired radius is `r√B₀ + ‖relu(-α)‖₂`
  (`reluLayer_mapsTo_nonnegClosedBall_repaired`, `reluFrame_upper_bound_counterexample`,
  `lem_image_counterexample`).
-/

public section

namespace Papers.arxiv_2307_09672

noncomputable section

open Module (finrank)
open scoped InnerProductSpace RealInnerProductSpace

/-! ### ReLU, ReLU-Layers, Active Subframes, and Nonnegative Domains -/

section ReluAndDomains

/-- The scalar Rectified Linear Unit `s ↦ max 0 s`. -/
@[expose, nolint defsWithUnderscore]
def relu (s : ℝ) : ℝ := max 0 s

/-- Definitional equation for `relu`. -/
theorem relu_def (s : ℝ) : relu s = max 0 s := rfl

/-- Evaluation rule for `relu`. -/
@[simp, grind =]
theorem relu_apply (s : ℝ) : relu s = max 0 s := rfl

/-- `relu s` is always nonnegative. -/
theorem relu_nonneg (s : ℝ) : 0 ≤ relu s := le_max_left 0 s

/-- `relu s` equals `s` when `0 ≤ s`. -/
theorem relu_of_nonneg {s : ℝ} (hs : 0 ≤ s) : relu s = s := max_eq_right hs

/-- `relu s` vanishes when `s ≤ 0`. -/
theorem relu_of_nonpos {s : ℝ} (hs : s ≤ 0) : relu s = 0 := max_eq_left hs

/-- `relu 0 = 0`. -/
theorem relu_zero : relu 0 = 0 := max_self 0

/-- Monotonicity of `relu`. -/
theorem relu_mono : Monotone relu := fun _ _ hst ↦ max_le_max le_rfl hst

/-- `relu s ≤ |s|` for all real `s`. -/
theorem relu_le_abs (s : ℝ) : relu s ≤ |s| := max_le (abs_nonneg s) (le_abs_self s)

/-- Subadditivity of `relu`: `relu (a + b) ≤ relu a + relu b`. -/
theorem relu_add_le (a b : ℝ) : relu (a + b) ≤ relu a + relu b := by
  rw [relu_apply, relu_apply, relu_apply]
  exact max_le (add_nonneg (le_max_left 0 a) (le_max_left 0 b))
    (add_le_add (le_max_right 0 a) (le_max_right 0 b))

/-- Difference upper bound `relu (a - b) ≤ relu a + relu (-b)`. -/
theorem relu_sub_le_add (a b : ℝ) : relu (a - b) ≤ relu a + relu (-b) := by
  rw [sub_eq_add_neg]
  exact relu_add_le a (-b)

/-- Symmetric difference identity `relu s - relu (-s) = s`. -/
theorem relu_sub_relu_neg (s : ℝ) : relu s - relu (-s) = s := by
  rw [relu_apply, relu_apply]
  rcases le_total 0 s with hs | hs
  · rw [max_eq_right hs, max_eq_left (neg_nonpos.mpr hs), sub_zero]
  · rw [max_eq_left hs, max_eq_right (neg_nonneg.mpr hs), zero_sub, neg_neg]

/-- Upper bound `relu (a - b) ≤ |a| + relu (-b)`. -/
theorem relu_sub_le_abs_add (a b : ℝ) : relu (a - b) ≤ |a| + relu (-b) :=
  (relu_sub_le_add a b).trans (add_le_add (relu_le_abs a) le_rfl)

/-- The ReLU-layer `x ↦ (relu (⟪x, X i⟫_ℝ - α i))_i` associated with vectors `X` and bias `α`.
-/
@[expose, nolint defsWithUnderscore]
def reluLayer {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : ι → E) (α : ι → ℝ) (x : E) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ relu (⟪x, X i⟫_ℝ - α i)

/-- Definitional equation for `reluLayer`. -/
theorem reluLayer_def {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : ι → E) (α : ι → ℝ) (x : E) :
    reluLayer X α x = WithLp.toLp 2 fun i ↦ relu (⟪x, X i⟫_ℝ - α i) := rfl

/-- Coordinate evaluation of `reluLayer`. -/
@[simp, grind =]
theorem reluLayer_apply {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : ι → E) (α : ι → ℝ) (x : E) (i : ι) :
    reluLayer X α x i = relu (⟪x, X i⟫_ℝ - α i) := rfl

/-- Squared Euclidean norm of `reluLayer X α x`. -/
theorem norm_sq_reluLayer {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (X : ι → E) (α : ι → ℝ) (x : E) :
    ‖reluLayer X α x‖ ^ 2 = ∑ i, relu (⟪x, X i⟫_ℝ - α i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [reluLayer_apply, Real.norm_eq_abs, sq_abs]

/-- Every coordinate of `reluLayer X α x` is nonnegative. -/
theorem reluLayer_nonneg {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : ι → E) (α : ι → ℝ) (x : E) (i : ι) : 0 ≤ reluLayer X α x i :=
  relu_nonneg _

/-- The active index set `{i | α i ≤ ⟪x, X i⟫_ℝ}` of a ReLU-layer at input `x`. -/
@[expose, nolint defsWithUnderscore]
def activeIndices {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (X : ι → E) (α : ι → ℝ) (x : E) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ α i ≤ ⟪x, X i⟫_ℝ

/-- Definitional equation for `activeIndices`. -/
theorem activeIndices_def {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (X : ι → E) (α : ι → ℝ) (x : E) :
    activeIndices X α x = by classical exact Finset.univ.filter fun i ↦ α i ≤ ⟪x, X i⟫_ℝ :=
  rfl

/-- Membership characterization for `activeIndices`. -/
@[simp, grind =]
theorem mem_activeIndices {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    {X : ι → E} {α : ι → ℝ} {x : E} {i : ι} :
    i ∈ activeIndices X α x ↔ α i ≤ ⟪x, X i⟫_ℝ := by
  classical
  simp [activeIndices_def]

/-- Restriction of a finite family `X : ι → E` to a finite subset of indices `L : Finset ι`. -/
@[expose, nolint defsWithUnderscore]
def subframe {E ι : Type*} (X : ι → E) (L : Finset ι) : L → E := fun i ↦ X i.1

/-- Definitional equation for `subframe`. -/
theorem subframe_def {E ι : Type*} (X : ι → E) (L : Finset ι) :
    subframe X L = fun i ↦ X i.1 := rfl

/-- Evaluation of `subframe`. -/
@[simp, grind =]
theorem subframe_apply {E ι : Type*} (X : ι → E) (L : Finset ι) (i : L) :
    subframe X L i = X i.1 := rfl

/-- The range of `subframe X L` equals `X '' (L : Set ι)`. -/
theorem range_subframe {E ι : Type*} (X : ι → E) (L : Finset ι) :
    Set.range (subframe X L) = X '' (L : Set ι) := by
  ext y
  simp [subframe_def]

/-- Sum of squared inner products against `subframe X L` written as a sum over `L`. -/
theorem sum_norm_inner_sq_subframe {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : ι → E) (L : Finset ι) (x : E) :
    ∑ i : L, ‖⟪subframe X L i, x⟫_ℝ‖ ^ 2 = ∑ i ∈ L, ‖⟪X i, x⟫_ℝ‖ ^ 2 := by
  rw [← Finset.sum_coe_sort L fun i ↦ ‖⟪X i, x⟫_ℝ‖ ^ 2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [subframe_apply]

/-- The nonnegative orthant `{x | ∀ i, 0 ≤ x i}` in `EuclideanSpace ℝ ι`. -/
@[expose, nolint defsWithUnderscore]
def nonnegOrthant (ι : Type*) : Set (EuclideanSpace ℝ ι) := {x | ∀ i, 0 ≤ x i}

/-- Definitional equation for `nonnegOrthant`. -/
theorem nonnegOrthant_def (ι : Type*) :
    nonnegOrthant ι = {x : EuclideanSpace ℝ ι | ∀ i, 0 ≤ x i} := rfl

/-- Membership characterization for `nonnegOrthant`. -/
@[simp, grind =]
theorem mem_nonnegOrthant {ι : Type*} {x : EuclideanSpace ℝ ι} :
    x ∈ nonnegOrthant ι ↔ ∀ i, 0 ≤ x i := Iff.rfl

/-- Every output of `reluLayer` lies in the nonnegative orthant. -/
theorem reluLayer_mem_nonnegOrthant {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : ι → E) (α : ι → ℝ) (x : E) :
    reluLayer X α x ∈ nonnegOrthant ι :=
  reluLayer_nonneg X α x

/-- The nonnegative orthant is convex. -/
theorem convex_nonnegOrthant (ι : Type*) : Convex ℝ (nonnegOrthant ι) := by
  intro x hx y hy a b ha hb _ i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- The nonnegative orthant is closed in `EuclideanSpace ℝ ι`. -/
theorem isClosed_nonnegOrthant (ι : Type*) : IsClosed (nonnegOrthant ι) := by
  rw [nonnegOrthant_def, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)

/-- The nonnegative closed ball `Metric.closedBall 0 r ∩ nonnegOrthant ι`. -/
@[expose, nolint defsWithUnderscore]
def nonnegClosedBall (ι : Type*) [Fintype ι] (r : ℝ) : Set (EuclideanSpace ℝ ι) :=
  Metric.closedBall 0 r ∩ nonnegOrthant ι

/-- Definitional equation for `nonnegClosedBall`. -/
theorem nonnegClosedBall_def (ι : Type*) [Fintype ι] (r : ℝ) :
    nonnegClosedBall ι r = Metric.closedBall 0 r ∩ nonnegOrthant ι := rfl

/-- Membership characterization for `nonnegClosedBall`. -/
@[simp, grind =]
theorem mem_nonnegClosedBall {ι : Type*} [Fintype ι] {r : ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ nonnegClosedBall ι r ↔ ‖x‖ ≤ r ∧ ∀ i, 0 ≤ x i := by
  rw [nonnegClosedBall_def, Set.mem_inter_iff, mem_closedBall_zero_iff, mem_nonnegOrthant]

/-- `nonnegClosedBall ι r` is contained in `Metric.closedBall 0 r`. -/
theorem nonnegClosedBall_subset_closedBall (ι : Type*) [Fintype ι] (r : ℝ) :
    nonnegClosedBall ι r ⊆ Metric.closedBall 0 r :=
  Set.inter_subset_left

/-- `nonnegClosedBall ι r` is contained in `nonnegOrthant ι`. -/
theorem nonnegClosedBall_subset_nonnegOrthant (ι : Type*) [Fintype ι] (r : ℝ) :
    nonnegClosedBall ι r ⊆ nonnegOrthant ι :=
  Set.inter_subset_right

/-- `nonnegClosedBall ι r` is convex. -/
theorem convex_nonnegClosedBall (ι : Type*) [Fintype ι] (r : ℝ) :
    Convex ℝ (nonnegClosedBall ι r) :=
  (convex_closedBall (0 : EuclideanSpace ℝ ι) r).inter (convex_nonnegOrthant ι)

/-- `nonnegClosedBall ι r` is compact for finite `ι`. -/
theorem isCompact_nonnegClosedBall (ι : Type*) [Fintype ι] (r : ℝ) :
    IsCompact (nonnegClosedBall ι r) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ ι) r).inter_right (isClosed_nonnegOrthant ι)

end ReluAndDomains

/-! ### Finite Frame Operators, Analysis/Synthesis Maps, and Canonical Duals -/

section FrameAPI

/-- In finite dimension, a sub-collection `subframe X L` is a frame if and only if
`X '' (L : Set ι)` spans `E`. -/
theorem isFrame_subframe_iff_span {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ι → E) (L : Finset ι) :
    FiniteFrame.IsFrame ℝ (subframe X L) ↔ Submodule.span ℝ (X '' (L : Set ι)) = ⊤ := by
  rw [FiniteFrame.isFrame_iff_span_range_eq_top, range_subframe]

/-- A finite family `X` is a frame if and only if `subframe X Finset.univ` is a frame. -/
theorem isFrame_subframe_univ_iff {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (X : ι → E) :
    FiniteFrame.IsFrame ℝ (subframe X Finset.univ) ↔ FiniteFrame.IsFrame ℝ X := by
  simp only [FiniteFrame.isFrame_iff, FiniteFrame.hasBounds_iff, sum_norm_inner_sq_subframe]

/-- Monotonicity of the frame property under enlarging the subset of indices. -/
theorem isFrame_subframe_mono {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : ι → E} {L₁ L₂ : Finset ι} (hL : L₁ ⊆ L₂)
    (h1 : FiniteFrame.IsFrame ℝ (subframe X L₁)) :
    FiniteFrame.IsFrame ℝ (subframe X L₂) := by
  obtain ⟨A, B, hAB⟩ := FiniteFrame.isFrame_iff.mp h1
  refine FiniteFrame.isFrame_iff.mpr ⟨A, max A (∑ i ∈ L₂, ‖X i‖ ^ 2),
    FiniteFrame.hasBounds_iff.mpr ⟨hAB.pos_lower, le_max_left _ _, fun x ↦ ⟨?_, ?_⟩⟩⟩
  · have hlow := hAB.lower_bound x
    rw [sum_norm_inner_sq_subframe] at hlow ⊢
    exact hlow.trans (Finset.sum_le_sum_of_subset_of_nonneg hL fun _ _ _ ↦ sq_nonneg _)
  · rw [sum_norm_inner_sq_subframe]
    calc ∑ i ∈ L₂, ‖⟪X i, x⟫_ℝ‖ ^ 2
        ≤ ∑ i ∈ L₂, (‖X i‖ * ‖x‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (X i) x) 2
      _ = (∑ i ∈ L₂, ‖X i‖ ^ 2) * ‖x‖ ^ 2 := by simp_rw [mul_pow, ← Finset.sum_mul]
      _ ≤ max A (∑ i ∈ L₂, ‖X i‖ ^ 2) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- In finite dimension, a finite family `X` is a frame if and only if its analysis map
`TauCeti.analysisMap ℝ X` is injective. -/
theorem isFrame_iff_injective_analysisMap {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] (X : ι → E) :
    FiniteFrame.IsFrame ℝ X ↔ Function.Injective (TauCeti.analysisMap ℝ X) := by
  refine ⟨fun hX ↦ ?_, fun hinj ↦ ?_⟩
  · obtain ⟨A, B, hAB⟩ := FiniteFrame.isFrame_iff.mp hX
    refine (injective_iff_map_eq_zero (TauCeti.analysisMap ℝ X)).mpr fun x hx ↦ ?_
    have hsum : ∑ i, ‖⟪X i, x⟫_ℝ‖ ^ 2 = 0 := by
      have hnorm : ‖TauCeti.analysisMap ℝ X x‖ ^ 2 = 0 := by rw [hx, norm_zero, sq, mul_zero]
      rwa [TauCeti.norm_analysisMap_sq] at hnorm
    have hsq : ‖x‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right ((hAB.lower_bound x).trans hsum.le)
      hAB.pos_lower
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  · rw [FiniteFrame.isFrame_iff_span_range_eq_top]
    set S := Submodule.span ℝ (Set.range X)
    have hSorth : Sᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      have h0 : TauCeti.analysisMap ℝ X v = 0 := by
        ext i
        simp only [TauCeti.analysisMap_apply, PiLp.zero_apply]
        exact hv (X i) (Submodule.subset_span ⟨i, rfl⟩)
      exact hinj (h0.trans (map_zero (TauCeti.analysisMap ℝ X)).symm)
    have htop : Sᗮᗮ = ⊤ := Submodule.eq_top_iff'.mpr fun y z hz ↦ by
      rw [hSorth, Submodule.mem_bot] at hz
      rw [hz, inner_zero_left]
    rwa [S.orthogonal_orthogonal] at htop

/-- In finite dimension, a finite family `X` is a frame if and only if its synthesis map
`TauCeti.synthesisMap ℝ X` is surjective. -/
theorem isFrame_iff_surjective_synthesisMap {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] (X : ι → E) :
    FiniteFrame.IsFrame ℝ X ↔ Function.Surjective (TauCeti.synthesisMap ℝ X) := by
  rw [FiniteFrame.isFrame_iff_span_range_eq_top, ← TauCeti.range_synthesisMap (𝕜 := ℝ) X,
    LinearMap.range_eq_top]

/-- The continuous frame operator `FiniteFrame.frameOp ℝ X` of a frame is bijective. -/
theorem bijective_frameOp_of_isFrame {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Fintype ι] {X : ι → E} (hX : FiniteFrame.IsFrame ℝ X) :
    Function.Bijective (FiniteFrame.frameOp ℝ X) :=
  ContinuousLinearMap.isUnit_iff_bijective.mp
    (FiniteFrame.isFrame_iff_isStrictlyPositive_frameOp.mp hX).isUnit

/-- For any finite frame `X`, the canonical dual frame elements equal `S⁻¹ X_i`. -/
theorem canonicalDual_eq_ringInverse_apply {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι] {X : ι → E}
    (hX : FiniteFrame.IsFrame ℝ X) (i : ι) :
    FiniteFrame.canonicalDual ℝ X i = Ring.inverse (FiniteFrame.frameOp ℝ X) (X i) := by
  have hsp : IsStrictlyPositive (FiniteFrame.frameOp ℝ X) :=
    FiniteFrame.isFrame_iff_isStrictlyPositive_frameOp.mp hX
  rw [FiniteFrame.canonicalDual_apply, ContinuousLinearMap.invSqrt_comp_invSqrt_eq_inv hsp]

/-- Canonical frame decomposition: `∑ i, ⟪x, X i⟫_ℝ • S⁻¹ (X i) = x`. -/
theorem canonical_frame_decomposition {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι] {X : ι → E}
    (hX : FiniteFrame.IsFrame ℝ X) (x : E) :
    ∑ i, ⟪x, X i⟫_ℝ • Ring.inverse (FiniteFrame.frameOp ℝ X) (X i) = x := by
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (hX.sum_inner_smul_canonicalDual x)
  rw [canonicalDual_eq_ringInverse_apply hX i, real_inner_comm]

/-- Left-inversion of the analysis map by synthesis with the canonical dual frame. -/
theorem synthesisMap_canonicalDual_analysisMap {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι] {X : ι → E}
    (hX : FiniteFrame.IsFrame ℝ X) (x : E) :
    TauCeti.synthesisMap ℝ (FiniteFrame.canonicalDual ℝ X) (TauCeti.analysisMap ℝ X x) = x := by
  rw [TauCeti.synthesisMap_apply]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (hX.sum_inner_smul_canonicalDual x)
  simp [TauCeti.analysisMap_apply]

end FrameAPI

/-! ### `α`-Rectifying Frames, Ball Injectivity, Normalization, and Bias-Radius Interplay -/

section AlphaRectifying

/-- A finite family `X : ι → E` is `α`-rectifying on `K : Set E` if for every `x ∈ K`, the
active sub-collection `subframe X (activeIndices X α x)` is a frame for `E`. -/
@[expose, nolint defsWithUnderscore]
def IsAlphaRectifying {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (X : ι → E) (α : ι → ℝ) (K : Set E) : Prop :=
  ∀ x ∈ K, FiniteFrame.IsFrame ℝ (subframe X (activeIndices X α x))

/-- Definitional equation for `IsAlphaRectifying`. -/
theorem isAlphaRectifying_def {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (X : ι → E) (α : ι → ℝ) (K : Set E) :
    IsAlphaRectifying X α K =
      (∀ x ∈ K, FiniteFrame.IsFrame ℝ (subframe X (activeIndices X α x))) := rfl

/-- Characterization of `IsAlphaRectifying`. -/
@[simp, grind =]
theorem isAlphaRectifying_iff {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] {X : ι → E} {α : ι → ℝ} {K : Set E} :
    IsAlphaRectifying X α K ↔
      ∀ x ∈ K, FiniteFrame.IsFrame ℝ (subframe X (activeIndices X α x)) := Iff.rfl

private lemma activeIndices_convex_comb_subset {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι] {X : ι → E} {α : ι → ℝ} {x y : E}
    (hxy : reluLayer X α x = reluLayer X α y) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    activeIndices X α ((1 - t) • x + t • y) ⊆ activeIndices X α x ∩ activeIndices X α y ∧
      ∀ i ∈ activeIndices X α x ∩ activeIndices X α y, ⟪x, X i⟫_ℝ = ⟪y, X i⟫_ℝ := by
  have heq_coord : ∀ i, relu (⟪x, X i⟫_ℝ - α i) = relu (⟪y, X i⟫_ℝ - α i) :=
    fun i ↦ congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hxy
  have hagree : ∀ i ∈ activeIndices X α x ∩ activeIndices X α y, ⟪x, X i⟫_ℝ = ⟪y, X i⟫_ℝ := by
    intro i hi
    rw [Finset.mem_inter, mem_activeIndices, mem_activeIndices] at hi
    have hrel := heq_coord i
    rw [relu_of_nonneg (sub_nonneg.mpr hi.1), relu_of_nonneg (sub_nonneg.mpr hi.2)] at hrel
    linarith
  refine ⟨fun i hi ↦ ?_, hagree⟩
  rw [mem_activeIndices, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hi
  rw [Finset.mem_inter, mem_activeIndices, mem_activeIndices]
  have hrel := heq_coord i
  rw [relu_apply, relu_apply] at hrel
  rcases lt_or_ge (α i) ⟪x, X i⟫_ℝ with hxgt | hxle
  · have hpos : 0 < max 0 (⟪y, X i⟫_ℝ - α i) := by
      rw [← hrel, max_eq_right (by linarith)]
      linarith
    have hygt : α i < ⟪y, X i⟫_ℝ := by
      by_contra hle
      rw [max_eq_left (sub_nonpos.mpr (not_lt.mp hle))] at hpos
      exact lt_irrefl 0 hpos
    exact ⟨hxgt.le, hygt.le⟩
  · have hzero : max 0 (⟪y, X i⟫_ℝ - α i) = 0 := by
      rw [← hrel, max_eq_left (sub_nonpos.mpr hxle)]
    have hyle : ⟪y, X i⟫_ℝ ≤ α i := by
      by_contra hgt
      have hgt' := not_le.mp hgt
      rw [max_eq_right (sub_pos.mpr hgt').le] at hzero
      linarith
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    exact ⟨by nlinarith, by nlinarith⟩

/-- If `X` is `α`-rectifying on a convex set `K`, then `reluLayer X α` is injective on `K`. -/
theorem IsAlphaRectifying.injOn_reluLayer {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] {X : ι → E} {α : ι → ℝ} {K : Set E}
    (hK : Convex ℝ K) (hrect : IsAlphaRectifying X α K) :
    Set.InjOn (reluLayer X α) K := by
  classical
  intro x hx y hy hxy
  let z : E := (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y
  have hz : z ∈ K := hK hx hy (by norm_num) (by norm_num) (by norm_num)
  have hcomb := activeIndices_convex_comb_subset hxy (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hframe_inter :
      FiniteFrame.IsFrame ℝ (subframe X (activeIndices X α x ∩ activeIndices X α y)) :=
    isFrame_subframe_mono hcomb.1 (hrect z hz)
  obtain ⟨A, B, hAB⟩ := FiniteFrame.isFrame_iff.mp hframe_inter
  have hlow := hAB.lower_bound (x - y)
  rw [sum_norm_inner_sq_subframe] at hlow
  have hsum0 : ∑ i ∈ activeIndices X α x ∩ activeIndices X α y, ‖⟪X i, x - y⟫_ℝ‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hcx : ⟪X i, x⟫_ℝ = ⟪x, X i⟫_ℝ := real_inner_comm _ _
    have hcy : ⟪X i, y⟫_ℝ = ⟪y, X i⟫_ℝ := real_inner_comm _ _
    rw [inner_sub_right, hcx, hcy, hcomb.2 i hi, sub_self, norm_zero, sq, mul_zero]
  rw [hsum0] at hlow
  have hsq0 : ‖x - y‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hlow hAB.pos_lower
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))))

/-- Specialization of ball injectivity to `Metric.closedBall 0 r`. -/
theorem IsAlphaRectifying.injOn_reluLayer_closedBall {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] {X : ι → E} {α : ι → ℝ} {r : ℝ}
    (hrect : IsAlphaRectifying X α (Metric.closedBall (0 : E) r)) :
    Set.InjOn (reluLayer X α) (Metric.closedBall (0 : E) r) :=
  hrect.injOn_reluLayer (convex_closedBall 0 r)

/-- Specialization of injectivity to `nonnegClosedBall ι' r`. -/
theorem IsAlphaRectifying.injOn_reluLayer_nonnegClosedBall {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {X : ι → EuclideanSpace ℝ ι'} {α : ι → ℝ} {r : ℝ}
    (hrect : IsAlphaRectifying X α (nonnegClosedBall ι' r)) :
    Set.InjOn (reluLayer X α) (nonnegClosedBall ι' r) :=
  hrect.injOn_reluLayer (convex_nonnegClosedBall ι' r)

/-- Specialization of injectivity to `nonnegOrthant ι'`. -/
theorem IsAlphaRectifying.injOn_reluLayer_nonnegOrthant {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {X : ι → EuclideanSpace ℝ ι'} {α : ι → ℝ}
    (hrect : IsAlphaRectifying X α (nonnegOrthant ι')) :
    Set.InjOn (reluLayer X α) (nonnegOrthant ι') :=
  hrect.injOn_reluLayer (convex_nonnegOrthant ι')

/-- Inclusiveness: decreasing the bias `α' ≤ α` preserves the `α`-rectifying property. -/
theorem IsAlphaRectifying.mono {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] {X : ι → E} {α α' : ι → ℝ} {K : Set E} (hα : ∀ i, α' i ≤ α i)
    (hrect : IsAlphaRectifying X α K) : IsAlphaRectifying X α' K := by
  intro x hx
  have hsub : activeIndices X α x ⊆ activeIndices X α' x := fun i hi ↦ by
    rw [mem_activeIndices] at hi ⊢
    exact (hα i).trans hi
  exact isFrame_subframe_mono hsub (hrect x hx)

/-- Antitonicity of `IsAlphaRectifying` in the domain `K`. -/
theorem IsAlphaRectifying.anti_set {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] {X : ι → E} {α : ι → ℝ} {K K' : Set E} (hKK' : K' ⊆ K)
    (hrect : IsAlphaRectifying X α K) : IsAlphaRectifying X α K' :=
  fun x hx ↦ hrect x (hKK' hx)

private lemma isFrame_subframe_smul_of_bounds {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : ι → E} {L : Finset ι} {c : ι → ℝ} {m M : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hc : ∀ i, m ≤ c i ^ 2 ∧ c i ^ 2 ≤ M)
    (hL : FiniteFrame.IsFrame ℝ (subframe X L)) :
    FiniteFrame.IsFrame ℝ (subframe (fun i ↦ c i • X i) L) := by
  obtain ⟨A, B, hAB⟩ := FiniteFrame.isFrame_iff.mp hL
  refine FiniteFrame.isFrame_iff.mpr ⟨m * A, max (m * A) (M * B),
    FiniteFrame.hasBounds_iff.mpr ⟨mul_pos hm hAB.pos_lower, le_max_left _ _, fun x ↦ ⟨?_, ?_⟩⟩⟩
  · have hlow := mul_le_mul_of_nonneg_left (hAB.lower_bound x) hm.le
    rw [sum_norm_inner_sq_subframe, Finset.mul_sum] at hlow
    rw [sum_norm_inner_sq_subframe]
    refine (by linarith : (m * A) * ‖x‖ ^ 2 ≤ ∑ i ∈ L, m * ‖⟪X i, x⟫_ℝ‖ ^ 2).trans ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [real_inner_smul_left, norm_mul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right (hc i).1 (sq_nonneg _)
  · have hupp := mul_le_mul_of_nonneg_left (hAB.upper_bound x) hM
    rw [sum_norm_inner_sq_subframe, Finset.mul_sum] at hupp
    rw [sum_norm_inner_sq_subframe]
    calc ∑ i ∈ L, ‖⟪c i • X i, x⟫_ℝ‖ ^ 2
        = ∑ i ∈ L, c i ^ 2 * ‖⟪X i, x⟫_ℝ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [real_inner_smul_left, norm_mul, Real.norm_eq_abs, mul_pow, sq_abs]
      _ ≤ ∑ i ∈ L, M * ‖⟪X i, x⟫_ℝ‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hc i).2 (sq_nonneg _)
      _ ≤ M * (B * ‖x‖ ^ 2) := hupp
      _ ≤ max (m * A) (M * B) * ‖x‖ ^ 2 := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- Repaired normalization scaling equivalence: normalizing frame elements by `‖X i‖⁻¹` scales
the bias vector by `‖X i‖⁻¹`, not `‖X i‖`. -/
theorem isAlphaRectifying_normalize_iff {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] {X : ι → E} {α : ι → ℝ} {K : Set E}
    (hX : ∀ i, X i ≠ 0) :
    IsAlphaRectifying X α K ↔
      IsAlphaRectifying (fun i ↦ ‖X i‖⁻¹ • X i) (fun i ↦ ‖X i‖⁻¹ * α i) K := by
  have hact : ∀ x : E,
      activeIndices (fun i ↦ ‖X i‖⁻¹ • X i) (fun i ↦ ‖X i‖⁻¹ * α i) x =
        activeIndices X α x := fun x ↦ by
    ext i
    rw [mem_activeIndices, mem_activeIndices, real_inner_smul_right]
    exact mul_le_mul_iff_right₀ (inv_pos.mpr (norm_pos_iff.mpr (hX i)))
  let m₁ : ℝ := (∑ j : ι, ‖X j‖ ^ 2 + 1)⁻¹
  let M₁ : ℝ := ∑ j : ι, (‖X j‖⁻¹) ^ 2 + 1
  have hm₁ : 0 < m₁ := inv_pos.mpr (by positivity)
  have hM₁ : 0 < M₁ := by positivity
  have hc₁ : ∀ i, m₁ ≤ (‖X i‖⁻¹) ^ 2 ∧ (‖X i‖⁻¹) ^ 2 ≤ M₁ := fun i ↦ by
    have hsq : 0 < ‖X i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hX i))
    have hle1 : ‖X i‖ ^ 2 ≤ ∑ j : ι, ‖X j‖ ^ 2 + 1 :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖X j‖) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right zero_le_one)
    have hle2 : (‖X i‖⁻¹) ^ 2 ≤ ∑ j : ι, (‖X j‖⁻¹) ^ 2 + 1 :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖X j‖⁻¹) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right zero_le_one)
    exact ⟨by rw [inv_pow]; exact inv_anti₀ hsq hle1, hle2⟩
  refine ⟨fun hrect x hx ↦ ?_, fun hrect x hx ↦ ?_⟩
  · rw [hact x]
    exact isFrame_subframe_smul_of_bounds hm₁ hM₁.le hc₁ (hrect x hx)
  · have hfx := hrect x hx
    rw [hact x] at hfx
    have hsub : subframe X (activeIndices X α x) =
        subframe (fun i ↦ ‖X i‖ • (‖X i‖⁻¹ • X i)) (activeIndices X α x) := by
      funext i
      simp [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hX i.1))]
    rw [hsub]
    have hc₂ : ∀ i, M₁⁻¹ ≤ ‖X i‖ ^ 2 ∧ ‖X i‖ ^ 2 ≤ m₁⁻¹ := fun i ↦ by
      have hinvpos : 0 < (‖X i‖⁻¹) ^ 2 := sq_pos_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hX i)))
      rw [show ‖X i‖ ^ 2 = ((‖X i‖⁻¹) ^ 2)⁻¹ by rw [inv_pow, inv_inv]]
      exact ⟨inv_anti₀ hinvpos (hc₁ i).2, inv_anti₀ hm₁ (hc₁ i).1⟩
    exact isFrame_subframe_smul_of_bounds (inv_pos.mpr hM₁) (inv_nonneg.mpr hm₁.le) hc₂ hfx

private lemma empty_subframe_not_isFrame {ι : Type*} (X : ι → EuclideanSpace ℝ (Fin 1)) :
    ¬ FiniteFrame.IsFrame ℝ (subframe X ∅) := by
  intro hfr
  obtain ⟨A, B, hAB⟩ := FiniteFrame.isFrame_iff.mp hfr
  have hlow := hAB.lower_bound (WithLp.toLp 2 ![1])
  rw [sum_norm_inner_sq_subframe, Finset.sum_empty] at hlow
  have hn1 : ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  rw [hn1, mul_one] at hlow
  linarith [hAB.pos_lower]

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` refuting the scaling `α_i * ‖X i‖`. -/
theorem normalization_scaling_counterexample :
    ∃ (X : Fin 1 → EuclideanSpace ℝ (Fin 1)) (α : Fin 1 → ℝ),
      (∀ i, X i ≠ 0) ∧ FiniteFrame.IsFrame ℝ X ∧
        IsAlphaRectifying X α (Metric.closedBall 0 1) ∧
        ¬ IsAlphaRectifying (fun i ↦ ‖X i‖⁻¹ • X i) (fun i ↦ α i * ‖X i‖)
          (Metric.closedBall 0 1) := by
  let X : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![2⁻¹]
  let α : Fin 1 → ℝ := fun _ ↦ -(2 : ℝ)⁻¹
  have hnorm : ∀ i, ‖X i‖ = 2⁻¹ := fun _ ↦ by rw [EuclideanSpace.norm_eq]; simp [X]
  have hXne : ∀ i, X i ≠ 0 := fun i h ↦ by
    have hn := hnorm i
    rw [h, norm_zero] at hn
    norm_num at hn
  have hX_bounds : ∀ L : Finset (Fin 1), (0 : Fin 1) ∈ L →
      FiniteFrame.IsFrame ℝ (subframe X L) := fun L h0L ↦ by
    refine FiniteFrame.isFrame_iff.mpr ⟨4⁻¹, 4⁻¹, FiniteFrame.hasBounds_iff.mpr
      ⟨by norm_num, le_rfl, fun x ↦ ?_⟩⟩
    have hL : L = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦ by fin_cases i; exact h0L
    rw [hL, sum_norm_inner_sq_subframe, Fin.sum_univ_one]
    have hsq : ‖⟪X 0, x⟫_ℝ‖ ^ 2 = 4⁻¹ * ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, Fin.sum_univ_one]
      simp only [X, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
      ring
    rw [hsq]
    exact ⟨le_rfl, le_rfl⟩
  have hX_frame : FiniteFrame.IsFrame ℝ X :=
    (isFrame_subframe_univ_iff X).mp (hX_bounds Finset.univ (Finset.mem_univ 0))
  have hrect : IsAlphaRectifying X α (Metric.closedBall 0 1) := by
    intro x hx
    refine hX_bounds (activeIndices X α x) ?_
    rw [mem_closedBall_zero_iff] at hx
    rw [mem_activeIndices]
    have hx0 : |x 0| ≤ 1 := by
      have hsq : |x 0| ^ 2 ≤ 1 ^ 2 := by
        calc |x 0| ^ 2 = ‖x‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
          _ ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
      exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp hsq
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one]
    simp only [X, α, Matrix.cons_val_zero]
    linarith [(abs_le.mp hx0).1]
  refine ⟨X, α, hXne, hX_frame, hrect, fun hbad ↦ ?_⟩
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
  have hx₀ : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]; simp [x₀]
  have hfr := hbad x₀ hx₀
  have hemp : activeIndices (fun i ↦ ‖X i‖⁻¹ • X i) (fun i ↦ α i * ‖X i‖) x₀ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    fin_cases i
    rw [mem_activeIndices, hnorm 0, real_inner_smul_right] at hi
    have hdot : ⟪x₀, X 0⟫_ℝ = -(2 : ℝ)⁻¹ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one]
      simp [x₀, X]
    rw [hdot] at hi
    simp only [α] at hi
    norm_num at hi
  rw [hemp] at hfr
  exact empty_subframe_not_isFrame _ hfr

/-- Any unit-norm frame `X` is `(-r)`-rectifying on `Metric.closedBall 0 r`. -/
theorem isAlphaRectifying_neg_radius_closedBall {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] {X : ι → E} {r : ℝ} (hr : 0 ≤ r)
    (hX : FiniteFrame.IsFrame ℝ X) (hunit : ∀ i, ‖X i‖ = 1) :
    IsAlphaRectifying X (fun _ ↦ -r) (Metric.closedBall 0 r) := by
  intro x hx
  rw [mem_closedBall_zero_iff] at hx
  have huniv : activeIndices X (fun _ ↦ -r) x = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro i
    rw [mem_activeIndices]
    have hcs : |⟪x, X i⟫_ℝ| ≤ r := by
      calc |⟪x, X i⟫_ℝ| = ‖⟪x, X i⟫_ℝ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖x‖ * ‖X i‖ := norm_inner_le_norm x (X i)
        _ ≤ r * 1 := mul_le_mul hx (hunit i).le (norm_nonneg _) hr
        _ = r := mul_one r
    exact (abs_le.mp hcs).1
  rw [huniv]
  exact (isFrame_subframe_univ_iff X).mpr hX

private lemma mem_activeIndices_of_card_eq_finrank {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] {X : ι → E} {α : ι → ℝ}
    {x : E} (hcard : Fintype.card ι = finrank ℝ E)
    (hframe : FiniteFrame.IsFrame ℝ (subframe X (activeIndices X α x))) (i : ι) :
    i ∈ activeIndices X α x := by
  classical
  by_contra hi
  have hsub : activeIndices X α x ⊆ Finset.univ.erase i := fun j hj ↦
    Finset.mem_erase.mpr ⟨fun hji ↦ hi (hji ▸ hj), Finset.mem_univ j⟩
  have hcard_lt : (activeIndices X α x).card < finrank ℝ E := by
    calc (activeIndices X α x).card ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
      _ = Fintype.card ι - 1 := Finset.card_erase_of_mem (Finset.mem_univ i)
      _ < Fintype.card ι := Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨i⟩) one_pos
      _ = finrank ℝ E := hcard
  have hspan : Submodule.span ℝ (Set.range (subframe X (activeIndices X α x))) = ⊤ :=
    FiniteFrame.isFrame_iff_span_range_eq_top.mp hframe
  have hle : finrank ℝ E ≤ (activeIndices X α x).card := by
    calc finrank ℝ E
        = finrank ℝ (⊤ : Submodule ℝ E) := (finrank_top ℝ E).symm
      _ = finrank ℝ (Submodule.span ℝ (Set.range (subframe X (activeIndices X α x)))) := by
          rw [hspan]
      _ ≤ Fintype.card (activeIndices X α x) :=
          finrank_range_le_card (subframe X (activeIndices X α x))
      _ = (activeIndices X α x).card := Fintype.card_coe (activeIndices X α x)
  omega

/-- For a unit-norm basis (`Fintype.card ι = finrank ℝ E`), `X` is `α`-rectifying on
`Metric.closedBall 0 r` (`0 < r`) if and only if `α i ≤ -r` for all `i`. -/
theorem isAlphaRectifying_basis_closedBall_iff {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] {X : ι → E} {α : ι → ℝ}
    {r : ℝ} (hr : 0 < r) (hcard : Fintype.card ι = finrank ℝ E)
    (hX : FiniteFrame.IsFrame ℝ X) (hunit : ∀ i, ‖X i‖ = 1) :
    IsAlphaRectifying X α (Metric.closedBall 0 r) ↔ ∀ i, α i ≤ -r := by
  refine ⟨fun hrect i ↦ ?_, fun hle ↦
    (isAlphaRectifying_neg_radius_closedBall hr.le hX hunit).mono hle⟩
  let x : E := (-r) • X i
  have hx : x ∈ Metric.closedBall (0 : E) r := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hr, hunit i,
      mul_one]
  have him : i ∈ activeIndices X α x :=
    mem_activeIndices_of_card_eq_finrank hcard (hrect x hx) i
  rw [mem_activeIndices, real_inner_smul_left, real_inner_self_eq_norm_sq, hunit i, one_pow,
    mul_one] at him
  exact him

/-- A unit-norm basis in positive finite dimension is never `α`-rectifying on `Set.univ`. -/
theorem not_isAlphaRectifying_univ_of_basis {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] {X : ι → E} {α : ι → ℝ}
    (hpos : 0 < finrank ℝ E) (hcard : Fintype.card ι = finrank ℝ E)
    (hunit : ∀ i, ‖X i‖ = 1) :
    ¬ IsAlphaRectifying X α Set.univ := by
  intro hrect
  have hcard_pos : 0 < Fintype.card ι := by omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hcard_pos
  let r : ℝ := max 1 (1 - α i)
  have hlt : -r < α i := by
    have h1 : 1 - α i ≤ r := le_max_right 1 (1 - α i)
    linarith
  have him : i ∈ activeIndices X α ((-r) • X i) :=
    mem_activeIndices_of_card_eq_finrank hcard (hrect ((-r) • X i) (Set.mem_univ _)) i
  rw [mem_activeIndices, real_inner_smul_left, real_inner_self_eq_norm_sq, hunit i, one_pow,
    mul_one] at him
  linarith

/-- The standard basis of `EuclideanSpace ℝ (Fin n)` is `0`-rectifying on `nonnegOrthant (Fin n)`.
-/
theorem isAlphaRectifying_stdBasis_nonnegOrthant (n : ℕ) :
    IsAlphaRectifying (EuclideanSpace.basisFun (Fin n) ℝ) (0 : Fin n → ℝ)
      (nonnegOrthant (Fin n)) := by
  intro x hx
  have huniv :
      activeIndices (EuclideanSpace.basisFun (Fin n) ℝ) (0 : Fin n → ℝ) x = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro i
    rw [mem_activeIndices, Pi.zero_apply, real_inner_comm,
      ← (EuclideanSpace.basisFun (Fin n) ℝ).repr_apply_apply x i]
    exact hx i
  rw [huniv, isFrame_subframe_univ_iff]
  exact (FiniteFrame.isParseval_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ)).isFrame

/-- The standard basis of `EuclideanSpace ℝ (Fin n)` is `0`-rectifying on
`nonnegClosedBall (Fin n) r`. -/
theorem isAlphaRectifying_stdBasis_nonnegClosedBall (n : ℕ) (r : ℝ) :
    IsAlphaRectifying (EuclideanSpace.basisFun (Fin n) ℝ) (0 : Fin n → ℝ)
      (nonnegClosedBall (Fin n) r) :=
  (isAlphaRectifying_stdBasis_nonnegOrthant n).anti_set (nonnegClosedBall_subset_nonnegOrthant _ _)

private lemma activeIndices_smul_eq_inv {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] (X : ι → E) (α : ι → ℝ) {r : ℝ} (hr : 0 < r) (x : E) :
    activeIndices X (r • α) x = activeIndices X α (r⁻¹ • x) := by
  ext i
  rw [mem_activeIndices, mem_activeIndices, Pi.smul_apply, smul_eq_mul, real_inner_smul_left]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left h (inv_pos.mpr hr).le
    rwa [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at hmul
  · have hmul := mul_le_mul_of_nonneg_left h hr.le
    rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at hmul

private lemma activeIndices_smul_smul {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] (X : ι → E) (α : ι → ℝ) {r : ℝ} (hr : 0 < r) (y : E) :
    activeIndices X (r • α) (r • y) = activeIndices X α y := by
  rw [activeIndices_smul_eq_inv X α hr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- Repaired radius scaling on closed balls: for `0 < r`, `X` is `α`-rectifying on
`Metric.closedBall 0 1` if and only if `X` is `(r • α)`-rectifying on `Metric.closedBall 0 r`. -/
theorem isAlphaRectifying_smul_closedBall_iff {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] {X : ι → E} {α : ι → ℝ} {r : ℝ} (hr : 0 < r) :
    IsAlphaRectifying X α (Metric.closedBall 0 1) ↔
      IsAlphaRectifying X (r • α) (Metric.closedBall 0 r) := by
  refine ⟨fun hrect x hx ↦ ?_, fun hrect y hy ↦ ?_⟩
  · have hx1 : r⁻¹ • x ∈ Metric.closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff] at hx ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      calc r⁻¹ * ‖x‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hx (inv_pos.mpr hr).le
        _ = 1 := inv_mul_cancel₀ hr.ne'
    rw [activeIndices_smul_eq_inv X α hr]
    exact hrect (r⁻¹ • x) hx1
  · have hyr : r • y ∈ Metric.closedBall (0 : E) r := by
      rw [mem_closedBall_zero_iff] at hy ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      calc r * ‖y‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hy hr.le
        _ = r := mul_one r
    have hfr := hrect (r • y) hyr
    rwa [activeIndices_smul_smul X α hr] at hfr

/-- Repaired radius scaling on nonnegative closed balls: for `0 < r`, `X` is `α`-rectifying on
`nonnegClosedBall ι' 1` if and only if `X` is `(r • α)`-rectifying on `nonnegClosedBall ι' r`. -/
theorem isAlphaRectifying_smul_nonnegClosedBall_iff {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {X : ι → EuclideanSpace ℝ ι'} {α : ι → ℝ} {r : ℝ} (hr : 0 < r) :
    IsAlphaRectifying X α (nonnegClosedBall ι' 1) ↔
      IsAlphaRectifying X (r • α) (nonnegClosedBall ι' r) := by
  refine ⟨fun hrect x hx ↦ ?_, fun hrect y hy ↦ ?_⟩
  · rw [mem_nonnegClosedBall] at hx
    have hx1 : r⁻¹ • x ∈ nonnegClosedBall ι' 1 := by
      rw [mem_nonnegClosedBall, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      refine ⟨?_, fun i ↦ mul_nonneg (inv_pos.mpr hr).le (hx.2 i)⟩
      calc r⁻¹ * ‖x‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hx.1 (inv_pos.mpr hr).le
        _ = 1 := inv_mul_cancel₀ hr.ne'
    rw [activeIndices_smul_eq_inv X α hr]
    exact hrect (r⁻¹ • x) hx1
  · rw [mem_nonnegClosedBall] at hy
    have hyr : r • y ∈ nonnegClosedBall ι' r := by
      rw [mem_nonnegClosedBall, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      refine ⟨?_, fun i ↦ mul_nonneg hr.le (hy.2 i)⟩
      calc r * ‖y‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hy.1 hr.le
        _ = r := mul_one r
    have hfr := hrect (r • y) hyr
    rwa [activeIndices_smul_smul X α hr] at hfr

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` refuting the inverse scaling `r⁻¹ • α` on
`Metric.closedBall 0 2`. -/
theorem radius_scaling_counterexample :
    ∃ (X : Fin 1 → EuclideanSpace ℝ (Fin 1)) (α : Fin 1 → ℝ) (r : ℝ),
      0 < r ∧ FiniteFrame.IsFrame ℝ X ∧ (∀ i, ‖X i‖ = 1) ∧
        IsAlphaRectifying X α (Metric.closedBall 0 1) ∧
        ¬ IsAlphaRectifying X (r⁻¹ • α) (Metric.closedBall 0 r) := by
  let X : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
  let α : Fin 1 → ℝ := fun _ ↦ -1
  let r : ℝ := 2
  have hunit : ∀ i, ‖X i‖ = 1 := fun _ ↦ by rw [EuclideanSpace.norm_eq]; simp [X]
  have hX_frame : FiniteFrame.IsFrame ℝ X := by
    refine FiniteFrame.isFrame_iff.mpr ⟨1, 1, FiniteFrame.hasBounds_iff.mpr
      ⟨one_pos, le_rfl, fun x ↦ ?_⟩⟩
    have hsq : ∑ i : Fin 1, ‖⟪X i, x⟫_ℝ‖ ^ 2 = 1 * ‖x‖ ^ 2 := by
      rw [Fin.sum_univ_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one]
      simp [X]
    rw [hsq]
    exact ⟨le_rfl, le_rfl⟩
  have hrect : IsAlphaRectifying X α (Metric.closedBall 0 1) :=
    isAlphaRectifying_neg_radius_closedBall zero_le_one hX_frame hunit
  refine ⟨X, α, r, by norm_num, hX_frame, hunit, hrect, fun hbad ↦ ?_⟩
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-2]
  have hx₀ : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r := by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]; simp [x₀, r]
  have hfr := hbad x₀ hx₀
  have hemp : activeIndices X (r⁻¹ • α) x₀ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    fin_cases i
    rw [mem_activeIndices, Pi.smul_apply, smul_eq_mul] at hi
    have hdot : ⟪x₀, X 0⟫_ℝ = -2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one]
      simp [x₀, X]
    rw [hdot] at hi
    simp only [α, r] at hi
    norm_num at hi
  rw [hemp] at hfr
  exact empty_subframe_not_isFrame _ hfr

end AlphaRectifying

/-! ### Optimal Upper Frame Bounds, Repaired Image-Ball Estimates, and Counterexamples -/

section RepairedImageLemma

/-- Optimal upper frame bound (largest eigenvalue of the frame operator) of `subframe X L` in
positive finite dimension `0 < finrank ℝ E`. -/
@[expose, nolint defsWithUnderscore]
def optimalUpperBound {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ι → E) (L : Finset ι) (hn0 : 0 < finrank ℝ E) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn0⟩⟩)
    ((FiniteFrame.isSelfAdjoint_frameOp (𝕜 := ℝ) (subframe X L)).isSymmetric.eigenvalues
      (rfl : finrank ℝ E = finrank ℝ E))

/-- Definitional equation for `optimalUpperBound`. -/
theorem optimalUpperBound_def {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ι → E) (L : Finset ι) (hn0 : 0 < finrank ℝ E) :
    optimalUpperBound X L hn0 =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn0⟩⟩)
        ((FiniteFrame.isSelfAdjoint_frameOp (𝕜 := ℝ) (subframe X L)).isSymmetric.eigenvalues
          (rfl : finrank ℝ E = finrank ℝ E)) := rfl

/-- `optimalUpperBound X L hn0 ≤ B` if and only if `B` is an upper frame bound for
`subframe X L`. -/
theorem optimalUpperBound_le_iff {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ι → E) (L : Finset ι) (hn0 : 0 < finrank ℝ E) (B : ℝ) :
    optimalUpperBound X L hn0 ≤ B ↔ ∀ y : E, ∑ i ∈ L, ‖⟪X i, y⟫_ℝ‖ ^ 2 ≤ B * ‖y‖ ^ 2 := by
  rw [optimalUpperBound_def,
    ← ContinuousLinearMap.le_smul_one_iff_sup'_eigenvalues_le
      (FiniteFrame.isSelfAdjoint_frameOp (𝕜 := ℝ) (subframe X L)) rfl hn0,
    ContinuousLinearMap.le_smul_one_iff_upperFormBoundOn
      (FiniteFrame.isSelfAdjoint_frameOp (𝕜 := ℝ) (subframe X L)),
    ContinuousLinearMap.upperFormBoundOn_iff]
  simp only [Submodule.mem_top, forall_true_left, FiniteFrame.re_inner_frameOp_self,
    sum_norm_inner_sq_subframe]

/-- Every vector satisfies the quadratic upper bound with constant `optimalUpperBound X L hn0`. -/
theorem sum_norm_inner_sq_le_optimalUpperBound {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (X : ι → E) (L : Finset ι)
    (hn0 : 0 < finrank ℝ E) (y : E) :
    ∑ i ∈ L, ‖⟪X i, y⟫_ℝ‖ ^ 2 ≤ optimalUpperBound X L hn0 * ‖y‖ ^ 2 :=
  (optimalUpperBound_le_iff X L hn0 (optimalUpperBound X L hn0)).mp le_rfl y

/-- `optimalUpperBound X L hn0` is nonnegative. -/
theorem optimalUpperBound_nonneg {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ι → E) (L : Finset ι) (hn0 : 0 < finrank ℝ E) :
    0 ≤ optimalUpperBound X L hn0 := by
  set b := (FiniteFrame.isSelfAdjoint_frameOp (𝕜 := ℝ) (subframe X L)).isSymmetric.eigenvectorBasis
    (rfl : finrank ℝ E = finrank ℝ E)
  have hle := sum_norm_inner_sq_le_optimalUpperBound X L hn0 (b ⟨0, hn0⟩)
  rw [b.orthonormal.norm_eq_one ⟨0, hn0⟩, one_pow, mul_one] at hle
  exact (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hle

/-- If `subframe X L` is a frame, `optimalUpperBound X L hn0` serves as an optimal upper bound. -/
theorem isFrame_subframe_hasBounds_optimalUpperBound {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : ι → E} {L : Finset ι}
    (hn0 : 0 < finrank ℝ E) (hL : FiniteFrame.IsFrame ℝ (subframe X L)) :
    ∃ A : ℝ, 0 < A ∧
      FiniteFrame.HasBounds ℝ A (optimalUpperBound X L hn0) (subframe X L) ∧
      ∀ A' B' : ℝ, FiniteFrame.HasBounds ℝ A' B' (subframe X L) →
        optimalUpperBound X L hn0 ≤ B' := by
  obtain ⟨A, B, hAB⟩ := FiniteFrame.isFrame_iff.mp hL
  have hne : (Finset.univ : Finset (Fin (finrank ℝ E))).Nonempty := ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
  have hle : A ≤ optimalUpperBound X L hn0 := by
    have hle_eig := ((FiniteFrame.hasBounds_iff_le_inf'_and_sup'_le_eigenvalues
      (Φ := subframe X L) (rfl : finrank ℝ E = finrank ℝ E) hn0).mp hAB).2.1
    have hinf_sup : Finset.univ.inf' hne
        ((FiniteFrame.isSelfAdjoint_frameOp (𝕜 := ℝ) (subframe X L)).isSymmetric.eigenvalues rfl) ≤
        optimalUpperBound X L hn0 :=
      (Finset.inf'_le _ (Finset.mem_univ (⟨0, hn0⟩ : Fin (finrank ℝ E)))).trans
        (Finset.le_sup' _ (Finset.mem_univ (⟨0, hn0⟩ : Fin (finrank ℝ E))))
    exact hle_eig.trans hinf_sup
  refine ⟨min A (optimalUpperBound X L hn0),
    lt_min hAB.pos_lower (hAB.pos_lower.trans_le hle), ?_, fun A' B' hAB' ↦ ?_⟩
  · refine FiniteFrame.hasBounds_iff.mpr
      ⟨lt_min hAB.pos_lower (hAB.pos_lower.trans_le hle), min_le_right _ _, fun x ↦ ⟨?_, ?_⟩⟩
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hAB.lower_bound x)
    · rw [sum_norm_inner_sq_subframe]
      exact sum_norm_inner_sq_le_optimalUpperBound X L hn0 x
  · exact (optimalUpperBound_le_iff X L hn0 B').mpr fun y ↦ by
      rw [← sum_norm_inner_sq_subframe]
      exact hAB'.upper_bound y

/-- Finite set of all active index subsets `activeIndices X α x` realized on `K`. -/
@[expose, nolint defsWithUnderscore]
def realizedActiveSubsets {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (X : ι → E) (α : ι → ℝ) (K : Set E) : Finset (Finset ι) := by
  classical
  exact Finset.univ.filter fun L ↦ ∃ x ∈ K, activeIndices X α x = L

/-- Membership characterization for `realizedActiveSubsets`. -/
@[simp, grind =]
theorem mem_realizedActiveSubsets {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] {X : ι → E} {α : ι → ℝ} {K : Set E} {L : Finset ι} :
    L ∈ realizedActiveSubsets X α K ↔ ∃ x ∈ K, activeIndices X α x = L := by
  classical
  simp [realizedActiveSubsets]

/-- `realizedActiveSubsets X α K` is nonempty whenever `K` is nonempty. -/
theorem realizedActiveSubsets_nonempty {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] (X : ι → E) (α : ι → ℝ) {K : Set E} (hK : K.Nonempty) :
    (realizedActiveSubsets X α K).Nonempty := by
  obtain ⟨x, hx⟩ := hK
  exact ⟨activeIndices X α x, mem_realizedActiveSubsets.mpr ⟨x, hx, rfl⟩⟩

/-- The maximum of the optimal upper frame bounds of `subframe X (activeIndices X α x)` over all
`x ∈ K` (computed over the finite nonempty collection of realized active subsets). -/
@[expose, nolint defsWithUnderscore]
def maxOptimalUpperBound {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (X : ι → E) (α : ι → ℝ) (K : Set E)
    (hK : K.Nonempty) (hn0 : 0 < finrank ℝ E) : ℝ :=
  (realizedActiveSubsets X α K).sup' (realizedActiveSubsets_nonempty X α hK)
    fun L ↦ optimalUpperBound X L hn0

/-- Definitional equation for `maxOptimalUpperBound`. -/
theorem maxOptimalUpperBound_def {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (X : ι → E) (α : ι → ℝ) (K : Set E)
    (hK : K.Nonempty) (hn0 : 0 < finrank ℝ E) :
    maxOptimalUpperBound X α K hK hn0 =
      (realizedActiveSubsets X α K).sup' (realizedActiveSubsets_nonempty X α hK)
        fun L ↦ optimalUpperBound X L hn0 := rfl

/-- `maxOptimalUpperBound X α K hK hn0` is nonnegative. -/
theorem maxOptimalUpperBound_nonneg {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (X : ι → E) (α : ι → ℝ) (K : Set E)
    (hK : K.Nonempty) (hn0 : 0 < finrank ℝ E) :
    0 ≤ maxOptimalUpperBound X α K hK hn0 := by
  obtain ⟨x, hx⟩ := hK
  have hmem : activeIndices X α x ∈ realizedActiveSubsets X α K :=
    mem_realizedActiveSubsets.mpr ⟨x, hx, rfl⟩
  exact (optimalUpperBound_nonneg X (activeIndices X α x) hn0).trans
    (Finset.le_sup' (fun L ↦ optimalUpperBound X L hn0) hmem)

/-- Every `x ∈ K` satisfies the active-subframe upper bound with constant
`maxOptimalUpperBound X α K hK hn0`. -/
theorem sum_norm_inner_sq_le_maxOptimalUpperBound {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] (X : ι → E) (α : ι → ℝ)
    (K : Set E) (hK : K.Nonempty) (hn0 : 0 < finrank ℝ E) {x : E} (hx : x ∈ K) (y : E) :
    ∑ i ∈ activeIndices X α x, ‖⟪X i, y⟫_ℝ‖ ^ 2 ≤
      maxOptimalUpperBound X α K hK hn0 * ‖y‖ ^ 2 := by
  have hmem : activeIndices X α x ∈ realizedActiveSubsets X α K :=
    mem_realizedActiveSubsets.mpr ⟨x, hx, rfl⟩
  have hle : optimalUpperBound X (activeIndices X α x) hn0 ≤ maxOptimalUpperBound X α K hK hn0 :=
    Finset.le_sup' (fun L ↦ optimalUpperBound X L hn0) hmem
  exact (sum_norm_inner_sq_le_optimalUpperBound X (activeIndices X α x) hn0 y).trans
    (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖y‖))

/-- Characterization of `maxOptimalUpperBound X α K hK hn0 ≤ B`. -/
theorem maxOptimalUpperBound_le_iff {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (X : ι → E) (α : ι → ℝ) (K : Set E)
    (hK : K.Nonempty) (hn0 : 0 < finrank ℝ E) (B : ℝ) :
    maxOptimalUpperBound X α K hK hn0 ≤ B ↔
      ∀ x ∈ K, ∀ y : E, ∑ i ∈ activeIndices X α x, ‖⟪X i, y⟫_ℝ‖ ^ 2 ≤ B * ‖y‖ ^ 2 := by
  rw [maxOptimalUpperBound_def, Finset.sup'_le_iff]
  refine ⟨fun h x hx y ↦ ?_, fun h L hL ↦ ?_⟩
  · exact (optimalUpperBound_le_iff X (activeIndices X α x) hn0 B).mp
      (h _ (mem_realizedActiveSubsets.mpr ⟨x, hx, rfl⟩)) y
  · obtain ⟨x, hx, rfl⟩ := mem_realizedActiveSubsets.mp hL
    exact (optimalUpperBound_le_iff X (activeIndices X α x) hn0 B).mpr (h x hx)

/-- `maxOptimalUpperBound` is attained at some `x ∈ K`. -/
theorem exists_mem_optimalUpperBound_eq_maxOptimalUpperBound {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] (X : ι → E) (α : ι → ℝ)
    (K : Set E) (hK : K.Nonempty) (hn0 : 0 < finrank ℝ E) :
    ∃ x ∈ K, optimalUpperBound X (activeIndices X α x) hn0 =
      maxOptimalUpperBound X α K hK hn0 := by
  obtain ⟨L, hL, hLeq⟩ := Finset.exists_mem_eq_sup' (realizedActiveSubsets_nonempty X α hK)
    fun L ↦ optimalUpperBound X L hn0
  obtain ⟨x, hx, rfl⟩ := mem_realizedActiveSubsets.mp hL
  exact ⟨x, hx, hLeq.symm⟩

/-- Any global upper frame bound `B` for `X` dominates `maxOptimalUpperBound X α K hK hn0`. -/
theorem maxOptimalUpperBound_le_of_upperBound {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] {X : ι → E} (α : ι → ℝ)
    (K : Set E) (hK : K.Nonempty) (hn0 : 0 < finrank ℝ E) {B : ℝ}
    (hB : ∀ y : E, ∑ i, ‖⟪X i, y⟫_ℝ‖ ^ 2 ≤ B * ‖y‖ ^ 2) :
    maxOptimalUpperBound X α K hK hn0 ≤ B := by
  refine (maxOptimalUpperBound_le_iff X α K hK hn0 B).mpr fun x _ y ↦ ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun _ _ _ ↦ sq_nonneg _).trans (hB y)

/-- Image-ball estimate when all biases are nonnegative (`∀ i, 0 ≤ α i`):
`reluLayer X α` maps `K ⊆ Metric.closedBall 0 r` into `nonnegClosedBall ι (r * √B₀)`. -/
theorem reluLayer_mapsTo_nonnegClosedBall_of_nonneg {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] {X : ι → E} {α : ι → ℝ} {K : Set E} {r B₀ : ℝ}
    (hr : 0 ≤ r) (hB₀ : 0 ≤ B₀) (hα : ∀ i, 0 ≤ α i) (hK : K ⊆ Metric.closedBall 0 r)
    (hbound : ∀ x ∈ K, ∑ i ∈ activeIndices X α x, ‖⟪X i, x⟫_ℝ‖ ^ 2 ≤ B₀ * ‖x‖ ^ 2) :
    Set.MapsTo (reluLayer X α) K (nonnegClosedBall ι (r * √B₀)) := by
  classical
  intro x hx
  rw [mem_nonnegClosedBall]
  refine ⟨?_, reluLayer_nonneg X α x⟩
  have hxball : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp (hK hx)
  have hsq : ‖reluLayer X α x‖ ^ 2 ≤ (r * √B₀) ^ 2 := by
    rw [norm_sq_reluLayer]
    have hsplit : ∑ i, relu (⟪x, X i⟫_ℝ - α i) ^ 2 ≤
        ∑ i ∈ activeIndices X α x, ‖⟪X i, x⟫_ℝ‖ ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ activeIndices X α x)]
      have hinactive :
          ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ activeIndices X α x),
            relu (⟪x, X i⟫_ℝ - α i) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_filter, mem_activeIndices, not_le] at hi
        rw [relu_of_nonpos (sub_nonpos.mpr hi.2.le), sq, mul_zero]
      rw [hinactive, add_zero, show Finset.univ.filter (fun i ↦ i ∈ activeIndices X α x) =
          activeIndices X α x by ext i; simp]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [mem_activeIndices] at hi
      rw [relu_of_nonneg (sub_nonneg.mpr hi), Real.norm_eq_abs, sq_abs,
        show ⟪X i, x⟫_ℝ = ⟪x, X i⟫_ℝ from real_inner_comm _ _]
      exact pow_le_pow_left₀ (sub_nonneg.mpr hi) (sub_le_self _ (hα i)) 2
    calc ∑ i, relu (⟪x, X i⟫_ℝ - α i) ^ 2
        ≤ ∑ i ∈ activeIndices X α x, ‖⟪X i, x⟫_ℝ‖ ^ 2 := hsplit
      _ ≤ B₀ * ‖x‖ ^ 2 := hbound x hx
      _ ≤ B₀ * r ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxball 2) hB₀
      _ = (r * √B₀) ^ 2 := by rw [mul_pow, Real.sq_sqrt hB₀, mul_comm]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (Real.sqrt_nonneg B₀))).mp hsq

/-- Specialization of the nonnegative-bias image-ball estimate to `maxOptimalUpperBound`. -/
theorem reluLayer_mapsTo_nonnegClosedBall_of_nonneg_maxOptimalUpperBound {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    {X : ι → E} {α : ι → ℝ} {K : Set E} {r : ℝ} (hr : 0 ≤ r) (hK_ne : K.Nonempty)
    (hn0 : 0 < finrank ℝ E) (hα : ∀ i, 0 ≤ α i) (hK : K ⊆ Metric.closedBall 0 r) :
    Set.MapsTo (reluLayer X α) K
      (nonnegClosedBall ι (r * √(maxOptimalUpperBound X α K hK_ne hn0))) :=
  reluLayer_mapsTo_nonnegClosedBall_of_nonneg hr
    (maxOptimalUpperBound_nonneg X α K hK_ne hn0) hα hK
    fun x hx ↦ sum_norm_inner_sq_le_maxOptimalUpperBound X α K hK_ne hn0 hx x

private lemma reluLayer_coord_le_abs_add_relu_neg {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : ι → E) (α : ι → ℝ) (x : E) (i : ι) :
    reluLayer X α x i ≤ |⟪X i, x⟫_ℝ| + relu (-α i) := by
  rw [reluLayer_apply, show ⟪x, X i⟫_ℝ = ⟪X i, x⟫_ℝ from real_inner_comm _ _]
  exact relu_sub_le_abs_add ⟪X i, x⟫_ℝ (α i)

private lemma reluLayer_coord_le_relu_neg_of_notMem {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] {X : ι → E} {α : ι → ℝ} {x : E} {i : ι}
    (hi : i ∉ activeIndices X α x) :
    reluLayer X α x i ≤ relu (-α i) := by
  rw [mem_activeIndices, not_le] at hi
  rw [reluLayer_apply, relu_of_nonpos (sub_nonpos.mpr hi.le)]
  exact relu_nonneg _

/-- Repaired image-ball estimate for arbitrary bias `α`:
`reluLayer X α` maps `K ⊆ Metric.closedBall 0 r` into
`nonnegClosedBall ι (r * √B₀ + ‖WithLp.toLp 2 (fun i ↦ relu (-α i))‖)`. -/
theorem reluLayer_mapsTo_nonnegClosedBall_repaired {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] {X : ι → E} {α : ι → ℝ} {K : Set E} {r B₀ : ℝ}
    (hr : 0 ≤ r) (hB₀ : 0 ≤ B₀) (hK : K ⊆ Metric.closedBall 0 r)
    (hbound : ∀ x ∈ K, ∑ i ∈ activeIndices X α x, ‖⟪X i, x⟫_ℝ‖ ^ 2 ≤ B₀ * ‖x‖ ^ 2) :
    Set.MapsTo (reluLayer X α) K
      (nonnegClosedBall ι (r * √B₀ + ‖WithLp.toLp 2 (fun i ↦ relu (-α i))‖)) := by
  classical
  intro x hx
  rw [mem_nonnegClosedBall]
  refine ⟨?_, reluLayer_nonneg X α x⟩
  have hxball : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp (hK hx)
  let u : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 fun i ↦ if i ∈ activeIndices X α x then |⟪X i, x⟫_ℝ| else 0
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ relu (-α i)
  have hle_uv : ‖reluLayer X α x‖ ≤ ‖u + v‖ := by
    have hsq_uv : ‖reluLayer X α x‖ ^ 2 ≤ ‖u + v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      refine pow_le_pow_left₀ (reluLayer_nonneg X α x i) ?_ 2
      rw [PiLp.add_apply]
      change reluLayer X α x i ≤
        (if i ∈ activeIndices X α x then |⟪X i, x⟫_ℝ| else 0) + relu (-α i)
      split_ifs with hi
      · exact reluLayer_coord_le_abs_add_relu_neg X α x i
      · rw [zero_add]
        exact reluLayer_coord_le_relu_neg_of_notMem hi
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_uv
  have hu_le : ‖u‖ ≤ r * √B₀ := by
    have husq : ‖u‖ ^ 2 ≤ (r * √B₀) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have husum : ∑ i, ‖u i‖ ^ 2 = ∑ i ∈ activeIndices X α x, ‖⟪X i, x⟫_ℝ‖ ^ 2 := by
        have hif : ∀ i, ‖u i‖ ^ 2 = if i ∈ activeIndices X α x then ‖⟪X i, x⟫_ℝ‖ ^ 2 else 0 :=
          fun i ↦ by by_cases hi : i ∈ activeIndices X α x <;> simp [u, hi, Real.norm_eq_abs]
        simp_rw [hif, Finset.sum_ite_mem, Finset.univ_inter]
      rw [husum]
      calc ∑ i ∈ activeIndices X α x, ‖⟪X i, x⟫_ℝ‖ ^ 2
          ≤ B₀ * ‖x‖ ^ 2 := hbound x hx
        _ ≤ B₀ * r ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxball 2) hB₀
        _ = (r * √B₀) ^ 2 := by rw [mul_pow, Real.sq_sqrt hB₀, mul_comm]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (Real.sqrt_nonneg B₀))).mp husq
  calc ‖reluLayer X α x‖ ≤ ‖u + v‖ := hle_uv
    _ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
    _ ≤ r * √B₀ + ‖v‖ := add_le_add hu_le le_rfl

/-- Squared-norm repaired image bound:
`‖reluLayer X α x‖ ^ 2 ≤ 2 * B₀ * r ^ 2 + 2 * ∑ i, relu (-α i) ^ 2` for `x ∈ K`. -/
theorem reluLayer_norm_sq_le_repaired {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] {X : ι → E} {α : ι → ℝ} {K : Set E} {r B₀ : ℝ}
    (hB₀ : 0 ≤ B₀) (hK : K ⊆ Metric.closedBall 0 r)
    (hbound : ∀ x ∈ K, ∑ i ∈ activeIndices X α x, ‖⟪X i, x⟫_ℝ‖ ^ 2 ≤ B₀ * ‖x‖ ^ 2)
    {x : E} (hx : x ∈ K) :
    ‖reluLayer X α x‖ ^ 2 ≤ 2 * B₀ * r ^ 2 + 2 * ∑ i, relu (-α i) ^ 2 := by
  classical
  have hxball : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp (hK hx)
  rw [norm_sq_reluLayer]
  have hterm : ∀ i, relu (⟪x, X i⟫_ℝ - α i) ^ 2 ≤
      2 * (if i ∈ activeIndices X α x then ‖⟪X i, x⟫_ℝ‖ ^ 2 else 0) + 2 * relu (-α i) ^ 2 := by
    intro i
    have h0 : 0 ≤ relu (⟪x, X i⟫_ℝ - α i) := relu_nonneg _
    split_ifs with hi
    · have hcoord := reluLayer_coord_le_abs_add_relu_neg X α x i
      rw [reluLayer_apply] at hcoord
      have hsq := pow_le_pow_left₀ h0 hcoord 2
      have h2 : (|⟪X i, x⟫_ℝ| + relu (-α i)) ^ 2 ≤
          2 * |⟪X i, x⟫_ℝ| ^ 2 + 2 * relu (-α i) ^ 2 := by
        nlinarith [sq_nonneg (|⟪X i, x⟫_ℝ| - relu (-α i))]
      rw [Real.norm_eq_abs]
      exact hsq.trans h2
    · have hcoord := reluLayer_coord_le_relu_neg_of_notMem hi
      rw [reluLayer_apply] at hcoord
      have hsq := pow_le_pow_left₀ h0 hcoord 2
      linarith [sq_nonneg (relu (-α i))]
  calc ∑ i, relu (⟪x, X i⟫_ℝ - α i) ^ 2
      ≤ ∑ i, (2 * (if i ∈ activeIndices X α x then ‖⟪X i, x⟫_ℝ‖ ^ 2 else 0) +
          2 * relu (-α i) ^ 2) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 2 * ∑ i ∈ activeIndices X α x, ‖⟪X i, x⟫_ℝ‖ ^ 2 + 2 * ∑ i, relu (-α i) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_mem,
          Finset.univ_inter]
    _ ≤ 2 * (B₀ * ‖x‖ ^ 2) + 2 * ∑ i, relu (-α i) ^ 2 := by
        gcongr
        exact hbound x hx
    _ ≤ 2 * B₀ * r ^ 2 + 2 * ∑ i, relu (-α i) ^ 2 := by
        have hxr : ‖x‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxball 2
        nlinarith

/-- Specialization of the repaired image-ball estimate to `maxOptimalUpperBound`. -/
theorem reluLayer_mapsTo_nonnegClosedBall_maxOptimalUpperBound {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    {X : ι → E} {α : ι → ℝ} {K : Set E} {r : ℝ} (hr : 0 ≤ r) (hK_ne : K.Nonempty)
    (hn0 : 0 < finrank ℝ E) (hK : K ⊆ Metric.closedBall 0 r) :
    Set.MapsTo (reluLayer X α) K
      (nonnegClosedBall ι
        (r * √(maxOptimalUpperBound X α K hK_ne hn0) +
          ‖WithLp.toLp 2 (fun i ↦ relu (-α i))‖)) :=
  reluLayer_mapsTo_nonnegClosedBall_repaired hr (maxOptimalUpperBound_nonneg X α K hK_ne hn0) hK
    fun x hx ↦ sum_norm_inner_sq_le_maxOptimalUpperBound X α K hK_ne hn0 hx x

private def pmOneX : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]]

private def pmOneAlpha : Fin 2 → ℝ := ![-1, -1]

private lemma pmOne_setup :
    have hK_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).Nonempty :=
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    have hn0 : 0 < finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by
      rw [finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)]
      exact one_pos
    (∀ i, ‖pmOneX i‖ = 1) ∧ FiniteFrame.IsFrame ℝ pmOneX ∧
      IsAlphaRectifying pmOneX pmOneAlpha (Metric.closedBall 0 1) ∧
      maxOptimalUpperBound pmOneX pmOneAlpha (Metric.closedBall 0 1) hK_ne hn0 = 2 := by
  intro hK_ne hn0
  have hunit : ∀ i, ‖pmOneX i‖ = 1 := fun i ↦ by
    fin_cases i <;> rw [EuclideanSpace.norm_eq] <;> simp [pmOneX]
  have hsum_all : ∀ y : EuclideanSpace ℝ (Fin 1),
      ∑ i : Fin 2, ‖⟪pmOneX i, y⟫_ℝ‖ ^ 2 = 2 * ‖y‖ ^ 2 := fun y ↦ by
    rw [Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp only [pmOneX, Matrix.cons_val_zero, Matrix.cons_val_one,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs]
    ring
  have hX_frame : FiniteFrame.IsFrame ℝ pmOneX :=
    FiniteFrame.isFrame_iff.mpr ⟨2, 2, FiniteFrame.hasBounds_iff.mpr
      ⟨by norm_num, le_rfl, fun y ↦ by rw [hsum_all y]; exact ⟨le_rfl, le_rfl⟩⟩⟩
  have hact : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
      activeIndices pmOneX pmOneAlpha x = Finset.univ := fun x hx ↦ by
    rw [mem_closedBall_zero_iff] at hx
    have hx0 : |x 0| ≤ 1 := by
      have hsq : |x 0| ^ 2 ≤ 1 ^ 2 := by
        calc |x 0| ^ 2 = ‖x‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
          _ ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
      exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp hsq
    rw [Finset.eq_univ_iff_forall]
    intro i
    rw [mem_activeIndices, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_one]
    fin_cases i <;> simp [pmOneX, pmOneAlpha] <;> linarith [(abs_le.mp hx0).1, (abs_le.mp hx0).2]
  have hrect : IsAlphaRectifying pmOneX pmOneAlpha (Metric.closedBall 0 1) := fun x hx ↦ by
    rw [hact x hx, isFrame_subframe_univ_iff]
    exact hX_frame
  have hmax : maxOptimalUpperBound pmOneX pmOneAlpha (Metric.closedBall 0 1) hK_ne hn0 = 2 := by
    refine le_antisymm ?_ ?_
    · refine (maxOptimalUpperBound_le_iff pmOneX pmOneAlpha _ hK_ne hn0 2).mpr fun x hx y ↦ ?_
      rw [hact x hx]
      simpa using (hsum_all y).le
    · have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.closedBall 0 1 :=
        Metric.mem_closedBall_self zero_le_one
      have hle := sum_norm_inner_sq_le_maxOptimalUpperBound pmOneX pmOneAlpha _ hK_ne hn0 h0
        (WithLp.toLp 2 ![1])
      rw [hact 0 h0] at hle
      change ∑ i : Fin 2, ‖⟪pmOneX i, WithLp.toLp 2 ![1]⟫_ℝ‖ ^ 2 ≤ _ at hle
      rw [hsum_all] at hle
      have hn1 : ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp
      simp only [hn1, mul_one] at hle
      exact hle
  exact ⟨hunit, hX_frame, hrect, hmax⟩

/-- Explicit counterexample on `EuclideanSpace ℝ (Fin 1)` with `X = ![1, -1]`, `α = ![-1, -1]`,
`r = 1`, `B₀ = 2` showing that the upper frame inequality `‖reluLayer X α x‖ ^ 2 ≤ B * ‖x‖ ^ 2`
fails at `x = 0` for every `B : ℝ`. -/
theorem reluFrame_upper_bound_counterexample :
    ∃ (X : Fin 2 → EuclideanSpace ℝ (Fin 1)) (α : Fin 2 → ℝ)
      (hK_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).Nonempty)
      (hn0 : 0 < finrank ℝ (EuclideanSpace ℝ (Fin 1))),
      (∀ i, ‖X i‖ = 1) ∧ FiniteFrame.IsFrame ℝ X ∧
        IsAlphaRectifying X α (Metric.closedBall 0 1) ∧
        maxOptimalUpperBound X α (Metric.closedBall 0 1) hK_ne hn0 = 2 ∧
        ∀ B : ℝ, ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
          B * ‖x‖ ^ 2 < ‖reluLayer X α x‖ ^ 2 := by
  have hK_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hn0 : 0 < finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)]
    exact one_pos
  obtain ⟨hunit, hX_frame, hrect, hmax⟩ := pmOne_setup
  refine ⟨pmOneX, pmOneAlpha, hK_ne, hn0, hunit, hX_frame, hrect, hmax, fun B ↦
    ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩⟩
  rw [norm_zero, sq, mul_zero, mul_zero, norm_sq_reluLayer, Fin.sum_univ_two]
  simp [pmOneAlpha, relu_apply]

/-- Explicit counterexample on `EuclideanSpace ℝ (Fin 1)` with `X = ![1, -1]`, `α = ![-1, -1]`,
`r = 1`, `B₀ = 2` showing that `reluLayer X α` does not map `Metric.closedBall 0 1` into
`nonnegClosedBall (Fin 2) (1 * √2)`. -/
theorem lem_image_counterexample :
    ∃ (X : Fin 2 → EuclideanSpace ℝ (Fin 1)) (α : Fin 2 → ℝ)
      (hK_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).Nonempty)
      (hn0 : 0 < finrank ℝ (EuclideanSpace ℝ (Fin 1))),
      (∀ i, ‖X i‖ = 1) ∧ FiniteFrame.IsFrame ℝ X ∧
        IsAlphaRectifying X α (Metric.closedBall 0 1) ∧
        maxOptimalUpperBound X α (Metric.closedBall 0 1) hK_ne hn0 = 2 ∧
        ¬ Set.MapsTo (reluLayer X α) (Metric.closedBall 0 1)
          (nonnegClosedBall (Fin 2)
            (1 * √(maxOptimalUpperBound X α (Metric.closedBall 0 1) hK_ne hn0))) := by
  have hK_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hn0 : 0 < finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by
    rw [finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)]
    exact one_pos
  obtain ⟨hunit, hX_frame, hrect, hmax⟩ := pmOne_setup
  refine ⟨pmOneX, pmOneAlpha, hK_ne, hn0, hunit, hX_frame, hrect, hmax, fun hmaps ↦ ?_⟩
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hx₁ : x₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]; simp [x₁]
  have him := hmaps hx₁
  rw [mem_nonnegClosedBall, hmax, one_mul] at him
  have hsq : ‖reluLayer pmOneX pmOneAlpha x₁‖ ^ 2 ≤ (√2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) him.1 2
  rw [Real.sq_sqrt (by norm_num), norm_sq_reluLayer, Fin.sum_univ_two] at hsq
  have h0 : ⟪x₁, pmOneX 0⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one]
    simp [x₁, pmOneX]
  have h1 : ⟪x₁, pmOneX 1⟫_ℝ = -1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one]
    simp [x₁, pmOneX]
  rw [h0, h1] at hsq
  simp only [pmOneAlpha, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
  norm_num [relu_apply] at hsq

end RepairedImageLemma

end

end Papers.arxiv_2307_09672
