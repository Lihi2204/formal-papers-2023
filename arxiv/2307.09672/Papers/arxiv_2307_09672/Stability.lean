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

public import Papers.arxiv_2307_09672.FrameDefs
public import Papers.arxiv_2307_09672.PolytopeFacets
public import Papers.arxiv_2307_09672.PolytopeBiasEstimation
public import Papers.arxiv_2307_09672.SimplexExamples

/-!
# ReLU-Frame Lower Stability Bounds, Algorithm Pre-Checks, and 2D Counterexamples

Formalization of optimal lower frame bounds (`A₀`) across active subframes, exact ReLU-frame
inequalities at zero bias and repaired bias-shifted lower stability bounds for general biases,
non-existence of a greatest upper bias, soundness of the pairwise-correlation pre-check in the PBE
algorithm, and two-dimensional omnidirectional unit-norm redundant-frame counterexamples from
Haider, Ehler, and Balazs (`arXiv:2307.09672v1`), proved under standard Lean axioms.

## Main declarations

* Optimal lower frame bounds and ReLU-layer stability: `optimalLowerBound`,
  `hasBounds_optimalLowerBound_optimalUpperBound`, `optimalLowerBound_pos_of_isFrame`,
  `minOptimalLowerBound`, `IsAlphaRectifying.minOptimalLowerBound_pos`,
  `minOptimalLowerBound_le_maxOptimalUpperBound`, `IsAlphaRectifying.reluLayer_zero_frame_bounds`,
  `IsAlphaRectifying.norm_sq_le_reluLayer_add_bias`.
* Non-uniqueness of maximal upper biases and PBE algorithm pre-check:
  `not_exists_greatest_upper_bias_mercedesBenz`, `facetMinPairwiseInner`, `algPrecheckBias`,
  `algPrecheckBias_le_pbeVertexBias`, `algPbe_repaired_eq_smul_pbeBallBias`.
* Two-dimensional omnidirectional redundant-frame counterexamples:
  `reluFrame_bounds_counterexample`, `lem_image_counterexample_mercedesBenz`,
  `radius_scaling_counterexample_mercedesBenz`,
  `normalization_scaling_counterexample_mercedesBenz`,
  `posFacet_unconstrained_norm_counterexample`.

## Source correspondence

Corresponds to `camera_ready.tex` (`arXiv:2307.09672v1`,
Sections 2.1, 3, 4.1–4.3, and Appendix B.1): smallest eigenvalue lower frame bound
(`camera_ready.tex:219, 304–307`), Eq. (6), non-existence of a unique maximal upper
bias (`camera_ready.tex:324`), weight-normalization scaling (`camera_ready.tex:328`), ball-radius
scaling (`camera_ready.tex:494, 797`), Lemma 4.5 (`camera_ready.tex:689–700`),
Algorithm 1 (`camera_ready.tex:782–801`), and Remark 4.7 (Eq. (31),
`camera_ready.tex:1254–1260`).

## Formalization Notes

* Homogeneous ReLU-frame bounds Eq. (6) (`camera_ready.tex:304–307`): exact when
  `α = 0` (`IsAlphaRectifying.reluLayer_zero_frame_bounds`), whereas for nonzero `α` both the
  homogeneous lower bound `A₀ ‖x‖² ≤ ‖C_α x‖²` and upper bound `‖C_α x‖² ≤ B₀ ‖x‖²` fail on an
  omnidirectional unit-norm tight frame in `ℝ²` (`reluFrame_bounds_counterexample`); the repaired
  lower stability bound incorporates the bias shift
  (`IsAlphaRectifying.norm_sq_le_reluLayer_add_bias`).
* Weight normalization (`camera_ready.tex:328`), ball-radius scaling (`camera_ready.tex:494, 797`),
  and Lemma 4.5 (`camera_ready.tex:697`): verified to fail even on omnidirectional
  redundant frames in `ℝ²` (`normalization_scaling_counterexample_mercedesBenz`,
  `radius_scaling_counterexample_mercedesBenz`, `lem_image_counterexample_mercedesBenz`).
* Remark 4.7 (Eq. (31), `camera_ready.tex:1254–1260`): minimizing `‖D_{I_F} c‖₂`
  over the simplex `c ≥ 0, ∑ c_i = 1` without the nonnegativity constraint `D_{I_F} c ∈ ℝⁿ₊` always
  has a solution even when `F ∩ ℝⁿ₊ = ∅` (`posFacet_unconstrained_norm_counterexample`).
-/

public section

namespace Papers.arxiv_2307_09672

noncomputable section

open Module (finrank)
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Optimal Lower Frame Bounds and ReLU-Layer Stability -/

section OptimalLowerBoundsAndStability

/-- Optimal lower frame bound (smallest eigenvalue of the frame operator) of `subframe X L` in
positive finite dimension `0 < finrank ℝ E`. -/
@[nolint defsWithUnderscore]
def optimalLowerBound {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ι → E) (L : Finset ι) (hn0 : 0 < finrank ℝ E) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn0⟩⟩)
    ((FiniteFrame.isSelfAdjoint_frameOp (𝕜 := ℝ) (subframe X L)).isSymmetric.eigenvalues
      (rfl : finrank ℝ E = finrank ℝ E))

/-- Definitional equation for `optimalLowerBound`. -/
theorem optimalLowerBound_def {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ι → E) (L : Finset ι) (hn0 : 0 < finrank ℝ E) :
    optimalLowerBound X L hn0 =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn0⟩⟩)
        ((FiniteFrame.isSelfAdjoint_frameOp (𝕜 := ℝ) (subframe X L)).isSymmetric.eigenvalues
          (rfl : finrank ℝ E = finrank ℝ E)) := by rfl

/-- When `subframe X L` is a frame in positive finite dimension, `optimalLowerBound X L hn0` and
`optimalUpperBound X L hn0` are valid frame bounds for `subframe X L`. -/
theorem hasBounds_optimalLowerBound_optimalUpperBound {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : ι → E} {L : Finset ι}
    (hn0 : 0 < finrank ℝ E) (hL : FiniteFrame.IsFrame ℝ (subframe X L)) :
    FiniteFrame.HasBounds ℝ (optimalLowerBound X L hn0) (optimalUpperBound X L hn0)
      (subframe X L) :=
  hL.hasBounds_inf'_sup'_eigenvalues rfl hn0

/-- When `subframe X L` is a frame in positive finite dimension, `0 < optimalLowerBound X L hn0`. -/
theorem optimalLowerBound_pos_of_isFrame {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : ι → E} {L : Finset ι}
    (hn0 : 0 < finrank ℝ E) (hL : FiniteFrame.IsFrame ℝ (subframe X L)) :
    0 < optimalLowerBound X L hn0 :=
  (hasBounds_optimalLowerBound_optimalUpperBound hn0 hL).pos_lower

/-- `optimalLowerBound X L hn0 ≤ optimalUpperBound X L hn0` in positive finite dimension. -/
theorem optimalLowerBound_le_optimalUpperBound {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (X : ι → E) (L : Finset ι)
    (hn0 : 0 < finrank ℝ E) :
    optimalLowerBound X L hn0 ≤ optimalUpperBound X L hn0 :=
  (Finset.inf'_le _ (Finset.mem_univ (⟨0, hn0⟩ : Fin (finrank ℝ E)))).trans
    (Finset.le_sup' _ (Finset.mem_univ (⟨0, hn0⟩ : Fin (finrank ℝ E))))

/-- Quadratic lower bound for a frame `subframe X L` with constant `optimalLowerBound X L hn0`. -/
theorem optimalLowerBound_mul_norm_sq_le {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : ι → E} {L : Finset ι}
    (hn0 : 0 < finrank ℝ E) (hL : FiniteFrame.IsFrame ℝ (subframe X L)) (y : E) :
    optimalLowerBound X L hn0 * ‖y‖ ^ 2 ≤ ∑ i ∈ L, ‖⟪X i, y⟫_ℝ‖ ^ 2 := by
  rw [← sum_norm_inner_sq_subframe]
  exact (hasBounds_optimalLowerBound_optimalUpperBound hn0 hL).lower_bound y

/-- The minimum of the optimal lower frame bounds of `subframe X (activeIndices X α x)` over all
`x ∈ K` (computed over the finite nonempty collection of realized active subsets). -/
@[nolint defsWithUnderscore]
def minOptimalLowerBound {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (X : ι → E) (α : ι → ℝ) (K : Set E)
    (hK : K.Nonempty) (hn0 : 0 < finrank ℝ E) : ℝ :=
  (realizedActiveSubsets X α K).inf' (realizedActiveSubsets_nonempty X α hK)
    fun L ↦ optimalLowerBound X L hn0

/-- Definitional equation for `minOptimalLowerBound`. -/
theorem minOptimalLowerBound_def {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (X : ι → E) (α : ι → ℝ) (K : Set E)
    (hK : K.Nonempty) (hn0 : 0 < finrank ℝ E) :
    minOptimalLowerBound X α K hK hn0 =
      (realizedActiveSubsets X α K).inf' (realizedActiveSubsets_nonempty X α hK)
        fun L ↦ optimalLowerBound X L hn0 := by rfl

/-- When `X` is `α`-rectifying on `K`, `0 < minOptimalLowerBound X α K hK hn0`. -/
theorem IsAlphaRectifying.minOptimalLowerBound_pos {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] {X : ι → E} {α : ι → ℝ}
    {K : Set E} (hrect : IsAlphaRectifying X α K) (hK : K.Nonempty) (hn0 : 0 < finrank ℝ E) :
    0 < minOptimalLowerBound X α K hK hn0 := by
  rw [minOptimalLowerBound_def, Finset.lt_inf'_iff]
  intro L hL
  obtain ⟨x, hx, rfl⟩ := mem_realizedActiveSubsets.mp hL
  exact optimalLowerBound_pos_of_isFrame hn0 (hrect x hx)

/-- `minOptimalLowerBound X α K hK hn0 ≤ maxOptimalUpperBound X α K hK hn0`. -/
theorem minOptimalLowerBound_le_maxOptimalUpperBound {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] (X : ι → E) (α : ι → ℝ)
    (K : Set E) (hK : K.Nonempty) (hn0 : 0 < finrank ℝ E) :
    minOptimalLowerBound X α K hK hn0 ≤ maxOptimalUpperBound X α K hK hn0 := by
  obtain ⟨x, hx⟩ := hK
  have hmem : activeIndices X α x ∈ realizedActiveSubsets X α K :=
    mem_realizedActiveSubsets.mpr ⟨x, hx, rfl⟩
  exact (Finset.inf'_le (fun L ↦ optimalLowerBound X L hn0) hmem).trans
    ((optimalLowerBound_le_optimalUpperBound X (activeIndices X α x) hn0).trans
      (Finset.le_sup' (fun L ↦ optimalUpperBound X L hn0) hmem))

/-- Every `x ∈ K` under `IsAlphaRectifying X α K` satisfies the active-subframe lower bound with
constant `minOptimalLowerBound X α K hK hn0`. -/
theorem IsAlphaRectifying.minOptimalLowerBound_mul_norm_sq_le {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] {X : ι → E} {α : ι → ℝ}
    {K : Set E} (hrect : IsAlphaRectifying X α K) (hK : K.Nonempty) (hn0 : 0 < finrank ℝ E)
    {x : E} (hx : x ∈ K) (y : E) :
    minOptimalLowerBound X α K hK hn0 * ‖y‖ ^ 2 ≤
      ∑ i ∈ activeIndices X α x, ‖⟪X i, y⟫_ℝ‖ ^ 2 := by
  have hmem : activeIndices X α x ∈ realizedActiveSubsets X α K :=
    mem_realizedActiveSubsets.mpr ⟨x, hx, rfl⟩
  have hle : minOptimalLowerBound X α K hK hn0 ≤
      optimalLowerBound X (activeIndices X α x) hn0 :=
    Finset.inf'_le (fun L ↦ optimalLowerBound X L hn0) hmem
  exact (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖y‖)).trans
    (optimalLowerBound_mul_norm_sq_le hn0 (hrect x hx) y)

/-- **Zero-bias ReLU-frame inequalities**: when `X` is `0`-rectifying on a nonempty set `K` in
positive finite dimension, `0 < A₀ ≤ B₀` and every `x ∈ K` satisfies
`A₀ * ‖x‖ ^ 2 ≤ ‖reluLayer X 0 x‖ ^ 2 ≤ B₀ * ‖x‖ ^ 2` where
`A₀ = minOptimalLowerBound X 0 K hK hn0` and `B₀ = maxOptimalUpperBound X 0 K hK hn0`. -/
theorem IsAlphaRectifying.reluLayer_zero_frame_bounds {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] {X : ι → E} {K : Set E}
    (hrect : IsAlphaRectifying X 0 K) (hK : K.Nonempty) (hn0 : 0 < finrank ℝ E) :
    0 < minOptimalLowerBound X 0 K hK hn0 ∧
      minOptimalLowerBound X 0 K hK hn0 ≤ maxOptimalUpperBound X 0 K hK hn0 ∧
      ∀ x ∈ K,
        minOptimalLowerBound X 0 K hK hn0 * ‖x‖ ^ 2 ≤ ‖reluLayer X 0 x‖ ^ 2 ∧
        ‖reluLayer X 0 x‖ ^ 2 ≤ maxOptimalUpperBound X 0 K hK hn0 * ‖x‖ ^ 2 := by
  classical
  refine ⟨hrect.minOptimalLowerBound_pos hK hn0,
    minOptimalLowerBound_le_maxOptimalUpperBound X 0 K hK hn0, fun x hx ↦ ?_⟩
  have heq : ‖reluLayer X 0 x‖ ^ 2 = ∑ i ∈ activeIndices X 0 x, ‖⟪X i, x⟫_ℝ‖ ^ 2 := by
    rw [norm_sq_reluLayer,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ i ∈ activeIndices X 0 x)]
    have hinact : ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ activeIndices X 0 x),
        relu (⟪x, X i⟫_ℝ - (0 : ι → ℝ) i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_filter, mem_activeIndices, Pi.zero_apply, not_le] at hi
      rw [Pi.zero_apply, sub_zero, relu_of_nonpos hi.2.le, sq, mul_zero]
    rw [hinact, add_zero, show Finset.univ.filter (fun i ↦ i ∈ activeIndices X 0 x) =
        activeIndices X 0 x by ext i; simp]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mem_activeIndices, Pi.zero_apply] at hi
    rw [Pi.zero_apply, sub_zero, relu_of_nonneg hi, Real.norm_eq_abs, sq_abs,
      show ⟪X i, x⟫_ℝ = ⟪x, X i⟫_ℝ from real_inner_comm _ _]
  rw [heq]
  exact ⟨hrect.minOptimalLowerBound_mul_norm_sq_le hK hn0 hx x,
    sum_norm_inner_sq_le_maxOptimalUpperBound X 0 K hK hn0 hx x⟩

/-- **Repaired bias-shifted lower stability bound**: when `X` is `α`-rectifying on `K`, every
`x ∈ K` satisfies
`minOptimalLowerBound X α K hK hn0 * ‖x‖ ^ 2 ≤
  2 * ‖reluLayer X α x‖ ^ 2 + 2 * ∑ i ∈ I_x^α, α i ^ 2`. -/
theorem IsAlphaRectifying.norm_sq_le_reluLayer_add_bias {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] {X : ι → E} {α : ι → ℝ}
    {K : Set E} (hrect : IsAlphaRectifying X α K) (hK : K.Nonempty) (hn0 : 0 < finrank ℝ E)
    {x : E} (hx : x ∈ K) :
    minOptimalLowerBound X α K hK hn0 * ‖x‖ ^ 2 ≤
      2 * ‖reluLayer X α x‖ ^ 2 + 2 * ∑ i ∈ activeIndices X α x, α i ^ 2 := by
  have hlow := hrect.minOptimalLowerBound_mul_norm_sq_le hK hn0 hx x
  have hpoint : ∀ i ∈ activeIndices X α x,
      ‖⟪X i, x⟫_ℝ‖ ^ 2 ≤ 2 * relu (⟪x, X i⟫_ℝ - α i) ^ 2 + 2 * α i ^ 2 := fun i hi ↦ by
    have hact : α i ≤ ⟪x, X i⟫_ℝ := mem_activeIndices.mp hi
    have hsplit : ⟪X i, x⟫_ℝ = relu (⟪x, X i⟫_ℝ - α i) + α i := by
      rw [real_inner_comm, relu_of_nonneg (sub_nonneg.mpr hact), sub_add_cancel]
    rw [Real.norm_eq_abs, sq_abs, hsplit]
    nlinarith [sq_nonneg (relu (⟪x, X i⟫_ℝ - α i) - α i)]
  have hsub : ∑ i ∈ activeIndices X α x, relu (⟪x, X i⟫_ℝ - α i) ^ 2 ≤
      ‖reluLayer X α x‖ ^ 2 := by
    rw [norm_sq_reluLayer]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  calc minOptimalLowerBound X α K hK hn0 * ‖x‖ ^ 2
      ≤ ∑ i ∈ activeIndices X α x, ‖⟪X i, x⟫_ℝ‖ ^ 2 := hlow
    _ ≤ ∑ i ∈ activeIndices X α x, (2 * relu (⟪x, X i⟫_ℝ - α i) ^ 2 + 2 * α i ^ 2) :=
        Finset.sum_le_sum hpoint
    _ = 2 * ∑ i ∈ activeIndices X α x, relu (⟪x, X i⟫_ℝ - α i) ^ 2 +
          2 * ∑ i ∈ activeIndices X α x, α i ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * ‖reluLayer X α x‖ ^ 2 + 2 * ∑ i ∈ activeIndices X α x, α i ^ 2 := by gcongr

end OptimalLowerBoundsAndStability

/-! ### Non-Existence of a Greatest Upper Bias and PBE Algorithm Pre-Check -/

section MaximalUpperBiasAndAlgorithm

/-- **Non-existence of a greatest upper bias**: for `mercedesBenzFrame` on the unit closed ball,
there is no greatest `α`-rectifying bias vector `α_max` dominating every `α`-rectifying bias `α`.
-/
theorem not_exists_greatest_upper_bias_mercedesBenz :
    ¬ ∃ α_max : Fin 3 → ℝ,
      IsAlphaRectifying mercedesBenzFrame α_max (Metric.closedBall 0 1) ∧
      ∀ α : Fin 3 → ℝ, IsAlphaRectifying mercedesBenzFrame α (Metric.closedBall 0 1) →
        ∀ i, α i ≤ α_max i := by
  rintro ⟨α_max, _, hmax⟩
  let M : ℝ := α_max 2 + 1
  let α : Fin 3 → ℝ := ![-1, -1, M]
  have hspan01 : FiniteFrame.IsFrame ℝ (subframe mercedesBenzFrame ({0, 1} : Finset (Fin 3))) := by
    rw [isFrame_subframe_iff_span, eq_top_iff]
    intro v _
    have hpos3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hv : v = (v 1 - v 0 / Real.sqrt 3) • mercedesBenzFrame 0 +
        (-(2 * v 0 / Real.sqrt 3)) • mercedesBenzFrame 1 := by
      ext j; fin_cases j
      · simp; field_simp [hpos3.ne']
      · simp; ring
    rw [hv]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp, rfl⟩))
  have hrect : IsAlphaRectifying mercedesBenzFrame α (Metric.closedBall 0 1) := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    refine isFrame_subframe_mono (L₁ := {0, 1}) (fun i hi ↦ ?_) hspan01
    have hcs : |⟪x, mercedesBenzFrame i⟫_ℝ| ≤ 1 := by
      calc |⟪x, mercedesBenzFrame i⟫_ℝ| = ‖⟪x, mercedesBenzFrame i⟫_ℝ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖x‖ * ‖mercedesBenzFrame i‖ := norm_inner_le_norm x (mercedesBenzFrame i)
        _ = ‖x‖ := by rw [norm_mercedesBenzFrame i, mul_one]
        _ ≤ 1 := hx
    have hlow : -1 ≤ ⟪x, mercedesBenzFrame i⟫_ℝ := (abs_le.mp hcs).1
    rcases Finset.mem_insert.mp hi with rfl | hi1
    · exact mem_activeIndices.mpr (by simpa [α] using hlow)
    · rcases Finset.mem_singleton.mp hi1 with rfl
      exact mem_activeIndices.mpr (by simpa [α] using hlow)
  have hle := hmax α hrect 2
  dsimp [α, M] at hle
  linarith

/-- Minimum distinct-pair inner product `β_F = min_{k ≠ ℓ ∈ I_F} ⟪X k, X ℓ⟫_ℝ` on a subset `F`. -/
@[nolint defsWithUnderscore]
def facetMinPairwiseInner {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (X : ι → E) (F : Set E) : ℝ :=
  sInf {r : ℝ | ∃ k ∈ facetIndices X F, ∃ ℓ ∈ facetIndices X F, k ≠ ℓ ∧ r = ⟪X k, X ℓ⟫_ℝ}

/-- Definitional equation for `facetMinPairwiseInner`. -/
theorem facetMinPairwiseInner_def {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (X : ι → E) (F : Set E) :
    facetMinPairwiseInner X F =
      sInf {r : ℝ | ∃ k ∈ facetIndices X F, ∃ ℓ ∈ facetIndices X F, k ≠ ℓ ∧ r = ⟪X k, X ℓ⟫_ℝ} :=
  by rfl

/-- The algorithmic pairwise-correlation pre-check quantity `α_i^* = min_{F : i ∈ I_F} β_F`. -/
@[nolint defsWithUnderscore]
def algPrecheckBias {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (X : ι → E) (i : ι) : ℝ :=
  sInf {β : ℝ | ∃ F, Convex.IsFacet (framePolytope X) F ∧ i ∈ facetIndices X F ∧
    β = facetMinPairwiseInner X F}

/-- Definitional equation for `algPrecheckBias`. -/
theorem algPrecheckBias_def {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (X : ι → E) (i : ι) :
    algPrecheckBias X i =
      sInf {β : ℝ | ∃ F, Convex.IsFacet (framePolytope X) F ∧ i ∈ facetIndices X F ∧
        β = facetMinPairwiseInner X F} := by rfl

/-- In dimension `2 ≤ finrank ℝ E`, the pairwise pre-check `algPrecheckBias X i` is bounded above
by `pbeVertexBias X i` for any omnidirectional unit-norm family `X`. -/
theorem algPrecheckBias_le_pbeVertexBias {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] {X : ι → E}
    (h_omni : IsOmnidirectional X) (hunit : ∀ k, ‖X k‖ = 1) (hdim : 2 ≤ finrank ℝ E) (i : ι) :
    algPrecheckBias X i ≤ pbeVertexBias X i := by
  obtain ⟨F, hF, hiF, ℓ, hℓF, heq⟩ := exists_eq_pbeVertexBias h_omni hunit i
  have hi_mem : i ∈ facetIndices X F := mem_facetIndices.mpr hiF
  have hbdd_pair : ∀ G : Set E,
      BddBelow {r : ℝ | ∃ k ∈ facetIndices X G, ∃ m ∈ facetIndices X G, k ≠ m ∧ r = ⟪X k, X m⟫_ℝ} :=
    fun G ↦ ⟨-1, by
      rintro _ ⟨k, _, m, _, _, rfl⟩
      have hcs : |⟪X k, X m⟫_ℝ| ≤ 1 := by
        calc |⟪X k, X m⟫_ℝ| = ‖⟪X k, X m⟫_ℝ‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖X k‖ * ‖X m‖ := norm_inner_le_norm (X k) (X m)
          _ = 1 := by rw [hunit k, hunit m, mul_one]
      exact (abs_le.mp hcs).1⟩
  have hex_other : ∀ G : Set E, Convex.IsFacet (framePolytope X) G → ∀ j ∈ facetIndices X G,
      ∃ m ∈ facetIndices X G, j ≠ m := fun G hG j _ ↦ by
    have hframe := h_omni.isFrame_subframe_facetIndices hG
    have hcard : 2 ≤ (facetIndices X G).card := by
      calc 2 ≤ finrank ℝ E := hdim
        _ = finrank ℝ (⊤ : Submodule ℝ E) := (finrank_top ℝ E).symm
        _ = finrank ℝ (Submodule.span ℝ (Set.range (subframe X (facetIndices X G)))) := by
            rw [FiniteFrame.isFrame_iff_span_range_eq_top.mp hframe]
        _ ≤ Fintype.card (facetIndices X G) := finrank_range_le_card _
        _ = (facetIndices X G).card := Fintype.card_coe _
    obtain ⟨m, hm, hmj⟩ := Finset.exists_mem_ne (s := facetIndices X G) (by omega) j
    exact ⟨m, hm, hmj.symm⟩
  have hbdd_alg : BddBelow {β : ℝ | ∃ G, Convex.IsFacet (framePolytope X) G ∧
      i ∈ facetIndices X G ∧ β = facetMinPairwiseInner X G} := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨G, hG, hiG, rfl⟩
    obtain ⟨m, hmG, him⟩ := hex_other G hG i hiG
    exact le_csInf ⟨⟪X i, X m⟫_ℝ, i, hiG, m, hmG, him, rfl⟩ fun _ hr ↦ by
      obtain ⟨k, _, m', _, _, rfl⟩ := hr
      have hcs : |⟪X k, X m'⟫_ℝ| ≤ 1 := by
        calc |⟪X k, X m'⟫_ℝ| = ‖⟪X k, X m'⟫_ℝ‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖X k‖ * ‖X m'‖ := norm_inner_le_norm (X k) (X m')
          _ = 1 := by rw [hunit k, hunit m', mul_one]
      exact (abs_le.mp hcs).1
  have halg_le : algPrecheckBias X i ≤ facetMinPairwiseInner X F :=
    csInf_le hbdd_alg ⟨F, hF, hi_mem, rfl⟩
  rw [heq]
  by_cases hℓi : i = ℓ
  · subst hℓi
    rw [real_inner_self_eq_norm_sq, hunit i, one_pow]
    obtain ⟨m, hmF, him⟩ := hex_other F hF i hi_mem
    have hle_m : facetMinPairwiseInner X F ≤ ⟪X i, X m⟫_ℝ :=
      csInf_le (hbdd_pair F) ⟨i, hi_mem, m, hmF, him, rfl⟩
    have hcs : ⟪X i, X m⟫_ℝ ≤ 1 := by
      calc ⟪X i, X m⟫_ℝ ≤ ‖X i‖ * ‖X m‖ := real_inner_le_norm (X i) (X m)
        _ = 1 := by rw [hunit i, hunit m, mul_one]
    exact halg_le.trans (hle_m.trans hcs)
  · have hℓ_mem : ℓ ∈ facetIndices X F := mem_facetIndices.mpr hℓF
    have hle_ℓ : facetMinPairwiseInner X F ≤ ⟪X ℓ, X i⟫_ℝ :=
      csInf_le (hbdd_pair F) ⟨ℓ, hℓ_mem, i, hi_mem, Ne.symm hℓi, rfl⟩
    exact halg_le.trans hle_ℓ

/-- **Correctness of the repaired PBE algorithm formula**: in dimension `2 ≤ finrank ℝ E`,
branching on `0 ≤ algPrecheckBias X i` and scaling the convex LP optimum by `r` computes
`r * pbeBallBias X i` exactly. -/
theorem algPbe_repaired_eq_smul_pbeBallBias {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] {X : ι → E}
    (h_omni : IsOmnidirectional X) (hunit : ∀ k, ‖X k‖ = 1) (hdim : 2 ≤ finrank ℝ E)
    (r : ℝ) (i : ι) :
    (if 0 ≤ algPrecheckBias X i then 0 else
      r * sInf {v : ℝ | ∃ F, Convex.IsFacet (framePolytope X) F ∧ X i ∈ F ∧
        v = sInf ((fun d ↦ ⟪TauCeti.synthesisMap ℝ (subframe X (facetIndices X F)) d, X i⟫_ℝ) ''
          facetLPSet X F)}) = r * pbeBallBias X i := by
  rw [← pbeBallBias_eq_iInf_facetLP h_omni hunit i]
  split_ifs with halg
  · have hvtx : 0 ≤ pbeVertexBias X i :=
      halg.trans (algPrecheckBias_le_pbeVertexBias h_omni hunit hdim i)
    rw [pbeBallBias_eq_ite h_omni hunit i, ite_eq_left_iff.mpr fun h ↦ absurd hvtx h, mul_zero]
  · rfl

end MaximalUpperBiasAndAlgorithm

/-! ### Two-Dimensional Omnidirectional Redundant-Frame Counterexamples -/

section OmnidirectionalDim2Counterexamples

private def crossFrame2D : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1],
    WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, -1]]

private def crossBias2D : Fin 4 → ℝ := ![-3 / 5, -4 / 5, 3 / 5, 4 / 5]

private lemma norm_crossFrame2D (i : Fin 4) : ‖crossFrame2D i‖ = 1 := by
  fin_cases i <;> rw [EuclideanSpace.norm_eq] <;> simp [crossFrame2D, Fin.sum_univ_two]

private lemma isOmnidirectional_crossFrame2D : IsOmnidirectional crossFrame2D := by
  rw [isOmnidirectional_iff, mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4)) ?_
  intro v hv
  rw [mem_ball_zero_iff] at hv
  have hv0 : |v 0| ≤ 1 / 4 := (PiLp.norm_apply_le v 0).trans hv.le
  have hv1 : |v 1| ≤ 1 / 4 := (PiLp.norm_apply_le v 1).trans hv.le
  let c : Fin 4 → ℝ := ![1 / 4 + v 0 / 2, 1 / 4 + v 1 / 2, 1 / 4 - v 0 / 2, 1 / 4 - v 1 / 2]
  rw [mem_framePolytope_iff_convexCombo]
  refine ⟨c, fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> dsimp [c] <;>
      linarith [(abs_le.mp hv0).1, (abs_le.mp hv0).2, (abs_le.mp hv1).1, (abs_le.mp hv1).2]
  · simp only [c, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · ext j; fin_cases j <;> simp [c, crossFrame2D, Fin.sum_univ_four] <;> ring

private lemma isFrame_crossPair {a b : Fin 4}
    (ha : a = 0 ∨ a = 2) (hb : b = 1 ∨ b = 3) :
    FiniteFrame.IsFrame ℝ (subframe crossFrame2D ({a, b} : Finset (Fin 4))) := by
  rw [isFrame_subframe_iff_span, eq_top_iff]
  intro v _
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rw [show v = v 0 • crossFrame2D 0 + v 1 • crossFrame2D 1 by
      ext j; fin_cases j <;> simp [crossFrame2D]]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp, rfl⟩))
  · rw [show v = v 0 • crossFrame2D 0 + (-v 1) • crossFrame2D 3 by
      ext j; fin_cases j <;> simp [crossFrame2D]]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, by simp, rfl⟩))
  · rw [show v = (-v 0) • crossFrame2D 2 + v 1 • crossFrame2D 1 by
      ext j; fin_cases j <;> simp [crossFrame2D]]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, by simp, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp, rfl⟩))
  · rw [show v = (-v 0) • crossFrame2D 2 + (-v 1) • crossFrame2D 3 by
      ext j; fin_cases j <;> simp [crossFrame2D]]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, by simp, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, by simp, rfl⟩))

/-- **Joint 2D omnidirectional counterexample to homogeneous ReLU-frame bounds**: on
`EuclideanSpace ℝ (Fin 2)` with `m = 4`, there exist a unit-norm omnidirectional `2`-tight frame
`X` and bias `α` such that `X` is `α`-rectifying on `Set.univ` (hence on `Metric.closedBall 0 1`),
yet on `Metric.closedBall 0 1` both the homogeneous lower bound
`A * ‖x‖ ^ 2 ≤ ‖reluLayer X α x‖ ^ 2` (`0 < A`) and the homogeneous upper bound
`‖reluLayer X α x‖ ^ 2 ≤ B * ‖x‖ ^ 2` fail. -/
theorem reluFrame_bounds_counterexample :
    ∃ (X : Fin 4 → EuclideanSpace ℝ (Fin 2)) (α : Fin 4 → ℝ),
      (∀ i, ‖X i‖ = 1) ∧
      FiniteFrame.IsTight ℝ 2 X ∧
      IsOmnidirectional X ∧
      IsAlphaRectifying X α Set.univ ∧
      IsAlphaRectifying X α (Metric.closedBall 0 1) ∧
      (∀ A : ℝ, 0 < A → ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖reluLayer X α x‖ ^ 2 < A * ‖x‖ ^ 2) ∧
      (∀ B : ℝ, ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        B * ‖x‖ ^ 2 < ‖reluLayer X α x‖ ^ 2) := by
  have htight : FiniteFrame.IsTight ℝ 2 crossFrame2D :=
    FiniteFrame.isTight_iff.mpr ⟨by norm_num, fun y ↦ by
      rw [Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [crossFrame2D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
        Real.norm_eq_abs, sq_abs]
      ring⟩
  have hrect_univ : IsAlphaRectifying crossFrame2D crossBias2D Set.univ := by
    intro x _
    obtain ⟨a, ha_choice, ha_act⟩ :
        ∃ a : Fin 4, (a = 0 ∨ a = 2) ∧ a ∈ activeIndices crossFrame2D crossBias2D x := by
      rcases le_or_gt (-3 / 5 : ℝ) (x 0) with h0 | h0
      · refine ⟨0, Or.inl rfl, mem_activeIndices.mpr ?_⟩
        simpa [crossFrame2D, crossBias2D, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_two] using h0
      · refine ⟨2, Or.inr rfl, mem_activeIndices.mpr ?_⟩
        have h2 : (3 / 5 : ℝ) ≤ -x 0 := by linarith
        simpa [crossFrame2D, crossBias2D, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_two] using h2
    obtain ⟨b, hb_choice, hb_act⟩ :
        ∃ b : Fin 4, (b = 1 ∨ b = 3) ∧ b ∈ activeIndices crossFrame2D crossBias2D x := by
      rcases le_or_gt (-4 / 5 : ℝ) (x 1) with h1 | h1
      · refine ⟨1, Or.inl rfl, mem_activeIndices.mpr ?_⟩
        simpa [crossFrame2D, crossBias2D, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_two] using h1
      · refine ⟨3, Or.inr rfl, mem_activeIndices.mpr ?_⟩
        have h3 : (4 / 5 : ℝ) ≤ -x 1 := by linarith
        simpa [crossFrame2D, crossBias2D, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_two] using h3
    refine isFrame_subframe_mono (L₁ := {a, b}) (fun i hi ↦ ?_)
      (isFrame_crossPair ha_choice hb_choice)
    rcases Finset.mem_insert.mp hi with rfl | hib
    · exact ha_act
    · rcases Finset.mem_singleton.mp hib with rfl; exact hb_act
  refine ⟨crossFrame2D, crossBias2D, norm_crossFrame2D, htight, isOmnidirectional_crossFrame2D,
    hrect_univ, hrect_univ.anti_set (Set.subset_univ _), fun A hA ↦ ?_, fun B ↦ ?_⟩
  · let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-3 / 5, -4 / 5]
    have hx₀_sq : ‖x₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x₀]; norm_num
    have hx₀_ball : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_closedBall_zero_iff]
      nlinarith [norm_nonneg x₀, hx₀_sq]
    refine ⟨x₀, hx₀_ball, ?_⟩
    have hrelu0 : ‖reluLayer crossFrame2D crossBias2D x₀‖ ^ 2 = 0 := by
      rw [norm_sq_reluLayer, Fin.sum_univ_four]
      simp [x₀, crossFrame2D, crossBias2D, relu_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two]
      norm_num
    rw [hrelu0, hx₀_sq, mul_one]
    exact hA
  · refine ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩
    rw [norm_zero, sq, mul_zero, mul_zero, norm_sq_reluLayer, Fin.sum_univ_four]
    simp [crossBias2D, relu_apply]
    norm_num

/-- **2D omnidirectional counterexample to the unguarded image-ball bound**: on `mercedesBenzFrame`
at its own PBE bias `pbeBallBias mercedesBenzFrame`, `reluLayer` does not map
`Metric.closedBall 0 1` into `nonnegClosedBall (Fin 3) (1 * √(maxOptimalUpperBound ...))`. -/
theorem lem_image_counterexample_mercedesBenz :
    have hK_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    have hn0 : 0 < finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [finrank_euclideanSpace_fin]; exact Nat.zero_lt_two
    IsOmnidirectional mercedesBenzFrame ∧
      IsAlphaRectifying mercedesBenzFrame (pbeBallBias mercedesBenzFrame) (Metric.closedBall 0 1) ∧
      maxOptimalUpperBound mercedesBenzFrame (pbeBallBias mercedesBenzFrame)
        (Metric.closedBall 0 1) hK_ne hn0 ≤ 3 / 2 ∧
      ¬ Set.MapsTo (reluLayer mercedesBenzFrame (pbeBallBias mercedesBenzFrame))
        (Metric.closedBall 0 1)
        (nonnegClosedBall (Fin 3)
          (1 * √(maxOptimalUpperBound mercedesBenzFrame (pbeBallBias mercedesBenzFrame)
            (Metric.closedBall 0 1) hK_ne hn0))) := by
  intro hK_ne hn0
  have hB₀ : maxOptimalUpperBound mercedesBenzFrame (pbeBallBias mercedesBenzFrame)
      (Metric.closedBall 0 1) hK_ne hn0 ≤ 3 / 2 :=
    maxOptimalUpperBound_le_of_upperBound (pbeBallBias mercedesBenzFrame)
      (Metric.closedBall 0 1) hK_ne hn0 fun y ↦ (sum_norm_inner_sq_mercedesBenzFrame y).le
  refine ⟨isOmnidirectional_mercedesBenzFrame,
    isOmnidirectional_mercedesBenzFrame.isAlphaRectifying_pbeBallBias norm_mercedesBenzFrame,
    hB₀, fun hmaps ↦ ?_⟩
  have hx₀ : mercedesBenzFrame 0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_closedBall_zero_iff]; exact (norm_mercedesBenzFrame 0).le
  have him := (mem_nonnegClosedBall.mp (hmaps hx₀)).1
  rw [one_mul] at him
  have hB₀_nn := maxOptimalUpperBound_nonneg mercedesBenzFrame (pbeBallBias mercedesBenzFrame)
    (Metric.closedBall 0 1) hK_ne hn0
  have hsq : ‖reluLayer mercedesBenzFrame (pbeBallBias mercedesBenzFrame)
      (mercedesBenzFrame 0)‖ ^ 2 ≤ 3 / 2 := by
    calc ‖reluLayer mercedesBenzFrame (pbeBallBias mercedesBenzFrame) (mercedesBenzFrame 0)‖ ^ 2
        ≤ (√(maxOptimalUpperBound mercedesBenzFrame (pbeBallBias mercedesBenzFrame)
            (Metric.closedBall 0 1) hK_ne hn0)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) him 2
      _ = maxOptimalUpperBound mercedesBenzFrame (pbeBallBias mercedesBenzFrame)
            (Metric.closedBall 0 1) hK_ne hn0 := Real.sq_sqrt hB₀_nn
      _ ≤ 3 / 2 := hB₀
  have hval : ‖reluLayer mercedesBenzFrame (pbeBallBias mercedesBenzFrame)
      (mercedesBenzFrame 0)‖ ^ 2 = 9 / 4 := by
    rw [norm_sq_reluLayer, Fin.sum_univ_three]
    simp only [pbeBallBias_mercedesBenzFrame, mercedesBenzFrame_zero, mercedesBenzFrame_one,
      mercedesBenzFrame_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      relu_apply]
    norm_num
  linarith

/-- **2D omnidirectional counterexample to inverse radius scaling**: `mercedesBenzFrame` is
`(pbeBallBias mercedesBenzFrame)`-rectifying on `Metric.closedBall 0 1`, yet is not
`((2 : ℝ)⁻¹ • pbeBallBias mercedesBenzFrame)`-rectifying on `Metric.closedBall 0 2`. -/
theorem radius_scaling_counterexample_mercedesBenz :
    IsOmnidirectional mercedesBenzFrame ∧
      IsAlphaRectifying mercedesBenzFrame (pbeBallBias mercedesBenzFrame) (Metric.closedBall 0 1) ∧
      ¬ IsAlphaRectifying mercedesBenzFrame ((2 : ℝ)⁻¹ • pbeBallBias mercedesBenzFrame)
        (Metric.closedBall 0 2) := by
  refine ⟨isOmnidirectional_mercedesBenzFrame,
    isOmnidirectional_mercedesBenzFrame.isAlphaRectifying_pbeBallBias norm_mercedesBenzFrame,
    fun hbad ↦ ?_⟩
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ Metric.closedBall 0 2 :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hbad1 := hbad.anti_set hsub
  have hbias : ((2 : ℝ)⁻¹ • pbeBallBias mercedesBenzFrame) = fun _ ↦ (-1 / 4 : ℝ) := by
    funext i; simp [pbeBallBias_mercedesBenzFrame]; norm_num
  rw [hbias] at hbad1
  exact not_isAlphaRectifying_mercedesBenzFrame_of_gt (by norm_num : (-1 / 2 : ℝ) < -1 / 4) hbad1

/-- **2D omnidirectional counterexample to `α_i * ‖X i‖` normalization scaling**: scaling
`mercedesBenzFrame` by `2⁻¹` with bias `-1 / 4` is `α`-rectifying on `Metric.closedBall 0 1`,
whereas normalizing `X` and multiplying `α_i` by `‖X i‖` fails to be rectifying on
`Metric.closedBall 0 1`. -/
theorem normalization_scaling_counterexample_mercedesBenz :
    let X : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ (2⁻¹ : ℝ) • mercedesBenzFrame i
    let α : Fin 3 → ℝ := fun _ ↦ -1 / 4
    (∀ i, X i ≠ 0) ∧
      FiniteFrame.IsFrame ℝ X ∧
      IsOmnidirectional X ∧
      IsAlphaRectifying X α (Metric.closedBall 0 1) ∧
      ¬ IsAlphaRectifying (fun i ↦ ‖X i‖⁻¹ • X i) (fun i ↦ α i * ‖X i‖)
        (Metric.closedBall 0 1) := by
  dsimp only
  let X : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ (2⁻¹ : ℝ) • mercedesBenzFrame i
  let α : Fin 3 → ℝ := fun _ ↦ -1 / 4
  have hnorm : ∀ i, ‖X i‖ = 2⁻¹ := fun i ↦ by
    dsimp [X]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_mercedesBenzFrame i, mul_one]
  have hXne : ∀ i, X i ≠ 0 := fun i h0 ↦ by
    have hn := hnorm i; rw [h0, norm_zero] at hn; norm_num at hn
  have hnorm_X : (fun i ↦ ‖X i‖⁻¹ • X i) = mercedesBenzFrame := by
    funext i; rw [hnorm i]; dsimp [X]; rw [smul_smul]; norm_num
  have hrect : IsAlphaRectifying X α (Metric.closedBall 0 1) := by
    rw [isAlphaRectifying_normalize_iff hXne, hnorm_X]
    have hbias : (fun i : Fin 3 ↦ ‖X i‖⁻¹ * α i) = fun _ ↦ -1 / 2 := by
      funext i; rw [hnorm i]; dsimp [α]; norm_num
    rw [hbias]
    exact isAlphaRectifying_mercedesBenzFrame
  have hframe : FiniteFrame.IsFrame ℝ X :=
    FiniteFrame.isFrame_iff.mpr ⟨3 / 8, 3 / 8, FiniteFrame.hasBounds_iff.mpr ⟨by norm_num, le_rfl,
      fun y ↦ by
        have hsum : ∑ i : Fin 3, ‖⟪X i, y⟫_ℝ‖ ^ 2 = (3 / 8 : ℝ) * ‖y‖ ^ 2 := by
          have h1 : ∀ i, ‖⟪X i, y⟫_ℝ‖ ^ 2 = (1 / 4 : ℝ) * ‖⟪mercedesBenzFrame i, y⟫_ℝ‖ ^ 2 :=
            fun i ↦ by
              change ‖⟪(2⁻¹ : ℝ) • mercedesBenzFrame i, y⟫_ℝ‖ ^ 2 = _
              rw [real_inner_smul_left, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
              ring
          simp_rw [h1, ← Finset.mul_sum, sum_norm_inner_sq_mercedesBenzFrame]
          ring
        rw [hsum]; exact ⟨le_rfl, le_rfl⟩⟩⟩
  have homni : IsOmnidirectional X := by
    rw [isOmnidirectional_iff]
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0
      isOmnidirectional_mercedesBenzFrame
    rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (half_pos hδ)) fun y hy ↦ ?_
    have h2y : (2 : ℝ) • y ∈ framePolytope mercedesBenzFrame := by
      refine interior_subset (hball ?_)
      rw [mem_ball_zero_iff] at hy ⊢
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
    obtain ⟨c, hc0, hc1, hcy⟩ := mem_framePolytope_iff_convexCombo.mp h2y
    refine mem_framePolytope_iff_convexCombo.mpr ⟨c, hc0, hc1, ?_⟩
    have hscale := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ (2⁻¹ : ℝ) • z) hcy
    rw [Finset.smul_sum, smul_smul, show (2⁻¹ : ℝ) * 2 = 1 by norm_num, one_smul] at hscale
    exact (Finset.sum_congr rfl fun i _ ↦ by
      dsimp [X]; rw [smul_smul, smul_smul, mul_comm]).trans hscale
  refine ⟨hXne, hframe, homni, hrect, fun hbad ↦ ?_⟩
  rw [hnorm_X] at hbad
  have hbad_bias : (fun i : Fin 3 ↦ α i * ‖X i‖) = fun _ ↦ -1 / 8 := by
    funext i; rw [hnorm i]; dsimp [α]; norm_num
  rw [hbad_bias] at hbad
  exact not_isAlphaRectifying_mercedesBenzFrame_of_gt (by norm_num : (-1 / 2 : ℝ) < -1 / 8) hbad

/-- **Counterexample to unconstrained simplex norm minimization for positive-facet detection**:
for `mercedesBenzFrame`, the bottom edge facet `F = conv{X 1, X 2}` is disjoint from
`nonnegOrthant (Fin 2)` (`F ∉ posFacetSet mercedesBenzFrame`), yet the unconstrained simplex norm
program `min_{c ≥ 0, ∑ c = 1} ‖D_{I_F} c‖₂` attains a minimum on `F`. -/
theorem posFacet_unconstrained_norm_counterexample :
    ∃ F : Set (EuclideanSpace ℝ (Fin 2)),
      Convex.IsFacet (framePolytope mercedesBenzFrame) F ∧
      F ∉ posFacetSet mercedesBenzFrame ∧
      ∃ c₀ : EuclideanSpace ℝ (facetIndices mercedesBenzFrame F),
        (∀ ℓ, 0 ≤ c₀ ℓ) ∧ (∑ ℓ, c₀ ℓ = 1) ∧
        IsLeast
          ((fun c ↦
              ‖TauCeti.synthesisMap ℝ
                (subframe mercedesBenzFrame (facetIndices mercedesBenzFrame F)) c‖) ''
            {c : EuclideanSpace ℝ (facetIndices mercedesBenzFrame F) |
              (∀ ℓ, 0 ≤ c ℓ) ∧ ∑ ℓ, c ℓ = 1})
          ‖TauCeti.synthesisMap ℝ (subframe mercedesBenzFrame (facetIndices mercedesBenzFrame F))
            c₀‖ := by
  let F : Set (EuclideanSpace ℝ (Fin 2)) :=
    convexHull ℝ (mercedesBenzFrame '' ({0}ᶜ : Set (Fin 3)))
  have hF : Convex.IsFacet (framePolytope mercedesBenzFrame) F :=
    facet_mercedesBenzFrame_iff.mpr ⟨0, rfl⟩
  refine ⟨F, hF, fun hpos ↦ ?_, exists_isLeast_posFacet_norm hF⟩
  obtain ⟨_, ⟨p, hpF, hp_nn⟩⟩ := mem_posFacetSet.mp hpos
  have hp_neg : p 1 ≤ -1 / 2 := by
    have hconv : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) | q 1 ≤ -1 / 2} :=
      (convex_Iic (-1 / 2 : ℝ)).linear_preimage (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
    refine convexHull_min ?_ hconv hpF
    rintro _ ⟨i, hi, rfl⟩
    fin_cases i
    · exact absurd rfl hi
    · simp
    · simp
  linarith [mem_nonnegOrthant.mp hp_nn 1]

end OmnidirectionalDim2Counterexamples

end

end Papers.arxiv_2307_09672
