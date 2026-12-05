module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Behrendt, Matthew Longmire, Zachary
   I. Bell, Matthew Hale, "Distributed Asynchronous Discrete-Time Feedback Optimization",
   arXiv:2312.00646, https://arxiv.org/abs/2312.00646. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_00646/README.md.
-/

public import Papers.arxiv_2312_00646.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Constraint Geometry, Unique Minimizers, Smoothness Bounds, Descent, and Error Bound

Constraint compactness and blockwise projection splitting (`3-Problem.tex:100-127`), strong
convexity and unique minimizers $x^*(t_\ell)$, positivity and Lipschitz
bounds (`5-Convergence.tex:5-35`), the Descent Lemma, and both the uncoupled counterexample and
repaired coupled global error
bound (`\label{lem:errorBound}`, `arXiv:2312.00646v1`).

## Formalization notes

In `3-Problem.tex:157-168`, $x \in \mathcal{X}$ and $y \in \mathcal{Y}$
are quantified independently without $y = C x$. `lemma1_unrepaired_counterexample` refutes the
uncoupled statement, while `lemma1_error_bound_global` and `lemma1_error_bound` establish the
global bound with $\lambda = (K_\ell + 1) / p$ when $y = C x$.
-/

public section

open Filter Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2312_00646

section HelpersAndDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasDerivAt_line {φ : E → ℝ} {g x d : E} {t : ℝ} (hφ : HasGradientAt φ g (x + t • d)) :
    HasDerivAt (fun s : ℝ ↦ φ (x + s • d)) ⟪g, d⟫_ℝ t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  have hcomp := HasFDerivAt.comp_hasDerivAt t (hasGradientAt_iff_hasFDerivAt.mp hφ) hline
  rwa [InnerProductSpace.toDual_apply_apply] at hcomp

private lemma strongConvexOn_univ_gradient_mono {φ : E → ℝ} {g : E → E} {p : ℝ}
    (hsc : StrongConvexOn univ p φ) (hg : ∀ x, HasGradientAt φ (g x) x) (x₁ x₂ : E) :
    p * ‖x₁ - x₂‖ ^ 2 ≤ ⟪g x₁ - g x₂, x₁ - x₂⟫_ℝ := by
  let ψ : E → ℝ := fun z ↦ φ z - p / 2 * ‖z‖ ^ 2
  have hψ_conv : ConvexOn ℝ univ ψ := strongConvexOn_iff_convex.mp hsc
  have hψ_grad : ∀ x, HasGradientAt ψ (g x - p • x) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := hasGradientAt_iff_hasFDerivAt.mp (hg x)
    have h2 := hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_mul_norm_sq_add p 0 x)
    simp only [add_zero] at h2; refine (h1.sub h2).congr_fderiv ?_; ext v; simp
  let h : ℝ → ℝ := fun t ↦ ψ (x₂ + t • (x₁ - x₂))
  have hh_conv : ConvexOn ℝ univ h := ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ by
    have hpt : x₂ + (a • t₁ + b • t₂) • (x₁ - x₂) =
        a • (x₂ + t₁ • (x₁ - x₂)) + b • (x₂ + t₂ • (x₁ - x₂)) :=
      calc x₂ + (a • t₁ + b • t₂) • (x₁ - x₂)
          = (a + b) • x₂ + (a * t₁ + b * t₂) • (x₁ - x₂) := by rw [hab, one_smul]; rfl
        _ = a • (x₂ + t₁ • (x₁ - x₂)) + b • (x₂ + t₂ • (x₁ - x₂)) := by
            simp only [add_smul, smul_add, mul_smul]; abel
    dsimp only [h]; rw [hpt]; exact hψ_conv.2 trivial trivial ha hb hab⟩
  have hd0 := hasDerivAt_line (φ := ψ) (x := x₂) (d := x₁ - x₂) (t := 0) (by simpa using hψ_grad x₂)
  have hd1 := hasDerivAt_line (φ := ψ) (x := x₂) (d := x₁ - x₂) (t := 1) (by simpa using hψ_grad x₁)
  have hle := (hh_conv.le_slope_of_hasDerivAt trivial trivial zero_lt_one hd0).trans
    (hh_conv.slope_le_of_hasDerivAt trivial trivial zero_lt_one hd1)
  have hdiff : ⟪g x₁ - p • x₁, x₁ - x₂⟫_ℝ - ⟪g x₂ - p • x₂, x₁ - x₂⟫_ℝ =
      ⟪g x₁ - g x₂, x₁ - x₂⟫_ℝ - p * ‖x₁ - x₂‖ ^ 2 := by
    rw [← inner_sub_left, show (g x₁ - p • x₁) - (g x₂ - p • x₂) =
      (g x₁ - g x₂) - p • (x₁ - x₂) by rw [smul_sub]; abel,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith

private lemma bddAbove_norm_fderiv_gradient {φ : E → ℝ} {K : Set E} (hφ : ContDiff ℝ 2 φ)
    (hK : IsCompact K) : BddAbove ((fun z ↦ ‖fderiv ℝ (gradient φ) z‖) '' K) :=
  (hK.image (((hφ.gradient_right (m := 1) (by norm_num)).continuous_fderiv
    one_ne_zero).norm)).bddAbove

private lemma le_norm_fderiv_gradient_of_unit {φ : E → ℝ} {p : ℝ} {z₀ u : E}
    (hφ : ContDiff ℝ 2 φ) (hsc : StrongConvexOn univ p φ) (hu : ‖u‖ = 1) :
    p ≤ ‖fderiv ℝ (gradient φ) z₀‖ := by
  have hg : ∀ z, HasGradientAt φ (gradient φ z) z :=
    fun z ↦ (hφ.differentiable (by norm_num) z).hasGradientAt
  have hgrad0 : HasFDerivAt (gradient φ) (fderiv ℝ (gradient φ) z₀) (z₀ + (0 : ℝ) • u) := by
    simpa using ((hφ.gradient_right (m := 1) (by norm_num)).differentiable
      one_ne_zero z₀).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ z₀ + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z₀
  have hs := (hasDerivAt_iff_tendsto_slope_zero.mp (HasFDerivAt.comp_hasDerivAt 0 hgrad0 hline))
    |>.mono_left (nhdsWithin_mono 0 fun _ (ht : _ ∈ Ioi (0 : ℝ)) ↦
      mem_compl_singleton_iff.mpr ht.out.ne')
  have htend : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (gradient φ (z₀ + t • u) - gradient φ z₀)‖)
      (𝓝[>] 0) (𝓝 ‖fderiv ℝ (gradient φ) z₀ u‖) := by
    simpa [Function.comp_apply, add_comm z₀] using hs.norm
  have hle_u : p ≤ ‖fderiv ℝ (gradient φ) z₀ u‖ := by
    refine ge_of_tendsto htend ?_; filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hmono := strongConvexOn_univ_gradient_mono hsc hg (z₀ + t • u) z₀
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, hu, mul_one] at hmono
    have hcs := (real_inner_le_norm (gradient φ (z₀ + t • u) - gradient φ z₀) (t • u)).trans_eq
      (by rw [norm_smul, Real.norm_of_nonneg ht.le, hu, mul_one])
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    exact (le_inv_mul_iff₀ ht).mpr (by nlinarith)
  exact hle_u.trans ((ContinuousLinearMap.le_opNorm _ u).trans_eq (by rw [hu, mul_one]))

private lemma isCompact_productSet_fin {N : ℕ} {F : Fin N → Type*}
    [∀ i, NormedAddCommGroup (F i)] {Ω : ∀ i : Fin N, Set (F i)} (hK : ∀ i, IsCompact (Ω i)) :
    IsCompact (Optimization.productSet Ω) := by
  have heq : Optimization.productSet Ω =
      (WithLp.toLp 2 : (∀ i, F i) → PiLp 2 F) '' (univ.pi Ω) := by
    ext x; simp only [Optimization.mem_productSet_iff, mem_image, mem_univ_pi]
    exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨y, hy, hxy⟩ i ↦ hxy ▸ hy i⟩
  exact heq ▸ (isCompact_univ_pi hK).image (PiLp.continuous_toLp 2 F)

private lemma add_mul_le_sqrt_jointPair {N : ℕ} {nBlock mBlock : Fin N → ℕ} (a b : ℝ)
    (x₁ x₂ : InputSpace nBlock) (y₁ y₂ : OutputSpace mBlock) :
    a * ‖x₁ - x₂‖ + b * ‖y₁ - y₂‖ ≤
      Real.sqrt (a ^ 2 + b ^ 2) * ‖jointPair x₁ y₁ - jointPair x₂ y₂‖ := by
  set r := Real.sqrt (a ^ 2 + b ^ 2) * ‖jointPair x₁ y₁ - jointPair x₂ y₂‖
  have hr : 0 ≤ r := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hsq : (a * ‖x₁ - x₂‖ + b * ‖y₁ - y₂‖) ^ 2 ≤ r ^ 2 := by
    dsimp only [r]; rw [mul_pow, Real.sq_sqrt (by positivity), norm_jointPair_sub_sq]
    nlinarith [sq_nonneg (a * ‖y₁ - y₂‖ - b * ‖x₁ - x₂‖)]
  nlinarith

/-! ### Descent Lemma -/

/-- Convex-domain Descent Lemma for $C^1$ functions with $K$-Lipschitz gradient on convex $S$. -/
theorem descent_on_convex {S : Set E} {φ : E → ℝ} {K : ℝ} (hS : Convex ℝ S) (hφ : ContDiff ℝ 1 φ)
    (hLip : ∀ u ∈ S, ∀ v ∈ S, ‖gradient φ u - gradient φ v‖ ≤ K * ‖u - v‖)
    {x y : E} (hx : x ∈ S) (hxy : x + y ∈ S) :
    φ (x + y) ≤ φ x + ⟪y, gradient φ x⟫_ℝ + (K / 2) * ‖y‖ ^ 2 := by
  let ψ : ℝ → ℝ := fun t ↦ φ (x + t • y)
  let B : ℝ → ℝ := fun t ↦ φ x + t * ⟪y, gradient φ x⟫_ℝ + (K * ‖y‖ ^ 2 / 2) * t ^ 2
  have hdiff : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hψ_der (t : ℝ) : HasDerivAt ψ ⟪y, gradient φ (x + t • y)⟫_ℝ t := by
    rw [real_inner_comm]; exact hasDerivAt_line (hdiff (x + t • y)).hasGradientAt
  have hB_der (t : ℝ) : HasDerivAt B (⟪y, gradient φ x⟫_ℝ + K * t * ‖y‖ ^ 2) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ φ x + s * ⟪y, gradient φ x⟫_ℝ) ⟪y, gradient φ x⟫_ℝ t := by
      simpa using ((hasDerivAt_id t).mul_const ⟪y, gradient φ x⟫_ℝ).const_add (φ x)
    exact h1.add (((hasDerivAt_pow 2 t).const_mul (K * ‖y‖ ^ 2 / 2)).congr_deriv (by ring))
  have hle := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (fun t _ ↦ (hψ_der t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hψ_der t).hasDerivWithinAt) (by simp [ψ, B])
    (fun t _ ↦ (hB_der t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB_der t).hasDerivWithinAt)
    (fun t ⟨ht0, ht1⟩ ↦ by
      have hmem : x + t • y ∈ S := by
        rw [show x + t • y = (1 - t) • x + t • (x + y) by rw [sub_smul, one_smul, smul_add]; abel]
        exact hS hx hxy (sub_nonneg.mpr ht1.le) ht0 (sub_add_cancel 1 t)
      have hdiff_inner : ⟪y, gradient φ (x + t • y) - gradient φ x⟫_ℝ ≤ K * t * ‖y‖ ^ 2 :=
        ((real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hLip _ hmem _ hx) (norm_nonneg y))).trans_eq
          (by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]; ring)
      rw [inner_sub_right] at hdiff_inner; linarith)
    ⟨zero_le_one, le_rfl⟩
  simpa [ψ, B, div_mul_eq_mul_div] using hle

/-- Global Descent Lemma (`main.tex:80-86`). -/
theorem lemma2_descent {φ : E → ℝ} {K : ℝ} (hφ : ContDiff ℝ 1 φ)
    (hLip : ∀ x y : E, ‖gradient φ x - gradient φ y‖ ≤ K * ‖x - y‖) (x y : E) :
    φ (x + y) ≤ φ x + ⟪y, gradient φ x⟫_ℝ + (K / 2) * ‖y‖ ^ 2 :=
  descent_on_convex convex_univ hφ (fun u _ v _ ↦ hLip u v) trivial trivial

end HelpersAndDescent

namespace FeedbackProblem

variable {N : ℕ} {nBlock mBlock : Fin N → ℕ} {P : FeedbackProblem N nBlock mBlock}

/-- Monotonicity $L_{x,\ell} \le M_{x,\ell}$. -/
theorem Lx_le_Mx (ℓ : ℕ) : P.Lx ℓ ≤ P.Mx ℓ := P.Mx_def ℓ ▸ le_max_left _ _
/-- Monotonicity $L_{y,\ell} \le M_{y,\ell}$. -/
theorem Ly_le_My (ℓ : ℕ) : P.Ly ℓ ≤ P.My ℓ := P.My_def ℓ ▸ le_max_left _ _

private lemma norm_adjoint_C_le (w : OutputSpace mBlock) :
    ‖ContinuousLinearMap.adjoint P.C w‖ ≤ ‖P.C‖ * ‖w‖ := by
  simpa [ContinuousLinearMap.adjoint.norm_map] using
    ContinuousLinearMap.le_opNorm (ContinuousLinearMap.adjoint P.C) w

/-! ### Constraint Set Geometry and Blockwise Projection Decomposition -/

section ConstraintGeometry

variable (hC : P.HasPolyhedralConstraints)
include hC

private lemma block_spec (i : Fin N) :
    (P.xBlock i).Nonempty ∧ IsCompact (P.xBlock i) ∧ TauCeti.IsConvexPolyhedron (P.xBlock i) :=
  (P.hasPolyhedralConstraints_def.mp hC).2.2.2.1 i

/-- Each per-agent input constraint block $\mathcal{X}_i$ is nonempty under Assumption 2. -/
theorem nonempty_xBlock (i : Fin N) : (P.xBlock i).Nonempty := (P.block_spec hC i).1
/-- Each per-agent input constraint block $\mathcal{X}_i$ is compact under Assumption 2. -/
theorem isCompact_xBlock (i : Fin N) : IsCompact (P.xBlock i) := (P.block_spec hC i).2.1
/-- Each per-agent input constraint block $\mathcal{X}_i$ is closed under Assumption 2. -/
theorem isClosed_xBlock (i : Fin N) : IsClosed (P.xBlock i) := (P.block_spec hC i).2.2.isClosed
/-- Each per-agent input constraint block $\mathcal{X}_i$ is convex under Assumption 2. -/
theorem convex_xBlock (i : Fin N) : Convex ℝ (P.xBlock i) := (P.block_spec hC i).2.2.convex
/-- The product input constraint set $\mathcal{X}$ is nonempty under Assumption 2. -/
theorem nonempty_xSet : P.xSet.Nonempty := by
  rw [P.xSet_def, Optimization.nonempty_productSet_iff]; exact P.nonempty_xBlock hC
/-- The product input constraint set $\mathcal{X}$ is closed under Assumption 2. -/
theorem isClosed_xSet : IsClosed P.xSet :=
  P.xSet_def ▸ Optimization.isClosed_productSet (P.isClosed_xBlock hC)
/-- The product input constraint set $\mathcal{X}$ is convex under Assumption 2. -/
theorem convex_xSet : Convex ℝ P.xSet :=
  P.xSet_def ▸ Optimization.convex_productSet (P.convex_xBlock hC)
/-- The product input constraint set $\mathcal{X}$ is compact under Assumption 2. -/
theorem isCompact_xSet : IsCompact P.xSet :=
  P.xSet_def ▸ isCompact_productSet_fin (P.isCompact_xBlock hC)
/-- The product input constraint set $\mathcal{X}$ is bounded under Assumption 2. -/
theorem isBounded_xSet : Bornology.IsBounded P.xSet := (P.isCompact_xSet hC).isBounded
/-- The product input constraint set $\mathcal{X}$ has positive diameter under Assumption 2. -/
theorem diam_xSet_pos : 0 < Metric.diam P.xSet := by
  obtain ⟨x, hx, y, hy, hxy⟩ := (P.hasPolyhedralConstraints_def.mp hC).2.2.2.2
  exact lt_of_lt_of_le (dist_pos.mpr hxy) (Metric.dist_le_diam_of_mem (P.isBounded_xSet hC) hx hy)
/-- The reachable plant output set $\mathcal{Y} = C(\mathcal{X})$ is nonempty under Assumption 2. -/
theorem nonempty_ySet : P.ySet.Nonempty := P.ySet_def ▸ (P.nonempty_xSet hC).image P.C
/-- The reachable plant output set $\mathcal{Y} = C(\mathcal{X})$ is compact under Assumption 2. -/
theorem isCompact_ySet : IsCompact P.ySet := P.ySet_def ▸ (P.isCompact_xSet hC).image P.C.continuous
/-- The reachable plant output set $\mathcal{Y} = C(\mathcal{X})$ is closed under Assumption 2. -/
theorem isClosed_ySet : IsClosed P.ySet := (P.isCompact_ySet hC).isClosed
/-- The reachable plant output set $\mathcal{Y} = C(\mathcal{X})$ is convex under Assumption 2. -/
theorem convex_ySet : Convex ℝ P.ySet :=
  P.ySet_def ▸ (P.convex_xSet hC).linear_image P.C.toLinearMap
/-- The reachable plant output set $\mathcal{Y} = C(\mathcal{X})$ is bounded under Assumption 2. -/
theorem isBounded_ySet : Bornology.IsBounded P.ySet := (P.isCompact_ySet hC).isBounded
/-- The block-output hull $\widehat{\mathcal{Y}}$ is nonempty under Assumption 2. -/
theorem nonempty_yBox : P.yBox.Nonempty := (P.nonempty_ySet hC).mono P.ySet_subset_yBox
/-- The block-output hull $\widehat{\mathcal{Y}}$ is compact under Assumption 2. -/
theorem isCompact_yBox : IsCompact P.yBox := by
  rw [P.yBox_def]; refine isCompact_productSet_fin fun j ↦ ?_
  rw [show (fun x ↦ (P.C x) j) = rowBlock P.C j from funext fun x ↦ (rowBlock_apply P.C j x).symm]
  exact (P.isCompact_xSet hC).image (rowBlock P.C j).continuous
/-- The block-output hull $\widehat{\mathcal{Y}}$ is closed under Assumption 2. -/
theorem isClosed_yBox : IsClosed P.yBox := (P.isCompact_yBox hC).isClosed
/-- The block-output hull $\widehat{\mathcal{Y}}$ is convex under Assumption 2. -/
theorem convex_yBox : Convex ℝ P.yBox := by
  rw [P.yBox_def]; refine Optimization.convex_productSet fun j ↦ ?_
  rw [show (fun x ↦ (P.C x) j) = (rowBlock P.C j).toLinearMap from
    funext fun x ↦ (rowBlock_apply P.C j x).symm]
  exact (P.convex_xSet hC).linear_image (rowBlock P.C j).toLinearMap
/-- The block-output hull $\widehat{\mathcal{Y}}$ is bounded under Assumption 2. -/
theorem isBounded_yBox : Bornology.IsBounded P.yBox := (P.isCompact_yBox hC).isBounded
/-- Metric projection onto $\mathcal{X}$ decomposes blockwise (`3-Problem.tex:125-126`). -/
theorem metricProj_xSet_apply (x : InputSpace nBlock) (i : Fin N) :
    Optimization.metricProj P.xSet x i = Optimization.metricProj (P.xBlock i) (x i) :=
  P.xSet_def ▸ Optimization.metricProj_productSet (P.nonempty_xBlock hC)
    (P.isClosed_xBlock hC) (P.convex_xBlock hC) x i
/-- Coordinate $i$ of $\bar{a}$ equals local update $\zeta_i(x, y)$ (`4-Update.tex:137-140`). -/
theorem centralUpdateMap_apply (ℓ : ℕ) (γ : ℝ) (x : InputSpace nBlock) (y : OutputSpace mBlock)
    (i : Fin N) : P.centralUpdateMap ℓ γ x y i = P.localUpdateMap ℓ γ i x y := by
  rw [P.centralUpdateMap_def, P.metricProj_xSet_apply hC, P.localUpdateMap_def,
    PiLp.sub_apply, PiLp.smul_apply, P.feedbackGrad_apply]
/-- Aggregated input dimension $n = \sum_{i=1}^N n_i$ is positive under Assumption 2. -/
theorem totalInputDim_pos : 0 < totalInputDim nBlock := by
  rcases P.hasPolyhedralConstraints_def.mp hC with ⟨hN, hn, _, _, _⟩
  exact totalInputDim_def nBlock ▸ lt_of_lt_of_le (hn ⟨0, hN⟩)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
/-- Because $m_i \ge 1$ for every agent, $N \le m = \sum_{i=1}^N m_i$ (`3-Problem.tex:114-116`). -/
theorem N_le_totalOutputDim : N ≤ totalOutputDim mBlock := by
  rcases P.hasPolyhedralConstraints_def.mp hC with ⟨_, _, hm, _, _⟩
  exact totalOutputDim_def mBlock ▸
    (by simp : N = ∑ _i : Fin N, 1).trans_le (Finset.sum_le_sum fun i _ ↦ hm i)
/-- Aggregated output dimension $m = \sum_{i=1}^N m_i$ is positive under Assumption 2. -/
theorem totalOutputDim_pos : 0 < totalOutputDim mBlock :=
  lt_of_lt_of_le (P.hasPolyhedralConstraints_def.mp hC).1 (P.N_le_totalOutputDim hC)

private lemma exists_unit_input : ∃ u : InputSpace nBlock, ‖u‖ = 1 := by
  rcases P.hasPolyhedralConstraints_def.mp hC with ⟨hN, hn, _, _, _⟩
  exact ⟨PiLp.single 2 ⟨0, hN⟩ (PiLp.single 2 ⟨0, hn ⟨0, hN⟩⟩ (1 : ℝ)),
    by rw [PiLp.norm_single, PiLp.norm_single, norm_one]⟩

private lemma exists_unit_output : ∃ v : OutputSpace mBlock, ‖v‖ = 1 := by
  rcases P.hasPolyhedralConstraints_def.mp hC with ⟨hN, _, hm, _, _⟩
  exact ⟨PiLp.single 2 ⟨0, hN⟩ (PiLp.single 2 ⟨0, hm ⟨0, hN⟩⟩ (1 : ℝ)),
    by rw [PiLp.norm_single, PiLp.norm_single, norm_one]⟩

end ConstraintGeometry

/-! ### Differentiability, Strong Convexity, Minimizer, and Smoothness Bounds -/

section ObjectiveConvexity

variable {T : ℕ} {p : ℝ} {ℓ : ℕ} (hConv : P.HasConvexObjectives T p) (hℓ : ℓ ≤ T)
include hConv hℓ

/-- Under Assumption 1, $\tilde{J}(x; t_\ell) = f(x; t_\ell) + g(C x; t_\ell)$ is $C^2$. -/
theorem contDiff_reducedObj : ContDiff ℝ 2 (P.reducedObj ℓ) := by
  rcases ((P.hasConvexObjectives_def T p).mp hConv).2 ℓ hℓ with ⟨hf, hg, _, _⟩
  exact (funext (P.reducedObj_def ℓ)) ▸ hf.add (hg.comp P.C.contDiff)
/-- Chain-rule gradient $\nabla \tilde{J}(x; t_\ell) = \nabla_x J(x, C x; t_\ell)$. -/
theorem hasGradientAt_reducedObj (x : InputSpace nBlock) :
    HasGradientAt (P.reducedObj ℓ) (P.feedbackGrad ℓ x (P.C x)) x := by
  rcases ((P.hasConvexObjectives_def T p).mp hConv).2 ℓ hℓ with ⟨hf, hg, _, _⟩
  have hf_g := hasGradientAt_iff_hasFDerivAt.mp ((hf.differentiable (by norm_num) x).hasGradientAt)
  have hg_g := hasGradientAt_iff_hasFDerivAt.mp
    ((hg.differentiable (by norm_num) (P.C x)).hasGradientAt)
  rw [show P.reducedObj ℓ = fun z ↦ P.f ℓ z + P.g ℓ (P.C z) from funext (P.reducedObj_def ℓ),
    P.feedbackGrad_def, hasGradientAt_iff_hasFDerivAt]
  refine (hf_g.add (hg_g.comp x P.C.hasFDerivAt)).congr_fderiv ?_
  ext v; simp [ContinuousLinearMap.adjoint_inner_left]
/-- Pointwise gradient formula $\nabla \tilde{J}(x; t_\ell) = \nabla_x J(x, C x; t_\ell)$. -/
theorem gradient_reducedObj (x : InputSpace nBlock) :
    gradient (P.reducedObj ℓ) x = P.feedbackGrad ℓ x (P.C x) :=
  (P.hasGradientAt_reducedObj hConv hℓ x).gradient
/-- $\tilde{J}(\cdot; t_\ell)$ is $p$-strongly convex under Assumption 1 (`3-Problem.tex:98-99`). -/
theorem strongConvexOn_reducedObj : StrongConvexOn univ p (P.reducedObj ℓ) := by
  rcases (P.hasConvexObjectives_def T p).mp hConv with ⟨hp, hall⟩
  rcases hall ℓ hℓ with ⟨_, _, hf_sc, hg_sc⟩
  have hg_conv : ConvexOn ℝ univ (P.g ℓ) := strongConvexOn_zero.mp (hg_sc.mono hp.le)
  have hgC_conv : ConvexOn ℝ univ (fun x ↦ P.g ℓ (P.C x)) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [map_add, map_smul]; exact hg_conv.2 trivial trivial ha hb hab⟩
  rw [show P.reducedObj ℓ = P.f ℓ + fun x ↦ P.g ℓ (P.C x) from funext (P.reducedObj_def ℓ)]
  simpa [StrongConvexOn] using hf_sc.add hgC_conv.uniformConvexOn_zero
/-- $p$-strong monotonicity of $x \mapsto \nabla_x J(x, C x; t_\ell)$ under Assumption 1. -/
theorem strong_monotone_feedbackGrad (x₁ x₂ : InputSpace nBlock) :
    p * ‖x₁ - x₂‖ ^ 2 ≤
      ⟪P.feedbackGrad ℓ x₁ (P.C x₁) - P.feedbackGrad ℓ x₂ (P.C x₂), x₁ - x₂⟫_ℝ :=
  strongConvexOn_univ_gradient_mono (P.strongConvexOn_reducedObj hConv hℓ)
    (P.hasGradientAt_reducedObj hConv hℓ) x₁ x₂

end ObjectiveConvexity

section MinimizerAndSmoothness

variable {T : ℕ} {p : ℝ} {ℓ : ℕ}
  (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints) (hℓ : ℓ ≤ T)
include hConv hC hℓ

/-- Unique constrained minimizer of $\tilde{J}(\cdot; t_\ell)$ on $\mathcal{X}$
(`3-Problem.tex:147-153`). -/
theorem existsUnique_minimizer : ∃! x, x ∈ P.xSet ∧ IsMinOn (P.reducedObj ℓ) P.xSet x := by
  have hp : 0 < p := ((P.hasConvexObjectives_def T p).mp hConv).1
  have hstrict := (P.strongConvexOn_reducedObj hConv hℓ).strictConvexOn hp
  obtain ⟨x₀, hx₀, hmin₀⟩ := (P.isCompact_xSet hC).exists_isMinOn (P.nonempty_xSet hC)
    (P.contDiff_reducedObj hConv hℓ).continuous.continuousOn
  refine ⟨x₀, ⟨hx₀, hmin₀⟩, fun x ⟨hx, hmin⟩ ↦ ?_⟩; by_contra hne
  have hmid : (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • x₀ ∈ P.xSet :=
    (P.convex_xSet hC) hx hx₀ (by norm_num) (by norm_num) (by norm_num)
  have hlt := @hstrict.2 x trivial x₀ trivial hne (2⁻¹ : ℝ) (2⁻¹ : ℝ)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hlt
  linarith [isMinOn_iff.mp hmin _ hmid, isMinOn_iff.mp hmin₀ _ hmid]

private lemma xStar_spec : P.xStar ℓ ∈ P.xSet ∧ IsMinOn (P.reducedObj ℓ) P.xSet (P.xStar ℓ) := by
  obtain ⟨x₀, hx₀, _⟩ := P.existsUnique_minimizer hConv hC hℓ
  have hex : ∃ x ∈ P.xSet, IsMinOn (P.reducedObj ℓ) P.xSet x := ⟨x₀, hx₀.1, hx₀.2⟩
  rw [P.xStar_def, dite_eq_left hex]; exact Classical.choose_spec hex

/-- Feasibility $x^*(t_\ell) \in \mathcal{X}$ of the canonical minimizer (`\eqref{eq:solution}`). -/
theorem xStar_mem : P.xStar ℓ ∈ P.xSet := (P.xStar_spec hConv hC hℓ).1
/-- Feasibility $y^*(t_\ell) = C x^*(t_\ell) \in \mathcal{Y}$ of the optimal plant output. -/
theorem yStar_mem : P.yStar ℓ ∈ P.ySet :=
  P.yStar_def ℓ ▸ P.mem_ySet_iff.mpr ⟨P.xStar ℓ, P.xStar_mem hConv hC hℓ, rfl⟩
/-- `P.xStar ℓ` minimizes $\tilde{J}(\cdot; t_\ell)$ over $\mathcal{X}$ (`\eqref{eq:solution}`). -/
theorem isMinOn_xStar : IsMinOn (P.reducedObj ℓ) P.xSet (P.xStar ℓ) := (P.xStar_spec hConv hC hℓ).2
/-- Optimality $\tilde{J}(x^*(t_\ell); t_\ell) \le \tilde{J}(x; t_\ell)$ for $x \in \mathcal{X}$. -/
theorem reducedObj_xStar_le {x : InputSpace nBlock} (hx : x ∈ P.xSet) :
    P.reducedObj ℓ (P.xStar ℓ) ≤ P.reducedObj ℓ x :=
  isMinOn_iff.mp (P.isMinOn_xStar hConv hC hℓ) x hx
/-- Coupled optimality $J(x^*(t_\ell), y^*(t_\ell); t_\ell) \le J(x, C x; t_\ell)$ on $\mathcal{X}$.
-/
theorem obj_xStar_le {x : InputSpace nBlock} (hx : x ∈ P.xSet) :
    P.obj ℓ (P.xStar ℓ) (P.yStar ℓ) ≤ P.obj ℓ x (P.C x) := by
  rw [P.yStar_def, P.obj_apply_C, P.obj_apply_C]; exact P.reducedObj_xStar_le hConv hC hℓ hx
/-- Uniqueness of the constrained minimizer $x^*(t_\ell)$ on $\mathcal{X}$. -/
theorem eq_xStar_of_isMinOn {x : InputSpace nBlock} (hx : x ∈ P.xSet)
    (hmin : IsMinOn (P.reducedObj ℓ) P.xSet x) : x = P.xStar ℓ := by
  obtain ⟨z, _, huniq⟩ := P.existsUnique_minimizer hConv hC hℓ
  exact (huniq x ⟨hx, hmin⟩).trans (huniq (P.xStar ℓ) (P.xStar_spec hConv hC hℓ)).symm
/-- First-order variational optimality at $x^*(t_\ell)$ over $\mathcal{X}$. -/
theorem first_order_optimality_xStar {x : InputSpace nBlock} (hx : x ∈ P.xSet) :
    0 ≤ ⟪P.feedbackGrad ℓ (P.xStar ℓ) (P.yStar ℓ), x - P.xStar ℓ⟫_ℝ := by
  set xs := P.xStar ℓ; rw [P.yStar_def]
  have hder := hasDerivAt_line (φ := P.reducedObj ℓ) (x := xs) (d := x - xs) (t := 0)
    (by simpa using P.hasGradientAt_reducedObj hConv hℓ xs)
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
    hder.hasDerivWithinAt) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
  have hmem : xs + t • (x - xs) ∈ P.xSet := by
    rw [show xs + t • (x - xs) = (1 - t) • xs + t • x by rw [sub_smul, one_smul, smul_sub]; abel]
    exact (P.convex_xSet hC) (P.xStar_mem hConv hC hℓ) hx (sub_nonneg.mpr ht1.le) ht0.le
      (sub_add_cancel 1 t)
  have hle : P.reducedObj ℓ (xs + (0 : ℝ) • (x - xs)) ≤ P.reducedObj ℓ (xs + t • (x - xs)) := by
    simpa using P.reducedObj_xStar_le hConv hC hℓ hmem
  rw [slope_def_field, sub_zero]; exact div_nonneg (sub_nonneg.mpr hle) ht0.le

private lemma norm_fderiv_gradient_f_le {x : InputSpace nBlock} (hx : x ∈ P.xSet) :
    ‖fderiv ℝ (gradient (P.f ℓ)) x‖ ≤ P.Lx ℓ := by
  rcases ((P.hasConvexObjectives_def T p).mp hConv).2 ℓ hℓ with ⟨hf, _, _, _⟩
  exact P.Lx_def ℓ ▸ le_csSup (bddAbove_norm_fderiv_gradient hf (P.isCompact_xSet hC))
    (mem_image_of_mem _ hx)

private lemma norm_fderiv_gradient_g_le {y : OutputSpace mBlock} (hy : y ∈ P.yBox) :
    ‖fderiv ℝ (gradient (P.g ℓ)) y‖ ≤ P.Ly ℓ := by
  rcases ((P.hasConvexObjectives_def T p).mp hConv).2 ℓ hℓ with ⟨_, hg, _, _⟩
  exact P.Ly_def ℓ ▸ le_csSup (bddAbove_norm_fderiv_gradient hg (P.isCompact_yBox hC))
    (mem_image_of_mem _ hy)

/-- Strong convexity modulus $p$ is bounded above by $L_{x,\ell}$ on $\mathcal{X}$. -/
theorem p_le_Lx : p ≤ P.Lx ℓ := by
  rcases ((P.hasConvexObjectives_def T p).mp hConv).2 ℓ hℓ with ⟨hf, _, hf_sc, _⟩
  obtain ⟨x₀, hx₀⟩ := P.nonempty_xSet hC; obtain ⟨u, hu⟩ := P.exists_unit_input hC
  exact (le_norm_fderiv_gradient_of_unit hf hf_sc hu).trans
    (P.norm_fderiv_gradient_f_le hConv hC hℓ hx₀)
/-- Strict positivity $L_{x,\ell} > 0$ under Assumptions 1 and 2 (`5-Convergence.tex:7`). -/
theorem Lx_pos : 0 < P.Lx ℓ :=
  lt_of_lt_of_le ((P.hasConvexObjectives_def T p).mp hConv).1 (P.p_le_Lx hConv hC hℓ)
/-- Strong convexity modulus $p$ is bounded above by $L_{y,\ell}$ on $\widehat{\mathcal{Y}}$. -/
theorem p_le_Ly : p ≤ P.Ly ℓ := by
  rcases ((P.hasConvexObjectives_def T p).mp hConv).2 ℓ hℓ with ⟨_, hg, _, hg_sc⟩
  obtain ⟨y₀, hy₀⟩ := P.nonempty_yBox hC; obtain ⟨v, hv⟩ := P.exists_unit_output hC
  exact (le_norm_fderiv_gradient_of_unit hg hg_sc hv).trans
    (P.norm_fderiv_gradient_g_le hConv hC hℓ hy₀)
/-- Strict positivity $L_{y,\ell} > 0$ under Assumptions 1 and 2 (`5-Convergence.tex:7`). -/
theorem Ly_pos : 0 < P.Ly ℓ :=
  lt_of_lt_of_le ((P.hasConvexObjectives_def T p).mp hConv).1 (P.p_le_Ly hConv hC hℓ)
/-- Strict positivity $M_{x,\ell} > 0$ (`\eqref{eq:gradbound}`). -/
theorem Mx_pos : 0 < P.Mx ℓ := lt_of_lt_of_le (P.Lx_pos hConv hC hℓ) (P.Lx_le_Mx ℓ)
/-- Strict positivity $M_{y,\ell} > 0$ (`\eqref{eq:gradbound}`). -/
theorem My_pos : 0 < P.My ℓ := lt_of_lt_of_le (P.Ly_pos hConv hC hℓ) (P.Ly_le_My ℓ)
/-- Strict positivity $L_{J,\ell} > 0$ (`5-Convergence.tex:22`). -/
theorem LJ_pos : 0 < P.LJ ℓ := by
  have hMx := P.Mx_pos hConv hC hℓ; rw [P.LJ_def]; exact Real.sqrt_pos.mpr (by positivity)
/-- Strict positivity $L_\ell > 0$ (`5-Convergence.tex:31`). -/
theorem Lt_pos : 0 < P.Lt ℓ := by
  have hLx := P.Lx_pos hConv hC hℓ; rw [P.Lt_def]; exact Real.sqrt_pos.mpr (by positivity)
/-- Lower bound $p \le K_\ell = L_{x,\ell} + L_{y,\ell} \lVert C \rVert^2$. -/
theorem p_le_KConst : p ≤ P.KConst ℓ := by
  have hLx := P.p_le_Lx hConv hC hℓ; have hLy := (P.Ly_pos hConv hC hℓ).le
  rw [P.KConst_def]; nlinarith [sq_nonneg ‖P.C‖]
/-- Strict positivity $K_\ell > 0$. -/
theorem KConst_pos : 0 < P.KConst ℓ :=
  lt_of_lt_of_le ((P.hasConvexObjectives_def T p).mp hConv).1 (P.p_le_KConst hConv hC hℓ)
/-- Strict lower bound $1 < \lambda = (K_\ell + 1) / p$ on the error-bound constant. -/
theorem one_lt_errBoundLam : 1 < P.errBoundLam p ℓ := by
  have hp := ((P.hasConvexObjectives_def T p).mp hConv).1
  have hK := P.p_le_KConst hConv hC hℓ; rw [P.errBoundLam_def, one_lt_div hp]; linarith
/-- Strict positivity $\lambda = (K_\ell + 1) / p > 0$. -/
theorem errBoundLam_pos : 0 < P.errBoundLam p ℓ :=
  lt_trans zero_lt_one (P.one_lt_errBoundLam hConv hC hℓ)
/-- Gradient bound $\lVert \nabla_x f(x; t_\ell) \rVert \le M_{x,\ell}$ (`\eqref{eq:gradbound}`). -/
theorem norm_gradient_f_le {x : InputSpace nBlock} (hx : x ∈ P.xSet) :
    ‖gradient (P.f ℓ) x‖ ≤ P.Mx ℓ := by
  rcases ((P.hasConvexObjectives_def T p).mp hConv).2 ℓ hℓ with ⟨hf, _, _, _⟩
  have hbdd := ((P.isCompact_xSet hC).image (hf.continuous_gradient (by norm_num)).norm).bddAbove
  rw [P.Mx_def]; exact (le_csSup hbdd (mem_image_of_mem _ hx)).trans (le_max_right _ _)
/-- Gradient bound $\lVert \nabla_y g(y; t_\ell) \rVert \le M_{y,\ell}$ (`\eqref{eq:gradbound}`). -/
theorem norm_gradient_g_le {y : OutputSpace mBlock} (hy : y ∈ P.yBox) :
    ‖gradient (P.g ℓ) y‖ ≤ P.My ℓ := by
  rcases ((P.hasConvexObjectives_def T p).mp hConv).2 ℓ hℓ with ⟨_, hg, _, _⟩
  have hbdd := ((P.isCompact_yBox hC).image (hg.continuous_gradient (by norm_num)).norm).bddAbove
  rw [P.My_def]; exact (le_csSup hbdd (mem_image_of_mem _ hy)).trans (le_max_right _ _)
/-- Lipschitz bound on $\nabla_x f(\cdot; t_\ell)$ over $\mathcal{X}$ (`5-Convergence.tex:9`). -/
theorem norm_gradient_f_sub_le {x₁ x₂ : InputSpace nBlock} (hx₁ : x₁ ∈ P.xSet)
    (hx₂ : x₂ ∈ P.xSet) : ‖gradient (P.f ℓ) x₁ - gradient (P.f ℓ) x₂‖ ≤ P.Lx ℓ * ‖x₁ - x₂‖ := by
  rcases ((P.hasConvexObjectives_def T p).mp hConv).2 ℓ hℓ with ⟨hf, _, _, _⟩
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ (hf.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
    (fun _ hx ↦ P.norm_fderiv_gradient_f_le hConv hC hℓ hx) (P.convex_xSet hC) hx₂ hx₁
/-- Lipschitz bound on $\nabla_y g(\cdot; t_\ell)$ over $\widehat{\mathcal{Y}}$. -/
theorem norm_gradient_g_sub_le {y₁ y₂ : OutputSpace mBlock} (hy₁ : y₁ ∈ P.yBox)
    (hy₂ : y₂ ∈ P.yBox) : ‖gradient (P.g ℓ) y₁ - gradient (P.g ℓ) y₂‖ ≤ P.Ly ℓ * ‖y₁ - y₂‖ := by
  rcases ((P.hasConvexObjectives_def T p).mp hConv).2 ℓ hℓ with ⟨_, hg, _, _⟩
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ (hg.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero y)
    (fun _ hy ↦ P.norm_fderiv_gradient_g_le hConv hC hℓ hy) (P.convex_yBox hC) hy₂ hy₁
/-- Joint Lipschitz bound for $J(\cdot, \cdot; t_\ell)$ (`5-Convergence.tex:24-26`). -/
theorem abs_obj_sub_le {x₁ x₂ : InputSpace nBlock} {y₁ y₂ : OutputSpace mBlock}
    (hx₁ : x₁ ∈ P.xSet) (hx₂ : x₂ ∈ P.xSet) (hy₁ : y₁ ∈ P.yBox) (hy₂ : y₂ ∈ P.yBox) :
    |P.obj ℓ x₁ y₁ - P.obj ℓ x₂ y₂| ≤ P.LJ ℓ * ‖jointPair x₁ y₁ - jointPair x₂ y₂‖ := by
  rcases ((P.hasConvexObjectives_def T p).mp hConv).2 ℓ hℓ with ⟨hf, hg, _, _⟩
  have hf_sub : |P.f ℓ x₁ - P.f ℓ x₂| ≤ P.Mx ℓ * ‖x₁ - x₂‖ := by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ hf.differentiable (by norm_num) x)
      (fun x hx ↦ (TauCeti.norm_gradient_eq_norm_fderiv (P.f ℓ) x).symm.trans_le
        (P.norm_gradient_f_le hConv hC hℓ hx)) (P.convex_xSet hC) hx₂ hx₁
  have hg_sub : |P.g ℓ y₁ - P.g ℓ y₂| ≤ P.My ℓ * ‖y₁ - y₂‖ := by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ hg.differentiable (by norm_num) y)
      (fun y hy ↦ (TauCeti.norm_gradient_eq_norm_fderiv (P.g ℓ) y).symm.trans_le
        (P.norm_gradient_g_le hConv hC hℓ hy)) (P.convex_yBox hC) hy₂ hy₁
  rw [P.obj_def, P.obj_def, P.LJ_def, show P.f ℓ x₁ + P.g ℓ y₁ - (P.f ℓ x₂ + P.g ℓ y₂) =
    (P.f ℓ x₁ - P.f ℓ x₂) + (P.g ℓ y₁ - P.g ℓ y₂) by ring]
  exact ((abs_add_le _ _).trans (add_le_add hf_sub hg_sub)).trans
    (add_mul_le_sqrt_jointPair (P.Mx ℓ) (P.My ℓ) x₁ x₂ y₁ y₂)
/-- Joint Lipschitz bound for $\nabla_x J(\cdot, \cdot; t_\ell)$ (`5-Convergence.tex:33-35`). -/
theorem norm_feedbackGrad_sub_le {x₁ x₂ : InputSpace nBlock} {y₁ y₂ : OutputSpace mBlock}
    (hx₁ : x₁ ∈ P.xSet) (hx₂ : x₂ ∈ P.xSet) (hy₁ : y₁ ∈ P.yBox) (hy₂ : y₂ ∈ P.yBox) :
    ‖P.feedbackGrad ℓ x₁ y₁ - P.feedbackGrad ℓ x₂ y₂‖ ≤
      P.Lt ℓ * ‖jointPair x₁ y₁ - jointPair x₂ y₂‖ := by
  have htri : ‖P.feedbackGrad ℓ x₁ y₁ - P.feedbackGrad ℓ x₂ y₂‖ ≤
      P.Lx ℓ * ‖x₁ - x₂‖ + (‖P.C‖ * P.Ly ℓ) * ‖y₁ - y₂‖ := by
    rw [P.feedbackGrad_def, P.feedbackGrad_def, add_sub_add_comm, ← map_sub]
    refine (norm_add_le _ _).trans (add_le_add (P.norm_gradient_f_sub_le hConv hC hℓ hx₁ hx₂) ?_)
    exact (P.norm_adjoint_C_le _).trans (by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left
        (P.norm_gradient_g_sub_le hConv hC hℓ hy₁ hy₂) (norm_nonneg P.C))
  rw [P.Lt_def]; exact htri.trans (add_mul_le_sqrt_jointPair (P.Lx ℓ) (‖P.C‖ * P.Ly ℓ) x₁ x₂ y₁ y₂)
/-- Coupled $K_\ell$-Lipschitz bound on $x \mapsto \nabla_x J(x, C x; t_\ell)$ on $\mathcal{X}$. -/
theorem norm_reducedGrad_sub_le {x₁ x₂ : InputSpace nBlock} (hx₁ : x₁ ∈ P.xSet)
    (hx₂ : x₂ ∈ P.xSet) :
    ‖P.feedbackGrad ℓ x₁ (P.C x₁) - P.feedbackGrad ℓ x₂ (P.C x₂)‖ ≤ P.KConst ℓ * ‖x₁ - x₂‖ := by
  have hy₁ : P.C x₁ ∈ P.yBox := P.ySet_subset_yBox (P.mem_ySet_iff.mpr ⟨x₁, hx₁, rfl⟩)
  have hy₂ : P.C x₂ ∈ P.yBox := P.ySet_subset_yBox (P.mem_ySet_iff.mpr ⟨x₂, hx₂, rfl⟩)
  have hC_sub : ‖P.C x₁ - P.C x₂‖ ≤ ‖P.C‖ * ‖x₁ - x₂‖ :=
    (map_sub P.C x₁ x₂) ▸ P.C.le_opNorm (x₁ - x₂)
  rw [P.feedbackGrad_def, P.feedbackGrad_def, add_sub_add_comm, ← map_sub, P.KConst_def]
  calc ‖(gradient (P.f ℓ) x₁ - gradient (P.f ℓ) x₂) +
        ContinuousLinearMap.adjoint P.C (gradient (P.g ℓ) (P.C x₁) - gradient (P.g ℓ) (P.C x₂))‖
      ≤ P.Lx ℓ * ‖x₁ - x₂‖ + ‖P.C‖ * (P.Ly ℓ * (‖P.C‖ * ‖x₁ - x₂‖)) :=
        (norm_add_le _ _).trans (add_le_add (P.norm_gradient_f_sub_le hConv hC hℓ hx₁ hx₂)
          ((P.norm_adjoint_C_le _).trans (mul_le_mul_of_nonneg_left
            ((P.norm_gradient_g_sub_le hConv hC hℓ hy₁ hy₂).trans
              (mul_le_mul_of_nonneg_left hC_sub (P.Ly_pos hConv hC hℓ).le)) (norm_nonneg P.C))))
    _ = (P.Lx ℓ + P.Ly ℓ * ‖P.C‖ ^ 2) * ‖x₁ - x₂‖ := by ring
/-- Quadratic upper bound for $f(\cdot; t_\ell)$ across any step $x, x + s \in \mathcal{X}$. -/
theorem f_step_le {x s : InputSpace nBlock} (hx : x ∈ P.xSet) (hxs : x + s ∈ P.xSet) :
    P.f ℓ (x + s) ≤ P.f ℓ x + ⟪s, gradient (P.f ℓ) x⟫_ℝ + (P.Lx ℓ / 2) * ‖s‖ ^ 2 :=
  descent_on_convex (P.convex_xSet hC)
    ((((P.hasConvexObjectives_def T p).mp hConv).2 ℓ hℓ).1.of_le (by norm_num))
    (fun _ hu _ hv ↦ P.norm_gradient_f_sub_le hConv hC hℓ hu hv) hx hxs
/-- Quadratic bound for $g(\cdot; t_\ell)$ across $y, y + q \in \widehat{\mathcal{Y}}$. -/
theorem g_step_le {y q : OutputSpace mBlock} (hy : y ∈ P.yBox) (hyq : y + q ∈ P.yBox) :
    P.g ℓ (y + q) ≤ P.g ℓ y + ⟪q, gradient (P.g ℓ) y⟫_ℝ + (P.Ly ℓ / 2) * ‖q‖ ^ 2 :=
  descent_on_convex (P.convex_yBox hC)
    ((((P.hasConvexObjectives_def T p).mp hConv).2 ℓ hℓ).2.1.of_le (by norm_num))
    (fun _ hu _ hv ↦ P.norm_gradient_g_sub_le hConv hC hℓ hu hv) hy hyq

end MinimizerAndSmoothness

end FeedbackProblem

/-! ### Error Bound Condition and Uncoupled Counterexample -/

section ErrorBound

/-- Counterexample refuting the uncoupled quantification $x \in \mathcal{X}, y \in \mathcal{Y}$ in
`3-Problem.tex:157-168`: on $[-1, 1]$ with $C = I$ and quadratic $f, g$
($x^*(t_0) = 0$), $x = 1/2$ and $y = -1/2$ give $\nabla_x J(x, y; t_0) = 0$ while
$\lVert x - x^*(t_0) \rVert = 1/2 > 0$. -/
theorem lemma1_unrepaired_counterexample :
    ∃ (P : FeedbackProblem 1 (fun _ ↦ 1) (fun _ ↦ 1)),
      P.HasConvexObjectives 0 1 ∧ P.HasPolyhedralConstraints ∧
      ∃ ϖ > 0, ∀ υ > 0, ∀ lam > 0,
        ∃ x ∈ P.xSet, ∃ y ∈ P.ySet,
          P.obj 0 x y ≤ ϖ ∧ (∀ γ > 0, ‖x - P.centralUpdateMap 0 γ x y‖ ≤ υ) ∧
          ¬ (‖x - P.xStar 0‖ ≤ lam * ‖x - P.centralUpdateMap 0 1 x y‖) ∧
          ∀ γ > 0, ¬ (‖x - P.xStar 0‖ ≤
            lam * max 1 γ⁻¹ * ‖x - P.centralUpdateMap 0 γ x y‖) := by
  let E1 := AgentInputSpace (fun _ : Fin 1 ↦ 1) 0
  let S1 := InputSpace (fun _ : Fin 1 ↦ 1)
  let proj0 : E1 →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℝ) 0
  let gIneq : Fin 2 → (E1 →ᴬ[ℝ] ℝ) :=
    ![proj0.toContinuousAffineMap - ContinuousAffineMap.const ℝ E1 1,
      (-proj0).toContinuousAffineMap - ContinuousAffineMap.const ℝ E1 1]
  let X0 : Set E1 := {v | ∀ j : Fin 2, gIneq j v ≤ 0}
  have hX0_iff (v : E1) : v ∈ X0 ↔ -1 ≤ v 0 ∧ v 0 ≤ 1 := by
    dsimp only [X0]; rw [mem_ofPred_eq, Fin.forall_fin_two]
    change (v 0 - 1 ≤ 0 ∧ -v 0 - 1 ≤ 0) ↔ -1 ≤ v 0 ∧ v 0 ≤ 1
    constructor <;> intro h <;> constructor <;> linarith
  have hX0_comp : IsCompact X0 := by
    have heq : X0 = (WithLp.toLp 2 : (Fin 1 → ℝ) → E1) '' (univ.pi fun _ ↦ Icc (-1 : ℝ) 1) := by
      ext v; rw [hX0_iff]; simp only [mem_image, mem_univ_pi, Fin.forall_fin_one, mem_Icc]
      exact ⟨fun hv ↦ ⟨v.ofLp, hv, rfl⟩, fun ⟨w, hw, hvw⟩ ↦ hvw ▸ hw⟩
    exact heq ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  let P : FeedbackProblem 1 (fun _ ↦ 1) (fun _ ↦ 1) :=
    { f := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2, g := fun _ y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
      C := ContinuousLinearMap.id ℝ S1, xBlock := fun _ ↦ X0, t := fun ℓ ↦ (ℓ : ℝ) }
  have hquad_sc : StrongConvexOn univ 1 (fun x : S1 ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
    rw [strongConvexOn_iff_convex]
    simpa [sub_self] using convexOn_const (0 : ℝ) (convex_univ (E := S1))
  have hConv : P.HasConvexObjectives 0 1 := (P.hasConvexObjectives_def 0 1).mpr
    ⟨one_pos, fun _ _ ↦ ⟨contDiff_const.mul (contDiff_norm_sq ℝ),
      contDiff_const.mul (contDiff_norm_sq ℝ), hquad_sc, hquad_sc⟩⟩
  let e : S1 := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        PiLp.norm_sq_eq_of_L2, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      change ‖(1 : ℝ)‖ ^ 2 = 1; rw [norm_one, one_pow]
    nlinarith [norm_nonneg e]
  have hsmul_mem (c : ℝ) (hc1 : -1 ≤ c) (hc2 : c ≤ 1) : c • e ∈ P.xSet := by
    rw [P.mem_xSet_iff]; intro i; fin_cases i; change (c • e) 0 ∈ X0; rw [hX0_iff]
    change -1 ≤ c * 1 ∧ c * 1 ≤ 1; exact ⟨by linarith, by linarith⟩
  have h0_mem : (0 : S1) ∈ P.xSet := by simpa using hsmul_mem 0 (by norm_num) (by norm_num)
  have he_mem : e ∈ P.xSet := by simpa using hsmul_mem 1 (by norm_num) (by norm_num)
  have hC : P.HasPolyhedralConstraints := (P.hasPolyhedralConstraints_def).mpr
    ⟨Nat.one_pos, fun _ ↦ Nat.one_pos, fun _ ↦ Nat.one_pos,
      fun _ ↦ ⟨⟨0, (hX0_iff 0).mpr (by norm_num)⟩, hX0_comp,
        TauCeti.isConvexPolyhedron_setOf_forall gIneq⟩,
      ⟨0, h0_mem, e, he_mem, fun h0e ↦ by
        have hnorm := congrArg norm h0e; rw [norm_zero, he_norm] at hnorm; norm_num at hnorm⟩⟩
  have hxStar : P.xStar 0 = 0 := by
    symm; refine P.eq_xStar_of_isMinOn hConv hC le_rfl h0_mem (isMinOn_iff.mpr fun z _ ↦ ?_)
    rw [P.reducedObj_def, P.reducedObj_def]; dsimp only [P]
    rw [ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, norm_zero]
    nlinarith [sq_nonneg ‖z‖]
  refine ⟨P, hConv, hC, 1, one_pos, fun υ hυ lam _ ↦ ?_⟩
  let x : S1 := (1 / 2 : ℝ) • e; let y : S1 := (-1 / 2 : ℝ) • e
  have hx_mem : x ∈ P.xSet := hsmul_mem (1 / 2) (by norm_num) (by norm_num)
  have hy_mem : y ∈ P.ySet := P.mem_ySet_iff.mpr
    ⟨y, hsmul_mem (-1 / 2) (by norm_num) (by norm_num), rfl⟩
  have hgrad_id (z : S1) : gradient (fun w : S1 ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) z = z := by
    simpa using TauCeti.gradient_mul_norm_sq_add (E := S1) 1 0 z
  have hfg : P.feedbackGrad 0 x y = 0 := by
    rw [P.feedbackGrad_def]; dsimp only [P]
    rw [hgrad_id x, hgrad_id y, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
    dsimp only [x, y]; rw [← add_smul]; norm_num
  have hupd (γ : ℝ) : P.centralUpdateMap 0 γ x y = x := by
    rw [P.centralUpdateMap_def, hfg, smul_zero, sub_zero, Optimization.metricProj_eq_self hx_mem]
  have hsmul_norm (c : ℝ) : ‖c • e‖ = |c| := by rw [norm_smul, Real.norm_eq_abs, he_norm, mul_one]
  refine ⟨x, hx_mem, y, hy_mem, ?_, fun γ _ ↦ ?_, ?_, fun γ _ ↦ ?_⟩
  · rw [P.obj_def]; dsimp only [P, x, y]; rw [hsmul_norm, hsmul_norm]; norm_num
  · rw [hupd γ, sub_self, norm_zero]; exact hυ.le
  · rw [hxStar, sub_zero, hupd 1, sub_self, norm_zero, mul_zero]; dsimp only [x]
    rw [hsmul_norm]; norm_num
  · rw [hxStar, sub_zero, hupd γ, sub_self, norm_zero, mul_zero]; dsimp only [x]
    rw [hsmul_norm]; norm_num

section RepairedBound

variable {N : ℕ} {nBlock mBlock : Fin N → ℕ} {P : FeedbackProblem N nBlock mBlock}
  {T : ℕ} {p : ℝ} {ℓ : ℕ}
  (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints) (hℓ : ℓ ≤ T)
include hConv hC hℓ

/-- Global unit-stepsize error bound (`\label{lem:errorBound}`, $\gamma_\ell = 1$, $y = C x$). -/
theorem lemma1_error_bound_unit {x : InputSpace nBlock} (hx : x ∈ P.xSet) :
    ‖x - P.xStar ℓ‖ ≤ P.errBoundLam p ℓ * ‖x - P.centralUpdateMap ℓ 1 x (P.C x)‖ := by
  have hp : 0 < p := ((P.hasConvexObjectives_def T p).mp hConv).1
  set xStar := P.xStar ℓ; set g := P.feedbackGrad ℓ x (P.C x)
  set gStar := P.feedbackGrad ℓ xStar (P.C xStar); set z := P.centralUpdateMap ℓ 1 x (P.C x)
  have hxStar : xStar ∈ P.xSet := P.xStar_mem hConv hC hℓ
  have hz_eq : z = Optimization.metricProj P.xSet (x - g) := by
    dsimp only [z, g]; rw [P.centralUpdateMap_def, one_smul]
  have hz_mem : z ∈ P.xSet := hz_eq ▸ Optimization.metricProj_mem (P.nonempty_xSet hC)
    (P.isClosed_xSet hC) (P.convex_xSet hC) (x - g)
  have hvi : ⟪(x - g) - z, xStar - z⟫_ℝ ≤ 0 := hz_eq ▸ Optimization.inner_sub_metricProj_le_zero
    (P.nonempty_xSet hC) (P.isClosed_xSet hC) (P.convex_xSet hC) (x - g) hxStar
  have hgz : ⟪g, z - xStar⟫_ℝ ≤ ‖x - z‖ * ‖x - xStar‖ := by
    have h1 : ⟪g, z - xStar⟫_ℝ ≤ ⟪x - z, z - xStar⟫_ℝ := by
      rw [show (x - g) - z = (x - z) - g by abel, show xStar - z = -(z - xStar) by abel,
        inner_sub_left, inner_neg_right, inner_neg_right] at hvi; linarith
    have h2 : ⟪x - z, z - xStar⟫_ℝ = ⟪x - z, x - xStar⟫_ℝ - ‖x - z‖ ^ 2 := by
      rw [show z - xStar = (x - xStar) - (x - z) by abel, inner_sub_right,
        real_inner_self_eq_norm_sq]
    exact h1.trans (by nlinarith [real_inner_le_norm (x - z) (x - xStar), sq_nonneg ‖x - z‖])
  have hopt : 0 ≤ ⟪gStar, z - xStar⟫_ℝ := by
    simpa [gStar, xStar, P.yStar_def] using P.first_order_optimality_xStar hConv hC hℓ hz_mem
  have hmono : p * ‖x - xStar‖ ^ 2 ≤ ⟪g - gStar, x - xStar⟫_ℝ :=
    P.strong_monotone_feedbackGrad hConv hℓ x xStar
  have hsplit : ⟪g - gStar, x - xStar⟫_ℝ =
      ⟪g - gStar, x - z⟫_ℝ + ⟪g, z - xStar⟫_ℝ - ⟪gStar, z - xStar⟫_ℝ := by
    rw [show x - xStar = (x - z) + (z - xStar) by abel, inner_add_right,
      inner_sub_left g gStar (z - xStar)]; ring
  have hdiff_z : ⟪g - gStar, x - z⟫_ℝ ≤ P.KConst ℓ * ‖x - xStar‖ * ‖x - z‖ :=
    (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
      (P.norm_reducedGrad_sub_le hConv hC hℓ hx hxStar) (norm_nonneg _)).trans_eq (by ring))
  have hquad : p * ‖x - xStar‖ ^ 2 ≤ (P.KConst ℓ + 1) * ‖x - xStar‖ * ‖x - z‖ := by linarith
  rcases eq_or_lt_of_le (norm_nonneg (x - xStar)) with hzero | hpos
  · rw [← hzero]; exact mul_nonneg (P.errBoundLam_pos hConv hC hℓ).le (norm_nonneg _)
  · have hlin : p * ‖x - xStar‖ ≤ (P.KConst ℓ + 1) * ‖x - z‖ := by nlinarith
    rw [P.errBoundLam_def, div_mul_eq_mul_div, le_div_iff₀ hp]; linarith

/-- Global stepsize-scaled error bound (`\eqref{eq:15}`, $y = C x$). -/
theorem lemma1_error_bound_global {x : InputSpace nBlock} (hx : x ∈ P.xSet) {γ : ℝ} (hγ : 0 < γ) :
    ‖x - P.xStar ℓ‖ ≤
      P.errBoundLam p ℓ * max 1 γ⁻¹ * ‖x - P.centralUpdateMap ℓ γ x (P.C x)‖ := by
  have hunit := lemma1_error_bound_unit hConv hC hℓ hx
  have hlam : 0 ≤ P.errBoundLam p ℓ := (P.errBoundLam_pos hConv hC hℓ).le
  set g := P.feedbackGrad ℓ x (P.C x)
  suffices hstep : ‖x - P.centralUpdateMap ℓ 1 x (P.C x)‖ ≤
      max 1 γ⁻¹ * ‖x - P.centralUpdateMap ℓ γ x (P.C x)‖ by
    exact hunit.trans ((mul_le_mul_of_nonneg_left hstep hlam).trans_eq (by ring))
  rw [P.centralUpdateMap_def, P.centralUpdateMap_def, norm_sub_rev x, norm_sub_rev x]
  rcases le_total 1 γ with h1γ | hγ1
  · exact (Optimization.norm_metricProj_sub_smul_mono (P.isClosed_xSet hC)
      (P.convex_xSet hC) hx g one_pos h1γ).trans ((one_mul _).symm.trans_le
      (mul_le_mul_of_nonneg_right (le_max_left 1 γ⁻¹) (norm_nonneg _)))
  · have hanti := Optimization.norm_metricProj_sub_smul_div_antitone (P.isClosed_xSet hC)
      (P.convex_xSet hC) hx g hγ hγ1
    rw [div_one, div_eq_inv_mul] at hanti
    exact hanti.trans (mul_le_mul_of_nonneg_right (le_max_right 1 γ⁻¹) (norm_nonneg _))

/-- Repaired Error Bound (`3-Problem.tex:157-168`, $y = C x$). -/
theorem lemma1_error_bound :
    ∀ ϖ > 0, ∃ υ > 0, ∃ lam > 0,
      ∀ x ∈ P.xSet, ∀ y ∈ P.ySet, y = P.C x → ∀ γ > 0,
        P.obj ℓ x y ≤ ϖ → ‖x - P.centralUpdateMap ℓ γ x y‖ ≤ υ →
        ‖x - P.xStar ℓ‖ ≤ lam * ‖x - P.centralUpdateMap ℓ 1 x y‖ ∧
          ‖x - P.xStar ℓ‖ ≤ lam * max 1 γ⁻¹ * ‖x - P.centralUpdateMap ℓ γ x y‖ := by
  intro _ _
  refine ⟨1, one_pos, P.errBoundLam p ℓ, P.errBoundLam_pos hConv hC hℓ, ?_⟩
  intro x hx _ _ hy γ hγ _ _; subst hy
  exact ⟨lemma1_error_bound_unit hConv hC hℓ hx, lemma1_error_bound_global hConv hC hℓ hx hγ⟩

end RepairedBound

end ErrorBound

end Papers.arxiv_2312_00646
