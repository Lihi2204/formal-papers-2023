module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Frangella, Pratik Rathore, Shipu
   Zhao, Madeleine Udell, "PROMISE: Preconditioned Stochastic Optimization Methods by
   Incorporating Scalable Curvature Estimates", arXiv:2309.02014v1,
   https://arxiv.org/abs/2309.02014. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Probability.Concentration.MatrixBernstein.HoeffdingComparison
public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import Papers.arxiv_2309_02014.MinibatchSampling
public import Papers.arxiv_2309_02014.Preconditioner
public import Papers.arxiv_2309_02014.QuadraticRegularity

import PaperLib.Optimization.FirstOrder.StrongSmooth
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Preconditioned Expected Smoothness and `A`-Norm Variance for PROMISE

Formalizes `A`-norm variance inequalities (`lem:A-norm-par`, `lem:AVarBnd`, `lem:A-norm-smooth`),
Euclidean minibatch expected smoothness (`thm:grad_var`, Gower et al. 2019, Thm. 3.6 & Prop. 3.8),
and preconditioned expected smoothness (`prop:precond_grad_var`) from Section 4 (`theory.tex` lines
505–587) and Appendix A (`proofs_appendix.tex`, `\ifpreprint`-only supporting items disabled under
`\preprintfalse`) of Frangella, Rathore, Zhao, and Udell, *PROMISE: Preconditioned Stochastic
Optimization Methods by Incorporating Scalable Curvature Estimates*, `arXiv:2309.02014v1` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2309_02014.weightedNorm_add_sq_le_two_mul`,
  `weightedNorm_variance_decomp_finset`, `weightedNorm_variance_le_second_moment_finset`,
  `weightedNorm_variance_decomp_prob`, `weightedNorm_variance_le_second_moment_prob`,
  `div_two_mul_weightedNorm_inv_grad_sub_sq_le_bregman`
* `Papers.arxiv_2309_02014.minibatch_expected_smoothness_euclid`,
  `minibatch_expected_smoothness_euclid_prob`
* `Papers.arxiv_2309_02014.preconditioned_expected_smoothness`,
  `preconditioned_expected_smoothness_prob`,
  `preconditioned_expected_smoothness_eq_precondSmoothConst`
* `Papers.arxiv_2309_02014.exists_expected_smoothness_witness_fin_two`

## Source correspondence

* `theory.tex` (compiled): `\label{prop:precond_grad_var}`.
* `proofs_appendix.tex` (compiled lines 517–593):
  `\label{subsec:precond_grad_var}` and `\label{thm:grad_var}`.
* `proofs_appendix.tex` (`\ifpreprint`-only lines 1–80, disabled
  under `\preprintfalse`): `\label{lem:AVarBnd}`,
  `\label{lem:A-norm-smooth}`.
-/

public section

noncomputable section

open Finset InnerProductSpace Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2309_02014

/-! ### 1. `A`-Norm Parallelogram, Variance, and Bregman Cocoercivity -/

section WeightedNormVariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **`A`-norm parallelogram inequality** (`lem:A-norm-par`): for positive semidefinite `A`,
`‖x + y‖_A² ≤ 2 * (‖x‖_A² + ‖y‖_A²)`. -/
theorem weightedNorm_add_sq_le_two_mul {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (x y : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm A (x + y) ^ 2 ≤
      2 * (Matrix.weightedNorm A x ^ 2 + Matrix.weightedNorm A y ^ 2) := by
  simp_rw [weightedNorm_eq_norm_sqrt hA, map_add]
  have hpar := parallelogram_law_with_norm ℝ
    ((CFC.sqrt A).toEuclideanLin x) ((CFC.sqrt A).toEuclideanLin y)
  have hnn : 0 ≤ ‖(CFC.sqrt A).toEuclideanLin x - (CFC.sqrt A).toEuclideanLin y‖ ^ 2 :=
    sq_nonneg _
  nlinarith

/-- **`A`-norm finite-population variance decomposition** (`lem:AVarBnd`): for nonempty `s` and
positive semidefinite `A`, `(#s)⁻¹ * ∑ a ∈ s, ‖X a - μ_X‖_A² = (#s)⁻¹ * ∑ a ∈ s, ‖X a‖_A² -
‖μ_X‖_A²` where `μ_X = (#s)⁻¹ • ∑ b ∈ s, X b`. -/
theorem weightedNorm_variance_decomp_finset {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (X : α → EuclideanSpace ℝ ι) :
    let m : EuclideanSpace ℝ ι := (s.card : ℝ)⁻¹ • ∑ b ∈ s, X b
    (s.card : ℝ)⁻¹ * ∑ a ∈ s, Matrix.weightedNorm A (X a - m) ^ 2 =
      (s.card : ℝ)⁻¹ * ∑ a ∈ s, Matrix.weightedNorm A (X a) ^ 2 -
        Matrix.weightedNorm A m ^ 2 := by
  intro m; set L := (CFC.sqrt A).toEuclideanLin
  have hs_ne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hs).ne'
  have hmL_eq : (s.card : ℝ)⁻¹ • ∑ a ∈ s, L (X a) = L m := by simp only [m, map_smul, map_sum]
  simp_rw [weightedNorm_eq_norm_sqrt hA, map_sub]
  have hsum_sq : ∑ a ∈ s, ‖L (X a) - L m‖ ^ 2 =
      (∑ a ∈ s, ‖L (X a)‖ ^ 2) - 2 * ∑ a ∈ s, ⟪L (X a), L m⟫_ℝ + ∑ _a ∈ s, ‖L m‖ ^ 2 := by
    simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hinner : ∑ a ∈ s, ⟪L (X a), L m⟫_ℝ = (s.card : ℝ) * ‖L m‖ ^ 2 := by
    rw [← sum_inner, ← real_inner_self_eq_norm_sq]
    have h1 := congrArg (⟪·, L m⟫_ℝ) hmL_eq; rw [real_inner_smul_left] at h1
    field_simp [hs_ne] at h1 ⊢; linarith
  rw [hsum_sq, hinner, Finset.sum_const, nsmul_eq_mul]; field_simp [hs_ne]; ring

/-- **`A`-norm variance bounded by second moment** (`lem:AVarBnd`, second display). -/
theorem weightedNorm_variance_le_second_moment_finset {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (X : α → EuclideanSpace ℝ ι) :
    let m : EuclideanSpace ℝ ι := (s.card : ℝ)⁻¹ • ∑ b ∈ s, X b
    (s.card : ℝ)⁻¹ * ∑ a ∈ s, Matrix.weightedNorm A (X a - m) ^ 2 ≤
      (s.card : ℝ)⁻¹ * ∑ a ∈ s, Matrix.weightedNorm A (X a) ^ 2 := by
  intro m; rw [weightedNorm_variance_decomp_finset hs hA X]
  linarith [sq_nonneg (Matrix.weightedNorm A m)]

/-- **`A`-norm variance decomposition under `IsUniformFintype`** (`lem:AVarBnd`). -/
theorem weightedNorm_variance_decomp_prob {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype α] [Nonempty α] {Z : Ω → α} (hZ : IsUniformFintype Z μ) {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (X : α → EuclideanSpace ℝ ι) :
    let m : EuclideanSpace ℝ ι := ∫ ω, X (Z ω) ∂μ
    ∫ ω, Matrix.weightedNorm A (X (Z ω) - m) ^ 2 ∂μ =
      (∫ ω, Matrix.weightedNorm A (X (Z ω)) ^ 2 ∂μ) - Matrix.weightedNorm A m ^ 2 := by
  intro m
  have hm : m = ((Finset.univ : Finset α).card : ℝ)⁻¹ • ∑ b ∈ Finset.univ, X b := by
    simpa only [Finset.card_univ] using hZ.integral_comp X
  rw [hZ.integral_comp (fun a ↦ Matrix.weightedNorm A (X a - m) ^ 2),
    hZ.integral_comp (fun a ↦ Matrix.weightedNorm A (X a) ^ 2)]
  simp only [smul_eq_mul, hm, ← Finset.card_univ]
  exact weightedNorm_variance_decomp_finset Finset.univ_nonempty hA X

/-- **`A`-norm variance bounded by second moment under `IsUniformFintype`** (`lem:AVarBnd`). -/
theorem weightedNorm_variance_le_second_moment_prob {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype α] [Nonempty α] {Z : Ω → α} (hZ : IsUniformFintype Z μ)
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (X : α → EuclideanSpace ℝ ι) :
    let m : EuclideanSpace ℝ ι := ∫ ω, X (Z ω) ∂μ
    ∫ ω, Matrix.weightedNorm A (X (Z ω) - m) ^ 2 ∂μ ≤
      ∫ ω, Matrix.weightedNorm A (X (Z ω)) ^ 2 ∂μ := by
  intro m; rw [weightedNorm_variance_decomp_prob hZ hA X]
  linarith [sq_nonneg (Matrix.weightedNorm A m)]

/-- **Smoothness cocoercivity with respect to the `A`-norm** (`lem:A-norm-smooth`): if `A` is
positive definite, `0 < L`, and convex `f` satisfies the `L`-smoothness upper bound in
`Matrix.weightedNorm A`, then
`1 / (2 * L) * Matrix.weightedNorm A⁻¹ (g y - g x) ^ 2 ≤ f y - f x - ⟪g x, y - x⟫_ℝ`. -/
theorem div_two_mul_weightedNorm_inv_grad_sub_sq_le_bregman {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) {L : ℝ} (hL : 0 < L) {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} (hf : ConvexOn ℝ Set.univ f)
    (hd : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hub : ∀ u v : EuclideanSpace ℝ (Fin p),
      f v ≤ f u + ⟪g u, v - u⟫_ℝ + (L / 2) * Matrix.weightedNorm A (v - u) ^ 2)
    (x y : EuclideanSpace ℝ (Fin p)) :
    1 / (2 * L) * Matrix.weightedNorm A⁻¹ (g y - g x) ^ 2 ≤ f y - f x - ⟪g x, y - x⟫_ℝ := by
  have hdiff : Differentiable ℝ f := fun z ↦ (hd z).differentiableAt
  have hgrad : ∀ z, gradient f z = g z := fun z ↦
    (hasGradientAt_iff_hasFDerivAt.2 ((hd z).congr_fderiv (by ext v; simp))).gradient
  have hub' : ∀ u v : EuclideanSpace ℝ (Fin p),
      f u ≤ f v + ⟪gradient f v, u - v⟫_ℝ + (L / 2) * quadNormSq A (u - v) := fun u v ↦ by
    rw [hgrad v, quadNormSq_eq_weightedNorm_sq hA.posSemidef]; exact hub v u
  have hb := bregman_ge_inv_quadNormSq_of_quad_upper_bound hA hL hf hdiff hub' y x
  rw [hgrad x, hgrad y, quadNormSq_eq_weightedNorm_sq hA.inv.posSemidef] at hb; linarith

end WeightedNormVariance

/-! ### 2. Euclidean Minibatch Expected Smoothness (`thm:grad_var`) -/

section EuclideanExpectedSmoothness

private lemma lambdaMax_pos_of_posDef {p : ℕ} (hp : 0 < p) {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.PosDef) : 0 < M.lambdaMax :=
  have i₀ : Fin p := ⟨0, hp⟩
  (hM.eigenvalues_pos i₀).trans_le (hM.isHermitian.le_lambdaMax_eigenvalues i₀)

private lemma quad_le_lambdaMax_norm_sq {p : ℕ} (hp : 0 < p) {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.PosDef) (h : EuclideanSpace ℝ (Fin p)) :
    ⟪h, M.toEuclideanLin h⟫_ℝ ≤ M.lambdaMax * ‖h‖ ^ 2 := by
  have hne_p : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hle : M ≤ M.lambdaMax • (1 : Matrix (Fin p) (Fin p) ℝ) :=
    (hM.isHermitian.lambdaMax_le_iff_le_smul_one M.lambdaMax).mp le_rfl
  have hpsd := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg h.ofLp
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at hpsd
  have hdot1 : h.ofLp ⬝ᵥ h.ofLp = ‖h‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hdotM : ⟪h, M.toEuclideanLin h⟫_ℝ = h.ofLp ⬝ᵥ M *ᵥ h.ofLp := by
    simpa only [toEuclideanCLM_apply] using inner_toEuclideanCLM M h h
  rwa [hdotM, ← hdot1]

private lemma grad_eq_avg_of_hasFDerivAt {n p : ℕ}
    {F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    (hF : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i x)
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g_full : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hd_comp : ∀ i x, HasFDerivAt (F_comp i) (innerSL ℝ (g i x)) x)
    (hd_full : ∀ x, HasFDerivAt F (innerSL ℝ (g_full x)) x)
    (x : EuclideanSpace ℝ (Fin p)) : g_full x = (n : ℝ)⁻¹ • ∑ i : Fin n, g i x := by
  have hsum : HasFDerivAt F (innerSL ℝ ((n : ℝ)⁻¹ • ∑ i : Fin n, g i x)) x := by
    rw [funext hF]
    refine ((HasFDerivAt.fun_sum fun i _ ↦ hd_comp i x).const_mul (n : ℝ)⁻¹).congr_fderiv ?_
    ext v; simp only [smul_apply, sum_apply, innerSL_apply_apply, real_inner_smul_left,
      sum_inner, smul_eq_mul]
  have heq := (hd_full x).unique hsum
  set d := g_full x - (n : ℝ)⁻¹ • ∑ i : Fin n, g i x
  have h0 : ⟪d, d⟫_ℝ = 0 := by
    have hv := ContinuousLinearMap.ext_iff.mp heq d
    simp only [innerSL_apply_apply] at hv; rw [inner_sub_left, hv, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

private lemma convexOn_avg {n p : ℕ} {F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {F : EuclideanSpace ℝ (Fin p) → ℝ} (hF : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i x)
    (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (F_comp i)) : ConvexOn ℝ Set.univ F := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [hF, smul_eq_mul]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    (hf_conv i).2 (mem_univ x) (mem_univ y) ha hb hab
  refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg n))).trans_eq ?_
  simp only [smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

private lemma nice_batch_coeffs_nonneg {n b_g : ℕ} (hn : 2 ≤ n) (hb_pos : 1 ≤ b_g)
    (hb_le : b_g ≤ n) :
    0 ≤ ((n : ℝ) * ((b_g : ℝ) - 1)) / ((b_g : ℝ) * ((n : ℝ) - 1)) ∧
      0 ≤ ((n : ℝ) - b_g) / ((b_g : ℝ) * ((n : ℝ) - 1)) := by
  have hb1 : (1 : ℝ) ≤ (b_g : ℝ) := Nat.one_le_cast.mpr hb_pos
  have hbn : (b_g : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hb_le
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  exact ⟨div_nonneg (mul_nonneg (by positivity) (by linarith))
      (mul_nonneg (by positivity) (by linarith)),
    div_nonneg (by linarith) (mul_nonneg (by positivity) (by linarith))⟩

private lemma norm_grad_sub_sq_le_bregman_of_quad {p : ℕ} (hp : 0 < p)
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hf : ConvexOn ℝ Set.univ f) (hd : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosDef)
    (hub : ∀ u h : EuclideanSpace ℝ (Fin p),
      f (u + h) ≤ f u + ⟪g u, h⟫_ℝ + (1 / 2) * ⟪h, M.toEuclideanLin h⟫_ℝ)
    (w w' : EuclideanSpace ℝ (Fin p)) :
    ‖g w - g w'‖ ^ 2 ≤ 2 * M.lambdaMax * (f w - f w' - ⟪g w', w - w'⟫_ℝ) := by
  have hpos : 0 < M.lambdaMax := lambdaMax_pos_of_posDef hp hM
  have hub' (u v : EuclideanSpace ℝ (Fin p)) :
      f v ≤ f u + ⟪g u, v - u⟫_ℝ + M.lambdaMax / 2 * ‖v - u‖ ^ 2 := by
    have h1 := hub u (v - u); rw [add_sub_cancel] at h1
    linarith [quad_le_lambdaMax_norm_sq hp hM (v - u)]
  have hb := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hpos hf hd hub' w' w
  have hmul := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * M.lambdaMax)
  rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at hmul

/-- **Euclidean minibatch expected smoothness (`thm:grad_var`, Gower et al. 2019, Thm. 3.6 &
Prop. 3.8)**: for `2 ≤ n`, `1 ≤ b_g ≤ n`, `0 < p`, convex differentiable `F_comp i` with
`M_i`-quadratic upper bounds (`(M_i i).PosDef`), and `F = (1 / n) ∑ i, F_comp i` with
`M`-quadratic upper bound (`M.PosDef`), the uniform average of squared minibatch gradient
differences over `powersetCard b_g` is bounded by `2 * L_exp` times the Bregman divergence of `F`.
-/
theorem minibatch_expected_smoothness_euclid {n b_g p : ℕ} (hn : 2 ≤ n) (hb_pos : 1 ≤ b_g)
    (hb_le : b_g ≤ n) (hp : 0 < p) {F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {F : EuclideanSpace ℝ (Fin p) → ℝ} (hF : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i x)
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g_full : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (F_comp i))
    (hd_comp : ∀ i x, HasFDerivAt (F_comp i) (innerSL ℝ (g i x)) x)
    (hd_full : ∀ x, HasFDerivAt F (innerSL ℝ (g_full x)) x)
    {M_i : Fin n → Matrix (Fin p) (Fin p) ℝ} (hM_i : ∀ i, (M_i i).PosDef)
    (hub_comp : ∀ i u h,
      F_comp i (u + h) ≤ F_comp i u + ⟪g i u, h⟫_ℝ + (1 / 2) * ⟪h, (M_i i).toEuclideanLin h⟫_ℝ)
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosDef)
    (hub_full : ∀ u h, F (u + h) ≤ F u + ⟪g_full u, h⟫_ℝ + (1 / 2) * ⟪h, M.toEuclideanLin h⟫_ℝ)
    (w w' : EuclideanSpace ℝ (Fin p)) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let L_exp : ℝ := ((n : ℝ) * ((b_g : ℝ) - 1)) / ((b_g : ℝ) * ((n : ℝ) - 1)) * M.lambdaMax +
      (((n : ℝ) - b_g) / ((b_g : ℝ) * ((n : ℝ) - 1))) *
        Finset.univ.sup' hne (fun i ↦ (M_i i).lambdaMax)
    (Nat.choose n b_g : ℝ)⁻¹ * ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard b_g,
        ‖minibatchGrad g B w - minibatchGrad g B w'‖ ^ 2 ≤
      2 * L_exp * (F w - F w' - ⟪g_full w', w - w'⟫_ℝ) := by
  intro hne L_exp
  have hF_conv : ConvexOn ℝ Set.univ F := convexOn_avg hF hf_conv
  simp_rw [minibatchGrad_sub_apply]
  rw [miniBatchAvg_norm_sq_avg_eq hn hb_pos hb_le (fun i ↦ g i w - g i w')]
  have hg_sub : (n : ℝ)⁻¹ • ∑ i : Fin n, (g i w - g i w') = g_full w - g_full w' := by
    rw [Finset.sum_sub_distrib, smul_sub, ← grad_eq_avg_of_hasFDerivAt hF hd_comp hd_full w,
      ← grad_eq_avg_of_hasFDerivAt hF hd_comp hd_full w']
  rw [hg_sub]
  have hfull_bnd := norm_grad_sub_sq_le_bregman_of_quad hp hF_conv hd_full hM hub_full w w'
  set lam_max := Finset.univ.sup' hne (fun i ↦ (M_i i).lambdaMax)
  have hcomp_bnd (i : Fin n) : ‖g i w - g i w'‖ ^ 2 ≤
      2 * lam_max * (F_comp i w - F_comp i w' - ⟪g i w', w - w'⟫_ℝ) := by
    have h1 := norm_grad_sub_sq_le_bregman_of_quad hp (hf_conv i) (hd_comp i) (hM_i i)
      (hub_comp i) w w'
    have hle : (M_i i).lambdaMax ≤ lam_max :=
      Finset.le_sup' (fun j ↦ (M_i j).lambdaMax) (Finset.mem_univ i)
    have hbreg_nn : 0 ≤ F_comp i w - F_comp i w' - ⟪g i w', w - w'⟫_ℝ := by
      linarith [(hf_conv i).add_inner_le_of_hasFDerivAt (hd_comp i w') w]
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hbreg_nn)
  have havg_comp : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i w - g i w'‖ ^ 2 ≤
      2 * lam_max * (F w - F w' - ⟪g_full w', w - w'⟫_ℝ) := by
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i w - g i w'‖ ^ 2
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
            2 * lam_max * (F_comp i w - F_comp i w' - ⟪g i w', w - w'⟫_ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcomp_bnd i) (by positivity)
      _ = 2 * lam_max * (F w - F w' - ⟪g_full w', w - w'⟫_ℝ) := by
          rw [← Finset.mul_sum, ← mul_assoc, mul_comm (n : ℝ)⁻¹, mul_assoc]; congr 1
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← sum_inner, mul_sub, mul_sub,
            ← real_inner_smul_left, ← grad_eq_avg_of_hasFDerivAt hF hd_comp hd_full w',
            ← hF w, ← hF w']
  obtain ⟨hα_nn, hβ_nn⟩ := nice_batch_coeffs_nonneg hn hb_pos hb_le
  have h1 := mul_le_mul_of_nonneg_left hfull_bnd hα_nn
  have h2 := mul_le_mul_of_nonneg_left havg_comp hβ_nn
  dsimp only [L_exp]; linarith

/-- **Probability-space version of `minibatch_expected_smoothness_euclid` under
`IsUniformFintype`** (`thm:grad_var`). -/
theorem minibatch_expected_smoothness_euclid_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n b_g p : ℕ} (hn : 2 ≤ n) (hb_pos : 1 ≤ b_g) (e : Fin b_g ↪ Fin n) (hp : 0 < p)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ)
    {F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    (hF : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i x)
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g_full : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (F_comp i))
    (hd_comp : ∀ i x, HasFDerivAt (F_comp i) (innerSL ℝ (g i x)) x)
    (hd_full : ∀ x, HasFDerivAt F (innerSL ℝ (g_full x)) x)
    {M_i : Fin n → Matrix (Fin p) (Fin p) ℝ} (hM_i : ∀ i, (M_i i).PosDef)
    (hub_comp : ∀ i u h,
      F_comp i (u + h) ≤ F_comp i u + ⟪g i u, h⟫_ℝ + (1 / 2) * ⟪h, (M_i i).toEuclideanLin h⟫_ℝ)
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosDef)
    (hub_full : ∀ u h, F (u + h) ≤ F u + ⟪g_full u, h⟫_ℝ + (1 / 2) * ⟪h, M.toEuclideanLin h⟫_ℝ)
    (w w' : EuclideanSpace ℝ (Fin p)) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let L_exp : ℝ := ((n : ℝ) * ((b_g : ℝ) - 1)) / ((b_g : ℝ) * ((n : ℝ) - 1)) * M.lambdaMax +
      (((n : ℝ) - b_g) / ((b_g : ℝ) * ((n : ℝ) - 1))) *
        Finset.univ.sup' hne (fun i ↦ (M_i i).lambdaMax)
    ∫ ω, ‖minibatchGrad g (permBatch e (π ω)) w - minibatchGrad g (permBatch e (π ω)) w'‖ ^ 2 ∂μ ≤
      2 * L_exp * (F w - F w' - ⟪g_full w', w - w'⟫_ℝ) := by
  intro hne L_exp
  have hb_le : b_g ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
  rw [integral_permBatch_eq_avg_powersetCard e hπ
    (fun B ↦ ‖minibatchGrad g B w - minibatchGrad g B w'‖ ^ 2), smul_eq_mul]
  exact minibatch_expected_smoothness_euclid hn hb_pos hb_le hp hF hf_conv hd_comp hd_full hM_i
    hub_comp hM hub_full w w'

end EuclideanExpectedSmoothness

/-! ### 3. Preconditioned Expected Smoothness (`prop:precond_grad_var`) -/

section PreconditionedExpectedSmoothness

private lemma inv_sqrt_symm_local {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ) :
    (CFC.sqrt P)⁻¹ᵀ = (CFC.sqrt P)⁻¹ := by
  have hsymm : (CFC.sqrt P)ᵀ = CFC.sqrt P := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq
  rw [transpose_nonsing_inv, hsymm]

private lemma inv_sqrt_mul_sqrt_self {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 :=
  nonsing_inv_mul (CFC.sqrt A)
    ((isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A))

private lemma toEuclideanCLM_mul_eq {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hAB : A * B = 1) (x : EuclideanSpace ℝ (Fin p)) :
    toEuclideanCLM (𝕜 := ℝ) A (toEuclideanCLM (𝕜 := ℝ) B x) = x := by
  simp only [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same, hAB, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma inner_symm_toEuclideanCLM {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.IsSymm)
    (x y : EuclideanSpace ℝ (Fin p)) :
    ⟪x, toEuclideanCLM (𝕜 := ℝ) S y⟫_ℝ = ⟪toEuclideanCLM (𝕜 := ℝ) S x, y⟫_ℝ := by
  rw [inner_toEuclideanCLM, real_inner_comm, inner_toEuclideanCLM, dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hS.eq, dotProduct_comm]

private lemma hasFDerivAt_comp_symm_clm {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.IsSymm)
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (z : EuclideanSpace ℝ (Fin p))
    (hd : HasFDerivAt f (innerSL ℝ (g (toEuclideanCLM (𝕜 := ℝ) S z)))
      (toEuclideanCLM (𝕜 := ℝ) S z)) :
    HasFDerivAt (fun u ↦ f (toEuclideanCLM (𝕜 := ℝ) S u))
      (innerSL ℝ (toEuclideanCLM (𝕜 := ℝ) S (g (toEuclideanCLM (𝕜 := ℝ) S z)))) z := by
  refine (hd.comp z (toEuclideanCLM (𝕜 := ℝ) S).hasFDerivAt).congr_fderiv ?_
  ext v; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  exact inner_symm_toEuclideanCLM hS _ v

private lemma inner_inv_sqrt_sandwich {p : ℕ} (P H : Matrix (Fin p) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin p)) :
    ⟪toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)⁻¹ h,
        H.toEuclideanLin (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)⁻¹ h)⟫_ℝ =
      ⟪h, ((CFC.sqrt P)⁻¹ * H * (CFC.sqrt P)⁻¹).toEuclideanLin h⟫_ℝ := by
  have hS : (CFC.sqrt P)⁻¹ᵀ = (CFC.sqrt P)⁻¹ := inv_sqrt_symm_local P
  simp only [← ContinuousLinearMap.coe_coe, coe_toEuclideanCLM_eq_toEuclideanLin,
    inner_toEuclideanLin_toEuclideanLin, conjTranspose_eq_transpose_of_trivial, hS]

private lemma quad_upper_inv_sqrt {p : ℕ} (P H : Matrix (Fin p) (Fin p) ℝ) {γ : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hub : ∀ u h : EuclideanSpace ℝ (Fin p),
      f (u + h) ≤ f u + ⟪g u, h⟫_ℝ + (γ / 2) * ⟪h, H.toEuclideanLin h⟫_ℝ)
    (z h : EuclideanSpace ℝ (Fin p)) :
    let LS := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)⁻¹
    f (LS (z + h)) ≤ f (LS z) + ⟪LS (g (LS z)), h⟫_ℝ +
      (1 / 2) * ⟪h, (γ • ((CFC.sqrt P)⁻¹ * H * (CFC.sqrt P)⁻¹)).toEuclideanLin h⟫_ℝ := by
  intro LS
  have h1 := hub (LS z) (LS h)
  rw [← map_add LS z h, inner_symm_toEuclideanCLM (inv_sqrt_symm_local P),
    inner_inv_sqrt_sandwich P H] at h1
  have hsm : (γ / 2) * ⟪h, ((CFC.sqrt P)⁻¹ * H * (CFC.sqrt P)⁻¹).toEuclideanLin h⟫_ℝ =
      (1 / 2) * ⟪h, (γ • ((CFC.sqrt P)⁻¹ * H * (CFC.sqrt P)⁻¹)).toEuclideanLin h⟫_ℝ := by
    simp only [toEuclideanLin, LinearEquiv.map_smul, LinearMap.smul_apply, real_inner_smul_right]
    ring
  linarith

/-- **Preconditioned expected smoothness (`prop:precond_grad_var`)**: under `2 ≤ n`, `1 ≤ b_g ≤ n`,
`0 < p`, `P.PosDef`, `H₀.PosDef`, `IsSpectralApprox ζ P H₀`, component Hessians `H_comp_0 i` with
`(H_comp_0 i).PosDef` and `H_comp_0 i ≤ τ_star • H₀` (`0 < τ_star`), convex differentiable
`F_comp i` with `γ_u_i i`-upper quadratic regularity (`0 < γ_u_i i ≤ γ_max`), and
`F = (1 / n) ∑ i, F_comp i` with `γ_u`-upper quadratic regularity (`0 < γ_u`), the `P⁻¹`-weighted
second moment of minibatch gradient differences is bounded by
`2 * precondSmoothConst n b_g γ_u γ_max τ_star ζ` times the Bregman divergence of `F`. -/
theorem preconditioned_expected_smoothness {n b_g p : ℕ} (hn : 2 ≤ n) (hb_pos : 1 ≤ b_g)
    (hb_le : b_g ≤ n) (hp : 0 < p) {P H₀ : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (hH₀ : H₀.PosDef) {ζ : ℝ} (happrox : IsSpectralApprox ζ P H₀)
    {H_comp_0 : Fin n → Matrix (Fin p) (Fin p) ℝ} (hH_comp : ∀ i, (H_comp_0 i).PosDef)
    {τ_star : ℝ} (hτ_pos : 0 < τ_star) (hH_dissim : ∀ i, H_comp_0 i ≤ τ_star • H₀)
    {F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    (hF : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i x)
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g_full : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (F_comp i))
    (hd_comp : ∀ i x, HasFDerivAt (F_comp i) (innerSL ℝ (g i x)) x)
    (hd_full : ∀ x, HasFDerivAt F (innerSL ℝ (g_full x)) x)
    {γ_u_i : Fin n → ℝ} {γ_max γ_u : ℝ} (hγ_i_pos : ∀ i, 0 < γ_u_i i)
    (hγ_i_le : ∀ i, γ_u_i i ≤ γ_max)
    (hub_comp : ∀ i u h, F_comp i (u + h) ≤
      F_comp i u + ⟪g i u, h⟫_ℝ + (γ_u_i i / 2) * ⟪h, (H_comp_0 i).toEuclideanLin h⟫_ℝ)
    (hγ_u_pos : 0 < γ_u)
    (hub_full : ∀ u h, F (u + h) ≤ F u + ⟪g_full u, h⟫_ℝ + (γ_u / 2) * ⟪h, H₀.toEuclideanLin h⟫_ℝ)
    (w w' : EuclideanSpace ℝ (Fin p)) :
    (Nat.choose n b_g : ℝ)⁻¹ * ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard b_g,
        Matrix.weightedNorm P⁻¹ (minibatchGrad g B w - minibatchGrad g B w') ^ 2 ≤
      2 * precondSmoothConst n b_g γ_u γ_max τ_star ζ *
        (F w - F w' - ⟪g_full w', w - w'⟫_ℝ) := by
  have hne_p : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  set S := (CFC.sqrt P)⁻¹
  have hS_symm : S.IsSymm := inv_sqrt_symm_local P
  set LS := toEuclideanCLM (𝕜 := ℝ) S
  set R := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)
  have hLS_R (x : EuclideanSpace ℝ (Fin p)) : LS (R x) = x :=
    toEuclideanCLM_mul_eq (inv_sqrt_mul_sqrt_self hP) x
  let MP_i : Fin n → Matrix (Fin p) (Fin p) ℝ := fun i ↦ γ_u_i i • (S * H_comp_0 i * S)
  let MP : Matrix (Fin p) (Fin p) ℝ := γ_u • (S * H₀ * S)
  have hMP_i_pd (i : Fin n) : (MP_i i).PosDef := (hP.inv_sqrt_conj (hH_comp i)).smul (hγ_i_pos i)
  have hMP_pd : MP.PosDef := (hP.inv_sqrt_conj hH₀).smul hγ_u_pos
  have heucl := minibatch_expected_smoothness_euclid hn hb_pos hb_le hp (fun z ↦ hF (LS z))
    (fun i ↦ (hf_conv i).comp_linearMap LS.toLinearMap)
    (fun i z ↦ hasFDerivAt_comp_symm_clm hS_symm z (hd_comp i (LS z)))
    (fun z ↦ hasFDerivAt_comp_symm_clm hS_symm z (hd_full (LS z)))
    hMP_i_pd (fun i z h ↦ quad_upper_inv_sqrt P (H_comp_0 i) (hub_comp i) z h)
    hMP_pd (fun z h ↦ quad_upper_inv_sqrt P H₀ hub_full z h) (R w) (R w')
  have hlhs_eq (B : Finset (Fin n)) :
      ‖minibatchGrad (fun i z ↦ LS (g i (LS z))) B (R w) -
          minibatchGrad (fun i z ↦ LS (g i (LS z))) B (R w')‖ =
        Matrix.weightedNorm P⁻¹ (minibatchGrad g B w - minibatchGrad g B w') := by
    rw [weightedNorm_inv_eq_norm_inv_sqrt hP, ← Matrix.toEuclideanCLM_apply]
    congr 1; rw [minibatchGrad_sub_apply, minibatchGrad_sub_apply]
    change miniBatchAvg (fun i ↦ LS (g i (LS (R w))) - LS (g i (LS (R w')))) B =
      LS.toLinearMap (miniBatchAvg (fun i ↦ g i w - g i w') B)
    rw [map_miniBatchAvg]; refine congrArg (miniBatchAvg · B) (funext fun i ↦ ?_)
    rw [hLS_R w, hLS_R w', ← map_sub]; rfl
  have hrhs_breg : F (LS (R w)) - F (LS (R w')) - ⟪LS (g_full (LS (R w'))), R w - R w'⟫_ℝ =
      F w - F w' - ⟪g_full w', w - w'⟫_ℝ := by
    rw [hLS_R w, hLS_R w', ← map_sub R w w',
      ← inner_symm_toEuclideanCLM hS_symm (g_full w') (R (w - w')), hLS_R (w - w')]
  dsimp only [LS] at hlhs_eq; simp_rw [hlhs_eq] at heucl; rw [hrhs_breg] at heucl
  have hSH₀_le : S * H₀ * S ≤ (1 + ζ) • (1 : Matrix (Fin p) (Fin p) ℝ) :=
    (happrox.precond_loewner_bounds hP).2
  have hMP_lam : MP.lambdaMax ≤ γ_u * (1 + ζ) := by
    rw [hMP_pd.isHermitian.lambdaMax_le_iff_le_smul_one, Matrix.le_iff]
    simpa only [MP, mul_smul, ← smul_sub] using (Matrix.le_iff.mp hSH₀_le).smul hγ_u_pos.le
  have hMP_i_lam (i : Fin n) : (MP_i i).lambdaMax ≤ τ_star * γ_max * (1 + ζ) := by
    rw [(hMP_i_pd i).isHermitian.lambdaMax_le_iff_le_smul_one]
    have hconj : S * H_comp_0 i * S ≤ τ_star • (S * H₀ * S) := by
      rw [Matrix.le_iff, show τ_star • (S * H₀ * S) - S * H_comp_0 i * S =
          S * (τ_star • H₀ - H_comp_0 i) * S by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]]
      exact (Matrix.le_iff.mp (hH_dissim i)).inv_sqrt_conj P
    have hstep2 : S * H_comp_0 i * S ≤ (τ_star * (1 + ζ)) • (1 : Matrix (Fin p) (Fin p) ℝ) :=
      hconj.trans (by rw [mul_smul, Matrix.le_iff, ← smul_sub]
                      exact (Matrix.le_iff.mp hSH₀_le).smul hτ_pos.le)
    have hstep3 : MP_i i ≤ (γ_u_i i * (τ_star * (1 + ζ))) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
      rw [Matrix.le_iff, mul_smul, ← smul_sub]; exact (Matrix.le_iff.mp hstep2).smul (hγ_i_pos i).le
    refine hstep3.trans ?_; rw [Matrix.le_iff, ← sub_smul]
    exact PosSemidef.one.smul (by
      rw [show τ_star * γ_max * (1 + ζ) - γ_u_i i * (τ_star * (1 + ζ)) =
        (τ_star * (1 + ζ)) * (γ_max - γ_u_i i) by ring]
      exact mul_nonneg (mul_nonneg hτ_pos.le happrox.one_add_pos.le) (sub_nonneg.mpr (hγ_i_le i)))
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsup_le : Finset.univ.sup' hne (fun i ↦ (MP_i i).lambdaMax) ≤ τ_star * γ_max * (1 + ζ) :=
    (Finset.sup'_le_iff hne _).mpr fun i _ ↦ hMP_i_lam i
  obtain ⟨hα_nn, hβ_nn⟩ := nice_batch_coeffs_nonneg hn hb_pos hb_le
  have hbreg_nn : 0 ≤ F w - F w' - ⟪g_full w', w - w'⟫_ℝ := by
    linarith [(convexOn_avg hF hf_conv).add_inner_le_of_hasFDerivAt (hd_full w') w]
  have hL_le : ((n : ℝ) * ((b_g : ℝ) - 1)) / ((b_g : ℝ) * ((n : ℝ) - 1)) * MP.lambdaMax +
      (((n : ℝ) - b_g) / ((b_g : ℝ) * ((n : ℝ) - 1))) *
        Finset.univ.sup' hne (fun i ↦ (MP_i i).lambdaMax) ≤
      precondSmoothConst n b_g γ_u γ_max τ_star ζ := by
    rw [precondSmoothConst_def]
    calc _ ≤ ((n : ℝ) * ((b_g : ℝ) - 1)) / ((b_g : ℝ) * ((n : ℝ) - 1)) * (γ_u * (1 + ζ)) +
          (((n : ℝ) - b_g) / ((b_g : ℝ) * ((n : ℝ) - 1))) * (τ_star * γ_max * (1 + ζ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hMP_lam hα_nn)
          (mul_le_mul_of_nonneg_left hsup_le hβ_nn)
      _ = _ := by ring
  exact heucl.trans (mul_le_mul_of_nonneg_right (by linarith) hbreg_nn)

/-- **Probability-space version of `preconditioned_expected_smoothness` under
`IsUniformFintype`** (`prop:precond_grad_var`). -/
theorem preconditioned_expected_smoothness_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n b_g p : ℕ} (hn : 2 ≤ n) (hb_pos : 1 ≤ b_g) (e : Fin b_g ↪ Fin n) (hp : 0 < p)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ)
    {P H₀ : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef) (hH₀ : H₀.PosDef) {ζ : ℝ}
    (happrox : IsSpectralApprox ζ P H₀)
    {H_comp_0 : Fin n → Matrix (Fin p) (Fin p) ℝ} (hH_comp : ∀ i, (H_comp_0 i).PosDef)
    {τ_star : ℝ} (hτ_pos : 0 < τ_star) (hH_dissim : ∀ i, H_comp_0 i ≤ τ_star • H₀)
    {F_comp : Fin n → EuclideanSpace ℝ (Fin p) → ℝ} {F : EuclideanSpace ℝ (Fin p) → ℝ}
    (hF : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, F_comp i x)
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g_full : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (F_comp i))
    (hd_comp : ∀ i x, HasFDerivAt (F_comp i) (innerSL ℝ (g i x)) x)
    (hd_full : ∀ x, HasFDerivAt F (innerSL ℝ (g_full x)) x)
    {γ_u_i : Fin n → ℝ} {γ_max γ_u : ℝ} (hγ_i_pos : ∀ i, 0 < γ_u_i i)
    (hγ_i_le : ∀ i, γ_u_i i ≤ γ_max)
    (hub_comp : ∀ i u h, F_comp i (u + h) ≤
      F_comp i u + ⟪g i u, h⟫_ℝ + (γ_u_i i / 2) * ⟪h, (H_comp_0 i).toEuclideanLin h⟫_ℝ)
    (hγ_u_pos : 0 < γ_u)
    (hub_full : ∀ u h, F (u + h) ≤ F u + ⟪g_full u, h⟫_ℝ + (γ_u / 2) * ⟪h, H₀.toEuclideanLin h⟫_ℝ)
    (w w' : EuclideanSpace ℝ (Fin p)) :
    ∫ ω, Matrix.weightedNorm P⁻¹
        (minibatchGrad g (permBatch e (π ω)) w - minibatchGrad g (permBatch e (π ω)) w') ^ 2 ∂μ ≤
      2 * precondSmoothConst n b_g γ_u γ_max τ_star ζ *
        (F w - F w' - ⟪g_full w', w - w'⟫_ℝ) := by
  have hb_le : b_g ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
  rw [integral_permBatch_eq_avg_powersetCard e hπ
    (fun B ↦ Matrix.weightedNorm P⁻¹ (minibatchGrad g B w - minibatchGrad g B w') ^ 2),
    smul_eq_mul]
  exact preconditioned_expected_smoothness hn hb_pos hb_le hp hP hH₀ happrox hH_comp hτ_pos
    hH_dissim hF hf_conv hd_comp hd_full hγ_i_pos hγ_i_le hub_comp hγ_u_pos hub_full w w'

/-- Equivalence between the expanded `prop:precond_grad_var` constant and
`precondSmoothConst`. -/
theorem preconditioned_expected_smoothness_eq_precondSmoothConst (n b_g : ℕ)
    (γ_u γ_max τ_star ζ : ℝ) :
    (((n : ℝ) * ((b_g : ℝ) - 1)) / ((b_g : ℝ) * ((n : ℝ) - 1)) * γ_u +
      τ_star * (((n : ℝ) - b_g) / ((b_g : ℝ) * ((n : ℝ) - 1))) * γ_max) * (1 + ζ) =
      precondSmoothConst n b_g γ_u γ_max τ_star ζ := by
  rw [precondSmoothConst_def]

end PreconditionedExpectedSmoothness

/-! ### 4. Concrete `Fin 2` Non-Vacuity Witness -/

section Witnesses

private def witnessPermFin2Equiv : Fin 2 ≃ Equiv.Perm (Fin 2) where
  toFun := ![1, Equiv.swap 0 1]
  invFun p := p 0
  left_inv i := by fin_cases i <;> decide
  right_inv p := by
    ext j
    have hne : p 1 ≠ p 0 := fun h ↦ absurd (p.injective h) (by decide)
    rcases (by omega : p 0 = 0 ∨ p 0 = 1) with h | h
    · have h1 : p 1 = 1 := by omega
      fin_cases j <;> simp [h, h1]
    · have h1 : p 1 = 0 := by omega
      fin_cases j <;> simp [h, h1]

/-- **Concrete `Fin 2` non-vacuity witness** (`n = 2`, `p = 2`, `b_g = 1`) on anisotropic
quadratics `H_comp_0 0 = diagonal ![3, 1]` and `H_comp_0 1 = diagonal ![1, 3]`,
`H₀ = (2 : ℝ)⁻¹ • ∑ i, H_comp_0 i = 2 • 1`, `P = (5 / 2) • 1`
(`IsSpectralApprox (1 / 5) P H₀`), `τ_star = 3 / 2`, and `γ_u = γ_max = 1`: verifies all
structural, Hessian, convexity, differentiability, and quadratic-regularity couplings of
`preconditioned_expected_smoothness_prob` (`prop:precond_grad_var`) together with strictly
positive `P⁻¹`-weighted second moment and the expected smoothness inequality at `w ≠ 0`. -/
theorem exists_expected_smoothness_witness_fin_two :
    ∃ (μ : Measure (Fin 2)) (π : Fin 2 → Equiv.Perm (Fin 2)) (P H₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (H_comp_0 : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (F_comp : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (F : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g_full : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)),
      let emb : Fin 1 ↪ Fin 2 := Fin.castLEEmb (by decide)
      IsUniformFintype π μ ∧ P.PosDef ∧ H₀.PosDef ∧ IsSpectralApprox (1 / 5) P H₀ ∧
        H_comp_0 0 ≠ H_comp_0 1 ∧ (∀ i, (H_comp_0 i).PosDef) ∧
        H₀ = (2 : ℝ)⁻¹ • ∑ i : Fin 2, H_comp_0 i ∧
        (∀ i, H_comp_0 i ≤ (3 / 2 : ℝ) • H₀) ∧
        (∀ x, F x = (2 : ℝ)⁻¹ * ∑ i : Fin 2, F_comp i x) ∧
        (∀ i, ConvexOn ℝ Set.univ (F_comp i)) ∧ ConvexOn ℝ Set.univ F ∧
        (∀ i x, HasFDerivAt (F_comp i) (innerSL ℝ (g i x)) x) ∧
        (∀ x, HasFDerivAt F (innerSL ℝ (g_full x)) x) ∧
        (∀ i x, Optimization.hessianMatrix (F_comp i) x = H_comp_0 i) ∧
        (∀ x, Optimization.hessianMatrix F x = H₀) ∧
        (∀ i, IsUpperQuadRegular (F_comp i) Set.univ 1) ∧
        IsUpperQuadRegular F Set.univ 1 ∧
        (∀ i u h, F_comp i (u + h) ≤
          F_comp i u + ⟪g i u, h⟫_ℝ + (1 / 2 : ℝ) * ⟪h, (H_comp_0 i).toEuclideanLin h⟫_ℝ) ∧
        (∀ u h, F (u + h) ≤ F u + ⟪g_full u, h⟫_ℝ + (1 / 2 : ℝ) * ⟪h, H₀.toEuclideanLin h⟫_ℝ) ∧
        w ≠ 0 ∧
        0 < ∫ ω, Matrix.weightedNorm P⁻¹
            (minibatchGrad g (permBatch emb (π ω)) w -
              minibatchGrad g (permBatch emb (π ω)) 0) ^ 2 ∂μ ∧
        ∫ ω, Matrix.weightedNorm P⁻¹
            (minibatchGrad g (permBatch emb (π ω)) w -
              minibatchGrad g (permBatch emb (π ω)) 0) ^ 2 ∂μ ≤
          2 * precondSmoothConst 2 1 1 1 (3 / 2) (1 / 5) *
            (F w - F 0 - ⟪g_full 0, w - 0⟫_ℝ) := by
  let μ : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count
  let π : Fin 2 → Equiv.Perm (Fin 2) := witnessPermFin2Equiv
  let P : Matrix (Fin 2) (Fin 2) ℝ := (5 / 2 : ℝ) • 1
  let H₀ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  let H_comp_0 : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![diagonal ![3, 1], diagonal ![1, 3]]
  let F_comp : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun i u ↦ (1 / 2 : ℝ) * ⟪u, (H_comp_0 i).toEuclideanLin u⟫_ℝ
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, F_comp i u
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun i u ↦ (H_comp_0 i).toEuclideanLin u
  let g_full : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u ↦ (2 : ℝ) • u
  let w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let emb : Fin 1 ↪ Fin 2 := Fin.castLEEmb (by decide)
  have hπ : IsUniformFintype π μ := by
    have hid : IsUniformFintype (id : Fin 2 → Fin 2) μ :=
      isUniformFintype_iff.mpr ⟨fun a ↦ measurableSet_singleton a, fun a ↦ by simp [μ]⟩
    simpa only [Function.comp_id] using hid.comp_equiv witnessPermFin2Equiv
  have hP : P.PosDef := (PosDef.one (n := Fin 2) (R := ℝ)).smul (by norm_num)
  have hH₀ : H₀.PosDef := (PosDef.one (n := Fin 2) (R := ℝ)).smul (by norm_num)
  have happrox : IsSpectralApprox (1 / 5) P H₀ := by
    rw [isSpectralApprox_iff]; refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · rw [Matrix.le_iff, show H₀ - (1 - 1 / 5 : ℝ) • P = 0 by
        dsimp only [H₀, P]; rw [smul_smul, ← sub_smul]; norm_num]; exact PosSemidef.zero
    · rw [Matrix.le_iff, show (1 + 1 / 5 : ℝ) • P - H₀ = (1 : Matrix (Fin 2) (Fin 2) ℝ) by
        dsimp only [H₀, P]; rw [smul_smul, ← sub_smul]; norm_num]; exact PosSemidef.one
  have hH_ne : H_comp_0 0 ≠ H_comp_0 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp [H_comp_0] at h00
  have hH_comp (i : Fin 2) : (H_comp_0 i).PosDef := by
    fin_cases i <;> exact PosDef.diagonal fun j ↦ by fin_cases j <;> norm_num
  have hH_dissim (i : Fin 2) : H_comp_0 i ≤ (3 / 2 : ℝ) • H₀ := by
    rw [Matrix.le_iff, show (3 / 2 : ℝ) • H₀ = diagonal ![3, 3] by
      ext j k; fin_cases j <;> fin_cases k <;> simp [H₀]]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [show diagonal ![3, 3] - H_comp_0 0 = diagonal ![0, 2] by
        ext j k; fin_cases j <;> fin_cases k <;> simp [H_comp_0]; norm_num]
      exact PosSemidef.diagonal fun j ↦ by fin_cases j <;> norm_num
    · rw [show diagonal ![3, 3] - H_comp_0 1 = diagonal ![2, 0] by
        ext j k; fin_cases j <;> fin_cases k <;> simp [H_comp_0]; norm_num]
      exact PosSemidef.diagonal fun j ↦ by fin_cases j <;> norm_num
  have hHc_symm (i : Fin 2) : (H_comp_0 i).IsSymm := by
    fin_cases i <;> exact isSymm_diagonal _
  have hfc (i : Fin 2) : F_comp i = quadraticObj (H_comp_0 i) 0 0 := by
    ext u; simp [F_comp, quadraticObj_def]
  have hd_comp (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt (F_comp i) (innerSL ℝ (g i x)) x := by
    rw [hfc i]; simpa [g] using hasFDerivAt_quadraticObj (hHc_symm i) 0 0 x
  have hH_sum : H_comp_0 0 + H_comp_0 1 = (4 : ℝ) • 1 := by
    ext j k; fin_cases j <;> fin_cases k <;> simp [H_comp_0] <;> norm_num
  have hH₀_avg : H₀ = (2 : ℝ)⁻¹ • ∑ i : Fin 2, H_comp_0 i := by
    rw [Fin.sum_univ_two, hH_sum, smul_smul]; norm_num [H₀]
  have hF_eq (u : EuclideanSpace ℝ (Fin 2)) : F u = ‖u‖ ^ 2 := by
    change (2 : ℝ)⁻¹ * ∑ i : Fin 2, (1 / 2 : ℝ) * quadNormSq (H_comp_0 i) u = ‖u‖ ^ 2
    rw [Fin.sum_univ_two, ← mul_add, ← quadNormSq_add_left, hH_sum, quadNormSq_smul_left,
      quadNormSq_one]; ring
  have hF_quad : F = quadraticObj H₀ 0 0 := by
    ext u; rw [hF_eq, quadraticObj_def, ← quadNormSq_def]
    simp only [H₀, quadNormSq_smul_left, quadNormSq_one, inner_zero_left, add_zero]
    ring
  have hd_full (x : EuclideanSpace ℝ (Fin 2)) : HasFDerivAt F (innerSL ℝ (g_full x)) x := by
    rw [funext hF_eq]
    exact (hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv (by ext v; simp [g_full])
  have hquad_id (i : Fin 2) (u h : EuclideanSpace ℝ (Fin 2)) :
      F_comp i (u + h) =
        F_comp i u + ⟪g i u, h⟫_ℝ + (1 / 2 : ℝ) * ⟪h, (H_comp_0 i).toEuclideanLin h⟫_ℝ := by
    have hq := quadraticObj_taylor_exact (hHc_symm i) 0 0 u (u + h)
    rw [gradient_quadraticObj (hHc_symm i)] at hq
    simpa [F_comp, g, quadraticObj_def, quadNormSq_def] using hq
  have hf_conv (i : Fin 2) : ConvexOn ℝ Set.univ (F_comp i) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; set z := a • x + b • y
    have hge (v : EuclideanSpace ℝ (Fin 2)) : F_comp i z + ⟪g i z, v - z⟫_ℝ ≤ F_comp i v := by
      have hid := hquad_id i z (v - z); rw [add_sub_cancel] at hid
      have hnn : 0 ≤ ⟪v - z, (H_comp_0 i).toEuclideanLin (v - z)⟫_ℝ := by
        rw [← Matrix.weightedNorm_sq_of_posSemidef (hH_comp i).posSemidef]; exact sq_nonneg _
      linarith
    have hcomb : a • (x - z) + b • (y - z) = 0 := by
      dsimp only [z]; rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, sub_self]
    have h0 : a * ⟪g i z, x - z⟫_ℝ + b * ⟪g i z, y - z⟫_ℝ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
        inner_zero_right]
    have hx := mul_le_mul_of_nonneg_left (hge x) ha
    have hy := mul_le_mul_of_nonneg_left (hge y) hb
    rw [mul_add] at hx hy
    have hsum : (a + b) * F_comp i z + (a * ⟪g i z, x - z⟫_ℝ + b * ⟪g i z, y - z⟫_ℝ) ≤
        a * F_comp i x + b * F_comp i y := by linarith
    rw [hab, one_mul, h0, add_zero] at hsum; simpa only [smul_eq_mul] using hsum
  have hF_conv : ConvexOn ℝ Set.univ F := convexOn_avg (fun _ ↦ rfl) hf_conv
  have hH_hess_comp (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
      Optimization.hessianMatrix (F_comp i) x = H_comp_0 i := by
    rw [hfc i, hessianMatrix_quadraticObj (hHc_symm i)]
  have hH_hess_full (x : EuclideanSpace ℝ (Fin 2)) : Optimization.hessianMatrix F x = H₀ := by
    rw [hF_quad, hessianMatrix_quadraticObj (Matrix.isHermitian_iff_isSymm.mp hH₀.isHermitian)]
  have huqr_comp (i : Fin 2) : IsUpperQuadRegular (F_comp i) Set.univ 1 := by
    rw [hfc i]; exact (isQuadRegular_quadratic (hH_comp i) 0 0).1.2
  have huqr_full : IsUpperQuadRegular F Set.univ 1 := by
    rw [hF_quad]; exact (isQuadRegular_quadratic hH₀ 0 0).1.2
  have hub_comp (i : Fin 2) (u h : EuclideanSpace ℝ (Fin 2)) :
      F_comp i (u + h) ≤
        F_comp i u + ⟪g i u, h⟫_ℝ + (1 / 2 : ℝ) * ⟪h, (H_comp_0 i).toEuclideanLin h⟫_ℝ :=
    (hquad_id i u h).le
  have hub_full (u h : EuclideanSpace ℝ (Fin 2)) :
      F (u + h) ≤ F u + ⟪g_full u, h⟫_ℝ + ((1 : ℝ) / 2) * ⟪h, H₀.toEuclideanLin h⟫_ℝ := by
    rw [hF_eq, hF_eq, norm_add_sq_real]
    have hH0_quad : ⟪h, H₀.toEuclideanLin h⟫_ℝ = 2 * ‖h‖ ^ 2 := by
      rw [← quadNormSq_def, show H₀ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl,
        quadNormSq_smul_left, quadNormSq_one]
    have hg_in : ⟪g_full u, h⟫_ℝ = 2 * ⟪u, h⟫_ℝ := by simp [g_full, real_inner_smul_left]
    linarith
  have hes := preconditioned_expected_smoothness_prob (by decide) (by decide) emb (by decide) hπ
    hP hH₀ happrox hH_comp (by norm_num) hH_dissim (fun _ ↦ rfl) hf_conv hd_comp hd_full
    (γ_u_i := fun _ ↦ 1) (γ_max := 1) (γ_u := 1) (fun _ ↦ by norm_num) (fun _ ↦ le_rfl)
    hub_comp (by norm_num) hub_full w 0
  have hw_ne : w ≠ 0 := fun h ↦ by
    have h0' := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [w] at h0'
  have hpos_int :
      0 < ∫ ω, Matrix.weightedNorm P⁻¹
          (minibatchGrad g (permBatch emb (π ω)) w -
            minibatchGrad g (permBatch emb (π ω)) 0) ^ 2 ∂μ := by
    rw [hπ.integral_comp (fun σ ↦ Matrix.weightedNorm P⁻¹
      (minibatchGrad g (permBatch emb σ) w - minibatchGrad g (permBatch emb σ) 0) ^ 2)]
    simp only [smul_eq_mul]
    refine mul_pos (by positivity) (Finset.sum_pos (fun σ _ ↦ sq_pos_of_ne_zero fun h0 ↦ ?_)
      ⟨1, Finset.mem_univ 1⟩)
    have hvec := (Matrix.weightedNorm_eq_zero_iff_of_posDef hP.inv).mp h0
    have hg_ne : g (σ 0) w ≠ 0 := fun hg0 ↦ by
      have hpos := quadNormSq_pos_of_posDef (hH_comp (σ 0)) hw_ne
      rw [quadNormSq_def, show (H_comp_0 (σ 0)).toEuclideanLin w = g (σ 0) w from rfl, hg0,
        inner_zero_right] at hpos; exact hpos.false
    have hgw0 (i : Fin 2) : g i 0 = 0 := by simp [g]
    have hsub : minibatchGrad g (permBatch emb σ) w - minibatchGrad g (permBatch emb σ) 0 =
        g (σ 0) w := by simp [minibatchGrad_permBatch, emb, hgw0]
    rw [hsub] at hvec; exact hg_ne hvec
  exact ⟨μ, π, P, H₀, H_comp_0, F_comp, F, g, g_full, w, hπ, hP, hH₀, happrox, hH_ne, hH_comp,
    hH₀_avg, hH_dissim, fun _ ↦ rfl, hf_conv, hF_conv, hd_comp, hd_full, hH_hess_comp,
    hH_hess_full, huqr_comp, huqr_full, hub_comp, hub_full, hw_ne, hpos_int, hes⟩

end Witnesses

end Papers.arxiv_2309_02014

end
