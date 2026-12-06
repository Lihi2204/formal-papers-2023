module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Goujaud, Aymeric Dieuleveut,
   Adrien Taylor, "On Fundamental Proof Structures in First-Order Optimization",
   arXiv:2310.02015, https://arxiv.org/abs/2310.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Papers.arxiv_2310_02015.ExactLineSearchGD.Setup

/-!
# Exact Line-Search Gradient Descent: Boxed Certificate, Convergence Rates, and Tightness

Formalization of the boxed PEP decomposition identity (lines 633–651), single-step and `T`-step
linear convergence rates `f(x_T) - f_★ ≤ ((L - μ) / (L + μ)) ^ (2 * T) * (f(x_0) - f_★)`, fixed
step-size `2 / (L + μ)` extension (line 659), and tight 2-dimensional quadratic witness from
Section 5 (lines 425–660) of Baptiste Goujaud, Aymeric Dieuleveut, and
Adrien Taylor, *On Fundamental Proof Structures in First-Order Optimization* (`arXiv:2310.02015`,
`arxiv_version.tex`).

## Main declarations

- `Papers.arxiv_2310_02015.gdls_boxed_identity`:
  exact algebraic decomposition identity (lines 633–651) expressing `(f₁ - fStar) - ((L - μ) /
  (L + μ)) ^ 2 * (f₀ - fStar)` plus two nonnegative quadratic residual terms as the dual-weighted
  sum of three `F_{μ,L}` interpolation functionals `icMuLResidual` and the two orthogonality inner
  products `(2 / (L + μ)) * ⟪g₁, g₀⟫ + ⟪g₁, x₁ - x₀⟫`.
- `Papers.arxiv_2310_02015.gdls_one_step_suboptimality_of_combined_orthogonality`,
  `Papers.arxiv_2310_02015.gdls_one_step_suboptimality_of_orthogonality`,
  `Papers.arxiv_2310_02015.gdls_one_step_suboptimality`,
  `Papers.arxiv_2310_02015.gdls_suboptimality_rate`:
  single-step and `T`-step worst-case convergence guarantees `f (x T) - f xStar ≤
  ((L - μ) / (L + μ)) ^ (2 * T) * (f (x 0) - f xStar)` for `0 < μ ≤ L` (covering both
  `0 < μ < L` and the boundary case `μ = L`).
- `Papers.arxiv_2310_02015.IsFixedStepGDStep`, `Papers.arxiv_2310_02015.fixedStepGDSeq`,
  `Papers.arxiv_2310_02015.inner_grad_combined_eq_zero_of_isFixedStepGDStep`,
  `Papers.arxiv_2310_02015.fixedStepGD_one_step_suboptimality`,
  `Papers.arxiv_2310_02015.fixedStepGD_suboptimality_rate`:
  extension to gradient descent with fixed step-size `2 / (L + μ)` (line 659).
- `Papers.arxiv_2310_02015.diagQuad2D`, `Papers.arxiv_2310_02015.diagQuadGrad2D`,
  `Papers.arxiv_2310_02015.exists_gdls_tight_witness_fin2`:
  tightness witness on `EuclideanSpace ℝ (Fin 2)` achieving exact equality
  `f x₁ - f 0 = ((L - μ) / (L + μ)) ^ 2 * (f x₀ - f 0)` at `μ = 1, L = 3, x₀ = (3, 1)`.

## Source correspondence

From `arxiv_version.tex` (`arXiv:2310.02015`):

- Section 5 boxed certificate identity (lines 633–651):
  `gdls_boxed_identity`.
- Section 5 single-step and multi-step `GDLS` convergence rate (lines 433–435, 624, 651–659):
  `gdls_one_step_suboptimality_of_combined_orthogonality`,
  `gdls_one_step_suboptimality_of_orthogonality`,
  `gdls_one_step_suboptimality`, `gdls_suboptimality_rate`.
- Section 5 fixed step-size `2 / (L + μ)` remark (line 659):
  `IsFixedStepGDStep`, `fixedStepGDSeq`,
  `inner_grad_combined_eq_zero_of_isFixedStepGDStep`,
  `fixedStepGD_one_step_suboptimality`, `fixedStepGD_suboptimality_rate`.
- Section 5 worst-case tightness (lines 437, 486):
  `diagQuad2D`, `diagQuadGrad2D`, `exists_gdls_tight_witness_fin2`.

## Formalization Notes

None.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2310_02015

/-! ### Boxed PEP certificate identity (lines 633–651) -/

section BoxedIdentity

private lemma norm_linComb4_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c d : ℝ) (u v w z : E) :
    ‖a • u + b • v + c • w + d • z‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 + b ^ 2 * ‖v‖ ^ 2 + c ^ 2 * ‖w‖ ^ 2 + d ^ 2 * ‖z‖ ^ 2 +
        2 * a * b * ⟪u, v⟫ + 2 * a * c * ⟪u, w⟫ + 2 * a * d * ⟪u, z⟫ +
        2 * b * c * ⟪v, w⟫ + 2 * b * d * ⟪v, z⟫ + 2 * c * d * ⟪w, z⟫ := by
  have hsmul : ∀ (r : ℝ) (x : E), ‖r • x‖ ^ 2 = r ^ 2 * ‖x‖ ^ 2 := fun r x ↦ by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h1 := norm_add_sq_real (a • u + b • v + c • w) (d • z)
  have h2 := norm_add_sq_real (a • u + b • v) (c • w)
  have h3 := norm_add_sq_real (a • u) (b • v)
  rw [h1, h2, h3, hsmul a u, hsmul b v, hsmul c w, hsmul d z]
  simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Boxed PEP decomposition identity (lines 633–651):
for any vectors `xStar, x₀, g₀, x₁, g₁` in a real inner product space, scalars `fStar, f₀, f₁`,
and `L, μ` with `L ≠ 0`, `L - μ ≠ 0`, and `L + μ ≠ 0`, the suboptimality gap
`(f₁ - fStar) - ((L - μ) / (L + μ)) ^ 2 * (f₀ - fStar)` plus the two nonnegative quadratic
residual terms equals the dual-weighted combination of the three `F_{μ,L}` interpolation
functionals `icMuLResidual` and the two orthogonality inner products. -/
theorem gdls_boxed_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L μ : ℝ} (hL : L ≠ 0) (hsub : L - μ ≠ 0) (hadd : L + μ ≠ 0)
    (xStar x₀ g₀ x₁ g₁ : E) (fStar f₀ f₁ : ℝ) :
    (f₁ - fStar) - ((L - μ) / (L + μ)) ^ 2 * (f₀ - fStar) +
      (μ * L / (2 * (L - μ))) *
        ‖(x₁ - xStar) - (1 / L : ℝ) • g₁ -
          ((L - μ) / (L + μ)) • ((x₀ - xStar) - (1 / L : ℝ) • g₀)‖ ^ 2 +
      (1 / (2 * L)) * ‖g₁ + g₀ - (2 * μ * L / (L + μ)) • (x₀ - xStar)‖ ^ 2 =
    (2 * μ * (L - μ) / (L + μ) ^ 2) * icMuLResidual L μ xStar 0 fStar x₀ g₀ f₀ +
      (2 * μ / (L + μ)) * icMuLResidual L μ xStar 0 fStar x₁ g₁ f₁ +
      ((L - μ) / (L + μ)) * icMuLResidual L μ x₀ g₀ f₀ x₁ g₁ f₁ +
      (2 / (L + μ)) * ⟪g₁, g₀⟫ + ⟪g₁, x₁ - x₀⟫ := by
  set u : E := x₀ - xStar
  set v : E := x₁ - xStar
  set w : E := g₀
  set z : E := g₁
  have h1m : 1 - μ / L = (L - μ) / L := by field_simp
  have hv1 :
      (x₁ - xStar) - (1 / L : ℝ) • g₁ -
        ((L - μ) / (L + μ)) • ((x₀ - xStar) - (1 / L : ℝ) • g₀) =
      (-((L - μ) / (L + μ))) • u + (1 : ℝ) • v +
        ((L - μ) / (L * (L + μ))) • w + (-(1 / L)) • z := by
    dsimp only [u, v, w, z]
    rw [smul_sub, smul_smul]
    have hcoeff : ((L - μ) / (L + μ)) * (1 / L) = (L - μ) / (L * (L + μ)) := by
      field_simp
    rw [hcoeff]
    module
  have hv2 :
      g₁ + g₀ - (2 * μ * L / (L + μ)) • (x₀ - xStar) =
      (-(2 * μ * L / (L + μ))) • u + (0 : ℝ) • v + (1 : ℝ) • w + (1 : ℝ) • z := by
    dsimp only [u, v, w, z]
    module
  have hv3 : (0 : E) - g₀ = (0 : ℝ) • u + (0 : ℝ) • v + (-1 : ℝ) • w + (0 : ℝ) • z := by
    dsimp only [u, v, w, z]
    module
  have hv4 :
      (xStar - (1 / L : ℝ) • (0 : E)) - (x₀ - (1 / L : ℝ) • g₀) =
      (-1 : ℝ) • u + (0 : ℝ) • v + (1 / L : ℝ) • w + (0 : ℝ) • z := by
    dsimp only [u, v, w, z]
    module
  have hv5 : (0 : E) - g₁ = (0 : ℝ) • u + (0 : ℝ) • v + (0 : ℝ) • w + (-1 : ℝ) • z := by
    dsimp only [u, v, w, z]
    module
  have hv6 :
      (xStar - (1 / L : ℝ) • (0 : E)) - (x₁ - (1 / L : ℝ) • g₁) =
      (0 : ℝ) • u + (-1 : ℝ) • v + (0 : ℝ) • w + (1 / L : ℝ) • z := by
    dsimp only [u, v, w, z]
    module
  have hv7 : g₀ - g₁ = (0 : ℝ) • u + (0 : ℝ) • v + (1 : ℝ) • w + (-1 : ℝ) • z := by
    dsimp only [u, v, w, z]
    module
  have hv8 :
      (x₀ - (1 / L : ℝ) • g₀) - (x₁ - (1 / L : ℝ) • g₁) =
      (1 : ℝ) • u + (-1 : ℝ) • v + (-(1 / L : ℝ)) • w + (1 / L : ℝ) • z := by
    dsimp only [u, v, w, z]
    module
  have hin1 : ⟪g₀, xStar - x₀⟫ = -⟪u, w⟫ := by
    have hneg : xStar - x₀ = -u := by dsimp only [u]; module
    rw [hneg, inner_neg_right, real_inner_comm]
  have hin2 : ⟪g₁, xStar - x₁⟫ = -⟪v, z⟫ := by
    have hneg : xStar - x₁ = -v := by dsimp only [v]; module
    rw [hneg, inner_neg_right, real_inner_comm]
  have hin3 : ⟪g₁, x₀ - x₁⟫ = ⟪u, z⟫ - ⟪v, z⟫ := by
    have hdiff : x₀ - x₁ = u - v := by dsimp only [u, v]; module
    rw [hdiff, inner_sub_right, real_inner_comm z u, real_inner_comm z v]
  have hin4 : ⟪g₁, g₀⟫ = ⟪w, z⟫ := real_inner_comm w z
  have hin5 : ⟪g₁, x₁ - x₀⟫ = ⟪v, z⟫ - ⟪u, z⟫ := by
    have hdiff : x₁ - x₀ = v - u := by dsimp only [u, v]; module
    rw [hdiff, inner_sub_right, real_inner_comm z v, real_inner_comm z u]
  rw [icMuLResidual_def, icMuLResidual_def, icMuLResidual_def, h1m, hv1, hv2, hv3, hv4, hv5, hv6,
    hv7, hv8,
    hin1, hin2, hin3, hin4, hin5,
    norm_linComb4_sq, norm_linComb4_sq, norm_linComb4_sq, norm_linComb4_sq,
    norm_linComb4_sq, norm_linComb4_sq, norm_linComb4_sq, norm_linComb4_sq]
  field_simp
  ring

end BoxedIdentity

/-! ### Single-step and multi-step `GDLS` convergence rates (`0 < μ ≤ L`) -/

section GdlsConvergence

private lemma eq_add_half_mul_norm_sq_of_strongConvex_hasLipschitzGrad
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : StrongConvexOn univ L f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {xStar : E} (hxStar : IsMinOn f univ xStar) (y : E) :
    f y = f xStar + L / 2 * ‖y - xStar‖ ^ 2 := by
  have hgStar : g xStar = 0 := hsmooth.grad_eq_zero_of_isMin hxStar
  have hub : f y ≤ f xStar + L / 2 * ‖y - xStar‖ ^ 2 := by
    have h := hsmooth.apply_le_add_inner_add_div_norm_sq xStar y
    rw [hgStar, inner_zero_left, add_zero] at h
    exact h
  let φ : E → ℝ := fun z ↦ f z - L / 2 * ‖z‖ ^ 2
  have hφ_conv : ConvexOn ℝ univ φ := TauCeti.strongConvexOn_sub_half_norm_sq_convexOn hf
  have hφ_deriv : HasFDerivAt φ (innerSL ℝ (g xStar - L • xStar)) xStar :=
    TauCeti.hasFDerivAt_sub_half_mul_norm_sq (hsmooth.hasFDerivAt xStar)
  have hconv := hφ_conv.add_inner_le_of_hasFDerivAt (g := fun z ↦ g z - L • z) hφ_deriv y
  have hnsq : ‖y‖ ^ 2 = ‖xStar‖ ^ 2 + 2 * ⟪xStar, y - xStar⟫ + ‖y - xStar‖ ^ 2 := by
    simpa only [add_sub_cancel] using norm_add_sq_real xStar (y - xStar)
  have hin : ⟪g xStar - L • xStar, y - xStar⟫ = -L * ⟪xStar, y - xStar⟫ := by
    rw [hgStar, zero_sub, inner_neg_left, real_inner_smul_left]
    ring
  dsimp only [φ] at hconv
  rw [hnsq, hin] at hconv
  linarith

private lemma clm_hasFDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (x : E) :
    HasFDerivAt L L x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [map_add, add_sub_cancel_left, sub_self]
  exact Asymptotics.isLittleO_zero _ _

private lemma grad_eq_smul_sub_of_strongConvex_hasLipschitzGrad
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : StrongConvexOn univ L f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {xStar : E} (hxStar : IsMinOn f univ xStar) (y : E) :
    g y = L • (y - xStar) := by
  have hd1 : HasFDerivAt (fun z ↦ f z - L / 2 * ‖z‖ ^ 2) (innerSL ℝ (g y - L • y)) y :=
    TauCeti.hasFDerivAt_sub_half_mul_norm_sq (hsmooth.hasFDerivAt y)
  have hconst : HasFDerivAt (fun _ : E ↦ f xStar + L / 2 * ‖xStar‖ ^ 2) (0 : E →L[ℝ] ℝ) y := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_apply, sub_self]
    exact Asymptotics.isLittleO_zero _ _
  have heq :
      (fun z ↦ f z - L / 2 * ‖z‖ ^ 2) =
        fun z ↦ (f xStar + L / 2 * ‖xStar‖ ^ 2) - innerSL ℝ (L • xStar) z := by
    ext z
    rw [eq_add_half_mul_norm_sq_of_strongConvex_hasLipschitzGrad hf hsmooth hxStar z,
      innerSL_apply_apply, real_inner_smul_left, norm_sub_sq_real, real_inner_comm z xStar]
    ring
  have hd2 : HasFDerivAt (fun z ↦ f z - L / 2 * ‖z‖ ^ 2) (innerSL ℝ (-L • xStar)) y := by
    rw [heq]
    refine (HasFDerivAt.sub hconst (clm_hasFDerivAt (innerSL ℝ (L • xStar)) y)).congr_fderiv ?_
    ext v
    simp only [sub_apply, zero_apply, innerSL_apply_apply, real_inner_smul_left]
    ring
  have huniq : innerSL ℝ (g y - L • y) = innerSL ℝ (-L • xStar) := hd1.unique hd2
  have hdiff : g y - L • y = -L • xStar := by
    refine ext_inner_right ℝ fun v ↦ ?_
    have hv := congrArg (fun φ : E →L[ℝ] ℝ ↦ φ v) huniq
    simpa only [innerSL_apply_apply] using hv
  calc
    g y = (g y - L • y) + L • y := by abel
    _ = (-L • xStar) + L • y := by rw [hdiff]
    _ = L • (y - xStar) := by module

/-- Single-step convergence guarantee under the combined orthogonality condition
`⟪g x₁, x₁ - x₀ + (2 / (L + μ)) • g x₀⟫ = 0` (line 659), valid for all `0 < μ ≤ L` including the
boundary case `μ = L`. -/
theorem gdls_one_step_suboptimality_of_combined_orthogonality
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L μ : ℝ} {f : E → ℝ} {g : E → E} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {xStar x₀ x₁ : E} (hxStar : IsMinOn f univ xStar)
    (horth : ⟪g x₁, x₁ - x₀ + (2 / (L + μ)) • g x₀⟫ = 0) :
    f x₁ - f xStar ≤ ((L - μ) / (L + μ)) ^ 2 * (f x₀ - f xStar) := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hadd : 0 < L + μ := add_pos hL hμ
  rcases hμL.eq_or_lt with heq | hlt
  · subst μ
    have hg₀ := grad_eq_smul_sub_of_strongConvex_hasLipschitzGrad hf hsmooth hxStar x₀
    have hg₁ := grad_eq_smul_sub_of_strongConvex_hasLipschitzGrad hf hsmooth hxStar x₁
    have hcomb : x₁ - x₀ + (2 / (L + L)) • g x₀ = x₁ - xStar := by
      have h2L : 2 / (L + L) = 1 / L := by
        have hLne : L ≠ 0 := hL.ne'
        field_simp
        ring
      rw [h2L, hg₀, smul_smul, one_div_mul_cancel hL.ne', one_smul]
      abel
    rw [hcomb, hg₁, real_inner_smul_left, real_inner_self_eq_norm_sq] at horth
    have hnorm0 : ‖x₁ - xStar‖ = 0 := by
      have hsq0 : ‖x₁ - xStar‖ ^ 2 = 0 := (mul_eq_zero.mp horth).resolve_left hL.ne'
      exact sq_eq_zero_iff.mp hsq0
    have hx₁ : x₁ = xStar := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    simp [hx₁]
  · have hsub : 0 < L - μ := sub_pos.mpr hlt
    have hgStar : g xStar = 0 := hsmooth.grad_eq_zero_of_isMin hxStar
    have hic0 : icMuLResidual L μ xStar 0 (f xStar) x₀ (g x₀) (f x₀) ≤ 0 := by
      rw [← hgStar]
      exact icMuLResidual_nonpos hμ hlt hf hsmooth xStar x₀
    have hic1 : icMuLResidual L μ xStar 0 (f xStar) x₁ (g x₁) (f x₁) ≤ 0 := by
      rw [← hgStar]
      exact icMuLResidual_nonpos hμ hlt hf hsmooth xStar x₁
    have hic01 : icMuLResidual L μ x₀ (g x₀) (f x₀) x₁ (g x₁) (f x₁) ≤ 0 :=
      icMuLResidual_nonpos hμ hlt hf hsmooth x₀ x₁
    have horth' : (2 / (L + μ)) * ⟪g x₁, g x₀⟫ + ⟪g x₁, x₁ - x₀⟫ = 0 := by
      rw [inner_add_right, real_inner_smul_right] at horth
      linarith
    have hid := gdls_boxed_identity hL.ne' hsub.ne' hadd.ne'
      xStar x₀ (g x₀) x₁ (g x₁) (f xStar) (f x₀) (f x₁)
    have hq1 :
        0 ≤ (μ * L / (2 * (L - μ))) *
          ‖(x₁ - xStar) - (1 / L : ℝ) • (g x₁) -
            ((L - μ) / (L + μ)) • ((x₀ - xStar) - (1 / L : ℝ) • (g x₀))‖ ^ 2 := by
      positivity
    have hq2 :
        0 ≤ (1 / (2 * L)) * ‖g x₁ + g x₀ - (2 * μ * L / (L + μ)) • (x₀ - xStar)‖ ^ 2 := by
      positivity
    have hrhs1 :
        (2 * μ * (L - μ) / (L + μ) ^ 2) *
          icMuLResidual L μ xStar 0 (f xStar) x₀ (g x₀) (f x₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hic0
    have hrhs2 :
        (2 * μ / (L + μ)) * icMuLResidual L μ xStar 0 (f xStar) x₁ (g x₁) (f x₁) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hic1
    have hrhs3 :
        ((L - μ) / (L + μ)) * icMuLResidual L μ x₀ (g x₀) (f x₀) x₁ (g x₁) (f x₁) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hic01
    linarith

/-- Single-step convergence guarantee from the two `GDLS` orthogonality conditions
`⟪g x₁, g x₀⟫ = 0` and `⟪g x₁, x₁ - x₀⟫ = 0` (lines 477–478, 624). -/
theorem gdls_one_step_suboptimality_of_orthogonality
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L μ : ℝ} {f : E → ℝ} {g : E → E} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {xStar x₀ x₁ : E} (hxStar : IsMinOn f univ xStar)
    (horth1 : ⟪g x₁, g x₀⟫ = 0) (horth2 : ⟪g x₁, x₁ - x₀⟫ = 0) :
    f x₁ - f xStar ≤ ((L - μ) / (L + μ)) ^ 2 * (f x₀ - f xStar) := by
  apply gdls_one_step_suboptimality_of_combined_orthogonality hμ hμL hf hsmooth hxStar
  rw [inner_add_right, real_inner_smul_right, horth1, horth2, mul_zero, add_zero]

/-- Single-step worst-case convergence rate for exact line-search gradient descent
(Eq. `(GDLS)`, lines 433–435, 624):
`f x₁ - f xStar ≤ ((L - μ) / (L + μ)) ^ 2 * (f x₀ - f xStar)`. -/
theorem gdls_one_step_suboptimality
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L μ : ℝ} {f : E → ℝ} {g : E → E} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {xStar x₀ x₁ : E} (hxStar : IsMinOn f univ xStar)
    (hstep : IsExactLineSearchStep f g x₀ x₁) :
    f x₁ - f xStar ≤ ((L - μ) / (L + μ)) ^ 2 * (f x₀ - f xStar) :=
  gdls_one_step_suboptimality_of_orthogonality hμ hμL hf hsmooth hxStar
    (inner_grad_eq_zero_of_isExactLineSearchStep hsmooth.hasFDerivAt hstep)
    (inner_grad_sub_eq_zero_of_isExactLineSearchStep hsmooth.hasFDerivAt hstep)

/-- `T`-step worst-case convergence rate for exact line-search gradient descent (Eq. `(GDLS)`,
line 430): `f (x T) - f xStar ≤ ((L - μ) / (L + μ)) ^ (2 * T) * (f (x 0) - f xStar)`. -/
theorem gdls_suboptimality_rate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L μ : ℝ} {f : E → ℝ} {g : E → E} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {xStar : E} (hxStar : IsMinOn f univ xStar)
    {x : ℕ → E} (hseq : IsExactLineSearchSeq f g x) (T : ℕ) :
    f (x T) - f xStar ≤ ((L - μ) / (L + μ)) ^ (2 * T) * (f (x 0) - f xStar) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hstep := gdls_one_step_suboptimality hμ hμL hf hsmooth hxStar
      (isExactLineSearchSeq_iff.mp hseq T)
    have hq2 : 0 ≤ ((L - μ) / (L + μ)) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left ih hq2
    have hpow :
        ((L - μ) / (L + μ)) ^ (2 * (T + 1)) =
          ((L - μ) / (L + μ)) ^ 2 * ((L - μ) / (L + μ)) ^ (2 * T) := by
      rw [show 2 * (T + 1) = 2 + 2 * T by ring, pow_add]
    rw [hpow, mul_assoc]
    exact hstep.trans hmul

end GdlsConvergence

/-! ### Extension to fixed step-size `2 / (L + μ)` gradient descent (line 659) -/

section FixedStepGD

/-- One step of gradient descent with fixed step-size `2 / (L + μ)` (line 659):
`x₁ = x₀ - (2 / (L + μ)) • g x₀`. -/
@[nolint defsWithUnderscore]
def IsFixedStepGDStep {E : Type*} [Sub E] [SMul ℝ E]
    (L μ : ℝ) (g : E → E) (x₀ x₁ : E) : Prop :=
  x₁ = x₀ - (2 / (L + μ)) • g x₀

/-- Definitional formula for `IsFixedStepGDStep`. -/
lemma isFixedStepGDStep_def {E : Type*} [Sub E] [SMul ℝ E]
    (L μ : ℝ) (g : E → E) (x₀ x₁ : E) :
    IsFixedStepGDStep L μ g x₀ x₁ = (x₁ = x₀ - (2 / (L + μ)) • g x₀) := by
  rfl

/-- Characterization of `IsFixedStepGDStep`. -/
@[simp] lemma isFixedStepGDStep_iff {E : Type*} [Sub E] [SMul ℝ E]
    {L μ : ℝ} {g : E → E} {x₀ x₁ : E} :
    IsFixedStepGDStep L μ g x₀ x₁ ↔ x₁ = x₀ - (2 / (L + μ)) • g x₀ := by
  rfl

/-- Trajectory generated by gradient descent with fixed step-size `2 / (L + μ)`. -/
@[nolint defsWithUnderscore]
noncomputable def fixedStepGDSeq {E : Type*} [Sub E] [SMul ℝ E]
    (L μ : ℝ) (g : E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t + 1 => fixedStepGDSeq L μ g x₀ t - (2 / (L + μ)) • g (fixedStepGDSeq L μ g x₀ t)

/-- Base case of `fixedStepGDSeq`. -/
@[simp] lemma fixedStepGDSeq_zero {E : Type*} [Sub E] [SMul ℝ E]
    (L μ : ℝ) (g : E → E) (x₀ : E) :
    fixedStepGDSeq L μ g x₀ 0 = x₀ := by
  rfl

/-- Step recurrence of `fixedStepGDSeq`. -/
@[simp] lemma fixedStepGDSeq_succ {E : Type*} [Sub E] [SMul ℝ E]
    (L μ : ℝ) (g : E → E) (x₀ : E) (t : ℕ) :
    fixedStepGDSeq L μ g x₀ (t + 1) =
      fixedStepGDSeq L μ g x₀ t - (2 / (L + μ)) • g (fixedStepGDSeq L μ g x₀ t) := by
  rfl

/-- Any step `x₁ = x₀ - (2 / (L + μ)) • g x₀` satisfies the combined orthogonality condition
`⟪g x₁, x₁ - x₀ + (2 / (L + μ)) • g x₀⟫ = 0` (line 659). -/
theorem inner_grad_combined_eq_zero_of_isFixedStepGDStep
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L μ : ℝ} {g : E → E} {x₀ x₁ : E}
    (hstep : IsFixedStepGDStep L μ g x₀ x₁) :
    ⟪g x₁, x₁ - x₀ + (2 / (L + μ)) • g x₀⟫ = 0 := by
  have hzero : x₁ - x₀ + (2 / (L + μ)) • g x₀ = 0 := by
    rw [isFixedStepGDStep_iff.mp hstep]
    abel
  rw [hzero, inner_zero_right]

/-- Single-step convergence guarantee for gradient descent with fixed step-size `2 / (L + μ)`
(line 659): `f x₁ - f xStar ≤ ((L - μ) / (L + μ)) ^ 2 * (f x₀ - f xStar)`. -/
theorem fixedStepGD_one_step_suboptimality
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L μ : ℝ} {f : E → ℝ} {g : E → E} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {xStar x₀ x₁ : E} (hxStar : IsMinOn f univ xStar)
    (hstep : IsFixedStepGDStep L μ g x₀ x₁) :
    f x₁ - f xStar ≤ ((L - μ) / (L + μ)) ^ 2 * (f x₀ - f xStar) :=
  gdls_one_step_suboptimality_of_combined_orthogonality hμ hμL hf hsmooth hxStar
    (inner_grad_combined_eq_zero_of_isFixedStepGDStep hstep)

/-- `T`-step convergence rate for gradient descent with fixed step-size `2 / (L + μ)` (line 659):
`f (fixedStepGDSeq L μ g x₀ T) - f xStar ≤ ((L - μ) / (L + μ)) ^ (2 * T) * (f x₀ - f xStar)`. -/
theorem fixedStepGD_suboptimality_rate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L μ : ℝ} {f : E → ℝ} {g : E → E} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {xStar : E} (hxStar : IsMinOn f univ xStar) (x₀ : E) (T : ℕ) :
    f (fixedStepGDSeq L μ g x₀ T) - f xStar ≤
      ((L - μ) / (L + μ)) ^ (2 * T) * (f x₀ - f xStar) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hstep := fixedStepGD_one_step_suboptimality hμ hμL hf hsmooth hxStar
      (fixedStepGDSeq_succ L μ g x₀ T)
    have hq2 : 0 ≤ ((L - μ) / (L + μ)) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left ih hq2
    have hpow :
        ((L - μ) / (L + μ)) ^ (2 * (T + 1)) =
          ((L - μ) / (L + μ)) ^ 2 * ((L - μ) / (L + μ)) ^ (2 * T) := by
      rw [show 2 * (T + 1) = 2 + 2 * T by ring, pow_add]
    rw [hpow, mul_assoc]
    exact hstep.trans hmul

end FixedStepGD

/-! ### Tight 2-dimensional quadratic witness (`EuclideanSpace ℝ (Fin 2)`) -/

section TightnessWitness

/-- Diagonal quadratic objective `f(u₀, u₁) = (μ / 2) * u₀ ^ 2 + (L / 2) * u₁ ^ 2` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def diagQuad2D (μ L : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (μ / 2) * (u.ofLp 0) ^ 2 + (L / 2) * (u.ofLp 1) ^ 2

/-- Definitional formula for `diagQuad2D`. -/
lemma diagQuad2D_def (μ L : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    diagQuad2D μ L u = (μ / 2) * (u.ofLp 0) ^ 2 + (L / 2) * (u.ofLp 1) ^ 2 := by
  rfl

/-- Gradient `∇f(u₀, u₁) = (μ * u₀, L * u₁)` of `diagQuad2D μ L`. -/
@[nolint defsWithUnderscore]
noncomputable def diagQuadGrad2D (μ L : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![μ * u.ofLp 0, L * u.ofLp 1]

/-- Definitional formula for `diagQuadGrad2D`. -/
lemma diagQuadGrad2D_def (μ L : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    diagQuadGrad2D μ L u = WithLp.toLp 2 ![μ * u.ofLp 0, L * u.ofLp 1] := by
  rfl

/-- Coordinate evaluation for `diagQuadGrad2D`. -/
@[simp] lemma diagQuadGrad2D_apply (μ L : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (diagQuadGrad2D μ L u).ofLp i = (![μ * u.ofLp 0, L * u.ofLp 1] : Fin 2 → ℝ) i := by
  rfl

private lemma diagQuad2D_isMinOn_zero {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 0 ≤ L) :
    IsMinOn (diagQuad2D μ L) univ 0 := by
  intro u _
  change diagQuad2D μ L 0 ≤ diagQuad2D μ L u
  rw [diagQuad2D_def, diagQuad2D_def]
  simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero]
  positivity

private lemma diagQuad2D_strongConvexOn {μ L : ℝ} (hμL : μ ≤ L) :
    StrongConvexOn univ μ (diagQuad2D μ L) := by
  rw [strongConvexOn_iff_convex]
  have hshift :
      (fun u : EuclideanSpace ℝ (Fin 2) ↦ diagQuad2D μ L u - μ / 2 * ‖u‖ ^ 2) =
        fun u ↦ ((L - μ) / 2) * (u.ofLp 1) ^ 2 := by
    ext u
    rw [diagQuad2D_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  rw [hshift]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsub : 0 ≤ (L - μ) / 2 := by linarith
  have hba : a - a ^ 2 = a * b := by
    calc
      a - a ^ 2 = a * (1 - a) := by ring
      _ = a * b := by rw [← hab]; ring
  have hbb : b - b ^ 2 = a * b := by
    calc
      b - b ^ 2 = b * (1 - b) := by ring
      _ = a * b := by rw [← hab]; ring
  have hid :
      a * (((L - μ) / 2) * (x.ofLp 1) ^ 2) + b * (((L - μ) / 2) * (y.ofLp 1) ^ 2) -
        ((L - μ) / 2) * ((a • x + b • y).ofLp 1) ^ 2 =
      ((L - μ) / 2) * a * b * (x.ofLp 1 - y.ofLp 1) ^ 2 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      a * (((L - μ) / 2) * x.ofLp 1 ^ 2) + b * (((L - μ) / 2) * y.ofLp 1 ^ 2) -
          (L - μ) / 2 * (a * x.ofLp 1 + b * y.ofLp 1) ^ 2 =
        ((L - μ) / 2) * ((a - a ^ 2) * x.ofLp 1 ^ 2 + (b - b ^ 2) * y.ofLp 1 ^ 2 -
          2 * a * b * x.ofLp 1 * y.ofLp 1) := by ring
      _ = ((L - μ) / 2) * a * b * (x.ofLp 1 - y.ofLp 1) ^ 2 := by
        rw [hba, hbb]
        ring
  have hnonneg : 0 ≤ ((L - μ) / 2) * a * b * (x.ofLp 1 - y.ofLp 1) ^ 2 := by positivity
  simp only [smul_eq_mul] at hid ⊢
  linarith

private lemma diagQuad2D_hasFDerivAt (μ L : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (diagQuad2D μ L) (innerSL ℝ (diagQuadGrad2D μ L u)) u := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hp0 := clm_hasFDerivAt p0 u
  have hp1 := clm_hasFDerivAt p1 u
  have hd0 := HasFDerivAt.const_mul (HasFDerivAt.mul hp0 hp0) (μ / 2)
  have hd1 := HasFDerivAt.const_mul (HasFDerivAt.mul hp1 hp1) (L / 2)
  have heq : diagQuad2D μ L = fun v ↦ (μ / 2) * (p0 v * p0 v) + (L / 2) * (p1 v * p1 v) := by
    ext v
    rw [diagQuad2D_def]
    simp only [sq]
    rfl
  rw [heq]
  refine (HasFDerivAt.add hd0 hd1).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, innerSL_apply_apply, PiLp.inner_apply,
    Fin.sum_univ_two, diagQuadGrad2D_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  change μ / 2 * (u.ofLp 0 * v.ofLp 0 + u.ofLp 0 * v.ofLp 0) +
      L / 2 * (u.ofLp 1 * v.ofLp 1 + u.ofLp 1 * v.ofLp 1) =
    v.ofLp 0 * (μ * u.ofLp 0) + v.ofLp 1 * (L * u.ofLp 1)
  ring

private lemma diagQuad2D_hasLipschitzGrad {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ ≤ L) :
    TauCeti.HasLipschitzGrad L (diagQuad2D μ L) (diagQuadGrad2D μ L) := by
  have hL : 0 ≤ L := hμ.trans hμL
  refine TauCeti.hasLipschitzGrad_iff.mpr ⟨hL, diagQuad2D_hasFDerivAt μ L, fun u v ↦ ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _)),
    EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, diagQuadGrad2D_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
  have hμsq : μ ^ 2 ≤ L ^ 2 := by nlinarith
  have h0sq : 0 ≤ (u.ofLp 0 - v.ofLp 0) ^ 2 := sq_nonneg _
  nlinarith

/-- Tightness witness on `EuclideanSpace ℝ (Fin 2)`: for `μ = 1, L = 3` and `f(u₀, u₁) =
(1 / 2) * u₀ ^ 2 + (3 / 2) * u₁ ^ 2` with global minimizer `0` and initial iterate `x₀ = (3, 1)`,
the exact line-search step `x₁ = (3 / 2, -1 / 2)` achieves exact equality
`f x₁ - f 0 = ((L - μ) / (L + μ)) ^ 2 * (f x₀ - f 0)`. -/
theorem exists_gdls_tight_witness_fin2 :
    let μ : ℝ := 1
    let L : ℝ := 3
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := diagQuad2D μ L
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := diagQuadGrad2D μ L
    ∃ x₀ x₁ : EuclideanSpace ℝ (Fin 2),
      IsMinOn f univ 0 ∧
      StrongConvexOn univ μ f ∧
      TauCeti.HasLipschitzGrad L f g ∧
      IsExactLineSearchStep f g x₀ x₁ ∧
      f x₁ - f 0 = ((L - μ) / (L + μ)) ^ 2 * (f x₀ - f 0) := by
  dsimp only
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 1]
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, -1 / 2]
  refine ⟨x₀, x₁, diagQuad2D_isMinOn_zero (by norm_num) (by norm_num),
    diagQuad2D_strongConvexOn (by norm_num),
    diagQuad2D_hasLipschitzGrad (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [isExactLineSearchStep_iff]
    refine ⟨-1 / 2, ?_, fun t ↦ ?_⟩
    · ext i
      fin_cases i <;>
      · simp [x₀, x₁, diagQuadGrad2D_apply]
        norm_num
    · have hid :
          diagQuad2D 1 3 (x₀ + t • diagQuadGrad2D 1 3 x₀) - diagQuad2D 1 3 x₁ =
            18 * (t + 1 / 2) ^ 2 := by
        simp only [diagQuad2D_def, PiLp.add_apply, PiLp.smul_apply, diagQuadGrad2D_apply,
          smul_eq_mul, x₀, x₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      have hnn : 0 ≤ 18 * (t + 1 / 2) ^ 2 := by positivity
      linarith
  · simp only [diagQuad2D_def, PiLp.zero_apply, x₀, x₁, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num

end TightnessWitness

end Papers.arxiv_2310_02015
