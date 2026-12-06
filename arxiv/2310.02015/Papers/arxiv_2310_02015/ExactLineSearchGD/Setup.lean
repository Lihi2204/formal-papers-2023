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

public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Papers.arxiv_2310_02015.PEP.Lifting
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Exact Line-Search Gradient Descent: Optimality Conditions and PEP Formulation

Formalization of the Performance Estimation Problem (`PEP`) setup for gradient descent with exact
line-search from Section 5 (lines 425–625) of
Baptiste Goujaud, Aymeric Dieuleveut, and Adrien Taylor, *On Fundamental Proof Structures in
First-Order Optimization* (`arXiv:2310.02015`, `arxiv_version.tex`).

## Main declarations

- `Papers.arxiv_2310_02015.icMuLResidual`, `Papers.arxiv_2310_02015.icMuLResidual_def`,
  `Papers.arxiv_2310_02015.icMuLResidual_self`, `Papers.arxiv_2310_02015.icMuLResidual_nonpos`:
  interpolation functional for `μ`-strongly convex `L`-smooth functions
  `F_{μ,L}` and its nonpositivity on `StrongConvexOn Set.univ μ f` with
  `TauCeti.HasLipschitzGrad L`.
- `Papers.arxiv_2310_02015.IsExactLineSearchStep`,
  `Papers.arxiv_2310_02015.isExactLineSearchStep_def`,
  `Papers.arxiv_2310_02015.isExactLineSearchStep_iff`,
  `Papers.arxiv_2310_02015.IsExactLineSearchSeq`,
  `Papers.arxiv_2310_02015.isExactLineSearchSeq_def`,
  `Papers.arxiv_2310_02015.isExactLineSearchSeq_iff`,
  `Papers.arxiv_2310_02015.inner_grad_eq_zero_of_isExactLineSearchStep`,
  `Papers.arxiv_2310_02015.inner_grad_sub_eq_zero_of_isExactLineSearchStep`,
  `Papers.arxiv_2310_02015.isExactLineSearchStep_orthogonality`:
  exact line-search step predicate and its two first-order orthogonality
  conditions `⟪g x₁, g x₀⟫ = 0` and `⟪g x₁, x₁ - x₀⟫ = 0`.
- `Papers.arxiv_2310_02015.gdlsVP`, `Papers.arxiv_2310_02015.gdlsMP`,
  `Papers.arxiv_2310_02015.gdlsVI`, `Papers.arxiv_2310_02015.gdlsMI`,
  `Papers.arxiv_2310_02015.gdlsVF`, `Papers.arxiv_2310_02015.gdlsMF`,
  `Papers.arxiv_2310_02015.gdlsVA`, `Papers.arxiv_2310_02015.gdlsMA`:
  exact `Fin 3` vectors and `Matrix.SymmFrobenius (Fin 5)` symmetric matrices for the objective,
  initialization, six `F_{μ,L}` interpolation constraints `(★,0), (★,1), (0,★), (0,1), (1,★),`
  `(1,0)`, and two orthogonality constraints `(1), (2)` (lines 516–605).
- `Papers.arxiv_2310_02015.gdlsTau`, `Papers.arxiv_2310_02015.gdlsLamF`,
  `Papers.arxiv_2310_02015.gdlsLamA`, `Papers.arxiv_2310_02015.gdlsResVec1`,
  `Papers.arxiv_2310_02015.gdlsResVec2`, `Papers.arxiv_2310_02015.gdls_dual_vec_eq_zero`,
  `Papers.arxiv_2310_02015.gdls_dual_mat_neg_eq_outerSelf_add`,
  `Papers.arxiv_2310_02015.gdls_dual_mat_mem_psdCone`,
  `Papers.arxiv_2310_02015.gdls_pepDualFeasible`:
  exact dual multipliers (lines 608–622), explicit rank-2 positive semidefinite residual matrix
  `u₁ u₁ᵀ + u₂ u₂ᵀ`, and formal proof of `pepDualFeasible`.

## Source correspondence

From `arxiv_version.tex` (`arXiv:2310.02015`):

- Section 2.2 Eq. `(IC)` (lines 176–179) and Section 5 (lines 500–501):
  `icMuLResidual`, `icMuLResidual_def`, `icMuLResidual_self`, `icMuLResidual_nonpos`.
- Section 5 Eq. `(GDLS)` and orthogonality conditions (lines 430, 444–446, 476–483):
  `IsExactLineSearchStep`, `IsExactLineSearchSeq`, `inner_grad_eq_zero_of_isExactLineSearchStep`,
  `inner_grad_sub_eq_zero_of_isExactLineSearchStep`, `isExactLineSearchStep_orthogonality`.
- Section 5 SDP lifting matrices and vectors (lines 508–605):
  `gdlsVP`, `gdlsMP`, `gdlsVI`, `gdlsMI`, `gdlsVF`, `gdlsMF`, `gdlsVA`, `gdlsMA`, and the
  `pepEval` verification lemmas.
- Section 5 dual multipliers and dual feasibility (lines 608–622):
  `gdlsTau`, `gdlsLamF`, `gdlsLamA`, `gdlsResVec1`, `gdlsResVec2`,
  `gdls_dual_mat_neg_eq_outerSelf_add`, `gdls_pepDualFeasible`.

## Formalization Notes

None.
-/

public section

open Set
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2310_02015

/-! ### Strongly convex `L`-smooth interpolation functional (`eq:cni`) -/

section InterpolationMuL

/-- One-step `F_{μ,L}` interpolation functional:
`f_j - f_i + ⟪g_j, x_i - x_j⟫ + (1 / (2 * L)) * ‖g_i - g_j‖ ^ 2 +`
`(μ / (2 * (1 - μ / L))) * ‖(x_i - (1 / L) • g_i) - (x_j - (1 / L) • g_j)‖ ^ 2`,
which is nonpositive for every `μ`-strongly convex `L`-smooth function `f` with gradient `g`. -/
@[nolint defsWithUnderscore]
noncomputable def icMuLResidual {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L μ : ℝ) (x_i g_i : E) (f_i : ℝ) (x_j g_j : E) (f_j : ℝ) : ℝ :=
  f_j - f_i + ⟪g_j, x_i - x_j⟫ + (1 / (2 * L)) * ‖g_i - g_j‖ ^ 2 +
    (μ / (2 * (1 - μ / L))) * ‖(x_i - (1 / L) • g_i) - (x_j - (1 / L) • g_j)‖ ^ 2

/-- Definitional formula for `icMuLResidual`. -/
lemma icMuLResidual_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L μ : ℝ) (x_i g_i : E) (f_i : ℝ) (x_j g_j : E) (f_j : ℝ) :
    icMuLResidual L μ x_i g_i f_i x_j g_j f_j =
      f_j - f_i + ⟪g_j, x_i - x_j⟫ + (1 / (2 * L)) * ‖g_i - g_j‖ ^ 2 +
        (μ / (2 * (1 - μ / L))) * ‖(x_i - (1 / L) • g_i) - (x_j - (1 / L) • g_j)‖ ^ 2 := by
  rfl

/-- Evaluating `icMuLResidual` on identical triples gives `0`. -/
@[simp] lemma icMuLResidual_self {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L μ : ℝ) (x g : E) (f : ℝ) :
    icMuLResidual L μ x g f x g f = 0 := by
  simp [icMuLResidual_def]

/-- Nonpositivity of the `F_{μ,L}` interpolation functional `icMuLResidual` for
`μ`-strongly convex `L`-smooth function `f` with gradient `g` (`0 < μ < L`). -/
theorem icMuLResidual_nonpos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L μ : ℝ} {f : E → ℝ} {g : E → E} (hμ : 0 < μ) (hμL : μ < L)
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (x_i x_j : E) :
    icMuLResidual L μ x_i (g x_i) (f x_i) x_j (g x_j) (f x_j) ≤ 0 := by
  have hL : 0 < L := hμ.trans hμL
  have hsub : 0 < L - μ := sub_pos.mpr hμL
  let φ : E → ℝ := fun z ↦ f z - μ / 2 * ‖z‖ ^ 2
  let h : E → E := fun z ↦ g z - μ • z
  have hφ_conv : ConvexOn ℝ univ φ := TauCeti.strongConvexOn_sub_half_norm_sq_convexOn hf
  have hφ_deriv : ∀ z : E, HasFDerivAt φ (innerSL ℝ (h z)) z := fun z ↦
    TauCeti.hasFDerivAt_sub_half_mul_norm_sq (hsmooth.hasFDerivAt z)
  have hφ_ub : ∀ u v : E, φ v ≤ φ u + ⟪h u, v - u⟫ + (L - μ) / 2 * ‖v - u‖ ^ 2 := by
    intro u v
    have hfu := hsmooth.apply_le_add_inner_add_div_norm_sq u v
    have hnsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v - u⟫ + ‖v - u‖ ^ 2 := by
      simpa only [add_sub_cancel] using norm_add_sq_real u (v - u)
    have hhu : ⟪h u, v - u⟫ = ⟪g u, v - u⟫ - μ * ⟪u, v - u⟫ := by
      dsimp only [h]
      rw [inner_sub_left, real_inner_smul_left]
    dsimp only [φ]
    rw [hnsq, hhu]
    linarith
  have hbh := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hsub hφ_conv hφ_deriv hφ_ub x_j x_i
  have hφ_diff :
      φ x_i - φ x_j - ⟪h x_j, x_i - x_j⟫ =
        f x_i - f x_j - ⟪g x_j, x_i - x_j⟫ - μ / 2 * ‖x_i - x_j‖ ^ 2 := by
    have hnsq : ‖x_i‖ ^ 2 = ‖x_j‖ ^ 2 + 2 * ⟪x_j, x_i - x_j⟫ + ‖x_i - x_j‖ ^ 2 := by
      simpa only [add_sub_cancel] using norm_add_sq_real x_j (x_i - x_j)
    have hhj : ⟪h x_j, x_i - x_j⟫ = ⟪g x_j, x_i - x_j⟫ - μ * ⟪x_j, x_i - x_j⟫ := by
      dsimp only [h]
      rw [inner_sub_left, real_inner_smul_left]
    dsimp only [φ]
    rw [hnsq, hhj]
    ring
  have hh_sub : h x_i - h x_j = (g x_i - g x_j) - μ • (x_i - x_j) := by
    dsimp only [h]
    rw [smul_sub]
    abel
  have hh_norm :
      ‖h x_i - h x_j‖ ^ 2 =
        ‖g x_i - g x_j‖ ^ 2 - 2 * μ * ⟪g x_i - g x_j, x_i - x_j⟫ + μ ^ 2 * ‖x_i - x_j‖ ^ 2 := by
    rw [hh_sub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ.le, real_inner_smul_right,
      mul_pow]
    ring
  have hx_shift :
      (x_i - (1 / L) • g x_i) - (x_j - (1 / L) • g x_j) =
        (x_i - x_j) - (1 / L) • (g x_i - g x_j) := by
    rw [smul_sub]
    abel
  have hx_norm :
      ‖(x_i - (1 / L) • g x_i) - (x_j - (1 / L) • g x_j)‖ ^ 2 =
        ‖x_i - x_j‖ ^ 2 - 2 * (1 / L) * ⟪g x_i - g x_j, x_i - x_j⟫ +
          (1 / L) ^ 2 * ‖g x_i - g x_j‖ ^ 2 := by
    rw [hx_shift, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity),
      real_inner_smul_right, mul_pow, real_inner_comm (x_i - x_j) (g x_i - g x_j)]
    ring
  rw [icMuLResidual_def, hx_norm]
  rw [hφ_diff, hh_norm] at hbh
  have hLne : L ≠ 0 := hL.ne'
  have hsubne : L - μ ≠ 0 := hsub.ne'
  have h1m : 1 - μ / L = (L - μ) / L := by field_simp
  rw [h1m]
  have hid :
      1 / (2 * L) * ‖g x_i - g x_j‖ ^ 2 +
        μ / (2 * ((L - μ) / L)) *
          (‖x_i - x_j‖ ^ 2 - 2 * (1 / L) * ⟪g x_i - g x_j, x_i - x_j⟫ +
            (1 / L) ^ 2 * ‖g x_i - g x_j‖ ^ 2) =
      1 / (2 * (L - μ)) *
        (‖g x_i - g x_j‖ ^ 2 - 2 * μ * ⟪g x_i - g x_j, x_i - x_j⟫ + μ ^ 2 * ‖x_i - x_j‖ ^ 2) +
      μ / 2 * ‖x_i - x_j‖ ^ 2 := by
    field_simp
    ring
  linarith

end InterpolationMuL

/-! ### Exact line-search step and first-order optimality conditions (`eq:gdls`) -/

section LineSearchOptimality

/-- Exact line-search gradient descent step (Eq. `(GDLS)`, line 430): `x₁ = x₀ + α • g x₀`
minimizes `f` along the line `x₀ + span {g x₀}`. -/
@[nolint defsWithUnderscore]
def IsExactLineSearchStep {E : Type*} [Add E] [SMul ℝ E]
    (f : E → ℝ) (g : E → E) (x₀ x₁ : E) : Prop :=
  ∃ α : ℝ, x₁ = x₀ + α • g x₀ ∧ ∀ t : ℝ, f x₁ ≤ f (x₀ + t • g x₀)

/-- Definitional formula for `IsExactLineSearchStep`. -/
lemma isExactLineSearchStep_def {E : Type*} [Add E] [SMul ℝ E]
    (f : E → ℝ) (g : E → E) (x₀ x₁ : E) :
    IsExactLineSearchStep f g x₀ x₁ =
      (∃ α : ℝ, x₁ = x₀ + α • g x₀ ∧ ∀ t : ℝ, f x₁ ≤ f (x₀ + t • g x₀)) := by
  rfl

/-- Characterization of `IsExactLineSearchStep`. -/
lemma isExactLineSearchStep_iff {E : Type*} [Add E] [SMul ℝ E]
    {f : E → ℝ} {g : E → E} {x₀ x₁ : E} :
    IsExactLineSearchStep f g x₀ x₁ ↔
      ∃ α : ℝ, x₁ = x₀ + α • g x₀ ∧ ∀ t : ℝ, f x₁ ≤ f (x₀ + t • g x₀) := by
  rfl

/-- Multi-step exact line-search gradient descent trajectory `x : ℕ → E`. -/
@[nolint defsWithUnderscore]
def IsExactLineSearchSeq {E : Type*} [Add E] [SMul ℝ E]
    (f : E → ℝ) (g : E → E) (x : ℕ → E) : Prop :=
  ∀ t : ℕ, IsExactLineSearchStep f g (x t) (x (t + 1))

/-- Definitional formula for `IsExactLineSearchSeq`. -/
lemma isExactLineSearchSeq_def {E : Type*} [Add E] [SMul ℝ E]
    (f : E → ℝ) (g : E → E) (x : ℕ → E) :
    IsExactLineSearchSeq f g x = ∀ t : ℕ, IsExactLineSearchStep f g (x t) (x (t + 1)) := by
  rfl

/-- Characterization of `IsExactLineSearchSeq`. -/
lemma isExactLineSearchSeq_iff {E : Type*} [Add E] [SMul ℝ E]
    {f : E → ℝ} {g : E → E} {x : ℕ → E} :
    IsExactLineSearchSeq f g x ↔ ∀ t : ℕ, IsExactLineSearchStep f g (x t) (x (t + 1)) := by
  rfl

/-- First orthogonality condition of exact line-search (line 477): `⟪g x₁, g x₀⟫ = 0`. -/
theorem inner_grad_eq_zero_of_isExactLineSearchStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} {x₀ x₁ : E}
    (hf : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hstep : IsExactLineSearchStep f g x₀ x₁) :
    ⟪g x₁, g x₀⟫ = 0 := by
  obtain ⟨α, hx₁, hmin⟩ := hstep
  let φ : ℝ → ℝ := fun t ↦ f (x₀ + t • g x₀)
  have hloc : IsLocalMin φ α := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    change f (x₀ + α • g x₀) ≤ f (x₀ + t • g x₀)
    rw [← hx₁]
    exact hmin t
  have hpath : HasDerivAt (fun t : ℝ ↦ x₀ + t • g x₀) (g x₀) α := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x₀ + t • g x₀) ((1 : ℝ) • g x₀) α :=
      ((hasDerivAt_id α).smul_const (g x₀)).const_add x₀
    simpa only [one_smul] using h1
  have hcomp : HasDerivAt φ ⟪g x₁, g x₀⟫ α := by
    have hc := (hf x₁).comp_hasDerivAt_of_eq α hpath hx₁
    simpa only [φ, Function.comp_def, innerSL_apply_apply] using hc
  exact hloc.hasDerivAt_eq_zero hcomp

/-- Second orthogonality condition of exact line-search (line 478): `⟪g x₁, x₁ - x₀⟫ = 0`. -/
theorem inner_grad_sub_eq_zero_of_isExactLineSearchStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} {x₀ x₁ : E}
    (hf : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hstep : IsExactLineSearchStep f g x₀ x₁) :
    ⟪g x₁, x₁ - x₀⟫ = 0 := by
  have horth := inner_grad_eq_zero_of_isExactLineSearchStep hf hstep
  obtain ⟨α, hx₁, _⟩ := hstep
  have hdiff : x₁ - x₀ = α • g x₀ := by
    rw [hx₁, add_sub_cancel_left]
  rw [hdiff, real_inner_smul_right, horth, mul_zero]

/-- Combined first-order optimality conditions (lines 477–478) for an exact line-search step. -/
theorem isExactLineSearchStep_orthogonality {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} {x₀ x₁ : E}
    (hf : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hstep : IsExactLineSearchStep f g x₀ x₁) :
    ⟪g x₁, g x₀⟫ = 0 ∧ ⟪g x₁, x₁ - x₀⟫ = 0 :=
  ⟨inner_grad_eq_zero_of_isExactLineSearchStep hf hstep,
    inner_grad_sub_eq_zero_of_isExactLineSearchStep hf hstep⟩

end LineSearchOptimality

/-! ### Exact `Fin 3` and `Fin 5` PEP formulation (lines 516–605) -/

section GdlsPepData

/-- Performance vector `v_P = (-1, 0, 1)ᵀ` (line 517) for `F = (f_★, f_0, f_1)ᵀ`. -/
@[nolint defsWithUnderscore]
def gdlsVP : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-1, 0, 1]

/-- Definitional formula for `gdlsVP`. -/
lemma gdlsVP_def : gdlsVP = WithLp.toLp 2 ![-1, 0, 1] := by rfl

/-- Coordinate evaluation for `gdlsVP`. -/
@[simp] lemma gdlsVP_apply (i : Fin 3) : gdlsVP.ofLp i = (![-1, 0, 1] : Fin 3 → ℝ) i := by rfl

/-- Performance matrix `M_P = 0_5` (line 517). -/
@[nolint defsWithUnderscore]
def gdlsMP : Matrix.SymmFrobenius (Fin 5) := 0

/-- Definitional formula for `gdlsMP`. -/
lemma gdlsMP_def : gdlsMP = 0 := by rfl

/-- Matrix evaluation for `gdlsMP`. -/
@[simp] lemma toMatrix_gdlsMP : gdlsMP.toMatrix = 0 := by rfl

/-- Initialization vector `v_I = (-1, 1, 0)ᵀ` (line 518) for `F = (f_★, f_0, f_1)ᵀ`. -/
@[nolint defsWithUnderscore]
def gdlsVI : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-1, 1, 0]

/-- Definitional formula for `gdlsVI`. -/
lemma gdlsVI_def : gdlsVI = WithLp.toLp 2 ![-1, 1, 0] := by rfl

/-- Coordinate evaluation for `gdlsVI`. -/
@[simp] lemma gdlsVI_apply (i : Fin 3) : gdlsVI.ofLp i = (![-1, 1, 0] : Fin 3 → ℝ) i := by rfl

/-- Initialization matrix `M_I = 0_5` (line 518). -/
@[nolint defsWithUnderscore]
def gdlsMI : Matrix.SymmFrobenius (Fin 5) := 0

/-- Definitional formula for `gdlsMI`. -/
lemma gdlsMI_def : gdlsMI = 0 := by rfl

/-- Matrix evaluation for `gdlsMI`. -/
@[simp] lemma toMatrix_gdlsMI : gdlsMI.toMatrix = 0 := by rfl

/-- Function-value vectors `v_F^{(i,j)} ∈ ℝ³` (lines 521–581) indexed by `Fin 6` in the paper's
order `0 ↦ (★,0)`, `1 ↦ (★,1)`, `2 ↦ (0,★)`, `3 ↦ (0,1)`, `4 ↦ (1,★)`, `5 ↦ (1,0)`. -/
@[nolint defsWithUnderscore]
def gdlsVF (k : Fin 6) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 <|
    match k with
    | 0 => ![-1, 1, 0]
    | 1 => ![-1, 0, 1]
    | 2 => ![1, -1, 0]
    | 3 => ![0, -1, 1]
    | 4 => ![1, 0, -1]
    | 5 => ![0, 1, -1]

/-- Definitional formula for `gdlsVF`. -/
lemma gdlsVF_def (k : Fin 6) :
    gdlsVF k =
      WithLp.toLp 2
        (match k with
        | 0 => ![-1, 1, 0]
        | 1 => ![-1, 0, 1]
        | 2 => ![1, -1, 0]
        | 3 => ![0, -1, 1]
        | 4 => ![1, 0, -1]
        | 5 => ![0, 1, -1]) := by rfl

/-- Coordinate evaluation for `gdlsVF`. -/
@[simp] lemma gdlsVF_apply (k : Fin 6) (i : Fin 3) :
    (gdlsVF k).ofLp i =
      (match k with
      | 0 => ![(-1 : ℝ), 1, 0]
      | 1 => ![-1, 0, 1]
      | 2 => ![1, -1, 0]
      | 3 => ![0, -1, 1]
      | 4 => ![1, 0, -1]
      | 5 => ![0, 1, -1]) i := by rfl

private noncomputable def mkSymm5Fn (f : Fin 5 → Fin 5 → ℝ)
    (hf : ∀ i j, f i j = f j i) : Matrix.SymmFrobenius (Fin 5) :=
  Matrix.SymmFrobenius.ofIsSymm (Matrix.of f) (Matrix.ext fun i j ↦ hf j i)

private lemma mkSymm5Fn_toMatrix_apply (f : Fin 5 → Fin 5 → ℝ)
    (hf : ∀ i j, f i j = f j i) (i j : Fin 5) :
    (mkSymm5Fn f hf).toMatrix i j = f i j := rfl

private noncomputable def gdlsMF0Raw (L μ : ℝ) (i j : Fin 5) : ℝ :=
  (1 / (2 * (1 - μ / L))) *
    (if i = 0 ∧ j = 0 then μ
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -μ
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
    else if i = 1 ∧ j = 1 then μ
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -1
    else if i = 2 ∧ j = 2 then 1 / L
    else 0)

private noncomputable def gdlsMF1Raw (L μ : ℝ) (i j : Fin 5) : ℝ :=
  (1 / (2 * (1 - μ / L))) *
    (if i = 0 ∧ j = 0 then μ
    else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then -μ
    else if (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) then 1
    else if i = 3 ∧ j = 3 then μ
    else if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then -1
    else if i = 4 ∧ j = 4 then 1 / L
    else 0)

private noncomputable def gdlsMF2Raw (L μ : ℝ) (i j : Fin 5) : ℝ :=
  (1 / (2 * (1 - μ / L))) *
    (if i = 0 ∧ j = 0 then μ
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -μ
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then μ / L
    else if i = 1 ∧ j = 1 then μ
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -(μ / L)
    else if i = 2 ∧ j = 2 then 1 / L
    else 0)

private noncomputable def gdlsMF3Raw (L μ : ℝ) (i j : Fin 5) : ℝ :=
  (1 / (2 * (1 - μ / L))) *
    (if i = 1 ∧ j = 1 then μ
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -(μ / L)
    else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then -μ
    else if (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) then 1
    else if i = 2 ∧ j = 2 then 1 / L
    else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then μ / L
    else if (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) then -(1 / L)
    else if i = 3 ∧ j = 3 then μ
    else if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then -1
    else if i = 4 ∧ j = 4 then 1 / L
    else 0)

private noncomputable def gdlsMF4Raw (L μ : ℝ) (i j : Fin 5) : ℝ :=
  (1 / (2 * (1 - μ / L))) *
    (if i = 0 ∧ j = 0 then μ
    else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then -μ
    else if (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) then μ / L
    else if i = 3 ∧ j = 3 then μ
    else if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then -(μ / L)
    else if i = 4 ∧ j = 4 then 1 / L
    else 0)

private noncomputable def gdlsMF5Raw (L μ : ℝ) (i j : Fin 5) : ℝ :=
  (1 / (2 * (1 - μ / L))) *
    (if i = 1 ∧ j = 1 then μ
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -1
    else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then -μ
    else if (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) then μ / L
    else if i = 2 ∧ j = 2 then 1 / L
    else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1
    else if (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) then -(1 / L)
    else if i = 3 ∧ j = 3 then μ
    else if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then -(μ / L)
    else if i = 4 ∧ j = 4 then 1 / L
    else 0)

private lemma gdlsMF0Raw_symm (L μ : ℝ) (i j : Fin 5) :
    gdlsMF0Raw L μ i j = gdlsMF0Raw L μ j i := by
  fin_cases i <;> fin_cases j <;> simp [gdlsMF0Raw]

private lemma gdlsMF1Raw_symm (L μ : ℝ) (i j : Fin 5) :
    gdlsMF1Raw L μ i j = gdlsMF1Raw L μ j i := by
  fin_cases i <;> fin_cases j <;> simp [gdlsMF1Raw]

private lemma gdlsMF2Raw_symm (L μ : ℝ) (i j : Fin 5) :
    gdlsMF2Raw L μ i j = gdlsMF2Raw L μ j i := by
  fin_cases i <;> fin_cases j <;> simp [gdlsMF2Raw]

private lemma gdlsMF3Raw_symm (L μ : ℝ) (i j : Fin 5) :
    gdlsMF3Raw L μ i j = gdlsMF3Raw L μ j i := by
  fin_cases i <;> fin_cases j <;> simp [gdlsMF3Raw]

private lemma gdlsMF4Raw_symm (L μ : ℝ) (i j : Fin 5) :
    gdlsMF4Raw L μ i j = gdlsMF4Raw L μ j i := by
  fin_cases i <;> fin_cases j <;> simp [gdlsMF4Raw]

private lemma gdlsMF5Raw_symm (L μ : ℝ) (i j : Fin 5) :
    gdlsMF5Raw L μ i j = gdlsMF5Raw L μ j i := by
  fin_cases i <;> fin_cases j <;> simp [gdlsMF5Raw]

/-- Symmetric Gram-constraint matrices `M_F^{(i,j)} ∈ Matrix.SymmFrobenius (Fin 5)` (lines 524–581)
indexed by `Fin 6` in the paper's order `(★,0), (★,1), (0,★), (0,1), (1,★), (1,0)`. -/
@[nolint defsWithUnderscore]
noncomputable def gdlsMF (L μ : ℝ) : Fin 6 → Matrix.SymmFrobenius (Fin 5)
  | 0 => mkSymm5Fn (gdlsMF0Raw L μ) (gdlsMF0Raw_symm L μ)
  | 1 => mkSymm5Fn (gdlsMF1Raw L μ) (gdlsMF1Raw_symm L μ)
  | 2 => mkSymm5Fn (gdlsMF2Raw L μ) (gdlsMF2Raw_symm L μ)
  | 3 => mkSymm5Fn (gdlsMF3Raw L μ) (gdlsMF3Raw_symm L μ)
  | 4 => mkSymm5Fn (gdlsMF4Raw L μ) (gdlsMF4Raw_symm L μ)
  | 5 => mkSymm5Fn (gdlsMF5Raw L μ) (gdlsMF5Raw_symm L μ)

/-- Entrywise definitional formula for `gdlsMF`. -/
lemma gdlsMF_def (L μ : ℝ) (k : Fin 6) (i j : Fin 5) :
    (gdlsMF L μ k).toMatrix i j =
      (1 / (2 * (1 - μ / L))) *
        match k with
        | 0 =>
          if i = 0 ∧ j = 0 then μ
          else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -μ
          else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
          else if i = 1 ∧ j = 1 then μ
          else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -1
          else if i = 2 ∧ j = 2 then 1 / L
          else 0
        | 1 =>
          if i = 0 ∧ j = 0 then μ
          else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then -μ
          else if (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) then 1
          else if i = 3 ∧ j = 3 then μ
          else if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then -1
          else if i = 4 ∧ j = 4 then 1 / L
          else 0
        | 2 =>
          if i = 0 ∧ j = 0 then μ
          else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -μ
          else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then μ / L
          else if i = 1 ∧ j = 1 then μ
          else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -(μ / L)
          else if i = 2 ∧ j = 2 then 1 / L
          else 0
        | 3 =>
          if i = 1 ∧ j = 1 then μ
          else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -(μ / L)
          else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then -μ
          else if (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) then 1
          else if i = 2 ∧ j = 2 then 1 / L
          else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then μ / L
          else if (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) then -(1 / L)
          else if i = 3 ∧ j = 3 then μ
          else if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then -1
          else if i = 4 ∧ j = 4 then 1 / L
          else 0
        | 4 =>
          if i = 0 ∧ j = 0 then μ
          else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then -μ
          else if (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) then μ / L
          else if i = 3 ∧ j = 3 then μ
          else if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then -(μ / L)
          else if i = 4 ∧ j = 4 then 1 / L
          else 0
        | 5 =>
          if i = 1 ∧ j = 1 then μ
          else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -1
          else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then -μ
          else if (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) then μ / L
          else if i = 2 ∧ j = 2 then 1 / L
          else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1
          else if (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) then -(1 / L)
          else if i = 3 ∧ j = 3 then μ
          else if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then -(μ / L)
          else if i = 4 ∧ j = 4 then 1 / L
          else 0 := by
  fin_cases k <;> rfl

private lemma toMatrix_gdlsMF_zero (L μ : ℝ) (i j : Fin 5) :
    (gdlsMF L μ 0).toMatrix i j = gdlsMF0Raw L μ i j := rfl

private lemma toMatrix_gdlsMF_one (L μ : ℝ) (i j : Fin 5) :
    (gdlsMF L μ 1).toMatrix i j = gdlsMF1Raw L μ i j := rfl

private lemma toMatrix_gdlsMF_two (L μ : ℝ) (i j : Fin 5) :
    (gdlsMF L μ 2).toMatrix i j = gdlsMF2Raw L μ i j := rfl

private lemma toMatrix_gdlsMF_three (L μ : ℝ) (i j : Fin 5) :
    (gdlsMF L μ 3).toMatrix i j = gdlsMF3Raw L μ i j := rfl

private lemma toMatrix_gdlsMF_four (L μ : ℝ) (i j : Fin 5) :
    (gdlsMF L μ 4).toMatrix i j = gdlsMF4Raw L μ i j := rfl

private lemma toMatrix_gdlsMF_five (L μ : ℝ) (i j : Fin 5) :
    (gdlsMF L μ 5).toMatrix i j = gdlsMF5Raw L μ i j := rfl

/-- Algorithm function-value vectors `v_A^{(1)} = v_A^{(2)} = 0` (lines 585–597). -/
@[nolint defsWithUnderscore]
def gdlsVA (_ : Fin 2) : EuclideanSpace ℝ (Fin 3) := 0

/-- Definitional formula for `gdlsVA`. -/
lemma gdlsVA_def (l : Fin 2) : gdlsVA l = 0 := by rfl

/-- Evaluation of `gdlsVA`. -/
@[simp] lemma gdlsVA_eq_zero (l : Fin 2) : gdlsVA l = 0 := by rfl

private noncomputable def gdlsMA0Raw (i j : Fin 5) : ℝ :=
  (1 / 2 : ℝ) * (if (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) then 1 else 0)

private noncomputable def gdlsMA1Raw (i j : Fin 5) : ℝ :=
  (1 / 2 : ℝ) *
    (if (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) then -1
    else if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then 1
    else 0)

private lemma gdlsMA0Raw_symm (i j : Fin 5) : gdlsMA0Raw i j = gdlsMA0Raw j i := by
  fin_cases i <;> fin_cases j <;> simp [gdlsMA0Raw]

private lemma gdlsMA1Raw_symm (i j : Fin 5) : gdlsMA1Raw i j = gdlsMA1Raw j i := by
  fin_cases i <;> fin_cases j <;> simp [gdlsMA1Raw]

/-- Algorithm symmetric matrices `M_A^{(1)}, M_A^{(2)} ∈ Matrix.SymmFrobenius (Fin 5)`
(lines 588–604) encoding `⟪g₁, g₀⟫ = 0` and `⟪g₁, x₁ - x₀⟫ = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def gdlsMA : Fin 2 → Matrix.SymmFrobenius (Fin 5)
  | 0 => mkSymm5Fn gdlsMA0Raw gdlsMA0Raw_symm
  | 1 => mkSymm5Fn gdlsMA1Raw gdlsMA1Raw_symm

/-- Entrywise definitional formula for `gdlsMA`. -/
lemma gdlsMA_def (l : Fin 2) (i j : Fin 5) :
    (gdlsMA l).toMatrix i j =
      (1 / 2 : ℝ) *
        match l with
        | 0 => if (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) then 1 else 0
        | 1 =>
          if (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) then -1
          else if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then 1
          else 0 := by
  fin_cases l <;> rfl

private lemma toMatrix_gdlsMA_zero (i j : Fin 5) :
    (gdlsMA 0).toMatrix i j = gdlsMA0Raw i j := rfl

private lemma toMatrix_gdlsMA_one (i j : Fin 5) :
    (gdlsMA 1).toMatrix i j = gdlsMA1Raw i j := rfl

/-- Evaluating `(gdlsVP, gdlsMP)` on `F = (fStar, f₀, f₁)` and `G` yields `f₁ - fStar`. -/
theorem pepEval_gdlsP (fStar f₀ f₁ : ℝ) (G : Matrix.SymmFrobenius (Fin 5)) :
    pepEval gdlsVP gdlsMP (WithLp.toLp 2 ![fStar, f₀, f₁]) G = f₁ - fStar := by
  rw [pepEval_def, gdlsMP_def, inner_zero_right, add_zero, PiLp.inner_apply, Fin.sum_univ_three]
  simp [gdlsVP_apply]
  ring

/-- Evaluating `(gdlsVI, gdlsMI)` on `F = (fStar, f₀, f₁)` and `G` yields `f₀ - fStar`. -/
theorem pepEval_gdlsI (fStar f₀ f₁ : ℝ) (G : Matrix.SymmFrobenius (Fin 5)) :
    pepEval gdlsVI gdlsMI (WithLp.toLp 2 ![fStar, f₀, f₁]) G = f₀ - fStar := by
  rw [pepEval_def, gdlsMI_def, inner_zero_right, add_zero, PiLp.inner_apply, Fin.sum_univ_three]
  simp [gdlsVI_apply]
  ring

/-- Evaluating the two algorithm constraints `(gdlsVA l, gdlsMA l)` on `G = gramSymm ![xStar, x₀,
g₀, x₁, g₁]` recovers `⟪g₁, g₀⟫` for `l = 0` and `⟪g₁, x₁ - x₀⟫` for `l = 1`. -/
theorem pepEval_gdlsA {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : EuclideanSpace ℝ (Fin 3)) (xStar x₀ g₀ x₁ g₁ : E) :
    pepEval (gdlsVA 0) (gdlsMA 0) F (gramSymm ![xStar, x₀, g₀, x₁, g₁]) = ⟪g₁, g₀⟫ ∧
      pepEval (gdlsVA 1) (gdlsMA 1) F (gramSymm ![xStar, x₀, g₀, x₁, g₁]) = ⟪g₁, x₁ - x₀⟫ := by
  refine ⟨?_, ?_⟩
  · rw [pepEval_def, gdlsVA_eq_zero, inner_zero_right, zero_add, inner_gramSymm_eq_sum]
    suffices (1 / 2 : ℝ) * ⟪g₀, g₁⟫ + (1 / 2 : ℝ) * ⟪g₁, g₀⟫ = ⟪g₁, g₀⟫ by
      simpa [toMatrix_gdlsMA_zero, gdlsMA0Raw, Fin.sum_univ_five]
    rw [real_inner_comm g₀ g₁]
    ring
  · rw [pepEval_def, gdlsVA_eq_zero, inner_zero_right, zero_add, inner_gramSymm_eq_sum]
    suffices (1 / 2 : ℝ) * -⟪x₀, g₁⟫ + (1 / 2 : ℝ) * ⟪x₁, g₁⟫ +
        ((1 / 2 : ℝ) * -⟪g₁, x₀⟫ + (1 / 2 : ℝ) * ⟪g₁, x₁⟫) = ⟪g₁, x₁ - x₀⟫ by
      simpa [toMatrix_gdlsMA_one, gdlsMA1Raw, Fin.sum_univ_five]
    rw [inner_sub_right, real_inner_comm x₀ g₁, real_inner_comm x₁ g₁]
    ring

private lemma vecCons3_apply {α : Type*} (a b c : α) :
    (![a, b, c] : Fin 3 → α) 0 = a ∧
    (![a, b, c] : Fin 3 → α) 1 = b ∧
    (![a, b, c] : Fin 3 → α) 2 = c :=
  ⟨rfl, rfl, rfl⟩

private lemma vecCons5_apply {α : Type*} (a b c d e : α) :
    (![a, b, c, d, e] : Fin 5 → α) 0 = a ∧
    (![a, b, c, d, e] : Fin 5 → α) 1 = b ∧
    (![a, b, c, d, e] : Fin 5 → α) 2 = c ∧
    (![a, b, c, d, e] : Fin 5 → α) 3 = d ∧
    (![a, b, c, d, e] : Fin 5 → α) 4 = e :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma pepEval_gdlsF_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L μ : ℝ} (hL : L ≠ 0) (hsub : L - μ ≠ 0) (xStar x₀ g₀ x₁ g₁ : E) (fStar f₀ f₁ : ℝ) :
    pepEval (gdlsVF 0) (gdlsMF L μ 0) (WithLp.toLp 2 ![fStar, f₀, f₁])
      (gramSymm ![xStar, x₀, g₀, x₁, g₁]) = icMuLResidual L μ xStar 0 fStar x₀ g₀ f₀ := by
  have h1m : 1 - μ / L = (L - μ) / L := by field_simp
  rw [pepEval_def, PiLp.inner_apply, Fin.sum_univ_three, inner_gramSymm_eq_sum,
    icMuLResidual_def, h1m]
  simp only [vecCons3_apply, vecCons5_apply, gdlsVF_apply,
    toMatrix_gdlsMF_zero, gdlsMF0Raw, Fin.sum_univ_five, Fin.reduceEq,
    and_true, and_false, false_or, or_false, ↓reduceIte,
    mul_zero, zero_mul, add_zero, zero_sub, sub_zero, norm_neg, smul_zero,
    norm_sub_sq_real, real_inner_self_eq_norm_sq,
    RCLike.inner_apply, conj_trivial, mul_one,
    inner_sub_right, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, one_div, mul_pow, sq_abs, inv_pow]
  rw [real_inner_comm g₀ xStar, real_inner_comm x₀ xStar, real_inner_comm x₀ g₀]
  field_simp
  ring

private lemma pepEval_gdlsF_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L μ : ℝ} (hL : L ≠ 0) (hsub : L - μ ≠ 0) (xStar x₀ g₀ x₁ g₁ : E) (fStar f₀ f₁ : ℝ) :
    pepEval (gdlsVF 1) (gdlsMF L μ 1) (WithLp.toLp 2 ![fStar, f₀, f₁])
      (gramSymm ![xStar, x₀, g₀, x₁, g₁]) = icMuLResidual L μ xStar 0 fStar x₁ g₁ f₁ := by
  have h1m : 1 - μ / L = (L - μ) / L := by field_simp
  rw [pepEval_def, PiLp.inner_apply, Fin.sum_univ_three, inner_gramSymm_eq_sum,
    icMuLResidual_def, h1m]
  simp only [vecCons3_apply, vecCons5_apply, gdlsVF_apply,
    toMatrix_gdlsMF_one, gdlsMF1Raw, Fin.sum_univ_five, Fin.reduceEq,
    and_true, and_false, false_or, or_false, ↓reduceIte,
    mul_zero, zero_mul, add_zero, zero_sub, sub_zero, norm_neg, smul_zero,
    norm_sub_sq_real, real_inner_self_eq_norm_sq,
    RCLike.inner_apply, conj_trivial, mul_one,
    inner_sub_right, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, one_div, mul_pow, sq_abs, inv_pow]
  rw [real_inner_comm g₁ xStar, real_inner_comm x₁ xStar, real_inner_comm x₁ g₁]
  field_simp
  ring

private lemma pepEval_gdlsF_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L μ : ℝ} (hL : L ≠ 0) (hsub : L - μ ≠ 0) (xStar x₀ g₀ x₁ g₁ : E) (fStar f₀ f₁ : ℝ) :
    pepEval (gdlsVF 2) (gdlsMF L μ 2) (WithLp.toLp 2 ![fStar, f₀, f₁])
      (gramSymm ![xStar, x₀, g₀, x₁, g₁]) = icMuLResidual L μ x₀ g₀ f₀ xStar 0 fStar := by
  have h1m : 1 - μ / L = (L - μ) / L := by field_simp
  rw [pepEval_def, PiLp.inner_apply, Fin.sum_univ_three, inner_gramSymm_eq_sum,
    icMuLResidual_def, h1m]
  simp only [vecCons3_apply, vecCons5_apply, gdlsVF_apply,
    toMatrix_gdlsMF_two, gdlsMF2Raw, Fin.sum_univ_five, Fin.reduceEq,
    and_true, and_false, false_or, or_false, ↓reduceIte,
    mul_zero, zero_mul, add_zero, sub_zero, smul_zero,
    norm_sub_sq_real, real_inner_self_eq_norm_sq,
    RCLike.inner_apply, conj_trivial, inner_zero_left,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, one_div, mul_pow, sq_abs, inv_pow]
  rw [real_inner_comm g₀ xStar, real_inner_comm x₀ xStar, real_inner_comm x₀ g₀]
  field_simp
  ring

private lemma pepEval_gdlsF_three {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L μ : ℝ} (hL : L ≠ 0) (hsub : L - μ ≠ 0) (xStar x₀ g₀ x₁ g₁ : E) (fStar f₀ f₁ : ℝ) :
    pepEval (gdlsVF 3) (gdlsMF L μ 3) (WithLp.toLp 2 ![fStar, f₀, f₁])
      (gramSymm ![xStar, x₀, g₀, x₁, g₁]) = icMuLResidual L μ x₀ g₀ f₀ x₁ g₁ f₁ := by
  have h1m : 1 - μ / L = (L - μ) / L := by field_simp
  rw [pepEval_def, PiLp.inner_apply, Fin.sum_univ_three, inner_gramSymm_eq_sum,
    icMuLResidual_def, h1m]
  simp only [vecCons3_apply, vecCons5_apply, gdlsVF_apply,
    toMatrix_gdlsMF_three, gdlsMF3Raw, Fin.sum_univ_five, Fin.reduceEq,
    and_true, and_false, false_or, or_false, ↓reduceIte,
    mul_zero, zero_mul, add_zero, zero_add,
    norm_sub_sq_real, real_inner_self_eq_norm_sq,
    RCLike.inner_apply, conj_trivial, mul_one,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, one_div, mul_pow, sq_abs, inv_pow]
  rw [real_inner_comm g₀ x₀, real_inner_comm x₁ x₀, real_inner_comm g₁ x₀,
    real_inner_comm x₁ g₀, real_inner_comm g₁ g₀, real_inner_comm g₁ x₁]
  field_simp
  ring

private lemma pepEval_gdlsF_four {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L μ : ℝ} (hL : L ≠ 0) (hsub : L - μ ≠ 0) (xStar x₀ g₀ x₁ g₁ : E) (fStar f₀ f₁ : ℝ) :
    pepEval (gdlsVF 4) (gdlsMF L μ 4) (WithLp.toLp 2 ![fStar, f₀, f₁])
      (gramSymm ![xStar, x₀, g₀, x₁, g₁]) = icMuLResidual L μ x₁ g₁ f₁ xStar 0 fStar := by
  have h1m : 1 - μ / L = (L - μ) / L := by field_simp
  rw [pepEval_def, PiLp.inner_apply, Fin.sum_univ_three, inner_gramSymm_eq_sum,
    icMuLResidual_def, h1m]
  simp only [vecCons3_apply, vecCons5_apply, gdlsVF_apply,
    toMatrix_gdlsMF_four, gdlsMF4Raw, Fin.sum_univ_five, Fin.reduceEq,
    and_true, and_false, false_or, or_false, ↓reduceIte,
    mul_zero, zero_mul, add_zero, sub_zero, smul_zero,
    norm_sub_sq_real, real_inner_self_eq_norm_sq,
    RCLike.inner_apply, conj_trivial, inner_zero_left,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, one_div, mul_pow, sq_abs, inv_pow]
  rw [real_inner_comm x₁ xStar, real_inner_comm g₁ xStar, real_inner_comm g₁ x₁]
  field_simp
  ring

private lemma pepEval_gdlsF_five {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L μ : ℝ} (hL : L ≠ 0) (hsub : L - μ ≠ 0) (xStar x₀ g₀ x₁ g₁ : E) (fStar f₀ f₁ : ℝ) :
    pepEval (gdlsVF 5) (gdlsMF L μ 5) (WithLp.toLp 2 ![fStar, f₀, f₁])
      (gramSymm ![xStar, x₀, g₀, x₁, g₁]) = icMuLResidual L μ x₁ g₁ f₁ x₀ g₀ f₀ := by
  have h1m : 1 - μ / L = (L - μ) / L := by field_simp
  rw [pepEval_def, PiLp.inner_apply, Fin.sum_univ_three, inner_gramSymm_eq_sum,
    icMuLResidual_def, h1m]
  simp only [vecCons3_apply, vecCons5_apply, gdlsVF_apply,
    toMatrix_gdlsMF_five, gdlsMF5Raw, Fin.sum_univ_five, Fin.reduceEq,
    and_true, and_false, false_or, or_false, ↓reduceIte,
    mul_zero, zero_mul, add_zero, zero_add,
    norm_sub_sq_real, real_inner_self_eq_norm_sq,
    RCLike.inner_apply, conj_trivial, mul_one,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, one_div, mul_pow, sq_abs, inv_pow]
  rw [real_inner_comm g₀ x₀, real_inner_comm x₁ x₀, real_inner_comm g₁ x₀,
    real_inner_comm x₁ g₀, real_inner_comm g₁ g₀, real_inner_comm g₁ x₁]
  field_simp
  ring

/-- Evaluating the six class constraints `(gdlsVF k, gdlsMF L μ k)` on `F = (fStar, f₀, f₁)` and
`G = gramSymm ![xStar, x₀, g₀, x₁, g₁]` matches `icMuLResidual` on `(★,0), (★,1), (0,★), (0,1),`
(1,0)`. -/
theorem pepEval_gdlsF {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L μ : ℝ} (hL : L ≠ 0) (hsub : L - μ ≠ 0)
    (xStar x₀ g₀ x₁ g₁ : E) (fStar f₀ f₁ : ℝ) :
    let F : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![fStar, f₀, f₁]
    let G : Matrix.SymmFrobenius (Fin 5) := gramSymm ![xStar, x₀, g₀, x₁, g₁]
    pepEval (gdlsVF 0) (gdlsMF L μ 0) F G = icMuLResidual L μ xStar 0 fStar x₀ g₀ f₀ ∧
      pepEval (gdlsVF 1) (gdlsMF L μ 1) F G = icMuLResidual L μ xStar 0 fStar x₁ g₁ f₁ ∧
      pepEval (gdlsVF 2) (gdlsMF L μ 2) F G = icMuLResidual L μ x₀ g₀ f₀ xStar 0 fStar ∧
      pepEval (gdlsVF 3) (gdlsMF L μ 3) F G = icMuLResidual L μ x₀ g₀ f₀ x₁ g₁ f₁ ∧
      pepEval (gdlsVF 4) (gdlsMF L μ 4) F G = icMuLResidual L μ x₁ g₁ f₁ xStar 0 fStar ∧
      pepEval (gdlsVF 5) (gdlsMF L μ 5) F G = icMuLResidual L μ x₁ g₁ f₁ x₀ g₀ f₀ :=
  ⟨pepEval_gdlsF_zero hL hsub xStar x₀ g₀ x₁ g₁ fStar f₀ f₁,
    pepEval_gdlsF_one hL hsub xStar x₀ g₀ x₁ g₁ fStar f₀ f₁,
    pepEval_gdlsF_two hL hsub xStar x₀ g₀ x₁ g₁ fStar f₀ f₁,
    pepEval_gdlsF_three hL hsub xStar x₀ g₀ x₁ g₁ fStar f₀ f₁,
    pepEval_gdlsF_four hL hsub xStar x₀ g₀ x₁ g₁ fStar f₀ f₁,
    pepEval_gdlsF_five hL hsub xStar x₀ g₀ x₁ g₁ fStar f₀ f₁⟩

end GdlsPepData

/-! ### Exact dual multipliers and rank-2 PSD residual certificate (lines 608–622) -/

section GdlsDualCertificate

/-- Exact worst-case contraction factor `τ = ((L - μ) / (L + μ)) ^ 2` (line 608). -/
@[nolint defsWithUnderscore]
noncomputable def gdlsTau (L μ : ℝ) : ℝ :=
  ((L - μ) / (L + μ)) ^ 2

/-- Definitional formula for `gdlsTau`. -/
lemma gdlsTau_def (L μ : ℝ) : gdlsTau L μ = ((L - μ) / (L + μ)) ^ 2 := by rfl

/-- Dual multipliers `λ_F` (lines 614–619) for the six `F_{μ,L}` interpolation constraints. -/
@[nolint defsWithUnderscore]
noncomputable def gdlsLamF (L μ : ℝ) (k : Fin 6) : ℝ :=
  if k = 0 then 2 * μ * (L - μ) / (L + μ) ^ 2
  else if k = 1 then 2 * μ / (L + μ)
  else if k = 3 then (L - μ) / (L + μ)
  else 0

/-- Definitional formula for `gdlsLamF`. -/
lemma gdlsLamF_def (L μ : ℝ) (k : Fin 6) :
    gdlsLamF L μ k =
      if k = 0 then 2 * μ * (L - μ) / (L + μ) ^ 2
      else if k = 1 then 2 * μ / (L + μ)
      else if k = 3 then (L - μ) / (L + μ)
      else 0 := by rfl

/-- Evaluation of `gdlsLamF`. -/
@[simp] lemma gdlsLamF_apply (L μ : ℝ) (k : Fin 6) :
    gdlsLamF L μ k =
      if k = 0 then 2 * μ * (L - μ) / (L + μ) ^ 2
      else if k = 1 then 2 * μ / (L + μ)
      else if k = 3 then (L - μ) / (L + μ)
      else 0 := by rfl

/-- Dual multipliers `λ_A` (lines 620–621) for the two orthogonality constraints. -/
@[nolint defsWithUnderscore]
noncomputable def gdlsLamA (L μ : ℝ) (l : Fin 2) : ℝ :=
  if l = 0 then 2 / (L + μ) else 1

/-- Definitional formula for `gdlsLamA`. -/
lemma gdlsLamA_def (L μ : ℝ) (l : Fin 2) :
    gdlsLamA L μ l = if l = 0 then 2 / (L + μ) else 1 := by rfl

/-- Evaluation of `gdlsLamA`. -/
@[simp] lemma gdlsLamA_apply (L μ : ℝ) (l : Fin 2) :
    gdlsLamA L μ l = if l = 0 then 2 / (L + μ) else 1 := by rfl

/-- First rank-one factor `u₁ ∈ EuclideanSpace ℝ (Fin 5)` of the dual residual matrix
`M_res = u₁ u₁ᵀ + u₂ u₂ᵀ`. -/
@[nolint defsWithUnderscore]
noncomputable def gdlsResVec1 (L μ : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 fun i : Fin 5 ↦ Real.sqrt (μ * L / (2 * (L - μ))) *
    (if i = 0 then -(2 * μ / (L + μ))
    else if i = 1 then -((L - μ) / (L + μ))
    else if i = 2 then (L - μ) / (L * (L + μ))
    else if i = 3 then 1
    else -(1 / L))

/-- Definitional formula for `gdlsResVec1`. -/
lemma gdlsResVec1_def (L μ : ℝ) :
    gdlsResVec1 L μ =
      WithLp.toLp 2 fun i : Fin 5 ↦ Real.sqrt (μ * L / (2 * (L - μ))) *
        (if i = 0 then -(2 * μ / (L + μ))
        else if i = 1 then -((L - μ) / (L + μ))
        else if i = 2 then (L - μ) / (L * (L + μ))
        else if i = 3 then 1
        else -(1 / L)) := by rfl

/-- Coordinate evaluation for `gdlsResVec1`. -/
@[simp] lemma gdlsResVec1_apply (L μ : ℝ) (i : Fin 5) :
    (gdlsResVec1 L μ).ofLp i = Real.sqrt (μ * L / (2 * (L - μ))) *
      (if i = 0 then -(2 * μ / (L + μ))
      else if i = 1 then -((L - μ) / (L + μ))
      else if i = 2 then (L - μ) / (L * (L + μ))
      else if i = 3 then 1
      else -(1 / L)) := by rfl

/-- Second rank-one factor `u₂ ∈ EuclideanSpace ℝ (Fin 5)` of the dual residual matrix
`M_res = u₁ u₁ᵀ + u₂ u₂ᵀ`. -/
@[nolint defsWithUnderscore]
noncomputable def gdlsResVec2 (L μ : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 fun i : Fin 5 ↦ Real.sqrt (1 / (2 * L)) *
    (if i = 0 then 2 * μ * L / (L + μ)
    else if i = 1 then -(2 * μ * L / (L + μ))
    else if i = 2 then 1
    else if i = 3 then 0
    else 1)

/-- Definitional formula for `gdlsResVec2`. -/
lemma gdlsResVec2_def (L μ : ℝ) :
    gdlsResVec2 L μ =
      WithLp.toLp 2 fun i : Fin 5 ↦ Real.sqrt (1 / (2 * L)) *
        (if i = 0 then 2 * μ * L / (L + μ)
        else if i = 1 then -(2 * μ * L / (L + μ))
        else if i = 2 then 1
        else if i = 3 then 0
        else 1) := by rfl

/-- Coordinate evaluation for `gdlsResVec2`. -/
@[simp] lemma gdlsResVec2_apply (L μ : ℝ) (i : Fin 5) :
    (gdlsResVec2 L μ).ofLp i = Real.sqrt (1 / (2 * L)) *
      (if i = 0 then 2 * μ * L / (L + μ)
      else if i = 1 then -(2 * μ * L / (L + μ))
      else if i = 2 then 1
      else if i = 3 then 0
      else 1) := by rfl

/-- Exact dual vector balance `v_P - τ v_I - ∑ λ_F v_F - ∑ λ_A v_A = 0` for `L + μ ≠ 0`. -/
theorem gdls_dual_vec_eq_zero {L μ : ℝ} (hadd : L + μ ≠ 0) :
    gdlsVP - gdlsTau L μ • gdlsVI -
      ∑ k : Fin 6, gdlsLamF L μ k • gdlsVF k -
      ∑ l : Fin 2, gdlsLamA L μ l • gdlsVA l = 0 := by
  ext i
  fin_cases i <;>
  · simp [Fin.sum_univ_six, gdlsVP_apply, gdlsVI_apply, gdlsVF_apply,
      gdlsVA_eq_zero, gdlsTau_def, gdlsLamF_apply, gdlsLamA_apply]
    field_simp
    ring

private lemma gdls_dual_mat_entry {L μ : ℝ} (hμ : 0 < μ) (hμL : μ < L) (i j : Fin 5) :
    (-(gdlsMP - gdlsTau L μ • gdlsMI -
      ∑ k : Fin 6, gdlsLamF L μ k • gdlsMF L μ k -
      ∑ l : Fin 2, gdlsLamA L μ l • gdlsMA l)).toMatrix i j =
      (Matrix.SymmFrobenius.outerSelf (gdlsResVec1 L μ) +
        Matrix.SymmFrobenius.outerSelf (gdlsResVec2 L μ)).toMatrix i j := by
  have hL : 0 < L := hμ.trans hμL
  have hsub : 0 < L - μ := sub_pos.mpr hμL
  have hadd : 0 < L + μ := add_pos hL hμ
  have hLne : L ≠ 0 := hL.ne'
  have hsubne : L - μ ≠ 0 := hsub.ne'
  have haddne : L + μ ≠ 0 := hadd.ne'
  have h1m : 1 - μ / L = (L - μ) / L := by field_simp
  rw [Fin.sum_univ_six, Fin.sum_univ_two]
  simp only [map_neg, map_sub, map_smul, map_add, Matrix.neg_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.add_apply, toMatrix_gdlsMP, toMatrix_gdlsMI,
    toMatrix_gdlsMF_zero, toMatrix_gdlsMF_one, toMatrix_gdlsMF_three,
    toMatrix_gdlsMA_zero, toMatrix_gdlsMA_one,
    gdlsTau_def, gdlsLamF_apply, gdlsLamA_apply,
    Matrix.SymmFrobenius.toMatrix_outerSelf_apply, gdlsResVec1_apply, gdlsResVec2_apply,
    Matrix.zero_apply, smul_eq_mul]
  generalize hs1 : Real.sqrt (μ * L / (2 * (L - μ))) = s1
  generalize hs2 : Real.sqrt (1 / (2 * L)) = s2
  have hsq1 : s1 ^ 2 = μ * L / (2 * (L - μ)) := by
    rw [← hs1, Real.sq_sqrt (by positivity)]
  have hsq2 : s2 ^ 2 = 1 / (2 * L) := by
    rw [← hs2, Real.sq_sqrt (by positivity)]
  fin_cases i <;> fin_cases j <;>
  · simp only [gdlsMF0Raw, gdlsMF1Raw, gdlsMF3Raw, gdlsMA0Raw, gdlsMA1Raw,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      and_self, and_true, and_false, false_or, or_false, ↓reduceIte,
      mul_zero, zero_mul, add_zero]
    rw [h1m]
    field_simp
    rw [hsq1]
    try rw [hsq2]
    field_simp
    ring

/-- Explicit rank-2 outer-product factorization of the dual residual matrix:
`-(M_P - τ M_I - ∑ λ_F M_F - ∑ λ_A M_A) = u₁ u₁ᵀ + u₂ u₂ᵀ` for `0 < μ < L`. -/
theorem gdls_dual_mat_neg_eq_outerSelf_add {L μ : ℝ} (hμ : 0 < μ) (hμL : μ < L) :
    -(gdlsMP - gdlsTau L μ • gdlsMI -
      ∑ k : Fin 6, gdlsLamF L μ k • gdlsMF L μ k -
      ∑ l : Fin 2, gdlsLamA L μ l • gdlsMA l) =
      Matrix.SymmFrobenius.outerSelf (gdlsResVec1 L μ) +
        Matrix.SymmFrobenius.outerSelf (gdlsResVec2 L μ) :=
  Matrix.SymmFrobenius.ext (gdls_dual_mat_entry hμ hμL)

/-- Positive semidefiniteness of the dual residual matrix in `ProperCone.psdCone (Fin 5)` for
`0 < μ < L`. -/
theorem gdls_dual_mat_mem_psdCone {L μ : ℝ} (hμ : 0 < μ) (hμL : μ < L) :
    -(gdlsMP - gdlsTau L μ • gdlsMI -
      ∑ k : Fin 6, gdlsLamF L μ k • gdlsMF L μ k -
      ∑ l : Fin 2, gdlsLamA L μ l • gdlsMA l) ∈ ProperCone.psdCone (Fin 5) := by
  rw [gdls_dual_mat_neg_eq_outerSelf_add hμ hμL]
  exact (ProperCone.psdCone (Fin 5)).add_mem
    (ProperCone.outerSelf_mem_psdCone (gdlsResVec1 L μ))
    (ProperCone.outerSelf_mem_psdCone (gdlsResVec2 L μ))

/-- Formal dual feasibility (`pepDualFeasible`) of `(gdlsTau L μ, gdlsLamF L μ, gdlsLamA L μ)` for
the exact line-search gradient descent PEP whenever `0 < μ < L` (lines 608–622). -/
theorem gdls_pepDualFeasible {L μ : ℝ} (hμ : 0 < μ) (hμL : μ < L) :
    pepDualFeasible gdlsVP gdlsMP gdlsVI gdlsMI gdlsVF (gdlsMF L μ) gdlsVA gdlsMA
      (gdlsTau L μ) (gdlsLamF L μ) (gdlsLamA L μ) := by
  have hL : 0 < L := hμ.trans hμL
  have hsub : 0 < L - μ := sub_pos.mpr hμL
  have hadd : 0 < L + μ := add_pos hL hμ
  rw [pepDualFeasible_iff]
  refine ⟨?_, ?_, ?_, gdls_dual_vec_eq_zero hadd.ne', gdls_dual_mat_mem_psdCone hμ hμL⟩
  · rw [gdlsTau_def]
    positivity
  · intro k
    fin_cases k
    · change 0 ≤ 2 * μ * (L - μ) / (L + μ) ^ 2; positivity
    · change 0 ≤ 2 * μ / (L + μ); positivity
    · change 0 ≤ (0 : ℝ); exact le_rfl
    · change 0 ≤ (L - μ) / (L + μ); positivity
    · change 0 ≤ (0 : ℝ); exact le_rfl
    · change 0 ≤ (0 : ℝ); exact le_rfl
  · intro l
    fin_cases l
    · change 0 ≤ 2 / (L + μ); positivity
    · change 0 ≤ (1 : ℝ); exact zero_le_one

end GdlsDualCertificate

end Papers.arxiv_2310_02015
