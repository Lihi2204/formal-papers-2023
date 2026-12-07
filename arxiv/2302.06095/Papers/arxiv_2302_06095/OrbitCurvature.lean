module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. N. Storchak, "On the geometric
   representation of the path integral reduction Jacobian in the path integral for interacting
   systems: The case of dependent coordinates in the description of reduced motion on the orbit
   space", arXiv:2302.06095 (v2), https://arxiv.org/abs/2302.06095. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2302_06095.LieAdjoint

/-!
# Orbit Metric, Christoffel Symbols, Ricci Tensor, and Scalar Curvature

This module formalizes the intrinsic Riemannian geometry of the group orbit in the left-invariant
frame $\{L_{\alpha}\}$ of `arXiv:2302.06095v2`, under standard Lean axioms:

- Right-invariant orbit metric `twistedMetric` ($\tilde d_{\alpha\beta}(a) =
  \rho^{\alpha'}_{\alpha}(a) \rho^{\beta'}_{\beta}(a) d_{\alpha'\beta'}$) and its inverse
  `twistedMetricInv` ($\tilde d^{\alpha\beta}(a) = \bar\rho^{\alpha}_{\alpha'}(a)
  \bar\rho^{\beta}_{\beta'}(a) d^{\alpha'\beta'}$), together with their smoothness, symmetry,
  positive-definiteness, and left-invariant derivative laws.
- Left-invariant Christoffel symbols `orbitGamma` ($\check\Gamma^{\sigma}_{\mu\nu}(a)$), their
  Koszul derivation (`orbitGamma_eq_koszul`), adjoint conjugation formula
  (`orbitGamma_eq_adjoint_conjugate`), trace vanishing (`sum_orbitGamma_diag_eq_zero`), and
  unimodular divergence (`sum_leftDeriv_orbitGamma`).
- Orbit Ricci tensor `orbitRicci` ($R_{\alpha\beta}(a)$), its reduced form
  (`orbitRicci_eq_reduced`), adjoint transformation (`orbitRicci_eq_adjoint_conjugate`), and the
  exact closed-form orbit scalar curvature identity `orbitScalarCurv_eq_closed`:
  $$R_{\mathcal G} = \tilde d^{\alpha\beta} R_{\alpha\beta} =
  \frac{1}{2} d^{\mu\nu} c^{\sigma}_{\mu\alpha} c^{\alpha}_{\nu\sigma} +
  \frac{1}{4} d_{\mu\sigma} d^{\alpha\beta} d^{\varepsilon\nu}
  c^{\mu}_{\varepsilon\alpha} c^{\sigma}_{\nu\beta}.$$

## Main declarations

- `twistedMetric`, `twistedMetricInv`: orbit metric $\tilde d(a)$ and inverse $\tilde d^{-1}(a)$.
- `leftDeriv_twistedMetric`, `leftDeriv_twistedMetricInv`: derivatives along $L_{\mu}$.
- `orbitGamma`, `orbitGamma_eq_koszul`, `orbitGamma_eq_adjoint_conjugate`: orbit Christoffel
  symbols and transformation laws.
- `sum_orbitGamma_diag_eq_zero`, `sum_leftDeriv_orbitGamma`: trace and divergence identities.
- `orbitRicci`, `orbitRicci_eq_reduced`, `orbitRicci_eq_adjoint_conjugate`: orbit Ricci tensor
  and reduction.
- `orbitScalarCurv`, `orbitScalarCurvClosed`, `orbitScalarCurv_eq_one`,
  `orbitScalarCurv_eq_closed`: orbit scalar curvature and closed-form identity.

## Source correspondence

- `main.tex` (`arXiv:2302.06095v2`):
  Section 3 (line 530), Section 3.1 (lines 967–970, 1028), Section 3.2 (lines 1195–1204),
  Appendix B (line 1691).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_06095

open scoped ContDiff Manifold
open Manifold Matrix

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [FiniteDimensional ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H_G G] [Group G] [LieGroup I_G ∞ G]
  {nG : ℕ}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### Private finite-sum permutation helpers -/

private theorem sum_comm3 {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (f : ι₁ → ι₂ → ι₃ → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private theorem sum_comm4 {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fintype ι₄] (f : ι₁ → ι₂ → ι₃ → ι₄ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d :=
  (Finset.sum_congr rfl fun _ _ ↦ sum_comm3 _).trans Finset.sum_comm

private theorem sum_comm5 {ι₁ ι₂ ι₃ ι₄ ι₅ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fintype ι₄] [Fintype ι₅] (f : ι₁ → ι₂ → ι₃ → ι₄ → ι₅ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ x, f a b c d x = ∑ x, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d x :=
  (Finset.sum_congr rfl fun _ _ ↦ sum_comm4 _).trans Finset.sum_comm

private theorem sum_ite_mul_left {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (f : ι → ℝ) :
    ∑ x, (if a = x then (1 : ℝ) else 0) * f x = f a := by
  simp

private theorem sum_ite_mul_right {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (f : ι → ℝ) :
    ∑ x, (if x = a then (1 : ℝ) else 0) * f x = f a := by
  simp

private theorem sum_neg4 {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fintype ι₄] (f : ι₁ → ι₂ → ι₃ → ι₄ → ℝ) :
    -(∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ a, ∑ b, ∑ c, ∑ d, -(f a b c d) := by
  simp only [Finset.sum_neg_distrib]

/-! ### Twisted orbit metric $\tilde d$ and inverse $\tilde d^{-1}$ -/

/-- Right-invariant orbit metric matrix $\tilde d(a) = \rho(a)^{\mathsf T} d \rho(a)$ in the
left-invariant frame $\{L_{\alpha}\}$. -/
def twistedMetric (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (d : Matrix (Fin nG) (Fin nG) ℝ) (a : G) : Matrix (Fin nG) (Fin nG) ℝ :=
  (adMatrix e a)ᵀ * d * adMatrix e a

/-- Defining matrix formula for `twistedMetric`. -/
theorem twistedMetric_def (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (d : Matrix (Fin nG) (Fin nG) ℝ) (a : G) :
    twistedMetric e d a = (adMatrix e a)ᵀ * d * adMatrix e a := by
  rw [twistedMetric]

/-- Entrywise expansion of the orbit metric:
$\tilde d_{\alpha\beta}(a) = \sum_{\alpha',\beta'}
\rho^{\alpha'}_{\alpha}(a) \rho^{\beta'}_{\beta}(a) d_{\alpha'\beta'}$. -/
theorem twistedMetric_apply (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (d : Matrix (Fin nG) (Fin nG) ℝ) (a : G) (α β : Fin nG) :
    twistedMetric e d a α β =
      ∑ α', ∑ β', adMatrix e a α' α * adMatrix e a β' β * d α' β' := by
  rw [twistedMetric_def, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- At the group identity, the orbit metric reduces to `d`. -/
@[simp]
theorem twistedMetric_one (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (d : Matrix (Fin nG) (Fin nG) ℝ) :
    twistedMetric e d 1 = d := by
  simp [twistedMetric_def]

/-- Symmetry of the orbit metric when `d` is symmetric. -/
theorem twistedMetric_symm (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    {d : Matrix (Fin nG) (Fin nG) ℝ} (hd : d.IsSymm) (a : G) :
    (twistedMetric e d a).IsSymm := by
  rw [Matrix.IsSymm, twistedMetric_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hd.eq, Matrix.mul_assoc]

/-- Positive-definiteness of the orbit metric when `d` is positive definite. -/
theorem twistedMetric_posDef (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    {d : Matrix (Fin nG) (Fin nG) ℝ} (hd : d.PosDef) (a : G) :
    (twistedMetric e d a).PosDef := by
  have hinj : Function.Injective (adMatrix e a).mulVec := fun x y hxy ↦ by
    simpa [Matrix.mulVec_mulVec] using congr_arg (adMatrixInv e a).mulVec hxy
  simpa [twistedMetric_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hd.conjTranspose_mul_mul_same hinj

/-- Smoothness of each matrix entry `a ↦ twistedMetric e d a α β`. -/
theorem contMDiff_twistedMetric_entry (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (d : Matrix (Fin nG) (Fin nG) ℝ) (α β : Fin nG) :
    ContMDiff I_G 𝓘(ℝ) ∞ (fun a : G ↦ twistedMetric e d a α β) := by
  have hfun : (fun a : G ↦ twistedMetric e d a α β) =
      fun a ↦ ∑ α', ∑ β', adMatrix e a α' α * adMatrix e a β' β * d α' β' :=
    funext fun a ↦ twistedMetric_apply e d a α β
  rw [hfun]
  exact ContMDiff.sum fun α' _ ↦ ContMDiff.sum fun β' _ ↦
    ((contMDiff_adMatrix_entry e α' α).mul (contMDiff_adMatrix_entry e β' β)).mul contMDiff_const

/-- Inverse orbit metric matrix $\tilde d^{-1}(a) = \bar\rho(a) d^{-1} \bar\rho(a)^{\mathsf T}$
in the left-invariant frame $\{L_{\alpha}\}$. -/
def twistedMetricInv (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (dInv : Matrix (Fin nG) (Fin nG) ℝ) (a : G) : Matrix (Fin nG) (Fin nG) ℝ :=
  adMatrixInv e a * dInv * (adMatrixInv e a)ᵀ

/-- Defining matrix formula for `twistedMetricInv`. -/
theorem twistedMetricInv_def (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (dInv : Matrix (Fin nG) (Fin nG) ℝ) (a : G) :
    twistedMetricInv e dInv a = adMatrixInv e a * dInv * (adMatrixInv e a)ᵀ := by
  rw [twistedMetricInv]

/-- Entrywise expansion of the inverse orbit metric:
$\tilde d^{\alpha\beta}(a) = \sum_{\alpha',\beta'}
\bar\rho^{\alpha}_{\alpha'}(a) \bar\rho^{\beta}_{\beta'}(a) d^{\alpha'\beta'}$. -/
theorem twistedMetricInv_apply (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (dInv : Matrix (Fin nG) (Fin nG) ℝ) (a : G) (α β : Fin nG) :
    twistedMetricInv e dInv a α β =
      ∑ α', ∑ β', adMatrixInv e a α α' * adMatrixInv e a β β' * dInv α' β' := by
  rw [twistedMetricInv_def, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- At the group identity, the inverse orbit metric reduces to `dInv`. -/
@[simp]
theorem twistedMetricInv_one (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (dInv : Matrix (Fin nG) (Fin nG) ℝ) :
    twistedMetricInv e dInv 1 = dInv := by
  simp [twistedMetricInv_def]

/-- Symmetry of the inverse orbit metric when `dInv` is symmetric. -/
theorem twistedMetricInv_symm (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    {dInv : Matrix (Fin nG) (Fin nG) ℝ} (hdInv : dInv.IsSymm) (a : G) :
    (twistedMetricInv e dInv a).IsSymm := by
  rw [Matrix.IsSymm, twistedMetricInv_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hdInv.eq, Matrix.mul_assoc]

/-- Positive-definiteness of the inverse orbit metric when `dInv` is positive definite. -/
theorem twistedMetricInv_posDef (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    {dInv : Matrix (Fin nG) (Fin nG) ℝ} (hdInv : dInv.PosDef) (a : G) :
    (twistedMetricInv e dInv a).PosDef := by
  have hinj : Function.Injective (adMatrixInv e a).vecMul := fun x y hxy ↦ by
    simpa [Matrix.vecMul_vecMul] using congr_arg (fun v ↦ v ᵥ* adMatrix e a) hxy
  simpa [twistedMetricInv_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdInv.mul_mul_conjTranspose_same hinj

/-- Matrix inverse identity $\tilde d^{-1}(a) \tilde d(a) = I$ when $d^{-1} d = I$. -/
theorem twistedMetricInv_mul_twistedMetric (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    {d dInv : Matrix (Fin nG) (Fin nG) ℝ} (hinv : dInv * d = 1) (a : G) :
    twistedMetricInv e dInv a * twistedMetric e d a = 1 := by
  rw [twistedMetricInv_def, twistedMetric_def]
  have htr : (adMatrixInv e a)ᵀ * (adMatrix e a)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, adMatrix_mul_adMatrixInv, Matrix.transpose_one]
  calc adMatrixInv e a * dInv * (adMatrixInv e a)ᵀ * ((adMatrix e a)ᵀ * d * adMatrix e a)
      = adMatrixInv e a * dInv * ((adMatrixInv e a)ᵀ * (adMatrix e a)ᵀ) * d * adMatrix e a := by
        simp only [Matrix.mul_assoc]
    _ = adMatrixInv e a * (dInv * d) * adMatrix e a := by
        rw [htr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hinv, Matrix.mul_one, adMatrixInv_mul_adMatrix]

/-- Coordinate form of $\tilde d^{-1}(a) \tilde d(a) = I$. -/
theorem sum_twistedMetricInv_mul_twistedMetric
    (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    {d dInv : Matrix (Fin nG) (Fin nG) ℝ} (hinv : dInv * d = 1) (a : G) (α β : Fin nG) :
    ∑ γ, twistedMetricInv e dInv a α γ * twistedMetric e d a γ β = if α = β then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    congr_fun (congr_fun (twistedMetricInv_mul_twistedMetric e hinv a) α) β

/-- Smoothness of each matrix entry `a ↦ twistedMetricInv e dInv a α β`. -/
theorem contMDiff_twistedMetricInv_entry (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (dInv : Matrix (Fin nG) (Fin nG) ℝ) (α β : Fin nG) :
    ContMDiff I_G 𝓘(ℝ) ∞ (fun a : G ↦ twistedMetricInv e dInv a α β) := by
  have hfun : (fun a : G ↦ twistedMetricInv e dInv a α β) =
      fun a ↦ ∑ α', ∑ β', adMatrixInv e a α α' * adMatrixInv e a β β' * dInv α' β' :=
    funext fun a ↦ twistedMetricInv_apply e dInv a α β
  rw [hfun]
  exact ContMDiff.sum fun α' _ ↦ ContMDiff.sum fun β' _ ↦
    ((contMDiff_adMatrixInv_entry e α α').mul (contMDiff_adMatrixInv_entry e β β')).mul
      contMDiff_const

private theorem sum_twistedMetricInv_mul_adMatrix
    (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (dInv : Matrix (Fin nG) (Fin nG) ℝ) (a : G) (σ γ' : Fin nG) :
    ∑ γ, twistedMetricInv e dInv a σ γ * adMatrix e a γ' γ =
      ∑ σ', adMatrixInv e a σ σ' * dInv σ' γ' := by
  have hmat : twistedMetricInv e dInv a * (adMatrix e a)ᵀ = adMatrixInv e a * dInv := by
    rw [twistedMetricInv_def, Matrix.mul_assoc, ← Matrix.transpose_mul,
      adMatrix_mul_adMatrixInv, Matrix.transpose_one, Matrix.mul_one]
  simpa only [Matrix.mul_apply, Matrix.transpose_apply] using congr_fun (congr_fun hmat σ) γ'

private theorem sum_adMatrix_mul_twistedMetricInv_mul_adMatrix
    (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (dInv : Matrix (Fin nG) (Fin nG) ℝ) (a : G) (α' β' : Fin nG) :
    ∑ α, ∑ β, adMatrix e a α' α * twistedMetricInv e dInv a α β * adMatrix e a β' β =
      dInv α' β' := by
  have hmat : adMatrix e a * twistedMetricInv e dInv a * (adMatrix e a)ᵀ = dInv := by
    rw [twistedMetricInv_def]
    calc adMatrix e a * (adMatrixInv e a * dInv * (adMatrixInv e a)ᵀ) * (adMatrix e a)ᵀ
        = (adMatrix e a * adMatrixInv e a) * dInv *
            ((adMatrixInv e a)ᵀ * (adMatrix e a)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = dInv := by
          rw [adMatrix_mul_adMatrixInv, Matrix.one_mul, ← Matrix.transpose_mul,
            adMatrix_mul_adMatrixInv, Matrix.transpose_one, Matrix.mul_one]
  have h := congr_fun (congr_fun hmat α') β'
  rw [Matrix.mul_apply] at h
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at h
  exact Finset.sum_comm.trans h

/-! ### Left-invariant derivatives of $\tilde d$ and $\tilde d^{-1}$ -/

/-- Left-invariant derivative of the orbit metric:
$L_{\mu} \tilde d_{\nu\gamma}(a) = \sum_{\varphi}
(c^{\varphi}_{\mu\nu} \tilde d_{\varphi\gamma}(a) +
c^{\varphi}_{\mu\gamma} \tilde d_{\nu\varphi}(a))$. -/
theorem leftDeriv_twistedMetric (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (d : Matrix (Fin nG) (Fin nG) ℝ) (μ ν γ : Fin nG) (a : G) :
    leftDeriv e μ (fun b ↦ twistedMetric e d b ν γ) a =
      ∑ φ, (structConst e φ μ ν * twistedMetric e d a φ γ +
        structConst e φ μ γ * twistedMetric e d a ν φ) := by
  have hfun : (fun b ↦ twistedMetric e d b ν γ) =
      fun b ↦ ∑ ν', ∑ γ', d ν' γ' * (adMatrix e b ν' ν * adMatrix e b γ' γ) :=
    funext fun b ↦ (twistedMetric_apply e d b ν γ).trans <|
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun]
  have hm : ∀ i j, MDifferentiableAt I_G 𝓘(ℝ) (fun b ↦ adMatrix e b i j) a := fun i j ↦
    (contMDiff_adMatrix_entry e i j).mdifferentiable (by simp) a
  have houter : ∀ ν', MDifferentiableAt I_G 𝓘(ℝ)
      (fun b ↦ ∑ γ', d ν' γ' * (adMatrix e b ν' ν * adMatrix e b γ' γ)) a := fun ν' ↦
    (ContMDiff.sum fun γ' _ ↦ contMDiff_const.mul
      ((contMDiff_adMatrix_entry e ν' ν).mul (contMDiff_adMatrix_entry e γ' γ))).mdifferentiable
      (by simp) a
  rw [leftDeriv_sum Finset.univ e μ (fun ν' _ ↦ houter ν')]
  have hstep : ∀ ν', leftDeriv e μ
      (fun b ↦ ∑ γ', d ν' γ' * (adMatrix e b ν' ν * adMatrix e b γ' γ)) a =
      ∑ γ', d ν' γ' *
        ((∑ φ, structConst e φ μ ν * adMatrix e a ν' φ) * adMatrix e a γ' γ +
          adMatrix e a ν' ν * (∑ φ, structConst e φ μ γ * adMatrix e a γ' φ)) := by
    intro ν'
    have hinner : ∀ γ', MDifferentiableAt I_G 𝓘(ℝ)
        (fun b ↦ d ν' γ' * (adMatrix e b ν' ν * adMatrix e b γ' γ)) a := fun γ' ↦
      mdifferentiableAt_const.mul ((hm ν' ν).mul (hm γ' γ))
    rw [leftDeriv_sum Finset.univ e μ (fun γ' _ ↦ hinner γ')]
    refine Finset.sum_congr rfl fun γ' _ ↦ ?_
    have hmul : MDifferentiableAt I_G 𝓘(ℝ)
        (fun b ↦ adMatrix e b ν' ν * adMatrix e b γ' γ) a := (hm ν' ν).mul (hm γ' γ)
    rw [leftDeriv_const_mul e μ (d ν' γ') hmul, leftDeriv_mul e μ (hm ν' ν) (hm γ' γ),
      leftDeriv_adMatrix, leftDeriv_adMatrix]
  simp_rw [hstep, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1 <;>
  · rw [sum_comm3]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [twistedMetric_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Left-invariant derivative of the inverse orbit metric:
$L_{\mu} \tilde d^{\alpha\beta}(a) = \sum_{\varphi}
(c^{\alpha}_{\varphi\mu} \tilde d^{\varphi\beta}(a) +
c^{\beta}_{\varphi\mu} \tilde d^{\alpha\varphi}(a))$. -/
theorem leftDeriv_twistedMetricInv (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (dInv : Matrix (Fin nG) (Fin nG) ℝ) (μ α β : Fin nG) (a : G) :
    leftDeriv e μ (fun b ↦ twistedMetricInv e dInv b α β) a =
      ∑ φ, (structConst e α φ μ * twistedMetricInv e dInv a φ β +
        structConst e β φ μ * twistedMetricInv e dInv a α φ) := by
  have hfun : (fun b ↦ twistedMetricInv e dInv b α β) =
      fun b ↦ ∑ α', ∑ β', dInv α' β' * (adMatrixInv e b α α' * adMatrixInv e b β β') :=
    funext fun b ↦ (twistedMetricInv_apply e dInv b α β).trans <|
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun]
  have hm : ∀ i j, MDifferentiableAt I_G 𝓘(ℝ) (fun b ↦ adMatrixInv e b i j) a := fun i j ↦
    (contMDiff_adMatrixInv_entry e i j).mdifferentiable (by simp) a
  have houter : ∀ α', MDifferentiableAt I_G 𝓘(ℝ)
      (fun b ↦ ∑ β', dInv α' β' * (adMatrixInv e b α α' * adMatrixInv e b β β')) a := fun α' ↦
    (ContMDiff.sum fun β' _ ↦ contMDiff_const.mul
      ((contMDiff_adMatrixInv_entry e α α').mul
        (contMDiff_adMatrixInv_entry e β β'))).mdifferentiable (by simp) a
  rw [leftDeriv_sum Finset.univ e μ (fun α' _ ↦ houter α')]
  have hstep : ∀ α', leftDeriv e μ
      (fun b ↦ ∑ β', dInv α' β' * (adMatrixInv e b α α' * adMatrixInv e b β β')) a =
      ∑ β', dInv α' β' *
        ((∑ φ, structConst e α φ μ * adMatrixInv e a φ α') * adMatrixInv e a β β' +
          adMatrixInv e a α α' * (∑ φ, structConst e β φ μ * adMatrixInv e a φ β')) := by
    intro α'
    have hinner : ∀ β', MDifferentiableAt I_G 𝓘(ℝ)
        (fun b ↦ dInv α' β' * (adMatrixInv e b α α' * adMatrixInv e b β β')) a := fun β' ↦
      mdifferentiableAt_const.mul ((hm α α').mul (hm β β'))
    rw [leftDeriv_sum Finset.univ e μ (fun β' _ ↦ hinner β')]
    refine Finset.sum_congr rfl fun β' _ ↦ ?_
    have hmul : MDifferentiableAt I_G 𝓘(ℝ)
        (fun b ↦ adMatrixInv e b α α' * adMatrixInv e b β β') a := (hm α α').mul (hm β β')
    rw [leftDeriv_const_mul e μ (dInv α' β') hmul, leftDeriv_mul e μ (hm α α') (hm β β'),
      leftDeriv_adMatrixInv, leftDeriv_adMatrixInv]
  simp_rw [hstep, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1 <;>
  · rw [sum_comm3]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [twistedMetricInv_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Orbit Christoffel symbols $\check\Gamma^{\sigma}_{\mu\nu}$ -/

/-- Left-invariant Christoffel symbols $\check\Gamma^{\sigma}_{\mu\nu}(a)$ of the right-invariant
orbit metric $\tilde d$ in the frame $\{L_{\alpha}\}$. -/
def orbitGamma (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (d dInv : Matrix (Fin nG) (Fin nG) ℝ) (a : G) (σ μ ν : Fin nG) : ℝ :=
  (1 / 2 : ℝ) * ∑ γ, twistedMetricInv e dInv a σ γ *
    ∑ φ, (structConst e φ μ ν * twistedMetric e d a φ γ -
      structConst e φ γ ν * twistedMetric e d a μ φ -
      structConst e φ γ μ * twistedMetric e d a ν φ)

/-- Defining formula for `orbitGamma`. -/
theorem orbitGamma_def (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (d dInv : Matrix (Fin nG) (Fin nG) ℝ) (a : G) (σ μ ν : Fin nG) :
    orbitGamma e d dInv a σ μ ν =
      (1 / 2 : ℝ) * ∑ γ, twistedMetricInv e dInv a σ γ *
        ∑ φ, (structConst e φ μ ν * twistedMetric e d a φ γ -
          structConst e φ γ ν * twistedMetric e d a μ φ -
          structConst e φ γ μ * twistedMetric e d a ν φ) := by
  rw [orbitGamma]

/-- Evaluation of the orbit Christoffel symbols at the group identity $a = 1$. -/
theorem orbitGamma_one (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (d dInv : Matrix (Fin nG) (Fin nG) ℝ) (σ μ ν : Fin nG) :
    orbitGamma e d dInv 1 σ μ ν =
      (1 / 2 : ℝ) * ∑ γ, dInv σ γ *
        ∑ φ, (structConst e φ μ ν * d φ γ -
          structConst e φ γ ν * d μ φ -
          structConst e φ γ μ * d ν φ) := by
  simp [orbitGamma_def]

/-- Smoothness of `a ↦ orbitGamma e d dInv a σ μ ν`. -/
theorem contMDiff_orbitGamma (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (d dInv : Matrix (Fin nG) (Fin nG) ℝ) (σ μ ν : Fin nG) :
    ContMDiff I_G 𝓘(ℝ) ∞ (fun a : G ↦ orbitGamma e d dInv a σ μ ν) := by
  have hfun : (fun a : G ↦ orbitGamma e d dInv a σ μ ν) =
      fun a ↦ (1 / 2 : ℝ) * ∑ γ, twistedMetricInv e dInv a σ γ *
        ∑ φ, (structConst e φ μ ν * twistedMetric e d a φ γ -
          structConst e φ γ ν * twistedMetric e d a μ φ -
          structConst e φ γ μ * twistedMetric e d a ν φ) :=
    funext fun a ↦ orbitGamma_def e d dInv a σ μ ν
  rw [hfun]
  exact contMDiff_const.mul (ContMDiff.sum fun γ _ ↦
    (contMDiff_twistedMetricInv_entry e dInv σ γ).mul (ContMDiff.sum fun φ _ ↦
      ((contMDiff_const.mul (contMDiff_twistedMetric_entry e d φ γ)).sub
        (contMDiff_const.mul (contMDiff_twistedMetric_entry e d μ φ))).sub
        (contMDiff_const.mul (contMDiff_twistedMetric_entry e d ν φ))))

/-- Koszul formula derivation of `orbitGamma` for a symmetric matrix `d`:
$\check\Gamma^{\sigma}_{\mu\nu} = \frac{1}{2} \tilde d^{\sigma\gamma}
(L_{\mu}\tilde d_{\nu\gamma} + L_{\nu}\tilde d_{\mu\gamma} - L_{\gamma}\tilde d_{\mu\nu} -
c^{\varphi}_{\nu\gamma}\tilde d_{\mu\varphi} - c^{\varphi}_{\mu\gamma}\tilde d_{\nu\varphi} +
c^{\varphi}_{\mu\nu}\tilde d_{\varphi\gamma})$. -/
theorem orbitGamma_eq_koszul (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    {d : Matrix (Fin nG) (Fin nG) ℝ} (hd : d.IsSymm)
    (dInv : Matrix (Fin nG) (Fin nG) ℝ) (a : G) (σ μ ν : Fin nG) :
    orbitGamma e d dInv a σ μ ν =
      (1 / 2 : ℝ) * ∑ γ, twistedMetricInv e dInv a σ γ *
        (leftDeriv e μ (fun b ↦ twistedMetric e d b ν γ) a +
          leftDeriv e ν (fun b ↦ twistedMetric e d b μ γ) a -
          leftDeriv e γ (fun b ↦ twistedMetric e d b μ ν) a -
          ∑ φ, structConst e φ ν γ * twistedMetric e d a μ φ -
          ∑ φ, structConst e φ μ γ * twistedMetric e d a ν φ +
          ∑ φ, structConst e φ μ ν * twistedMetric e d a φ γ) := by
  rw [orbitGamma_def]; congr 1
  refine Finset.sum_congr rfl fun γ _ ↦ congr_arg _ ?_
  rw [leftDeriv_twistedMetric, leftDeriv_twistedMetric, leftDeriv_twistedMetric]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [(twistedMetric_symm e hd a).apply ν φ, structConst_antisymm e φ ν μ]; ring

private theorem sum_twistedMetricInv_structConst_left
    (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (d dInv : Matrix (Fin nG) (Fin nG) ℝ) (a : G) (σ μ ν : Fin nG) :
    ∑ γ, twistedMetricInv e dInv a σ γ *
      (∑ φ, structConst e φ μ ν * twistedMetric e d a φ γ) =
      ∑ σ', ∑ μ', ∑ ν', adMatrixInv e a σ σ' * adMatrix e a μ' μ * adMatrix e a ν' ν *
        ∑ γ', dInv σ' γ' * ∑ φ', structConst e φ' μ' ν' * d φ' γ' := by
  have hinner : ∀ γ, ∑ φ, structConst e φ μ ν * twistedMetric e d a φ γ =
      ∑ φ', ∑ γ', adMatrix e a γ' γ * d φ' γ' *
        (∑ φ, structConst e φ μ ν * adMatrix e a φ' φ) := fun γ ↦ by
    calc ∑ φ, structConst e φ μ ν * twistedMetric e d a φ γ
        = ∑ φ, ∑ φ', ∑ γ',
            adMatrix e a γ' γ * d φ' γ' * (structConst e φ μ ν * adMatrix e a φ' φ) := by
          refine Finset.sum_congr rfl fun φ _ ↦ ?_
          rw [twistedMetric_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun φ' _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun γ' _ ↦ by ring
      _ = _ := by
          rw [← sum_comm3]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
  simp_rw [hinner, ← sum_adMatrix_structConst e a]
  calc ∑ γ, twistedMetricInv e dInv a σ γ *
          ∑ φ', ∑ γ', adMatrix e a γ' γ * d φ' γ' *
            ∑ μ', ∑ ν', adMatrix e a μ' μ * adMatrix e a ν' ν * structConst e φ' μ' ν'
      = ∑ φ', ∑ γ', (∑ γ, twistedMetricInv e dInv a σ γ * adMatrix e a γ' γ) *
          (d φ' γ' * ∑ μ', ∑ ν', adMatrix e a μ' μ * adMatrix e a ν' ν *
            structConst e φ' μ' ν') := by
        have hmul : ∀ γ, twistedMetricInv e dInv a σ γ *
            ∑ φ', ∑ γ', adMatrix e a γ' γ * d φ' γ' *
              ∑ μ', ∑ ν', adMatrix e a μ' μ * adMatrix e a ν' ν * structConst e φ' μ' ν' =
            ∑ φ', ∑ γ', (twistedMetricInv e dInv a σ γ * adMatrix e a γ' γ) *
              (d φ' γ' * ∑ μ', ∑ ν', adMatrix e a μ' μ * adMatrix e a ν' ν *
                structConst e φ' μ' ν') := fun γ ↦ by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        simp_rw [hmul]; rw [← sum_comm3]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul]
    _ = ∑ φ', ∑ γ', ∑ σ', ∑ μ', ∑ ν',
          adMatrixInv e a σ σ' * adMatrix e a μ' μ * adMatrix e a ν' ν *
            (dInv σ' γ' * (structConst e φ' μ' ν' * d φ' γ')) := by
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [sum_twistedMetricInv_mul_adMatrix, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by
        rw [sum_comm3]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm, sum_comm3]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [sum_comm3]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]

private theorem sum_twistedMetricInv_structConst_right
    (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (d dInv : Matrix (Fin nG) (Fin nG) ℝ) (a : G) (σ μ ν : Fin nG) :
    ∑ γ, twistedMetricInv e dInv a σ γ *
      (∑ φ, structConst e φ γ ν * twistedMetric e d a μ φ) =
      ∑ σ', ∑ μ', ∑ ν', adMatrixInv e a σ σ' * adMatrix e a μ' μ * adMatrix e a ν' ν *
        ∑ γ', dInv σ' γ' * ∑ φ', structConst e φ' γ' ν' * d μ' φ' := by
  have hinner : ∀ γ, ∑ φ, structConst e φ γ ν * twistedMetric e d a μ φ =
      ∑ μ', ∑ φ', adMatrix e a μ' μ * d μ' φ' *
        (∑ φ, structConst e φ γ ν * adMatrix e a φ' φ) := fun γ ↦ by
    calc ∑ φ, structConst e φ γ ν * twistedMetric e d a μ φ
        = ∑ φ, ∑ μ', ∑ φ',
            adMatrix e a μ' μ * d μ' φ' * (structConst e φ γ ν * adMatrix e a φ' φ) := by
          refine Finset.sum_congr rfl fun φ _ ↦ ?_
          rw [twistedMetric_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun μ' _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun φ' _ ↦ by ring
      _ = _ := by
          rw [← sum_comm3]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
  simp_rw [hinner, ← sum_adMatrix_structConst e a]
  calc ∑ γ, twistedMetricInv e dInv a σ γ *
          ∑ μ', ∑ φ', adMatrix e a μ' μ * d μ' φ' *
            ∑ γ', ∑ ν', adMatrix e a γ' γ * adMatrix e a ν' ν * structConst e φ' γ' ν'
      = ∑ μ', ∑ φ', ∑ γ', ∑ ν',
          (∑ γ, twistedMetricInv e dInv a σ γ * adMatrix e a γ' γ) *
          (adMatrix e a μ' μ * adMatrix e a ν' ν * (structConst e φ' γ' ν' * d μ' φ')) := by
        simp_rw [Finset.mul_sum]; rw [← sum_comm5]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ μ', ∑ φ', ∑ γ', ∑ ν', ∑ σ',
          adMatrixInv e a σ σ' * adMatrix e a μ' μ * adMatrix e a ν' ν *
            (dInv σ' γ' * (structConst e φ' γ' ν' * d μ' φ')) := by
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [sum_twistedMetricInv_mul_adMatrix, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by
        rw [sum_comm5]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [sum_comm3]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]

/-- Adjoint conjugation identity for the orbit Christoffel symbols:
$\check\Gamma^{\sigma}_{\mu\nu}(a) = \sum_{\sigma',\mu',\nu'}
\bar\rho^{\sigma}_{\sigma'}(a) \rho^{\mu'}_{\mu}(a) \rho^{\nu'}_{\nu}(a)
\check\Gamma^{\sigma'}_{\mu'\nu'}(1)$. -/
theorem orbitGamma_eq_adjoint_conjugate (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (d dInv : Matrix (Fin nG) (Fin nG) ℝ) (a : G) (σ μ ν : Fin nG) :
    orbitGamma e d dInv a σ μ ν =
      ∑ σ', ∑ μ', ∑ ν', adMatrixInv e a σ σ' * adMatrix e a μ' μ * adMatrix e a ν' ν *
        orbitGamma e d dInv 1 σ' μ' ν' := by
  have hsplit : orbitGamma e d dInv a σ μ ν = (1 / 2 : ℝ) *
      (∑ γ, twistedMetricInv e dInv a σ γ *
          (∑ φ, structConst e φ μ ν * twistedMetric e d a φ γ) -
        ∑ γ, twistedMetricInv e dInv a σ γ *
          (∑ φ, structConst e φ γ ν * twistedMetric e d a μ φ) -
        ∑ γ, twistedMetricInv e dInv a σ γ *
          (∑ φ, structConst e φ γ μ * twistedMetric e d a ν φ)) := by
    rw [orbitGamma_def]; congr 1; simp only [Finset.sum_sub_distrib, mul_sub]
  rw [hsplit, sum_twistedMetricInv_structConst_left, sum_twistedMetricInv_structConst_right,
    sum_twistedMetricInv_structConst_right]
  have hswap :
      (∑ σ', ∑ ν', ∑ μ', adMatrixInv e a σ σ' * adMatrix e a ν' ν * adMatrix e a μ' μ *
        ∑ γ', dInv σ' γ' * ∑ φ', structConst e φ' γ' μ' * d ν' φ') =
      ∑ σ', ∑ μ', ∑ ν', adMatrixInv e a σ σ' * adMatrix e a μ' μ * adMatrix e a ν' ν *
        ∑ γ', dInv σ' γ' * ∑ φ', structConst e φ' γ' μ' * d ν' φ' :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hswap]; simp only [← Finset.sum_sub_distrib]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ' _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ' _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν' _ ↦ ?_
  rw [orbitGamma_one]; simp only [Finset.sum_sub_distrib, mul_sub]; ring

/-- Trace vanishing of the orbit Christoffel symbols:
$\sum_{\mu} \check\Gamma^{\mu}_{\mu\beta}(a) = 0$ for any symmetric metric `d` with symmetric
inverse `dInv` satisfying `dInv * d = 1`. -/
theorem sum_orbitGamma_diag_eq_zero (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    {d dInv : Matrix (Fin nG) (Fin nG) ℝ} (hd : d.IsSymm) (hdInv : dInv.IsSymm)
    (hinv : dInv * d = 1) (a : G) (β : Fin nG) :
    ∑ μ, orbitGamma e d dInv a μ μ β = 0 := by
  have hsplit : ∑ μ, orbitGamma e d dInv a μ μ β = (1 / 2 : ℝ) *
      ((∑ μ, ∑ γ, ∑ φ, twistedMetricInv e dInv a μ γ *
          (structConst e φ μ β * twistedMetric e d a φ γ)) -
        (∑ μ, ∑ γ, ∑ φ, twistedMetricInv e dInv a μ γ *
          (structConst e φ γ β * twistedMetric e d a μ φ)) -
        (∑ μ, ∑ γ, ∑ φ, twistedMetricInv e dInv a μ γ *
          (structConst e φ γ μ * twistedMetric e d a β φ))) := by
    simp_rw [orbitGamma_def]; rw [← Finset.mul_sum]; congr 1
    simp only [Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
  rw [hsplit]
  have ht1 : ∑ μ, ∑ γ, ∑ φ, twistedMetricInv e dInv a μ γ *
      (structConst e φ μ β * twistedMetric e d a φ γ) = ∑ μ, structConst e μ μ β := by
    refine Finset.sum_congr rfl fun μ _ ↦ ?_; rw [Finset.sum_comm]
    calc ∑ φ, ∑ γ, twistedMetricInv e dInv a μ γ *
            (structConst e φ μ β * twistedMetric e d a φ γ)
        = ∑ φ, (∑ γ, twistedMetricInv e dInv a μ γ * twistedMetric e d a γ φ) *
            structConst e φ μ β := by
          refine Finset.sum_congr rfl fun φ _ ↦ ?_; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun γ _ ↦ by rw [(twistedMetric_symm e hd a).apply γ φ]; ring
      _ = structConst e μ μ β := by
          simp only [sum_twistedMetricInv_mul_twistedMetric e hinv, sum_ite_mul_left]
  have ht2 : ∑ μ, ∑ γ, ∑ φ, twistedMetricInv e dInv a μ γ *
      (structConst e φ γ β * twistedMetric e d a μ φ) = ∑ γ, structConst e γ γ β := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ ↦ ?_; rw [Finset.sum_comm]
    calc ∑ φ, ∑ μ, twistedMetricInv e dInv a μ γ *
            (structConst e φ γ β * twistedMetric e d a μ φ)
        = ∑ φ, (∑ μ, twistedMetricInv e dInv a γ μ * twistedMetric e d a μ φ) *
            structConst e φ γ β := by
          refine Finset.sum_congr rfl fun φ _ ↦ ?_; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun μ _ ↦ by
            rw [(twistedMetricInv_symm e hdInv a).apply μ γ]; ring
      _ = structConst e γ γ β := by
          simp only [sum_twistedMetricInv_mul_twistedMetric e hinv, sum_ite_mul_left]
  have ht3 : ∑ μ, ∑ γ, ∑ φ, twistedMetricInv e dInv a μ γ *
      (structConst e φ γ μ * twistedMetric e d a β φ) = 0 := by
    have hneg : ∑ μ, ∑ γ, ∑ φ, twistedMetricInv e dInv a μ γ *
        (structConst e φ γ μ * twistedMetric e d a β φ) =
        -(∑ μ, ∑ γ, ∑ φ, twistedMetricInv e dInv a μ γ *
          (structConst e φ γ μ * twistedMetric e d a β φ)) := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun μ _ ↦
        Finset.sum_congr rfl fun φ _ ↦ ?_
      rw [(twistedMetricInv_symm e hdInv a).apply γ μ, structConst_antisymm e φ μ γ]; ring
    linarith
  rw [ht1, ht2, ht3]; ring

/-- Divergence of the orbit Christoffel symbols for a unimodular Lie group:
$\sum_{\mu} L_{\mu} \check\Gamma^{\mu}_{\alpha\beta}(a) =
\sum_{\mu,\gamma} c^{\gamma}_{\mu\alpha} \check\Gamma^{\mu}_{\gamma\beta}(a) +
\sum_{\mu,\gamma} c^{\gamma}_{\mu\beta} \check\Gamma^{\mu}_{\alpha\gamma}(a)$. -/
theorem sum_leftDeriv_orbitGamma
    (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    (d dInv : Matrix (Fin nG) (Fin nG) ℝ) (a : G) (α β : Fin nG) :
    ∑ μ, leftDeriv e μ (fun b ↦ orbitGamma e d dInv b μ α β) a =
      ∑ μ, ∑ γ, structConst e γ μ α * orbitGamma e d dInv a μ γ β +
      ∑ μ, ∑ γ, structConst e γ μ β * orbitGamma e d dInv a μ α γ := by
  have hterm : ∀ μ, leftDeriv e μ (fun b ↦ orbitGamma e d dInv b μ α β) a =
      ∑ σ', ∑ α', ∑ β', orbitGamma e d dInv 1 σ' α' β' *
        (leftDeriv e μ (fun b ↦ adMatrixInv e b μ σ') a *
            adMatrix e a α' α * adMatrix e a β' β +
          adMatrixInv e a μ σ' *
            leftDeriv e μ (fun b ↦ adMatrix e b α' α) a * adMatrix e a β' β +
          adMatrixInv e a μ σ' * adMatrix e a α' α *
            leftDeriv e μ (fun b ↦ adMatrix e b β' β) a) := by
    intro μ
    have hfun : (fun b ↦ orbitGamma e d dInv b μ α β) =
        fun b ↦ ∑ σ', ∑ α', ∑ β', orbitGamma e d dInv 1 σ' α' β' *
          ((adMatrixInv e b μ σ' * adMatrix e b α' α) * adMatrix e b β' β) :=
      funext fun b ↦ (orbitGamma_eq_adjoint_conjugate e d dInv b μ α β).trans <|
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfun]
    have hd_all : ∀ σ' α' β', ContMDiff I_G 𝓘(ℝ) ∞
        (fun b ↦ orbitGamma e d dInv 1 σ' α' β' *
          ((adMatrixInv e b μ σ' * adMatrix e b α' α) * adMatrix e b β' β)) := fun σ' α' β' ↦
      contMDiff_const.mul
        (((contMDiff_adMatrixInv_entry e μ σ').mul (contMDiff_adMatrix_entry e α' α)).mul
          (contMDiff_adMatrix_entry e β' β))
    rw [leftDeriv_sum Finset.univ e μ (fun σ' _ ↦
      (ContMDiff.sum fun α' _ ↦ ContMDiff.sum fun β' _ ↦ hd_all σ' α' β').mdifferentiable
        (by simp) a)]
    refine Finset.sum_congr rfl fun σ' _ ↦ ?_
    rw [leftDeriv_sum Finset.univ e μ (fun α' _ ↦
      (ContMDiff.sum fun β' _ ↦ hd_all σ' α' β').mdifferentiable (by simp) a)]
    refine Finset.sum_congr rfl fun α' _ ↦ ?_
    rw [leftDeriv_sum Finset.univ e μ (fun β' _ ↦ (hd_all σ' α' β').mdifferentiable (by simp) a)]
    refine Finset.sum_congr rfl fun β' _ ↦ ?_
    have hm1 := (contMDiff_adMatrixInv_entry e μ σ').mdifferentiable (by simp) a
    have hm2 := (contMDiff_adMatrix_entry e α' α).mdifferentiable (by simp) a
    have hm3 := (contMDiff_adMatrix_entry e β' β).mdifferentiable (by simp) a
    have hm12 : MDifferentiableAt I_G 𝓘(ℝ)
        (fun b ↦ adMatrixInv e b μ σ' * adMatrix e b α' α) a := hm1.mul hm2
    have hm123 : MDifferentiableAt I_G 𝓘(ℝ)
        (fun b ↦ (adMatrixInv e b μ σ' * adMatrix e b α' α) * adMatrix e b β' β) a :=
      hm12.mul hm3
    rw [leftDeriv_const_mul e μ _ hm123, leftDeriv_mul e μ hm12 hm3, leftDeriv_mul e μ hm1 hm2]
    ring
  simp_rw [hterm, mul_add, Finset.sum_add_distrib]
  have hzero : ∑ μ, ∑ σ', ∑ α', ∑ β', orbitGamma e d dInv 1 σ' α' β' *
      (leftDeriv e μ (fun b ↦ adMatrixInv e b μ σ') a *
        adMatrix e a α' α * adMatrix e a β' β) = 0 := by
    rw [← sum_comm4]
    refine Finset.sum_eq_zero fun σ' _ ↦ Finset.sum_eq_zero fun α' _ ↦
      Finset.sum_eq_zero fun β' _ ↦ ?_
    calc ∑ μ, orbitGamma e d dInv 1 σ' α' β' *
            (leftDeriv e μ (fun b ↦ adMatrixInv e b μ σ') a *
              adMatrix e a α' α * adMatrix e a β' β)
        = (∑ μ, leftDeriv e μ (fun b ↦ adMatrixInv e b μ σ') a) *
            (orbitGamma e d dInv 1 σ' α' β' * adMatrix e a α' α * adMatrix e a β' β) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [sum_leftDeriv_adMatrixInv_eq_zero, zero_mul]
  rw [hzero, zero_add]
  congr 1
  · refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp_rw [leftDeriv_adMatrix, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm4]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [orbitGamma_eq_adjoint_conjugate, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp_rw [leftDeriv_adMatrix, Finset.mul_sum]
    rw [sum_comm4]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [orbitGamma_eq_adjoint_conjugate, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Orbit Ricci tensor $R_{\alpha\beta}$ and scalar curvature $R_{\mathcal G}$ -/

/-- Components $R_{\alpha\beta}(a)$ of the Ricci curvature tensor of the orbit Lie group `G`
in the left-invariant frame $\{L_{\alpha}\}$. -/
def orbitRicci (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (d dInv : Matrix (Fin nG) (Fin nG) ℝ) (a : G) (α β : Fin nG) : ℝ :=
  leftDeriv e α (fun b ↦ ∑ μ, orbitGamma e d dInv b μ μ β) a -
  ∑ μ, leftDeriv e μ (fun b ↦ orbitGamma e d dInv b μ α β) a +
  ∑ μ, ∑ ν, orbitGamma e d dInv a μ ν β * orbitGamma e d dInv a ν α μ -
  ∑ μ, orbitGamma e d dInv a μ α β * (∑ ν, orbitGamma e d dInv a ν ν μ) -
  ∑ μ, ∑ ν, structConst e μ α ν * orbitGamma e d dInv a ν μ β

/-- Defining formula for `orbitRicci`. -/
theorem orbitRicci_def (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (d dInv : Matrix (Fin nG) (Fin nG) ℝ) (a : G) (α β : Fin nG) :
    orbitRicci e d dInv a α β =
      leftDeriv e α (fun b ↦ ∑ μ, orbitGamma e d dInv b μ μ β) a -
      ∑ μ, leftDeriv e μ (fun b ↦ orbitGamma e d dInv b μ α β) a +
      ∑ μ, ∑ ν, orbitGamma e d dInv a μ ν β * orbitGamma e d dInv a ν α μ -
      ∑ μ, orbitGamma e d dInv a μ α β * (∑ ν, orbitGamma e d dInv a ν ν μ) -
      ∑ μ, ∑ ν, structConst e μ α ν * orbitGamma e d dInv a ν μ β := by
  rw [orbitRicci]

/-- Reduced algebraic expression for the orbit Ricci tensor on a unimodular Lie group:
$R_{\alpha\beta}(a) = \sum_{\mu,\nu} \check\Gamma^{\mu}_{\nu\beta}(a)
\check\Gamma^{\nu}_{\alpha\mu}(a) - \sum_{\mu,\gamma} c^{\gamma}_{\mu\beta}
\check\Gamma^{\mu}_{\alpha\gamma}(a)$. -/
theorem orbitRicci_eq_reduced
    (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {d dInv : Matrix (Fin nG) (Fin nG) ℝ} (hd : d.IsSymm) (hdInv : dInv.IsSymm)
    (hinv : dInv * d = 1) (a : G) (α β : Fin nG) :
    orbitRicci e d dInv a α β =
      ∑ μ, ∑ ν, orbitGamma e d dInv a μ ν β * orbitGamma e d dInv a ν α μ -
      ∑ μ, ∑ γ, structConst e γ μ β * orbitGamma e d dInv a μ α γ := by
  rw [orbitRicci_def]
  have hdiag : (fun b ↦ ∑ μ, orbitGamma e d dInv b μ μ β) = fun _ ↦ 0 :=
    funext fun b ↦ sum_orbitGamma_diag_eq_zero e hd hdInv hinv b β
  have htr : ∑ μ, orbitGamma e d dInv a μ α β * (∑ ν, orbitGamma e d dInv a ν ν μ) = 0 :=
    Finset.sum_eq_zero fun μ _ ↦ by rw [sum_orbitGamma_diag_eq_zero e hd hdInv hinv a μ, mul_zero]
  have hcomm : ∑ μ, ∑ ν, structConst e μ α ν * orbitGamma e d dInv a ν μ β =
      -(∑ μ, ∑ γ, structConst e γ μ α * orbitGamma e d dInv a μ γ β) := by
    rw [Finset.sum_comm]; simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [structConst_antisymm e γ α μ]; ring
  rw [hdiag, leftDeriv_const, sum_leftDeriv_orbitGamma, htr, hcomm]; ring

private theorem sum_adMatrixInv_mul_orbitGamma
    (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (d dInv : Matrix (Fin nG) (Fin nG) ℝ) (a : G) (μ' ν α : Fin nG) :
    ∑ μ, adMatrixInv e a μ μ' * orbitGamma e d dInv a ν α μ =
      ∑ ν₂, ∑ α', adMatrixInv e a ν ν₂ * adMatrix e a α' α * orbitGamma e d dInv 1 ν₂ α' μ' := by
  calc ∑ μ, adMatrixInv e a μ μ' * orbitGamma e d dInv a ν α μ
      = ∑ ν₂, ∑ α', ∑ μ₂, (∑ μ, adMatrix e a μ₂ μ * adMatrixInv e a μ μ') *
          (adMatrixInv e a ν ν₂ * adMatrix e a α' α * orbitGamma e d dInv 1 ν₂ α' μ₂) := by
        simp_rw [orbitGamma_eq_adjoint_conjugate e d dInv a, Finset.mul_sum]; rw [← sum_comm4]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        simp only [sum_adMatrix_mul_adMatrixInv, sum_ite_mul_right]

/-- Adjoint transformation law of the orbit Ricci tensor:
$R_{\alpha\beta}(a) = \sum_{\alpha',\beta'}
\rho^{\alpha'}_{\alpha}(a) \rho^{\beta'}_{\beta}(a) R_{\alpha'\beta'}(1)$. -/
theorem orbitRicci_eq_adjoint_conjugate
    (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {d dInv : Matrix (Fin nG) (Fin nG) ℝ} (hd : d.IsSymm) (hdInv : dInv.IsSymm)
    (hinv : dInv * d = 1) (a : G) (α β : Fin nG) :
    orbitRicci e d dInv a α β =
      ∑ α', ∑ β', adMatrix e a α' α * adMatrix e a β' β * orbitRicci e d dInv 1 α' β' := by
  rw [orbitRicci_eq_reduced e hd hdInv hinv a,
    show (∑ α', ∑ β', adMatrix e a α' α * adMatrix e a β' β * orbitRicci e d dInv 1 α' β') =
      (∑ α', ∑ β', adMatrix e a α' α * adMatrix e a β' β *
        ∑ μ', ∑ ν', orbitGamma e d dInv 1 μ' ν' β' * orbitGamma e d dInv 1 ν' α' μ') -
      (∑ α', ∑ β', adMatrix e a α' α * adMatrix e a β' β *
        ∑ μ', ∑ γ', structConst e γ' μ' β' * orbitGamma e d dInv 1 μ' α' γ') by
      simp_rw [orbitRicci_eq_reduced e hd hdInv hinv 1, mul_sub, Finset.sum_sub_distrib]]
  congr 1
  · calc ∑ μ, ∑ ν, orbitGamma e d dInv a μ ν β * orbitGamma e d dInv a ν α μ
        = ∑ ν, ∑ μ', ∑ ν', ∑ β',
            adMatrix e a ν' ν * adMatrix e a β' β * orbitGamma e d dInv 1 μ' ν' β' *
            (∑ μ, adMatrixInv e a μ μ' * orbitGamma e d dInv a ν α μ) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
          simp_rw [orbitGamma_eq_adjoint_conjugate e d dInv a _ ν β, Finset.sum_mul]
          rw [← sum_comm4]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ μ', ∑ ν', ∑ β', ∑ α', ∑ ν₂, (∑ ν, adMatrix e a ν' ν * adMatrixInv e a ν ν₂) *
            (adMatrix e a α' α * adMatrix e a β' β *
              (orbitGamma e d dInv 1 μ' ν' β' * orbitGamma e d dInv 1 ν₂ α' μ')) := by
          simp_rw [sum_adMatrixInv_mul_orbitGamma, Finset.mul_sum]
          rw [← sum_comm4]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [sum_comm3]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ μ', ∑ ν', ∑ β', ∑ α',
            adMatrix e a α' α * adMatrix e a β' β *
              (orbitGamma e d dInv 1 μ' ν' β' * orbitGamma e d dInv 1 ν' α' μ') := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          simp only [sum_adMatrix_mul_adMatrixInv, sum_ite_mul_left]
      _ = _ := by
          rw [sum_comm4]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [sum_comm3]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
  · calc ∑ μ, ∑ γ, structConst e γ μ β * orbitGamma e d dInv a μ α γ
        = ∑ μ, ∑ μ', ∑ α', ∑ γ',
            adMatrixInv e a μ μ' * adMatrix e a α' α * orbitGamma e d dInv 1 μ' α' γ' *
            (∑ γ, structConst e γ μ β * adMatrix e a γ' γ) := by
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          have hmul : ∀ γ, structConst e γ μ β * orbitGamma e d dInv a μ α γ =
              ∑ μ', ∑ α', ∑ γ',
                adMatrixInv e a μ μ' * adMatrix e a α' α * orbitGamma e d dInv 1 μ' α' γ' *
                  (structConst e γ μ β * adMatrix e a γ' γ) := fun γ ↦ by
            rw [orbitGamma_eq_adjoint_conjugate, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          simp_rw [hmul]; rw [← sum_comm4]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
      _ = ∑ μ', ∑ α', ∑ γ', ∑ β', ∑ μ'', (∑ μ, adMatrix e a μ'' μ * adMatrixInv e a μ μ') *
            (adMatrix e a α' α * adMatrix e a β' β *
              (structConst e γ' μ'' β' * orbitGamma e d dInv 1 μ' α' γ')) := by
          simp_rw [← sum_adMatrix_structConst e a, Finset.mul_sum]; rw [← sum_comm4]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [sum_comm3]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ μ', ∑ α', ∑ γ', ∑ β',
            adMatrix e a α' α * adMatrix e a β' β *
              (structConst e γ' μ' β' * orbitGamma e d dInv 1 μ' α' γ') := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          simp only [sum_adMatrix_mul_adMatrixInv, sum_ite_mul_right]
      _ = _ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [sum_comm3]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]

/-- Scalar curvature $R_{\mathcal G}(a) = \sum_{\alpha,\beta}
\tilde d^{\alpha\beta}(a) R_{\alpha\beta}(a)$ of the group orbit. -/
def orbitScalarCurv (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (d dInv : Matrix (Fin nG) (Fin nG) ℝ) (a : G) : ℝ :=
  ∑ α, ∑ β, twistedMetricInv e dInv a α β * orbitRicci e d dInv a α β

/-- Defining formula for `orbitScalarCurv`. -/
theorem orbitScalarCurv_def (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (d dInv : Matrix (Fin nG) (Fin nG) ℝ) (a : G) :
    orbitScalarCurv e d dInv a =
      ∑ α, ∑ β, twistedMetricInv e dInv a α β * orbitRicci e d dInv a α β := by
  rw [orbitScalarCurv]

/-- Closed-form invariant expression for the scalar curvature of the group orbit:
$\frac{1}{2} d^{\mu\nu} c^{\sigma}_{\mu\alpha} c^{\alpha}_{\nu\sigma} +
\frac{1}{4} d_{\mu\sigma} d^{\alpha\beta} d^{\varepsilon\nu}
c^{\mu}_{\varepsilon\alpha} c^{\sigma}_{\nu\beta}$. -/
def orbitScalarCurvClosed (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (d dInv : Matrix (Fin nG) (Fin nG) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ μ, ∑ ν, ∑ σ, ∑ α,
    dInv μ ν * structConst e σ μ α * structConst e α ν σ +
  (1 / 4 : ℝ) * ∑ μ, ∑ σ, ∑ α, ∑ β, ∑ ε, ∑ ν,
    d μ σ * dInv α β * dInv ε ν * structConst e μ ε α * structConst e σ ν β

omit [FiniteDimensional ℝ E_G] [LieGroup I_G ∞ G] in
/-- Defining formula for `orbitScalarCurvClosed`. -/
theorem orbitScalarCurvClosed_def (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    (d dInv : Matrix (Fin nG) (Fin nG) ℝ) :
    orbitScalarCurvClosed e d dInv =
      (1 / 2 : ℝ) * ∑ μ, ∑ ν, ∑ σ, ∑ α,
        dInv μ ν * structConst e σ μ α * structConst e α ν σ +
      (1 / 4 : ℝ) * ∑ μ, ∑ σ, ∑ α, ∑ β, ∑ ε, ∑ ν,
        d μ σ * dInv α β * dInv ε ν * structConst e μ ε α * structConst e σ ν β := by
  rw [orbitScalarCurvClosed]

/-- Point-independence of the orbit scalar curvature: $R_{\mathcal G}(a) = R_{\mathcal G}(1)$. -/
theorem orbitScalarCurv_eq_one
    (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {d dInv : Matrix (Fin nG) (Fin nG) ℝ} (hd : d.IsSymm) (hdInv : dInv.IsSymm)
    (hinv : dInv * d = 1) (a : G) :
    orbitScalarCurv e d dInv a = orbitScalarCurv e d dInv 1 := by
  rw [orbitScalarCurv_def, orbitScalarCurv_def]
  calc ∑ α, ∑ β, twistedMetricInv e dInv a α β * orbitRicci e d dInv a α β
      = ∑ α', ∑ β',
          (∑ α, ∑ β, adMatrix e a α' α * twistedMetricInv e dInv a α β * adMatrix e a β' β) *
          orbitRicci e d dInv 1 α' β' := by
        simp_rw [orbitRicci_eq_adjoint_conjugate e hd hdInv hinv a, Finset.mul_sum]
        have hβ : ∀ α,
            ∑ β, ∑ α', ∑ β', twistedMetricInv e dInv a α β *
              (adMatrix e a α' α * adMatrix e a β' β * orbitRicci e d dInv 1 α' β') =
            ∑ α', ∑ β',
              (∑ β, adMatrix e a α' α * twistedMetricInv e dInv a α β * adMatrix e a β' β) *
              orbitRicci e d dInv 1 α' β' := fun α ↦ by
          rw [← sum_comm3]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        simp_rw [hβ]; rw [← sum_comm3]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul]
    _ = _ := by
        simp_rw [sum_adMatrix_mul_twistedMetricInv_mul_adMatrix, twistedMetricInv_one]

private theorem sum_dInv_mul_d {d dInv : Matrix (Fin nG) (Fin nG) ℝ}
    (hinv : dInv * d = 1) (α β : Fin nG) :
    ∑ γ, dInv α γ * d γ β = if α = β then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hinv α) β

private theorem orbitGamma_one_eq_sub
    (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    {d dInv : Matrix (Fin nG) (Fin nG) ℝ} (hd : d.IsSymm) (hinv : dInv * d = 1)
    (σ μ ν : Fin nG) :
    orbitGamma e d dInv 1 σ μ ν =
      (1 / 2 : ℝ) * (structConst e σ μ ν -
        (∑ γ, ∑ φ, dInv σ γ * structConst e φ γ ν * d μ φ) -
        (∑ γ, ∑ φ, dInv σ γ * structConst e φ γ μ * d ν φ)) := by
  rw [orbitGamma_one]; congr 1; simp only [Finset.sum_sub_distrib, mul_sub]
  have h1 : ∑ γ, dInv σ γ * ∑ φ, structConst e φ μ ν * d φ γ = structConst e σ μ ν := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    calc ∑ φ, ∑ γ, dInv σ γ * (structConst e φ μ ν * d φ γ)
        = ∑ φ, (∑ γ, dInv σ γ * d γ φ) * structConst e φ μ ν := by
          refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun γ _ ↦ by rw [hd.apply γ _]; ring
      _ = structConst e σ μ ν := by simp only [sum_dInv_mul_d hinv, sum_ite_mul_left]
  rw [h1]; congr 1
  · congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact closed-form orbit scalar curvature identity:
for a unimodular Lie group with symmetric orbit metric `d` and symmetric inverse `dInv`
satisfying `dInv * d = 1`, $R_{\mathcal G}(a)$ is independent of `a` and equals
$\frac{1}{2} d^{\mu\nu} c^{\sigma}_{\mu\alpha} c^{\alpha}_{\nu\sigma} +
\frac{1}{4} d_{\mu\sigma} d^{\alpha\beta} d^{\varepsilon\nu}
c^{\mu}_{\varepsilon\alpha} c^{\sigma}_{\nu\beta}$. -/
theorem orbitScalarCurv_eq_closed
    (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G))
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {d dInv : Matrix (Fin nG) (Fin nG) ℝ} (hd : d.IsSymm) (hdInv : dInv.IsSymm)
    (hinv : dInv * d = 1) (a : G) :
    orbitScalarCurv e d dInv a = orbitScalarCurvClosed e d dInv := by
  rw [orbitScalarCurv_eq_one e hd hdInv hinv a, orbitScalarCurv_def, orbitScalarCurvClosed_def]
  simp_rw [twistedMetricInv_one, orbitRicci_eq_reduced e hd hdInv hinv 1, mul_sub,
    Finset.sum_sub_distrib]
  let X : ℝ := ∑ μ, ∑ ν, ∑ σ, ∑ α, dInv μ ν * structConst e σ μ α * structConst e α ν σ
  let Y : ℝ := ∑ μ, ∑ σ, ∑ α, ∑ β, ∑ ε, ∑ ν,
    d μ σ * dInv α β * dInv ε ν * structConst e μ ε α * structConst e σ ν β
  let B : Fin nG → Fin nG → Fin nG → ℝ := fun σ p q ↦
    ∑ γ, ∑ φ, dInv σ γ * structConst e φ γ q * d p φ
  have hB : ∀ σ r q, ∑ p, dInv p r * B σ p q = ∑ γ, dInv σ γ * structConst e r γ q := by
    intro σ r q; simp only [B, Finset.mul_sum]; rw [← sum_comm3]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    calc ∑ φ, ∑ p, dInv p r * (dInv σ γ * structConst e φ γ q * d p φ)
        = ∑ φ, (∑ p, dInv r p * d p φ) * (dInv σ γ * structConst e φ γ q) := by
          refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ ↦ by rw [hdInv.apply r p]; ring
      _ = dInv σ γ * structConst e r γ q := by simp only [sum_dInv_mul_d hinv, sum_ite_mul_left]
  have hBβ : ∀ F : Fin nG → Fin nG → Fin nG → ℝ,
      ∑ α, ∑ β, ∑ μ, ∑ ν, dInv α β * B μ β ν * F α μ ν =
        ∑ α, ∑ μ, ∑ ν, ∑ γ, dInv μ γ * structConst e α γ ν * F α μ ν := fun F ↦ by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    calc ∑ β, ∑ μ, ∑ ν, dInv α β * B μ β ν * F α μ ν
        = ∑ μ, ∑ ν, F α μ ν * (∑ β, dInv β α * B μ β ν) := by
          rw [← sum_comm3]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun β _ ↦ by rw [hdInv.apply β α]; ring
      _ = _ := by
          conv_lhs => simp only [hB, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring
  have hI1 : ∑ α, ∑ β, ∑ μ, ∑ γ, dInv α β * structConst e γ μ β * structConst e μ α γ = -X := by
    rw [sum_neg4]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [structConst_antisymm e γ _ _]; ring
  have hI2 : ∑ α, ∑ β, ∑ μ, ∑ γ, dInv α β * structConst e γ μ β * B μ α γ = X := by
    calc ∑ α, ∑ β, ∑ μ, ∑ γ, dInv α β * structConst e γ μ β * B μ α γ
        = ∑ μ, ∑ β, ∑ γ, structConst e γ μ β * (∑ α, dInv α β * B μ α γ) := by
          conv_rhs => rw [Finset.sum_comm]
          rw [← sum_comm4]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ μ, ∑ β, ∑ γ, ∑ τ, dInv μ τ * structConst e γ μ β * structConst e β τ γ := by
          conv_lhs => simp only [hB, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = X := Finset.sum_congr rfl fun _ _ ↦ sum_comm3 _ |>.trans <|
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hI3 : ∑ α, ∑ β, ∑ μ, ∑ γ, dInv α β * structConst e γ μ β * B μ γ α = Y := by
    simp only [B, Y, Finset.mul_sum]
    rw [sum_comm4]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [sum_comm5]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [hdInv.apply β α]; ring
  have hP1 : ∑ α, ∑ β, dInv α β * ∑ μ, ∑ γ, structConst e γ μ β * orbitGamma e d dInv 1 μ α γ =
      -X - (1 / 2 : ℝ) * Y := by
    have hexp : ∀ α β, dInv α β * ∑ μ, ∑ γ, structConst e γ μ β * orbitGamma e d dInv 1 μ α γ =
        (1 / 2 : ℝ) * ((∑ μ, ∑ γ, dInv α β * structConst e γ μ β * structConst e μ α γ) -
          (∑ μ, ∑ γ, dInv α β * structConst e γ μ β * B μ α γ) -
          (∑ μ, ∑ γ, dInv α β * structConst e γ μ β * B μ γ α)) := fun α β ↦ by
      simp_rw [orbitGamma_one_eq_sub e hd hinv]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [B]; ring
    simp only [hexp, ← Finset.mul_sum, Finset.sum_sub_distrib]; rw [hI1, hI2, hI3]; ring
  have hJ11 : ∑ α, ∑ β, ∑ μ, ∑ ν, dInv α β * structConst e μ ν β * structConst e ν α μ = -X := by
    rw [← hI1]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hJ12 : ∑ α, ∑ β, ∑ μ, ∑ ν, dInv α β * structConst e μ ν β * B ν α μ = X := by
    rw [← hI2]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hJ13 : ∑ α, ∑ β, ∑ μ, ∑ ν, dInv α β * structConst e μ ν β * B ν μ α = Y := by
    rw [← hI3]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hJ21 : ∑ α, ∑ β, ∑ μ, ∑ ν, dInv α β * B μ ν β * structConst e ν α μ = -Y := by
    rw [← hI3, Finset.sum_comm, sum_neg4]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦
      Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [hdInv.apply β α, structConst_antisymm e ν α μ]; ring
  have hJ22 : ∑ α, ∑ β, ∑ μ, ∑ ν, dInv α β * B μ ν β * B ν α μ = -X := by
    calc ∑ α, ∑ β, ∑ μ, ∑ ν, dInv α β * B μ ν β * B ν α μ
        = ∑ β, ∑ μ, ∑ ν, B μ ν β * (∑ α, dInv α β * B ν α μ) := by
          rw [← sum_comm4]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ β, ∑ μ, ∑ τ, structConst e β τ μ * (∑ ν, dInv ν τ * B μ ν β) := by
          conv_lhs => simp only [hB, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ β, ∑ μ, ∑ τ, ∑ γ, dInv μ γ * structConst e τ γ β * structConst e β τ μ := by
          conv_lhs => simp only [hB, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = -X := by
          rw [sum_neg4, sum_comm4]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun τ _ ↦
            Finset.sum_congr rfl fun β _ ↦ ?_
          rw [hdInv.apply γ μ, structConst_antisymm e β τ μ]; ring
  have hJ23 : ∑ α, ∑ β, ∑ μ, ∑ ν, dInv α β * B μ ν β * B ν μ α = X := by
    calc ∑ α, ∑ β, ∑ μ, ∑ ν, dInv α β * B μ ν β * B ν μ α
        = ∑ α, ∑ β, ∑ μ, ∑ τ, ∑ ψ,
            dInv α β * structConst e ψ τ α * d μ ψ * (∑ ν, dInv ν τ * B μ ν β) := by
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
            Finset.sum_congr rfl fun μ _ ↦ ?_
          have hBdef : ∀ ν, dInv α β * B μ ν β * B ν μ α =
              ∑ τ, ∑ ψ, dInv α β * structConst e ψ τ α * d μ ψ * (dInv ν τ * B μ ν β) := fun ν ↦ by
            conv_lhs => rhs; rw [show B ν μ α = ∑ τ, ∑ ψ, dInv ν τ * structConst e ψ τ α * d μ ψ
              from rfl]
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          simp_rw [hBdef]; rw [← sum_comm3]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
      _ = ∑ α, ∑ β, ∑ τ, ∑ γ, ∑ ψ, (∑ μ, dInv γ μ * d μ ψ) *
            (dInv α β * structConst e ψ τ α * structConst e τ γ β) := by
          conv_lhs => simp only [hB, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [sum_comm3]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun μ _ ↦ by rw [hdInv.apply γ μ]; ring
      _ = ∑ α, ∑ β, ∑ τ, ∑ γ, dInv α β * structConst e γ τ α * structConst e τ γ β := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          simp only [sum_dInv_mul_d hinv, sum_ite_mul_left]
      _ = X := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ ↦
            Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [structConst_antisymm e γ τ _, structConst_antisymm e τ γ _]; ring
  have hJ31 : ∑ α, ∑ β, ∑ μ, ∑ ν, dInv α β * B μ β ν * structConst e ν α μ = -X := by
    rw [hBβ, sum_neg4, sum_comm4]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ ↦
      Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [hdInv.apply γ μ, structConst_antisymm e ν α μ]; ring
  have hJ32 : ∑ α, ∑ β, ∑ μ, ∑ ν, dInv α β * B μ β ν * B ν α μ = -Y := by
    rw [hBβ, ← hI3, sum_neg4, Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [sum_comm3]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ν _ ↦
      Finset.sum_congr rfl fun α _ ↦ ?_
    rw [structConst_antisymm e α γ ν]; ring
  have hJ33 : ∑ α, ∑ β, ∑ μ, ∑ ν, dInv α β * B μ β ν * B ν μ α = -X := by
    rw [hBβ]
    calc ∑ α, ∑ μ, ∑ ν, ∑ γ, dInv μ γ * structConst e α γ ν * B ν μ α
        = ∑ α, ∑ ν, ∑ γ, structConst e α γ ν * (∑ μ, dInv μ γ * B ν μ α) := by
          refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← sum_comm3]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ α, ∑ ν, ∑ γ, ∑ τ, dInv ν τ * structConst e α γ ν * structConst e γ τ α := by
          conv_lhs => simp only [hB, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = -X := by
          rw [sum_neg4, Finset.sum_comm]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [sum_comm3]; refine Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [structConst_antisymm e α γ ν]; ring
  have hP2 : ∑ α, ∑ β, dInv α β *
      ∑ μ, ∑ ν, orbitGamma e d dInv 1 μ ν β * orbitGamma e d dInv 1 ν α μ =
      -(1 / 2 : ℝ) * X - (1 / 4 : ℝ) * Y := by
    have hexp : ∀ α β, dInv α β *
        ∑ μ, ∑ ν, orbitGamma e d dInv 1 μ ν β * orbitGamma e d dInv 1 ν α μ =
        (1 / 4 : ℝ) *
          ((∑ μ, ∑ ν, dInv α β * structConst e μ ν β * structConst e ν α μ) -
           (∑ μ, ∑ ν, dInv α β * structConst e μ ν β * B ν α μ) -
           (∑ μ, ∑ ν, dInv α β * structConst e μ ν β * B ν μ α) -
           (∑ μ, ∑ ν, dInv α β * B μ ν β * structConst e ν α μ) +
           (∑ μ, ∑ ν, dInv α β * B μ ν β * B ν α μ) +
           (∑ μ, ∑ ν, dInv α β * B μ ν β * B ν μ α) -
           (∑ μ, ∑ ν, dInv α β * B μ β ν * structConst e ν α μ) +
           (∑ μ, ∑ ν, dInv α β * B μ β ν * B ν α μ) +
           (∑ μ, ∑ ν, dInv α β * B μ β ν * B ν μ α)) := fun α β ↦ by
      simp_rw [orbitGamma_one_eq_sub e hd hinv]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [B]; ring
    simp only [hexp, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hJ11, hJ12, hJ13, hJ21, hJ22, hJ23, hJ31, hJ32, hJ33]; ring
  rw [hP1, hP2]
  change -(1 / 2 : ℝ) * X - (1 / 4 : ℝ) * Y - (-X - (1 / 2 : ℝ) * Y) =
    (1 / 2 : ℝ) * X + (1 / 4 : ℝ) * Y
  ring

end Papers.arxiv_2302_06095

end
