module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Yuan, Amar Shah, Channing Bentz,
   Maria Cameron, "Optimal control for sampling the transition path process and estimating
   rates", arXiv:2305.17112v1, https://arxiv.org/abs/2305.17112v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2305_17112.Defs

import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Maps.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Overdamped Langevin, Variational Principle, and 10D Rugged Mueller (`arXiv:2305.17112v1`)

Formalization of overdamped Langevin dynamics in collective variables (Corollary 3.1.1), the
Dirichlet energy variational principle and Zhang–Hartmann–Schütte rate overestimation bound, the
10D rugged Mueller committor lift (Section 6.2), and the reversible finite element weak
formulation (Appendix F) from Yuan, Shah, Bentz, and Cameron (`arXiv:2305.17112v1`), under
standard Lean axioms.

## Main declarations

* Overdamped Langevin in collective variables: `gibbsDensity`, `overdampedCVDrift`,
  `itoGenerator_overdampedCV`, `stationaryCurrent_overdampedCV_eq_zero`,
  `adjointGenerator_overdampedCV_eq_zero`, `timeReversedDrift_overdampedCV_eq`,
  `timeReversedGenerator_overdampedCV_eq`, `overdampedCV_backwardCommittor`,
  `overdampedCV_optimalControl_unique`, `controlledDrift_overdampedCV_optimal`,
  `reactiveCurrent_overdampedCV`.
* Variational principle and rate overestimation: `dirichletEnergy`,
  `transitionRate_overdampedCV_eq_dirichletEnergy`, `overdampedCV_green_identity`,
  `dirichletEnergy_orthog_of_committor`, `dirichletEnergy_split_of_orthog`,
  `dirichletEnergy_le_of_orthog`.
* Rugged Mueller lift and reversible FEM weak form: `muellerPotential`, `projFirst2`,
  `embedFirst2`, `ruggedMueller2D`, `ruggedMuellerPotential`, `itoGenerator_ruggedMueller_lift`,
  `ruggedMueller_committor_lift`, `reversible_fem_decomposition_weak_form`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_17112

open Filter InnerProductSpace MeasureTheory ProbabilityTheory TauCeti
open PaperLib.Analysis.PDE PaperLib.Geometry.MeasureTheory
open scoped ENNReal Gradient Matrix RealInnerProductSpace Topology

variable {d r : ℕ}

/-! ### Private coordinate, matrix, and calculus helpers -/

private lemma toEuclideanLin_apply_coord (A : Matrix (Fin d) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin r)) (i : Fin d) :
    A.toEuclideanLin v i = ∑ j : Fin r, A i j * v j := by
  change (A.mulVec v.ofLp) i = ∑ j : Fin r, A i j * v j
  simp [Matrix.mulVec, dotProduct]

private lemma inner_eq_sum (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫_ℝ = ∑ i : Fin d, u i * v i := by
  simp [PiLp.inner_apply, mul_comm]

private lemma gradient_apply_eq_partialDeriv (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gradient f x i = partialDeriv i f x := by
  rw [← spatialGrad_eq_gradient, spatialGrad_apply]

private lemma partialDeriv_exp_comp {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (i : Fin d) (hg : DifferentiableAt ℝ g x) :
    partialDeriv i (fun y ↦ Real.exp (g y)) x = Real.exp (g x) * partialDeriv i g x := by
  have hcomp : HasFDerivAt (fun y ↦ Real.exp (g y)) (Real.exp (g x) • fderiv ℝ g x) x :=
    (Real.hasDerivAt_exp (g x)).comp_hasFDerivAt x hg.hasFDerivAt
  rw [partialDeriv_apply, partialDeriv_apply, hcomp.fderiv, smul_apply, smul_eq_mul]

private lemma gradient_exp_comp {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ Real.exp (g y)) x = Real.exp (g x) • gradient g x := by
  ext i
  rw [PiLp.smul_apply, smul_eq_mul, gradient_apply_eq_partialDeriv,
    gradient_apply_eq_partialDeriv, partialDeriv_exp_comp i hg]

private lemma partialDeriv_coord (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun y : EuclideanSpace ℝ (Fin d) ↦ y j) x = if j = i then 1 else 0 := by
  have h := partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) j) i x
  change partialDeriv i (fun y : EuclideanSpace ℝ (Fin d) ↦ y j) x =
    (EuclideanSpace.single i (1 : ℝ)) j at h
  rw [h]
  change Pi.single (M := fun _ : Fin d ↦ ℝ) i (1 : ℝ) j = if j = i then 1 else 0
  exact Pi.single_apply i (1 : ℝ) j

private lemma gradient_const_sub (c : ℝ) (q : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y ↦ c - q y) x = -gradient q x := by
  ext i
  rw [PiLp.neg_apply, gradient_apply_eq_partialDeriv, gradient_apply_eq_partialDeriv,
    partialDeriv_apply, partialDeriv_apply, fderiv_const_sub, neg_apply]

private lemma inner_symm_toEuclideanLin {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = A)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪A.toEuclideanLin u, v⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_left]
  have hadj : A.toEuclideanLin.adjoint = Aᵀ.toEuclideanLin := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm
  rw [hadj, hA]

private lemma contDiffOn_euclideanSpace_iff {n : WithTop ℕ∞}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r)}
    {U : Set (EuclideanSpace ℝ (Fin d))} :
    ContDiffOn ℝ n u U ↔ ∀ i : Fin r, ContDiffOn ℝ n (fun y ↦ u y i) U :=
  ⟨fun hu i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hu, fun hu ↦ by
    have hcomp := (EuclideanSpace.equiv (Fin r) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr hu)
    exact hcomp.congr fun y _ ↦ rfl⟩

private lemma differentiableAt_euclideanSpace_of_coord
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin r)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ i : Fin r, DifferentiableAt ℝ (fun y ↦ u y i) x) :
    DifferentiableAt ℝ u x := by
  have hcomp := (EuclideanSpace.equiv (Fin r) ℝ).symm.differentiableAt.comp x
    (differentiableAt_pi.mpr hu)
  exact hcomp

private lemma contDiffOn_gradient {n m : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hf : ContDiffOn ℝ n f U) (hU : IsOpen U)
    (hm : m + 1 ≤ n) : ContDiffOn ℝ m (gradient f) U :=
  fun _ hx ↦ (((InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.contDiff).contDiffAt.comp _
      ((hf.contDiffAt (hU.mem_nhds hx)).fderiv_right hm)).contDiffWithinAt

private lemma contDiffOn_matrix_toEuclideanLin_apply {n : WithTop ℕ∞}
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))}
    (hM : ∀ i j, ContDiffOn ℝ n (fun y ↦ M y i j) U) (hu : ContDiffOn ℝ n u U) :
    ContDiffOn ℝ n (fun y ↦ (M y).toEuclideanLin (u y)) U := by
  rw [contDiffOn_euclideanSpace_iff]
  intro i
  exact (ContDiffOn.sum fun j _ ↦ (hM i j).mul
    (contDiffOn_euclideanSpace_iff.mp hu j)).congr fun y _ ↦
      toEuclideanLin_apply_coord (M y) (u y) i

private lemma colDivMatrix_smul {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x) :
    colDivMatrix (fun y ↦ φ y • A y) x =
      (A x)ᵀ.toEuclideanLin (gradient φ x) + φ x • colDivMatrix A x := by
  ext i
  rw [colDivMatrix_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    toEuclideanLin_apply_coord, colDivMatrix_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, gradient_apply_eq_partialDeriv]
  rw [partialDeriv_fun_mul j hφ (hA j i)]
  ring

private lemma spatialDiv_matrix_grad {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hsym : ∀ y, (M y)ᵀ = M y) (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x)
    (hf : ContDiffAt ℝ 2 f x) :
    spatialDiv (fun y ↦ (M y).toEuclideanLin (gradient f y)) x =
      ⟪divMatrix M x, gradient f x⟫_ℝ + (M x * coordHessianMatrix f x).trace := by
  have hgf : ∀ j, DifferentiableAt ℝ (fun y ↦ partialDeriv j f y) x := fun j ↦
    (hf.partialDeriv (m := 1) (by norm_num) j).differentiableAt one_ne_zero
  rw [spatialDiv_apply]
  have hrow : ∀ i : Fin d,
      partialDeriv i (fun y ↦ (M y).toEuclideanLin (gradient f y) i) x =
        (∑ j : Fin d, partialDeriv i (fun y ↦ M y i j) x * partialDeriv j f x) +
          ∑ j : Fin d, M x i j * partialDeriv i (partialDeriv j f) x := by
    intro i
    have hfn : (fun y ↦ (M y).toEuclideanLin (gradient f y) i) =
        fun y ↦ ∑ j : Fin d, M y i j * partialDeriv j f y := funext fun y ↦ by
      rw [toEuclideanLin_apply_coord]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [gradient_apply_eq_partialDeriv]
    rw [hfn, partialDeriv_sum Finset.univ i
      (f := fun j y ↦ M y i j * partialDeriv j f y) (fun j _ ↦ (hM i j).mul (hgf j)),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ partialDeriv_fun_mul i (hM i j) (hgf j)
  simp_rw [hrow, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm, inner_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [divMatrix_apply, gradient_apply_eq_partialDeriv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hEq : (fun y ↦ M y i j) = fun y ↦ M y j i :=
      funext fun y ↦ by rw [← Matrix.transpose_apply (M y) j i, hsym y]
    rw [hEq]
  · rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coordHessianMatrix_apply, partialDeriv_comm hf j i]

/-! ### Section 1: Overdamped Langevin Dynamics in Collective Variables -/

/-- Invariant Gibbs probability density `μ(x) = Z⁻¹ exp(-β F(x))` for overdamped Langevin
dynamics in collective variables. -/
def gibbsDensity (β : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (Z : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Z⁻¹ * Real.exp (-β * F x)

theorem gibbsDensity_def (β : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (Z : ℝ) :
    gibbsDensity β F Z = fun x ↦ Z⁻¹ * Real.exp (-β * F x) := by
  ext x; rw [gibbsDensity]

@[simp, grind =]
theorem gibbsDensity_apply (β : ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (Z : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gibbsDensity β F Z x = Z⁻¹ * Real.exp (-β * F x) := by
  rw [gibbsDensity]

/-- Drift field `-M(x) ∇F(x) + β⁻¹ div M(x)` of overdamped Langevin dynamics in collective
variables. -/
def overdampedCVDrift (β : ℝ)
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -(M x).toEuclideanLin (gradient F x) + β⁻¹ • divMatrix M x

theorem overdampedCVDrift_def (β : ℝ)
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    overdampedCVDrift β M F = fun x ↦
      -(M x).toEuclideanLin (gradient F x) + β⁻¹ • divMatrix M x := by
  ext x i; rw [overdampedCVDrift]

@[simp, grind =]
theorem overdampedCVDrift_apply (β : ℝ)
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    overdampedCVDrift β M F x =
      -(M x).toEuclideanLin (gradient F x) + β⁻¹ • divMatrix M x := by
  rw [overdampedCVDrift]

/-- Weighted Dirichlet energy functional for overdamped Langevin dynamics in collective
variables. -/
def dirichletEnergy (β Z : ℝ)
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F q : EuclideanSpace ℝ (Fin d) → ℝ)
    (ΩAB : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  β⁻¹ * Z⁻¹ * ∫ x in ΩAB,
    ⟪gradient q x, (M x).toEuclideanLin (gradient q x)⟫_ℝ * Real.exp (-β * F x)

theorem dirichletEnergy_def (β Z : ℝ)
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F q : EuclideanSpace ℝ (Fin d) → ℝ) :
    dirichletEnergy β Z M F q = fun ΩAB ↦
      β⁻¹ * Z⁻¹ * ∫ x in ΩAB,
        ⟪gradient q x, (M x).toEuclideanLin (gradient q x)⟫_ℝ * Real.exp (-β * F x) := by
  ext ΩAB; rw [dirichletEnergy]

@[simp, grind =]
theorem dirichletEnergy_apply (β Z : ℝ)
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F q : EuclideanSpace ℝ (Fin d) → ℝ)
    (ΩAB : Set (EuclideanSpace ℝ (Fin d))) :
    dirichletEnergy β Z M F q ΩAB =
      β⁻¹ * Z⁻¹ * ∫ x in ΩAB,
        ⟪gradient q x, (M x).toEuclideanLin (gradient q x)⟫_ℝ * Real.exp (-β * F x) := by
  rw [dirichletEnergy]

/-- Divergence form of the overdamped collective-variable generator:
`ℒ f(x) = β⁻¹ e^{β F(x)} ∇ · (e^{-β F} M ∇f)(x)`. -/
theorem itoGenerator_overdampedCV {β : ℝ} (hβ : β ≠ 0)
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {F f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hσ : diffTensor σ x = (2 * β⁻¹) • M x) (hsym : ∀ y, (M y)ᵀ = M y)
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x)
    (hF : DifferentiableAt ℝ F x) (hf : ContDiffAt ℝ 2 f x) :
    itoGenerator (overdampedCVDrift β M F) σ f x =
      β⁻¹ * Real.exp (β * F x) *
        spatialDiv (fun y ↦ Real.exp (-β * F y) • (M y).toEuclideanLin (gradient f y)) x := by
  have hgf : ∀ j, DifferentiableAt ℝ (fun y ↦ gradient f y j) x := fun j ↦ by
    simpa only [gradient_apply_eq_partialDeriv] using
      (hf.partialDeriv (m := 1) (by norm_num) j).differentiableAt one_ne_zero
  have hMf : DifferentiableAt ℝ (fun y ↦ (M y).toEuclideanLin (gradient f y)) x :=
    differentiableAt_euclideanSpace_of_coord fun i ↦ by
      have hfn : (fun y ↦ (M y).toEuclideanLin (gradient f y) i) =
          fun y ↦ ∑ j : Fin d, M y i j * gradient f y j :=
        funext fun y ↦ toEuclideanLin_apply_coord (M y) (gradient f y) i
      rw [hfn]; exact DifferentiableAt.fun_sum fun j _ ↦ (hM i j).mul (hgf j)
  rw [spatialDiv_smul (hF.const_mul (-β)).exp hMf, spatialGrad_eq_gradient,
    gradient_exp_comp (hF.const_mul (-β)),
    show (fun y ↦ -β * F y) = (-β) • F from funext fun _ ↦ rfl,
    TauCeti.gradient_const_smul, conj_trivial, smul_smul, real_inner_smul_left,
    inner_symm_toEuclideanLin (hsym x), spatialDiv_matrix_grad hsym hM hf,
    itoGenerator_apply, overdampedCVDrift_apply, inner_add_left, inner_neg_left,
    real_inner_smul_left, hσ, hessianMatrix_eq_coordHessianMatrix hf, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]
  have hexp : Real.exp (β * F x) * Real.exp (-β * F x) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hmul : β⁻¹ * Real.exp (β * F x) * Real.exp (-β * F x) = β⁻¹ := by
    rw [mul_assoc, hexp, mul_one]
  calc
    -⟪(M x).toEuclideanLin (gradient F x), gradient f x⟫_ℝ +
        β⁻¹ * ⟪divMatrix M x, gradient f x⟫_ℝ +
        1 / 2 * (2 * β⁻¹ * (M x * coordHessianMatrix f x).trace)
      = β⁻¹ * ((-β) * ⟪(M x).toEuclideanLin (gradient F x), gradient f x⟫_ℝ +
          (⟪divMatrix M x, gradient f x⟫_ℝ + (M x * coordHessianMatrix f x).trace)) := by
          field_simp [hβ]; ring
    _ = β⁻¹ * Real.exp (β * F x) *
          (Real.exp (-β * F x) * (-β) * ⟪(M x).toEuclideanLin (gradient F x), gradient f x⟫_ℝ +
            Real.exp (-β * F x) *
              (⟪divMatrix M x, gradient f x⟫_ℝ + (M x * coordHessianMatrix f x).trace)) := by
          calc
            β⁻¹ * ((-β) * ⟪(M x).toEuclideanLin (gradient F x), gradient f x⟫_ℝ +
                (⟪divMatrix M x, gradient f x⟫_ℝ + (M x * coordHessianMatrix f x).trace))
              = (β⁻¹ * Real.exp (β * F x) * Real.exp (-β * F x)) *
                  ((-β) * ⟪(M x).toEuclideanLin (gradient F x), gradient f x⟫_ℝ +
                    (⟪divMatrix M x, gradient f x⟫_ℝ + (M x * coordHessianMatrix f x).trace)) := by
                  rw [hmul]
            _ = β⁻¹ * Real.exp (β * F x) *
                  (Real.exp (-β * F x) * (-β) *
                    ⟪(M x).toEuclideanLin (gradient F x), gradient f x⟫_ℝ +
                    Real.exp (-β * F x) *
                      (⟪divMatrix M x, gradient f x⟫_ℝ +
                        (M x * coordHessianMatrix f x).trace)) := by ring

/-- The Gibbs density `μ(x) = Z⁻¹ e^{-β F(x)}` has identically vanishing stationary current for
overdamped Langevin dynamics in collective variables (detailed balance). -/
theorem stationaryCurrent_overdampedCV_eq_zero {β Z : ℝ} (hβ : β ≠ 0)
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hσ : ∀ y, diffTensor σ y = (2 * β⁻¹) • M y) (hsym : ∀ y, (M y)ᵀ = M y)
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x) (hF : DifferentiableAt ℝ F x) :
    stationaryCurrent (overdampedCVDrift β M F) σ (gibbsDensity β F Z) x = 0 := by
  have hμ_diff : DifferentiableAt ℝ (gibbsDensity β F Z) x := by
    rw [gibbsDensity_def]; exact (hF.const_mul (-β)).exp.const_mul Z⁻¹
  have hσ_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ diffTensor σ y i j) x := fun i j ↦ by
    have hfn : (fun y ↦ diffTensor σ y i j) = fun y ↦ (2 * β⁻¹) * M y i j :=
      funext fun y ↦ by rw [hσ y, Matrix.smul_apply, smul_eq_mul]
    rw [hfn]; exact (hM i j).const_mul _
  have hgradμ : gradient (gibbsDensity β F Z) x = (-β * gibbsDensity β F Z x) • gradient F x := by
    rw [gibbsDensity_apply, gibbsDensity_def, show (fun y ↦ Z⁻¹ * Real.exp (-β * F y)) =
      Z⁻¹ • (fun y ↦ Real.exp (-β * F y)) from rfl, TauCeti.gradient_const_smul, conj_trivial,
      gradient_exp_comp (hF.const_mul (-β)),
      show (fun y ↦ -β * F y) = (-β) • F from rfl, TauCeti.gradient_const_smul, conj_trivial,
      smul_smul, smul_smul]
    congr 1; ring
  have hcolM : colDivMatrix (fun y ↦ diffTensor σ y) x = (2 * β⁻¹) • divMatrix M x := by
    ext i
    rw [colDivMatrix_apply, PiLp.smul_apply, smul_eq_mul, divMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfn : (fun y ↦ diffTensor σ y j i) = fun y ↦ (2 * β⁻¹) • M y i j := funext fun y ↦ by
      simp only [hσ y, Matrix.smul_apply, smul_eq_mul]
      rw [← Matrix.transpose_apply (M y) i j, hsym y]
    rw [hfn, partialDeriv_const_smul j _ (hM i j), smul_eq_mul]
  have hlin : ((2 * β⁻¹) • M x).toEuclideanLin ((-β * gibbsDensity β F Z x) • gradient F x) =
      ((-β * gibbsDensity β F Z x) * (2 * β⁻¹)) • (M x).toEuclideanLin (gradient F x) := by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul]
  rw [stationaryCurrent_apply, colDivMatrix_smul hμ_diff hσ_diff, hgradμ, hcolM, hσ x,
    Matrix.transpose_smul, hsym x, hlin,
    overdampedCVDrift_apply, smul_add, smul_neg, smul_smul, smul_add, smul_smul, smul_smul,
    smul_smul]
  have hc1 : 1 / 2 * ((-β * gibbsDensity β F Z x) * (2 * β⁻¹)) = -gibbsDensity β F Z x := by
    field_simp [hβ]
  have hc2 : 1 / 2 * gibbsDensity β F Z x * (2 * β⁻¹) = gibbsDensity β F Z x * β⁻¹ := by
    field_simp [hβ]
  rw [hc1, hc2, neg_smul, sub_self]

/-- The Gibbs density solves the stationary Fokker–Planck equation `ℒ* μ = 0` for overdamped
Langevin dynamics in collective variables. -/
theorem adjointGenerator_overdampedCV_eq_zero {β Z : ℝ} (hβ : β ≠ 0)
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (x : EuclideanSpace ℝ (Fin d))
    (hσ : ∀ y, diffTensor σ y = (2 * β⁻¹) • M y) (hsym : ∀ y, (M y)ᵀ = M y)
    (hM : ∀ y i j, DifferentiableAt ℝ (fun z ↦ M z i j) y) (hF : Differentiable ℝ F) :
    adjointGenerator (overdampedCVDrift β M F) σ (gibbsDensity β F Z) x = 0 := by
  have hzero : stationaryCurrent (overdampedCVDrift β M F) σ (gibbsDensity β F Z) = fun _ ↦ 0 :=
    funext fun y ↦ stationaryCurrent_overdampedCV_eq_zero hβ hσ hsym (hM y) (hF y)
  rw [adjointGenerator_apply, hzero, spatialDiv_apply]
  simp [partialDeriv_const]

/-- Time-reversibility of the drift field for overdamped Langevin dynamics in collective
variables. -/
theorem timeReversedDrift_overdampedCV_eq {β Z : ℝ} (hβ : β ≠ 0) (hZ : Z ≠ 0)
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hσ : ∀ y, diffTensor σ y = (2 * β⁻¹) • M y) (hsym : ∀ y, (M y)ᵀ = M y)
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x) (hF : DifferentiableAt ℝ F x) :
    timeReversedDrift (overdampedCVDrift β M F) σ (gibbsDensity β F Z) x =
      overdampedCVDrift β M F x := by
  have hJ := stationaryCurrent_overdampedCV_eq_zero (Z := Z) hβ hσ hsym hM hF
  rw [stationaryCurrent_apply, sub_eq_zero] at hJ
  have hμ : gibbsDensity β F Z x ≠ 0 := by
    rw [gibbsDensity_apply]; exact mul_ne_zero (inv_ne_zero hZ) (Real.exp_ne_zero _)
  have hdiv : colDivMatrix (fun y ↦ gibbsDensity β F Z y • diffTensor σ y) x =
      (2 * gibbsDensity β F Z x) • overdampedCVDrift β M F x := by
    simpa [smul_smul, mul_assoc] using congrArg ((2 : ℝ) • ·) hJ.symm
  rw [timeReversedDrift_apply, hdiv, smul_smul,
    show (gibbsDensity β F Z x)⁻¹ * (2 * gibbsDensity β F Z x) = 2 by field_simp [hμ], two_smul]
  abel

/-- Time-reversibility of the generator `ℒ† f = ℒ f` for overdamped Langevin dynamics in
collective variables. -/
theorem timeReversedGenerator_overdampedCV_eq {β Z : ℝ} (hβ : β ≠ 0) (hZ : Z ≠ 0)
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {F f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hσ : ∀ y, diffTensor σ y = (2 * β⁻¹) • M y) (hsym : ∀ y, (M y)ᵀ = M y)
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x) (hF : DifferentiableAt ℝ F x) :
    timeReversedGenerator (overdampedCVDrift β M F) σ (gibbsDensity β F Z) f x =
      itoGenerator (overdampedCVDrift β M F) σ f x := by
  rw [timeReversedGenerator_def, itoGenerator_apply, itoGenerator_apply,
    timeReversedDrift_overdampedCV_eq hβ hZ hσ hsym hM hF]

/-- For time-reversible overdamped Langevin dynamics in collective variables, the backward
committor BVP for `q⁻ = 1 - q⁺` is equivalent to the forward committor BVP for `q⁺`. -/
theorem overdampedCV_backwardCommittor {β Z : ℝ} (hβ : β ≠ 0) (hZ : Z ≠ 0)
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {F q : EuclideanSpace ℝ (Fin d) → ℝ} {Ω A B : Set (EuclideanSpace ℝ (Fin d))}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : ∀ y, diffTensor σ y = (2 * β⁻¹) • M y) (hsym : ∀ y, (M y)ᵀ = M y)
    (hM : ∀ x ∈ transitionRegion Ω A B, ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x)
    (hF : ∀ x ∈ transitionRegion Ω A B, DifferentiableAt ℝ F x)
    (hq : ∀ x ∈ transitionRegion Ω A B, ContDiffAt ℝ 2 q x) :
    IsBackwardCommittorBVP (overdampedCVDrift β M F) σ (gibbsDensity β F Z) Ω A B n
        (fun x ↦ 1 - q x) ↔
      IsCommittorBVP (overdampedCVDrift β M F) σ Ω A B n q := by
  rw [isBackwardCommittorBVP_iff, isCommittorBVP_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · refine forall₂_congr fun x hx ↦ ?_
    rw [timeReversedGenerator_overdampedCV_eq hβ hZ hσ hsym (hM x hx) (hF x hx)]
    have hsub := itoGenerator_sub (overdampedCVDrift β M F) σ
      (contDiffAt_const (c := (1 : ℝ))) (hq x hx)
    rw [show (fun y ↦ 1 - q y) = (fun _ ↦ (1 : ℝ)) - q from rfl, hsub, itoGenerator_const,
      zero_sub, neg_eq_zero]
  · exact forall₂_congr fun _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · exact forall₂_congr fun _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · exact forall₂_congr fun x _ ↦ by rw [gradient_const_sub, inner_neg_right, neg_eq_zero]

/-- Uniqueness of the optimal controller for overdamped Langevin dynamics in collective variables
with positive definite diffusion matrix `M(x)`: `σᵀ v* = σᵀ ∇ log q⁺` implies `v* = ∇ log q⁺`. -/
theorem overdampedCV_optimalControl_unique {β : ℝ} (hβ : β ≠ 0)
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hσ : diffTensor σ x = (2 * β⁻¹) • M x) (hM : (M x).PosDef)
    (hctrl : (σ x)ᵀ.toEuclideanLin (v x) = (σ x)ᵀ.toEuclideanLin (optimalControl q x)) :
    v x = optimalControl q x := by
  have hdiff : (diffTensor σ x).toEuclideanLin (v x - optimalControl q x) = 0 := by
    rw [diffTensor_apply, diffTensor_toEuclideanLin_eq_zero_iff, map_sub, hctrl, sub_self]
  rw [hσ, map_smul, LinearMap.smul_apply] at hdiff
  have hMv : (M x).toEuclideanLin (v x - optimalControl q x) = 0 :=
    (smul_eq_zero.mp hdiff).resolve_left (mul_ne_zero two_ne_zero (inv_ne_zero hβ))
  rw [map_sub, sub_eq_zero] at hMv
  exact WithLp.ofLp_injective 2 (hM.mulVec_injective (congrArg WithLp.ofLp hMv))

/-- Explicit form of the optimally controlled drift for overdamped Langevin dynamics in collective
variables. -/
theorem controlledDrift_overdampedCV_optimal (β : ℝ)
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {F q : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hσ : diffTensor σ x = (2 * β⁻¹) • M x) :
    controlledDrift (overdampedCVDrift β M F) σ (optimalControl q) x =
      -(M x).toEuclideanLin (gradient F x - (2 * β⁻¹) • optimalControl q x) +
        β⁻¹ • divMatrix M x := by
  rw [controlledDrift_apply, overdampedCVDrift_apply, hσ, map_smul, LinearMap.smul_apply,
    map_sub, map_smul]
  abel

/-- Reactive current formula for time-reversible overdamped Langevin dynamics in collective
variables when `q⁻ = 1 - q⁺`. -/
theorem reactiveCurrent_overdampedCV {β Z : ℝ} (hβ : β ≠ 0)
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {F q : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hσ : ∀ y, diffTensor σ y = (2 * β⁻¹) • M y) (hsym : ∀ y, (M y)ᵀ = M y)
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x) (hF : DifferentiableAt ℝ F x) :
    reactiveCurrent (overdampedCVDrift β M F) σ (gibbsDensity β F Z) q (fun y ↦ 1 - q y) x =
      (β⁻¹ * Z⁻¹ * Real.exp (-β * F x)) • (M x).toEuclideanLin (gradient q x) := by
  rw [reactiveCurrent_apply, stationaryCurrent_overdampedCV_eq_zero hβ hσ hsym hM hF,
    smul_zero, zero_add, gibbsDensity_apply, hσ x, gradient_const_sub, smul_neg, sub_neg_eq_add,
    ← add_smul, sub_add_cancel, one_smul, map_smul, LinearMap.smul_apply, smul_smul]
  congr 1; ring

/-- The general transition rate integral reduces to `dirichletEnergy` for overdamped Langevin
dynamics in collective variables. -/
theorem transitionRate_overdampedCV_eq_dirichletEnergy (β Z : ℝ)
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {F q : EuclideanSpace ℝ (Fin d) → ℝ} {ΩAB : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet ΩAB) (hσ : ∀ x ∈ ΩAB, diffTensor σ x = (2 * β⁻¹) • M x) :
    (1 / 2 : ℝ) * ∫ x in ΩAB,
        gibbsDensity β F Z x * ⟪gradient q x, (diffTensor σ x).toEuclideanLin (gradient q x)⟫_ℝ =
      dirichletEnergy β Z M F q ΩAB := by
  rw [dirichletEnergy_apply, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
  rw [gibbsDensity_apply, hσ x hx, map_smul, LinearMap.smul_apply, real_inner_smul_right]
  ring

/-- Weighted Green's first identity for the overdamped collective-variable generator on a bounded
set of locally finite perimeter. -/
theorem overdampedCV_green_identity {β : ℝ} (hβ : β ≠ 0)
    {s U : Set (EuclideanSpace ℝ (Fin d))}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ s) (hs_bdd : Bornology.IsBounded s)
    (hU : IsOpen U) (hsub : closure s ⊆ U)
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {F q w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsym : ∀ y, (M y)ᵀ = M y) (hσ : ∀ x ∈ s, diffTensor σ x = (2 * β⁻¹) • M x)
    (hM : ∀ i j, ContDiffOn ℝ 1 (fun y ↦ M y i j) U)
    (hF : ContDiffOn ℝ 1 F U) (hq : ContDiffOn ℝ 2 q U) (hw : ContDiffOn ℝ 1 w U) :
    (∫ x in s, ⟪gradient q x, (M x).toEuclideanLin (gradient w x)⟫_ℝ * Real.exp (-β * F x)) +
      (∫ x in s, β * w x * Real.exp (-β * F x) *
        itoGenerator (overdampedCVDrift β M F) σ q x) =
      ∫ y in reducedBoundary volume ⊤ s,
        w y * Real.exp (-β * F y) *
          ⟪(M y).toEuclideanLin (gradient q y), outerNormal volume ⊤ s y⟫_ℝ ∂μHE[d - 1] := by
  have hgradq : ContDiffOn ℝ 1 (gradient q) U := contDiffOn_gradient hq hU (by norm_num)
  have hgradw : ContDiffOn ℝ 0 (gradient w) U := contDiffOn_gradient hw hU le_rfl
  have hexp : ContDiffOn ℝ 1 (fun y ↦ Real.exp (-β * F y)) U := (hF.const_smul (-β)).exp
  have hflux : ContDiffOn ℝ 1
      (fun y ↦ Real.exp (-β * F y) • (M y).toEuclideanLin (gradient q y)) U :=
    hexp.smul (contDiffOn_matrix_toEuclideanLin_apply hM hgradq)
  have hGG : ∫ x in s,
      spatialDiv (fun y ↦ w y • (Real.exp (-β * F y) • (M y).toEuclideanLin (gradient q y))) x =
      ∫ y in reducedBoundary volume ⊤ s,
        ⟪w y • (Real.exp (-β * F y) • (M y).toEuclideanLin (gradient q y)),
          outerNormal volume ⊤ s y⟫_ℝ ∂μHE[d - 1] :=
    integral_spatialDiv_eq_integral_inner_outerNormal hs hs_bdd hU hsub (hw.smul hflux)
  have hK : IsCompact (closure s) := hs_bdd.isCompact_closure
  have hsm : NullMeasurableSet s volume := by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
      hs.nullMeasurableSet_restrict
  have hint1 : IntegrableOn
      (fun x ↦ ⟪gradient q x, (M x).toEuclideanLin (gradient w x)⟫_ℝ * Real.exp (-β * F x))
      s volume :=
    (((hgradq.continuousOn.mono hsub).inner
      ((contDiffOn_matrix_toEuclideanLin_apply (fun i j ↦ (hM i j).of_le zero_le_one)
        hgradw).continuousOn.mono hsub)).mul
      (hexp.continuousOn.mono hsub)).integrableOn_compact hK |>.mono_set subset_closure
  have hdiv_cont : ContinuousOn
      (fun y ↦ spatialDiv (fun z ↦ Real.exp (-β * F z) • (M z).toEuclideanLin (gradient q z)) y)
      U :=
    ((ContDiffOn.sum fun i _ ↦
      (contDiffOn_euclideanSpace_iff.mp hflux i).partialDeriv (m := 0) hU le_rfl i).congr
      fun y _ ↦ spatialDiv_apply _ y).continuousOn
  have hEq2 : ∀ x ∈ s,
      β * w x * Real.exp (-β * F x) * itoGenerator (overdampedCVDrift β M F) σ q x =
        w x * spatialDiv
          (fun z ↦ Real.exp (-β * F z) • (M z).toEuclideanLin (gradient q z)) x := fun x hx ↦ by
    have hxU : x ∈ U := hsub (subset_closure hx)
    rw [itoGenerator_overdampedCV hβ (hσ x hx) hsym
      (fun i j ↦ ((hM i j).contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero)
      ((hF.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero)
      (hq.contDiffAt (hU.mem_nhds hxU))]
    set D := spatialDiv (fun z ↦ Real.exp (-β * F z) • (M z).toEuclideanLin (gradient q z)) x
    have hexp1 : Real.exp (-β * F x) * Real.exp (β * F x) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc
      β * w x * Real.exp (-β * F x) * (β⁻¹ * Real.exp (β * F x) * D)
        = (β * β⁻¹) * (Real.exp (-β * F x) * Real.exp (β * F x)) * (w x * D) := by ring
      _ = w x * D := by rw [mul_inv_cancel₀ hβ, hexp1, one_mul, one_mul]
  have hint2 : IntegrableOn
      (fun x ↦ β * w x * Real.exp (-β * F x) * itoGenerator (overdampedCVDrift β M F) σ q x)
      s volume :=
    (((hw.continuousOn.mono hsub).mul (hdiv_cont.mono hsub)).integrableOn_compact hK
      |>.mono_set subset_closure).congr_fun_ae ((ae_restrict_iff'₀ hsm).mpr
      (Filter.Eventually.of_forall fun x hx ↦ (hEq2 x hx).symm))
  have hpt :
      ∫ x in s, spatialDiv
        (fun y ↦ w y • (Real.exp (-β * F y) • (M y).toEuclideanLin (gradient q y))) x =
      ∫ x in s, (⟪gradient q x, (M x).toEuclideanLin (gradient w x)⟫_ℝ * Real.exp (-β * F x) +
        β * w x * Real.exp (-β * F x) * itoGenerator (overdampedCVDrift β M F) σ q x) := by
    refine setIntegral_congr_ae₀ hsm (Filter.Eventually.of_forall fun x hx ↦ ?_)
    have hxU : x ∈ U := hsub (subset_closure hx)
    rw [spatialDiv_smul ((hw.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero)
      ((hflux.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero),
      spatialGrad_eq_gradient, real_inner_smul_right, inner_symm_toEuclideanLin (hsym x),
      real_inner_comm, mul_comm (Real.exp (-β * F x)), hEq2 x hx]
  rw [← integral_add hint1 hint2, ← hpt, hGG]
  exact setIntegral_congr_fun measurableSet_reducedBoundary_measurability fun _ _ ↦ by
    rw [real_inner_smul_left, real_inner_smul_left, mul_assoc]

/-- Gauss–Green orthogonality: if `q` solves `ℒ q = 0` on `s` and `q̃ = q` on Dirichlet boundary
components while `M ∇q ⊥ ν` elsewhere on `∂* s`, the weighted Dirichlet cross-term vanishes. -/
theorem dirichletEnergy_orthog_of_committor {β : ℝ} (hβ : β ≠ 0)
    {s U : Set (EuclideanSpace ℝ (Fin d))}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ s) (hs_bdd : Bornology.IsBounded s)
    (hU : IsOpen U) (hsub : closure s ⊆ U)
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {F q qTilde : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsym : ∀ y, (M y)ᵀ = M y) (hσ : ∀ x ∈ s, diffTensor σ x = (2 * β⁻¹) • M x)
    (hM : ∀ i j, ContDiffOn ℝ 1 (fun y ↦ M y i j) U)
    (hF : ContDiffOn ℝ 1 F U) (hq : ContDiffOn ℝ 2 q U) (hqTilde : ContDiffOn ℝ 1 qTilde U)
    (hpde : ∀ x ∈ s, itoGenerator (overdampedCVDrift β M F) σ q x = 0)
    (hbdy : ∀ y ∈ reducedBoundary volume ⊤ s,
      qTilde y = q y ∨ ⟪(M y).toEuclideanLin (gradient q y), outerNormal volume ⊤ s y⟫_ℝ = 0) :
    ∫ x in s, ⟪gradient q x, (M x).toEuclideanLin (gradient qTilde x - gradient q x)⟫_ℝ *
      Real.exp (-β * F x) = 0 := by
  have hsm : NullMeasurableSet s volume := by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
      hs.nullMeasurableSet_restrict
  have hgreen := overdampedCV_green_identity hβ hs hs_bdd hU hsub hsym hσ hM hF hq
    (w := qTilde - q) (hqTilde.sub (hq.of_le (by norm_num)))
  have hgen0 :
      (∫ x in s, β * (qTilde - q) x * Real.exp (-β * F x) *
        itoGenerator (overdampedCVDrift β M F) σ q x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hpde x hx, mul_zero]
  have hbdy0 :
      (∫ y in reducedBoundary volume ⊤ s,
        (qTilde - q) y * Real.exp (-β * F y) *
          ⟪(M y).toEuclideanLin (gradient q y), outerNormal volume ⊤ s y⟫_ℝ ∂μHE[d - 1]) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
      rcases hbdy y hy with h | h <;> simp [Pi.sub_apply, h]
  rw [hgen0, add_zero, hbdy0] at hgreen
  refine (setIntegral_congr_ae₀ hsm (Filter.Eventually.of_forall fun x hx ↦ ?_)).trans hgreen
  have hxU : x ∈ U := hsub (subset_closure hx)
  rw [TauCeti.gradient_sub
    ((hqTilde.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero)
    (((hq.of_le (by norm_num)).contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero)]

/-- Zhang–Hartmann–Schütte Dirichlet energy splitting under weighted orthogonality. -/
theorem dirichletEnergy_split_of_orthog (β Z : ℝ)
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {F q qTilde : EuclideanSpace ℝ (Fin d) → ℝ} {ΩAB : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet ΩAB) (hsym : ∀ x ∈ ΩAB, (M x)ᵀ = M x)
    (hq : ∀ x ∈ ΩAB, DifferentiableAt ℝ q x) (hqTilde : ∀ x ∈ ΩAB, DifferentiableAt ℝ qTilde x)
    (hint_q : IntegrableOn
      (fun x ↦ ⟪gradient q x, (M x).toEuclideanLin (gradient q x)⟫_ℝ * Real.exp (-β * F x))
      ΩAB volume)
    (hint_err : IntegrableOn
      (fun x ↦ ⟪gradient (qTilde - q) x, (M x).toEuclideanLin (gradient (qTilde - q) x)⟫_ℝ *
        Real.exp (-β * F x)) ΩAB volume)
    (hint_cross : IntegrableOn
      (fun x ↦ ⟪gradient q x, (M x).toEuclideanLin (gradient qTilde x - gradient q x)⟫_ℝ *
        Real.exp (-β * F x)) ΩAB volume)
    (horth : ∫ x in ΩAB,
      ⟪gradient q x, (M x).toEuclideanLin (gradient qTilde x - gradient q x)⟫_ℝ *
        Real.exp (-β * F x) = 0) :
    dirichletEnergy β Z M F qTilde ΩAB =
      dirichletEnergy β Z M F q ΩAB + dirichletEnergy β Z M F (qTilde - q) ΩAB := by
  have hpt : ∀ x ∈ ΩAB,
      ⟪gradient qTilde x, (M x).toEuclideanLin (gradient qTilde x)⟫_ℝ * Real.exp (-β * F x) =
        (⟪gradient q x, (M x).toEuclideanLin (gradient q x)⟫_ℝ * Real.exp (-β * F x) +
          ⟪gradient (qTilde - q) x, (M x).toEuclideanLin (gradient (qTilde - q) x)⟫_ℝ *
            Real.exp (-β * F x)) +
          (2 : ℝ) * (⟪gradient q x, (M x).toEuclideanLin (gradient qTilde x - gradient q x)⟫_ℝ *
            Real.exp (-β * F x)) := fun x hx ↦ by
    have hsub := TauCeti.gradient_sub (hqTilde x hx) (hq x hx)
    have hdec : gradient qTilde x = gradient q x + gradient (qTilde - q) x := by rw [hsub]; abel
    have hcross : ⟪gradient q x, (M x).toEuclideanLin (gradient (qTilde - q) x)⟫_ℝ =
        ⟪gradient q x, (M x).toEuclideanLin (gradient qTilde x - gradient q x)⟫_ℝ := by rw [hsub]
    have hsymm_cross : ⟪gradient (qTilde - q) x, (M x).toEuclideanLin (gradient q x)⟫_ℝ =
        ⟪gradient q x, (M x).toEuclideanLin (gradient (qTilde - q) x)⟫_ℝ := by
      rw [inner_symm_toEuclideanLin (hsym x hx), real_inner_comm]
    conv_lhs => rw [hdec]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsymm_cross, hcross]
    ring
  rw [dirichletEnergy_apply, dirichletEnergy_apply, dirichletEnergy_apply, ← mul_add,
    setIntegral_congr_fun hΩ hpt]
  congr 1
  calc
    (∫ x in ΩAB,
        (⟪gradient q x, (M x).toEuclideanLin (gradient q x)⟫_ℝ * Real.exp (-β * F x) +
          ⟪gradient (qTilde - q) x, (M x).toEuclideanLin (gradient (qTilde - q) x)⟫_ℝ *
            Real.exp (-β * F x)) +
          (2 : ℝ) * (⟪gradient q x, (M x).toEuclideanLin (gradient qTilde x - gradient q x)⟫_ℝ *
            Real.exp (-β * F x)))
      = (∫ x in ΩAB,
          ⟪gradient q x, (M x).toEuclideanLin (gradient q x)⟫_ℝ * Real.exp (-β * F x) +
            ⟪gradient (qTilde - q) x, (M x).toEuclideanLin (gradient (qTilde - q) x)⟫_ℝ *
              Real.exp (-β * F x)) +
        ∫ x in ΩAB,
          (2 : ℝ) * (⟪gradient q x, (M x).toEuclideanLin (gradient qTilde x - gradient q x)⟫_ℝ *
            Real.exp (-β * F x)) :=
      integral_add (hint_q.add hint_err) (hint_cross.const_mul 2)
    _ = (∫ x in ΩAB, ⟪gradient q x, (M x).toEuclideanLin (gradient q x)⟫_ℝ * Real.exp (-β * F x)) +
          ∫ x in ΩAB,
            ⟪gradient (qTilde - q) x, (M x).toEuclideanLin (gradient (qTilde - q) x)⟫_ℝ *
              Real.exp (-β * F x) := by
      rw [integral_add hint_q hint_err, integral_const_mul, horth, mul_zero, add_zero]

/-- Variational monotonicity and rate overestimation when `M(x)` is positive semidefinite. -/
theorem dirichletEnergy_le_of_orthog {β Z : ℝ} (hβ : 0 ≤ β) (hZ : 0 ≤ Z)
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {F q qTilde : EuclideanSpace ℝ (Fin d) → ℝ} {ΩAB : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet ΩAB) (hsym : ∀ x ∈ ΩAB, (M x)ᵀ = M x)
    (hpsd : ∀ x ∈ ΩAB, ∀ v : EuclideanSpace ℝ (Fin d), 0 ≤ ⟪v, (M x).toEuclideanLin v⟫_ℝ)
    (hq : ∀ x ∈ ΩAB, DifferentiableAt ℝ q x) (hqTilde : ∀ x ∈ ΩAB, DifferentiableAt ℝ qTilde x)
    (hint_q : IntegrableOn
      (fun x ↦ ⟪gradient q x, (M x).toEuclideanLin (gradient q x)⟫_ℝ * Real.exp (-β * F x))
      ΩAB volume)
    (hint_err : IntegrableOn
      (fun x ↦ ⟪gradient (qTilde - q) x, (M x).toEuclideanLin (gradient (qTilde - q) x)⟫_ℝ *
        Real.exp (-β * F x)) ΩAB volume)
    (hint_cross : IntegrableOn
      (fun x ↦ ⟪gradient q x, (M x).toEuclideanLin (gradient qTilde x - gradient q x)⟫_ℝ *
        Real.exp (-β * F x)) ΩAB volume)
    (horth : ∫ x in ΩAB,
      ⟪gradient q x, (M x).toEuclideanLin (gradient qTilde x - gradient q x)⟫_ℝ *
        Real.exp (-β * F x) = 0) :
    dirichletEnergy β Z M F q ΩAB ≤ dirichletEnergy β Z M F qTilde ΩAB := by
  rw [dirichletEnergy_split_of_orthog β Z hΩ hsym hq hqTilde hint_q hint_err hint_cross horth]
  have hnonneg : 0 ≤ dirichletEnergy β Z M F (qTilde - q) ΩAB := by
    rw [dirichletEnergy_apply]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hβ) (inv_nonneg.mpr hZ))
      (setIntegral_nonneg hΩ fun x hx ↦
        mul_nonneg (hpsd x hx (gradient (qTilde - q) x)) (Real.exp_nonneg _))
  linarith


/-! ### Section 3: 10D Rugged Mueller Lift and Appendix F FEM Weak Formulations -/

private def muellerTerm (D a b c X Y : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  D * Real.exp (a * (x 0 - X) ^ 2 + b * (x 0 - X) * (x 1 - Y) + c * (x 1 - Y) ^ 2)

private lemma differentiable_muellerTerm (D a b c X Y : ℝ) :
    Differentiable ℝ (muellerTerm D a b c X Y) := fun x ↦ by
  have h0 : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0 - X) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.sub_const X
  have h1 : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1 - Y) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.sub_const Y
  exact ((((h0.pow 2).const_mul a).add ((h0.const_mul b).mul h1)).add
    ((h1.pow 2).const_mul c)).exp.const_mul D

/-- Two-dimensional Mueller potential energy surface. -/
def muellerPotential (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  muellerTerm (-200) (-1) 0 (-10) 1 0 x + muellerTerm (-100) (-1) 0 (-10) 0 0.5 x +
    muellerTerm (-170) (-6.5) 11 (-6.5) (-0.5) 1.5 x + muellerTerm 15 0.7 0.6 0.7 (-1) 1 x

theorem muellerPotential_def :
    muellerPotential = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (-200 : ℝ) * Real.exp ((-1) * (x 0 - 1) ^ 2 + 0 * (x 0 - 1) * (x 1 - 0) +
          (-10) * (x 1 - 0) ^ 2) +
      (-100 : ℝ) * Real.exp ((-1) * (x 0 - 0) ^ 2 + 0 * (x 0 - 0) * (x 1 - 0.5) +
          (-10) * (x 1 - 0.5) ^ 2) +
      (-170 : ℝ) * Real.exp ((-6.5) * (x 0 - (-0.5)) ^ 2 + 11 * (x 0 - (-0.5)) * (x 1 - 1.5) +
          (-6.5) * (x 1 - 1.5) ^ 2) +
      (15 : ℝ) * Real.exp (0.7 * (x 0 - (-1)) ^ 2 + 0.6 * (x 0 - (-1)) * (x 1 - 1) +
          0.7 * (x 1 - 1) ^ 2) := by
  ext x; simp [muellerPotential, muellerTerm]

/-- Coordinate projection `ℝ¹⁰ → ℝ²` onto the first two coordinates `(x₁, x₂)`. -/
def projFirst2 (x : EuclideanSpace ℝ (Fin 10)) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ x (Fin.castAdd 8 i)

theorem projFirst2_def :
    projFirst2 = fun x : EuclideanSpace ℝ (Fin 10) ↦
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ x (Fin.castAdd 8 i) := by
  ext x i; rw [projFirst2]

@[simp, grind =]
theorem projFirst2_apply (x : EuclideanSpace ℝ (Fin 10)) (i : Fin 2) :
    projFirst2 x i = x (Fin.castAdd 8 i) := by
  rw [projFirst2]; rfl

/-- Coordinate embedding `ℝ² → ℝ¹⁰` into the first two coordinates with zeros elsewhere. -/
def embedFirst2 (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 10) :=
  (WithLp.equiv 2 (Fin 10 → ℝ)).symm
    (Fin.addCases (m := 2) (n := 8) (motive := fun _ ↦ ℝ) (fun i ↦ y i) (fun _ ↦ 0))

theorem embedFirst2_def :
    embedFirst2 = fun y : EuclideanSpace ℝ (Fin 2) ↦
      (WithLp.equiv 2 (Fin 10 → ℝ)).symm
        (Fin.addCases (m := 2) (n := 8) (motive := fun _ ↦ ℝ) (fun i ↦ y i) (fun _ ↦ 0)) := by
  ext y i; rw [embedFirst2]

@[simp, grind =]
theorem embedFirst2_castAdd (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    embedFirst2 y (Fin.castAdd 8 i) = y i := by
  change Fin.addCases (m := 2) (n := 8) (motive := fun _ ↦ ℝ) (fun k ↦ y k) (fun _ ↦ 0)
    (Fin.castAdd 8 i) = y i
  exact Fin.addCases_left (m := 2) (n := 8) (motive := fun _ ↦ ℝ) i

@[simp, grind =]
theorem embedFirst2_natAdd (y : EuclideanSpace ℝ (Fin 2)) (j : Fin 8) :
    embedFirst2 y (Fin.natAdd 2 j) = 0 := by
  change Fin.addCases (m := 2) (n := 8) (motive := fun _ ↦ ℝ) (fun k ↦ y k) (fun _ ↦ 0)
    (Fin.natAdd 2 j) = 0
  exact Fin.addCases_right (m := 2) (n := 8) (motive := fun _ ↦ ℝ) j

/-- Two-dimensional rugged Mueller potential with oscillatory perturbation. -/
def ruggedMueller2D (γ k : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  muellerPotential y + γ * Real.sin (2 * k * Real.pi * y 0) * Real.sin (2 * k * Real.pi * y 1)

theorem ruggedMueller2D_def (γ k : ℝ) :
    ruggedMueller2D γ k = fun y ↦
      muellerPotential y +
        γ * Real.sin (2 * k * Real.pi * y 0) * Real.sin (2 * k * Real.pi * y 1) := by
  ext y; rw [ruggedMueller2D]

@[simp, grind =]
theorem ruggedMueller2D_apply (γ k : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    ruggedMueller2D γ k y =
      muellerPotential y +
        γ * Real.sin (2 * k * Real.pi * y 0) * Real.sin (2 * k * Real.pi * y 1) := by
  rw [ruggedMueller2D]

/-- Ten-dimensional rugged Mueller potential with decoupled harmonic confinement in coordinates
`x₃, …, x₁₀`. -/
def ruggedMuellerPotential (γ k σ : ℝ) (x : EuclideanSpace ℝ (Fin 10)) : ℝ :=
  ruggedMueller2D γ k (projFirst2 x) + (1 / σ ^ 2) * ∑ i : Fin 8, (x (Fin.natAdd 2 i)) ^ 2

theorem ruggedMuellerPotential_def (γ k σ : ℝ) :
    ruggedMuellerPotential γ k σ = fun x ↦
      ruggedMueller2D γ k (projFirst2 x) +
        (1 / σ ^ 2) * ∑ i : Fin 8, (x (Fin.natAdd 2 i)) ^ 2 := by
  ext x; rw [ruggedMuellerPotential]

@[simp, grind =]
theorem ruggedMuellerPotential_apply (γ k σ : ℝ) (x : EuclideanSpace ℝ (Fin 10)) :
    ruggedMuellerPotential γ k σ x =
      ruggedMueller2D γ k (projFirst2 x) +
        (1 / σ ^ 2) * ∑ i : Fin 8, (x (Fin.natAdd 2 i)) ^ 2 := by
  rw [ruggedMuellerPotential]

private def projFirst2CLM : EuclideanSpace ℝ (Fin 10) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := projFirst2
      map_add' := fun _ _ ↦ by ext i; simp [projFirst2_apply]
      map_smul' := fun _ _ ↦ by ext i; simp [projFirst2_apply] }

private lemma differentiable_ruggedMueller2D (γ k : ℝ) :
    Differentiable ℝ (ruggedMueller2D γ k) := fun y ↦ by
  have hM : DifferentiableAt ℝ muellerPotential y :=
    (((differentiable_muellerTerm _ _ _ _ _ _ y).add
      (differentiable_muellerTerm _ _ _ _ _ _ y)).add
      (differentiable_muellerTerm _ _ _ _ _ _ y)).add
      (differentiable_muellerTerm _ _ _ _ _ _ y)
  have hs0 : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (2 * k * Real.pi * u 0)) y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.const_mul _).sin
  have hs1 : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (2 * k * Real.pi * u 1)) y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.const_mul _).sin
  exact hM.add ((hs0.const_mul γ).mul hs1)

private lemma partialDeriv_comp_projFirst2 {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 10)} (hf : DifferentiableAt ℝ f (projFirst2 x)) :
    (∀ i : Fin 2, partialDeriv (Fin.castAdd 8 i) (f ∘ projFirst2) x =
        partialDeriv i f (projFirst2 x)) ∧
      (∀ j : Fin 8, partialDeriv (Fin.natAdd 2 j) (f ∘ projFirst2) x = 0) := by
  have hfd : fderiv ℝ (f ∘ projFirst2) x = (fderiv ℝ f (projFirst2 x)).comp projFirst2CLM :=
    (hf.hasFDerivAt.comp x projFirst2CLM.hasFDerivAt).fderiv
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [partialDeriv_apply, partialDeriv_apply, hfd, ContinuousLinearMap.comp_apply]
    congr 1; ext k
    change Pi.single (M := fun _ : Fin 10 ↦ ℝ) (Fin.castAdd 8 i) (1 : ℝ) (Fin.castAdd 8 k) =
      Pi.single (M := fun _ : Fin 2 ↦ ℝ) i (1 : ℝ) k
    rw [Pi.single_apply, Pi.single_apply]
    by_cases hki : k = i
    · subst hki; simp
    · have hne : Fin.castAdd 8 k ≠ Fin.castAdd 8 i := mt Fin.castAdd_inj.mp hki
      simp [hki, hne]
  · rw [partialDeriv_apply, hfd, ContinuousLinearMap.comp_apply]
    have h0 : projFirst2CLM (EuclideanSpace.single (Fin.natAdd 2 j) (1 : ℝ)) = 0 := by
      ext k
      change Pi.single (M := fun _ : Fin 10 ↦ ℝ) (Fin.natAdd 2 j) (1 : ℝ) (Fin.castAdd 8 k) = 0
      have hne : Fin.castAdd 8 k ≠ Fin.natAdd 2 j := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      exact Pi.single_eq_of_ne (M := fun _ : Fin 10 ↦ ℝ) hne (1 : ℝ)
    rw [h0, map_zero]

/-- Isotropic overdamped generator on the 10D rugged Mueller potential agrees on lifted functions
`q₀ ∘ projFirst2` with the 2D rugged Mueller generator applied to `q₀`. -/
theorem itoGenerator_ruggedMueller_lift (β γ k σp : ℝ)
    {σ2 : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {σ10 : EuclideanSpace ℝ (Fin 10) → Matrix (Fin 10) (Fin 10) ℝ}
    {q0 : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 10)}
    (hσ2 : diffTensor σ2 (projFirst2 x) = (2 * β⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hσ10 : diffTensor σ10 x = (2 * β⁻¹) • (1 : Matrix (Fin 10) (Fin 10) ℝ))
    (hq0 : ContDiffAt ℝ 2 q0 (projFirst2 x)) :
    itoGenerator (overdampedCVDrift β (fun _ ↦ 1) (ruggedMuellerPotential γ k σp)) σ10
        (q0 ∘ projFirst2) x =
      itoGenerator (overdampedCVDrift β (fun _ ↦ 1) (ruggedMueller2D γ k)) σ2 q0
        (projFirst2 x) := by
  have hq0d : DifferentiableAt ℝ q0 (projFirst2 x) := hq0.differentiableAt (by norm_num)
  have hq10 : ContDiffAt ℝ 2 (q0 ∘ projFirst2) x := hq0.comp x projFirst2CLM.contDiff.contDiffAt
  have hdiv1 : ∀ {m : ℕ} (u : EuclideanSpace ℝ (Fin m)),
      divMatrix (fun _ : EuclideanSpace ℝ (Fin m) ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) u = 0 :=
    fun u ↦ by ext i; rw [divMatrix_apply]; simp [partialDeriv_const]
  have hone : ∀ {m : ℕ} (v : EuclideanSpace ℝ (Fin m)),
      (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin v = v := fun v ↦ by
    ext i; rw [toEuclideanLin_apply_coord]; simp [Matrix.one_apply]
  rw [itoGenerator_apply, itoGenerator_apply, overdampedCVDrift_apply, overdampedCVDrift_apply,
    hdiv1, hdiv1, smul_zero, add_zero, smul_zero, add_zero, hσ10, hσ2,
    hessianMatrix_eq_coordHessianMatrix hq10, hessianMatrix_eq_coordHessianMatrix hq0,
    hone, hone, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  have hdrift :
      ⟪-gradient (ruggedMuellerPotential γ k σp) x, gradient (q0 ∘ projFirst2) x⟫_ℝ =
        ⟪-gradient (ruggedMueller2D γ k) (projFirst2 x), gradient q0 (projFirst2 x)⟫_ℝ := by
    rw [inner_neg_left, inner_neg_left, inner_eq_sum, inner_eq_sum,
      Fin.sum_univ_add (a := 2) (b := 8)]
    congr 1
    rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun j : Fin 8 ↦
      gradient (ruggedMuellerPotential γ k σp) x (Fin.natAdd 2 j) *
        gradient (q0 ∘ projFirst2) x (Fin.natAdd 2 j)) (fun j _ ↦ by
      rw [gradient_apply_eq_partialDeriv (q0 ∘ projFirst2) x (Fin.natAdd 2 j),
        (partialDeriv_comp_projFirst2 hq0d).2 j, mul_zero]),
      add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gradient_apply_eq_partialDeriv, gradient_apply_eq_partialDeriv,
      gradient_apply_eq_partialDeriv, gradient_apply_eq_partialDeriv,
      (partialDeriv_comp_projFirst2 hq0d).1 i]
    congr 1
    have hVd := differentiable_ruggedMueller2D γ k (projFirst2 x)
    have hVcomp : DifferentiableAt ℝ
        (fun u : EuclideanSpace ℝ (Fin 10) ↦ ruggedMueller2D γ k (projFirst2 u)) x :=
      hVd.comp x projFirst2CLM.differentiableAt
    have hsq : ∀ j : Fin 8,
        DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin 10) ↦ (u (Fin.natAdd 2 j)) ^ 2) x :=
      fun j ↦ ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd 2 j)).differentiableAt (x := x)).pow 2
    have hsum_diff : DifferentiableAt ℝ
        (fun u : EuclideanSpace ℝ (Fin 10) ↦ ∑ j : Fin 8, (u (Fin.natAdd 2 j)) ^ 2) x :=
      DifferentiableAt.fun_sum fun j _ ↦ hsq j
    have hhd : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin 10) ↦
        (1 / σp ^ 2) • ∑ j : Fin 8, (u (Fin.natAdd 2 j)) ^ 2) x :=
      hsum_diff.const_smul (1 / σp ^ 2)
    have hpot_eq : ruggedMuellerPotential γ k σp =
        fun u ↦ ruggedMueller2D γ k (projFirst2 u) +
          (1 / σp ^ 2) • ∑ j : Fin 8, (u (Fin.natAdd 2 j)) ^ 2 := by
      ext u; simp [ruggedMuellerPotential_apply, smul_eq_mul]
    rw [hpot_eq, partialDeriv_add (Fin.castAdd 8 i) hVcomp hhd,
      show (fun u ↦ ruggedMueller2D γ k (projFirst2 u)) =
        ruggedMueller2D γ k ∘ projFirst2 from rfl,
      (partialDeriv_comp_projFirst2 hVd).1 i,
      partialDeriv_const_smul (Fin.castAdd 8 i) (1 / σp ^ 2) hsum_diff,
      partialDeriv_sum Finset.univ (Fin.castAdd 8 i)
        (f := fun j u ↦ (u (Fin.natAdd 2 j)) ^ 2) (fun j _ ↦ hsq j)]
    have h0 : ∑ j : Fin 8, partialDeriv (Fin.castAdd 8 i)
        (fun u : EuclideanSpace ℝ (Fin 10) ↦ (u (Fin.natAdd 2 j)) ^ 2) x = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hcoord : DifferentiableAt ℝ
            (fun u : EuclideanSpace ℝ (Fin 10) ↦ u (Fin.natAdd 2 j)) x :=
          (EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd 2 j)).differentiableAt
        rw [show (fun u : EuclideanSpace ℝ (Fin 10) ↦ (u (Fin.natAdd 2 j)) ^ 2) =
            fun u ↦ u (Fin.natAdd 2 j) * u (Fin.natAdd 2 j) from funext fun _ ↦ sq _,
          partialDeriv_fun_mul _ hcoord hcoord,
          partialDeriv_coord, ite_eq_right_iff.mpr (fun h ↦ False.elim (by
            have := congrArg Fin.val h; simp at this; omega))]
        ring
    rw [h0, smul_zero, add_zero]
  have htr : (coordHessianMatrix (q0 ∘ projFirst2) x).trace =
      (coordHessianMatrix q0 (projFirst2 x)).trace := by
    have hnhds : ∀ᶠ u in 𝓝 x, DifferentiableAt ℝ q0 (projFirst2 u) :=
      projFirst2CLM.continuous.continuousAt.eventually
        ((hq0.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num))
    rw [Matrix.trace, Matrix.trace, Fin.sum_univ_add (a := 2) (b := 8),
      Finset.sum_eq_zero (s := Finset.univ) (f := fun j : Fin 8 ↦
        (coordHessianMatrix (q0 ∘ projFirst2) x).diag (Fin.natAdd 2 j)) (fun j _ ↦ by
        rw [Matrix.diag_apply, coordHessianMatrix_apply,
          partialDeriv_congr_nhds _ (hnhds.mono fun u hu ↦ (partialDeriv_comp_projFirst2 hu).2 j),
          partialDeriv_const]), add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.diag_apply, coordHessianMatrix_apply, coordHessianMatrix_apply,
      partialDeriv_congr_nhds _ (hnhds.mono fun u hu ↦ (partialDeriv_comp_projFirst2 hu).1 i),
      show (fun u ↦ partialDeriv i q0 (projFirst2 u)) = partialDeriv i q0 ∘ projFirst2 from rfl,
      (partialDeriv_comp_projFirst2
        ((hq0.partialDeriv (m := 1) (by norm_num) i).differentiableAt one_ne_zero)).1 i]
  rw [hdrift, htr]

/-- Any 2D committor solution `q₀` for the rugged Mueller potential lifts to an exact 10D committor
solution `z ↦ q₀ (z 0, z 1)` on cylindrical reactant/product sets `A × ℝ⁸`, `B × ℝ⁸`. -/
theorem ruggedMueller_committor_lift (β γ k σp : ℝ)
    {σ2 : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {σ10 : EuclideanSpace ℝ (Fin 10) → Matrix (Fin 10) (Fin 10) ℝ}
    {Ω2 A2 B2 : Set (EuclideanSpace ℝ (Fin 2))}
    {n2 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {q0 : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hσ2 : ∀ y ∈ transitionRegion Ω2 A2 B2,
      diffTensor σ2 y = (2 * β⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hσ10 : ∀ x, projFirst2 x ∈ transitionRegion Ω2 A2 B2 →
      diffTensor σ10 x = (2 * β⁻¹) • (1 : Matrix (Fin 10) (Fin 10) ℝ))
    (hq0 : ∀ y ∈ transitionRegion Ω2 A2 B2, ContDiffAt ℝ 2 q0 y)
    (hq0_bdy : ∀ y ∈ frontier Ω2, DifferentiableAt ℝ q0 y)
    (hbvp : IsCommittorBVP (overdampedCVDrift β (fun _ ↦ 1) (ruggedMueller2D γ k)) σ2
      Ω2 A2 B2 n2 q0) :
    IsCommittorBVP (overdampedCVDrift β (fun _ ↦ 1) (ruggedMuellerPotential γ k σp)) σ10
      (projFirst2 ⁻¹' Ω2) (projFirst2 ⁻¹' A2) (projFirst2 ⁻¹' B2)
      (fun x ↦ embedFirst2 (n2 (projFirst2 x))) (q0 ∘ projFirst2) := by
  have hcont : Continuous projFirst2 := projFirst2CLM.continuous
  have hopen : IsOpenMap projFirst2 := by
    intro U hU
    rw [Metric.isOpen_iff]
    rintro y ⟨x, hxU, rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    refine ⟨ε, hε, fun y' hy' ↦ ⟨x + embedFirst2 (y' - projFirst2 x), hball ?_, ?_⟩⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      have hnorm : ‖embedFirst2 (y' - projFirst2 x)‖ = ‖y' - projFirst2 x‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        rw [Fin.sum_univ_add (a := 2) (b := 8),
          Finset.sum_eq_zero (s := Finset.univ) (f := fun j : Fin 8 ↦
            ‖embedFirst2 (y' - projFirst2 x) (Fin.natAdd 2 j)‖ ^ 2) (fun j _ ↦ by simp),
          add_zero]
        exact Finset.sum_congr rfl fun i _ ↦ by simp
      rw [hnorm]; exact Metric.mem_ball.mp hy'
    · ext i; simp [projFirst2_apply]
  rw [isCommittorBVP_iff] at hbvp ⊢
  obtain ⟨hpde, hA, hB, hN⟩ := hbvp
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [mem_transitionRegion_iff, ← hopen.preimage_closure_eq_closure_preimage hcont,
      ← hopen.preimage_closure_eq_closure_preimage hcont] at hx
    have hx2 : projFirst2 x ∈ transitionRegion Ω2 A2 B2 := by
      rw [mem_transitionRegion_iff]; exact hx
    rw [itoGenerator_ruggedMueller_lift β γ k σp (hσ2 _ hx2) (hσ10 x hx2) (hq0 _ hx2)]
    exact hpde _ hx2
  · rw [← hopen.preimage_frontier_eq_frontier_preimage hcont] at hx; exact hA _ hx
  · rw [← hopen.preimage_frontier_eq_frontier_preimage hcont] at hx; exact hB _ hx
  · rw [← hopen.preimage_frontier_eq_frontier_preimage hcont] at hx
    have hinner : ⟪embedFirst2 (n2 (projFirst2 x)), gradient (q0 ∘ projFirst2) x⟫_ℝ =
        ⟪n2 (projFirst2 x), gradient q0 (projFirst2 x)⟫_ℝ := by
      rw [inner_eq_sum, inner_eq_sum, Fin.sum_univ_add (a := 2) (b := 8),
        Finset.sum_eq_zero (s := Finset.univ) (f := fun j : Fin 8 ↦
          embedFirst2 (n2 (projFirst2 x)) (Fin.natAdd 2 j) *
            gradient (q0 ∘ projFirst2) x (Fin.natAdd 2 j))
          (fun j _ ↦ by rw [embedFirst2_natAdd, zero_mul]), add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [embedFirst2_castAdd, gradient_apply_eq_partialDeriv, gradient_apply_eq_partialDeriv,
          (partialDeriv_comp_projFirst2 (hq0_bdy _ hx)).1 i]
    rw [hinner]; exact hN _ hx

/-- Finite element weak formulation for time-reversible overdamped Langevin dynamics with lifting
decomposition `q = q₀ + q₁` (repaired weak form with `∇w` instead of bare `w`). -/
theorem reversible_fem_decomposition_weak_form {β : ℝ} (hβ : β ≠ 0)
    {s U : Set (EuclideanSpace ℝ (Fin d))}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ s) (hs_bdd : Bornology.IsBounded s)
    (hU : IsOpen U) (hsub : closure s ⊆ U)
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {F q0 q1 w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsym : ∀ y, (M y)ᵀ = M y) (hσ : ∀ x ∈ s, diffTensor σ x = (2 * β⁻¹) • M x)
    (hM : ∀ i j, ContDiffOn ℝ 1 (fun y ↦ M y i j) U) (hF : ContDiffOn ℝ 1 F U)
    (hq0 : ContDiffOn ℝ 2 q0 U) (hq1 : ContDiffOn ℝ 2 q1 U) (hw : ContDiffOn ℝ 1 w U)
    (hpde : ∀ x ∈ s, itoGenerator (overdampedCVDrift β M F) σ (q0 + q1) x = 0)
    (hbdy : ∀ y ∈ reducedBoundary volume ⊤ s,
      w y = 0 ∨ ⟪(M y).toEuclideanLin (gradient (q0 + q1) y), outerNormal volume ⊤ s y⟫_ℝ = 0) :
    ∫ x in s, Real.exp (-β * F x) * ⟪gradient w x, (M x).toEuclideanLin (gradient q0 x)⟫_ℝ =
      -∫ x in s, Real.exp (-β * F x) * ⟪gradient w x, (M x).toEuclideanLin (gradient q1 x)⟫_ℝ := by
  have hsm : NullMeasurableSet s volume := by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
      hs.nullMeasurableSet_restrict
  have hK : IsCompact (closure s) := hs_bdd.isCompact_closure
  have hgreen := overdampedCV_green_identity hβ hs hs_bdd hU hsub hsym hσ hM hF (hq0.add hq1) hw
  have hgen0 :
      (∫ x in s, β * w x * Real.exp (-β * F x) *
        itoGenerator (overdampedCVDrift β M F) σ (q0 + q1) x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hpde x hx, mul_zero]
  have hbdy0 :
      (∫ y in reducedBoundary volume ⊤ s,
        w y * Real.exp (-β * F y) *
          ⟪(M y).toEuclideanLin (gradient (q0 + q1) y), outerNormal volume ⊤ s y⟫_ℝ
        ∂μHE[d - 1]) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by rcases hbdy y hy with h | h <;> simp [h]
  change (∫ x in s, ⟪gradient (q0 + q1) x, (M x).toEuclideanLin (gradient w x)⟫_ℝ *
      Real.exp (-β * F x)) +
      (∫ x in s, β * w x * Real.exp (-β * F x) *
        itoGenerator (overdampedCVDrift β M F) σ (q0 + q1) x) =
      ∫ y in reducedBoundary volume ⊤ s,
        w y * Real.exp (-β * F y) *
          ⟪(M y).toEuclideanLin (gradient (q0 + q1) y), outerNormal volume ⊤ s y⟫_ℝ
      ∂μHE[d - 1] at hgreen
  rw [hgen0, add_zero, hbdy0] at hgreen
  have hint_of : ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiffOn ℝ 2 u U →
      IntegrableOn (fun x ↦ Real.exp (-β * F x) *
        ⟪gradient w x, (M x).toEuclideanLin (gradient u x)⟫_ℝ) s volume := fun {u} hu ↦
    ((((hF.const_smul (-β)).exp.continuousOn.mono hsub).mul
      (((contDiffOn_gradient (m := 0) hw hU le_rfl).continuousOn.mono hsub).inner
        ((contDiffOn_matrix_toEuclideanLin_apply (fun i j ↦ (hM i j).of_le zero_le_one)
          (contDiffOn_gradient (m := 0) (hu.of_le (by norm_num)) hU le_rfl)).continuousOn.mono
          hsub))).integrableOn_compact hK).mono_set subset_closure
  have hsum :
      (∫ x in s, Real.exp (-β * F x) * ⟪gradient w x, (M x).toEuclideanLin (gradient q0 x)⟫_ℝ) +
        (∫ x in s, Real.exp (-β * F x) * ⟪gradient w x, (M x).toEuclideanLin (gradient q1 x)⟫_ℝ) =
        0 := by
    rw [← integral_add (hint_of hq0) (hint_of hq1)]
    refine (setIntegral_congr_ae₀ hsm (Filter.Eventually.of_forall fun x hx ↦ ?_)).trans hgreen
    have hxU : x ∈ U := hsub (subset_closure hx)
    rw [TauCeti.gradient_add
      ((hq0.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num))
      ((hq1.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)),
      inner_add_left,
      inner_symm_toEuclideanLin (hsym x) (gradient w x) (gradient q0 x),
      real_inner_comm ((M x).toEuclideanLin (gradient w x)) (gradient q0 x),
      inner_symm_toEuclideanLin (hsym x) (gradient w x) (gradient q1 x),
      real_inner_comm ((M x).toEuclideanLin (gradient w x)) (gradient q1 x)]
    ring
  linarith


end Papers.arxiv_2305_17112

end
end
