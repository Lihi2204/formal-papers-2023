module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Brugnano, Gianmarco Gurioli, Felice
   Iavernaro, "A shooting-Newton procedure for solving fractional terminal value problems",
   arXiv:2312.08516v5, https://arxiv.org/abs/2312.08516, DOI:
   https://doi.org/10.1016/j.amc.2024.129164. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Continuous Formulations for Shooting-Newton Fractional Terminal Value Problems

Defines the canonical continuous-time mathematical objects for `arXiv:2312.08516v5` under standard
Lean axioms:

- Jacobian matrix bridges between `EuclideanSpace ℝ (Fin m)` and `Matrix (Fin m) (Fin m) ℝ`, plus
  entrywise Riemann–Liouville fractional integrals and Caputo fractional derivatives of matrix
  curves bridged to `Matrix.toEuclideanCLM`.
- Autonomous and non-autonomous Caputo fractional terminal value problems, Caputo fractional
  initial value problems, and equivalent second-kind Abel–Volterra integral equations on `[0, T]`.
- Matrix Caputo and Volterra variational equations, terminal determinant well-posedness, the
  shooting-Newton iteration (Algorithm 1), the simplified shooting-Newton iteration (Algorithm 2),
  stopping tolerances, and coordinate-slice second-order derivative operators.

## Main declarations

- `Papers.«arxiv-2312.08516».jacobianMatrix`,
  `Papers.«arxiv-2312.08516».matrixRLIntegral`,
  `Papers.«arxiv-2312.08516».matrixCaputoDeriv`,
  `Papers.«arxiv-2312.08516».toEuclideanCLM_matrixRLIntegral`.
- `Papers.«arxiv-2312.08516».IsCaputoTVPSolution`,
  `Papers.«arxiv-2312.08516».IsCaputoIVPSolution`,
  `Papers.«arxiv-2312.08516».IsVolterraIVPSolution`,
  `Papers.«arxiv-2312.08516».IsCaputoVariationalSolution`,
  `Papers.«arxiv-2312.08516».IsVolterraVariationalSolution`.
- `Papers.«arxiv-2312.08516».shootingNewtonMap`,
  `Papers.«arxiv-2312.08516».shootingNewtonSeq`,
  `Papers.«arxiv-2312.08516».simplifiedShootingNewtonMap`,
  `Papers.«arxiv-2312.08516».simplifiedShootingNewtonSeq`,
  `Papers.«arxiv-2312.08516».sliceDerivPhi`.

## Source correspondence

- `ShootingNewton5.tex` (`arXiv:2312.08516v5`):
  - `\label{tvp}`, `\label{Dalfa}`, `\label{Ialfa}`, `\label{ivp}`, `\label{sol0}`:
    `IsCaputoTVPSolution`, `IsNonautoCaputoTVPSolution`, `IsCaputoIVPSolution`,
    `IsNonautoCaputoIVPSolution`, `IsVolterraIVPSolution`, `IsNonautoVolterraIVPSolution`.
  - `\label{varpro}`, `\label{Phi}`, `\label{soleta}`, `\label{PhiT0}`:
    `IsCaputoVariationalSolution`, `IsVolterraVariationalSolution`, `IsWellPosedTVPRoot`.
  - `\label{alg1}`, `\label{alg2}`, `\label{linp}`, `\label{semi}`, `\label{stop}`:
    `shootingNewtonMap`, `shootingNewtonSeq`, `simplifiedShootingNewtonMap`,
    `simplifiedShootingNewtonSeq`, `linearField`, `semilinearField`, `MeetsStoppingCriterion`,
    `sliceDerivPhi`.
-/

public section

namespace Papers.arxiv_2312_08516

open Finset MeasureTheory Set
open scoped Topology

/-! ### Jacobian Matrices and Matrix Fractional Operators -/

/-- Jacobian matrix $f'(y) \in \mathbb{R}^{m \times m}$ of a vector field on
`EuclideanSpace ℝ (Fin m)`, defined via the canonical star-algebra isomorphism
`Matrix.toEuclideanCLM`. -/
noncomputable def jacobianMatrix {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm (fderiv ℝ f y)

/-- Definitional unfolding of `jacobianMatrix`. -/
lemma jacobianMatrix_def {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) :
    jacobianMatrix f y =
      (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm (fderiv ℝ f y) := by rfl

@[simp, grind =] theorem toEuclideanCLM_jacobianMatrix {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) :
    Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (jacobianMatrix f y) = fderiv ℝ f y := by
  rw [jacobianMatrix_def]
  exact (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).apply_symm_apply (fderiv ℝ f y)

@[simp, grind =] theorem jacobianMatrix_apply {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    jacobianMatrix f y i j = (fderiv ℝ f y (EuclideanSpace.single j 1)).ofLp i := by
  have h := congr_arg
    (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) ↦
      (L (EuclideanSpace.single j 1)).ofLp i)
    (toEuclideanCLM_jacobianMatrix f y)
  dsimp only at h
  rw [Matrix.ofLp_toEuclideanCLM] at h
  have hsingle : (EuclideanSpace.single j (1 : ℝ)).ofLp = Pi.single j 1 := rfl
  rw [hsingle, Matrix.mulVec_single_one] at h
  exact h

/-- Entrywise left-sided Riemann–Liouville fractional integral of a matrix-valued curve
$G : \mathbb{R} \to \mathbb{R}^{m \times m}$ of order $\alpha$ anchored at $a$. -/
noncomputable def matrixRLIntegral {m : ℕ} (α a : ℝ)
    (G : ℝ → Matrix (Fin m) (Fin m) ℝ) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ riemannLiouvilleIntegral α a (fun x ↦ G x i j) t

/-- Definitional unfolding of `matrixRLIntegral`. -/
lemma matrixRLIntegral_def {m : ℕ} (α a : ℝ)
    (G : ℝ → Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    matrixRLIntegral α a G t =
      Matrix.of fun i j ↦ riemannLiouvilleIntegral α a (fun x ↦ G x i j) t := by rfl

@[simp, grind =] theorem matrixRLIntegral_apply {m : ℕ} (α a : ℝ)
    (G : ℝ → Matrix (Fin m) (Fin m) ℝ) (t : ℝ) (i j : Fin m) :
    matrixRLIntegral α a G t i j = riemannLiouvilleIntegral α a (fun x ↦ G x i j) t := by rfl

@[simp, grind =] theorem matrixRLIntegral_same {m : ℕ} (α a : ℝ)
    (G : ℝ → Matrix (Fin m) (Fin m) ℝ) :
    matrixRLIntegral α a G a = 0 := by
  ext i j; simp

/-- Entrywise left-sided Caputo fractional derivative of a matrix-valued curve
$\Phi : \mathbb{R} \to \mathbb{R}^{m \times m}$ of order $\alpha$ anchored at $a$. -/
noncomputable def matrixCaputoDeriv {m : ℕ} (α a : ℝ)
    (Φ : ℝ → Matrix (Fin m) (Fin m) ℝ) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ caputoDeriv α a (fun x ↦ Φ x i j) t

/-- Definitional unfolding of `matrixCaputoDeriv`. -/
lemma matrixCaputoDeriv_def {m : ℕ} (α a : ℝ)
    (Φ : ℝ → Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    matrixCaputoDeriv α a Φ t =
      Matrix.of fun i j ↦ caputoDeriv α a (fun x ↦ Φ x i j) t := by rfl

@[simp, grind =] theorem matrixCaputoDeriv_apply {m : ℕ} (α a : ℝ)
    (Φ : ℝ → Matrix (Fin m) (Fin m) ℝ) (t : ℝ) (i j : Fin m) :
    matrixCaputoDeriv α a Φ t i j = caputoDeriv α a (fun x ↦ Φ x i j) t := by rfl

/-- Entrywise Riemann–Liouville integrability of $G$ implies Bochner Riemann–Liouville
integrability of `x ↦ Matrix.toEuclideanCLM (G x)`. -/
theorem riemannLiouvilleIntegrable_toEuclideanCLM {m : ℕ} {α a t : ℝ}
    {G : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hG : ∀ i j : Fin m, RiemannLiouvilleIntegrable α a (fun x ↦ G x i j) t) :
    RiemannLiouvilleIntegrable α a
      (fun x ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (G x)) t := by
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  rw [riemannLiouvilleIntegrable_iff]
  have hsum : (fun x ↦ ((t - x) ^ (α - 1) / Real.Gamma α) • e (G x)) =
      ∑ i : Fin m, ∑ j : Fin m, fun x ↦
        (((t - x) ^ (α - 1) / Real.Gamma α) • G x i j) • e (Matrix.single i j 1) := by
    ext x : 1
    simp only [Finset.sum_apply]
    nth_rw 1 [Matrix.matrix_eq_sum_single (G x)]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmat : Matrix.single i j (G x i j) = G x i j • Matrix.single i j (1 : ℝ) := by
      ext r c; simp [Matrix.single]
    have hsmul : e (Matrix.single i j (G x i j)) = G x i j • e (Matrix.single i j 1) := by
      rw [hmat, map_smul e]
    rw [hsmul, smul_assoc]
  rw [hsum]
  refine Finset.sum_induction _ (fun fn ↦ IntegrableOn fn (Ioo a t) volume)
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) integrableOn_zero fun i _ ↦ ?_
  refine Finset.sum_induction _ (fun fn ↦ IntegrableOn fn (Ioo a t) volume)
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) integrableOn_zero fun j _ ↦ ?_
  exact (riemannLiouvilleIntegrable_iff.mp (hG i j)).smul_const _

/-- `Matrix.toEuclideanCLM` intertwines `matrixRLIntegral` with Bochner
`MeasureTheory.riemannLiouvilleIntegral` whenever each entry is Riemann–Liouville integrable. -/
theorem toEuclideanCLM_matrixRLIntegral {m : ℕ} {α a t : ℝ}
    {G : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hG : ∀ i j : Fin m, RiemannLiouvilleIntegrable α a (fun x ↦ G x i j) t) :
    Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (matrixRLIntegral α a G t) =
      riemannLiouvilleIntegral α a
        (fun x ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (G x)) t := by
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  have hint := riemannLiouvilleIntegrable_iff.mp (riemannLiouvilleIntegrable_toEuclideanCLM hG)
  apply EquivLike.injective e.symm
  change e.symm (e (matrixRLIntegral α a G t)) = e.symm _
  rw [StarAlgEquiv.symm_apply_apply]
  ext i j
  let proj : (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m))
        (EuclideanSpace.single j 1)))
  have hproj : ∀ L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m),
      proj L = e.symm L i j := by
    intro L
    obtain ⟨A, rfl⟩ := EquivLike.surjective e L
    change proj (e A) = e.symm (e A) i j
    rw [StarAlgEquiv.symm_apply_apply]
    change (e A (EuclideanSpace.single j 1)).ofLp i = A i j
    rw [Matrix.ofLp_toEuclideanCLM]
    have hsingle : (EuclideanSpace.single j (1 : ℝ)).ofLp = Pi.single j 1 := rfl
    rw [hsingle, Matrix.mulVec_single_one]
    rfl
  rw [← hproj, matrixRLIntegral_apply, riemannLiouvilleIntegral_def,
    riemannLiouvilleIntegral_def, ← proj.integral_comp_comm hint]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  symm
  change proj (((t - x) ^ (α - 1) / Real.Gamma α) • e (G x)) = _
  rw [map_smul, hproj, StarAlgEquiv.symm_apply_apply]

/-! ### Caputo FDE-TVP, Caputo FDE-IVP, and Volterra Formulations -/

/-- Solution predicate for a non-autonomous Caputo fractional terminal value problem
$y^{(\alpha)}(t) = f(t, y(t))$ on $(0, T]$ with continuous state $y$ on $[0, T]$ and terminal
condition $y(T) = \eta$. -/
def IsNonautoCaputoTVPSolution {m : ℕ} (α T : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (η : EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ContinuousOn y (Icc 0 T) ∧
    (∀ t ∈ Ioc 0 T, caputoDeriv α 0 y t = f t (y t)) ∧
    y T = η

@[simp, grind =] theorem isNonautoCaputoTVPSolution_iff {m : ℕ} {α T : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {η : EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsNonautoCaputoTVPSolution α T f η y ↔
      ContinuousOn y (Icc 0 T) ∧
        (∀ t ∈ Ioc 0 T, caputoDeriv α 0 y t = f t (y t)) ∧
        y T = η := by rfl

/-- Solution predicate for an autonomous Caputo fractional terminal value problem
$y^{(\alpha)}(t) = f(y(t))$ on $(0, T]$ with terminal value $y(T) = \eta$. -/
def IsCaputoTVPSolution {m : ℕ} (α T : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (η : EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsNonautoCaputoTVPSolution α T (fun _ ↦ f) η y

@[simp, grind =] theorem isCaputoTVPSolution_iff {m : ℕ} {α T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {η : EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsCaputoTVPSolution α T f η y ↔
      ContinuousOn y (Icc 0 T) ∧
        (∀ t ∈ Ioc 0 T, caputoDeriv α 0 y t = f (y t)) ∧
        y T = η := by rfl

/-- Solution predicate for a non-autonomous Caputo fractional initial value problem
$y^{(\alpha)}(t) = f(t, y(t))$ on $(0, T]$ with continuous state $y$ on $[0, T]$ and initial
condition $y(0) = \rho_0$. -/
def IsNonautoCaputoIVPSolution {m : ℕ} (α T : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ρ₀ : EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ContinuousOn y (Icc 0 T) ∧
    (∀ t ∈ Ioc 0 T, caputoDeriv α 0 y t = f t (y t)) ∧
    y 0 = ρ₀

@[simp, grind =] theorem isNonautoCaputoIVPSolution_iff {m : ℕ} {α T : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ρ₀ : EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsNonautoCaputoIVPSolution α T f ρ₀ y ↔
      ContinuousOn y (Icc 0 T) ∧
        (∀ t ∈ Ioc 0 T, caputoDeriv α 0 y t = f t (y t)) ∧
        y 0 = ρ₀ := by rfl

/-- Solution predicate for an autonomous Caputo fractional initial value problem
$y^{(\alpha)}(t) = f(y(t))$ on $(0, T]$ with initial value $y(0) = \rho_0$. -/
def IsCaputoIVPSolution {m : ℕ} (α T : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ρ₀ : EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsNonautoCaputoIVPSolution α T (fun _ ↦ f) ρ₀ y

@[simp, grind =] theorem isCaputoIVPSolution_iff {m : ℕ} {α T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ρ₀ : EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsCaputoIVPSolution α T f ρ₀ y ↔
      ContinuousOn y (Icc 0 T) ∧
        (∀ t ∈ Ioc 0 T, caputoDeriv α 0 y t = f (y t)) ∧
        y 0 = ρ₀ := by rfl

/-- Solution predicate for a non-autonomous second-kind Abel–Volterra fractional integral equation
$y(t) = \rho_0 + I^\alpha(x \mapsto f(x, y(x)))(t)$ on $[0, T]$. -/
def IsNonautoVolterraIVPSolution {m : ℕ} (α T : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ρ₀ : EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ContinuousOn y (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, y t = ρ₀ + riemannLiouvilleIntegral α 0 (fun x ↦ f x (y x)) t

@[simp, grind =] theorem isNonautoVolterraIVPSolution_iff {m : ℕ} {α T : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ρ₀ : EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsNonautoVolterraIVPSolution α T f ρ₀ y ↔
      ContinuousOn y (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, y t = ρ₀ + riemannLiouvilleIntegral α 0 (fun x ↦ f x (y x)) t := by rfl

/-- Solution predicate for an autonomous second-kind Abel–Volterra fractional integral equation
$y(t) = \rho_0 + I^\alpha(f \circ y)(t)$ on $[0, T]$. -/
def IsVolterraIVPSolution {m : ℕ} (α T : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ρ₀ : EuclideanSpace ℝ (Fin m)) (y : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsNonautoVolterraIVPSolution α T (fun _ ↦ f) ρ₀ y

@[simp, grind =] theorem isVolterraIVPSolution_iff {m : ℕ} {α T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ρ₀ : EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsVolterraIVPSolution α T f ρ₀ y ↔
      ContinuousOn y (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, y t = ρ₀ + riemannLiouvilleIntegral α 0 (fun x ↦ f (y x)) t := by rfl

/-- Non-autonomous affine-linear vector field $A(t) y + b(t)$ on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def linearField {m : ℕ} (A : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (A t) y + b t

/-- Definitional unfolding of `linearField`. -/
lemma linearField_def {m : ℕ} (A : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin m)) :
    linearField A b =
      fun t y ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (A t) y + b t := by rfl

@[simp, grind =] theorem linearField_apply {m : ℕ} (A : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    linearField A b t y =
      Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (A t) y + b t := by rfl

/-- Autonomous semilinear vector field $L y + g(y)$ on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def semilinearField {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) L y + g y

/-- Definitional unfolding of `semilinearField`. -/
lemma semilinearField_def {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    semilinearField L g =
      fun y ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) L y + g y := by rfl

@[simp, grind =] theorem semilinearField_apply {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) :
    semilinearField L g y =
      Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) L y + g y := by rfl

/-! ### Matrix Variational Equations and Shooting-Newton Iterations -/

/-- Solution predicate for a linear matrix Caputo fractional variational problem
$\Phi^{(\alpha)}(t) = A(t) \Phi(t)$ on $(0, T]$ with $\Phi(0) = I$. -/
def IsLinearCaputoVariationalSolution {m : ℕ} (α T : ℝ)
    (A : ℝ → Matrix (Fin m) (Fin m) ℝ) (Φ : ℝ → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ContinuousOn Φ (Icc 0 T) ∧
    (∀ t ∈ Ioc 0 T, matrixCaputoDeriv α 0 Φ t = A t * Φ t) ∧
    Φ 0 = 1

@[simp, grind =] theorem isLinearCaputoVariationalSolution_iff {m : ℕ} {α T : ℝ}
    {A : ℝ → Matrix (Fin m) (Fin m) ℝ} {Φ : ℝ → Matrix (Fin m) (Fin m) ℝ} :
    IsLinearCaputoVariationalSolution α T A Φ ↔
      ContinuousOn Φ (Icc 0 T) ∧
        (∀ t ∈ Ioc 0 T, matrixCaputoDeriv α 0 Φ t = A t * Φ t) ∧
        Φ 0 = 1 := by rfl

/-- Solution predicate for a linear matrix Volterra fractional variational equation
$\Phi(t) = I + I^\alpha(x \mapsto A(x) \Phi(x))(t)$ on $[0, T]$. -/
def IsLinearVolterraVariationalSolution {m : ℕ} (α T : ℝ)
    (A : ℝ → Matrix (Fin m) (Fin m) ℝ) (Φ : ℝ → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ContinuousOn Φ (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, Φ t = 1 + matrixRLIntegral α 0 (fun x ↦ A x * Φ x) t

@[simp, grind =] theorem isLinearVolterraVariationalSolution_iff {m : ℕ} {α T : ℝ}
    {A : ℝ → Matrix (Fin m) (Fin m) ℝ} {Φ : ℝ → Matrix (Fin m) (Fin m) ℝ} :
    IsLinearVolterraVariationalSolution α T A Φ ↔
      ContinuousOn Φ (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, Φ t = 1 + matrixRLIntegral α 0 (fun x ↦ A x * Φ x) t := by rfl

/-- Solution predicate for the Caputo fractional variational problem
$\Phi^{(\alpha)}(t) = f'(y(t)) \Phi(t)$ along a trajectory $y$ on $[0, T]$ with $\Phi(0) = I$. -/
def IsCaputoVariationalSolution {m : ℕ} (α T : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (y : ℝ → EuclideanSpace ℝ (Fin m)) (Φ : ℝ → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  IsLinearCaputoVariationalSolution α T (fun x ↦ jacobianMatrix f (y x)) Φ

@[simp, grind =] theorem isCaputoVariationalSolution_iff {m : ℕ} {α T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {Φ : ℝ → Matrix (Fin m) (Fin m) ℝ} :
    IsCaputoVariationalSolution α T f y Φ ↔
      ContinuousOn Φ (Icc 0 T) ∧
        (∀ t ∈ Ioc 0 T, matrixCaputoDeriv α 0 Φ t = jacobianMatrix f (y t) * Φ t) ∧
        Φ 0 = 1 := by rfl

/-- Solution predicate for the Volterra fractional variational equation
$\Phi(t) = I + I^\alpha(x \mapsto f'(y(x)) \Phi(x))(t)$ along a trajectory $y$ on $[0, T]$. -/
def IsVolterraVariationalSolution {m : ℕ} (α T : ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (y : ℝ → EuclideanSpace ℝ (Fin m)) (Φ : ℝ → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  IsLinearVolterraVariationalSolution α T (fun x ↦ jacobianMatrix f (y x)) Φ

@[simp, grind =] theorem isVolterraVariationalSolution_iff {m : ℕ} {α T : ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {Φ : ℝ → Matrix (Fin m) (Fin m) ℝ} :
    IsVolterraVariationalSolution α T f y Φ ↔
      ContinuousOn Φ (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          Φ t = 1 + matrixRLIntegral α 0 (fun x ↦ jacobianMatrix f (y x) * Φ x) t := by rfl

/-- Terminal well-posedness condition: $y(T, \rho^*) = \eta$ and $\det(\Phi(T, \rho^*)) \neq 0$. -/
def IsWellPosedTVPRoot {m : ℕ}
    (yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ΦT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (η ρStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  yT ρStar = η ∧ (ΦT ρStar).det ≠ 0

@[simp, grind =] theorem isWellPosedTVPRoot_iff {m : ℕ}
    {yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ΦT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {η ρStar : EuclideanSpace ℝ (Fin m)} :
    IsWellPosedTVPRoot yT ΦT η ρStar ↔ yT ρStar = η ∧ (ΦT ρStar).det ≠ 0 := by rfl

/-- Iteration function $\Psi(\xi) = \xi - \Phi(T, \xi)^{-1} [y(T, \xi) - \eta]$ of the
shooting-Newton procedure (Algorithm 1). -/
noncomputable def shootingNewtonMap {m : ℕ}
    (yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ΦT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (η ξ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  ξ - Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ξ)⁻¹ (yT ξ - η)

/-- Definitional unfolding of `shootingNewtonMap`. -/
lemma shootingNewtonMap_def {m : ℕ}
    (yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ΦT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (η : EuclideanSpace ℝ (Fin m)) :
    shootingNewtonMap yT ΦT η =
      fun ξ ↦ ξ - Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ξ)⁻¹ (yT ξ - η) := by rfl

@[simp, grind =] theorem shootingNewtonMap_apply {m : ℕ}
    (yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ΦT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (η ξ : EuclideanSpace ℝ (Fin m)) :
    shootingNewtonMap yT ΦT η ξ =
      ξ - Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ξ)⁻¹ (yT ξ - η) := by rfl

/-- Sequence $\rho_\ell$ generated by the shooting-Newton procedure (Algorithm 1) starting from
$\rho_0$. -/
noncomputable def shootingNewtonSeq {m : ℕ}
    (yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ΦT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (η ρ₀ : EuclideanSpace ℝ (Fin m)) : ℕ → EuclideanSpace ℝ (Fin m)
  | 0 => ρ₀
  | ℓ + 1 => shootingNewtonMap yT ΦT η (shootingNewtonSeq yT ΦT η ρ₀ ℓ)

@[simp, grind =] theorem shootingNewtonSeq_zero {m : ℕ}
    (yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ΦT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (η ρ₀ : EuclideanSpace ℝ (Fin m)) :
    shootingNewtonSeq yT ΦT η ρ₀ 0 = ρ₀ := by rfl

@[simp, grind =] theorem shootingNewtonSeq_succ {m : ℕ}
    (yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ΦT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (η ρ₀ : EuclideanSpace ℝ (Fin m)) (ℓ : ℕ) :
    shootingNewtonSeq yT ΦT η ρ₀ (ℓ + 1) =
      shootingNewtonMap yT ΦT η (shootingNewtonSeq yT ΦT η ρ₀ ℓ) := by rfl

/-- Iteration function $\hat{\Psi}(\xi) = \xi - \hat{\Phi}(T, \xi)^{-1} [y(T, \xi) - \eta]$ of the
simplified shooting-Newton procedure (Algorithm 2). -/
noncomputable def simplifiedShootingNewtonMap {m : ℕ}
    (yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ΦHatT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (η ξ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  ξ - Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦHatT ξ)⁻¹ (yT ξ - η)

/-- Definitional unfolding of `simplifiedShootingNewtonMap`. -/
lemma simplifiedShootingNewtonMap_def {m : ℕ}
    (yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ΦHatT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (η : EuclideanSpace ℝ (Fin m)) :
    simplifiedShootingNewtonMap yT ΦHatT η =
      fun ξ ↦ ξ - Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦHatT ξ)⁻¹ (yT ξ - η) := by rfl

@[simp, grind =] theorem simplifiedShootingNewtonMap_apply {m : ℕ}
    (yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ΦHatT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (η ξ : EuclideanSpace ℝ (Fin m)) :
    simplifiedShootingNewtonMap yT ΦHatT η ξ =
      ξ - Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦHatT ξ)⁻¹ (yT ξ - η) := by rfl

/-- Sequence $\rho_\ell$ generated by the simplified shooting-Newton procedure (Algorithm 2)
starting from $\rho_0$. -/
noncomputable def simplifiedShootingNewtonSeq {m : ℕ}
    (yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ΦHatT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (η ρ₀ : EuclideanSpace ℝ (Fin m)) : ℕ → EuclideanSpace ℝ (Fin m)
  | 0 => ρ₀
  | ℓ + 1 => simplifiedShootingNewtonMap yT ΦHatT η (simplifiedShootingNewtonSeq yT ΦHatT η ρ₀ ℓ)

@[simp, grind =] theorem simplifiedShootingNewtonSeq_zero {m : ℕ}
    (yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ΦHatT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (η ρ₀ : EuclideanSpace ℝ (Fin m)) :
    simplifiedShootingNewtonSeq yT ΦHatT η ρ₀ 0 = ρ₀ := by rfl

@[simp, grind =] theorem simplifiedShootingNewtonSeq_succ {m : ℕ}
    (yT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ΦHatT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (η ρ₀ : EuclideanSpace ℝ (Fin m)) (ℓ : ℕ) :
    simplifiedShootingNewtonSeq yT ΦHatT η ρ₀ (ℓ + 1) =
      simplifiedShootingNewtonMap yT ΦHatT η
        (simplifiedShootingNewtonSeq yT ΦHatT η ρ₀ ℓ) := by rfl

/-- Step-increment stopping criterion $\|\rho_{\ell + 1} - \rho_\ell\| \le \mathrm{tol}$. -/
def MeetsStoppingCriterion {m : ℕ} (ρ : ℕ → EuclideanSpace ℝ (Fin m))
    (tol : ℝ) (ℓ : ℕ) : Prop :=
  ‖ρ (ℓ + 1) - ρ ℓ‖ ≤ tol

@[simp, grind =] theorem meetsStoppingCriterion_iff {m : ℕ}
    {ρ : ℕ → EuclideanSpace ℝ (Fin m)} {tol : ℝ} {ℓ : ℕ} :
    MeetsStoppingCriterion ρ tol ℓ ↔ ‖ρ (ℓ + 1) - ρ ℓ‖ ≤ tol := by rfl

/-- Coordinate-slice bilinear derivative operator $\Phi'(T, \Sigma) : \mathbb{R}^m \to_L
(\mathbb{R}^m \to_L \mathbb{R}^m)$, whose $i$-th output coordinate evaluates the derivative of
$\xi \mapsto \Phi(T, \xi)$ at the $i$-th column vector `cols i`. -/
noncomputable def sliceDerivPhi {m : ℕ}
    (ΦT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (cols : Fin m → EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ]
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
  ∑ i : Fin m,
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m)) ℝ (EuclideanSpace ℝ (Fin m))
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ)))).comp
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) ℝ
          (EuclideanSpace.proj (𝕜 := ℝ) i)).comp
        (fderiv ℝ (fun ξ ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ξ)) (cols i)))

@[simp, grind =] theorem sliceDerivPhi_apply_ofLp {m : ℕ}
    (ΦT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (cols : Fin m → EuclideanSpace ℝ (Fin m))
    (u v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (sliceDerivPhi ΦT cols u v).ofLp i =
      (fderiv ℝ (fun ξ ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ξ))
        (cols i) u v).ofLp i := by
  simp only [sliceDerivPhi, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · change ((EuclideanSpace.proj (𝕜 := ℝ) i _) • (Pi.single i (1 : ℝ))) i = _
    simp
  · intro j _ hji
    change ((EuclideanSpace.proj (𝕜 := ℝ) j _) • (Pi.single j (1 : ℝ))) i = 0
    simp [Pi.single_eq_of_ne hji.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

@[simp] theorem sliceDerivPhi_const {m : ℕ}
    (ΦT : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (ρ : EuclideanSpace ℝ (Fin m)) :
    sliceDerivPhi ΦT (fun _ ↦ ρ) =
      fderiv ℝ (fun ξ ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (ΦT ξ)) ρ := by
  ext u v : 2
  apply WithLp.ofLp_injective
  ext i
  exact sliceDerivPhi_apply_ofLp ΦT (fun _ ↦ ρ) u v i

end Papers.arxiv_2312_08516
