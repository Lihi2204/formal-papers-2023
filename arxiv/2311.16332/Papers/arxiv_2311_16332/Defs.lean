module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Dolgov, Dante Kalise, Luca Saluzzi,
   "Statistical Proper Orthogonal Decomposition for model reduction in feedback control",
   arXiv:2311.16332, https://arxiv.org/abs/2311.16332. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MeasurableEigenframe
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Functional
public import PaperLib.NumericalAnalysis.ModelReduction.Pod
public import PaperLib.NumericalAnalysis.ModelReduction.Snapshots
public import PaperLib.NumericalAnalysis.ModelReduction.SvdPod
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import PaperLib.Optimization.Control.Riccati.ContinuousAlgebraic
public import PaperLib.Optimization.Control.Riccati.CrossTerm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Shared Definitions for `arxiv-2311.16332`

Shared mathematical definitions for Sects. 2–6 of Dolgov–Kalise–Saluzzi (`arXiv:2311.16332`),
built strictly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers inside
`namespace Papers.arxiv_2311_16332`:

1. **Optimal control, product densities, SDRE, and TT surrogates (Sect. 2)**:
   `productDensity`, `finiteHorizonCost`, `infiniteHorizonCost`, `semilinearRhs`, `sdreFeedback`,
   `IsSdreSolution`, `ttInterpOpCount`, `ttCrossSample`.
2. **Statistical POD, quadratic-bilinear reduction, and greedy initialization (Sect. 3)**:
   `snapshotMatrix`, `spodEnergyRatio`, `spodResidualRatio`, `reducedRhs`, `fullClosedLoopRhs`,
   `kronSelf`, `QuadBilinearSystem`, `QuadBilinearSystem.eval`, `QuadBilinearSystem.reduce`,
   `greedyInitialGuess`.
3. **Sample and population covariance operators (Sect. 4)**:
   `sampleCovMatrix`, `popCovMatrix`, `canonicalLeadingEigenvectors`, `projMatrix`,
   `tailEigenvalueSum`.
4. **2D Burgers' Neumann boundary control problem (Sect. 5)**:
   `burgersDomain`, `burgersControlBdry`, `burgersHomogBdry`, `burgersInitCond`,
   `burgersReducedRhs`, `burgersSemilinearMat`, `errCost`, `errState`, `errTT`.
5. **2D Navier–Stokes backward-step Dirichlet control problem (Sect. 6)**:
   `nsDomain`, `nsBdryInflow`, `nsBdryControl`, `nsBdryOutflow`, `nsBdryWall`,
   `nsMeanInflow`, `nsInflow`, `augParam`, `stokesLift`, `TaylorHoodNSData`, and its lifted /
   reduced semilinear and vorticity cost functionals.
-/

public section

namespace Papers.arxiv_2311_16332

open scoped Kronecker Matrix

/-! ### Section 2: Control Problems, SDRE, and Tensor Trains -/

section Section2

/-- Product probability density `π(μ) = ∏ j, π j (μ j)` on `Fin M → ℝ`. -/
noncomputable def productDensity {M : ℕ} (π : Fin M → ℝ → ℝ) (μ : Fin M → ℝ) : ℝ :=
  ∏ j : Fin M, π j (μ j)

/-- Definitional expansion of `productDensity`. -/
theorem productDensity_def {M : ℕ} (π : Fin M → ℝ → ℝ) :
    productDensity π = fun μ ↦ ∏ j : Fin M, π j (μ j) := by rfl

/-- Pointwise evaluation of `productDensity`. -/
@[simp, grind =]
theorem productDensity_apply {M : ℕ} (π : Fin M → ℝ → ℝ) (μ : Fin M → ℝ) :
    productDensity π μ = ∏ j : Fin M, π j (μ j) := by rfl

/-- Finite-horizon optimal control cost `J_T(u; x, μ) = ∫ t in 0..T, L (y t) (u t)` realized via
`Dynamics.bolzaCost` with zero terminal cost. -/
noncomputable def finiteHorizonCost {d m : ℕ} (L : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (T : ℝ) (y : ℝ → Fin d → ℝ) (u : ℝ → Fin m → ℝ) : ℝ :=
  Dynamics.bolzaCost (fun _ ↦ L) (fun _ ↦ 0) 0 T y u

/-- Definitional expansion of `finiteHorizonCost`. -/
theorem finiteHorizonCost_def {d m : ℕ} (L : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (T : ℝ) (y : ℝ → Fin d → ℝ) (u : ℝ → Fin m → ℝ) :
    finiteHorizonCost L T y u = Dynamics.bolzaCost (fun _ ↦ L) (fun _ ↦ 0) 0 T y u := by rfl

/-- Integral representation of `finiteHorizonCost`. -/
@[simp, grind =]
theorem finiteHorizonCost_eq_integral {d m : ℕ} (L : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (T : ℝ) (y : ℝ → Fin d → ℝ) (u : ℝ → Fin m → ℝ) :
    finiteHorizonCost L T y u = ∫ t in (0 : ℝ)..T, L (y t) (u t) := by
  simp [finiteHorizonCost, Dynamics.bolzaCost_apply]

/-- Infinite-horizon optimal control cost `J_∞(u; x, μ) = ∫ t in Set.Ici 0, L (y t) (u t)`
(Sect. 2.2, L253–254). -/
noncomputable def infiniteHorizonCost {d m : ℕ} (L : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (y : ℝ → Fin d → ℝ) (u : ℝ → Fin m → ℝ) : ℝ :=
  ∫ t in Set.Ici (0 : ℝ), L (y t) (u t)

/-- Definitional expansion of `infiniteHorizonCost`. -/
theorem infiniteHorizonCost_def {d m : ℕ} (L : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (y : ℝ → Fin d → ℝ) (u : ℝ → Fin m → ℝ) :
    infiniteHorizonCost L y u = ∫ t in Set.Ici (0 : ℝ), L (y t) (u t) := by rfl

/-- Integral representation of `infiniteHorizonCost`. -/
@[simp, grind =]
theorem infiniteHorizonCost_eq_integral {d m : ℕ} (L : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (y : ℝ → Fin d → ℝ) (u : ℝ → Fin m → ℝ) :
    infiniteHorizonCost L y u = ∫ t in Set.Ici (0 : ℝ), L (y t) (u t) := by rfl

/-- Semilinear state-dependent ODE right-hand side `A(y) y + B(y) u`. -/
def semilinearRhs {d m : ℕ} (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (y : Fin d → ℝ) (u : Fin m → ℝ) :
    Fin d → ℝ :=
  A y *ᵥ y + B y *ᵥ u

/-- Definitional expansion of `semilinearRhs`. -/
theorem semilinearRhs_def {d m : ℕ} (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) :
    semilinearRhs A B = fun y u ↦ A y *ᵥ y + B y *ᵥ u := by rfl

/-- Pointwise evaluation of `semilinearRhs`. -/
@[simp, grind =]
theorem semilinearRhs_apply {d m : ℕ} (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (y : Fin d → ℝ) (u : Fin m → ℝ) :
    semilinearRhs A B y u = A y *ᵥ y + B y *ᵥ u := by rfl

/-- State-Dependent Riccati Equation (SDRE) feedback law `-R⁻¹ B(y)ᵀ P(y) y`. -/
noncomputable def sdreFeedback {d m : ℕ} (B : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (y : Fin d → ℝ) : Fin m → ℝ :=
  -(Matrix.careGain (B y) R (P y) *ᵥ y)

/-- Definitional expansion of `sdreFeedback`. -/
theorem sdreFeedback_def {d m : ℕ} (B : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    sdreFeedback B R P = fun y ↦ -(Matrix.careGain (B y) R (P y) *ᵥ y) := by rfl

/-- Pointwise evaluation of `sdreFeedback`. -/
@[simp, grind =]
theorem sdreFeedback_apply {d m : ℕ} (B : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (y : Fin d → ℝ) :
    sdreFeedback B R P y = -(Matrix.careGain (B y) R (P y) *ᵥ y) := by rfl

/-- Pointwise SDRE solvability condition: `P y` satisfies `Matrix.IsContinuousARE` at every `y`. -/
def IsSdreSolution {d m : ℕ} (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (P : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ y : Fin d → ℝ, Matrix.IsContinuousARE (A y) (B y) R Q (P y)

/-- Definitional expansion of `IsSdreSolution`. -/
theorem isSdreSolution_def {d m : ℕ} (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (B : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (P : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :
    IsSdreSolution A B R Q P = ∀ y : Fin d → ℝ, Matrix.IsContinuousARE (A y) (B y) R Q (P y) := by
  rfl

/-- Characterization of `IsSdreSolution`. -/
@[simp, grind =]
theorem isSdreSolution_iff {d m : ℕ} {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {B : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {P : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} :
    IsSdreSolution A B R Q P ↔ ∀ y : Fin d → ℝ, Matrix.IsContinuousARE (A y) (B y) R Q (P y) :=
  Iff.rfl

/-- Scalar arithmetic operation count `2 * ∑ k, r_{k-1} n_k r_k` for univariate core
interpolations and matrix products of a Tensor Train surrogate (eq. following L319). -/
def ttInterpOpCount (d : ℕ) (n : Fin d → ℕ) (r : Fin (d + 1) → ℕ) : ℕ :=
  2 * TensorTrain.storageCount d n r

/-- Definitional expansion of `ttInterpOpCount`. -/
theorem ttInterpOpCount_def (d : ℕ) (n : Fin d → ℕ) (r : Fin (d + 1) → ℕ) :
    ttInterpOpCount d n r = 2 * TensorTrain.storageCount d n r := by rfl

/-- Sum formula for `ttInterpOpCount`. -/
@[simp, grind =]
theorem ttInterpOpCount_eq (d : ℕ) (n : Fin d → ℕ) (r : Fin (d + 1) → ℕ) :
    ttInterpOpCount d n r = 2 * ∑ p : Fin d, r p.castSucc * n p * r p.succ := by
  rw [ttInterpOpCount_def, TensorTrain.storageCount_def]

/-- Cartesian TT-Cross sampling point splicing prefix `leftPts α`, mode point `midPts s` at
coordinate `k`, and suffix `rightPts β`, indexing `X_{<k} × X_k × X_{>k}`. -/
def ttCrossSample {d : ℕ} {X : Fin d → Type*} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (k : Fin d) (leftPts : Fin (r k.castSucc) → (p : Fin d) → X p) (midPts : Fin (n k) → X k)
    (rightPts : Fin (r k.succ) → (p : Fin d) → X p) (α : Fin (r k.castSucc)) (s : Fin (n k))
    (β : Fin (r k.succ)) (p : Fin d) : X p :=
  if p.1 < k.1 then leftPts α p
  else if h : p = k then h ▸ midPts s
  else rightPts β p

/-- Definitional expansion of `ttCrossSample`. -/
theorem ttCrossSample_def {d : ℕ} {X : Fin d → Type*} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (k : Fin d) (leftPts : Fin (r k.castSucc) → (p : Fin d) → X p) (midPts : Fin (n k) → X k)
    (rightPts : Fin (r k.succ) → (p : Fin d) → X p) (α : Fin (r k.castSucc)) (s : Fin (n k))
    (β : Fin (r k.succ)) :
    ttCrossSample k leftPts midPts rightPts α s β = fun p : Fin d ↦
      if p.1 < k.1 then leftPts α p
      else if h : p = k then h ▸ midPts s
      else rightPts β p := by rfl

/-- Evaluation of `ttCrossSample` at a coordinate `p < k`. -/
@[simp, grind =]
theorem ttCrossSample_of_lt {d : ℕ} {X : Fin d → Type*} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (k : Fin d) (leftPts : Fin (r k.castSucc) → (p : Fin d) → X p) (midPts : Fin (n k) → X k)
    (rightPts : Fin (r k.succ) → (p : Fin d) → X p) (α : Fin (r k.castSucc)) (s : Fin (n k))
    (β : Fin (r k.succ)) {p : Fin d} (hp : p.1 < k.1) :
    ttCrossSample k leftPts midPts rightPts α s β p = leftPts α p := by
  simp [ttCrossSample, hp]

/-- Evaluation of `ttCrossSample` at the active coordinate `k`. -/
@[simp, grind =]
theorem ttCrossSample_self {d : ℕ} {X : Fin d → Type*} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (k : Fin d) (leftPts : Fin (r k.castSucc) → (p : Fin d) → X p) (midPts : Fin (n k) → X k)
    (rightPts : Fin (r k.succ) → (p : Fin d) → X p) (α : Fin (r k.castSucc)) (s : Fin (n k))
    (β : Fin (r k.succ)) :
    ttCrossSample k leftPts midPts rightPts α s β k = midPts s := by
  simp [ttCrossSample]

/-- Evaluation of `ttCrossSample` at a coordinate `k < p`. -/
@[simp, grind =]
theorem ttCrossSample_of_gt {d : ℕ} {X : Fin d → Type*} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (k : Fin d) (leftPts : Fin (r k.castSucc) → (p : Fin d) → X p) (midPts : Fin (n k) → X k)
    (rightPts : Fin (r k.succ) → (p : Fin d) → X p) (α : Fin (r k.castSucc)) (s : Fin (n k))
    (β : Fin (r k.succ)) {p : Fin d} (hp : k.1 < p.1) :
    ttCrossSample k leftPts midPts rightPts α s β p = rightPts β p := by
  have hnotlt : ¬ p.1 < k.1 := by omega
  have hne : p ≠ k := fun h ↦ by subst h; omega
  simp [ttCrossSample, hnotlt, hne]

end Section2

/-! ### Section 3: Statistical POD, Quadratic-Bilinear ROM, and Greedy Init -/

section Section3

open PaperLib

/-- The statistical POD snapshot matrix `Y_{μ_} ∈ ℝ^{d × (N * n_t)}` assembled from `N`
realizations at `n_t` time nodes via `ReducedOrder.snapshotEnsemble`. -/
def snapshotMatrix {N n_t d : ℕ} (Y : Fin N → Fin n_t → (Fin d → ℝ)) :
    Matrix (Fin d) (Fin (N * n_t)) ℝ :=
  Matrix.of fun row col ↦ ReducedOrder.snapshotEnsemble N n_t Y col row

/-- Definitional expansion of `snapshotMatrix`. -/
theorem snapshotMatrix_def {N n_t d : ℕ} (Y : Fin N → Fin n_t → (Fin d → ℝ)) :
    snapshotMatrix Y = Matrix.of fun row col ↦ ReducedOrder.snapshotEnsemble N n_t Y col row := by
  rfl

/-- Entrywise evaluation of `snapshotMatrix`. -/
@[simp, grind =]
theorem snapshotMatrix_apply {N n_t d : ℕ} (Y : Fin N → Fin n_t → (Fin d → ℝ))
    (row : Fin d) (col : Fin (N * n_t)) :
    snapshotMatrix Y row col = ReducedOrder.snapshotEnsemble N n_t Y col row := by rfl

/-- The POD energy ratio `ℰ_{μ_}(ℓ) = (∑_{i < ℓ} σ_i^2) / (∑_i σ_i^2)` defined directly via
`ReducedOrder.podEnergyRatio` applied to squared singular values. -/
noncomputable def spodEnergyRatio {M : ℕ} (σ : Fin M → ℝ) (l : ℕ) : ℝ :=
  ReducedOrder.podEnergyRatio (fun j ↦ σ j ^ 2) l

/-- Definitional expansion of `spodEnergyRatio`. -/
theorem spodEnergyRatio_def {M : ℕ} (σ : Fin M → ℝ) (l : ℕ) :
    spodEnergyRatio σ l = ReducedOrder.podEnergyRatio (fun j ↦ σ j ^ 2) l := by rfl

/-- Sum-quotient form of `spodEnergyRatio`. -/
theorem spodEnergyRatio_eq {M : ℕ} (σ : Fin M → ℝ) (l : ℕ) :
    spodEnergyRatio σ l =
      (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.val < l), σ j ^ 2) /
        (∑ j : Fin M, σ j ^ 2) := by
  rw [spodEnergyRatio_def, ReducedOrder.podEnergyRatio_def,
    ReducedOrder.podCapturedEnergy_def, ReducedOrder.podTotalEnergy_def]

/-- Repaired POD residual energy ratio `1 - ℰ_{μ_}(ℓ)` measuring relative discarded energy. -/
noncomputable def spodResidualRatio {M : ℕ} (σ : Fin M → ℝ) (l : ℕ) : ℝ :=
  1 - spodEnergyRatio σ l

/-- Definitional expansion of `spodResidualRatio`. -/
theorem spodResidualRatio_def {M : ℕ} (σ : Fin M → ℝ) (l : ℕ) :
    spodResidualRatio σ l = 1 - spodEnergyRatio σ l := by rfl

/-- Galerkin-projected reduced ODE right-hand side `(U^ℓ)ᵀ f(U^ℓ y^ℓ, u, μ)`. -/
def reducedRhs {d l m : ℕ} {P : Type*} (U_l : Matrix (Fin d) (Fin l) ℝ)
    (f : (Fin d → ℝ) → (Fin m → ℝ) → P → (Fin d → ℝ))
    (y_l : Fin l → ℝ) (u : Fin m → ℝ) (μ : P) : Fin l → ℝ :=
  U_lᵀ *ᵥ f (U_l *ᵥ y_l) u μ

/-- Definitional expansion of `reducedRhs`. -/
theorem reducedRhs_def {d l m : ℕ} {P : Type*} (U_l : Matrix (Fin d) (Fin l) ℝ)
    (f : (Fin d → ℝ) → (Fin m → ℝ) → P → (Fin d → ℝ)) :
    reducedRhs U_l f = fun y_l u μ ↦ U_lᵀ *ᵥ f (U_l *ᵥ y_l) u μ := by rfl

/-- Pointwise evaluation of `reducedRhs`. -/
@[simp, grind =]
theorem reducedRhs_apply {d l m : ℕ} {P : Type*} (U_l : Matrix (Fin d) (Fin l) ℝ)
    (f : (Fin d → ℝ) → (Fin m → ℝ) → P → (Fin d → ℝ))
    (y_l : Fin l → ℝ) (u : Fin m → ℝ) (μ : P) :
    reducedRhs U_l f y_l u μ = U_lᵀ *ᵥ f (U_l *ᵥ y_l) u μ := by rfl

/-- Full-order closed-loop ODE right-hand side `f(y, u^ℓ((U^ℓ)ᵀ y), μ)` driven by a reduced
feedback controller `u^ℓ : ℝ^ℓ → ℝ^m`. -/
def fullClosedLoopRhs {d l m : ℕ} {P : Type*} (U_l : Matrix (Fin d) (Fin l) ℝ)
    (f : (Fin d → ℝ) → (Fin m → ℝ) → P → (Fin d → ℝ))
    (u_l : (Fin l → ℝ) → (Fin m → ℝ)) (y : Fin d → ℝ) (μ : P) : Fin d → ℝ :=
  f y (u_l (U_lᵀ *ᵥ y)) μ

/-- Definitional expansion of `fullClosedLoopRhs`. -/
theorem fullClosedLoopRhs_def {d l m : ℕ} {P : Type*} (U_l : Matrix (Fin d) (Fin l) ℝ)
    (f : (Fin d → ℝ) → (Fin m → ℝ) → P → (Fin d → ℝ))
    (u_l : (Fin l → ℝ) → (Fin m → ℝ)) :
    fullClosedLoopRhs U_l f u_l = fun y μ ↦ f y (u_l (U_lᵀ *ᵥ y)) μ := by rfl

/-- Pointwise evaluation of `fullClosedLoopRhs`. -/
@[simp, grind =]
theorem fullClosedLoopRhs_apply {d l m : ℕ} {P : Type*} (U_l : Matrix (Fin d) (Fin l) ℝ)
    (f : (Fin d → ℝ) → (Fin m → ℝ) → P → (Fin d → ℝ))
    (u_l : (Fin l → ℝ) → (Fin m → ℝ)) (y : Fin d → ℝ) (μ : P) :
    fullClosedLoopRhs U_l f u_l y μ = f y (u_l (U_lᵀ *ᵥ y)) μ := by rfl

/-- Quadratic self-Kronecker product vector `(y ⊗ y)_{(i, j)} = y_i * y_j`. -/
def kronSelf {n : Type*} (y : n → ℝ) : n × n → ℝ := fun p ↦ y p.1 * y p.2

/-- Definitional expansion of `kronSelf`. -/
theorem kronSelf_def {n : Type*} (y : n → ℝ) :
    kronSelf y = fun p ↦ y p.1 * y p.2 := by rfl

/-- Entrywise evaluation of `kronSelf`. -/
@[simp, grind =]
theorem kronSelf_apply {n : Type*} (y : n → ℝ) (i j : n) :
    kronSelf y (i, j) = y i * y j := by rfl

/-- Parameterized quadratic-bilinear control system
`A y + T (y ⊗ y) + ∑ k, θ_k(μ) N_k y u_k + θ_0(μ) B u`. -/
@[ext]
structure QuadBilinearSystem (d m : ℕ) (P : Type*) where
  /-- Linear drift matrix `A ∈ ℝ^{d × d}`. -/
  A : Matrix (Fin d) (Fin d) ℝ
  /-- Quadratic convective operator `T ∈ ℝ^{d × (d × d)}`. -/
  T : Matrix (Fin d) (Fin d × Fin d) ℝ
  /-- Bilinear control matrices `N_k ∈ ℝ^{d × d}` (`k = 1, ..., m`). -/
  N : Fin m → Matrix (Fin d) (Fin d) ℝ
  /-- Linear input matrix `B ∈ ℝ^{d × m}`. -/
  B : Matrix (Fin d) (Fin m) ℝ
  /-- Parameter-dependent bilinear scalar weights `θ_k(μ)`. -/
  θ : Fin m → P → ℝ
  /-- Parameter-dependent linear input scalar weight `θ_0(μ)`. -/
  θ₀ : P → ℝ

/-- Right-hand side evaluation of a `QuadBilinearSystem`. -/
def QuadBilinearSystem.eval {d m : ℕ} {P : Type*} (S : QuadBilinearSystem d m P)
    (y : Fin d → ℝ) (u : Fin m → ℝ) (μ : P) : Fin d → ℝ :=
  S.A *ᵥ y + S.T *ᵥ kronSelf y + ∑ k : Fin m, (S.θ k μ * u k) • (S.N k *ᵥ y) +
    S.θ₀ μ • (S.B *ᵥ u)

/-- Definitional expansion of `QuadBilinearSystem.eval`. -/
theorem QuadBilinearSystem.eval_def {d m : ℕ} {P : Type*} (S : QuadBilinearSystem d m P)
    (y : Fin d → ℝ) (u : Fin m → ℝ) (μ : P) :
    S.eval y u μ = S.A *ᵥ y + S.T *ᵥ kronSelf y +
      ∑ k : Fin m, (S.θ k μ * u k) • (S.N k *ᵥ y) + S.θ₀ μ • (S.B *ᵥ u) := by rfl

/-- Galerkin projection of a `QuadBilinearSystem` onto `U^ℓ ∈ ℝ^{d × ℓ}` via
`A^ℓ = U_lᵀ A U_l`, `N_k^ℓ = U_lᵀ N_k U_l`, `T^ℓ = U_lᵀ T (U_l ⊗ₖ U_l)`, `B^ℓ = U_lᵀ B`. -/
def QuadBilinearSystem.reduce {d l m : ℕ} {P : Type*} (S : QuadBilinearSystem d m P)
    (U_l : Matrix (Fin d) (Fin l) ℝ) : QuadBilinearSystem l m P where
  A := U_lᵀ * S.A * U_l
  T := U_lᵀ * S.T * (U_l ⊗ₖ U_l)
  N := fun k ↦ U_lᵀ * S.N k * U_l
  B := U_lᵀ * S.B
  θ := S.θ
  θ₀ := S.θ₀

/-- Linear drift matrix of `QuadBilinearSystem.reduce`. -/
@[simp, grind =]
theorem QuadBilinearSystem.reduce_A {d l m : ℕ} {P : Type*} (S : QuadBilinearSystem d m P)
    (U_l : Matrix (Fin d) (Fin l) ℝ) : (S.reduce U_l).A = U_lᵀ * S.A * U_l := by rfl

/-- Quadratic operator of `QuadBilinearSystem.reduce`. -/
@[simp, grind =]
theorem QuadBilinearSystem.reduce_T {d l m : ℕ} {P : Type*} (S : QuadBilinearSystem d m P)
    (U_l : Matrix (Fin d) (Fin l) ℝ) : (S.reduce U_l).T = U_lᵀ * S.T * (U_l ⊗ₖ U_l) := by rfl

/-- Bilinear control matrix of `QuadBilinearSystem.reduce`. -/
@[simp, grind =]
theorem QuadBilinearSystem.reduce_N {d l m : ℕ} {P : Type*} (S : QuadBilinearSystem d m P)
    (U_l : Matrix (Fin d) (Fin l) ℝ) (k : Fin m) :
    (S.reduce U_l).N k = U_lᵀ * S.N k * U_l := by rfl

/-- Control input matrix of `QuadBilinearSystem.reduce`. -/
@[simp, grind =]
theorem QuadBilinearSystem.reduce_B {d l m : ℕ} {P : Type*} (S : QuadBilinearSystem d m P)
    (U_l : Matrix (Fin d) (Fin l) ℝ) : (S.reduce U_l).B = U_lᵀ * S.B := by rfl

/-- Bilinear scalar weights of `QuadBilinearSystem.reduce`. -/
@[simp, grind =]
theorem QuadBilinearSystem.reduce_theta {d l m : ℕ} {P : Type*} (S : QuadBilinearSystem d m P)
    (U_l : Matrix (Fin d) (Fin l) ℝ) : (S.reduce U_l).θ = S.θ := by rfl

/-- Linear input weight of `QuadBilinearSystem.reduce`. -/
@[simp, grind =]
theorem QuadBilinearSystem.reduce_theta0 {d l m : ℕ} {P : Type*} (S : QuadBilinearSystem d m P)
    (U_l : Matrix (Fin d) (Fin l) ℝ) : (S.reduce U_l).θ₀ = S.θ₀ := by rfl

/-- Algorithm 2 greedy initial guess selecting `argmin_{u ∈ {u_0, u_red}} J(u)`. -/
noncomputable def greedyInitialGuess {U : Type*} (J : U → ℝ) (u0 uRed : U) : U :=
  if J uRed ≤ J u0 then uRed else u0

/-- Definitional expansion of `greedyInitialGuess`. -/
theorem greedyInitialGuess_def {U : Type*} (J : U → ℝ) (u0 uRed : U) :
    greedyInitialGuess J u0 uRed = if J uRed ≤ J u0 then uRed else u0 := by rfl

end Section3

/-! ### Section 4: Covariance Matrices and POD Basis Projection -/

section Section4

/-- Empirical uncentered sample covariance matrix `G = (1/N) ∑_{i=1}^N y^{(i)} (y^{(i)})ᵀ`. -/
noncomputable def sampleCovMatrix {Ω : Type*} (N d : ℕ)
    (ySample : Fin N → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, Matrix.vecMulVec (ySample i ω).ofLp (ySample i ω).ofLp

/-- Definitional expansion of `sampleCovMatrix`. -/
theorem sampleCovMatrix_def {Ω : Type*} (N d : ℕ)
    (ySample : Fin N → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    sampleCovMatrix N d ySample ω =
      (N : ℝ)⁻¹ • ∑ i : Fin N, Matrix.vecMulVec (ySample i ω).ofLp (ySample i ω).ofLp := by
  rfl

/-- Entrywise evaluation of `sampleCovMatrix`. -/
@[simp, grind =]
theorem sampleCovMatrix_apply {Ω : Type*} (N d : ℕ)
    (ySample : Fin N → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) (j k : Fin d) :
    sampleCovMatrix N d ySample ω j k =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ySample i ω j * ySample i ω k := by
  simp [sampleCovMatrix, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Population uncentered covariance matrix `G^* = 𝔼[y yᵀ]`. -/
noncomputable def popCovMatrix {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : MeasureTheory.Measure Ω) (y : Ω → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j k ↦ ∫ ω, y ω j * y ω k ∂P

/-- Definitional expansion of `popCovMatrix`. -/
theorem popCovMatrix_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : MeasureTheory.Measure Ω)
    (y : Ω → EuclideanSpace ℝ (Fin d)) :
    popCovMatrix P y = Matrix.of fun j k ↦ ∫ ω, y ω j * y ω k ∂P := by rfl

/-- Entrywise evaluation of `popCovMatrix`. -/
@[simp, grind =]
theorem popCovMatrix_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : MeasureTheory.Measure Ω)
    (y : Ω → EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    popCovMatrix P y j k = ∫ ω, y ω j * y ω k ∂P := by rfl

/-- Constructive Borel-measurable matrix of `l` leading orthonormal eigenvectors of `G` built
from `Matrix.measurableEigenvectorMatrix G`. -/
noncomputable def canonicalLeadingEigenvectors {d : ℕ} (l : ℕ) (hl : l ≤ d)
    (G : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin l) ℝ :=
  Matrix.of fun j k ↦ Matrix.measurableEigenvectorMatrix G j (Fin.castLE hl k)

/-- Definitional expansion of `canonicalLeadingEigenvectors`. -/
theorem canonicalLeadingEigenvectors_def {d : ℕ} (l : ℕ) (hl : l ≤ d)
    (G : Matrix (Fin d) (Fin d) ℝ) :
    canonicalLeadingEigenvectors l hl G =
      Matrix.of fun j k ↦ Matrix.measurableEigenvectorMatrix G j (Fin.castLE hl k) := by rfl

/-- Entrywise evaluation of `canonicalLeadingEigenvectors`. -/
@[simp, grind =]
theorem canonicalLeadingEigenvectors_apply {d : ℕ} (l : ℕ) (hl : l ≤ d)
    (G : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) (k : Fin l) :
    canonicalLeadingEigenvectors l hl G j k =
      Matrix.measurableEigenvectorMatrix G j (Fin.castLE hl k) := by rfl

/-- Orthogonal projection matrix `P^ℓ = U^ℓ (U^ℓ)ᵀ`. -/
def projMatrix {d l : ℕ} (U_l : Matrix (Fin d) (Fin l) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  U_l * U_lᵀ

/-- Definitional expansion of `projMatrix`. -/
theorem projMatrix_def {d l : ℕ} (U_l : Matrix (Fin d) (Fin l) ℝ) :
    projMatrix U_l = U_l * U_lᵀ := by rfl

/-- Tail eigenvalue sum `∑_{j = l}^{d - 1} λ_j` (corresponding to `∑_{j=ℓ+1}^d` in 1-indexing). -/
def tailEigenvalueSum {d : ℕ} (lam : Fin d → ℝ) (l : ℕ) : ℝ :=
  ∑ j : Fin d, if l ≤ j.1 then lam j else 0

/-- Definitional expansion of `tailEigenvalueSum`. -/
theorem tailEigenvalueSum_def {d : ℕ} (lam : Fin d → ℝ) (l : ℕ) :
    tailEigenvalueSum lam l = ∑ j : Fin d, if l ≤ j.1 then lam j else 0 := by rfl

end Section4

/-! ### Section 5: 2D Burgers' Neumann Boundary Control -/

section Section5

/-- Spatial domain `Ξ = [0, 1]^2` for the 2D Burgers' equation (Sect. 5.1). -/
def burgersDomain : Set (ℝ × ℝ) := {ξ | ξ.1 ∈ Set.Icc 0 1 ∧ ξ.2 ∈ Set.Icc 0 1}

/-- Controlled Neumann boundary `∂Ξ_1 = {0} × [0, 1]` (Fig. `fig:square`). -/
def burgersControlBdry : Set (ℝ × ℝ) := {ξ | ξ.1 = 0 ∧ ξ.2 ∈ Set.Icc 0 1}

/-- Homogeneous Neumann boundary `∂Ξ_2 = ∂Ξ \ ∂Ξ_1` (Fig. `fig:square`). -/
def burgersHomogBdry : Set (ℝ × ℝ) := frontier burgersDomain \ burgersControlBdry

/-- Definitional expansion of `burgersDomain`. -/
theorem burgersDomain_def :
    burgersDomain = {ξ : ℝ × ℝ | ξ.1 ∈ Set.Icc 0 1 ∧ ξ.2 ∈ Set.Icc 0 1} := by rfl

/-- Membership characterization for `burgersDomain`. -/
@[simp, grind =]
theorem mem_burgersDomain_iff {ξ : ℝ × ℝ} :
    ξ ∈ burgersDomain ↔ ξ.1 ∈ Set.Icc 0 1 ∧ ξ.2 ∈ Set.Icc 0 1 := Iff.rfl

/-- Definitional expansion of `burgersControlBdry`. -/
theorem burgersControlBdry_def :
    burgersControlBdry = {ξ : ℝ × ℝ | ξ.1 = 0 ∧ ξ.2 ∈ Set.Icc 0 1} := by rfl

/-- Membership characterization for `burgersControlBdry`. -/
@[simp, grind =]
theorem mem_burgersControlBdry_iff {ξ : ℝ × ℝ} :
    ξ ∈ burgersControlBdry ↔ ξ.1 = 0 ∧ ξ.2 ∈ Set.Icc 0 1 := Iff.rfl

/-- Definitional expansion of `burgersHomogBdry`. -/
theorem burgersHomogBdry_def :
    burgersHomogBdry = frontier burgersDomain \ burgersControlBdry := by rfl

/-- Membership characterization for `burgersHomogBdry`. -/
@[simp, grind =]
theorem mem_burgersHomogBdry_iff {ξ : ℝ × ℝ} :
    ξ ∈ burgersHomogBdry ↔ ξ ∈ frontier burgersDomain ∧ ξ ∉ burgersControlBdry := Iff.rfl

/-- Random Fourier initial condition `ỹ_0(ξ; μ)` from eq. (34) (`ic_stat`). -/
noncomputable def burgersInitCond (M1 M2 : ℕ) (γ : ℝ) (y0 : (ℝ × ℝ) → ℝ)
    (μ : Fin (M1 * M2) → ℝ) (ξ : ℝ × ℝ) : ℝ :=
  y0 ξ + ∑ i : Fin M1, ∑ j : Fin M2,
    ((i.1 + j.1 + 2 : ℕ) : ℝ) ^ (-γ) *
      μ ⟨i.1 + j.1 * M1, by
        have hi : i.1 < M1 := i.2
        have hj : j.1 + 1 ≤ M2 := j.2
        calc i.1 + j.1 * M1 < M1 + j.1 * M1 := Nat.add_lt_add_right hi _
          _ = (j.1 + 1) * M1 := by ring
          _ ≤ M2 * M1 := Nat.mul_le_mul_right M1 hj
          _ = M1 * M2 := by ring⟩ *
      Real.cos ((i.1 + 1 : ℝ) * Real.pi * ξ.1) *
      Real.cos ((j.1 + 1 : ℝ) * Real.pi * ξ.2)

/-- Definitional expansion of `burgersInitCond`. -/
theorem burgersInitCond_def (M1 M2 : ℕ) (γ : ℝ) (y0 : (ℝ × ℝ) → ℝ)
    (μ : Fin (M1 * M2) → ℝ) (ξ : ℝ × ℝ) :
    burgersInitCond M1 M2 γ y0 μ ξ = y0 ξ + ∑ i : Fin M1, ∑ j : Fin M2,
      ((i.1 + j.1 + 2 : ℕ) : ℝ) ^ (-γ) *
        μ ⟨i.1 + j.1 * M1, by
          have hi : i.1 < M1 := i.2
          have hj : j.1 + 1 ≤ M2 := j.2
          calc i.1 + j.1 * M1 < M1 + j.1 * M1 := Nat.add_lt_add_right hi _
            _ = (j.1 + 1) * M1 := by ring
            _ ≤ M2 * M1 := Nat.mul_le_mul_right M1 hj
            _ = M1 * M2 := by ring⟩ *
        Real.cos ((i.1 + 1 : ℝ) * Real.pi * ξ.1) *
        Real.cos ((j.1 + 1 : ℝ) * Real.pi * ξ.2) := by rfl

/-- Reduced semidiscrete Burgers ODE right-hand side `A^ℓ y^ℓ + F^ℓ (y^ℓ ⊗ y^ℓ) + B^ℓ u`
(eq. `burg_red`). -/
def burgersReducedRhs {l m : ℕ} (A_l : Matrix (Fin l) (Fin l) ℝ)
    (F_l : Matrix (Fin l) (Fin l × Fin l) ℝ) (B_l : Matrix (Fin l) (Fin m) ℝ)
    (y : Fin l → ℝ) (u : Fin m → ℝ) : Fin l → ℝ :=
  A_l *ᵥ y + F_l *ᵥ kronSelf y + B_l *ᵥ u

/-- Definitional expansion of `burgersReducedRhs`. -/
theorem burgersReducedRhs_def {l m : ℕ} (A_l : Matrix (Fin l) (Fin l) ℝ)
    (F_l : Matrix (Fin l) (Fin l × Fin l) ℝ) (B_l : Matrix (Fin l) (Fin m) ℝ) :
    burgersReducedRhs A_l F_l B_l = fun y u ↦ A_l *ᵥ y + F_l *ᵥ kronSelf y + B_l *ᵥ u := by
  rfl

/-- Pointwise evaluation of `burgersReducedRhs`. -/
@[simp, grind =]
theorem burgersReducedRhs_apply {l m : ℕ} (A_l : Matrix (Fin l) (Fin l) ℝ)
    (F_l : Matrix (Fin l) (Fin l × Fin l) ℝ) (B_l : Matrix (Fin l) (Fin m) ℝ)
    (y : Fin l → ℝ) (u : Fin m → ℝ) :
    burgersReducedRhs A_l F_l B_l y u = A_l *ᵥ y + F_l *ᵥ kronSelf y + B_l *ᵥ u := by rfl

/-- Semilinear matrix `(𝒜^ℓ(y))(i, j) = A^ℓ(i, j) + ∑ k, F^ℓ(i, (j, k)) y_k` (eq.
`burg_red_semi`). -/
def burgersSemilinearMat {l : ℕ} (A_l : Matrix (Fin l) (Fin l) ℝ)
    (F_l : Matrix (Fin l) (Fin l × Fin l) ℝ) (y : Fin l → ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of fun i j ↦ A_l i j + ∑ k : Fin l, F_l i (j, k) * y k

/-- Definitional expansion of `burgersSemilinearMat`. -/
theorem burgersSemilinearMat_def {l : ℕ} (A_l : Matrix (Fin l) (Fin l) ℝ)
    (F_l : Matrix (Fin l) (Fin l × Fin l) ℝ) (y : Fin l → ℝ) :
    burgersSemilinearMat A_l F_l y =
      Matrix.of fun i j ↦ A_l i j + ∑ k : Fin l, F_l i (j, k) * y k := by rfl

/-- Entrywise evaluation of `burgersSemilinearMat`. -/
@[simp, grind =]
theorem burgersSemilinearMat_apply {l : ℕ} (A_l : Matrix (Fin l) (Fin l) ℝ)
    (F_l : Matrix (Fin l) (Fin l × Fin l) ℝ) (y : Fin l → ℝ) (i j : Fin l) :
    burgersSemilinearMat A_l F_l y i j = A_l i j + ∑ k : Fin l, F_l i (j, k) * y k := by rfl

/-- Cost error indicator `ℰ_J = |J(u^*) - J(u^*_red)|` (eq. `eq:err-model`). -/
def errCost (J_full J_red : ℝ) : ℝ := |J_full - J_red|

/-- Definitional expansion of `errCost`. -/
theorem errCost_def (J_full J_red : ℝ) : errCost J_full J_red = |J_full - J_red| := by rfl

/-- Trajectory error indicator `ℰ_y = ∑ k, (t_{k+1} - t_k) ‖y(u^*, t_k) - y(u^*_red, t_k)‖_2`
(eq. `eq:err-model`). -/
noncomputable def errState {d : ℕ} (n_t : ℕ) (t : Fin (n_t + 1) → ℝ)
    (y_opt y_red : Fin n_t → Fin d → ℝ) : ℝ :=
  ∑ k : Fin n_t, (t k.succ - t k.castSucc) * ‖WithLp.toLp 2 (y_opt k - y_red k)‖

/-- Definitional expansion of `errState`. -/
theorem errState_def {d : ℕ} (n_t : ℕ) (t : Fin (n_t + 1) → ℝ)
    (y_opt y_red : Fin n_t → Fin d → ℝ) :
    errState n_t t y_opt y_red =
      ∑ k : Fin n_t, (t k.succ - t k.castSucc) * ‖WithLp.toLp 2 (y_opt k - y_red k)‖ := by rfl

/-- Tensor-Train control error indicator `ℰ_{TT} = |J(u_{red,TT}) - J(u_{red})|`
(eq. `eq:err-tt`). -/
def errTT (J_tt J_red : ℝ) : ℝ := |J_tt - J_red|

/-- Definitional expansion of `errTT`. -/
theorem errTT_def (J_tt J_red : ℝ) : errTT J_tt J_red = |J_tt - J_red| := by rfl

end Section5

/-! ### Section 6: 2D Navier–Stokes Backward-Step Dirichlet Control -/

section Section6

/-- Open backward-facing step domain `((-1, 5) × (0, 1)) ∪ ((0, 5) × (-1, 1))`
(Fig. `fig:backstep`). -/
def nsDomain : Set (ℝ × ℝ) :=
  {ξ | (-1 < ξ.1 ∧ ξ.1 < 5 ∧ 0 < ξ.2 ∧ ξ.2 < 1) ∨
       (0 < ξ.1 ∧ ξ.1 < 5 ∧ -1 < ξ.2 ∧ ξ.2 < 1)}

/-- Inflow boundary segment `Γ_in = {-1} × (0, 1)` (Fig. `fig:backstep`). -/
def nsBdryInflow : Set (ℝ × ℝ) := {ξ | ξ.1 = -1 ∧ 0 < ξ.2 ∧ ξ.2 < 1}

/-- Controlled step boundary segment `Γ_u = {0} × (-1, 0)` (Fig. `fig:backstep`). -/
def nsBdryControl : Set (ℝ × ℝ) := {ξ | ξ.1 = 0 ∧ -1 < ξ.2 ∧ ξ.2 < 0}

/-- Outflow boundary segment `Γ_out = {5} × (-1, 1)` (Fig. `fig:backstep`). -/
def nsBdryOutflow : Set (ℝ × ℝ) := {ξ | ξ.1 = 5 ∧ -1 < ξ.2 ∧ ξ.2 < 1}

/-- Wall boundary `Γ_w` formed by top wall `[-1, 5] × {1}`, step top `[-1, 0] × {0}`, and
bottom wall `[0, 5] × {-1}` (Fig. `fig:backstep`). -/
def nsBdryWall : Set (ℝ × ℝ) :=
  {ξ | (ξ.2 = 1 ∧ -1 ≤ ξ.1 ∧ ξ.1 ≤ 5) ∨ (ξ.2 = 0 ∧ -1 ≤ ξ.1 ∧ ξ.1 ≤ 0) ∨
       (ξ.2 = -1 ∧ 0 ≤ ξ.1 ∧ ξ.1 ≤ 5)}

/-- Definitional expansion of `nsDomain`. -/
theorem nsDomain_def : nsDomain = {ξ : ℝ × ℝ |
    (-1 < ξ.1 ∧ ξ.1 < 5 ∧ 0 < ξ.2 ∧ ξ.2 < 1) ∨
    (0 < ξ.1 ∧ ξ.1 < 5 ∧ -1 < ξ.2 ∧ ξ.2 < 1)} := by rfl

/-- Definitional expansion of `nsBdryInflow`. -/
theorem nsBdryInflow_def :
    nsBdryInflow = {ξ : ℝ × ℝ | ξ.1 = -1 ∧ 0 < ξ.2 ∧ ξ.2 < 1} := by rfl

/-- Definitional expansion of `nsBdryControl`. -/
theorem nsBdryControl_def :
    nsBdryControl = {ξ : ℝ × ℝ | ξ.1 = 0 ∧ -1 < ξ.2 ∧ ξ.2 < 0} := by rfl

/-- Definitional expansion of `nsBdryOutflow`. -/
theorem nsBdryOutflow_def :
    nsBdryOutflow = {ξ : ℝ × ℝ | ξ.1 = 5 ∧ -1 < ξ.2 ∧ ξ.2 < 1} := by rfl

/-- Definitional expansion of `nsBdryWall`. -/
theorem nsBdryWall_def : nsBdryWall = {ξ : ℝ × ℝ |
    (ξ.2 = 1 ∧ -1 ≤ ξ.1 ∧ ξ.1 ≤ 5) ∨ (ξ.2 = 0 ∧ -1 ≤ ξ.1 ∧ ξ.1 ≤ 0) ∨
    (ξ.2 = -1 ∧ 0 ≤ ξ.1 ∧ ξ.1 ≤ 5)} := by rfl

/-- Membership characterization for `nsBdryInflow`. -/
@[simp, grind =]
theorem mem_nsBdryInflow_iff {ξ : ℝ × ℝ} :
    ξ ∈ nsBdryInflow ↔ ξ.1 = -1 ∧ 0 < ξ.2 ∧ ξ.2 < 1 := Iff.rfl

/-- Membership characterization for `nsBdryControl`. -/
@[simp, grind =]
theorem mem_nsBdryControl_iff {ξ : ℝ × ℝ} :
    ξ ∈ nsBdryControl ↔ ξ.1 = 0 ∧ -1 < ξ.2 ∧ ξ.2 < 0 := Iff.rfl

/-- Membership characterization for `nsBdryOutflow`. -/
@[simp, grind =]
theorem mem_nsBdryOutflow_iff {ξ : ℝ × ℝ} :
    ξ ∈ nsBdryOutflow ↔ ξ.1 = 5 ∧ -1 < ξ.2 ∧ ξ.2 < 1 := Iff.rfl

/-- Membership characterization for `nsBdryWall`. -/
@[simp, grind =]
theorem mem_nsBdryWall_iff {ξ : ℝ × ℝ} :
    ξ ∈ nsBdryWall ↔ (ξ.2 = 1 ∧ -1 ≤ ξ.1 ∧ ξ.1 ≤ 5) ∨ (ξ.2 = 0 ∧ -1 ≤ ξ.1 ∧ ξ.1 ≤ 0) ∨
      (ξ.2 = -1 ∧ 0 ≤ ξ.1 ∧ ξ.1 ≤ 5) := Iff.rfl

/-- Mean parabolic inflow profile `ḡ(ξ_2) = 4 ξ_2 (1 - ξ_2)` (eq. `mean_inflow`). -/
def nsMeanInflow (ξ₂ : ℝ) : ℝ := 4 * ξ₂ * (1 - ξ₂)

/-- Definitional expansion of `nsMeanInflow`. -/
theorem nsMeanInflow_def (ξ₂ : ℝ) : nsMeanInflow ξ₂ = 4 * ξ₂ * (1 - ξ₂) := by rfl

/-- Random inflow profile `g(ξ; μ)` from eq. `g_stat` (L926). -/
noncomputable def nsInflow (M : ℕ) (γ : ℝ) (μ : Fin M → ℝ) (ξ₂ : ℝ) : ℝ :=
  nsMeanInflow ξ₂ + (1 / 2 : ℝ) * ∑ k : Fin M,
    ((k.1 + 1 : ℝ) ^ (-γ)) * Real.sin (2 * Real.pi * (k.1 + 1 : ℝ) * ξ₂) * μ k

/-- Definitional expansion of `nsInflow`. -/
theorem nsInflow_def (M : ℕ) (γ : ℝ) (μ : Fin M → ℝ) (ξ₂ : ℝ) :
    nsInflow M γ μ ξ₂ = nsMeanInflow ξ₂ + (1 / 2 : ℝ) * ∑ k : Fin M,
      ((k.1 + 1 : ℝ) ^ (-γ)) * Real.sin (2 * Real.pi * (k.1 + 1 : ℝ) * ξ₂) * μ k := by rfl

/-- Augmented parameter vector `μ̃ = [1, μ_1, ..., μ_M]ᵀ ∈ ℝ^{M + 1}` (L1015). -/
def augParam {M : ℕ} (μ : Fin M → ℝ) : Fin (M + 1) → ℝ := Fin.cons 1 μ

/-- Definitional expansion of `augParam`. -/
theorem augParam_def {M : ℕ} (μ : Fin M → ℝ) : augParam μ = Fin.cons 1 μ := by rfl

/-- Zeroth entry of `augParam` equals `1`. -/
@[simp, grind =]
theorem augParam_zero {M : ℕ} (μ : Fin M → ℝ) : augParam μ 0 = 1 := by rfl

/-- Shifted entry `k.succ` of `augParam` recovers `μ k`. -/
@[simp, grind =]
theorem augParam_succ {M : ℕ} (μ : Fin M → ℝ) (k : Fin M) :
    augParam μ k.succ = μ k := by rfl

/-- Superposition Stokes lifting velocity field `ỹ(μ̃, u) = Ỹ μ̃ + U u` (eq. `eq:ytildemap`). -/
def stokesLift {d_v M : ℕ} (Y_tilde : Matrix (Fin d_v) (Fin (M + 1)) ℝ)
    (U_ctrl : Matrix (Fin d_v) (Fin 2) ℝ) (μ_tilde : Fin (M + 1) → ℝ) (u : Fin 2 → ℝ) :
    Fin d_v → ℝ :=
  Y_tilde *ᵥ μ_tilde + U_ctrl *ᵥ u

/-- Definitional expansion of `stokesLift`. -/
theorem stokesLift_def {d_v M : ℕ} (Y_tilde : Matrix (Fin d_v) (Fin (M + 1)) ℝ)
    (U_ctrl : Matrix (Fin d_v) (Fin 2) ℝ) (μ_tilde : Fin (M + 1) → ℝ) (u : Fin 2 → ℝ) :
    stokesLift Y_tilde U_ctrl μ_tilde u = Y_tilde *ᵥ μ_tilde + U_ctrl *ᵥ u := by rfl

/-- Taylor–Hood `P_2–P_1` semidiscrete Navier–Stokes matrices (Sect. 6.2). -/
@[ext]
structure TaylorHoodNSData (d_v d_p M : ℕ) where
  /-- Velocity mass matrix `E ∈ ℝ^{d_v × d_v}`. -/
  E : Matrix (Fin d_v) (Fin d_v) ℝ
  /-- Velocity stiffness matrix `A ∈ ℝ^{d_v × d_v}`. -/
  A : Matrix (Fin d_v) (Fin d_v) ℝ
  /-- Linear advection operator `v ↦ F(v) ∈ ℝ^{d_v × d_v}`. -/
  F : (Fin d_v → ℝ) →ₗ[ℝ] Matrix (Fin d_v) (Fin d_v) ℝ
  /-- Linear reaction-advection operator `v ↦ F^*(v) ∈ ℝ^{d_v × d_v}`. -/
  Fstar : (Fin d_v → ℝ) →ₗ[ℝ] Matrix (Fin d_v) (Fin d_v) ℝ
  /-- Divergence matrix first component `D_1 ∈ ℝ^{d_p × d_v}`. -/
  D₁ : Matrix (Fin d_p) (Fin d_v) ℝ
  /-- Divergence matrix second component `D_2 ∈ ℝ^{d_p × d_v}`. -/
  D₂ : Matrix (Fin d_p) (Fin d_v) ℝ
  /-- Stokes lifting basis columns `Ỹ = [Ỹ_0 ... Ỹ_M] ∈ ℝ^{d_v × (M+1)}`. -/
  YTilde : Matrix (Fin d_v) (Fin (M + 1)) ℝ
  /-- Control lifting basis columns `U = [U_1 U_2] ∈ ℝ^{d_v × 2}`. -/
  UCtrl : Matrix (Fin d_v) (Fin 2) ℝ
  /-- Control penalty weight `δ > 0`. -/
  δ : ℝ

namespace TaylorHoodNSData

variable {d_v d_p l M : ℕ} (data : TaylorHoodNSData d_v d_p M)

/-- Discrete divergence matrix `D = D_1 + D_2` (L1047). -/
def D : Matrix (Fin d_p) (Fin d_v) ℝ := data.D₁ + data.D₂

/-- Symmetric discrete vorticity matrix `D_vort = (D_2 - D_1)ᵀ (D_2 - D_1)` (L1079). -/
def DVort : Matrix (Fin d_v) (Fin d_v) ℝ := (data.D₂ - data.D₁)ᵀ * (data.D₂ - data.D₁)

/-- Parameterized lifting advection-reaction matrix `C(μ̃)` (L1064). -/
def CMu (μ_tilde : Fin (M + 1) → ℝ) : Matrix (Fin d_v) (Fin d_v) ℝ :=
  ∑ j : Fin (M + 1), μ_tilde j • (data.F (data.YTildeᵀ j) + data.Fstar (data.YTildeᵀ j))

/-- Bilinear state-control coupling vector `F_{yu}(y ⊗ u)` (L1065). -/
def FYuApply (y : Fin d_v → ℝ) (u : Fin 2 → ℝ) : Fin d_v → ℝ :=
  ∑ k : Fin 2, u k • ((data.F (data.UCtrlᵀ k) + data.Fstar (data.UCtrlᵀ k)) *ᵥ y)

/-- Parameterized control input matrix `B(μ̃)` with columns `(A U_k + ∑_j μ̃_j (F(Ỹ_j) U_k +
F(U_k) Ỹ_j))` (L1066). -/
def BMu (μ_tilde : Fin (M + 1) → ℝ) : Matrix (Fin d_v) (Fin 2) ℝ :=
  data.A * data.UCtrl + Matrix.of fun i k ↦
    ∑ j : Fin (M + 1), μ_tilde j *
      ((data.F (data.YTildeᵀ j) *ᵥ data.UCtrlᵀ k +
        data.F (data.UCtrlᵀ k) *ᵥ data.YTildeᵀ j) i)

/-- Quadratic control term `F_{uu}(u ⊗ u)` (L1067). -/
def FUuApply (u : Fin 2 → ℝ) : Fin d_v → ℝ :=
  ∑ j : Fin 2, ∑ k : Fin 2, (u j * u k) • (data.F (data.UCtrlᵀ j) *ᵥ data.UCtrlᵀ k)

/-- Parameterized lifting forcing `f(μ̃) = -A Ỹ μ̃ - ∑_j μ̃_j F(Ỹ_j) Ỹ μ̃` (L1068). -/
def fMu (μ_tilde : Fin (M + 1) → ℝ) : Fin d_v → ℝ :=
  -(data.A *ᵥ (data.YTilde *ᵥ μ_tilde)) -
    ∑ j : Fin (M + 1), μ_tilde j • (data.F (data.YTildeᵀ j) *ᵥ (data.YTilde *ᵥ μ_tilde))

/-- Full lifting forcing `f_0(μ̃, u) = -A ỹ(μ̃, u) - F(ỹ(μ̃, u)) ỹ(μ̃, u)` (L1049). -/
def f0Lift (μ_tilde : Fin (M + 1) → ℝ) (u : Fin 2 → ℝ) : Fin d_v → ℝ :=
  let y_tilde := stokesLift data.YTilde data.UCtrl μ_tilde u;
  -(data.A *ᵥ y_tilde) - data.F y_tilde *ᵥ y_tilde

/-- Reduced mass matrix `E^ℓ = (U^ℓ)ᵀ E U^ℓ` (L1107). -/
def ERed (U_l : Matrix (Fin d_v) (Fin l) ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  U_lᵀ * data.E * U_l

/-- Reduced stiffness matrix `A^ℓ = (U^ℓ)ᵀ A U^ℓ` (L1108). -/
def ARed (U_l : Matrix (Fin d_v) (Fin l) ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  U_lᵀ * data.A * U_l

/-- Reduced parameterized convection matrix `C^ℓ(μ̃)` (L1109). -/
def CRed (U_l : Matrix (Fin d_v) (Fin l) ℝ) (μ_tilde : Fin (M + 1) → ℝ) :
    Matrix (Fin l) (Fin l) ℝ :=
  U_lᵀ * data.CMu μ_tilde * U_l

/-- Reduced bilinear coupling `F_{yu}^ℓ(y^ℓ ⊗ u)` (L1110). -/
def FYuRedApply (U_l : Matrix (Fin d_v) (Fin l) ℝ) (y_l : Fin l → ℝ) (u : Fin 2 → ℝ) :
    Fin l → ℝ :=
  ∑ k : Fin 2, u k • ((U_lᵀ * (data.F (data.UCtrlᵀ k) + data.Fstar (data.UCtrlᵀ k)) * U_l) *ᵥ
    y_l)

/-- Reduced convective matrix `F^ℓ(y^ℓ) = ∑ k, y^ℓ_k (U^ℓ)ᵀ F(U^ℓ_k) U^ℓ` (L1111). -/
def FRed (U_l : Matrix (Fin d_v) (Fin l) ℝ) (y_l : Fin l → ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  ∑ k : Fin l, y_l k • (U_lᵀ * data.F (U_lᵀ k) * U_l)

/-- Reduced control input matrix `B^ℓ(μ̃) = (U^ℓ)ᵀ B(μ̃)` (L1112). -/
def BRed (U_l : Matrix (Fin d_v) (Fin l) ℝ) (μ_tilde : Fin (M + 1) → ℝ) :
    Matrix (Fin l) (Fin 2) ℝ :=
  U_lᵀ * data.BMu μ_tilde

/-- Reduced quadratic control term `F_{uu}^ℓ(u ⊗ u)` (L1113). -/
def FUuRedApply (U_l : Matrix (Fin d_v) (Fin l) ℝ) (u : Fin 2 → ℝ) : Fin l → ℝ :=
  U_lᵀ *ᵥ data.FUuApply u

/-- Reduced forcing `f^ℓ(μ̃) = (U^ℓ)ᵀ f(μ̃)` (L1114). -/
def fRed (U_l : Matrix (Fin d_v) (Fin l) ℝ) (μ_tilde : Fin (M + 1) → ℝ) : Fin l → ℝ :=
  U_lᵀ *ᵥ data.fMu μ_tilde

/-- Full vorticity + control stage cost `yᵀ D_vort y + δ |u|^2` (eq. `disc_cost_NS`). -/
def fullStageCost (y : Fin d_v → ℝ) (u : Fin 2 → ℝ) : ℝ :=
  y ⬝ᵥ (data.DVort *ᵥ y) + data.δ * (u ⬝ᵥ u)

/-- Reduced vorticity matrix `D^ℓ_{vort} = (U^ℓ)ᵀ D_{vort} U^ℓ` (L1123). -/
def DVortRed (U_l : Matrix (Fin d_v) (Fin l) ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  U_lᵀ * data.DVort * U_l

/-- Effective control weight matrix `R = δ I_2 + Uᵀ D_{vort} U` (L1124). -/
def REff : Matrix (Fin 2) (Fin 2) ℝ :=
  data.δ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + data.UCtrlᵀ * data.DVort * data.UCtrl

/-- Reduced inflow-state cross matrix `Y^ℓ_{vort} = Ỹᵀ D_{vort} U^ℓ` (L1125). -/
def YVortRed (U_l : Matrix (Fin d_v) (Fin l) ℝ) : Matrix (Fin (M + 1)) (Fin l) ℝ :=
  data.YTildeᵀ * data.DVort * U_l

/-- Reduced control-state cross matrix `U^ℓ_{vort} = Uᵀ D_{vort} U^ℓ` (L1126). -/
def UVortRed (U_l : Matrix (Fin d_v) (Fin l) ℝ) : Matrix (Fin 2) (Fin l) ℝ :=
  data.UCtrlᵀ * data.DVort * U_l

/-- Shifted reduced stage cost appearing in eq. `red_cost_NS` (L1119), omitting the
`u`-dependent `2 μ̃ᵀ Ỹᵀ D_vort U u` and `μ̃ᵀ Ỹᵀ D_vort Ỹ μ̃` terms. -/
def reducedShiftedStageCost (U_l : Matrix (Fin d_v) (Fin l) ℝ) (μ_tilde : Fin (M + 1) → ℝ)
    (y_l : Fin l → ℝ) (u : Fin 2 → ℝ) : ℝ :=
  y_l ⬝ᵥ (data.DVortRed U_l *ᵥ y_l) + u ⬝ᵥ (data.REff *ᵥ u) +
    2 * (μ_tilde ⬝ᵥ (data.YVortRed U_l *ᵥ y_l)) +
    2 * (u ⬝ᵥ (data.UVortRed U_l *ᵥ y_l))

/-- SDRE reduced state matrix `𝒜^ℓ(y^ℓ) = -(E^ℓ)⁻¹ (A^ℓ + C^ℓ(μ̃) + F^ℓ(y^ℓ))` (L1199). -/
noncomputable def sdreARed (U_l : Matrix (Fin d_v) (Fin l) ℝ) (μ_tilde : Fin (M + 1) → ℝ)
    (y_l : Fin l → ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  -(data.ERed U_l)⁻¹ * (data.ARed U_l + data.CRed U_l μ_tilde + data.FRed U_l y_l)

/-- SDRE reduced input matrix `ℬ^ℓ(y^ℓ)` acting on `u` (L1202). -/
noncomputable def sdreBRed (U_l : Matrix (Fin d_v) (Fin l) ℝ) (μ_tilde : Fin (M + 1) → ℝ)
    (y_l : Fin l → ℝ) : Matrix (Fin l) (Fin 2) ℝ :=
  -(data.ERed U_l)⁻¹ * (Matrix.of (fun i k ↦
    ((U_lᵀ * (data.F (data.UCtrlᵀ k) + data.Fstar (data.UCtrlᵀ k)) * U_l) *ᵥ y_l) i) +
    data.BRed U_l μ_tilde)

/-- Definitional expansion of `TaylorHoodNSData.D`. -/
theorem D_def : data.D = data.D₁ + data.D₂ := by rfl
/-- Definitional expansion of `TaylorHoodNSData.DVort`. -/
theorem D_vort_def : data.DVort = (data.D₂ - data.D₁)ᵀ * (data.D₂ - data.D₁) := by rfl
/-- Definitional expansion of `TaylorHoodNSData.CMu`. -/
theorem C_mu_def (μ_tilde : Fin (M + 1) → ℝ) :
    data.CMu μ_tilde =
      ∑ j : Fin (M + 1), μ_tilde j • (data.F (data.YTildeᵀ j) + data.Fstar (data.YTildeᵀ j)) := by
  rfl
/-- Definitional expansion of `TaylorHoodNSData.FYuApply`. -/
theorem F_yu_apply_def (y : Fin d_v → ℝ) (u : Fin 2 → ℝ) :
    data.FYuApply y u =
      ∑ k : Fin 2, u k • ((data.F (data.UCtrlᵀ k) + data.Fstar (data.UCtrlᵀ k)) *ᵥ y) := by
  rfl
/-- Definitional expansion of `TaylorHoodNSData.BMu`. -/
theorem B_mu_def (μ_tilde : Fin (M + 1) → ℝ) :
    data.BMu μ_tilde = data.A * data.UCtrl + Matrix.of fun i k ↦
      ∑ j : Fin (M + 1), μ_tilde j *
        ((data.F (data.YTildeᵀ j) *ᵥ data.UCtrlᵀ k +
          data.F (data.UCtrlᵀ k) *ᵥ data.YTildeᵀ j) i) := by rfl
/-- Definitional expansion of `TaylorHoodNSData.FUuApply`. -/
theorem F_uu_apply_def (u : Fin 2 → ℝ) :
    data.FUuApply u =
      ∑ j : Fin 2, ∑ k : Fin 2, (u j * u k) • (data.F (data.UCtrlᵀ j) *ᵥ data.UCtrlᵀ k) := by
  rfl
/-- Definitional expansion of `TaylorHoodNSData.fMu`. -/
theorem f_mu_def (μ_tilde : Fin (M + 1) → ℝ) :
    data.fMu μ_tilde = -(data.A *ᵥ (data.YTilde *ᵥ μ_tilde)) -
      ∑ j : Fin (M + 1), μ_tilde j •
        (data.F (data.YTildeᵀ j) *ᵥ (data.YTilde *ᵥ μ_tilde)) := by rfl
/-- Definitional expansion of `TaylorHoodNSData.f0Lift`. -/
theorem f0_lift_def (μ_tilde : Fin (M + 1) → ℝ) (u : Fin 2 → ℝ) :
    data.f0Lift μ_tilde u =
      let y_tilde := stokesLift data.YTilde data.UCtrl μ_tilde u;
      -(data.A *ᵥ y_tilde) - data.F y_tilde *ᵥ y_tilde := by rfl
/-- Definitional expansion of `TaylorHoodNSData.ERed`. -/
theorem E_red_def (U_l : Matrix (Fin d_v) (Fin l) ℝ) :
    data.ERed U_l = U_lᵀ * data.E * U_l := by rfl
/-- Definitional expansion of `TaylorHoodNSData.ARed`. -/
theorem A_red_def (U_l : Matrix (Fin d_v) (Fin l) ℝ) :
    data.ARed U_l = U_lᵀ * data.A * U_l := by rfl
/-- Definitional expansion of `TaylorHoodNSData.CRed`. -/
theorem C_red_def (U_l : Matrix (Fin d_v) (Fin l) ℝ) (μ_tilde : Fin (M + 1) → ℝ) :
    data.CRed U_l μ_tilde = U_lᵀ * data.CMu μ_tilde * U_l := by rfl
/-- Definitional expansion of `TaylorHoodNSData.FYuRedApply`. -/
theorem F_yu_red_apply_def (U_l : Matrix (Fin d_v) (Fin l) ℝ) (y_l : Fin l → ℝ) (u : Fin 2 → ℝ) :
    data.FYuRedApply U_l y_l u =
      ∑ k : Fin 2, u k • ((U_lᵀ * (data.F (data.UCtrlᵀ k) + data.Fstar (data.UCtrlᵀ k)) * U_l)
        *ᵥ y_l) := by rfl
/-- Definitional expansion of `TaylorHoodNSData.FRed`. -/
theorem F_red_def (U_l : Matrix (Fin d_v) (Fin l) ℝ) (y_l : Fin l → ℝ) :
    data.FRed U_l y_l = ∑ k : Fin l, y_l k • (U_lᵀ * data.F (U_lᵀ k) * U_l) := by rfl
/-- Definitional expansion of `TaylorHoodNSData.BRed`. -/
theorem B_red_def (U_l : Matrix (Fin d_v) (Fin l) ℝ) (μ_tilde : Fin (M + 1) → ℝ) :
    data.BRed U_l μ_tilde = U_lᵀ * data.BMu μ_tilde := by rfl
/-- Definitional expansion of `TaylorHoodNSData.FUuRedApply`. -/
theorem F_uu_red_apply_def (U_l : Matrix (Fin d_v) (Fin l) ℝ) (u : Fin 2 → ℝ) :
    data.FUuRedApply U_l u = U_lᵀ *ᵥ data.FUuApply u := by rfl
/-- Definitional expansion of `TaylorHoodNSData.fRed`. -/
theorem f_red_def (U_l : Matrix (Fin d_v) (Fin l) ℝ) (μ_tilde : Fin (M + 1) → ℝ) :
    data.fRed U_l μ_tilde = U_lᵀ *ᵥ data.fMu μ_tilde := by rfl
/-- Definitional expansion of `TaylorHoodNSData.fullStageCost`. -/
theorem fullStageCost_def (y : Fin d_v → ℝ) (u : Fin 2 → ℝ) :
    data.fullStageCost y u = y ⬝ᵥ (data.DVort *ᵥ y) + data.δ * (u ⬝ᵥ u) := by rfl
/-- Definitional expansion of `TaylorHoodNSData.DVortRed`. -/
theorem D_vort_red_def (U_l : Matrix (Fin d_v) (Fin l) ℝ) :
    data.DVortRed U_l = U_lᵀ * data.DVort * U_l := by rfl
/-- Definitional expansion of `TaylorHoodNSData.REff`. -/
theorem R_eff_def :
    data.REff = data.δ • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      data.UCtrlᵀ * data.DVort * data.UCtrl := by rfl
/-- Definitional expansion of `TaylorHoodNSData.YVortRed`. -/
theorem Y_vort_red_def (U_l : Matrix (Fin d_v) (Fin l) ℝ) :
    data.YVortRed U_l = data.YTildeᵀ * data.DVort * U_l := by rfl
/-- Definitional expansion of `TaylorHoodNSData.UVortRed`. -/
theorem U_vort_red_def (U_l : Matrix (Fin d_v) (Fin l) ℝ) :
    data.UVortRed U_l = data.UCtrlᵀ * data.DVort * U_l := by rfl
/-- Definitional expansion of `TaylorHoodNSData.reducedShiftedStageCost`. -/
theorem reducedShiftedStageCost_def (U_l : Matrix (Fin d_v) (Fin l) ℝ)
    (μ_tilde : Fin (M + 1) → ℝ) (y_l : Fin l → ℝ) (u : Fin 2 → ℝ) :
    data.reducedShiftedStageCost U_l μ_tilde y_l u =
      y_l ⬝ᵥ (data.DVortRed U_l *ᵥ y_l) + u ⬝ᵥ (data.REff *ᵥ u) +
      2 * (μ_tilde ⬝ᵥ (data.YVortRed U_l *ᵥ y_l)) +
      2 * (u ⬝ᵥ (data.UVortRed U_l *ᵥ y_l)) := by rfl
/-- Definitional expansion of `TaylorHoodNSData.sdreARed`. -/
theorem sdreA_red_def (U_l : Matrix (Fin d_v) (Fin l) ℝ) (μ_tilde : Fin (M + 1) → ℝ)
    (y_l : Fin l → ℝ) :
    data.sdreARed U_l μ_tilde y_l =
      -(data.ERed U_l)⁻¹ * (data.ARed U_l + data.CRed U_l μ_tilde + data.FRed U_l y_l) := by
  rfl
/-- Definitional expansion of `TaylorHoodNSData.sdreBRed`. -/
theorem sdreB_red_def (U_l : Matrix (Fin d_v) (Fin l) ℝ) (μ_tilde : Fin (M + 1) → ℝ)
    (y_l : Fin l → ℝ) :
    data.sdreBRed U_l μ_tilde y_l = -(data.ERed U_l)⁻¹ * (Matrix.of (fun i k ↦
      ((U_lᵀ * (data.F (data.UCtrlᵀ k) + data.Fstar (data.UCtrlᵀ k)) * U_l) *ᵥ y_l) i) +
      data.BRed U_l μ_tilde) := by rfl

end TaylorHoodNSData

end Section6

end Papers.arxiv_2311_16332
