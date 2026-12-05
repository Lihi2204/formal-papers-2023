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

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Probability.Control.ExitTimeVerification

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Core Definitions for Transition Path Theory and Optimal Control (`arXiv:2305.17112v1`)

Shared definitions and elementary calculus/algebraic APIs for the formalization of
Yuan, Shah, Bentz, and Cameron, *Optimal control for sampling the transition path process
and estimating rates* (`arXiv:2305.17112v1`).

All definitions are built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
`EuclideanSpace ℝ (Fin d)`, `Matrix (Fin d) (Fin r) ℝ`, `gradient`,
`ProbabilityTheory.hessianMatrix`, `ProbabilityTheory.homEllipticOp`,
`ProbabilityTheory.firstExitTime`, `ProbabilityTheory.expectedDiscountedExitCost`,
and `TauCeti.PDE.{partialDeriv, spatialDiv, divMatrix, coordHessianMatrix}`.

## Main declarations

* Domain and diffusion tensor: `transitionRegion`, `diffTensor`, `HasFullColumnRank`,
  `colDivMatrix`, `inner_diffTensor_toEuclideanLin`, `inner_diffTensor_self`.
* Transition path theory operators: `itoGenerator`, `stationaryCurrent`, `adjointGenerator`,
  `timeReversedDrift`, `timeReversedGenerator`, `tppDrift`, `tppGenerator`, `tppAdjointGenerator`,
  `reactiveDensity`, `reactiveCurrent`, `IsCommittorBVP`, `IsBackwardCommittorBVP`.
* Stochastic optimal control objects: `controlledDrift`, `controlRunningCost`,
  `controlledHamiltonian`, `controlledGenerator`, `regExitCost`, `exitCostENN`, `regCommittor`,
  `regOptimalControl`, `optimalControl`, `expectedRegCost`, `expectedCostENN`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_17112

open InnerProductSpace MeasureTheory PaperLib.Analysis.PDE ProbabilityTheory
open scoped ENNReal Gradient Matrix RealInnerProductSpace

variable {d r : ℕ}

/-! ### Transition region, diffusion tensor, and full-column-rank assumption -/

/-- Transition region `Ω_AB = Ω \ (closure A ∪ closure B)` between reactant set `A` and
product set `B` (`OAB`, Section 2.1). -/
def transitionRegion (Ω A B : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Ω \ (closure A ∪ closure B)

theorem transitionRegion_def (Ω A B : Set (EuclideanSpace ℝ (Fin d))) :
    transitionRegion Ω A B = Ω \ (closure A ∪ closure B) := by
  rw [transitionRegion]

@[simp, grind =]
theorem mem_transitionRegion_iff (Ω A B : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ transitionRegion Ω A B ↔ x ∈ Ω ∧ x ∉ closure A ∧ x ∉ closure B := by
  rw [transitionRegion_def, Set.mem_sdiff, Set.mem_union, not_or]

/-- Diffusion covariance tensor `a(x) = σ(x) σ(x)ᵀ ∈ ℝ^{d × d}` associated with a
`d × r` diffusion matrix `σ(x)`. -/
def diffTensor (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  σ x * (σ x)ᵀ

theorem diffTensor_def (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ) :
    diffTensor σ = fun x ↦ σ x * (σ x)ᵀ := by
  ext x i j; rw [diffTensor]

@[simp, grind =]
theorem diffTensor_apply (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    diffTensor σ x = σ x * (σ x)ᵀ := by
  rw [diffTensor]

/-- The diffusion tensor `σ(x) σ(x)ᵀ` is symmetric everywhere. -/
theorem diffTensor_isSymm (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : (diffTensor σ x).IsSymm := by
  rw [Matrix.IsSymm, diffTensor_apply, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem diffTensor_transpose (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : (diffTensor σ x)ᵀ = diffTensor σ x :=
  diffTensor_isSymm σ x

/-- Uniform full-column-rank / bounded singular-value condition on `σ : Ω → ℝ^{d × r}`
(Assumption 3): singular values of `σ(x)` are uniformly bounded below by `c > 0` and above by `C`
on `Ω`. -/
def HasFullColumnRank (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x ∈ Ω, ∀ u : EuclideanSpace ℝ (Fin r),
    c * ‖u‖ ≤ ‖(σ x).toEuclideanLin u‖ ∧ ‖(σ x).toEuclideanLin u‖ ≤ C * ‖u‖

theorem hasFullColumnRank_iff (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    HasFullColumnRank σ Ω ↔
      ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ x ∈ Ω, ∀ u : EuclideanSpace ℝ (Fin r),
        c * ‖u‖ ≤ ‖(σ x).toEuclideanLin u‖ ∧ ‖(σ x).toEuclideanLin u‖ ≤ C * ‖u‖ := by
  rw [HasFullColumnRank]

/-- Under `HasFullColumnRank σ Ω`, `(σ x).toEuclideanLin` is injective at every `x ∈ Ω`. -/
theorem HasFullColumnRank.injective {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hσ : HasFullColumnRank σ Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    Function.Injective (σ x).toEuclideanLin := by
  obtain ⟨c, _, hc, _, hbd⟩ := hσ
  intro u v huv
  have hzero : (σ x).toEuclideanLin (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have hle : c * ‖u - v‖ ≤ 0 := by
    have h := (hbd x hx (u - v)).1
    rwa [hzero, norm_zero] at h
  have hnorm : ‖u - v‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right hle hc) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Column-wise divergence of a matrix field `[div A]_i = ∑_j ∂_j (A_{j i})`, matching
Section 2.1 (`div(σ σᵀ μ)`) and Appendix B (`aux1`). For symmetric matrix fields this coincides
with `TauCeti.PDE.divMatrix`. -/
def colDivMatrix (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  divMatrix (fun y ↦ (A y)ᵀ) x

theorem colDivMatrix_def (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    colDivMatrix A = fun x ↦ divMatrix (fun y ↦ (A y)ᵀ) x := by
  ext x i; rw [colDivMatrix]

@[simp, grind =]
theorem colDivMatrix_apply (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    colDivMatrix A x i = ∑ j : Fin d, partialDeriv j (fun y ↦ A y j i) x := by
  simp [colDivMatrix, divMatrix_apply]

/-- For a pointwise symmetric matrix field, `colDivMatrix` agrees with `TauCeti.PDE.divMatrix`. -/
theorem colDivMatrix_eq_divMatrix {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hsym : ∀ y, (A y)ᵀ = A y) (x : EuclideanSpace ℝ (Fin d)) :
    colDivMatrix A x = divMatrix A x := by
  ext i
  rw [colDivMatrix_apply, divMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfn : (fun y ↦ A y j i) = fun y ↦ A y i j :=
    funext fun y ↦ by rw [← Matrix.transpose_apply (A y) i j, hsym y]
  rw [hfn]

/-- Bridge between `ProbabilityTheory.hessianMatrix` and `TauCeti.PDE.coordHessianMatrix`
at any `C²` point. -/
theorem hessianMatrix_eq_coordHessianMatrix {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) :
    hessianMatrix f x = coordHessianMatrix f x := by
  ext i j
  rw [hessianMatrix_apply, coordHessianMatrix_apply, partialDeriv_apply, partialDeriv_def]
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply h1 (differentiableAt_const _)]
  simp

/-- Key inner-product identity: `⟪v, (σ σᵀ) w⟫ = ⟪σᵀ v, σᵀ w⟫`. -/
theorem inner_diffTensor_toEuclideanLin (σ : Matrix (Fin d) (Fin r) ℝ)
    (v w : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (σ * σᵀ).toEuclideanLin w⟫_ℝ = ⟪σᵀ.toEuclideanLin v, σᵀ.toEuclideanLin w⟫_ℝ := by
  have hcomp : (σ * σᵀ).toEuclideanLin w = σ.toEuclideanLin (σᵀ.toEuclideanLin w) := by
    change Matrix.toLpLin 2 2 (σ * σᵀ) w =
      Matrix.toLpLin 2 2 σ (Matrix.toLpLin 2 2 σᵀ w)
    rw [Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2)]
    rfl
  rw [hcomp, ← LinearMap.adjoint_inner_left]
  have hadj : σ.toEuclideanLin.adjoint = σᵀ.toEuclideanLin := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint σ).symm
  rw [hadj]

/-- Quadratic form of the diffusion tensor: `⟪v, (σ σᵀ) v⟫ = ‖σᵀ v‖²`. -/
theorem inner_diffTensor_self (σ : Matrix (Fin d) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (σ * σᵀ).toEuclideanLin v⟫_ℝ = ‖σᵀ.toEuclideanLin v‖ ^ 2 := by
  rw [inner_diffTensor_toEuclideanLin, real_inner_self_eq_norm_sq]

/-- Kernel equivalence `(σ σᵀ) w = 0 ↔ σᵀ w = 0` for any real matrix `σ`. -/
theorem diffTensor_toEuclideanLin_eq_zero_iff (σ : Matrix (Fin d) (Fin r) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    (σ * σᵀ).toEuclideanLin w = 0 ↔ σᵀ.toEuclideanLin w = 0 := by
  constructor
  · intro h
    have h0 : ‖σᵀ.toEuclideanLin w‖ ^ 2 = 0 := by
      rw [← inner_diffTensor_self, h, inner_zero_right]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · intro h
    change Matrix.toLpLin 2 2 (σ * σᵀ) w = 0
    rw [Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2), LinearMap.comp_apply]
    change Matrix.toLpLin 2 2 σ (σᵀ.toEuclideanLin w) = 0
    rw [h, map_zero]

/-! ### Infinitesimal generator, adjoint, time-reversed generator, and TPT fields -/

/-- Infinitesimal generator `ℒ f(x) = ⟪b(x), ∇f(x)⟫ + (1/2) tr(σ(x) σ(x)ᵀ ∇²f(x))` of the
general Itô SDE `dX_t = b(X_t) dt + σ(X_t) dW_t`, built directly on
`ProbabilityTheory.homEllipticOp` (`eq: generator`, Section 2.1). -/
def itoGenerator (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  homEllipticOp (fun y (_ : Unit) ↦ b y) (fun y _ ↦ σ y) 0 () f x

theorem itoGenerator_def (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    itoGenerator b σ f = fun x ↦
      ⟪b x, gradient f x⟫_ℝ + (1 / 2 : ℝ) * Matrix.trace (diffTensor σ x * hessianMatrix f x) := by
  ext x; simp [itoGenerator, homEllipticOp_apply, diffTensor_apply]

@[simp, grind =]
theorem itoGenerator_apply (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    itoGenerator b σ f x =
      ⟪b x, gradient f x⟫_ℝ + (1 / 2 : ℝ) * Matrix.trace (diffTensor σ x * hessianMatrix f x) := by
  simp [itoGenerator, homEllipticOp_apply, diffTensor_apply]

theorem itoGenerator_const (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    itoGenerator b σ (fun _ ↦ c) x = 0 := by
  simp [itoGenerator]

theorem itoGenerator_smul (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    itoGenerator b σ (c • f) x = c * itoGenerator b σ f x := by
  rw [itoGenerator, homEllipticOp_smul]; rfl

theorem itoGenerator_add (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    itoGenerator b σ (f + g) x = itoGenerator b σ f x + itoGenerator b σ g x := by
  rw [itoGenerator, homEllipticOp_add _ _ _ _ hf hg]; rfl

theorem itoGenerator_sub (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    itoGenerator b σ (f - g) x = itoGenerator b σ f x - itoGenerator b σ g x := by
  rw [itoGenerator, homEllipticOp_sub _ _ _ _ hf hg]; rfl

theorem itoGenerator_neg (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    itoGenerator b σ (-f) x = -itoGenerator b σ f x := by
  rw [itoGenerator, homEllipticOp_neg]; rfl

/-- Stationary probability current `J(x) = b(x) μ(x) - (1/2) div(σ σᵀ μ)(x)` associated with
a density `μ` (Section 2.2 & Appendix B). -/
def stationaryCurrent (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (μ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  μ x • b x - (1 / 2 : ℝ) • colDivMatrix (fun y ↦ μ y • diffTensor σ y) x

theorem stationaryCurrent_def (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (μ : EuclideanSpace ℝ (Fin d) → ℝ) :
    stationaryCurrent b σ μ = fun x ↦
      μ x • b x - (1 / 2 : ℝ) • colDivMatrix (fun y ↦ μ y • diffTensor σ y) x := by
  ext x i; rw [stationaryCurrent]

@[simp, grind =]
theorem stationaryCurrent_apply (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (μ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    stationaryCurrent b σ μ x =
      μ x • b x - (1 / 2 : ℝ) • colDivMatrix (fun y ↦ μ y • diffTensor σ y) x := by
  rw [stationaryCurrent]

/-- Adjoint (Fokker–Planck) operator `ℒ* f = -∇ · (b f - (1/2) div(σ σᵀ f))` (`gen*AB`). -/
def adjointGenerator (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -spatialDiv (stationaryCurrent b σ f) x

theorem adjointGenerator_def (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    adjointGenerator b σ f = fun x ↦ -spatialDiv (stationaryCurrent b σ f) x := by
  ext x; rw [adjointGenerator]

@[simp, grind =]
theorem adjointGenerator_apply (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    adjointGenerator b σ f x = -spatialDiv (stationaryCurrent b σ f) x := by
  rw [adjointGenerator]

/-- Time-reversed drift field `b†(x) = -b(x) + μ(x)⁻¹ div(σ σᵀ μ)(x)` for invariant density `μ`. -/
def timeReversedDrift (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (μ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -b x + (μ x)⁻¹ • colDivMatrix (fun y ↦ μ y • diffTensor σ y) x

theorem timeReversedDrift_def (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (μ : EuclideanSpace ℝ (Fin d) → ℝ) :
    timeReversedDrift b σ μ = fun x ↦
      -b x + (μ x)⁻¹ • colDivMatrix (fun y ↦ μ y • diffTensor σ y) x := by
  ext x i; rw [timeReversedDrift]

@[simp, grind =]
theorem timeReversedDrift_apply (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (μ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    timeReversedDrift b σ μ x =
      -b x + (μ x)⁻¹ • colDivMatrix (fun y ↦ μ y • diffTensor σ y) x := by
  rw [timeReversedDrift]

/-- Infinitesimal generator of the time-reversed process (repaired Eq. 20, Section 2.1):
`ℒ† f(x) = ⟪-b(x) + μ(x)⁻¹ div(σ σᵀ μ)(x), ∇f(x)⟫ + (1/2) tr(σ(x) σ(x)ᵀ ∇²f(x))`. -/
def timeReversedGenerator (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (μ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  itoGenerator (timeReversedDrift b σ μ) σ f x

theorem timeReversedGenerator_def (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (μ : EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    timeReversedGenerator b σ μ f = itoGenerator (timeReversedDrift b σ μ) σ f := by
  ext x; rw [timeReversedGenerator]

@[simp, grind =]
theorem timeReversedGenerator_apply (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (μ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    timeReversedGenerator b σ μ f x =
      ⟪-b x + (μ x)⁻¹ • colDivMatrix (fun y ↦ μ y • diffTensor σ y) x, gradient f x⟫_ℝ +
        (1 / 2 : ℝ) * Matrix.trace (diffTensor σ x * hessianMatrix f x) := by
  simp [timeReversedGenerator, itoGenerator_apply, timeReversedDrift_apply]

/-- Controlled drift `b_v(x) = b(x) + σ(x) σ(x)ᵀ v(x)` (`eq:sde1c`, Section 3.1). -/
def controlledDrift (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  b x + (diffTensor σ x).toEuclideanLin (v x)

theorem controlledDrift_def (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    controlledDrift b σ v = fun x ↦ b x + (diffTensor σ x).toEuclideanLin (v x) := by
  ext x i; rw [controlledDrift]

@[simp, grind =]
theorem controlledDrift_apply (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    controlledDrift b σ v x = b x + (diffTensor σ x).toEuclideanLin (v x) := by
  rw [controlledDrift]

/-- Running control cost `(1/2) ‖σ(x)ᵀ v‖²` (`eq:costfunction`, Section 3.1). -/
def controlRunningCost (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖(σ x)ᵀ.toEuclideanLin v‖ ^ 2

theorem controlRunningCost_def (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ) :
    controlRunningCost σ = fun x v ↦ (1 / 2 : ℝ) * ‖(σ x)ᵀ.toEuclideanLin v‖ ^ 2 := by
  ext x v; rw [controlRunningCost]

@[simp, grind =]
theorem controlRunningCost_apply (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    controlRunningCost σ x v = (1 / 2 : ℝ) * ‖(σ x)ᵀ.toEuclideanLin v‖ ^ 2 := by
  rw [controlRunningCost]

theorem controlRunningCost_nonneg (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) : 0 ≤ controlRunningCost σ x v := by
  rw [controlRunningCost_apply]; positivity

/-- Controlled elliptic Hamiltonian `H(x, v, c) = (1/2) ‖σ(x)ᵀ v‖² + ℒ_v c(x)`, defined directly
via `ProbabilityTheory.ellipticHamiltonian` (`HJB0`, Appendix C Step 3). -/
def controlledHamiltonian (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ellipticHamiltonian (fun y w ↦ b y + (diffTensor σ y).toEuclideanLin w)
    (fun y _ ↦ σ y) (controlRunningCost σ) 0 x v c

theorem controlledHamiltonian_def (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ) :
    controlledHamiltonian b σ =
      ellipticHamiltonian (fun y w ↦ b y + (diffTensor σ y).toEuclideanLin w)
        (fun y _ ↦ σ y) (controlRunningCost σ) 0 := by
  ext x v c; rw [controlledHamiltonian]

@[simp, grind =]
theorem controlledHamiltonian_apply (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d) → ℝ) :
    controlledHamiltonian b σ x v c =
      (1 / 2 : ℝ) * ‖(σ x)ᵀ.toEuclideanLin v‖ ^ 2 +
        ⟪b x + (diffTensor σ x).toEuclideanLin v, gradient c x⟫_ℝ +
        (1 / 2 : ℝ) * Matrix.trace (diffTensor σ x * hessianMatrix c x) := by
  rw [controlledHamiltonian]
  simp [ellipticHamiltonian_apply, homEllipticOp_apply, controlRunningCost_apply,
    diffTensor_apply, add_assoc]

/-- Infinitesimal generator `ℒ_v` of the controlled SDE (`ineq22`, Appendix C Step 3). -/
def controlledGenerator (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  itoGenerator (controlledDrift b σ v) σ f x

theorem controlledGenerator_def (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    controlledGenerator b σ v f = itoGenerator (controlledDrift b σ v) σ f := by
  ext x; rw [controlledGenerator]

@[simp, grind =]
theorem controlledGenerator_apply (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    controlledGenerator b σ v f x =
      itoGenerator b σ f x + ⟪(diffTensor σ x).toEuclideanLin (v x), gradient f x⟫_ℝ := by
  rw [controlledGenerator]
  simp only [itoGenerator_apply, controlledDrift_apply, inner_add_left]
  ring

/-- Optimal control field `v*(x) = ∇(log q⁺)(x)` (`vstar`, Theorem 3.1). -/
def optimalControl (q : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  gradient (fun y ↦ Real.log (q y)) x

theorem optimalControl_def (q : EuclideanSpace ℝ (Fin d) → ℝ) :
    optimalControl q = gradient (fun y ↦ Real.log (q y)) := by
  ext x i; rw [optimalControl]

@[simp, grind =]
theorem optimalControl_apply (q : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    optimalControl q x = gradient (fun y ↦ Real.log (q y)) x := by
  rw [optimalControl]

/-- Transition path process (Doob `h`-transform) drift `b + σ σᵀ ∇ log q⁺` (`sdeB1c`). -/
def tppDrift (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  controlledDrift b σ (optimalControl q) x

theorem tppDrift_def (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) :
    tppDrift b σ q = controlledDrift b σ (optimalControl q) := by
  ext x i; rw [tppDrift]

@[simp, grind =]
theorem tppDrift_apply (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    tppDrift b σ q x = b x + (diffTensor σ x).toEuclideanLin (optimalControl q x) := by
  rw [tppDrift, controlledDrift_apply]

/-- Backward Kolmogorov generator `ℒ_AB` of the transition path process (`genAB`). -/
def tppGenerator (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (q f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  itoGenerator (tppDrift b σ q) σ f x

theorem tppGenerator_def (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (q f : EuclideanSpace ℝ (Fin d) → ℝ) :
    tppGenerator b σ q f = itoGenerator (tppDrift b σ q) σ f := by
  ext x; rw [tppGenerator]

@[simp, grind =]
theorem tppGenerator_apply (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (q f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    tppGenerator b σ q f x = itoGenerator (tppDrift b σ q) σ f x := by
  rw [tppGenerator]

/-- Forward Kolmogorov (Fokker–Planck) operator `ℒ*_AB` of the transition path process
(`gen*AB`). -/
def tppAdjointGenerator (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (q f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  adjointGenerator (tppDrift b σ q) σ f x

theorem tppAdjointGenerator_def (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (q f : EuclideanSpace ℝ (Fin d) → ℝ) :
    tppAdjointGenerator b σ q f = adjointGenerator (tppDrift b σ q) σ f := by
  ext x; rw [tppAdjointGenerator]

@[simp, grind =]
theorem tppAdjointGenerator_apply (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (q f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    tppAdjointGenerator b σ q f x = adjointGenerator (tppDrift b σ q) σ f x := by
  rw [tppAdjointGenerator]

/-- Reactive trajectory probability density `μ_AB = μ q⁺ q⁻` (`muAB`, Section 2.1). -/
def reactiveDensity (μ qPlus qMinus : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  μ x * qPlus x * qMinus x

theorem reactiveDensity_def (μ qPlus qMinus : EuclideanSpace ℝ (Fin d) → ℝ) :
    reactiveDensity μ qPlus qMinus = fun x ↦ μ x * qPlus x * qMinus x := by
  ext x; rw [reactiveDensity]

@[simp, grind =]
theorem reactiveDensity_apply (μ qPlus qMinus : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    reactiveDensity μ qPlus qMinus x = μ x * qPlus x * qMinus x := by
  rw [reactiveDensity]

/-- Reactive probability current (`JAB`, Section 2.2 & Appendix B):
`J_AB = J q⁺ q⁻ + (1/2) μ σ σᵀ (q⁻ ∇q⁺ - q⁺ ∇q⁻)`. -/
def reactiveCurrent (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (μ qPlus qMinus : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (qPlus x * qMinus x) • stationaryCurrent b σ μ x +
    ((1 / 2 : ℝ) * μ x) •
      (diffTensor σ x).toEuclideanLin (qMinus x • gradient qPlus x - qPlus x • gradient qMinus x)

theorem reactiveCurrent_def (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (μ qPlus qMinus : EuclideanSpace ℝ (Fin d) → ℝ) :
    reactiveCurrent b σ μ qPlus qMinus = fun x ↦
      (qPlus x * qMinus x) • stationaryCurrent b σ μ x +
        ((1 / 2 : ℝ) * μ x) •
          (diffTensor σ x).toEuclideanLin
            (qMinus x • gradient qPlus x - qPlus x • gradient qMinus x) := by
  ext x i; rw [reactiveCurrent]

@[simp, grind =]
theorem reactiveCurrent_apply (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (μ qPlus qMinus : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    reactiveCurrent b σ μ qPlus qMinus x =
      (qPlus x * qMinus x) • stationaryCurrent b σ μ x +
        ((1 / 2 : ℝ) * μ x) •
          (diffTensor σ x).toEuclideanLin
            (qMinus x • gradient qPlus x - qPlus x • gradient qMinus x) := by
  rw [reactiveCurrent]

/-! ### Committor BVP predicates, regularization, and optimal control cost functionals -/

/-- Forward committor boundary value problem (`eg:commproblem`, Section 2.1):
`ℒ q⁺ = 0` on `Ω_AB`, `q⁺ = 0` on `∂A`, `q⁺ = 1` on `∂B`, and homogeneous Neumann condition
along a prescribed outer normal field `n` on `∂Ω`. -/
def IsCommittorBVP (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (Ω A B : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x ∈ transitionRegion Ω A B, itoGenerator b σ q x = 0) ∧
  (∀ x ∈ frontier A, q x = 0) ∧
  (∀ x ∈ frontier B, q x = 1) ∧
  (∀ x ∈ frontier Ω, ⟪n x, gradient q x⟫_ℝ = 0)

@[simp, grind =]
theorem isCommittorBVP_iff (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (Ω A B : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsCommittorBVP b σ Ω A B n q ↔
      (∀ x ∈ transitionRegion Ω A B, itoGenerator b σ q x = 0) ∧
      (∀ x ∈ frontier A, q x = 0) ∧
      (∀ x ∈ frontier B, q x = 1) ∧
      (∀ x ∈ frontier Ω, ⟪n x, gradient q x⟫_ℝ = 0) := by
  rw [IsCommittorBVP]

/-- Backward committor boundary value problem (`eg:commproblem`, Section 2.1):
`ℒ† q⁻ = 0` on `Ω_AB`, `q⁻ = 1` on `∂A`, `q⁻ = 0` on `∂B`, and homogeneous Neumann condition
along `n` on `∂Ω`. -/
def IsBackwardCommittorBVP (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (μ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω A B : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x ∈ transitionRegion Ω A B, timeReversedGenerator b σ μ q x = 0) ∧
  (∀ x ∈ frontier A, q x = 1) ∧
  (∀ x ∈ frontier B, q x = 0) ∧
  (∀ x ∈ frontier Ω, ⟪n x, gradient q x⟫_ℝ = 0)

@[simp, grind =]
theorem isBackwardCommittorBVP_iff (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (μ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω A B : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsBackwardCommittorBVP b σ μ Ω A B n q ↔
      (∀ x ∈ transitionRegion Ω A B, timeReversedGenerator b σ μ q x = 0) ∧
      (∀ x ∈ frontier A, q x = 1) ∧
      (∀ x ∈ frontier B, q x = 0) ∧
      (∀ x ∈ frontier Ω, ⟪n x, gradient q x⟫_ℝ = 0) := by
  rw [IsBackwardCommittorBVP]

/-- Regularized finite exit cost `g_N(x) = N` on `closure A` and `0` elsewhere
(`eq:exitcost1`, Appendix C Step 1). -/
def regExitCost (A : Set (EuclideanSpace ℝ (Fin d))) (N : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  by classical exact if x ∈ closure A then N else 0

theorem regExitCost_def (A : Set (EuclideanSpace ℝ (Fin d))) (N : ℝ) :
    regExitCost A N = fun x ↦ by classical exact if x ∈ closure A then N else 0 := by
  ext x; rw [regExitCost]

@[simp, grind =]
theorem regExitCost_of_mem (A : Set (EuclideanSpace ℝ (Fin d))) (N : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure A) :
    regExitCost A N x = N := by
  classical simp [regExitCost, hx]

@[simp, grind =]
theorem regExitCost_of_notMem (A : Set (EuclideanSpace ℝ (Fin d))) (N : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ closure A) :
    regExitCost A N x = 0 := by
  classical simp [regExitCost, hx]

/-- Extended unregularized exit cost `g(x) = +∞` on `closure A` and `0` elsewhere
(`eq:exitcost`, Section 3.1). -/
def exitCostENN (A : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  by classical exact if x ∈ closure A then ⊤ else 0

theorem exitCostENN_def (A : Set (EuclideanSpace ℝ (Fin d))) :
    exitCostENN A = fun x ↦ by classical exact if x ∈ closure A then ⊤ else 0 := by
  ext x; rw [exitCostENN]

@[simp, grind =]
theorem exitCostENN_of_mem (A : Set (EuclideanSpace ℝ (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure A) :
    exitCostENN A x = ⊤ := by
  classical simp [exitCostENN, hx]

@[simp, grind =]
theorem exitCostENN_of_notMem (A : Set (EuclideanSpace ℝ (Fin d)))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ closure A) :
    exitCostENN A x = 0 := by
  classical simp [exitCostENN, hx]

/-- Regularized forward committor `q_N⁺(x) = q⁺(x) + (1 - q⁺(x)) e^{-N}`
(`commNcomm`, Appendix C Step 1). -/
def regCommittor (q : EuclideanSpace ℝ (Fin d) → ℝ) (N : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  q x + (1 - q x) * Real.exp (-N)

theorem regCommittor_def (q : EuclideanSpace ℝ (Fin d) → ℝ) (N : ℝ) :
    regCommittor q N = fun x ↦ q x + (1 - q x) * Real.exp (-N) := by
  ext x; rw [regCommittor]

@[simp, grind =]
theorem regCommittor_apply (q : EuclideanSpace ℝ (Fin d) → ℝ) (N : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    regCommittor q N x = q x + (1 - q x) * Real.exp (-N) := by
  rw [regCommittor]

/-- Regularized optimal control `v_N*(x) = ∇(log q_N⁺)(x)` (`vstarN1`, Appendix C Step 4). -/
def regOptimalControl (q : EuclideanSpace ℝ (Fin d) → ℝ) (N : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  optimalControl (regCommittor q N) x

theorem regOptimalControl_def (q : EuclideanSpace ℝ (Fin d) → ℝ) (N : ℝ) :
    regOptimalControl q N = optimalControl (regCommittor q N) := by
  ext x i; rw [regOptimalControl]

@[simp, grind =]
theorem regOptimalControl_apply (q : EuclideanSpace ℝ (Fin d) → ℝ) (N : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    regOptimalControl q N x = gradient (fun y ↦ Real.log (regCommittor q N y)) x := by
  rw [regOptimalControl, optimalControl_apply]

/-- Expected regularized control cost `C_x[N; v]`, expressed directly through
`ProbabilityTheory.expectedDiscountedExitCost` with discount rate `γ = 0`. -/
def expectedRegCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (N : ℝ)
    (Y : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (τ : Ω → ℝ≥0∞) : ℝ :=
  expectedDiscountedExitCost P (controlRunningCost σ) (regExitCost A N) 0 Y v τ

theorem expectedRegCost_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (N : ℝ)
    (Y : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (τ : Ω → ℝ≥0∞) :
    expectedRegCost P σ A N Y v τ =
      expectedDiscountedExitCost P (controlRunningCost σ) (regExitCost A N) 0 Y v τ := by
  rw [expectedRegCost]

/-- Extended (`ℝ≥0∞`-valued) unregularized control cost functional `C_x[v]` (`eq:costfunction`,
Section 3.1) with Lebesgue running-cost integral and infinite exit penalty `g = +∞` on `closure A`
and `0` on `closure B`. -/
def expectedCostENN {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d)))
    (Y : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (τ : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, ((∫⁻ s in exitInterval τ ω, ENNReal.ofReal (controlRunningCost σ (Y s ω) (v s ω))) +
    if τ ω ≠ ⊤ then exitCostENN A (Y (τ ω).toReal ω) else 0) ∂P

theorem expectedCostENN_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d)))
    (Y : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (v : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (τ : Ω → ℝ≥0∞) :
    expectedCostENN P σ A Y v τ =
      ∫⁻ ω, ((∫⁻ s in exitInterval τ ω, ENNReal.ofReal (controlRunningCost σ (Y s ω) (v s ω))) +
        if τ ω ≠ ⊤ then exitCostENN A (Y (τ ω).toReal ω) else 0) ∂P := by
  rw [expectedCostENN]

end Papers.arxiv_2305_17112

end
end
