module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shankar A. Deka, Sriram S. K. S. Narayanan, Umesh Vaidya,
"Path-Integral Formula for Computing Koopman Eigenfunctions",
arXiv:2307.06805, https://arxiv.org/abs/2307.06805.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2307_06805.PathIntegral

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Physics-Informed Learning Losses, Quadratic Koopman Lyapunov Functions, and Analytical Examples

This module formalizes Sections III-B and IV of Deka, Narayanan, and Vaidya (arXiv:2307.06805),
providing concrete intended-domain instantiations of the path-integral theorems:

1. **Supervised path-integral and PDE-regularization loss functionals** (Section III-B,
   Equations `(21)`–`(22)`):
   `Papers.arxiv_2307_06805.KoopmanPathIntegral.supervisedPathLoss`,
   `Papers.arxiv_2307_06805.KoopmanPathIntegral.pdeResidual`,
   `Papers.arxiv_2307_06805.KoopmanPathIntegral.pdeRegularizationLoss`, nonnegativity,
   absence of the trivial zero solution (`ĥ ≡ 0` fails the PDE whenever `w(f_n(x)) ≠ 0`), and
   vanishing of the PDE regularization loss on exact PDE solutions.
2. **Quadratic Lyapunov function from Koopman eigenfunctions** (Section IV, Duffing application):
   given real-valued (or real-Jordan-block) Koopman eigenfunctions `Φ : E → (ι → ℝ)` satisfying
   `(DΦ(x))(f(x)) = Λ *ᵥ Φ(x)` and a symmetric positive-definite matrix `P` solving the continuous
   Lyapunov inequality `-(Λᵀ * P + P * Λ)` positive definite, `V(x) = Φ(x) ⬝ᵥ (P *ᵥ Φ(x))` is
   strictly positive away from `Φ(x) = 0` and strictly decreasing along non-equilibrium
   trajectories (`d/dt V(s_t(x)) = Φ(s_t(x)) ⬝ᵥ ((Λᵀ * P + P * Λ) *ᵥ Φ(s_t(x))) < 0`).
3. **Analytical Example 1** (`x' = α (x - x³)` on `(-1, 1)`): explicit global two-sided flow
   `s_t(x) = x / √(x² + (1 - x²) e^{-2 α t})`, exact principal eigenfunction
   `φ(x) = x / √(1 - x²)`, verification of all hypotheses of Theorem 3 (`α = -1`, Hurwitz stable)
   and repaired Corollary 1 (`α = 1`, anti-stable), and exact path-integral identities on `(-1, 1)`.
4. **Analytical Example 2** (Bollt et al. 2018 2D polynomial saddle system): verification that the
   printed equation for `x₂'` contains a typographical extra factor `x₂` (`x₁² x₂` vs `x₁² - x₂`),
   and proof that the repaired polynomial system has exact global polynomial Koopman eigenfunctions
   `φ₁(x) = x₁ - x₂²` and `φ₂(x) = -x₁² + x₂ + 2 x₁ x₂² - x₂⁴` at any `(λ₁, λ₂)` (including the
   saddle `λ₁ = -1, λ₂ = 3`).

## Main declarations

- `Papers.arxiv_2307_06805.KoopmanPathIntegral.supervisedPathLoss`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.pdeResidual`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.pdeRegularizationLoss`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.pdeResidual_zero_ne_zero_of_nonlinear`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.pdeRegularizationLoss_eq_zero_of_isPrincipalPDE`.
- `Papers.arxiv_2307_06805.KoopmanPathIntegral.koopmanLyapunov`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.koopmanLyapunov_pos`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.hasDerivWithinAt_koopmanLyapunov`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.deriv_koopmanLyapunov_neg`.
- `Papers.arxiv_2307_06805.KoopmanPathIntegral.cubicVecField`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.cubicFlow`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.cubicEigenfun`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.cubicNonlinearPart`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.isFlowOf_cubicFlow`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.isKoopmanGenEigenfunction_cubicEigenfun`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.cubicEigenfun_eq_forwardPathIntegral`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.cubicEigenfun_eq_backwardPathIntegral`.
- `Papers.arxiv_2307_06805.KoopmanPathIntegral.bolltSaddlePaperVecField`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.bolltSaddleVecField`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.bolltPhi1`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.bolltPhi2`,
  `KoopmanPathIntegral.not_isKoopmanGenEigenfunction_bolltSaddlePaperVecField`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.isKoopmanGenEigenfunction_bolltPhi1`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.isKoopmanGenEigenfunction_bolltPhi2`.

## Source correspondence

Corresponds to Sections III-B and IV of Deka, Narayanan, and Vaidya (arXiv:2307.06805v1):
- Equations (21)–(22): `Papers.arxiv_2307_06805.KoopmanPathIntegral.supervisedPathLoss`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.pdeResidual`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.pdeRegularizationLoss`.
- Section IV, Analytical Example 1: `Papers.arxiv_2307_06805.KoopmanPathIntegral.cubicVecField`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.cubicFlow`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.cubicEigenfun`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.cubicEigenfun_eq_forwardPathIntegral`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.cubicEigenfun_eq_backwardPathIntegral`.
- Section IV, Analytical Example 2:
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.bolltSaddleVecField`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.bolltPhi1`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.bolltPhi2` (see `README.md#formalization-notes` for
  the typographical slip in the printed `x₂'` component).
- Section IV, Duffing Lyapunov construction:
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.koopmanLyapunov`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.hasDerivWithinAt_koopmanLyapunov`,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.deriv_koopmanLyapunov_neg`.
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2307_06805.KoopmanPathIntegral

/-! ### 1. Section III-B: Supervised Path-Integral and PDE-Regularization Losses -/

section LearningLosses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise PDE residual `(Dĥ(x))(f(x)) - lam * ĥ(x) + w(f_n(x))` of a candidate approximation
`ĥ : E → ℂ` to the nonlinear part of a principal Koopman eigenfunction. -/
noncomputable def pdeResidual (f : E → E) (A : E →L[ℝ] E) (lam : ℂ) (w : E →L[ℝ] ℂ)
    (h_hat : E → ℂ) (x : E) : ℂ :=
  fderiv ℝ h_hat x (f x) - lam * h_hat x + w (nonlinearPart f A x)

/-- Definitional expansion of `KoopmanPathIntegral.pdeResidual`. -/
lemma pdeResidual_def (f : E → E) (A : E →L[ℝ] E) (lam : ℂ) (w : E →L[ℝ] ℂ)
    (h_hat : E → ℂ) (x : E) :
    pdeResidual f A lam w h_hat x =
      fderiv ℝ h_hat x (f x) - lam * h_hat x + w (nonlinearPart f A x) := rfl

/-- Pointwise evaluation of `KoopmanPathIntegral.pdeResidual`. -/
@[simp, grind =]
lemma pdeResidual_apply (f : E → E) (A : E →L[ℝ] E) (lam : ℂ) (w : E →L[ℝ] ℂ)
    (h_hat : E → ℂ) (x : E) :
    pdeResidual f A lam w h_hat x =
      fderiv ℝ h_hat x (f x) - lam * h_hat x + w (nonlinearPart f A x) := rfl

/-- The PDE residual vanishes on `X` if and only if `h_hat` satisfies `IsPrincipalPDE`. -/
theorem forall_pdeResidual_eq_zero_iff {f : E → E} {X : Set E} {A : E →L[ℝ] E} {lam : ℂ}
    {w : E →L[ℝ] ℂ} {h_hat : E → ℂ} :
    (∀ x ∈ X, pdeResidual f A lam w h_hat x = 0) ↔ IsPrincipalPDE f X A lam w h_hat := Iff.rfl

/-- **Absence of the trivial zero solution**: whenever `w(f_n(x)) ≠ 0` at some `x ∈ X`, the
identically zero approximation `ĥ ≡ 0` has nonzero PDE residual at `x`. -/
theorem pdeResidual_zero_ne_zero_of_nonlinear {f : E → E} {A : E →L[ℝ] E} {lam : ℂ}
    {w : E →L[ℝ] ℂ} {x : E} (hne : w (nonlinearPart f A x) ≠ 0) :
    pdeResidual f A lam w (0 : E → ℂ) x ≠ 0 := by
  simpa [pdeResidual_apply] using hne

/-- Expected supervised path-integral loss `𝔼_{(x, z) ∼ μ} [‖z - w(x) - ĥ(x)‖]` over a data
distribution `μ` on `E × ℂ`. -/
noncomputable def supervisedPathLoss [MeasurableSpace E] (μ : Measure (E × ℂ)) (w : E →L[ℝ] ℂ)
    (h_hat : E → ℂ) : ℝ :=
  ∫ p : E × ℂ, ‖p.2 - w p.1 - h_hat p.1‖ ∂μ

/-- Definitional expansion of `KoopmanPathIntegral.supervisedPathLoss`. -/
lemma supervisedPathLoss_def [MeasurableSpace E] (μ : Measure (E × ℂ)) (w : E →L[ℝ] ℂ)
    (h_hat : E → ℂ) :
    supervisedPathLoss μ w h_hat = ∫ p : E × ℂ, ‖p.2 - w p.1 - h_hat p.1‖ ∂μ := rfl

/-- Nonnegativity of `KoopmanPathIntegral.supervisedPathLoss`. -/
theorem supervisedPathLoss_nonneg [MeasurableSpace E] (μ : Measure (E × ℂ)) (w : E →L[ℝ] ℂ)
    (h_hat : E → ℂ) : 0 ≤ supervisedPathLoss μ w h_hat :=
  integral_nonneg fun _ ↦ norm_nonneg _

/-- Expected physics-informed PDE regularization loss
`𝔼_{x ∼ ν} [‖(Dĥ(x))(f(x)) - lam * ĥ(x) + w(f_n(x))‖]` over a state-space measure `ν`. -/
noncomputable def pdeRegularizationLoss [MeasurableSpace E] (ν : Measure E) (f : E → E)
    (A : E →L[ℝ] E) (lam : ℂ) (w : E →L[ℝ] ℂ) (h_hat : E → ℂ) : ℝ :=
  ∫ x : E, ‖pdeResidual f A lam w h_hat x‖ ∂ν

/-- Definitional expansion of `KoopmanPathIntegral.pdeRegularizationLoss`. -/
lemma pdeRegularizationLoss_def [MeasurableSpace E] (ν : Measure E) (f : E → E)
    (A : E →L[ℝ] E) (lam : ℂ) (w : E →L[ℝ] ℂ) (h_hat : E → ℂ) :
    pdeRegularizationLoss ν f A lam w h_hat = ∫ x : E, ‖pdeResidual f A lam w h_hat x‖ ∂ν := rfl

/-- Nonnegativity of `KoopmanPathIntegral.pdeRegularizationLoss`. -/
theorem pdeRegularizationLoss_nonneg [MeasurableSpace E] (ν : Measure E) (f : E → E)
    (A : E →L[ℝ] E) (lam : ℂ) (w : E →L[ℝ] ℂ) (h_hat : E → ℂ) :
    0 ≤ pdeRegularizationLoss ν f A lam w h_hat :=
  integral_nonneg fun _ ↦ norm_nonneg _

/-- Every exact solution of the principal PDE on `Set.univ` achieves zero PDE regularization loss
under any measure `ν`. -/
theorem pdeRegularizationLoss_eq_zero_of_isPrincipalPDE [MeasurableSpace E] (ν : Measure E)
    {f : E → E} {A : E →L[ℝ] E} {lam : ℂ} {w : E →L[ℝ] ℂ} {h_hat : E → ℂ}
    (hpde : IsPrincipalPDE f univ A lam w h_hat) :
    pdeRegularizationLoss ν f A lam w h_hat = 0 := by
  rw [pdeRegularizationLoss_def]
  have hzero : (fun x : E ↦ ‖pdeResidual f A lam w h_hat x‖) = fun _ ↦ (0 : ℝ) := by
    ext x
    have hx : pdeResidual f A lam w h_hat x = 0 := hpde x (mem_univ x)
    rw [hx, norm_zero]
  rw [hzero, integral_const, smul_zero]

end LearningLosses

/-! ### 2. Quadratic Lyapunov Function from Koopman Eigenfunctions -/

section KoopmanLyapunovDefs

variable {X_type ι : Type*} [Fintype ι]

/-- Quadratic Lyapunov candidate `V(x) = Φ(x)ᵀ P Φ(x)` constructed from a vector of real-valued
Koopman eigenfunctions `Φ : X_type → (ι → ℝ)` and a matrix `P : Matrix ι ι ℝ`. -/
def koopmanLyapunov (Φ : X_type → (ι → ℝ)) (P : Matrix ι ι ℝ) (x : X_type) : ℝ :=
  Φ x ⬝ᵥ (P *ᵥ Φ x)

/-- Definitional expansion of `KoopmanPathIntegral.koopmanLyapunov`. -/
lemma koopmanLyapunov_def (Φ : X_type → (ι → ℝ)) (P : Matrix ι ι ℝ) (x : X_type) :
    koopmanLyapunov Φ P x = Φ x ⬝ᵥ (P *ᵥ Φ x) := rfl

/-- Pointwise evaluation of `KoopmanPathIntegral.koopmanLyapunov`. -/
@[simp, grind =]
lemma koopmanLyapunov_apply (Φ : X_type → (ι → ℝ)) (P : Matrix ι ι ℝ) (x : X_type) :
    koopmanLyapunov Φ P x = Φ x ⬝ᵥ (P *ᵥ Φ x) := rfl

/-- When `P` is positive definite, `koopmanLyapunov Φ P x > 0` whenever `Φ x ≠ 0`. -/
theorem koopmanLyapunov_pos {Φ : X_type → (ι → ℝ)} {P : Matrix ι ι ℝ} (hP : P.PosDef)
    {x : X_type} (hΦx : Φ x ≠ 0) : 0 < koopmanLyapunov Φ P x := by
  simpa only [koopmanLyapunov_apply, star_trivial] using hP.dotProduct_mulVec_pos hΦx

/-- Strict Lyapunov decrease: when `-(Λᵀ * P + P * Λ)` is positive definite and `Φ(y) ≠ 0`,
the orbital derivative `Φ(y) ⬝ᵥ ((Λᵀ * P + P * Λ) *ᵥ Φ(y))` is strictly negative. -/
theorem deriv_koopmanLyapunov_neg {Φ : X_type → (ι → ℝ)} {Λ P : Matrix ι ι ℝ}
    (hLyap : (-(Λᵀ * P + P * Λ)).PosDef) {y : X_type} (hΦy : Φ y ≠ 0) :
    Φ y ⬝ᵥ ((Λᵀ * P + P * Λ) *ᵥ Φ y) < 0 := by
  have hpos : 0 < Φ y ⬝ᵥ ((-(Λᵀ * P + P * Λ)) *ᵥ Φ y) := by
    simpa only [star_trivial] using hLyap.dotProduct_mulVec_pos hΦy
  rw [Matrix.neg_mulVec, dotProduct_neg] at hpos
  linarith

end KoopmanLyapunovDefs

section KoopmanLyapunovDeriv

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- Trajectory time-derivative of `V(x) = Φ(x)ᵀ P Φ(x)`: if `(DΦ(x))(f(x)) = Λ *ᵥ Φ(x)` on `X`,
then along any forward flow `s` of `f` on `X`,
`d/dt V(s_t(x)) = Φ(s_t(x)) ⬝ᵥ ((Λᵀ * P + P * Λ) *ᵥ Φ(s_t(x)))`. -/
theorem hasDerivWithinAt_koopmanLyapunov {f : E → E} {X : Set E}
    {s : ℝ → E → E} (hs : IsForwardFlowOf f X s) {Φ : E → (ι → ℝ)}
    (hΦ_diff : ∀ x ∈ X, DifferentiableAt ℝ Φ x)
    {Λ P : Matrix ι ι ℝ}
    (hΦ_eig : ∀ x ∈ X, fderiv ℝ Φ x (f x) = Λ *ᵥ Φ x)
    {x : E} (hx : x ∈ X) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ koopmanLyapunov Φ P (s τ x))
      (Φ (s t x) ⬝ᵥ ((Λᵀ * P + P * Λ) *ᵥ Φ (s t x))) (Ici 0) t := by
  have hst : s t x ∈ X := hs.mapsTo hx ht
  have hΦs : HasDerivWithinAt (fun τ ↦ Φ (s τ x)) (Λ *ᵥ Φ (s t x)) (Ici 0) t := by
    have hc := (hΦ_diff (s t x) hst).hasFDerivAt.comp_hasDerivWithinAt t (hs.hasDerivWithinAt hx ht)
    simpa only [Function.comp_def, hΦ_eig (s t x) hst] using hc
  have hcoord : ∀ i : ι, HasDerivWithinAt (fun τ ↦ Φ (s τ x) i) ((Λ *ᵥ Φ (s t x)) i) (Ici 0) t :=
    fun i ↦ by
      let πi : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i
      simpa only [Function.comp_def, πi, ContinuousLinearMap.proj_apply] using
        πi.hasFDerivAt.comp_hasDerivWithinAt t hΦs
  have hPcoord : ∀ i : ι,
      HasDerivWithinAt (fun τ ↦ (P *ᵥ Φ (s τ x)) i) ((P *ᵥ (Λ *ᵥ Φ (s t x))) i) (Ici 0) t :=
    fun i ↦ by
      have hsum : HasDerivWithinAt (fun τ ↦ ∑ j : ι, P i j * Φ (s τ x) j)
          (∑ j : ι, P i j * (Λ *ᵥ Φ (s t x)) j) (Ici 0) t :=
        HasDerivWithinAt.fun_sum fun j _ ↦ (hcoord j).const_mul (P i j)
      simpa only [Matrix.mulVec, dotProduct] using hsum
  have hdot : HasDerivWithinAt (fun τ ↦ ∑ i : ι, Φ (s τ x) i * (P *ᵥ Φ (s τ x)) i)
      (∑ i : ι, ((Λ *ᵥ Φ (s t x)) i * (P *ᵥ Φ (s t x)) i +
        Φ (s t x) i * (P *ᵥ (Λ *ᵥ Φ (s t x))) i)) (Ici 0) t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ (hcoord i).mul (hPcoord i)
  refine (hdot.congr (fun _ _ ↦ rfl) rfl).congr_deriv ?_
  set v : ι → ℝ := Φ (s t x)
  rw [Finset.sum_add_distrib]
  change (Λ *ᵥ v) ⬝ᵥ (P *ᵥ v) + v ⬝ᵥ (P *ᵥ (Λ *ᵥ v)) = v ⬝ᵥ ((Λᵀ * P + P * Λ) *ᵥ v)
  rw [Matrix.add_mulVec, dotProduct_add]
  have hL : (Λ *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ ((Λᵀ * P) *ᵥ v) := by
    calc (Λ *ᵥ v) ⬝ᵥ (P *ᵥ v)
        = (v ᵥ* Λᵀ) ⬝ᵥ (P *ᵥ v) := by rw [Matrix.vecMul_transpose]
      _ = v ⬝ᵥ (Λᵀ *ᵥ (P *ᵥ v)) := by rw [← Matrix.dotProduct_mulVec]
      _ = v ⬝ᵥ ((Λᵀ * P) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
  have hR : v ⬝ᵥ (P *ᵥ (Λ *ᵥ v)) = v ⬝ᵥ ((P * Λ) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
  rw [hL, hR]

end KoopmanLyapunovDeriv

/-! ### 3. Analytical Cubic System `x' = α (x - x³)` on `(-1, 1)` -/

section AnalyticalExample1

/-- Vector field `f_α(x) = α (x - x³)` on `ℝ`. -/
def cubicVecField (α x : ℝ) : ℝ := α * (x - x ^ 3)

/-- Definitional expansion of `KoopmanPathIntegral.cubicVecField`. -/
lemma cubicVecField_def (α x : ℝ) : cubicVecField α x = α * (x - x ^ 3) := rfl

/-- Pointwise evaluation of `KoopmanPathIntegral.cubicVecField`. -/
@[simp, grind =]
lemma cubicVecField_apply (α x : ℝ) : cubicVecField α x = α * (x - x ^ 3) := rfl

/-- Exact global flow `s_t(x) = x / √(x² + (1 - x²) e^{-2 α t})` of `x' = α (x - x³)` on
`(-1, 1)`. -/
noncomputable def cubicFlow (α t x : ℝ) : ℝ :=
  x / Real.sqrt (x ^ 2 + (1 - x ^ 2) * Real.exp (-2 * α * t))

/-- Definitional expansion of `KoopmanPathIntegral.cubicFlow`. -/
lemma cubicFlow_def (α t x : ℝ) :
    cubicFlow α t x = x / Real.sqrt (x ^ 2 + (1 - x ^ 2) * Real.exp (-2 * α * t)) := rfl

/-- Pointwise evaluation of `KoopmanPathIntegral.cubicFlow`. -/
@[simp, grind =]
lemma cubicFlow_apply (α t x : ℝ) :
    cubicFlow α t x = x / Real.sqrt (x ^ 2 + (1 - x ^ 2) * Real.exp (-2 * α * t)) := rfl

/-- Principal Koopman eigenfunction `φ(x) = (x / √(1 - x²) : ℂ)` of `x' = α (x - x³)` on
`(-1, 1)`. -/
noncomputable def cubicEigenfun (x : ℝ) : ℂ :=
  ((x / Real.sqrt (1 - x ^ 2) : ℝ) : ℂ)

/-- Definitional expansion of `KoopmanPathIntegral.cubicEigenfun`. -/
lemma cubicEigenfun_def (x : ℝ) :
    cubicEigenfun x = ((x / Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) := rfl

/-- Nonlinear remainder `h(x) = φ(x) - x` of `cubicEigenfun`. -/
noncomputable def cubicNonlinearPart (x : ℝ) : ℂ :=
  cubicEigenfun x - (x : ℂ)

/-- Definitional expansion of `KoopmanPathIntegral.cubicNonlinearPart`. -/
lemma cubicNonlinearPart_def (x : ℝ) :
    cubicNonlinearPart x = cubicEigenfun x - (x : ℂ) := rfl

/-- Positivity of the denominator `x² + (1 - x²) e^{-2 α t}` for `x ∈ (-1, 1)`. -/
theorem cubicDenom_pos {α : ℝ} (t : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    0 < x ^ 2 + (1 - x ^ 2) * Real.exp (-2 * α * t) := by
  have hx2 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
  have h1x : 0 < 1 - x ^ 2 := sub_pos.mpr hx2
  positivity

private lemma one_sub_cubicFlow_sq {α : ℝ} (t : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    1 - (cubicFlow α t x) ^ 2 =
      (1 - x ^ 2) * Real.exp (-2 * α * t) /
        (x ^ 2 + (1 - x ^ 2) * Real.exp (-2 * α * t)) := by
  have hden := cubicDenom_pos (α := α) t hx
  rw [cubicFlow_apply, div_pow, Real.sq_sqrt hden.le]
  rw [one_sub_div hden.ne']
  congr 1
  ring

/-- `cubicFlow α` maps `(-1, 1)` into `(-1, 1)` for all `t ∈ ℝ` and satisfies the group law,
initial condition, and ODE `d/dt cubicFlow α t x = cubicVecField α (cubicFlow α t x)`. -/
theorem isFlowOf_cubicFlow (α : ℝ) :
    IsFlowOf (cubicVecField α) (Ioo (-1 : ℝ) 1) (cubicFlow α) := by
  refine ⟨fun x _ ↦ ?_, fun x hx t ↦ ?_, fun x hx t ↦ ?_, fun x hx t τ ↦ ?_⟩
  · simp [cubicFlow_apply]
  · have hsq : (cubicFlow α t x) ^ 2 < 1 := by
      have h1 := one_sub_cubicFlow_sq (α := α) t hx
      have hx2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hpos : 0 < 1 - (cubicFlow α t x) ^ 2 := by
        rw [h1]; exact div_pos (mul_pos hx2 (Real.exp_pos _)) (cubicDenom_pos t hx)
      linarith
    exact ⟨by nlinarith, by nlinarith⟩
  · set D : ℝ → ℝ := fun τ ↦ x ^ 2 + (1 - x ^ 2) * Real.exp (-2 * α * τ)
    have hDt : 0 < D t := cubicDenom_pos t hx
    have hD_deriv : HasDerivAt D ((1 - x ^ 2) * (-2 * α * Real.exp (-2 * α * t))) t := by
      have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-2 * α * τ))
          (-2 * α * Real.exp (-2 * α * t)) t := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ -2 * α * τ) (-2 * α) t := by
          simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-2 * α)
        simpa only [mul_comm] using h1.exp
      simpa only [Pi.add_def, zero_add] using
        HasDerivAt.add (hasDerivAt_const t (x ^ 2)) (hexp.const_mul (1 - x ^ 2))
    have hsqrt : HasDerivAt (fun τ ↦ Real.sqrt (D τ))
        (((1 - x ^ 2) * (-2 * α * Real.exp (-2 * α * t))) / (2 * Real.sqrt (D t))) t :=
      hD_deriv.sqrt hDt.ne'
    have hquot := (hasDerivAt_const t x).div hsqrt (Real.sqrt_pos.mpr hDt).ne'
    refine hquot.congr_deriv ?_
    simp only [zero_mul, zero_sub, cubicFlow_apply, cubicVecField_apply]
    set S : ℝ := Real.sqrt (x ^ 2 + (1 - x ^ 2) * Real.exp (-2 * α * t))
    have hsq : S ^ 2 = x ^ 2 + (1 - x ^ 2) * Real.exp (-2 * α * t) := Real.sq_sqrt hDt.le
    have hne : S ≠ 0 := (Real.sqrt_pos.mpr hDt).ne'
    have hE : (1 - x ^ 2) * Real.exp (-2 * α * t) = S ^ 2 - x ^ 2 := by linarith
    change -(x * ((1 - x ^ 2) * (-2 * α * Real.exp (-2 * α * t)) / (2 * S))) / S ^ 2 =
      α * (x / S - (x / S) ^ 3)
    have hnum : (1 - x ^ 2) * (-2 * α * Real.exp (-2 * α * t)) =
        -2 * α * ((1 - x ^ 2) * Real.exp (-2 * α * t)) := by ring
    rw [hnum, hE]
    field_simp [hne]
  · set Dτ := x ^ 2 + (1 - x ^ 2) * Real.exp (-2 * α * τ)
    have hDτ : 0 < Dτ := cubicDenom_pos τ hx
    have h1y := one_sub_cubicFlow_sq (α := α) τ hx
    simp only [cubicFlow_apply] at h1y ⊢
    change x / Real.sqrt (x ^ 2 + (1 - x ^ 2) * Real.exp (-2 * α * (t + τ))) =
      (x / Real.sqrt Dτ) / Real.sqrt ((x / Real.sqrt Dτ) ^ 2 +
        (1 - (x / Real.sqrt Dτ) ^ 2) * Real.exp (-2 * α * t))
    have h1y' : 1 - (x / Real.sqrt Dτ) ^ 2 = (1 - x ^ 2) * Real.exp (-2 * α * τ) / Dτ := h1y
    have hy2 : (x / Real.sqrt Dτ) ^ 2 = x ^ 2 / Dτ := by
      rw [div_pow, Real.sq_sqrt hDτ.le]
    have hexp : Real.exp (-2 * α * τ) * Real.exp (-2 * α * t) =
        Real.exp (-2 * α * (t + τ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hinner : (x / Real.sqrt Dτ) ^ 2 +
        (1 - (x / Real.sqrt Dτ) ^ 2) * Real.exp (-2 * α * t) =
        (x ^ 2 + (1 - x ^ 2) * Real.exp (-2 * α * (t + τ))) / Dτ := by
      rw [h1y', hy2, div_mul_eq_mul_div, ← add_div, mul_assoc (1 - x ^ 2), hexp]
    rw [hinner, Real.sqrt_div (cubicDenom_pos (t + τ) hx).le, div_div_div_cancel_right₀
      (Real.sqrt_pos.mpr hDτ).ne']

/-- Exact Koopman eigenvalue identity `(U_t φ)(x) = e^{α t} φ(x)` for `cubicEigenfun` on
`(-1, 1)` for all `t ∈ ℝ`. -/
theorem cubicEigenfun_flow_eq (α t : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    cubicEigenfun (cubicFlow α t x) = Complex.exp ((α : ℂ) * (t : ℂ)) * cubicEigenfun x := by
  have hx2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hD : 0 < x ^ 2 + (1 - x ^ 2) * Real.exp (-2 * α * t) := cubicDenom_pos t hx
  have h1y := one_sub_cubicFlow_sq (α := α) t hx
  have hreal : cubicFlow α t x / Real.sqrt (1 - (cubicFlow α t x) ^ 2) =
      Real.exp (α * t) * (x / Real.sqrt (1 - x ^ 2)) := by
    rw [h1y, Real.sqrt_div (mul_nonneg hx2.le (Real.exp_nonneg _)),
      Real.sqrt_mul hx2.le, cubicFlow_apply]
    have hsq_exp : Real.sqrt (Real.exp (-2 * α * t)) = Real.exp (-α * t) := by
      rw [← Real.sqrt_sq (Real.exp_nonneg (-α * t))]
      congr 1
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hsq_exp]
    have hne1 : Real.sqrt (x ^ 2 + (1 - x ^ 2) * Real.exp (-2 * α * t)) ≠ 0 :=
      (Real.sqrt_pos.mpr hD).ne'
    have hne2 : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hx2).ne'
    have hne3 : Real.exp (-α * t) ≠ 0 := (Real.exp_pos _).ne'
    have hprod : Real.exp (-α * t) * Real.exp (α * t) = 1 := by
      rw [← Real.exp_add]
      have hz : -α * t + α * t = 0 := by ring
      rw [hz, Real.exp_zero]
    field_simp [hne1, hne2, hne3]
    calc x = x * 1 := (mul_one x).symm
      _ = x * (Real.exp (-α * t) * Real.exp (α * t)) := by rw [hprod]
      _ = x * Real.exp (-(α * t)) * Real.exp (α * t) := by rw [neg_mul, mul_assoc]
  rw [cubicEigenfun_def, cubicEigenfun_def, hreal, Complex.ofReal_mul]
  congr 1
  rw [Complex.ofReal_exp, Complex.ofReal_mul]

/-- Smoothness (`C²`) of `cubicEigenfun` and `cubicNonlinearPart` on `(-1, 1)`, together with
pure nonlinearity of `cubicNonlinearPart` at the origin. -/
theorem contDiffOn_and_purelyNonlinear_cubic :
    ContDiffOn ℝ 2 cubicEigenfun (Ioo (-1 : ℝ) 1) ∧
    ContDiffOn ℝ 2 cubicNonlinearPart (Ioo (-1 : ℝ) 1) ∧
    IsPurelyNonlinear cubicNonlinearPart := by
  have hreal_cd : ContDiffOn ℝ 2 (fun x : ℝ ↦ x / Real.sqrt (1 - x ^ 2)) (Ioo (-1 : ℝ) 1) := by
    refine contDiffOn_id.div ?_ fun x hx ↦ (Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])).ne'
    refine ContDiffOn.sqrt (contDiffOn_const.sub (contDiffOn_id.pow 2)) fun x hx ↦ ?_
    have : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    exact this.ne'
  have hφ_cd : ContDiffOn ℝ 2 cubicEigenfun (Ioo (-1 : ℝ) 1) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hreal_cd
  have hh_cd : ContDiffOn ℝ 2 cubicNonlinearPart (Ioo (-1 : ℝ) 1) :=
    hφ_cd.sub Complex.ofRealCLM.contDiff.contDiffOn
  refine ⟨hφ_cd, hh_cd, ?_, ?_⟩
  · simp [cubicNonlinearPart_def, cubicEigenfun_def]
  · have hd_real : HasDerivAt (fun x : ℝ ↦ x / Real.sqrt (1 - x ^ 2)) 1 0 := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) 0 0 := by
        simpa [Pi.sub_def] using
          HasDerivAt.sub (hasDerivAt_const (0 : ℝ) (1 : ℝ)) ((hasDerivAt_id (0 : ℝ)).pow 2)
      have hsq : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) 0 0 := by
        simpa using h1.sqrt (by norm_num)
      have hq := HasDerivAt.div (hasDerivAt_id (0 : ℝ)) hsq (by norm_num)
      simpa only [Pi.div_def, id_eq, Real.sqrt_pos, sub_zero, sq, mul_zero, one_mul, zero_mul,
        div_one, Real.sqrt_one, one_pow] using hq
    have hd_c : HasDerivAt cubicEigenfun 1 0 := by
      rw [funext cubicEigenfun_def]
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, one_smul, Complex.ofReal_one] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd_real
    have hd_sub : HasDerivAt cubicNonlinearPart 0 0 := by
      have hid_c : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
      rw [funext cubicNonlinearPart_def]
      simpa only [Pi.sub_def, sub_self] using HasDerivAt.sub hd_c hid_c
    refine hd_sub.hasFDerivAt.congr_fderiv ?_
    ext
    simp

/-- `cubicEigenfun` is a `C¹` Koopman generator eigenfunction of `cubicVecField α` on `(-1, 1)`
with eigenvalue `(α : ℂ)`. -/
theorem isKoopmanGenEigenfunction_cubicEigenfun (α : ℝ) :
    IsKoopmanGenEigenfunction (cubicVecField α) (Ioo (-1 : ℝ) 1) (α : ℂ) cubicEigenfun := by
  have hcd1 : ContDiffOn ℝ 1 cubicEigenfun (Ioo (-1 : ℝ) 1) :=
    contDiffOn_and_purelyNonlinear_cubic.1.of_le (by norm_num)
  rw [← isKoopmanEigenfunction_iff_isKoopmanGenEigenfunction isOpen_Ioo
    (isFlowOf_cubicFlow α).isForwardFlowOf hcd1]
  intro x hx t _
  exact cubicEigenfun_flow_eq α t hx

/-- **Hurwitz-stable cubic system (`α = -1`)**: every point `x ∈ (-1, 1)` lies in the domain of
attraction of `0` under `cubicFlow (-1)`, and `cubicEigenfun x` equals the forward path integral
`x + ∫ t in Ici 0, exp(t) * s_t(x)³`. -/
theorem cubicEigenfun_eq_forwardPathIntegral {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    x ∈ domainOfAttraction (cubicFlow (-1)) (Ioo (-1 : ℝ) 1) ∧
    cubicEigenfun x =
      forwardPathIntegral (cubicVecField (-1)) (-(ContinuousLinearMap.id ℝ ℝ))
        (cubicFlow (-1)) (-1 : ℂ) Complex.ofRealCLM x := by
  have hx_doa : x ∈ domainOfAttraction (cubicFlow (-1)) (Ioo (-1 : ℝ) 1) := by
    refine ⟨hx, ?_⟩
    have hx2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (g := fun t : ℝ ↦ (|x| / Real.sqrt (1 - x ^ 2)) * Real.exp (-t))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
      rw [Real.norm_eq_abs, cubicFlow_apply, abs_div]
      have hD : (1 - x ^ 2) * Real.exp (2 * t) ≤
          x ^ 2 + (1 - x ^ 2) * Real.exp (-2 * (-1 : ℝ) * t) := by
        have h2t : -2 * (-1 : ℝ) * t = 2 * t := by ring
        rw [h2t]; nlinarith [sq_nonneg x]
      have hsq : Real.sqrt (1 - x ^ 2) * Real.exp t ≤
          Real.sqrt (x ^ 2 + (1 - x ^ 2) * Real.exp (-2 * (-1 : ℝ) * t)) := by
        have h1 : Real.sqrt ((1 - x ^ 2) * Real.exp (2 * t)) =
            Real.sqrt (1 - x ^ 2) * Real.exp t := by
          rw [Real.sqrt_mul hx2.le, ← Real.sqrt_sq (Real.exp_nonneg t)]
          congr 2; rw [← Real.exp_nat_mul]; ring_nf
        rw [← h1]
        exact Real.sqrt_le_sqrt hD
      calc |x| / |Real.sqrt (x ^ 2 + (1 - x ^ 2) * Real.exp (-2 * (-1 : ℝ) * t))|
          = |x| / Real.sqrt (x ^ 2 + (1 - x ^ 2) * Real.exp (-2 * (-1 : ℝ) * t)) := by
            rw [abs_of_pos (Real.sqrt_pos.mpr (cubicDenom_pos t hx))]
        _ ≤ |x| / (Real.sqrt (1 - x ^ 2) * Real.exp t) :=
            div_le_div_of_nonneg_left (abs_nonneg x)
              (mul_pos (Real.sqrt_pos.mpr hx2) (Real.exp_pos t)) hsq
        _ = (|x| / Real.sqrt (1 - x ^ 2)) * Real.exp (-t) := by
            rw [Real.exp_neg, div_mul_eq_div_div, div_eq_mul_inv]
    · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa only [mul_zero] using hexp.const_mul _
  refine ⟨hx_doa, ?_⟩
  let A : ℝ →L[ℝ] ℝ := -(ContinuousLinearMap.id ℝ ℝ)
  have hf_c2 : ContDiffOn ℝ 2 (cubicVecField (-1)) (Ioo (-1 : ℝ) 1) := by
    have : cubicVecField (-1) = fun y : ℝ ↦ (-1 : ℝ) * (y - y ^ 3) := rfl
    rw [this]
    exact contDiffOn_const.mul (contDiffOn_id.sub (contDiffOn_id.pow 3))
  have hfA : HasFDerivAt (cubicVecField (-1)) A 0 := by
    have hd : HasDerivAt (cubicVecField (-1)) (-1) 0 := by
      have : cubicVecField (-1) = fun y : ℝ ↦ (-1 : ℝ) * (y - y ^ 3) := rfl
      rw [this]
      have h1 : HasDerivAt (fun y : ℝ ↦ y - y ^ 3) 1 0 := by
        simpa [Pi.sub_def] using
          HasDerivAt.sub (hasDerivAt_id (0 : ℝ)) ((hasDerivAt_id (0 : ℝ)).pow 3)
      simpa using h1.const_mul (-1 : ℝ)
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext; simp [A]
  have hmax : IsMaxRealPartEigenvalue A (-1 : ℂ) := by
    refine ⟨?_, fun z hz ↦ ?_⟩
    · change aeval (-1 : ℂ) (-(1 : Module.End ℝ ℝ)).charpoly = 0
      have h0 : (-(1 : Module.End ℝ ℝ) : Module.End ℝ ℝ) =
          (0 : Module.End ℝ ℝ) - (1 : ℝ) • (1 : Module.End ℝ ℝ) := by ext; simp
      rw [h0, LinearMap.charpoly_sub_smul, LinearMap.charpoly_zero]
      simp [Module.finrank_self]
    · change aeval z (-(1 : Module.End ℝ ℝ)).charpoly = 0 at hz
      have h0 : (-(1 : Module.End ℝ ℝ) : Module.End ℝ ℝ) =
          (0 : Module.End ℝ ℝ) - (1 : ℝ) • (1 : Module.End ℝ ℝ) := by ext; simp
      rw [h0, LinearMap.charpoly_sub_smul, LinearMap.charpoly_zero] at hz
      simp only [Polynomial.pow_comp, Polynomial.X_comp, map_pow, map_add, aeval_X, map_one,
        pow_eq_zero_iff', Module.finrank_self, one_ne_zero, ne_eq, not_false_eq_true,
        and_true] at hz
      have hz1 : z = -1 := eq_neg_of_add_eq_zero_left hz
      rw [hz1]
  have hw : IsLeftEigenvector A (-1 : ℂ) Complex.ofRealCLM := fun v ↦ by simp [A]
  obtain ⟨_, hh_c2, hh_nl⟩ := contDiffOn_and_purelyNonlinear_cubic
  have hsum : (fun y : ℝ ↦ Complex.ofRealCLM y + cubicNonlinearPart y) = cubicEigenfun := by
    ext y; simp [cubicNonlinearPart_def]
  have hφ : IsKoopmanGenEigenfunction (cubicVecField (-1)) (Ioo (-1 : ℝ) 1) (-1 : ℂ)
      (fun y : ℝ ↦ Complex.ofRealCLM y + cubicNonlinearPart y) := by
    rw [hsum]
    simpa only [Complex.ofReal_neg, Complex.ofReal_one] using
      isKoopmanGenEigenfunction_cubicEigenfun (-1)
  have hthm3 := eq_forwardPathIntegral_of_hurwitz isOpen_Ioo (by norm_num) hf_c2
    (by simp [cubicVecField_apply]) hfA ContinuousLinearMap.isHurwitzStable_neg_id hmax
    (by norm_num) hw (isFlowOf_cubicFlow (-1)).isForwardFlowOf hh_c2 hh_nl hφ hx_doa
  simpa only [Complex.ofRealCLM_apply, cubicNonlinearPart_def, add_sub_cancel] using hthm3

/-- **Anti-stable cubic system (`α = 1`)**: every point `x ∈ (-1, 1)` lies in the backward domain
of attraction of `0` under `cubicFlow 1`, and `cubicEigenfun x` equals the backward path integral
`x - ∫ t in Ici 0, exp(t) * (-s_{-t}(x)³)`. -/
theorem cubicEigenfun_eq_backwardPathIntegral {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    x ∈ backwardDomainOfAttraction (cubicFlow 1) (Ioo (-1 : ℝ) 1) ∧
    cubicEigenfun x =
      backwardPathIntegral (cubicVecField 1) (ContinuousLinearMap.id ℝ ℝ)
        (cubicFlow 1) (1 : ℂ) Complex.ofRealCLM x := by
  have hflow_eq : ∀ t y : ℝ, cubicFlow 1 (-t) y = cubicFlow (-1) t y := fun t y ↦ by
    simp only [cubicFlow_apply]
    have hexp_eq : Real.exp (-2 * 1 * (-t)) = Real.exp (-2 * (-1) * t) := by
      congr 1; ring
    rw [hexp_eq]
  obtain ⟨hx_doa, hforw⟩ := cubicEigenfun_eq_forwardPathIntegral hx
  have hx_bdoa : x ∈ backwardDomainOfAttraction (cubicFlow 1) (Ioo (-1 : ℝ) 1) := by
    rw [mem_backwardDomainOfAttraction_iff]
    exact ⟨hx, hx_doa.2.congr fun t ↦ (hflow_eq t x).symm⟩
  refine ⟨hx_bdoa, ?_⟩
  rw [backwardPathIntegral_eq_forwardPathIntegral_reverse]
  have hf_eq : -cubicVecField 1 = cubicVecField (-1) := by
    ext y; simp only [Pi.neg_apply, cubicVecField_apply]; ring
  have hs_eq : (fun t y : ℝ ↦ cubicFlow 1 (-t) y) = cubicFlow (-1) := by
    ext t y; exact hflow_eq t y
  rw [hf_eq, hs_eq]
  exact hforw

end AnalyticalExample1

/-! ### 4. 2D Polynomial Saddle System (Bollt et al. 2018) -/

section AnalyticalExample2

/-- Uncorrected 2D polynomial saddle vector field whose second component contains
`-λ₂ (x₁² x₂ - 2 x₁ x₂² + x₂⁴)`. -/
def bolltSaddlePaperVecField (lam1 lam2 : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-2 * lam2 * x 1 * (x 0 ^ 2 - x 1 - 2 * x 0 * x 1 ^ 2 + x 1 ^ 4) +
      lam1 * (x 0 + 4 * x 0 ^ 2 * x 1 - x 1 ^ 2 - 8 * x 0 * x 1 ^ 3 + 4 * x 1 ^ 5),
    2 * lam1 * (x 0 - x 1 ^ 2) ^ 2 -
      lam2 * (x 0 ^ 2 * x 1 - 2 * x 0 * x 1 ^ 2 + x 1 ^ 4)]

/-- Repaired 2D polynomial saddle vector field of Bollt et al. (2018), where the second component
has `-λ₂ (x₁² - x₂ - 2 x₁ x₂² + x₂⁴)` so that the linearization at `(0, 0)` has eigenvalues
`(λ₁, λ₂)`. -/
def bolltSaddleVecField (lam1 lam2 : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-2 * lam2 * x 1 * (x 0 ^ 2 - x 1 - 2 * x 0 * x 1 ^ 2 + x 1 ^ 4) +
      lam1 * (x 0 + 4 * x 0 ^ 2 * x 1 - x 1 ^ 2 - 8 * x 0 * x 1 ^ 3 + 4 * x 1 ^ 5),
    2 * lam1 * (x 0 - x 1 ^ 2) ^ 2 -
      lam2 * (x 0 ^ 2 - x 1 - 2 * x 0 * x 1 ^ 2 + x 1 ^ 4)]

/-- First polynomial Koopman eigenfunction `φ₁(x) = x₁ - x₂²` of the 2D polynomial saddle
system. -/
def bolltPhi1 (x : Fin 2 → ℝ) : ℂ := ((x 0 - x 1 ^ 2 : ℝ) : ℂ)

/-- Second polynomial Koopman eigenfunction `φ₂(x) = -x₁² + x₂ + 2 x₁ x₂² - x₂⁴` of the 2D
polynomial saddle system. -/
def bolltPhi2 (x : Fin 2 → ℝ) : ℂ :=
  ((-x 0 ^ 2 + x 1 + 2 * x 0 * x 1 ^ 2 - x 1 ^ 4 : ℝ) : ℂ)

private abbrev projFin2 (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i

private lemma hasFDerivAt_bolltPhi1_real (x : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 - y 1 ^ 2)
      (projFin2 0 - (2 * x 1) • projFin2 1) x := by
  have hp0 := (projFin2 0).hasFDerivAt (x := x)
  have hp1 := (projFin2 1).hasFDerivAt (x := x)
  have hsq : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1 * y 1)
      (x 1 • projFin2 1 + x 1 • projFin2 1) x := hp1.mul hp1
  have hsq' : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1 ^ 2)
      (x 1 • projFin2 1 + x 1 • projFin2 1) x := by
    simpa only [sq] using hsq
  refine (HasFDerivAt.sub hp0 hsq').congr_fderiv ?_
  ext v; simp [projFin2]; ring

private lemma fderiv_bolltPhi1_apply (x v : Fin 2 → ℝ) :
    fderiv ℝ bolltPhi1 x v = ((v 0 - 2 * x 1 * v 1 : ℝ) : ℂ) := by
  have hc := Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_bolltPhi1_real x)
  have hfd := hc.fderiv
  change (fderiv ℝ (Complex.ofRealCLM ∘ fun y : Fin 2 → ℝ ↦ y 0 - y 1 ^ 2) x) v = _
  rw [hfd]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, projFin2,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Complex.ofRealCLM_apply]

private lemma hasFDerivAt_bolltPhi2_real (x : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ -(y 0 - y 1 ^ 2) ^ 2 + y 1)
      ((-2 * (x 0 - x 1 ^ 2)) • (projFin2 0 - (2 * x 1) • projFin2 1) + projFin2 1) x := by
  have h1 := hasFDerivAt_bolltPhi1_real x
  have hsq := h1.mul h1
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ := projFin2 0 - (2 * x 1) • projFin2 1
  have hsq' : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (y 0 - y 1 ^ 2) ^ 2)
      ((x 0 - x 1 ^ 2) • L + (x 0 - x 1 ^ 2) • L) x := by
    simpa only [sq, Pi.mul_def] using hsq
  have hneg_sq := HasFDerivAt.neg hsq'
  have hp1 := (projFin2 1).hasFDerivAt (x := x)
  refine (HasFDerivAt.add hneg_sq hp1).congr_fderiv ?_
  ext v; simp [L, projFin2]; ring

private lemma fderiv_bolltPhi2_apply (x v : Fin 2 → ℝ) :
    fderiv ℝ bolltPhi2 x v =
      ((-2 * (x 0 - x 1 ^ 2) * (v 0 - 2 * x 1 * v 1) + v 1 : ℝ) : ℂ) := by
  have heq : bolltPhi2 =
      Complex.ofRealCLM ∘ (fun y : Fin 2 → ℝ ↦ -(y 0 - y 1 ^ 2) ^ 2 + y 1) := by
    ext y; simp only [bolltPhi2, Function.comp_apply, Complex.ofRealCLM_apply]; congr 1; ring
  rw [heq, (Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_bolltPhi2_real x)).fderiv]
  simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply,
    projFin2, ContinuousLinearMap.proj_apply, smul_eq_mul, Complex.ofRealCLM_apply]

/-- At `λ₁ = -1, λ₂ = 3`, `bolltPhi2` is **not** a Koopman generator eigenfunction of
`bolltSaddlePaperVecField (-1) 3` on `ℝ²` (evaluating at `(0, 1)` gives generator `-6` versus
`3 * 0 = 0`). -/
theorem not_isKoopmanGenEigenfunction_bolltSaddlePaperVecField :
    ¬ IsKoopmanGenEigenfunction (bolltSaddlePaperVecField (-1) 3) univ (3 : ℂ) bolltPhi2 := by
  intro h
  have hpt := h.2 ![0, 1] (mem_univ _)
  rw [koopmanGenerator_apply, fderiv_bolltPhi2_apply] at hpt
  simp only [bolltSaddlePaperVecField, bolltPhi2, Matrix.cons_val_zero, Matrix.cons_val_one] at hpt
  norm_num at hpt

/-- `bolltPhi1` is a global Koopman generator eigenfunction of `bolltSaddleVecField lam1 lam2`
with eigenvalue `(lam1 : ℂ)`. -/
theorem isKoopmanGenEigenfunction_bolltPhi1 (lam1 lam2 : ℝ) :
    IsKoopmanGenEigenfunction (bolltSaddleVecField lam1 lam2) univ (lam1 : ℂ) bolltPhi1 := by
  have hcd : ContDiff ℝ 1 bolltPhi1 :=
    Complex.ofRealCLM.contDiff.comp ((projFin2 0).contDiff.sub ((projFin2 1).contDiff.pow 2))
  refine ⟨hcd.contDiffOn, fun x _ ↦ ?_⟩
  rw [koopmanGenerator_apply, fderiv_bolltPhi1_apply]
  simp only [bolltSaddleVecField, bolltPhi1, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← Complex.ofReal_mul]
  exact_mod_cast (by ring :
    (-2 * lam2 * x 1 * (x 0 ^ 2 - x 1 - 2 * x 0 * x 1 ^ 2 + x 1 ^ 4) +
      lam1 * (x 0 + 4 * x 0 ^ 2 * x 1 - x 1 ^ 2 - 8 * x 0 * x 1 ^ 3 + 4 * x 1 ^ 5)) -
    2 * x 1 * (2 * lam1 * (x 0 - x 1 ^ 2) ^ 2 -
      lam2 * (x 0 ^ 2 - x 1 - 2 * x 0 * x 1 ^ 2 + x 1 ^ 4)) =
    lam1 * (x 0 - x 1 ^ 2))

/-- `bolltPhi2` is a global Koopman generator eigenfunction of `bolltSaddleVecField lam1 lam2`
with eigenvalue `(lam2 : ℂ)`. -/
theorem isKoopmanGenEigenfunction_bolltPhi2 (lam1 lam2 : ℝ) :
    IsKoopmanGenEigenfunction (bolltSaddleVecField lam1 lam2) univ (lam2 : ℂ) bolltPhi2 := by
  have hcd : ContDiff ℝ 1 bolltPhi2 := by
    have heq : bolltPhi2 =
        Complex.ofRealCLM ∘ (fun y : Fin 2 → ℝ ↦ -(y 0 - y 1 ^ 2) ^ 2 + y 1) := by
      ext y; simp only [bolltPhi2, Function.comp_apply, Complex.ofRealCLM_apply]; congr 1; ring
    rw [heq]
    exact Complex.ofRealCLM.contDiff.comp
      ((((projFin2 0).contDiff.sub ((projFin2 1).contDiff.pow 2)).pow 2).neg.add
        (projFin2 1).contDiff)
  refine ⟨hcd.contDiffOn, fun x _ ↦ ?_⟩
  rw [koopmanGenerator_apply, fderiv_bolltPhi2_apply]
  simp only [bolltSaddleVecField, bolltPhi2, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← Complex.ofReal_mul]
  exact_mod_cast (by ring :
    -2 * (x 0 - x 1 ^ 2) *
      ((-2 * lam2 * x 1 * (x 0 ^ 2 - x 1 - 2 * x 0 * x 1 ^ 2 + x 1 ^ 4) +
        lam1 * (x 0 + 4 * x 0 ^ 2 * x 1 - x 1 ^ 2 - 8 * x 0 * x 1 ^ 3 + 4 * x 1 ^ 5)) -
      2 * x 1 * (2 * lam1 * (x 0 - x 1 ^ 2) ^ 2 -
        lam2 * (x 0 ^ 2 - x 1 - 2 * x 0 * x 1 ^ 2 + x 1 ^ 4))) +
    (2 * lam1 * (x 0 - x 1 ^ 2) ^ 2 -
      lam2 * (x 0 ^ 2 - x 1 - 2 * x 0 * x 1 ^ 2 + x 1 ^ 4)) =
    lam2 * (-x 0 ^ 2 + x 1 + 2 * x 0 * x 1 ^ 2 - x 1 ^ 4))

end AnalyticalExample2

end Papers.arxiv_2307_06805.KoopmanPathIntegral
