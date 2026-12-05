module

/- Source paper attribution (adapted work):
   Title: Function Approximation with Randomly Initialized Neural Networks for Approximate
          Model Reference Adaptive Control
   Creators: Tyler Lekang, Andrew Lamperski
   Source: arXiv:2303.16251 (v1, 2023-03-28), https://arxiv.org/abs/2303.16251
   Copyright: Copyright © 2023 Tyler Lekang, Andrew Lamperski
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.ODE.Observability
public import Papers.arxiv_2303_16251.MultiOutputApprox

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed

/-!
# Approximate Linear MRAC Closed-Loop Dynamics and Lyapunov Dissipation

Formalizes the approximate linear Model Reference Adaptive Control (MRAC) closed-loop error
dynamics, composite quadratic Lyapunov function, exact derivative cross-term cancellation,
positive-definite coercivity and Hurwitz stability from the continuous Lyapunov equation, and
active-region Lyapunov ultimate-boundedness dissipation for `arXiv:2303.16251v1`.

## Main declarations

* Approximate linear MRAC closed-loop dynamics and derivative cancellation: `IsMRACMatched`,
  `mracPlantVecField`, `mracPlantVecField_eq_param`, `mracRefVecField`, `mracControlLaw`,
  `mracParamUpdate`, `hasDerivAt_mracTrackingError`, `mracLyapunov`, `hasDerivAt_mracLyapunov`,
  `mracLyapunov_deriv_le`.
* Positive-definite Lyapunov coercivity, Hurwitz stability, and active-region monotonicity:
  `nonneg_mracLyapunov_of_posDef`, `mracLyapunov_eq_zero_iff_of_posDef`,
  `pos_mracLyapunov_of_posDef`, `mracLyapunov_lower_bound_of_posDef`,
  `exists_pos_quad_lower_bound_of_posDef`, `isHurwitzStable_of_lyap_posDef`,
  `norm_mulVec_le_sqrt_sum_sq`, `mracLyapunov_deriv_le_of_posDef`,
  `mracLyapunov_le_of_active_Icc`.

## Source correspondence

* `\label{sec:apx:LMRAC}` (`application.tex:113–191`, `arXiv:2303.16251v1`):
  `mracPlantVecField_eq_param` (`\label{eq:apx:plant}`), `IsMRACMatched`, `mracRefVecField`,
  `mracControlLaw`, `mracParamUpdate`, `hasDerivAt_mracTrackingError`, `mracLyapunov`,
  `hasDerivAt_mracLyapunov`, `mracLyapunov_deriv_le`, `mracLyapunov_deriv_le_of_posDef`,
  `mracLyapunov_le_of_active_Icc`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2303_16251

/-! ### 1. Approximate Linear MRAC Closed-Loop Dynamics and Lyapunov Derivative -/

/-- Matching conditions `A + B * Kxᵀ = Ar` and `B * Krᵀ = Br` connecting the plant `(A, B)` to the
reference model `(Ar, Br)`. -/
def IsMRACMatched {n ℓ : ℕ} (A Ar : Matrix (Fin n) (Fin n) ℝ) (B Br Kx : Matrix (Fin n) (Fin ℓ) ℝ)
    (Kr : Matrix (Fin ℓ) (Fin ℓ) ℝ) : Prop :=
  A + B * Kxᵀ = Ar ∧ B * Krᵀ = Br

theorem isMRACMatched_def {n ℓ : ℕ} (A Ar : Matrix (Fin n) (Fin n) ℝ)
    (B Br Kx : Matrix (Fin n) (Fin ℓ) ℝ) (Kr : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    IsMRACMatched A Ar B Br Kx Kr = (A + B * Kxᵀ = Ar ∧ B * Krᵀ = Br) := by rfl

@[simp, grind =] theorem isMRACMatched_iff {n ℓ : ℕ} (A Ar : Matrix (Fin n) (Fin n) ℝ)
    (B Br Kx : Matrix (Fin n) (Fin ℓ) ℝ) (Kr : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    IsMRACMatched A Ar B Br Kx Kr ↔ A + B * Kxᵀ = Ar ∧ B * Krᵀ = Br := Iff.rfl

/-- Plant vector field `A x + B (u + f(x))` for the approximate linear MRAC system. -/
def mracPlantVecField {n ℓ : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin ℓ) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ))
    (x : EuclideanSpace ℝ (Fin n)) (u : Fin ℓ → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ (u + (f x).ofLp))

theorem mracPlantVecField_def {n ℓ : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin ℓ) ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ))
    (x : EuclideanSpace ℝ (Fin n)) (u : Fin ℓ → ℝ) :
    mracPlantVecField A B f x u = WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ (u + (f x).ofLp)) := by rfl

@[simp, grind =] theorem mracPlantVecField_apply {n ℓ : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin ℓ) ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ))
    (x : EuclideanSpace ℝ (Fin n)) (u : Fin ℓ → ℝ) (i : Fin n) :
    mracPlantVecField A B f x u i = (A *ᵥ x.ofLp + B *ᵥ (u + (f x).ofLp)) i := by rfl

/-- Decomposes `mracPlantVecField A B f x u` into linear-in-parameters form
`A x + B (u + Θᵀ Ψ(x) + ε_f(x))`. -/
theorem mracPlantVecField_eq_param {n N ℓ : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin ℓ) ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ))
    (σ : ℝ → ℝ) (Θ : Matrix (Fin N) (Fin ℓ) ℝ) (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) (u : Fin ℓ → ℝ) :
    mracPlantVecField A B f x u = WithLp.toLp 2
      (A *ᵥ x.ofLp + B *ᵥ (u +
        (Θᵀ *ᵥ neuralFeatureVec σ γ x + (mracResidual f σ Θ γ x).ofLp))) := by
  rw [mracPlantVecField_def]
  congr 1; congr 1; congr 1
  ext i
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, mulVec_transpose_neuralFeatureVec_apply,
    mracResidual_apply, add_sub_cancel]

/-- Reference-model vector field `Ar xr + Br r`. -/
def mracRefVecField {n ℓ : ℕ} (Ar : Matrix (Fin n) (Fin n) ℝ) (Br : Matrix (Fin n) (Fin ℓ) ℝ)
    (xr : EuclideanSpace ℝ (Fin n)) (r : Fin ℓ → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Ar *ᵥ xr.ofLp + Br *ᵥ r)

theorem mracRefVecField_def {n ℓ : ℕ} (Ar : Matrix (Fin n) (Fin n) ℝ)
    (Br : Matrix (Fin n) (Fin ℓ) ℝ) (xr : EuclideanSpace ℝ (Fin n)) (r : Fin ℓ → ℝ) :
    mracRefVecField Ar Br xr r = WithLp.toLp 2 (Ar *ᵥ xr.ofLp + Br *ᵥ r) := by rfl

@[simp, grind =] theorem mracRefVecField_apply {n ℓ : ℕ} (Ar : Matrix (Fin n) (Fin n) ℝ)
    (Br : Matrix (Fin n) (Fin ℓ) ℝ) (xr : EuclideanSpace ℝ (Fin n)) (r : Fin ℓ → ℝ) (i : Fin n) :
    mracRefVecField Ar Br xr r i = (Ar *ᵥ xr.ofLp + Br *ᵥ r) i := by rfl

/-- Adaptive MRAC feedback control law
`Kxᵀ x - Θhatᵀ Ψ(x) + (1 - μ x) • (Krᵀ r) + μ x • uTilde x`. -/
def mracControlLaw {n N ℓ : ℕ} (Kx : Matrix (Fin n) (Fin ℓ) ℝ) (Kr : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (σ : ℝ → ℝ) (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1)))
    (μ : EuclideanSpace ℝ (Fin n) → ℝ) (uTilde : EuclideanSpace ℝ (Fin n) → Fin ℓ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (Θhat : Matrix (Fin N) (Fin ℓ) ℝ) (r : Fin ℓ → ℝ) :
    Fin ℓ → ℝ :=
  Kxᵀ *ᵥ x.ofLp - Θhatᵀ *ᵥ neuralFeatureVec σ γ x + (1 - μ x) • (Krᵀ *ᵥ r) + μ x • uTilde x

theorem mracControlLaw_def {n N ℓ : ℕ} (Kx : Matrix (Fin n) (Fin ℓ) ℝ)
    (Kr : Matrix (Fin ℓ) (Fin ℓ) ℝ) (σ : ℝ → ℝ) (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1)))
    (μ : EuclideanSpace ℝ (Fin n) → ℝ) (uTilde : EuclideanSpace ℝ (Fin n) → Fin ℓ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (Θhat : Matrix (Fin N) (Fin ℓ) ℝ) (r : Fin ℓ → ℝ) :
    mracControlLaw Kx Kr σ γ μ uTilde x Θhat r =
      Kxᵀ *ᵥ x.ofLp - Θhatᵀ *ᵥ neuralFeatureVec σ γ x + (1 - μ x) • (Krᵀ *ᵥ r) +
        μ x • uTilde x := by rfl

@[simp, grind =] theorem mracControlLaw_apply {n N ℓ : ℕ} (Kx : Matrix (Fin n) (Fin ℓ) ℝ)
    (Kr : Matrix (Fin ℓ) (Fin ℓ) ℝ) (σ : ℝ → ℝ) (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1)))
    (μ : EuclideanSpace ℝ (Fin n) → ℝ) (uTilde : EuclideanSpace ℝ (Fin n) → Fin ℓ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (Θhat : Matrix (Fin N) (Fin ℓ) ℝ) (r : Fin ℓ → ℝ) (i : Fin ℓ) :
    mracControlLaw Kx Kr σ γ μ uTilde x Θhat r i =
      (Kxᵀ *ᵥ x.ofLp - Θhatᵀ *ᵥ neuralFeatureVec σ γ x + (1 - μ x) • (Krᵀ *ᵥ r) +
        μ x • uTilde x) i := by rfl

/-- Adaptive parameter update vector field `Γ Ψ(x) eᵀ P_x B` written as
`Γ * Matrix.vecMulVec (neuralFeatureVec σ γ x) ((Px * B)ᵀ *ᵥ e.ofLp)`. -/
def mracParamUpdate {n N ℓ : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (Px : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin ℓ) ℝ) (σ : ℝ → ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) (x e : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin N) (Fin ℓ) ℝ :=
  Γ * Matrix.vecMulVec (neuralFeatureVec σ γ x) ((Px * B)ᵀ *ᵥ e.ofLp)

theorem mracParamUpdate_def {n N ℓ : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (Px : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin ℓ) ℝ) (σ : ℝ → ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) (x e : EuclideanSpace ℝ (Fin n)) :
    mracParamUpdate Γ Px B σ γ x e =
      Γ * Matrix.vecMulVec (neuralFeatureVec σ γ x) ((Px * B)ᵀ *ᵥ e.ofLp) := by rfl

@[simp, grind =] theorem mracParamUpdate_apply {n N ℓ : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (Px : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin ℓ) ℝ) (σ : ℝ → ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) (x e : EuclideanSpace ℝ (Fin n))
    (j : Fin N) (i : Fin ℓ) :
    mracParamUpdate Γ Px B σ γ x e j i =
      (Γ * Matrix.vecMulVec (neuralFeatureVec σ γ x) ((Px * B)ᵀ *ᵥ e.ofLp)) j i := by rfl

/-- Closed-loop tracking-error ODE at `t` in the active tracking region `μ (x t) = 0`:
`e'(t) = Ar e(t) + B ((Θ - Θhat(t))ᵀ Ψ(x(t)) + ε_f(x(t)))`. -/
theorem hasDerivAt_mracTrackingError {n N ℓ : ℕ}
    {A Ar : Matrix (Fin n) (Fin n) ℝ} {B Br Kx : Matrix (Fin n) (Fin ℓ) ℝ}
    {Kr : Matrix (Fin ℓ) (Fin ℓ) ℝ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)}
    {σ : ℝ → ℝ} {Θ : Matrix (Fin N) (Fin ℓ) ℝ}
    {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))}
    {μ : EuclideanSpace ℝ (Fin n) → ℝ} {uTilde : EuclideanSpace ℝ (Fin n) → Fin ℓ → ℝ}
    {x xr : ℝ → EuclideanSpace ℝ (Fin n)} {Θhat : ℝ → Matrix (Fin N) (Fin ℓ) ℝ}
    {r : ℝ → Fin ℓ → ℝ} {t : ℝ}
    (hmatch : IsMRACMatched A Ar B Br Kx Kr)
    (hx : HasDerivAt x (mracPlantVecField A B f (x t)
      (mracControlLaw Kx Kr σ γ μ uTilde (x t) (Θhat t) (r t))) t)
    (hxr : HasDerivAt xr (mracRefVecField Ar Br (xr t) (r t)) t)
    (hμ : μ (x t) = 0) :
    HasDerivAt (fun s ↦ x s - xr s)
      (WithLp.toLp 2 (Ar *ᵥ (x t - xr t).ofLp +
        B *ᵥ ((Θ - Θhat t)ᵀ *ᵥ neuralFeatureVec σ γ (x t) +
          (mracResidual f σ Θ γ (x t)).ofLp))) t := by
  refine (hx.sub hxr).congr_deriv ?_
  ext i
  rw [PiLp.sub_apply, mracPlantVecField_apply, mracRefVecField_apply, PiLp.toLp_apply,
    mracControlLaw_def, hμ, sub_zero, one_smul, zero_smul, add_zero]
  have hfx : (f (x t)).ofLp = Θᵀ *ᵥ neuralFeatureVec σ γ (x t) +
      (mracResidual f σ Θ γ (x t)).ofLp := by
    ext j
    rw [Pi.add_apply, mulVec_transpose_neuralFeatureVec_apply, mracResidual_apply, add_sub_cancel]
  have hsub_lp : (x t - xr t).ofLp = (x t).ofLp - (xr t).ofLp := rfl
  rw [hfx, hsub_lp]
  rw [isMRACMatched_iff] at hmatch
  obtain ⟨hAr, hBr⟩ := hmatch
  have hAr_eq : A *ᵥ (x t).ofLp + B *ᵥ (Kxᵀ *ᵥ (x t).ofLp) = Ar *ᵥ (x t).ofLp := by
    rw [Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hAr]
  have hBr_eq : B *ᵥ (Krᵀ *ᵥ r t) = Br *ᵥ r t := by
    rw [Matrix.mulVec_mulVec, hBr]
  have hsub : A *ᵥ (x t).ofLp + B *ᵥ (Kxᵀ *ᵥ (x t).ofLp - (Θhat t)ᵀ *ᵥ neuralFeatureVec σ γ (x t) +
      Krᵀ *ᵥ r t + (Θᵀ *ᵥ neuralFeatureVec σ γ (x t) + (mracResidual f σ Θ γ (x t)).ofLp)) -
      (Ar *ᵥ (xr t).ofLp + Br *ᵥ r t) =
      Ar *ᵥ ((x t).ofLp - (xr t).ofLp) +
        B *ᵥ ((Θ - Θhat t)ᵀ *ᵥ neuralFeatureVec σ γ (x t) +
          (mracResidual f σ Θ γ (x t)).ofLp) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.transpose_sub, Matrix.sub_mulVec]
    rw [← hAr_eq, ← hBr_eq]
    abel
  exact congrFun hsub i

/-- Composite quadratic MRAC Lyapunov function
`V(e, Θtilde) = eᵀ P_x e + tr(Θtildeᵀ Γ⁻¹ Θtilde)`. -/
def mracLyapunov {n N ℓ : ℕ} (Px : Matrix (Fin n) (Fin n) ℝ)
    (ΓInv : Matrix (Fin N) (Fin N) ℝ) (e : EuclideanSpace ℝ (Fin n))
    (Θtilde : Matrix (Fin N) (Fin ℓ) ℝ) : ℝ :=
  (e.ofLp ⬝ᵥ (Px *ᵥ e.ofLp)) + Matrix.trace (Θtildeᵀ * ΓInv * Θtilde)

theorem mracLyapunov_def {n N ℓ : ℕ} (Px : Matrix (Fin n) (Fin n) ℝ)
    (ΓInv : Matrix (Fin N) (Fin N) ℝ) (e : EuclideanSpace ℝ (Fin n))
    (Θtilde : Matrix (Fin N) (Fin ℓ) ℝ) :
    mracLyapunov Px ΓInv e Θtilde =
      (e.ofLp ⬝ᵥ (Px *ᵥ e.ofLp)) + Matrix.trace (Θtildeᵀ * ΓInv * Θtilde) := by rfl

private lemma dotProduct_mulVec_symm_real {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm) (u v : Fin n → ℝ) : u ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ u) := by
  calc
    u ⬝ᵥ (P *ᵥ v) = (u ᵥ* P) ⬝ᵥ v := Matrix.dotProduct_mulVec u P v
    _ = (Pᵀ *ᵥ u) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
    _ = (P *ᵥ u) ⬝ᵥ v := by rw [hP.eq]
    _ = v ⬝ᵥ (P *ᵥ u) := dotProduct_comm _ _

private lemma hasDerivAt_euclidean_ofLp {n : ℕ} {e : ℝ → EuclideanSpace ℝ (Fin n)}
    {e' : EuclideanSpace ℝ (Fin n)} {t : ℝ} (he : HasDerivAt e e' t) :
    HasDerivAt (fun s ↦ (e s).ofLp) e'.ofLp t :=
  (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t he

private lemma hasDerivAt_quad_state {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    {e : ℝ → EuclideanSpace ℝ (Fin n)} {e' : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (he : HasDerivAt e e' t) :
    HasDerivAt (fun s ↦ (e s).ofLp ⬝ᵥ (P *ᵥ (e s).ofLp))
      (2 * ((e t).ofLp ⬝ᵥ (P *ᵥ e'.ofLp))) t := by
  have hof : HasDerivAt (fun s ↦ (e s).ofLp) e'.ofLp t := hasDerivAt_euclidean_ofLp he
  have hcoord : ∀ i, HasDerivAt (fun s ↦ (e s).ofLp i) (e'.ofLp i) t := hasDerivAt_pi.mp hof
  have hPcoord : ∀ i, HasDerivAt (fun s ↦ (P *ᵥ (e s).ofLp) i) ((P *ᵥ e'.ofLp) i) t := fun i ↦ by
    simpa only [Matrix.mulVec, dotProduct] using
      HasDerivAt.fun_sum fun j _ ↦ (hcoord j).const_mul (P i j)
  have hdot : HasDerivAt (fun s ↦ (e s).ofLp ⬝ᵥ (P *ᵥ (e s).ofLp))
      (e'.ofLp ⬝ᵥ (P *ᵥ (e t).ofLp) + (e t).ofLp ⬝ᵥ (P *ᵥ e'.ofLp)) t := by
    have hsum : HasDerivAt (fun s ↦ ∑ i : Fin n, (e s).ofLp i * (P *ᵥ (e s).ofLp) i)
        (∑ i : Fin n, (e'.ofLp i * (P *ᵥ (e t).ofLp) i + (e t).ofLp i * (P *ᵥ e'.ofLp) i)) t :=
      HasDerivAt.fun_sum fun i _ ↦ (hcoord i).mul (hPcoord i)
    simpa only [dotProduct, Finset.sum_add_distrib] using hsum
  refine hdot.congr_deriv ?_
  rw [dotProduct_mulVec_symm_real hP e'.ofLp (e t).ofLp]
  ring

private lemma hasDerivAt_trace_quad {N ℓ : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    {M : ℝ → Matrix (Fin N) (Fin ℓ) ℝ} {M' : Matrix (Fin N) (Fin ℓ) ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) :
    HasDerivAt (fun s ↦ Matrix.trace ((M s)ᵀ * G * M s))
      (2 * Matrix.trace ((M t)ᵀ * G * M')) t := by
  have hcoord : ∀ j i, HasDerivAt (fun s ↦ M s j i) (M' j i) t := fun j i ↦
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hM j) i
  have hsum_eq : ∀ Nmat : Matrix (Fin N) (Fin ℓ) ℝ,
      Matrix.trace (Nmatᵀ * G * Nmat) =
        ∑ i : Fin ℓ, ∑ j : Fin N, ∑ k : Fin N, Nmat j i * G j k * Nmat k i := fun Nmat ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
  have hsum_deriv : HasDerivAt
      (fun s ↦ ∑ i : Fin ℓ, ∑ j : Fin N, ∑ k : Fin N, M s j i * G j k * M s k i)
      (∑ i : Fin ℓ, ∑ j : Fin N, ∑ k : Fin N,
        ((M' j i * G j k) * M t k i + (M t j i * G j k) * M' k i)) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      HasDerivAt.fun_sum fun k _ ↦ ?_
    exact (((hcoord j i).mul_const (G j k)).mul (hcoord k i))
  refine (hsum_deriv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
    hsum_eq (M s))).congr_deriv ?_
  have hcross :
      (∑ i : Fin ℓ, ∑ j : Fin N, ∑ k : Fin N, M' j i * G j k * M t k i) =
        ∑ i : Fin ℓ, ∑ j : Fin N, ∑ k : Fin N, M t j i * G j k * M' k i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hGjk : G j k = G k j := (congrFun (congrFun hG.eq j) k).symm
    rw [hGjk]; ring
  have hrhs : (∑ i : Fin ℓ, ∑ j : Fin N, ∑ k : Fin N, M t j i * G j k * M' k i) =
      Matrix.trace ((M t)ᵀ * G * M') := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
  simp_rw [Finset.sum_add_distrib]
  rw [hcross, hrhs]
  ring

/-- Exact derivative of `mracLyapunov Px ΓInv (x s - xr s) (Θhat s - Θ)` along the closed-loop
MRAC trajectory, showing exact cancellation of the adaptive parameter cross-term:
`d/dt V(t) = -(e(t)ᵀ Qx e(t)) + 2 e(t)ᵀ P_x B ε_f(x(t))`. -/
theorem hasDerivAt_mracLyapunov {n N ℓ : ℕ}
    {A Ar Qx Px : Matrix (Fin n) (Fin n) ℝ} {B Br Kx : Matrix (Fin n) (Fin ℓ) ℝ}
    {Kr : Matrix (Fin ℓ) (Fin ℓ) ℝ} {Γ ΓInv : Matrix (Fin N) (Fin N) ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)}
    {σ : ℝ → ℝ} {Θ : Matrix (Fin N) (Fin ℓ) ℝ}
    {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))}
    {μ : EuclideanSpace ℝ (Fin n) → ℝ} {uTilde : EuclideanSpace ℝ (Fin n) → Fin ℓ → ℝ}
    {x xr : ℝ → EuclideanSpace ℝ (Fin n)} {Θhat : ℝ → Matrix (Fin N) (Fin ℓ) ℝ}
    {r : ℝ → Fin ℓ → ℝ} {t : ℝ}
    (hmatch : IsMRACMatched A Ar B Br Kx Kr) (hPx : Px.IsSymm) (hΓInv : ΓInv.IsSymm)
    (hΓ : ΓInv * Γ = 1) (hlyap : Arᵀ * Px + Px * Ar = -Qx)
    (hx : HasDerivAt x (mracPlantVecField A B f (x t)
      (mracControlLaw Kx Kr σ γ μ uTilde (x t) (Θhat t) (r t))) t)
    (hxr : HasDerivAt xr (mracRefVecField Ar Br (xr t) (r t)) t)
    (hΘhat : HasDerivAt Θhat (mracParamUpdate Γ Px B σ γ (x t) (x t - xr t)) t)
    (hμ : μ (x t) = 0) :
    HasDerivAt (fun s ↦ mracLyapunov Px ΓInv (x s - xr s) (Θhat s - Θ))
      (-((x t - xr t).ofLp ⬝ᵥ (Qx *ᵥ (x t - xr t).ofLp)) +
        2 * ((x t - xr t).ofLp ⬝ᵥ ((Px * B) *ᵥ (mracResidual f σ Θ γ (x t)).ofLp))) t := by
  let _ : NormedAddCommGroup (Matrix (Fin N) (Fin ℓ) ℝ) := Matrix.normedAddCommGroup
  let e : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x s - xr s
  let Θtilde : ℝ → Matrix (Fin N) (Fin ℓ) ℝ := fun s ↦ Θhat s - Θ
  have he : HasDerivAt e (WithLp.toLp 2 (Ar *ᵥ (e t).ofLp +
      B *ᵥ ((Θ - Θhat t)ᵀ *ᵥ neuralFeatureVec σ γ (x t) +
        (mracResidual f σ Θ γ (x t)).ofLp))) t :=
    hasDerivAt_mracTrackingError hmatch hx hxr hμ
  have hΘt : HasDerivAt Θtilde (mracParamUpdate Γ Px B σ γ (x t) (e t)) t := by
    refine hasDerivAt_pi.mpr fun j ↦ hasDerivAt_pi.mpr fun i ↦ ?_
    exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp hΘhat j) i).sub_const (Θ j i)
  have hV1 := hasDerivAt_quad_state hPx he
  have hV2 := hasDerivAt_trace_quad hΓInv hΘt
  have hV := hV1.add hV2
  refine hV.congr_deriv ?_
  have hsym_quad : (e t).ofLp ⬝ᵥ (Px *ᵥ (Ar *ᵥ (e t).ofLp)) =
      -((1 / 2 : ℝ) * ((e t).ofLp ⬝ᵥ (Qx *ᵥ (e t).ofLp))) := by
    have htr : (e t).ofLp ⬝ᵥ (Px *ᵥ (Ar *ᵥ (e t).ofLp)) =
        (e t).ofLp ⬝ᵥ (Arᵀ *ᵥ (Px *ᵥ (e t).ofLp)) := by
      calc (e t).ofLp ⬝ᵥ (Px *ᵥ (Ar *ᵥ (e t).ofLp))
          = (Ar *ᵥ (e t).ofLp) ⬝ᵥ (Px *ᵥ (e t).ofLp) := dotProduct_mulVec_symm_real hPx _ _
        _ = ((e t).ofLp ᵥ* Arᵀ) ⬝ᵥ (Px *ᵥ (e t).ofLp) := by
            rw [Matrix.vecMul_transpose]
        _ = (e t).ofLp ⬝ᵥ (Arᵀ *ᵥ (Px *ᵥ (e t).ofLp)) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
    have hsum2 : 2 * ((e t).ofLp ⬝ᵥ (Px *ᵥ (Ar *ᵥ (e t).ofLp))) =
        -((e t).ofLp ⬝ᵥ (Qx *ᵥ (e t).ofLp)) := by
      calc 2 * ((e t).ofLp ⬝ᵥ (Px *ᵥ (Ar *ᵥ (e t).ofLp)))
          = (e t).ofLp ⬝ᵥ (Arᵀ *ᵥ (Px *ᵥ (e t).ofLp)) +
              (e t).ofLp ⬝ᵥ (Px *ᵥ (Ar *ᵥ (e t).ofLp)) := by rw [htr]; ring
        _ = (e t).ofLp ⬝ᵥ ((Arᵀ * Px + Px * Ar) *ᵥ (e t).ofLp) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.add_mulVec, dotProduct_add]
        _ = -((e t).ofLp ⬝ᵥ (Qx *ᵥ (e t).ofLp)) := by
            rw [hlyap, Matrix.neg_mulVec, dotProduct_neg]
    linarith
  have hcross_cancel :
      (e t).ofLp ⬝ᵥ (Px *ᵥ (B *ᵥ ((Θ - Θhat t)ᵀ *ᵥ neuralFeatureVec σ γ (x t)))) +
        Matrix.trace ((Θtilde t)ᵀ * ΓInv * mracParamUpdate Γ Px B σ γ (x t) (e t)) = 0 := by
    let Ψx := neuralFeatureVec σ γ (x t)
    let w := (Px * B)ᵀ *ᵥ (e t).ofLp
    have hΘ_neg : Θ - Θhat t = -(Θtilde t) := by dsimp [Θtilde]; abel
    have h1 : (e t).ofLp ⬝ᵥ (Px *ᵥ (B *ᵥ ((Θ - Θhat t)ᵀ *ᵥ Ψx))) =
        -(w ⬝ᵥ ((Θtilde t)ᵀ *ᵥ Ψx)) := by
      rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hΘ_neg, Matrix.transpose_neg, Matrix.neg_mulVec, dotProduct_neg]
    have h2 : Matrix.trace ((Θtilde t)ᵀ * ΓInv * mracParamUpdate Γ Px B σ γ (x t) (e t)) =
        w ⬝ᵥ ((Θtilde t)ᵀ *ᵥ Ψx) := by
      rw [mracParamUpdate_def, Matrix.mul_assoc ((Θtilde t)ᵀ) ΓInv (Γ * Matrix.vecMulVec Ψx w),
        ← Matrix.mul_assoc ΓInv Γ (Matrix.vecMulVec Ψx w), hΓ, Matrix.one_mul,
        Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
    rw [h1, h2]; ring
  have hofLp : (WithLp.toLp 2 (Ar *ᵥ (e t).ofLp +
      B *ᵥ ((Θ - Θhat t)ᵀ *ᵥ neuralFeatureVec σ γ (x t) +
        (mracResidual f σ Θ γ (x t)).ofLp))).ofLp =
      Ar *ᵥ (e t).ofLp + B *ᵥ ((Θ - Θhat t)ᵀ *ᵥ neuralFeatureVec σ γ (x t) +
        (mracResidual f σ Θ γ (x t)).ofLp) := rfl
  rw [hofLp, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, dotProduct_add,
    dotProduct_add, Matrix.mulVec_mulVec (mracResidual f σ Θ γ (x t)).ofLp Px B]
  linarith [hsym_quad, hcross_cancel]

/-- Lyapunov derivative upper bound in the active tracking region `μ (x t) = 0`:
`d/dt V(t) ≤ -‖e t‖ * (q_min * ‖e t‖ - 2 * pB_norm * εBar)` (hence strictly negative whenever
`0 < q_min` and `2 * pB_norm * εBar / q_min < ‖e t‖`). -/
theorem mracLyapunov_deriv_le {n N ℓ : ℕ}
    {Qx Px : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin ℓ) ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)}
    {σ : ℝ → ℝ} {Θ : Matrix (Fin N) (Fin ℓ) ℝ}
    {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))}
    {x xr : EuclideanSpace ℝ (Fin n)} {r_ctrl q_min pB_norm εBar : ℝ}
    (hQ_low : ∀ v : EuclideanSpace ℝ (Fin n), q_min * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (Qx *ᵥ v.ofLp))
    (hpB : ∀ w : EuclideanSpace ℝ (Fin ℓ),
      ‖WithLp.toLp 2 ((Px * B) *ᵥ w.ofLp)‖ ≤ pB_norm * ‖w‖)
    (hpB_nn : 0 ≤ pB_norm) (hx : x ∈ Metric.closedBall 0 r_ctrl)
    (hres : ∀ y ∈ Metric.closedBall 0 r_ctrl, ‖mracResidual f σ Θ γ y‖ ≤ εBar) :
    -((x - xr).ofLp ⬝ᵥ (Qx *ᵥ (x - xr).ofLp)) +
        2 * ((x - xr).ofLp ⬝ᵥ ((Px * B) *ᵥ (mracResidual f σ Θ γ x).ofLp)) ≤
      -‖x - xr‖ * (q_min * ‖x - xr‖ - 2 * pB_norm * εBar) := by
  have hquad := hQ_low (x - xr)
  have hinner : (x - xr).ofLp ⬝ᵥ ((Px * B) *ᵥ (mracResidual f σ Θ γ x).ofLp) =
      ⟪x - xr, WithLp.toLp 2 ((Px * B) *ᵥ (mracResidual f σ Θ γ x).ofLp)⟫_ℝ := by
    rw [PiLp.inner_apply]
    simp [dotProduct, mul_comm]
  have hcs := abs_real_inner_le_norm (x - xr)
    (WithLp.toLp 2 ((Px * B) *ᵥ (mracResidual f σ Θ γ x).ofLp))
  have hcross : (x - xr).ofLp ⬝ᵥ ((Px * B) *ᵥ (mracResidual f σ Θ γ x).ofLp) ≤
      ‖x - xr‖ * (pB_norm * εBar) := by
    rw [hinner]
    refine (le_abs_self _).trans (hcs.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
    exact (hpB (mracResidual f σ Θ γ x)).trans (mul_le_mul_of_nonneg_left (hres x hx) hpB_nn)
  linarith [show -‖x - xr‖ * (q_min * ‖x - xr‖ - 2 * pB_norm * εBar) =
    -(q_min * ‖x - xr‖ ^ 2) + 2 * (‖x - xr‖ * (pB_norm * εBar)) by ring]

/-! ### 2. Positive-Definite Lyapunov Coercivity, Hurwitz Stability, and Active Dissipation -/

private lemma trace_transpose_mul_mul_eq_sum_dotProduct {N ℓ : ℕ}
    (G : Matrix (Fin N) (Fin N) ℝ) (M : Matrix (Fin N) (Fin ℓ) ℝ) :
    Matrix.trace (Mᵀ * G * M) =
      ∑ i : Fin ℓ, (fun j ↦ M j i) ⬝ᵥ (G *ᵥ fun j ↦ M j i) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    dotProduct, Matrix.mulVec, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- When `Px` and `ΓInv` are positive definite, `mracLyapunov Px ΓInv e Θtilde` is nonnegative. -/
theorem nonneg_mracLyapunov_of_posDef {n N ℓ : ℕ} {Px : Matrix (Fin n) (Fin n) ℝ}
    {ΓInv : Matrix (Fin N) (Fin N) ℝ} (hPx : Px.PosDef) (hΓInv : ΓInv.PosDef)
    (e : EuclideanSpace ℝ (Fin n)) (Θtilde : Matrix (Fin N) (Fin ℓ) ℝ) :
    0 ≤ mracLyapunov Px ΓInv e Θtilde := by
  rw [mracLyapunov_def, trace_transpose_mul_mul_eq_sum_dotProduct]
  refine add_nonneg ?_ (Finset.sum_nonneg fun i _ ↦ ?_)
  · simpa using hPx.posSemidef.dotProduct_mulVec_nonneg e.ofLp
  · simpa using hΓInv.posSemidef.dotProduct_mulVec_nonneg (fun j ↦ Θtilde j i)

/-- When `Px` and `ΓInv` are positive definite, `mracLyapunov Px ΓInv e Θtilde = 0` holds if and
only if both `e = 0` and `Θtilde = 0`. -/
theorem mracLyapunov_eq_zero_iff_of_posDef {n N ℓ : ℕ} {Px : Matrix (Fin n) (Fin n) ℝ}
    {ΓInv : Matrix (Fin N) (Fin N) ℝ} (hPx : Px.PosDef) (hΓInv : ΓInv.PosDef)
    (e : EuclideanSpace ℝ (Fin n)) (Θtilde : Matrix (Fin N) (Fin ℓ) ℝ) :
    mracLyapunov Px ΓInv e Θtilde = 0 ↔ e = 0 ∧ Θtilde = 0 := by
  constructor
  · intro h0
    have he_nn : 0 ≤ e.ofLp ⬝ᵥ (Px *ᵥ e.ofLp) := by
      simpa using hPx.posSemidef.dotProduct_mulVec_nonneg e.ofLp
    have hθ_nn : 0 ≤ Matrix.trace (Θtildeᵀ * ΓInv * Θtilde) := by
      rw [trace_transpose_mul_mul_eq_sum_dotProduct]
      exact Finset.sum_nonneg fun i _ ↦ by
        simpa using hΓInv.posSemidef.dotProduct_mulVec_nonneg (fun j ↦ Θtilde j i)
    rw [mracLyapunov_def] at h0
    have he0 : e.ofLp ⬝ᵥ (Px *ᵥ e.ofLp) = 0 := by linarith
    have hθ0 : Matrix.trace (Θtildeᵀ * ΓInv * Θtilde) = 0 := by linarith
    have he_eq : e = 0 := by
      by_contra hne
      have hof : e.ofLp ≠ 0 := fun h ↦ hne (WithLp.ofLp_injective 2 h)
      have hpos : 0 < e.ofLp ⬝ᵥ (Px *ᵥ e.ofLp) := by
        simpa using hPx.dotProduct_mulVec_pos hof
      linarith
    have hθ_eq : Θtilde = 0 := by
      rw [trace_transpose_mul_mul_eq_sum_dotProduct, Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ ↦ by simpa using hΓInv.posSemidef.dotProduct_mulVec_nonneg (fun j ↦ Θtilde j i))]
        at hθ0
      ext j i
      by_contra hne
      have hcol : (fun r ↦ Θtilde r i) ≠ 0 := fun h ↦ hne (congrFun h j)
      have hpos : 0 < (fun r ↦ Θtilde r i) ⬝ᵥ (ΓInv *ᵥ fun r ↦ Θtilde r i) := by
        simpa using hΓInv.dotProduct_mulVec_pos hcol
      exact absurd (hθ0 i (Finset.mem_univ i)) hpos.ne'
    exact ⟨he_eq, hθ_eq⟩
  · rintro ⟨rfl, rfl⟩
    simp [mracLyapunov_def]

/-- When `Px` and `ΓInv` are positive definite and `(e, Θtilde) ≠ (0, 0)`,
`0 < mracLyapunov Px ΓInv e Θtilde`. -/
theorem pos_mracLyapunov_of_posDef {n N ℓ : ℕ} {Px : Matrix (Fin n) (Fin n) ℝ}
    {ΓInv : Matrix (Fin N) (Fin N) ℝ} (hPx : Px.PosDef) (hΓInv : ΓInv.PosDef)
    {e : EuclideanSpace ℝ (Fin n)} {Θtilde : Matrix (Fin N) (Fin ℓ) ℝ}
    (hne : e ≠ 0 ∨ Θtilde ≠ 0) : 0 < mracLyapunov Px ΓInv e Θtilde := by
  refine lt_of_le_of_ne (nonneg_mracLyapunov_of_posDef hPx hΓInv e Θtilde) ?_
  intro h0
  obtain ⟨he, hθ⟩ := (mracLyapunov_eq_zero_iff_of_posDef hPx hΓInv e Θtilde).mp h0.symm
  exact hne.elim (fun h ↦ h he) (fun h ↦ h hθ)

/-- Quadratic coercivity lower bound for `mracLyapunov Px Γ⁻¹ e Θtilde` in terms of
minimum eigenvalues of `Px` and `Γ⁻¹`. -/
theorem mracLyapunov_lower_bound_of_posDef {n N ℓ : ℕ} [Nonempty (Fin n)] [Nonempty (Fin N)]
    {Px : Matrix (Fin n) (Fin n) ℝ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    (hPx : Px.PosDef) (hΓ : Γ.PosDef) (e : EuclideanSpace ℝ (Fin n))
    (Θtilde : Matrix (Fin N) (Fin ℓ) ℝ) :
    hPx.isHermitian.minEigenvalue * ‖e‖ ^ 2 +
        hΓ.inv.isHermitian.minEigenvalue * (∑ j : Fin N, ∑ i : Fin ℓ, (Θtilde j i) ^ 2) ≤
      mracLyapunov Px Γ⁻¹ e Θtilde := by
  rw [mracLyapunov_def, trace_transpose_mul_mul_eq_sum_dotProduct]
  refine add_le_add ?_ ?_
  · have hnorm : e.ofLp ⬝ᵥ e.ofLp = ‖e‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
    simpa only [hnorm] using hPx.isHermitian.minEigenvalue_mul_dotProduct_le e.ofLp
  · rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdot : (fun j ↦ Θtilde j i) ⬝ᵥ (fun j ↦ Θtilde j i) = ∑ j : Fin N, (Θtilde j i) ^ 2 := by
      simp [dotProduct, sq]
    simpa only [hdot] using hΓ.inv.isHermitian.minEigenvalue_mul_dotProduct_le fun j ↦ Θtilde j i

/-- Any positive definite `n × n` real matrix with `[Nonempty (Fin n)]` admits a strictly positive
coercivity constant `q_min > 0` satisfying `q_min * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (Qx *ᵥ v.ofLp)`. -/
theorem exists_pos_quad_lower_bound_of_posDef {n : ℕ} [Nonempty (Fin n)]
    {Qx : Matrix (Fin n) (Fin n) ℝ} (hQx : Qx.PosDef) :
    ∃ q_min : ℝ, 0 < q_min ∧
      ∀ v : EuclideanSpace ℝ (Fin n), q_min * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (Qx *ᵥ v.ofLp) := by
  refine ⟨hQx.isHermitian.minEigenvalue, hQx.minEigenvalue_pos, fun v ↦ ?_⟩
  have hnorm : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  simpa only [hnorm] using hQx.isHermitian.minEigenvalue_mul_dotProduct_le v.ofLp

/-- Continuous-time Lyapunov stability criterion: if `Arᵀ * Px + Px * Ar = -Qx` with `Px` and
`Qx` positive definite, then `Ar` is Hurwitz stable. -/
theorem isHurwitzStable_of_lyap_posDef {n : ℕ} {Ar Px Qx : Matrix (Fin n) (Fin n) ℝ}
    (hPx : Px.PosDef) (hQx : Qx.PosDef) (hlyap : Arᵀ * Px + Px * Ar = -Qx) :
    Matrix.IsHurwitzStable Ar := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv heig
  let vr : Fin n → ℝ := fun i ↦ (v i).re
  let vi : Fin n → ℝ := fun i ↦ (v i).im
  have hquad_re : ∀ (M : Matrix (Fin n) (Fin n) ℝ),
      (star v ⬝ᵥ ((M.map (algebraMap ℝ ℂ)) *ᵥ v)).re =
        (vr ⬝ᵥ (M *ᵥ vr)) + (vi ⬝ᵥ (M *ᵥ vi)) := fun M ↦ by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.coe_algebraMap, Pi.star_apply,
      Complex.star_def, Complex.re_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, vr, vi]
    ring
  have hquad_pos : ∀ {M : Matrix (Fin n) (Fin n) ℝ}, M.PosDef →
      0 < (vr ⬝ᵥ (M *ᵥ vr)) + (vi ⬝ᵥ (M *ᵥ vi)) := fun {M} hM ↦ by
    have hvr_nn : 0 ≤ vr ⬝ᵥ (M *ᵥ vr) := by
      simpa using hM.posSemidef.dotProduct_mulVec_nonneg vr
    have hvi_nn : 0 ≤ vi ⬝ᵥ (M *ᵥ vi) := by
      simpa using hM.posSemidef.dotProduct_mulVec_nonneg vi
    by_cases hvr : vr = 0
    · have hvi : vi ≠ 0 := by
        intro hvi0
        apply hv
        ext i
        apply Complex.ext
        · exact congrFun hvr i
        · exact congrFun hvi0 i
      have hpos : 0 < vi ⬝ᵥ (M *ᵥ vi) := by simpa using hM.dotProduct_mulVec_pos hvi
      linarith
    · have hpos : 0 < vr ⬝ᵥ (M *ᵥ vr) := by simpa using hM.dotProduct_mulVec_pos hvr
      linarith
  have hPx_pos : 0 < (star v ⬝ᵥ ((Px.map (algebraMap ℝ ℂ)) *ᵥ v)).re :=
    (hquad_re Px).symm ▸ hquad_pos hPx
  have hQx_pos : 0 < (star v ⬝ᵥ ((Qx.map (algebraMap ℝ ℂ)) *ᵥ v)).re :=
    (hquad_re Qx).symm ▸ hquad_pos hQx
  have hstar_eig : (Ar.map (algebraMap ℝ ℂ)) *ᵥ (star v) = (star z) • (star v) := by
    ext i
    have hi := congrArg star (congrFun heig i)
    simpa [Matrix.mulVec, dotProduct] using hi
  have hlhs1 : star v ⬝ᵥ (((Arᵀ * Px).map (algebraMap ℝ ℂ)) *ᵥ v) =
      (star z) * (star v ⬝ᵥ ((Px.map (algebraMap ℝ ℂ)) *ᵥ v)) := by
    have hmap : (Arᵀ * Px).map (algebraMap ℝ ℂ) =
        (Ar.map (algebraMap ℝ ℂ))ᵀ * (Px.map (algebraMap ℝ ℂ)) := by
      ext i j; simp [Matrix.mul_apply]
    rw [hmap, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      hstar_eig, smul_dotProduct, smul_eq_mul]
  have hlhs2 : star v ⬝ᵥ (((Px * Ar).map (algebraMap ℝ ℂ)) *ᵥ v) =
      z * (star v ⬝ᵥ ((Px.map (algebraMap ℝ ℂ)) *ᵥ v)) := by
    have hmap : (Px * Ar).map (algebraMap ℝ ℂ) =
        (Px.map (algebraMap ℝ ℂ)) * (Ar.map (algebraMap ℝ ℂ)) := by
      ext i j; simp [Matrix.mul_apply]
    rw [hmap, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hid : (star z + z) * (star v ⬝ᵥ ((Px.map (algebraMap ℝ ℂ)) *ᵥ v)) =
      -(star v ⬝ᵥ ((Qx.map (algebraMap ℝ ℂ)) *ᵥ v)) := by
    calc (star z + z) * (star v ⬝ᵥ ((Px.map (algebraMap ℝ ℂ)) *ᵥ v))
        = star v ⬝ᵥ (((Arᵀ * Px).map (algebraMap ℝ ℂ)) *ᵥ v) +
            star v ⬝ᵥ (((Px * Ar).map (algebraMap ℝ ℂ)) *ᵥ v) := by
            rw [hlhs1, hlhs2]; ring
      _ = star v ⬝ᵥ (((Arᵀ * Px + Px * Ar).map (algebraMap ℝ ℂ)) *ᵥ v) := by
            rw [Matrix.map_add _ (map_add _), Matrix.add_mulVec, dotProduct_add]
      _ = -(star v ⬝ᵥ ((Qx.map (algebraMap ℝ ℂ)) *ᵥ v)) := by
            rw [hlyap, Matrix.map_neg _ (map_neg _), Matrix.neg_mulVec, dotProduct_neg]
  have hre_id := congrArg Complex.re hid
  have hsz : star z + z = ((2 * z.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im]; ring
  rw [hsz] at hre_id
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.neg_re] at hre_id
  nlinarith

/-- Frobenius norm bound on Euclidean matrix-vector multiplication `M *ᵥ w.ofLp`. -/
theorem norm_mulVec_le_sqrt_sum_sq {n ℓ : ℕ} (M : Matrix (Fin n) (Fin ℓ) ℝ)
    (w : EuclideanSpace ℝ (Fin ℓ)) :
    ‖WithLp.toLp 2 (M *ᵥ w.ofLp)‖ ≤
      Real.sqrt (∑ i : Fin n, ∑ j : Fin ℓ, (M i j) ^ 2) * ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_mul
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (M i j))]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin n, ‖(WithLp.toLp 2 (M *ᵥ w.ofLp)) i‖ ^ 2
      = ∑ i : Fin n, (∑ j : Fin ℓ, M i j * w j) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin n, (∑ j : Fin ℓ, (M i j) ^ 2) * (∑ j : Fin ℓ, (w j) ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ w j)
    _ = (∑ i : Fin n, ∑ j : Fin ℓ, (M i j) ^ 2) * ∑ j : Fin ℓ, ‖w j‖ ^ 2 := by
          rw [← Finset.sum_mul]
          simp [Real.norm_eq_abs]

/-- Active-region Lyapunov derivative dissipation using positive definite `Px`, `Qx`, and `Γ`,
together with an explicit uniform residual bound on `Metric.closedBall 0 r_ctrl`. -/
theorem mracLyapunov_deriv_le_of_posDef {n N ℓ : ℕ} [Nonempty (Fin n)]
    {A Ar Qx Px : Matrix (Fin n) (Fin n) ℝ} {B Br Kx : Matrix (Fin n) (Fin ℓ) ℝ}
    {Kr : Matrix (Fin ℓ) (Fin ℓ) ℝ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)}
    {σ : ℝ → ℝ} {Θ : Matrix (Fin N) (Fin ℓ) ℝ}
    {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))}
    {μ : EuclideanSpace ℝ (Fin n) → ℝ} {uTilde : EuclideanSpace ℝ (Fin n) → Fin ℓ → ℝ}
    {x xr : ℝ → EuclideanSpace ℝ (Fin n)} {Θhat : ℝ → Matrix (Fin N) (Fin ℓ) ℝ}
    {r : ℝ → Fin ℓ → ℝ} {t r_ctrl εBar : ℝ}
    (hmatch : IsMRACMatched A Ar B Br Kx Kr) (hPx : Px.PosDef) (hQx : Qx.PosDef)
    (hΓ : Γ.PosDef) (hlyap : Arᵀ * Px + Px * Ar = -Qx)
    (hx : HasDerivAt x (mracPlantVecField A B f (x t)
      (mracControlLaw Kx Kr σ γ μ uTilde (x t) (Θhat t) (r t))) t)
    (hxr : HasDerivAt xr (mracRefVecField Ar Br (xr t) (r t)) t)
    (hΘhat : HasDerivAt Θhat (mracParamUpdate Γ Px B σ γ (x t) (x t - xr t)) t)
    (hμ : μ (x t) = 0) (hx_ball : x t ∈ Metric.closedBall 0 r_ctrl)
    (hres : ∀ y ∈ Metric.closedBall 0 r_ctrl, ‖mracResidual f σ Θ γ y‖ ≤ εBar) :
    let q_min := hQx.isHermitian.minEigenvalue
    let pB := Real.sqrt (∑ i : Fin n, ∑ j : Fin ℓ, ((Px * B) i j) ^ 2)
    let dv := -((x t - xr t).ofLp ⬝ᵥ (Qx *ᵥ (x t - xr t).ofLp)) +
      2 * ((x t - xr t).ofLp ⬝ᵥ ((Px * B) *ᵥ (mracResidual f σ Θ γ (x t)).ofLp))
    HasDerivAt (fun s ↦ mracLyapunov Px Γ⁻¹ (x s - xr s) (Θhat s - Θ)) dv t ∧
      dv ≤ -‖x t - xr t‖ * (q_min * ‖x t - xr t‖ - 2 * pB * εBar) ∧
      (2 * pB * εBar / q_min < ‖x t - xr t‖ → dv < 0) := by
  have hΓ_inv : Γ⁻¹ * Γ = 1 :=
    Matrix.nonsing_inv_mul Γ (isUnit_iff_ne_zero.mpr hΓ.det_pos.ne')
  have hderiv := hasDerivAt_mracLyapunov (Θ := Θ) hmatch hPx.isHermitian.isSymm
    hΓ.inv.isHermitian.isSymm hΓ_inv hlyap hx hxr hΘhat hμ
  have hq_pos : 0 < hQx.isHermitian.minEigenvalue := hQx.minEigenvalue_pos
  have hQ_low : ∀ v : EuclideanSpace ℝ (Fin n),
      hQx.isHermitian.minEigenvalue * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (Qx *ᵥ v.ofLp) := fun v ↦ by
    have hnorm : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
    simpa only [hnorm] using hQx.isHermitian.minEigenvalue_mul_dotProduct_le v.ofLp
  have hpB_bd : ∀ w : EuclideanSpace ℝ (Fin ℓ),
      ‖WithLp.toLp 2 ((Px * B) *ᵥ w.ofLp)‖ ≤
        Real.sqrt (∑ i : Fin n, ∑ j : Fin ℓ, ((Px * B) i j) ^ 2) * ‖w‖ :=
    norm_mulVec_le_sqrt_sum_sq (Px * B)
  have hle := mracLyapunov_deriv_le (xr := xr t) hQ_low hpB_bd (Real.sqrt_nonneg _) hx_ball hres
  refine ⟨hderiv, hle, fun hgt ↦ hle.trans_lt ?_⟩
  have hεBar0 : 0 ≤ εBar := (norm_nonneg _).trans (hres (x t) hx_ball)
  have he_pos : 0 < ‖x t - xr t‖ := lt_of_le_of_lt
    (div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hεBar0) hq_pos.le) hgt
  have hmul : 2 * Real.sqrt (∑ i : Fin n, ∑ j : Fin ℓ, ((Px * B) i j) ^ 2) * εBar <
      hQx.isHermitian.minEigenvalue * ‖x t - xr t‖ := by
    rw [div_lt_iff₀ hq_pos] at hgt
    linarith
  nlinarith

/-- On an interval `[t₀, t₁]` inside the active region outside the ultimate residual ball,
`mracLyapunov Px Γ⁻¹ (x s - xr s) (Θhat s - Θ)` is antitone and `‖x t₁ - xr t₁‖` stays bounded
by `√(V(t₀) / λ_min(Px))`. -/
theorem mracLyapunov_le_of_active_Icc {n N ℓ : ℕ} [Nonempty (Fin n)]
    {A Ar Qx Px : Matrix (Fin n) (Fin n) ℝ} {B Br Kx : Matrix (Fin n) (Fin ℓ) ℝ}
    {Kr : Matrix (Fin ℓ) (Fin ℓ) ℝ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)}
    {σ : ℝ → ℝ} {Θ : Matrix (Fin N) (Fin ℓ) ℝ}
    {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))}
    {μ : EuclideanSpace ℝ (Fin n) → ℝ} {uTilde : EuclideanSpace ℝ (Fin n) → Fin ℓ → ℝ}
    {x xr : ℝ → EuclideanSpace ℝ (Fin n)} {Θhat : ℝ → Matrix (Fin N) (Fin ℓ) ℝ}
    {r : ℝ → Fin ℓ → ℝ} {t₀ t₁ r_ctrl εBar : ℝ} (ht : t₀ ≤ t₁)
    (hmatch : IsMRACMatched A Ar B Br Kx Kr) (hPx : Px.PosDef) (hQx : Qx.PosDef)
    (hΓ : Γ.PosDef) (hlyap : Arᵀ * Px + Px * Ar = -Qx)
    (hres : ∀ y ∈ Metric.closedBall 0 r_ctrl, ‖mracResidual f σ Θ γ y‖ ≤ εBar)
    (hactive : ∀ s ∈ Set.Icc t₀ t₁,
      HasDerivAt x (mracPlantVecField A B f (x s)
        (mracControlLaw Kx Kr σ γ μ uTilde (x s) (Θhat s) (r s))) s ∧
      HasDerivAt xr (mracRefVecField Ar Br (xr s) (r s)) s ∧
      HasDerivAt Θhat (mracParamUpdate Γ Px B σ γ (x s) (x s - xr s)) s ∧
      μ (x s) = 0 ∧
      x s ∈ Metric.closedBall 0 r_ctrl ∧
      2 * Real.sqrt (∑ i : Fin n, ∑ j : Fin ℓ, ((Px * B) i j) ^ 2) * εBar ≤
        hQx.isHermitian.minEigenvalue * ‖x s - xr s‖) :
    mracLyapunov Px Γ⁻¹ (x t₁ - xr t₁) (Θhat t₁ - Θ) ≤
        mracLyapunov Px Γ⁻¹ (x t₀ - xr t₀) (Θhat t₀ - Θ) ∧
      ‖x t₁ - xr t₁‖ ≤
        Real.sqrt (mracLyapunov Px Γ⁻¹ (x t₀ - xr t₀) (Θhat t₀ - Θ) /
          hPx.isHermitian.minEigenvalue) := by
  let V : ℝ → ℝ := fun s ↦ mracLyapunov Px Γ⁻¹ (x s - xr s) (Θhat s - Θ)
  let dv : ℝ → ℝ := fun s ↦ -((x s - xr s).ofLp ⬝ᵥ (Qx *ᵥ (x s - xr s).ofLp)) +
    2 * ((x s - xr s).ofLp ⬝ᵥ ((Px * B) *ᵥ (mracResidual f σ Θ γ (x s)).ofLp))
  have hstep : ∀ s ∈ Set.Icc t₀ t₁, HasDerivAt V (dv s) s ∧ dv s ≤ 0 := fun s hs ↦ by
    obtain ⟨hx, hxr, hΘhat, hμ, hx_ball, herr⟩ := hactive s hs
    obtain ⟨hderiv, hle, _⟩ := mracLyapunov_deriv_le_of_posDef hmatch hPx hQx hΓ hlyap
      hx hxr hΘhat hμ hx_ball hres
    refine ⟨hderiv, hle.trans ?_⟩
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (norm_nonneg _)) (sub_nonneg.mpr herr)
  have hanti : AntitoneOn V (Set.Icc t₀ t₁) := antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Icc t₀ t₁) (fun s hs ↦ (hstep s hs).1.continuousAt.continuousWithinAt)
    (fun s hs ↦ (hstep s (interior_subset hs)).1.hasDerivWithinAt)
    (fun s hs ↦ (hstep s (interior_subset hs)).2)
  have hV_le : V t₁ ≤ V t₀ := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hquad : hPx.isHermitian.minEigenvalue * ‖x t₁ - xr t₁‖ ^ 2 ≤ V t₁ := by
    have hnorm : (x t₁ - xr t₁).ofLp ⬝ᵥ (x t₁ - xr t₁).ofLp = ‖x t₁ - xr t₁‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
    have h1 := hnorm ▸ hPx.isHermitian.minEigenvalue_mul_dotProduct_le (x t₁ - xr t₁).ofLp
    have h2 : 0 ≤ Matrix.trace ((Θhat t₁ - Θ)ᵀ * Γ⁻¹ * (Θhat t₁ - Θ)) := by
      rw [trace_transpose_mul_mul_eq_sum_dotProduct]
      exact Finset.sum_nonneg fun i _ ↦ by
        simpa using hΓ.inv.posSemidef.dotProduct_mulVec_nonneg (fun j ↦ (Θhat t₁ - Θ) j i)
    dsimp [V]
    rw [mracLyapunov_def]
    linarith
  have hPx_pos : 0 < hPx.isHermitian.minEigenvalue := hPx.minEigenvalue_pos
  have hsq : ‖x t₁ - xr t₁‖ ^ 2 ≤ V t₀ / hPx.isHermitian.minEigenvalue := by
    rw [le_div_iff₀ hPx_pos]
    linarith
  exact ⟨hV_le, (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)⟩

end Papers.arxiv_2303_16251

end
