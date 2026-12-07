module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike R Jeffrey, "Elementary catastrophes
   underlying bifurcations of vector fields and PDEs", arXiv:2310.14818,
   https://arxiv.org/abs/2310.14818v2, DOI: https://doi.org/10.1088/1361-6544/ad5637. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2310_14818.Definitions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Reaction-Diffusion Model, Steady States, and $\mathcal{B}$-Determinants

This module formalizes the first half of Section `\label{sec:pde}` of Mike R. Jeffrey,
*Elementary catastrophes underlying bifurcations of vector fields and PDEs* (`arXiv:2310.14818v2`),
under standard Lean axioms: `\label{pde00}`, the line 287 shift to `\label{pde2}`, `C^∞`
regularity, zero-diffusion divergence-free curl dynamics and steady-state stability, polynomial
Jacobian/`\mathcal{B}`/`\mathcal{G}`
automation, and closed-form `\mathcal{B}_1`–`\mathcal{B}_4` (lines 326–332).

## Main declarations

* `rdPreShiftField`, `rdField`, `rdParamField`, `paramSlice_rdParamField`, `rdStream`,
  `rdCurlStream`, `rdPreShiftField_shift_eq`: pre-shift and shifted vector fields, stream
  functions, and shift check.
* `contDiff_rdField`, `contDiff_rdParamField`: global `C^∞` smoothness.
* `rdStream_neg_curl_counterexample`, `rdStream_pos_curl_counterexample`,
  `rdField_zero_diffusion_eq_neg_swapGrad`, `rdField_zero_diffusion_eq_neg_curl`,
  `trace_jacobianMap_rdField_zero_diffusion`, `rdField_zero_diffusion_zero_params_apply`,
  `rdField_zero_diffusion_zero_params_eq_zero_iff`, `jacobianMap_rdField_zero_origin`,
  `rdField_fig9pole_steady_states_iff`, `jacobianMap_rdField_fig9pole`,
  `rdField_zero_diffusion_steady_states_iff`, `rdField_zero_diffusion_pos_params_unique`,
  `jacobianMap_rdField_origin_center`, `jacobianMap_rdField_axial_centers`,
  `rdField_zero_diffusion_opp_signs_classification`: zero-diffusion and stability analysis
  (lines 298–309).
* `bDet_rdField_one`–`bDet_rdField_four`: closed-form `\mathcal{B}_1, \dots, \mathcal{B}_4`.

## Formalization Notes

* Line 287 omits `k^2` in `β, δ` and flips the signs of `α, γ` relative to `\label{pde2}`
  (`rdPreShiftField_shift_eq`).
* Line 298 writes `-\nabla \times \phi` with `\phi = \delta u + \beta v + \frac{1}{2}(\gamma u^2 +
  \alpha v^2) + \frac{1}{4}(u^4 + v^4)`, which produces `(-\partial_v \phi, +\partial_u \phi)`
  instead of `(-\partial_v \phi, -\partial_u \phi)` (`rdStream_neg_curl_counterexample`,
  `rdField_zero_diffusion_eq_neg_curl`).
* Line 309 states `α > 0, γ > 0` for the nine steady states `(i √(-γ), j √(-α))`, whereas real
  solutions require `α < 0, γ < 0` (`rdField_zero_diffusion_steady_states_iff` vs
  `rdField_zero_diffusion_pos_params_unique`).
-/

public section

open Filter Matrix Real
open scoped ContDiff

namespace Papers.arxiv_2310_14818

/-! ### 1. Reaction-diffusion vector fields, shift check, and stream function -/

section VectorFields

/-- Pre-shift two-species reaction-diffusion right-hand side. -/
def rdPreShiftField (k d₁ d₂ μ₁ μ₂ ν₁ ν₂ α₁ α₂ γ₁ γ₂ : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i.val = 0 then -k ^ 2 * d₁ * x 0 + μ₁ * x 0 + μ₂ * x 1 + α₁ * x 1 ^ 2 + α₂ * x 1 ^ 3
  else -k ^ 2 * d₂ * x 1 + ν₁ * x 0 + ν₂ * x 1 + γ₁ * x 0 ^ 2 + γ₂ * x 0 ^ 3

/-- Definitional equation for `rdPreShiftField`. -/
theorem rdPreShiftField_def (k d₁ d₂ μ₁ μ₂ ν₁ ν₂ α₁ α₂ γ₁ γ₂ : ℝ) (x : Fin 2 → ℝ)
    (i : Fin 2) : rdPreShiftField k d₁ d₂ μ₁ μ₂ ν₁ ν₂ α₁ α₂ γ₁ γ₂ x i = if i.val = 0 then
      -k ^ 2 * d₁ * x 0 + μ₁ * x 0 + μ₂ * x 1 + α₁ * x 1 ^ 2 + α₂ * x 1 ^ 3
    else -k ^ 2 * d₂ * x 1 + ν₁ * x 0 + ν₂ * x 1 + γ₁ * x 0 ^ 2 + γ₂ * x 0 ^ 3 := by rfl

/-- First component of `rdPreShiftField`. -/
@[simp, grind =] theorem rdPreShiftField_zero (k d₁ d₂ μ₁ μ₂ ν₁ ν₂ α₁ α₂ γ₁ γ₂ : ℝ)
    (x : Fin 2 → ℝ) : rdPreShiftField k d₁ d₂ μ₁ μ₂ ν₁ ν₂ α₁ α₂ γ₁ γ₂ x 0 =
      -k ^ 2 * d₁ * x 0 + μ₁ * x 0 + μ₂ * x 1 + α₁ * x 1 ^ 2 + α₂ * x 1 ^ 3 := by rfl

/-- Second component of `rdPreShiftField`. -/
@[simp, grind =] theorem rdPreShiftField_one (k d₁ d₂ μ₁ μ₂ ν₁ ν₂ α₁ α₂ γ₁ γ₂ : ℝ)
    (x : Fin 2 → ℝ) : rdPreShiftField k d₁ d₂ μ₁ μ₂ ν₁ ν₂ α₁ α₂ γ₁ γ₂ x 1 =
      -k ^ 2 * d₂ * x 1 + ν₁ * x 0 + ν₂ * x 1 + γ₁ * x 0 ^ 2 + γ₂ * x 0 ^ 3 := by rfl

/-- The two-species reaction-diffusion field `(-(k₁ u + β + α v + v³), -(k₂ v + δ + γ u + u³))`
from `\label{pde2}`. -/
def rdField (k₁ k₂ α β γ δ : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i.val = 0 then -(k₁ * x 0 + β + α * x 1 + x 1 ^ 3)
  else -(k₂ * x 1 + δ + γ * x 0 + x 0 ^ 3)

/-- Definitional equation for `rdField`. -/
theorem rdField_def (k₁ k₂ α β γ δ : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) : rdField k₁ k₂ α β γ δ x i =
    if i.val = 0 then -(k₁ * x 0 + β + α * x 1 + x 1 ^ 3)
    else -(k₂ * x 1 + δ + γ * x 0 + x 0 ^ 3) := by rfl

/-- First component of `rdField`. -/
@[simp, grind =] theorem rdField_zero (k₁ k₂ α β γ δ : ℝ) (x : Fin 2 → ℝ) :
    rdField k₁ k₂ α β γ δ x 0 = -(k₁ * x 0 + β + α * x 1 + x 1 ^ 3) := by rfl

/-- Second component of `rdField`. -/
@[simp, grind =] theorem rdField_one (k₁ k₂ α β γ δ : ℝ) (x : Fin 2 → ℝ) :
    rdField k₁ k₂ α β γ δ x 1 = -(k₂ * x 1 + δ + γ * x 0 + x 0 ^ 3) := by rfl

/-- Parametrized reaction-diffusion field `rdParamField k₁ k₂ ((u, v), (α, β, γ, δ))`. -/
def rdParamField (k₁ k₂ : ℝ) (p : (Fin 2 → ℝ) × (Fin 4 → ℝ)) (i : Fin 2) : ℝ :=
  rdField k₁ k₂ (p.2 0) (p.2 1) (p.2 2) (p.2 3) p.1 i

/-- Definitional equation for `rdParamField`. -/
theorem rdParamField_def (k₁ k₂ : ℝ) (p : (Fin 2 → ℝ) × (Fin 4 → ℝ)) (i : Fin 2) :
    rdParamField k₁ k₂ p i = rdField k₁ k₂ (p.2 0) (p.2 1) (p.2 2) (p.2 3) p.1 i := by rfl

/-- Slice identification `paramSlice (rdParamField k₁ k₂) αp = rdField ...`. -/
@[simp, grind =] theorem paramSlice_rdParamField (k₁ k₂ : ℝ) (αp : Fin 4 → ℝ) :
    paramSlice (rdParamField k₁ k₂) αp = rdField k₁ k₂ (αp 0) (αp 1) (αp 2) (αp 3) := by
  ext x i; rw [paramSlice_apply, rdParamField_def]

/-- Literal zero-diffusion stream function `ϕ(u, v) = δ u + β v + (γ u² + α v²)/2 + (u⁴ + v⁴)/4`
written on line 298 of the source preprint. -/
noncomputable def rdStream (α β γ δ u v : ℝ) : ℝ :=
  δ * u + β * v + (γ * u ^ 2 + α * v ^ 2) / 2 + (u ^ 4 + v ^ 4) / 4

/-- Definitional equation for `rdStream`. -/
theorem rdStream_def (α β γ δ u v : ℝ) : rdStream α β γ δ u v =
    δ * u + β * v + (γ * u ^ 2 + α * v ^ 2) / 2 + (u ^ 4 + v ^ 4) / 4 := by rfl

/-- Evaluation formula for `rdStream`. -/
@[simp, grind =] theorem rdStream_apply (α β γ δ u v : ℝ) : rdStream α β γ δ u v =
    δ * u + β * v + (γ * u ^ 2 + α * v ^ 2) / 2 + (u ^ 4 + v ^ 4) / 4 := by rfl

/-- Sign-corrected zero-diffusion 2D stream function
`ψ(u, v) = (β v + α v²/2 + v⁴/4) - (δ u + γ u²/2 + u⁴/4)` satisfying
`-∇ × (ψ ẑ) = (-∂ψ/∂v, ∂ψ/∂u) = rdField 0 0 α β γ δ`. -/
noncomputable def rdCurlStream (α β γ δ u v : ℝ) : ℝ :=
  (β * v + α * v ^ 2 / 2 + v ^ 4 / 4) - (δ * u + γ * u ^ 2 / 2 + u ^ 4 / 4)

/-- Definitional equation for `rdCurlStream`. -/
theorem rdCurlStream_def (α β γ δ u v : ℝ) : rdCurlStream α β γ δ u v =
    (β * v + α * v ^ 2 / 2 + v ^ 4 / 4) - (δ * u + γ * u ^ 2 / 2 + u ^ 4 / 4) := by rfl

/-- Evaluation formula for `rdCurlStream`. -/
@[simp, grind =] theorem rdCurlStream_apply (α β γ δ u v : ℝ) : rdCurlStream α β γ δ u v =
    (β * v + α * v ^ 2 / 2 + v ^ 4 / 4) - (δ * u + γ * u ^ 2 / 2 + u ^ 4 / 4) := by rfl

/-- Exact line 287 shift identity from `\label{pde00}` at `(u + γ₁/3, v + α₁/3)` to `rdField`. -/
theorem rdPreShiftField_shift_eq (k d₁ d₂ α₁ γ₁ u v : ℝ) :
    rdPreShiftField k d₁ d₂ 0 0 0 0 α₁ (-1) γ₁ (-1) ![u + γ₁ / 3, v + α₁ / 3] =
      rdField (k ^ 2 * d₁) (k ^ 2 * d₂) (-(1 / 3) * α₁ ^ 2)
        (k ^ 2 * d₁ * γ₁ / 3 - 2 / 27 * α₁ ^ 3) (-(1 / 3) * γ₁ ^ 2)
        (k ^ 2 * d₂ * α₁ / 3 - 2 / 27 * γ₁ ^ 3) ![u, v] := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [rdPreShiftField_zero, rdPreShiftField_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, rdField_zero, rdField_one]
  exact ⟨by ring, by ring⟩

end VectorFields

/-! ### 2. Polynomial Jacobian and B/G-determinant automation via `MvPolynomial` -/

section PolyAutomation

open MvPolynomial (C X pderiv eval eval₂ pderiv_mul pderiv_C pderiv_pow pderiv_X pderiv_X_self)

/-- Coordinate Jacobian matrix of a polynomial family `P : ι → MvPolynomial σ ℝ`. -/
theorem jacobianMap_eval_family {ι σ : Type*} [Finite σ] [DecidableEq σ]
    (P : ι → MvPolynomial σ ℝ) (x : σ → ℝ) :
    jacobianMap (fun y i ↦ eval y (P i)) x = Matrix.of fun i j ↦ eval x (pderiv j (P i)) := by
  let _ := Fintype.ofFinite σ; ext i j
  rw [jacobianMap_apply, ((P i).hasFDerivAt_eval x).fderiv]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.of_apply]

private noncomputable def polyBDetSeq {n : ℕ} (P : Fin n → MvPolynomial (Fin n) ℝ) :
    ∀ {m : ℕ}, (Fin m → Fin n) → MvPolynomial (Fin n) ℝ
  | 0, _ => (Matrix.of fun i j ↦ pderiv j (P i)).det
  | m + 1, K => (Matrix.of fun i j ↦ pderiv j
      (Function.update P (K (Fin.last m)) (polyBDetSeq P (Fin.init K)) i)).det

private lemma bDetSeq_eval_family {n : ℕ} (P : Fin n → MvPolynomial (Fin n) ℝ) :
    ∀ {m : ℕ} (K : Fin m → Fin n) (x : Fin n → ℝ),
      bDetSeq (fun y i ↦ eval y (P i)) K x = eval x (polyBDetSeq P K)
  | 0, _, x => by
    rw [bDetSeq_zero, jacobianMap_eval_family]
    simp only [polyBDetSeq, RingHom.map_det, RingHom.mapMatrix_apply]; rfl
  | m + 1, K, x => by
    rw [bDetSeq_succ]
    have hfun : (fun y ↦ Function.update (fun i ↦ eval y (P i)) (K (Fin.last m))
        (bDetSeq (fun z i ↦ eval z (P i)) (Fin.init K) y)) = fun y i ↦ eval y
          (Function.update P (K (Fin.last m)) (polyBDetSeq P (Fin.init K)) i) := by
      ext y i; by_cases hi : i = K (Fin.last m)
      · subst hi; simp only [Function.update_self, bDetSeq_eval_family (m := m) P (Fin.init K) y]
      · simp only [Function.update_of_ne hi]
    rw [hfun, jacobianMap_eval_family]
    simp only [polyBDetSeq, RingHom.map_det, RingHom.mapMatrix_apply]; rfl

private noncomputable def polySlice {n r : ℕ} (P : Fin n → MvPolynomial (Fin n ⊕ Fin r) ℝ)
    (α : Fin r → ℝ) (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  eval₂ C (Sum.elim X (fun j ↦ C (α j))) (P i)

private lemma eval_polySlice_gen {n r : ℕ} (p : MvPolynomial (Fin n ⊕ Fin r) ℝ)
    (α : Fin r → ℝ) (x : Fin n → ℝ) :
    eval x (eval₂ C (Sum.elim X (fun j ↦ C (α j))) p) = eval (Sum.elim x α) p := by
  change eval₂ (RingHom.id ℝ) x _ = eval₂ (RingHom.id ℝ) (Sum.elim x α) p
  rw [← MvPolynomial.eval₂_assoc]
  exact congrArg (fun φ ↦ eval₂ (RingHom.id ℝ) φ p) (by ext (a | b) <;>
    simp only [Sum.elim_inl, Sum.elim_inr, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C,
      RingHom.id_apply])

private lemma pderiv_inl_polySlice {n r : ℕ} (p : MvPolynomial (Fin n ⊕ Fin r) ℝ)
    (α : Fin r → ℝ) (j : Fin n) :
    pderiv j (eval₂ C (Sum.elim X (fun t ↦ C (α t))) p) =
      eval₂ C (Sum.elim X (fun t ↦ C (α t))) (pderiv (Sum.inl j) p) := by
  simpa only [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq, Function.comp_def] using
    (MvPolynomial.aeval_sumElim_pderiv_inl p α j).symm

/-- Symbolic `\mathcal{B}`-determinant sequence for a parametrized polynomial family `P`. -/
noncomputable def polyParamBDetSeq {n r : ℕ} (P : Fin n → MvPolynomial (Fin n ⊕ Fin r) ℝ) :
    ∀ {m : ℕ}, (Fin m → Fin n) → MvPolynomial (Fin n ⊕ Fin r) ℝ
  | 0, _ => (Matrix.of fun i j ↦ pderiv (Sum.inl j) (P i)).det
  | m + 1, K => (Matrix.of fun i j ↦ pderiv (Sum.inl j)
      (Function.update P (K (Fin.last m)) (polyParamBDetSeq P (Fin.init K)) i)).det

/-- Definitional equation for `polyParamBDetSeq`. -/
theorem polyParamBDetSeq_def {n r m : ℕ} (P : Fin n → MvPolynomial (Fin n ⊕ Fin r) ℝ)
    (K : Fin m → Fin n) : polyParamBDetSeq P K = match m, K with
      | 0, _ => (Matrix.of fun i j ↦ pderiv (Sum.inl j) (P i)).det
      | m' + 1, K' => (Matrix.of fun i j ↦ pderiv (Sum.inl j)
          (Function.update P (K' (Fin.last m')) (polyParamBDetSeq P (Fin.init K')) i)).det := by
  cases m <;> rfl

/-- Base case `m = 0` for `polyParamBDetSeq`. -/
@[simp, grind =] theorem polyParamBDetSeq_zero {n r : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin r) ℝ) (K : Fin 0 → Fin n) :
    polyParamBDetSeq P K = (Matrix.of fun i j ↦ pderiv (Sum.inl j) (P i)).det := by rfl

/-- Inductive step `m + 1` for `polyParamBDetSeq`. -/
@[simp, grind =] theorem polyParamBDetSeq_succ {n r m : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin r) ℝ) (K : Fin (m + 1) → Fin n) :
    polyParamBDetSeq P K = (Matrix.of fun i j ↦ pderiv (Sum.inl j)
      (Function.update P (K (Fin.last m)) (polyParamBDetSeq P (Fin.init K)) i)).det := by rfl

private lemma eval₂_polyParamBDetSeq {n r : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin r) ℝ) (α : Fin r → ℝ) :
    ∀ {m : ℕ} (K : Fin m → Fin n), eval₂ C (Sum.elim X (fun t ↦ C (α t)))
      (polyParamBDetSeq P K) = polyBDetSeq (polySlice P α) K
  | 0, K => by
    change MvPolynomial.eval₂Hom C (Sum.elim X fun t ↦ C (α t)) (polyParamBDetSeq P K) = _
    simp only [polyParamBDetSeq_zero, polyBDetSeq, RingHom.map_det, RingHom.mapMatrix_apply]
    exact congrArg Matrix.det (Matrix.ext fun i j ↦ (pderiv_inl_polySlice (P i) α j).symm)
  | m + 1, K => by
    have ih := eval₂_polyParamBDetSeq P α (Fin.init K)
    change MvPolynomial.eval₂Hom C (Sum.elim X fun t ↦ C (α t)) (polyParamBDetSeq P K) = _
    simp only [polyParamBDetSeq_succ, polyBDetSeq, RingHom.map_det, RingHom.mapMatrix_apply]
    refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
    simp only [Matrix.map_apply, Matrix.of_apply, MvPolynomial.coe_eval₂Hom]
    rw [← pderiv_inl_polySlice]; congr 1
    by_cases hi : i = K (Fin.last m)
    · subst hi; simpa only [Function.update_self] using ih
    · simp only [Function.update_of_ne hi, polySlice]

/-- Evaluation of `bDetSeq` on a parametrized polynomial family via `polyParamBDetSeq`. -/
theorem bDetSeq_param_eval_family {n r : ℕ} (P : Fin n → MvPolynomial (Fin n ⊕ Fin r) ℝ)
    {m : ℕ} (K : Fin m → Fin n) (x : Fin n → ℝ) (α : Fin r → ℝ) :
    bDetSeq (fun y i ↦ eval (Sum.elim y α) (P i)) K x =
      eval (Sum.elim x α) (polyParamBDetSeq P K) := by
  have h1 : (fun y i ↦ eval (Sum.elim y α) (P i)) = fun y i ↦ eval y (polySlice P α i) :=
    funext fun y ↦ funext fun i ↦ (eval_polySlice_gen (P i) α y).symm
  rw [h1, bDetSeq_eval_family, ← eval₂_polyParamBDetSeq P α K]
  exact eval_polySlice_gen (polyParamBDetSeq P K) α x

/-- Symbolic augmented system corresponding to `augSystem` on `P`. -/
noncomputable def polyAug {n m : ℕ} (P : Fin n → MvPolynomial (Fin n ⊕ Fin (m + 1)) ℝ)
    (K : Fin m → Fin n) : Fin n ⊕ Fin (m + 1) → MvPolynomial (Fin n ⊕ Fin (m + 1)) ℝ :=
  Sum.elim P fun j ↦ polyParamBDetSeq P
    (fun t : Fin j.val ↦ K ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_of_lt_succ j.isLt)⟩)

/-- Definitional equation for `polyAug`. -/
theorem polyAug_def {n m : ℕ} (P : Fin n → MvPolynomial (Fin n ⊕ Fin (m + 1)) ℝ)
    (K : Fin m → Fin n) : polyAug P K = Sum.elim P fun j ↦ polyParamBDetSeq P
      (fun t : Fin j.val ↦
        K ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_of_lt_succ j.isLt)⟩) := by rfl

/-- State-row evaluation of `polyAug`. -/
@[simp, grind =] theorem polyAug_apply_inl {n m : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin (m + 1)) ℝ) (K : Fin m → Fin n) (i : Fin n) :
    polyAug P K (Sum.inl i) = P i := by rfl

/-- Determinant-row evaluation of `polyAug`. -/
@[simp, grind =] theorem polyAug_apply_inr {n m : ℕ}
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin (m + 1)) ℝ) (K : Fin m → Fin n) (j : Fin (m + 1)) :
    polyAug P K (Sum.inr j) = polyParamBDetSeq P (fun t : Fin j.val ↦
      K ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_of_lt_succ j.isLt)⟩) := by rfl

/-- Evaluation of `gDetSeq` on a parametrized polynomial family via `polyAug`. -/
theorem gDetSeq_eval_family {n m : ℕ} (P : Fin n → MvPolynomial (Fin n ⊕ Fin (m + 1)) ℝ)
    (K : Fin m → Fin n) (x : Fin n → ℝ) (α : Fin (m + 1) → ℝ) :
    gDetSeq (fun p i ↦ eval (Sum.elim p.1 p.2) (P i)) K x α =
      (Matrix.of fun r c : Fin n ⊕ Fin (m + 1) ↦
        eval (Sum.elim x α) (pderiv c (polyAug P K r))).det := by
  rw [gDetSeq_apply]
  have haug : augSystem (fun p i ↦ eval (Sum.elim p.1 p.2) (P i)) K =
      fun q r ↦ eval q (polyAug P K r) := by
    ext q (i | j)
    · simp only [augSystem_apply_inl, polyAug_apply_inl]
      exact congrArg (fun φ ↦ eval φ (P i)) (by ext (a | b) <;> rfl)
    · simp only [augSystem_apply_inr, polyAug_apply_inr]
      have hsub : paramSlice (fun p i ↦ eval (Sum.elim p.1 p.2) (P i)) (q ∘ Sum.inr) =
          fun y i ↦ eval (Sum.elim y (q ∘ Sum.inr)) (P i) :=
        funext fun y ↦ funext fun i ↦ congrFun (paramSlice_apply _ _ y) i
      rw [hsub, bDetSeq_param_eval_family]
      exact congrArg (fun φ ↦ eval φ _) (by ext (a | b) <;> rfl)
  rw [haug, jacobianMap_eval_family]

/-- Polynomial representation of `rdParamField k₁ k₂` in variables `(u, v, α, β, γ, δ)`. -/
noncomputable def rdPoly (k₁ k₂ : ℝ) : Fin 2 → MvPolynomial (Fin 2 ⊕ Fin 4) ℝ
  | ⟨0, _⟩ => -(C k₁ * X (Sum.inl 0) + X (Sum.inr 1) +
      X (Sum.inr 0) * X (Sum.inl 1) + X (Sum.inl 1) ^ 3)
  | ⟨1, _⟩ => -(C k₂ * X (Sum.inl 1) + X (Sum.inr 3) +
      X (Sum.inr 2) * X (Sum.inl 0) + X (Sum.inl 0) ^ 3)

/-- Definitional equation for `rdPoly`. -/
theorem rdPoly_def (k₁ k₂ : ℝ) (i : Fin 2) : rdPoly k₁ k₂ i = match i with
    | ⟨0, _⟩ => -(C k₁ * X (Sum.inl 0) + X (Sum.inr 1) +
        X (Sum.inr 0) * X (Sum.inl 1) + X (Sum.inl 1) ^ 3)
    | ⟨1, _⟩ => -(C k₂ * X (Sum.inl 1) + X (Sum.inr 3) +
        X (Sum.inr 2) * X (Sum.inl 0) + X (Sum.inl 0) ^ 3) := by fin_cases i <;> rfl

/-- First component of `rdPoly`. -/
@[simp, grind =] theorem rdPoly_zero (k₁ k₂ : ℝ) : rdPoly k₁ k₂ 0 = -(C k₁ * X (Sum.inl 0) +
    X (Sum.inr 1) + X (Sum.inr 0) * X (Sum.inl 1) + X (Sum.inl 1) ^ 3) := by rfl

/-- Second component of `rdPoly`. -/
@[simp, grind =] theorem rdPoly_one (k₁ k₂ : ℝ) : rdPoly k₁ k₂ 1 = -(C k₂ * X (Sum.inl 1) +
    X (Sum.inr 3) + X (Sum.inr 2) * X (Sum.inl 0) + X (Sum.inl 0) ^ 3) := by rfl

/-- Evaluation of `rdPoly` reproduces `rdParamField`. -/
theorem rdParamField_eq_eval (k₁ k₂ : ℝ) (p : (Fin 2 → ℝ) × (Fin 4 → ℝ)) (i : Fin 2) :
    rdParamField k₁ k₂ p i = eval (Sum.elim p.1 p.2) (rdPoly k₁ k₂ i) := by
  fin_cases i <;> simp [rdParamField_def]

/-- Evaluation of `rdPoly` at `![α, β, γ, δ]` reproduces `rdField`. -/
theorem rdField_eq_eval (k₁ k₂ α β γ δ : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    rdField k₁ k₂ α β γ δ x i = eval (Sum.elim x (fun j : Fin 4 ↦
      match j with | 0 => α | 1 => β | 2 => γ | 3 => δ)) (rdPoly k₁ k₂ i) := by
  fin_cases i <;> simp

/-- Evaluation of `bDetSeq` on `rdField` via `polyParamBDetSeq (rdPoly k₁ k₂)`. -/
theorem bDetSeq_rdField_eval {m : ℕ} (k₁ k₂ α β γ δ : ℝ) (K : Fin m → Fin 2)
    (x : Fin 2 → ℝ) : bDetSeq (rdField k₁ k₂ α β γ δ) K x =
      eval (Sum.elim x (fun j : Fin 4 ↦ match j with | 0 => α | 1 => β | 2 => γ | 3 => δ))
        (polyParamBDetSeq (rdPoly k₁ k₂) K) := by
  let αp : Fin 4 → ℝ := fun j ↦ match j with | 0 => α | 1 => β | 2 => γ | 3 => δ
  have hfun : rdField k₁ k₂ α β γ δ = fun y i ↦ eval (Sum.elim y αp) (rdPoly k₁ k₂ i) :=
    funext fun y ↦ funext (rdField_eq_eval k₁ k₂ α β γ δ y)
  rw [hfun]; exact bDetSeq_param_eval_family (rdPoly k₁ k₂) K x αp

/-- Symbolic auxiliary polynomial `a = α + 3 v²`. -/
noncomputable def rdAPoly : MvPolynomial (Fin 2 ⊕ Fin 4) ℝ :=
  X (Sum.inr 0) + C 3 * X (Sum.inl 1) ^ 2

/-- Definitional equation for `rdAPoly`. -/
theorem rdAPoly_def : rdAPoly = X (Sum.inr 0) + C 3 * X (Sum.inl 1) ^ 2 := by rfl

/-- Symbolic auxiliary polynomial `c = γ + 3 u²`. -/
noncomputable def rdCPoly : MvPolynomial (Fin 2 ⊕ Fin 4) ℝ :=
  X (Sum.inr 2) + C 3 * X (Sum.inl 0) ^ 2

/-- Definitional equation for `rdCPoly`. -/
theorem rdCPoly_def : rdCPoly = X (Sum.inr 2) + C 3 * X (Sum.inl 0) ^ 2 := by rfl

/-- State partial derivatives of `rdPoly`. -/
theorem pderiv_inl_rdPoly (k₁ k₂ : ℝ) (i j : Fin 2) :
    pderiv (Sum.inl j) (rdPoly k₁ k₂ i) = match i, j with
      | 0, 0 => -C k₁ | 0, 1 => -rdAPoly | 1, 0 => -rdCPoly | 1, 1 => -C k₂ := by
  fin_cases i <;> fin_cases j <;>
    simp [rdPoly_zero, rdPoly_one, rdAPoly_def, rdCPoly_def] <;> simp only [map_ofNat]

/-- One step of the symbolic `\mathcal{B}`-determinant recurrence on `rdPoly k₁ k₂`. -/
noncomputable def rdBStep (k₁ k₂ : ℝ) (idx : Fin 2) (q : MvPolynomial (Fin 2 ⊕ Fin 4) ℝ) :
    MvPolynomial (Fin 2 ⊕ Fin 4) ℝ :=
  (Matrix.of fun i j ↦ pderiv (Sum.inl j) (Function.update (rdPoly k₁ k₂) idx q i)).det

/-- Definitional equation for `rdBStep`. -/
theorem rdBStep_def (k₁ k₂ : ℝ) (idx : Fin 2) (q : MvPolynomial (Fin 2 ⊕ Fin 4) ℝ) :
    rdBStep k₁ k₂ idx q = (Matrix.of fun i j ↦ pderiv (Sum.inl j)
      (Function.update (rdPoly k₁ k₂) idx q i)).det := by rfl

/-- Closed-form formula for `rdBStep k₁ k₂ 0 q`. -/
theorem rdBStep_zero_eq (k₁ k₂ : ℝ) (q : MvPolynomial (Fin 2 ⊕ Fin 4) ℝ) :
    rdBStep k₁ k₂ 0 q = -(C k₂) * pderiv (Sum.inl 0) q + rdCPoly * pderiv (Sum.inl 1) q := by
  simp only [rdBStep_def, Matrix.det_fin_two, Matrix.of_apply, Fin.isValue, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), pderiv_inl_rdPoly]; ring

/-- Closed-form formula for `rdBStep k₁ k₂ 1 q`. -/
theorem rdBStep_one_eq (k₁ k₂ : ℝ) (q : MvPolynomial (Fin 2 ⊕ Fin 4) ℝ) :
    rdBStep k₁ k₂ 1 q = rdAPoly * pderiv (Sum.inl 0) q - C k₁ * pderiv (Sum.inl 1) q := by
  simp only [rdBStep_def, Matrix.det_fin_two, Matrix.of_apply, Fin.isValue, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), pderiv_inl_rdPoly]; ring

/-- Symbolic `\mathcal{B}_1` polynomial `k₁ k₂ - a c`. -/
noncomputable def rdB1Poly (k₁ k₂ : ℝ) : MvPolynomial (Fin 2 ⊕ Fin 4) ℝ := C (k₁ * k₂) -
  (X (Sum.inr 0) + C 3 * X (Sum.inl 1) ^ 2) * (X (Sum.inr 2) + C 3 * X (Sum.inl 0) ^ 2)

/-- Definitional equation for `rdB1Poly`. -/
theorem rdB1Poly_def (k₁ k₂ : ℝ) : rdB1Poly k₁ k₂ = C (k₁ * k₂) - (X (Sum.inr 0) +
    C 3 * X (Sum.inl 1) ^ 2) * (X (Sum.inr 2) + C 3 * X (Sum.inl 0) ^ 2) := by rfl

/-- Symbolic `\mathcal{B}_{2, i}` polynomials for `i : Fin 2`. -/
noncomputable def rdB2Poly (k₁ k₂ : ℝ) (i : Fin 2) : MvPolynomial (Fin 2 ⊕ Fin 4) ℝ :=
  if i.val = 0 then C 6 * (C k₂ * X (Sum.inl 0) * (X (Sum.inr 0) + C 3 * X (Sum.inl 1) ^ 2) -
      X (Sum.inl 1) * (X (Sum.inr 2) + C 3 * X (Sum.inl 0) ^ 2) ^ 2)
  else C 6 * (C k₁ * X (Sum.inl 1) * (X (Sum.inr 2) + C 3 * X (Sum.inl 0) ^ 2) -
      X (Sum.inl 0) * (X (Sum.inr 0) + C 3 * X (Sum.inl 1) ^ 2) ^ 2)

/-- Definitional equation for `rdB2Poly`. -/
theorem rdB2Poly_def (k₁ k₂ : ℝ) (i : Fin 2) : rdB2Poly k₁ k₂ i = if i.val = 0 then
    C 6 * (C k₂ * X (Sum.inl 0) * (X (Sum.inr 0) + C 3 * X (Sum.inl 1) ^ 2) -
      X (Sum.inl 1) * (X (Sum.inr 2) + C 3 * X (Sum.inl 0) ^ 2) ^ 2)
  else C 6 * (C k₁ * X (Sum.inl 1) * (X (Sum.inr 2) + C 3 * X (Sum.inl 0) ^ 2) -
      X (Sum.inl 0) * (X (Sum.inr 0) + C 3 * X (Sum.inl 1) ^ 2) ^ 2) := by rfl

/-- First branch `rdB2Poly k₁ k₂ 0`. -/
@[simp, grind =] theorem rdB2Poly_zero (k₁ k₂ : ℝ) : rdB2Poly k₁ k₂ 0 = C 6 * (C k₂ *
    X (Sum.inl 0) * (X (Sum.inr 0) + C 3 * X (Sum.inl 1) ^ 2) - X (Sum.inl 1) *
      (X (Sum.inr 2) + C 3 * X (Sum.inl 0) ^ 2) ^ 2) := by rfl

/-- Second branch `rdB2Poly k₁ k₂ 1`. -/
@[simp, grind =] theorem rdB2Poly_one (k₁ k₂ : ℝ) : rdB2Poly k₁ k₂ 1 = C 6 * (C k₁ *
    X (Sum.inl 1) * (X (Sum.inr 2) + C 3 * X (Sum.inl 0) ^ 2) - X (Sum.inl 0) *
      (X (Sum.inr 0) + C 3 * X (Sum.inl 1) ^ 2) ^ 2) := by rfl

/-- Evaluation of `rdBStep k₁ k₂ 0` on `rdB1Poly`. -/
theorem rdBStep_zero_rdB1 (k₁ k₂ : ℝ) : rdBStep k₁ k₂ 0 (rdB1Poly k₁ k₂) = rdB2Poly k₁ k₂ 0 := by
  simp only [rdBStep_zero_eq, rdB1Poly_def, rdB2Poly_zero, rdCPoly_def, map_sub, pderiv_mul,
    pderiv_C, map_add, pderiv_pow, pderiv_X_self, pderiv_X, reduceCtorEq, Sum.inl.injEq,
    Pi.single_apply, Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte, mul_zero, zero_mul,
    add_zero, zero_add, mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  simp only [map_ofNat]; ring

/-- Evaluation of `rdBStep k₁ k₂ 1` on `rdB1Poly`. -/
theorem rdBStep_one_rdB1 (k₁ k₂ : ℝ) : rdBStep k₁ k₂ 1 (rdB1Poly k₁ k₂) = rdB2Poly k₁ k₂ 1 := by
  simp only [rdBStep_one_eq, rdB1Poly_def, rdB2Poly_one, rdAPoly_def, map_sub, pderiv_mul,
    pderiv_C, map_add, pderiv_pow, pderiv_X_self, pderiv_X, reduceCtorEq, Sum.inl.injEq,
    Pi.single_apply, Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte, mul_zero, zero_mul,
    add_zero, zero_add, mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  simp only [map_ofNat]; ring

/-- Symbolic `\mathcal{B}_{3, i j}` polynomial `rdBStep k₁ k₂ j (rdB2Poly k₁ k₂ i)`. -/
noncomputable def rdB3Poly (k₁ k₂ : ℝ) (i j : Fin 2) : MvPolynomial (Fin 2 ⊕ Fin 4) ℝ :=
  rdBStep k₁ k₂ j (rdB2Poly k₁ k₂ i)

/-- Definitional equation for `rdB3Poly`. -/
theorem rdB3Poly_def (k₁ k₂ : ℝ) (i j : Fin 2) :
    rdB3Poly k₁ k₂ i j = rdBStep k₁ k₂ j (rdB2Poly k₁ k₂ i) := by rfl

/-- Reduction of `polyParamBDetSeq (rdPoly k₁ k₂)` at length `0`. -/
theorem polyParamBDetSeq_rd_zero (k₁ k₂ : ℝ) (K : Fin 0 → Fin 2) :
    polyParamBDetSeq (rdPoly k₁ k₂) K = rdB1Poly k₁ k₂ := by
  simp only [polyParamBDetSeq_zero, Matrix.det_fin_two, Matrix.of_apply, Fin.isValue,
    pderiv_inl_rdPoly, rdB1Poly_def, rdAPoly_def, rdCPoly_def, map_mul, map_ofNat]; ring

/-- Reduction of `polyParamBDetSeq (rdPoly k₁ k₂)` at length `1`. -/
theorem polyParamBDetSeq_rd_one (k₁ k₂ : ℝ) (K : Fin 1 → Fin 2) :
    polyParamBDetSeq (rdPoly k₁ k₂) K = rdB2Poly k₁ k₂ (K 0) := by
  rw [polyParamBDetSeq_succ, show Fin.init K = Fin.elim0 from Subsingleton.elim _ _,
    polyParamBDetSeq_rd_zero]
  change rdBStep k₁ k₂ (K 0) (rdB1Poly k₁ k₂) = rdB2Poly k₁ k₂ (K 0)
  generalize K 0 = idx; fin_cases idx
  · exact rdBStep_zero_rdB1 k₁ k₂
  · exact rdBStep_one_rdB1 k₁ k₂

/-- Reduction of `polyParamBDetSeq (rdPoly k₁ k₂)` at length `2`. -/
theorem polyParamBDetSeq_rd_two (k₁ k₂ : ℝ) (K : Fin 2 → Fin 2) :
    polyParamBDetSeq (rdPoly k₁ k₂) K = rdB3Poly k₁ k₂ (K 0) (K 1) := by
  have hinit : Fin.init K = (fun _ : Fin 1 ↦ K 0) := funext fun t ↦ by fin_cases t; rfl
  rw [polyParamBDetSeq_succ, hinit, polyParamBDetSeq_rd_one, rdB3Poly_def]; rfl

/-- Reduction of `polyParamBDetSeq (rdPoly k₁ k₂)` at length `3`. -/
theorem polyParamBDetSeq_rd_three (k₁ k₂ : ℝ) (K : Fin 3 → Fin 2) :
    polyParamBDetSeq (rdPoly k₁ k₂) K = rdBStep k₁ k₂ (K 2) (rdB3Poly k₁ k₂ (K 0) (K 1)) := by
  have hinit : Fin.init K = (fun t : Fin 2 ↦ if t.val = 0 then K 0 else K 1) := by
    ext t; fin_cases t <;> rfl
  rw [polyParamBDetSeq_succ, hinit, polyParamBDetSeq_rd_two]; rfl

/-- Closed-form polynomial expression for `rdB3Poly k₁ k₂ 0 0`. -/
theorem rdB3Poly_zero_zero (k₁ k₂ : ℝ) : rdB3Poly k₁ k₂ 0 0 = C 6 * (C (18 * k₂) * X (Sum.inl 0) *
    X (Sum.inl 1) * (X (Sum.inr 2) + C 3 * X (Sum.inl 0) ^ 2) - C (k₂ ^ 2) *
      (X (Sum.inr 0) + C 3 * X (Sum.inl 1) ^ 2) -
    (X (Sum.inr 2) + C 3 * X (Sum.inl 0) ^ 2) ^ 3) := by
  rw [rdB3Poly_def, rdBStep_zero_eq]
  simp only [rdB2Poly_zero, rdCPoly_def, map_sub, pderiv_mul, pderiv_C, map_add, pderiv_pow,
    pderiv_X_self, pderiv_X, reduceCtorEq, Sum.inl.injEq, Pi.single_apply, Fin.isValue,
    one_ne_zero, zero_ne_one, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one,
    Nat.cast_ofNat, Nat.reduceSub, pow_one]
  simp only [map_ofNat, map_mul, map_pow]; ring

/-- Four-component gradient `(∂_u, ∂_v, ∂_α, ∂_γ)` of a polynomial `q` evaluated at `z`. -/
noncomputable def rdGrad4 (z : Fin 2 ⊕ Fin 4 → ℝ) (q : MvPolynomial (Fin 2 ⊕ Fin 4) ℝ)
    (c : Fin 4) : ℝ := eval z (pderiv (match c with
  | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0 | 3 => Sum.inr 2) q)

/-- Definitional equation for `rdGrad4`. -/
theorem rdGrad4_def (z : Fin 2 ⊕ Fin 4 → ℝ) (q : MvPolynomial (Fin 2 ⊕ Fin 4) ℝ) (c : Fin 4) :
    rdGrad4 z q c = eval z (pderiv (match c with
      | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0 | 3 => Sum.inr 2) q) := by rfl

/-- Evaluation of `rdGrad4` on each coordinate `c : Fin 4`. -/
@[simp, grind =] theorem rdGrad4_apply (z : Fin 2 ⊕ Fin 4 → ℝ)
    (q : MvPolynomial (Fin 2 ⊕ Fin 4) ℝ) (c : Fin 4) : rdGrad4 z q c = eval z (pderiv (match c with
      | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0 | 3 => Sum.inr 2) q) := by rfl

/-- Additivity of `rdGrad4`. -/
theorem rdGrad4_add (z : Fin 2 ⊕ Fin 4 → ℝ) (p q : MvPolynomial (Fin 2 ⊕ Fin 4) ℝ) :
    rdGrad4 z (p + q) = rdGrad4 z p + rdGrad4 z q := by
  ext c; fin_cases c <;> simp only [rdGrad4_apply, map_add, Pi.add_apply]

/-- Negation under `rdGrad4`. -/
theorem rdGrad4_neg (z : Fin 2 ⊕ Fin 4 → ℝ) (p : MvPolynomial (Fin 2 ⊕ Fin 4) ℝ) :
    rdGrad4 z (-p) = -rdGrad4 z p := by
  ext c; fin_cases c <;> simp only [rdGrad4_apply, map_neg, Pi.neg_apply]

/-- Constant scalar multiplication under `rdGrad4`. -/
theorem rdGrad4_C_mul (z : Fin 2 ⊕ Fin 4 → ℝ) (a : ℝ) (p : MvPolynomial (Fin 2 ⊕ Fin 4) ℝ) :
    rdGrad4 z (C a * p) = a • rdGrad4 z p := by
  ext c; fin_cases c <;> simp only [rdGrad4_apply, MvPolynomial.pderiv_C_mul, map_mul,
    MvPolynomial.eval_C, Pi.smul_apply, smul_eq_mul]

/-- Constants vanish under `rdGrad4`. -/
theorem rdGrad4_C (z : Fin 2 ⊕ Fin 4 → ℝ) (a : ℝ) : rdGrad4 z (C a) = 0 := by
  ext c; fin_cases c <;> simp only [rdGrad4_apply, pderiv_C, map_zero, Pi.zero_apply]

/-- Product rule for `rdGrad4`. -/
theorem rdGrad4_mul (z : Fin 2 ⊕ Fin 4 → ℝ) (p q : MvPolynomial (Fin 2 ⊕ Fin 4) ℝ) :
    rdGrad4 z (p * q) = eval z p • rdGrad4 z q + eval z q • rdGrad4 z p := by
  ext c; fin_cases c <;> simp only [rdGrad4_apply, pderiv_mul, map_add, map_mul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] <;> ring

/-- Exact `2 × 2` Jacobian matrix of `rdField`. -/
theorem jacobianMap_rdField (k₁ k₂ α β γ δ : ℝ) (x : Fin 2 → ℝ) :
    jacobianMap (rdField k₁ k₂ α β γ δ) x =
      !![-k₁, -(α + 3 * x 1 ^ 2); -(γ + 3 * x 0 ^ 2), -k₂] := by
  let αp : Fin 4 → ℝ := fun j ↦ match j with | 0 => α | 1 => β | 2 => γ | 3 => δ
  have h1 : rdField k₁ k₂ α β γ δ = fun y i ↦ eval y (polySlice (rdPoly k₁ k₂) αp i) :=
    funext fun y ↦ funext fun i ↦ by
      rw [rdField_eq_eval]; exact (eval_polySlice_gen (rdPoly k₁ k₂ i) αp y).symm
  rw [h1, jacobianMap_eval_family]; ext i j
  simp only [Matrix.of_apply, polySlice, pderiv_inl_polySlice, eval_polySlice_gen]
  fin_cases i <;> fin_cases j <;> simp [αp]

end PolyAutomation

/-! ### 3. Smoothness, zero-diffusion dynamics, steady states, and `\mathcal{B}`-determinants -/

section ZeroDiffusionAndB

/-- The reaction-diffusion vector field `rdField` is globally `C^∞`. -/
theorem contDiff_rdField (k₁ k₂ α β γ δ : ℝ) : ContDiff ℝ ∞ (rdField k₁ k₂ α β γ δ) := by
  rw [contDiff_pi]; intro i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, rdField_zero]; fun_prop
  · simp only [Fin.mk_one, Fin.isValue, rdField_one]; fun_prop

/-- The four-parameter reaction-diffusion family `rdParamField` is globally `C^∞`. -/
theorem contDiff_rdParamField (k₁ k₂ : ℝ) : ContDiff ℝ ∞ (rdParamField k₁ k₂) := by
  rw [contDiff_pi]; intro i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, rdParamField_def, rdField_zero]; fun_prop
  · simp only [Fin.mk_one, Fin.isValue, rdParamField_def, rdField_one]; fun_prop

/-- When `k₁ = k₂ = 0`, `rdField` equals `(-∂ϕ/∂v, -∂ϕ/∂u)` (negated partial derivatives in
swapped coordinates, not a 2D curl or skew-gradient) for the literal function `rdStream` of
line 298. -/
theorem rdField_zero_diffusion_eq_neg_swapGrad (α β γ δ : ℝ) (x : Fin 2 → ℝ) :
    rdField 0 0 α β γ δ x 0 = -deriv (fun v ↦ rdStream α β γ δ (x 0) v) (x 1) ∧
    rdField 0 0 α β γ δ x 1 = -deriv (fun u ↦ rdStream α β γ δ u (x 1)) (x 0) := by
  have hpoly (c₀ c₁ c₂ t : ℝ) : HasDerivAt (fun s : ℝ ↦ c₀ + c₁ * s + c₂ * s ^ 2 / 2 +
      s ^ 4 / 4) (c₁ + c₂ * t + t ^ 3) t := by
    have h1 := ((hasDerivAt_id t).const_mul c₁).const_add c₀
    have h2 := ((hasDerivAt_pow 2 t).const_mul c₂).div_const 2
    have h3 := (hasDerivAt_pow 4 t).div_const 4
    convert (h1.add h2).add h3 using 1
    · ext s; simp only [Pi.add_apply, id_eq]
    · norm_num; ring
  have hd1 : HasDerivAt (fun v ↦ rdStream α β γ δ (x 0) v) (β + α * x 1 + x 1 ^ 3) (x 1) := by
    convert hpoly (δ * x 0 + γ * x 0 ^ 2 / 2 + x 0 ^ 4 / 4) β α (x 1) using 1
    ext v; simp only [rdStream_def]; ring
  have hd0 : HasDerivAt (fun u ↦ rdStream α β γ δ u (x 1)) (δ + γ * x 0 + x 0 ^ 3) (x 0) := by
    convert hpoly (β * x 1 + α * x 1 ^ 2 / 2 + x 1 ^ 4 / 4) δ γ (x 0) using 1
    ext u; simp only [rdStream_def]; ring
  rw [hd1.deriv, hd0.deriv]; simp [rdField_zero, rdField_one]

/-- Counterexample to the negative 2D curl convention `-∇ × ϕ = (-∂ϕ/∂v, +∂ϕ/∂u)` on line 298:
at `α = β = γ = δ = 0` and `(u, v) = (1, 0)`, `rdField 0 0 0 0 0 0 ![1, 0] 1 = -1 ≠ 1`. -/
theorem rdStream_neg_curl_counterexample :
    rdField 0 0 0 0 0 0 ![1, 0] 1 ≠ deriv (fun u ↦ rdStream 0 0 0 0 u 0) 1 := by
  have h := (rdField_zero_diffusion_eq_neg_swapGrad 0 0 0 0 ![1, 0]).2
  simp only [rdField_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_mul, zero_add, one_pow] at h ⊢
  linarith

/-- Counterexample to the positive 2D curl convention `∇ × ϕ = (+∂ϕ/∂v, -∂ϕ/∂u)` on line 298:
at `α = β = γ = δ = 0` and `(u, v) = (0, 1)`, `rdField 0 0 0 0 0 0 ![0, 1] 0 = -1 ≠ 1`. -/
theorem rdStream_pos_curl_counterexample :
    rdField 0 0 0 0 0 0 ![0, 1] 0 ≠ deriv (fun v ↦ rdStream 0 0 0 0 0 v) 1 := by
  have h := (rdField_zero_diffusion_eq_neg_swapGrad 0 0 0 0 ![0, 1]).1
  simp only [rdField_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_mul, zero_add, one_pow] at h ⊢
  linarith

/-- Repaired line 298 stream-function identity: when `k₁ = k₂ = 0`, `rdField` equals the
negative 2D curl `-∇ × (ψ ẑ) = (-∂ψ/∂v, +∂ψ/∂u)` of `rdCurlStream`. -/
theorem rdField_zero_diffusion_eq_neg_curl (α β γ δ : ℝ) (x : Fin 2 → ℝ) :
    rdField 0 0 α β γ δ x 0 = -deriv (fun v ↦ rdCurlStream α β γ δ (x 0) v) (x 1) ∧
    rdField 0 0 α β γ δ x 1 = deriv (fun u ↦ rdCurlStream α β γ δ u (x 1)) (x 0) := by
  have hpoly (c₀ c₁ c₂ t : ℝ) : HasDerivAt (fun s : ℝ ↦ c₀ + c₁ * s + c₂ * s ^ 2 / 2 +
      s ^ 4 / 4) (c₁ + c₂ * t + t ^ 3) t := by
    have h1 := ((hasDerivAt_id t).const_mul c₁).const_add c₀
    have h2 := ((hasDerivAt_pow 2 t).const_mul c₂).div_const 2
    have h3 := (hasDerivAt_pow 4 t).div_const 4
    convert (h1.add h2).add h3 using 1
    · ext s; simp only [Pi.add_apply, id_eq]
    · norm_num; ring
  have hd1 : HasDerivAt (fun v ↦ rdCurlStream α β γ δ (x 0) v) (β + α * x 1 + x 1 ^ 3) (x 1) := by
    convert hpoly (-(δ * x 0 + γ * x 0 ^ 2 / 2 + x 0 ^ 4 / 4)) β α (x 1) using 1
    ext v; simp only [rdCurlStream_def]; ring
  have hd0 : HasDerivAt (fun u ↦ rdCurlStream α β γ δ u (x 1))
      (-(δ + γ * x 0 + x 0 ^ 3)) (x 0) := by
    convert (hpoly (-(β * x 1 + α * x 1 ^ 2 / 2 + x 1 ^ 4 / 4)) δ γ (x 0)).neg using 1
    ext u; simp only [rdCurlStream_def, Pi.neg_apply]; ring
  rw [hd1.deriv, hd0.deriv]; simp [rdField_zero, rdField_one]

/-- When `k₁ = k₂ = 0`, the divergence (Jacobian trace) of `rdField` vanishes identically. -/
theorem trace_jacobianMap_rdField_zero_diffusion (α β γ δ : ℝ) (x : Fin 2 → ℝ) :
    Matrix.trace (jacobianMap (rdField 0 0 α β γ δ) x) = 0 := by
  rw [jacobianMap_rdField, Matrix.trace, Fin.sum_univ_two]; simp

/-- Line 298 & Fig. `\label{fig:9pole}` (left): when `k₁ = k₂ = 0` and `α = β = γ = δ = 0`,
`rdField` evaluates to `(-v³, -u³)`. -/
theorem rdField_zero_diffusion_zero_params_apply (u v : ℝ) :
    rdField 0 0 0 0 0 0 ![u, v] = ![-v ^ 3, -u ^ 3] := by
  rw [funext_iff, Fin.forall_fin_two]; simp

/-- Line 298 & Fig. `\label{fig:9pole}` (left): when `k₁ = k₂ = 0` and `α = β = γ = δ = 0`,
the origin `(0, 0)` is the unique steady state of `rdField`. -/
theorem rdField_zero_diffusion_zero_params_eq_zero_iff (x : Fin 2 → ℝ) :
    rdField 0 0 0 0 0 0 x = 0 ↔ x = 0 := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [rdField_zero, rdField_one, Pi.zero_apply, zero_mul, zero_add, add_zero, neg_eq_zero,
    pow_eq_zero_iff (by norm_num : 3 ≠ 0)]
  exact ⟨fun ⟨hv, hu⟩ ↦ funext (Fin.forall_fin_two.mpr ⟨hu, hv⟩), fun h ↦ by simp [h]⟩

/-- Line 300 & Fig. `\label{fig:9pole}`: at `α = β = γ = δ = 0` and `(u, v) = (0, 0)`, the
Jacobian matrix is `diagonal ![-k₁, -k₂]`, with trace `-(k₁ + k₂)` (`< 0` for `k₁, k₂ > 0`) and
determinant `k₁ * k₂` (`> 0` for `k₁, k₂ > 0`). -/
theorem jacobianMap_rdField_zero_origin (k₁ k₂ : ℝ) :
    jacobianMap (rdField k₁ k₂ 0 0 0 0) 0 = Matrix.diagonal ![-k₁, -k₂] ∧
      Matrix.trace (jacobianMap (rdField k₁ k₂ 0 0 0 0) 0) = -(k₁ + k₂) ∧
      (jacobianMap (rdField k₁ k₂ 0 0 0 0) 0).det = k₁ * k₂ ∧
      (0 < k₁ → 0 < k₂ →
        Matrix.trace (jacobianMap (rdField k₁ k₂ 0 0 0 0) 0) < 0 ∧
        0 < (jacobianMap (rdField k₁ k₂ 0 0 0 0) 0).det) := by
  have hjac : jacobianMap (rdField k₁ k₂ 0 0 0 0) 0 = Matrix.diagonal ![-k₁, -k₂] := by
    rw [jacobianMap_rdField]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have htr : Matrix.trace (jacobianMap (rdField k₁ k₂ 0 0 0 0) 0) = -(k₁ + k₂) := by
    rw [hjac, Matrix.trace_diagonal, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have hdet : (jacobianMap (rdField k₁ k₂ 0 0 0 0) 0).det = k₁ * k₂ := by
    rw [hjac, Matrix.det_diagonal, Fin.prod_univ_two]; simp
  exact ⟨hjac, htr, hdet, fun hk₁ hk₂ ↦ ⟨by linarith, by rw [hdet]; exact mul_pos hk₁ hk₂⟩⟩

/-- Fig. `\label{fig:9pole}` (right): when `k₁ = k₂ = 2` and `α = β = γ = δ = 0`, the steady
states are `(0, 0)`, `(√2, -√2)`, and `(-√2, √2)`. -/
theorem rdField_fig9pole_steady_states_iff (x : Fin 2 → ℝ) :
    rdField 2 2 0 0 0 0 x = 0 ↔
      x = 0 ∨ x = ![Real.sqrt 2, -Real.sqrt 2] ∨ x = ![-Real.sqrt 2, Real.sqrt 2] := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcp : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring, hsq]
  have hcn : (-Real.sqrt 2) ^ 3 = -(2 * Real.sqrt 2) := by rw [neg_pow, hcp]; ring
  constructor
  · intro h; rw [funext_iff, Fin.forall_fin_two] at h
    simp only [rdField_zero, rdField_one, Pi.zero_apply, zero_mul, add_zero, neg_eq_zero] at h
    have hu : x 0 = -(x 1 ^ 3 / 2) := by linarith [h.1]
    have hv : (x 1 * (2 - x 1 ^ 2)) * ((2 + x 1 ^ 2) * (4 + x 1 ^ 4)) = 0 := by
      have h2 := h.2; rw [hu] at h2; linarith
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hv).resolve_right (by positivity)) with hv0 | hv2
    · left; rw [funext_iff, Fin.forall_fin_two]; exact ⟨by simp [hu, hv0], hv0⟩
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hsq]; linarith :
          x 1 ^ 2 = Real.sqrt 2 ^ 2) with hv_eq | hv_eq
      · right; right; rw [funext_iff, Fin.forall_fin_two]
        exact ⟨by simp only [Matrix.cons_val_zero, hu, hv_eq, hcp]; ring, by simpa using hv_eq⟩
      · right; left; rw [funext_iff, Fin.forall_fin_two]
        exact ⟨by simp only [Matrix.cons_val_zero, hu, hv_eq, hcn]; ring, by simpa using hv_eq⟩
  · rintro (rfl | rfl | rfl) <;> rw [funext_iff, Fin.forall_fin_two]
    · simp
    · exact ⟨by simp only [rdField_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Pi.zero_apply, zero_mul, add_zero, hcn]; ring,
        by simp only [rdField_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Pi.zero_apply, zero_mul, add_zero, hcp]; ring⟩
    · exact ⟨by simp only [rdField_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Pi.zero_apply, zero_mul, add_zero, hcp]; ring,
        by simp only [rdField_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Pi.zero_apply, zero_mul, add_zero, hcn]; ring⟩

/-- Fig. `\label{fig:9pole}` (right) stability data at `k₁ = k₂ = 2`, `α = β = γ = δ = 0`:
`(0, 0)` is attracting (`det = 4 > 0`, `trace = -4 < 0`) while `(√2, -√2)` and `(-√2, √2)` are
saddles (`det = -32 < 0`). -/
theorem jacobianMap_rdField_fig9pole :
    (jacobianMap (rdField 2 2 0 0 0 0) 0).det = 4 ∧
      Matrix.trace (jacobianMap (rdField 2 2 0 0 0 0) 0) = -4 ∧
      (jacobianMap (rdField 2 2 0 0 0 0) ![Real.sqrt 2, -Real.sqrt 2]).det = -32 ∧
      (jacobianMap (rdField 2 2 0 0 0 0) ![-Real.sqrt 2, Real.sqrt 2]).det = -32 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [jacobianMap_rdField, Matrix.det_fin_two]; norm_num
  · rw [jacobianMap_rdField, Matrix.trace, Fin.sum_univ_two]; norm_num
  · rw [jacobianMap_rdField, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, neg_sq, hsq]; norm_num
  · rw [jacobianMap_rdField, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, neg_sq, hsq]; norm_num

/-- Repaired line 309 characterization: for `k₁ = k₂ = 0, β = δ = 0` and `α < 0, γ < 0`, the
homogeneous steady states are the nine points `(i √(-γ), j √(-α))` with `i, j ∈ {-1, 0, 1}`. -/
theorem rdField_zero_diffusion_steady_states_iff {α γ : ℝ} (hα : α < 0) (hγ : γ < 0)
    (x : Fin 2 → ℝ) : rdField 0 0 α 0 γ 0 x = 0 ↔
      (∃ i ∈ ({-1, 0, 1} : Set ℝ), x 0 = i * Real.sqrt (-γ)) ∧
      (∃ j ∈ ({-1, 0, 1} : Set ℝ), x 1 = j * Real.sqrt (-α)) := by
  have hfac (t c : ℝ) (hc : c < 0) : t * (c + t ^ 2) = 0 ↔
      ∃ i ∈ ({-1, 0, 1} : Set ℝ), t = i * Real.sqrt (-c) := by
    constructor
    · intro h; rcases mul_eq_zero.mp h with rfl | _
      · exact ⟨0, by simp, by simp⟩
      · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [Real.sq_sqrt (by linarith)]; linarith :
            t ^ 2 = Real.sqrt (-c) ^ 2) with rfl | rfl
        · exact ⟨1, by simp, by simp⟩
        · exact ⟨-1, by simp, by simp⟩
    · rintro ⟨i, hi, rfl⟩
      rcases hi with rfl | rfl | rfl <;> simp [Real.mul_self_sqrt (by linarith : 0 ≤ -c), sq]
  rw [funext_iff, Fin.forall_fin_two]
  simp only [rdField_zero, rdField_one, Pi.zero_apply, zero_mul, add_zero, zero_add, neg_eq_zero]
  have h1 : x 1 * (α + x 1 ^ 2) = 0 ↔ α * x 1 + x 1 ^ 3 = 0 := by constructor <;> intro <;> linarith
  have h0 : x 0 * (γ + x 0 ^ 2) = 0 ↔ γ * x 0 + x 0 ^ 3 = 0 := by constructor <;> intro <;> linarith
  rw [← h1, ← h0, hfac (x 1) α hα, hfac (x 0) γ hγ, and_comm]

/-- When `k₁ = k₂ = 0, β = δ = 0` and `α > 0, γ > 0` (the sign stated in line 309), `(0, 0)` is
the unique steady state. -/
theorem rdField_zero_diffusion_pos_params_unique {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (x : Fin 2 → ℝ) : rdField 0 0 α 0 γ 0 x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; ext i; fin_cases i <;> simp⟩
  rw [funext_iff, Fin.forall_fin_two] at h
  simp only [rdField_zero, rdField_one, Pi.zero_apply, zero_mul, add_zero, zero_add,
    neg_eq_zero] at h
  ext i; fin_cases i
  · exact (mul_eq_zero.mp (by linarith [h.2] : x 0 * (γ + x 0 ^ 2) = 0)).resolve_right
      (by nlinarith [sq_nonneg (x 0)])
  · exact (mul_eq_zero.mp (by linarith [h.1] : x 1 * (α + x 1 ^ 2) = 0)).resolve_right
      (by nlinarith [sq_nonneg (x 1)])

/-- Line 309 Jacobian at `(0, 0)` for `β = δ = 0`: trace is `-(k₁ + k₂)` and determinant is
`k₁ * k₂ - α * γ`. -/
theorem jacobianMap_rdField_origin_center (k₁ k₂ α γ : ℝ) :
    Matrix.trace (jacobianMap (rdField k₁ k₂ α 0 γ 0) 0) = -(k₁ + k₂) ∧
      (jacobianMap (rdField k₁ k₂ α 0 γ 0) 0).det = k₁ * k₂ - α * γ := by
  rw [jacobianMap_rdField, Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]
  simp only [Matrix.diag_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero]; exact ⟨by ring, by ring⟩

/-- Line 309 axial centers: for `β = δ = 0` and `α < 0, γ < 0`, at `(±√(-γ), 0)` and
`(0, ±√(-α))`, the Jacobian trace is `-(k₁ + k₂)` and determinant is `k₁ * k₂ + 2 * α * γ`
(`> 0` whenever `0 ≤ k₁, 0 ≤ k₂`). -/
theorem jacobianMap_rdField_axial_centers {k₁ k₂ α γ : ℝ} (hα : α < 0) (hγ : γ < 0) :
    let pts : Set (Fin 2 → ℝ) :=
      {![Real.sqrt (-γ), 0], ![-Real.sqrt (-γ), 0], ![0, Real.sqrt (-α)], ![0, -Real.sqrt (-α)]}
    ∀ x ∈ pts,
      Matrix.trace (jacobianMap (rdField k₁ k₂ α 0 γ 0) x) = -(k₁ + k₂) ∧
      (jacobianMap (rdField k₁ k₂ α 0 γ 0) x).det = k₁ * k₂ + 2 * α * γ ∧
      (0 ≤ k₁ → 0 ≤ k₂ → 0 < (jacobianMap (rdField k₁ k₂ α 0 γ 0) x).det) := by
  intro pts x hx
  have hsqγ : Real.sqrt (-γ) ^ 2 = -γ := Real.sq_sqrt (by linarith)
  have hsqα : Real.sqrt (-α) ^ 2 = -α := Real.sq_sqrt (by linarith)
  have htr : Matrix.trace (jacobianMap (rdField k₁ k₂ α 0 γ 0) x) = -(k₁ + k₂) := by
    rw [jacobianMap_rdField, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have hdet : (jacobianMap (rdField k₁ k₂ α 0 γ 0) x).det = k₁ * k₂ + 2 * α * γ := by
    rcases hx with rfl | rfl | rfl | rfl <;>
      · rw [jacobianMap_rdField, Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, add_zero, neg_sq, hsqγ, hsqα]; ring
  exact ⟨htr, hdet, fun hk₁ hk₂ ↦ by
    rw [hdet]; have hαγ := mul_pos_of_neg_of_neg hα hγ; nlinarith [mul_nonneg hk₁ hk₂]⟩

/-- Line 309 opposing-signs classification: when `k₁ = k₂ = 0`, `β = δ = 0`, and `α * γ < 0`,
`(0, 0)` is a center (`det > 0`), whereas nonzero steady states exist and every nonzero steady
state is a saddle (`det = 2 * α * γ < 0`). -/
theorem rdField_zero_diffusion_opp_signs_classification {α γ : ℝ} (hαγ : α * γ < 0) :
    rdField 0 0 α 0 γ 0 0 = 0 ∧
      Matrix.trace (jacobianMap (rdField 0 0 α 0 γ 0) 0) = 0 ∧
      0 < (jacobianMap (rdField 0 0 α 0 γ 0) 0).det ∧
      (∃ x : Fin 2 → ℝ, x ≠ 0 ∧ rdField 0 0 α 0 γ 0 x = 0) ∧
      ∀ x : Fin 2 → ℝ, rdField 0 0 α 0 γ 0 x = 0 → x ≠ 0 →
        Matrix.trace (jacobianMap (rdField 0 0 α 0 γ 0) x) = 0 ∧
        (jacobianMap (rdField 0 0 α 0 γ 0) x).det = 2 * α * γ ∧
        (jacobianMap (rdField 0 0 α 0 γ 0) x).det < 0 := by
  obtain ⟨htr0, hdet0⟩ := jacobianMap_rdField_origin_center 0 0 α γ
  have hsqrt_cub (t : ℝ) (ht : 0 < t) : Real.sqrt t ^ 3 = t * Real.sqrt t := by
    rw [show Real.sqrt t ^ 3 = Real.sqrt t ^ 2 * Real.sqrt t by ring, Real.sq_sqrt ht.le]
  have hex : ∃ x : Fin 2 → ℝ, x ≠ 0 ∧ rdField 0 0 α 0 γ 0 x = 0 := by
    rcases mul_neg_iff.mp hαγ with ⟨_, hγ⟩ | ⟨hα, _⟩
    · exact ⟨![Real.sqrt (-γ), 0], fun h ↦ (Real.sqrt_pos.mpr (by linarith : 0 < -γ)).ne'
        (by simpa using congrFun h 0), funext fun i ↦ by
          fin_cases i <;> simp [hsqrt_cub (-γ) (by linarith)]⟩
    · exact ⟨![0, Real.sqrt (-α)], fun h ↦ (Real.sqrt_pos.mpr (by linarith : 0 < -α)).ne'
        (by simpa using congrFun h 1), funext fun i ↦ by
          fin_cases i <;> simp [hsqrt_cub (-α) (by linarith)]⟩
  refine ⟨by ext i; fin_cases i <;> simp, by linarith, by linarith, hex, fun x hFx hxne ↦ ?_⟩
  have htr := trace_jacobianMap_rdField_zero_diffusion α 0 γ 0 x
  rw [funext_iff, Fin.forall_fin_two] at hFx
  simp only [rdField_zero, rdField_one, Pi.zero_apply, zero_mul, add_zero, zero_add,
    neg_eq_zero] at hFx
  have h1 : x 1 * (α + x 1 ^ 2) = 0 := by linarith [hFx.1]
  have h0 : x 0 * (γ + x 0 ^ 2) = 0 := by linarith [hFx.2]
  have hdet_val : (jacobianMap (rdField 0 0 α 0 γ 0) x).det = 2 * α * γ := by
    rw [jacobianMap_rdField, Matrix.det_fin_two]
    simp only [neg_zero, Fin.isValue, neg_add_rev, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, mul_zero, zero_sub]
    rcases mul_neg_iff.mp hαγ with ⟨_, _⟩ | ⟨_, _⟩
    · have hx1 : x 1 = 0 := (mul_eq_zero.mp h1).resolve_right (by nlinarith [sq_nonneg (x 1)])
      have hx0_ne : x 0 ≠ 0 := fun hx0 ↦ hxne (by ext i; fin_cases i <;> simp [hx0, hx1])
      rw [hx1, (by linarith [(mul_eq_zero.mp h0).resolve_left hx0_ne] : x 0 ^ 2 = -γ)]; ring
    · have hx0 : x 0 = 0 := (mul_eq_zero.mp h0).resolve_right (by nlinarith [sq_nonneg (x 0)])
      have hx1_ne : x 1 ≠ 0 := fun hx1 ↦ hxne (by ext i; fin_cases i <;> simp [hx0, hx1])
      rw [hx0, (by linarith [(mul_eq_zero.mp h1).resolve_left hx1_ne] : x 1 ^ 2 = -α)]; ring
  exact ⟨htr, hdet_val, by linarith⟩

/-- Exact formula `\mathcal{B}_1 = k₁ k₂ - a c` where `a = α + 3 v²`, `c = γ + 3 u²`. -/
theorem bDet_rdField_one (k₁ k₂ α β γ δ : ℝ) (x : Fin 2 → ℝ) :
    bDet (rdField k₁ k₂ α β γ δ) 1 x = k₁ * k₂ - (α + 3 * x 1 ^ 2) * (γ + 3 * x 0 ^ 2) := by
  rw [bDet_succ_eq_bDetSeq_zero, bDetSeq_rdField_eval, polyParamBDetSeq_rd_zero]
  simp [rdB1Poly_def]

/-- Exact formula `\mathcal{B}_2 = 6(k₂ u a - v c²)` where `a = α + 3 v²`, `c = γ + 3 u²`. -/
theorem bDet_rdField_two (k₁ k₂ α β γ δ : ℝ) (x : Fin 2 → ℝ) : bDet (rdField k₁ k₂ α β γ δ) 2 x =
    6 * (k₂ * x 0 * (α + 3 * x 1 ^ 2) - x 1 * (γ + 3 * x 0 ^ 2) ^ 2) := by
  rw [bDet_succ_eq_bDetSeq_zero, bDetSeq_rdField_eval, polyParamBDetSeq_rd_one]
  simp [rdB2Poly_zero]

/-- Exact formula `\mathcal{B}_3 = 6(18 k₂ u v c - k₂² a - c³)`. -/
theorem bDet_rdField_three (k₁ k₂ α β γ δ : ℝ) (x : Fin 2 → ℝ) :
    bDet (rdField k₁ k₂ α β γ δ) 3 x = 6 * (18 * k₂ * x 0 * x 1 * (γ + 3 * x 0 ^ 2) -
      k₂ ^ 2 * (α + 3 * x 1 ^ 2) - (γ + 3 * x 0 ^ 2) ^ 3) := by
  rw [bDet_succ_eq_bDetSeq_zero, bDetSeq_rdField_eval, polyParamBDetSeq_rd_two,
    rdB3Poly_zero_zero]; simp

/-- Exact formula `\mathcal{B}_4 = 72 k₂ (3 u c² - 2 k₂ v c - 9 k₂ u² v)`. -/
theorem bDet_rdField_four (k₁ k₂ α β γ δ : ℝ) (x : Fin 2 → ℝ) : bDet (rdField k₁ k₂ α β γ δ) 4 x =
    72 * k₂ * (3 * x 0 * (γ + 3 * x 0 ^ 2) ^ 2 - 2 * k₂ * x 1 * (γ + 3 * x 0 ^ 2) -
      9 * k₂ * x 0 ^ 2 * x 1) := by
  rw [bDet_succ_eq_bDetSeq_zero, bDetSeq_rdField_eval, polyParamBDetSeq_rd_three,
    rdBStep_zero_eq, rdB3Poly_zero_zero]
  simp only [Fin.isValue, rdCPoly_def, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
    map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X,
    reduceCtorEq, Sum.inl.injEq, Pi.single_apply, one_ne_zero, zero_ne_one, ↓reduceIte, mul_zero,
    zero_mul, add_zero, zero_add, mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  simp only [map_ofNat, map_mul, map_sub, map_add, map_pow, map_neg, map_zero,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]; ring

end ZeroDiffusionAndB

end Papers.arxiv_2310_14818
