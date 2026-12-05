module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Shuhao Yan, Eilyan Bitar, "A
   Distributionally Robust Approach to Regret Optimal Control using the Wasserstein Distance",
   arXiv:2304.06783v2, https://arxiv.org/abs/2304.06783v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Papers.arxiv_2304_06783.SystemModel
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Quadratic Control Cost, Noncausal Oracle, Regret, MROC, and DROC

Formalization of Sections II-C and II-D (`Formulation.tex`) of Al Taha, Yan, and Bitar, *A
Distributionally Robust Approach to Regret Optimal Control using the Wasserstein Distance*
(`arXiv:2304.06783`), inside `namespace Papers.«arxiv-2304.06783»`:

1. **Quadratic Cost, Control Hessian, and Optimal Noncausal Controller**: cost `J(u, w)`, positive
   definite Hessian `D = R + Fᵀ Q F`, optimal noncausal gain `K^\star = -D⁻¹ Fᵀ Q G` and oracle
   `u^\star(w) = K^\star w`, completing the square, global optimality among arbitrary nonlinear
   controllers, and uniqueness.
2. **Regret and Quadratic-Form Structure**: pointwise regret `R(K, w) = wᵀ C_K w`, PSD regret
   matrix `C_K = (K - K^\star)ᵀ D (K - K^\star)`, nonnegativity, and convexity in `K`.
3. **Expected Cost, Expected Regret, MROC, and DROC**: second-moment trace representations,
   second-moment invariance of expected regret, and minimax formulations `mrocOptimalValue` and
   `drocOptimalValue`.

## Main declarations

- `Papers.«arxiv-2304.06783».controlHessian`, `Papers.«arxiv-2304.06783».posDef_controlHessian`,
  `Papers.«arxiv-2304.06783».quadControlCost`,
  `Papers.«arxiv-2304.06783».convexOn_quadControlCost_feedback`,
  `Papers.«arxiv-2304.06783».optimalNoncausalGain`,
  `Papers.«arxiv-2304.06783».optimalNoncausalControl`,
  `Papers.«arxiv-2304.06783».quadControlCost_eq_add_optimal`,
  `Papers.«arxiv-2304.06783».quadControlCost_optimalNoncausalControl`,
  `Papers.«arxiv-2304.06783».isLeast_quadControlCost_optimalNoncausalControl`,
  `Papers.«arxiv-2304.06783».quadControlCost_eq_optimal_iff`,
  `Papers.«arxiv-2304.06783».isMin_policy_optimalNoncausalControl`.
- `Papers.«arxiv-2304.06783».controllerRegret`, `Papers.«arxiv-2304.06783».regretMatrix`,
  `Papers.«arxiv-2304.06783».posSemidef_regretMatrix`,
  `Papers.«arxiv-2304.06783».convexOn_controllerRegret`,
  `Papers.«arxiv-2304.06783».integrable_quadForm_euclidean`,
  `Papers.«arxiv-2304.06783».integral_quadForm_eq_trace_mul_secondMomentMatrix`,
  `Papers.«arxiv-2304.06783».expectedCost`, `Papers.«arxiv-2304.06783».drocOptimalValue`,
  `Papers.«arxiv-2304.06783».expectedRegret`,
  `Papers.«arxiv-2304.06783».integral_controllerRegret_eq_trace_secondMoment`,
  `Papers.«arxiv-2304.06783».worstCaseExpectedRegret`,
  `Papers.«arxiv-2304.06783».mrocOptimalValue`,
  `Papers.«arxiv-2304.06783».mrocOptimalValue_eq_iInf_iSup_quadForm`.

## Source correspondence

`Formulation.tex` (`\label{sec:formulation}`):
`\label{eq:cost}`, `\label{eq:regret}`, `\label{eq:opt_oracle}`, `\label{eq:MRO_original}`,
`\label{eq:completing_square}`, `\label{eq:MRO_reformulation}`, `\label{eq:DRO_original}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix WithLp

namespace Papers.arxiv_2304_06783

/-! ### Sections II-C & II-D: Quadratic cost, optimal noncausal controller, regret, MROC & DROC -/

section ControlHessian
variable {ι_x ι_u : Type*} [Fintype ι_x]

section ControlHessianDefs
variable (F : Matrix ι_x ι_u ℝ) (Q : Matrix ι_x ι_x ℝ) (R : Matrix ι_u ι_u ℝ)

/-- Control Hessian matrix `D := R + Fᵀ Q F`. -/
def controlHessian : Matrix ι_u ι_u ℝ := R + Fᵀ * Q * F

theorem controlHessian_def : controlHessian F Q R = R + Fᵀ * Q * F := rfl

@[simp, grind =] theorem controlHessian_apply (i j : ι_u) :
    controlHessian F Q R i j = (R + Fᵀ * Q * F) i j := rfl

end ControlHessianDefs

variable [Finite ι_u] {F : Matrix ι_x ι_u ℝ} {Q : Matrix ι_x ι_x ℝ} {R : Matrix ι_u ι_u ℝ}

/-- If `Q` is positive semidefinite and `R` is positive definite, `D = R + Fᵀ Q F` is PD. -/
theorem posDef_controlHessian (hQ : Q.PosSemidef) (hR : R.PosDef) :
    (controlHessian F Q R).PosDef := by
  have _ : Finite ι_u := inferInstance
  exact hR.add_posSemidef (hQ.conjTranspose_mul_mul_same F)

/-- Under `hQ : Q.PosSemidef` and `hR : R.PosDef`, `controlHessian F Q R` is Hermitian. -/
theorem isHermitian_controlHessian (hQ : Q.PosSemidef) (hR : R.PosDef) :
    (controlHessian F Q R).IsHermitian := (posDef_controlHessian hQ hR).isHermitian

/-- Under `hQ : Q.PosSemidef` and `hR : R.PosDef`, `controlHessian F Q R` is symmetric. -/
theorem isSymm_controlHessian (hQ : Q.PosSemidef) (hR : R.PosDef) :
    (controlHessian F Q R).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_controlHessian hQ hR)

end ControlHessian

section QuadraticControlCost
variable {ι_x ι_u : Type*} [Fintype ι_x] [Fintype ι_u]

private lemma mulVec_dotProduct_mulVec {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (A : Matrix α β ℝ) (S : Matrix α α ℝ) (B : Matrix α γ ℝ) (x : β → ℝ) (y : γ → ℝ) :
    (A *ᵥ x) ⬝ᵥ (S *ᵥ (B *ᵥ y)) = x ⬝ᵥ ((Aᵀ * S * B) *ᵥ y) := by
  rw [← Matrix.vecMul_transpose A x, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.dotProduct_mulVec]

section CostDefs
variable (F : Matrix ι_x ι_u ℝ) (G Q : Matrix ι_x ι_x ℝ) (R : Matrix ι_u ι_u ℝ)

/-- Quadratic trajectory cost `J(u, w) := (F u + G w)ᵀ Q (F u + G w) + uᵀ R u`. -/
def quadControlCost (u : ι_u → ℝ) (w : ι_x → ℝ) : ℝ :=
  (F *ᵥ u + G *ᵥ w) ⬝ᵥ (Q *ᵥ (F *ᵥ u + G *ᵥ w)) + u ⬝ᵥ (R *ᵥ u)

theorem quadControlCost_def (u : ι_u → ℝ) (w : ι_x → ℝ) : quadControlCost F G Q R u w =
    (F *ᵥ u + G *ᵥ w) ⬝ᵥ (Q *ᵥ (F *ᵥ u + G *ᵥ w)) + u ⬝ᵥ (R *ᵥ u) := rfl

@[simp, grind =] theorem quadControlCost_apply (u : ι_u → ℝ) (w : ι_x → ℝ) :
    quadControlCost F G Q R u w =
      (F *ᵥ u + G *ᵥ w) ⬝ᵥ (Q *ᵥ (F *ᵥ u + G *ᵥ w)) + u ⬝ᵥ (R *ᵥ u) := rfl

/-- Closed-form quadratic matrix expression for `J(K w, w)`. -/
theorem quadControlCost_feedback_eq_dotProduct (K : Matrix ι_u ι_x ℝ) (w : ι_x → ℝ) :
    quadControlCost F G Q R (K *ᵥ w) w =
      w ⬝ᵥ (((F * K + G)ᵀ * Q * (F * K + G) + Kᵀ * R * K) *ᵥ w) := by
  rw [quadControlCost_def, show F *ᵥ (K *ᵥ w) + G *ᵥ w = (F * K + G) *ᵥ w by
      rw [Matrix.add_mulVec, Matrix.mulVec_mulVec],
    mulVec_dotProduct_mulVec, mulVec_dotProduct_mulVec, ← dotProduct_add, ← Matrix.add_mulVec]

end CostDefs

variable {F : Matrix ι_x ι_u ℝ} {G Q : Matrix ι_x ι_x ℝ} {R : Matrix ι_u ι_u ℝ}

private lemma dotProduct_add_symm_mulVec {α : Type*} [Fintype α] {M : Matrix α α ℝ}
    (hM : M.IsSymm) (a b : α → ℝ) :
    (a + b) ⬝ᵥ (M *ᵥ (a + b)) = a ⬝ᵥ (M *ᵥ a) + 2 * (a ⬝ᵥ (M *ᵥ b)) + b ⬝ᵥ (M *ᵥ b) := by
  rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
    show b ⬝ᵥ (M *ᵥ a) = a ⬝ᵥ (M *ᵥ b) by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hM.eq]]; ring

private lemma convexOn_dotProduct_posSemidef {α : Type*} [Fintype α] {M : Matrix α α ℝ}
    (hM : M.PosSemidef) : ConvexOn ℝ Set.univ (fun u : α → ℝ ↦ u ⬝ᵥ (M *ᵥ u)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hsymm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  have hnn : 0 ≤ a * b * ((u - v) ⬝ᵥ (M *ᵥ (u - v))) :=
    mul_nonneg (mul_nonneg ha hb) (by simpa using hM.dotProduct_mulVec_nonneg (u - v))
  have hb' : b = 1 - a := eq_sub_of_add_eq' hab
  dsimp only; simp only [smul_eq_mul]
  have hcomb : a * (u ⬝ᵥ (M *ᵥ u)) + b * (v ⬝ᵥ (M *ᵥ v)) -
      (a • u + b • v) ⬝ᵥ (M *ᵥ (a • u + b • v)) = a * b * ((u - v) ⬝ᵥ (M *ᵥ (u - v))) := by
    subst hb'; rw [dotProduct_add_symm_mulVec hsymm (a • u) ((1 - a) • v),
      show u - v = u + (-1 : ℝ) • v by ext; simp [sub_eq_add_neg],
      dotProduct_add_symm_mulVec hsymm u ((-1 : ℝ) • v)]
    simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  linarith

/-- Under `hQ : Q.PosSemidef` and `hR : R.PosDef`, `K ↦ J(K w, w)` is convex on `Set.univ`. -/
theorem convexOn_quadControlCost_feedback (hQ : Q.PosSemidef) (hR : R.PosDef) (w : ι_x → ℝ) :
    ConvexOn ℝ Set.univ (fun K : Matrix ι_u ι_x ℝ ↦ quadControlCost F G Q R (K *ᵥ w) w) := by
  refine ⟨convex_univ, fun K₁ _ K₂ _ a b ha hb hab ↦ ?_⟩
  have hstate : F *ᵥ ((a • K₁ + b • K₂) *ᵥ w) + G *ᵥ w =
      a • (F *ᵥ (K₁ *ᵥ w) + G *ᵥ w) + b • (F *ᵥ (K₂ *ᵥ w) + G *ᵥ w) := by
    ext i; simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * (F *ᵥ (K₁ *ᵥ w)) i + b * (F *ᵥ (K₂ *ᵥ w)) i + (G *ᵥ w) i
        = a * (F *ᵥ (K₁ *ᵥ w)) i + b * (F *ᵥ (K₂ *ᵥ w)) i + (a + b) * (G *ᵥ w) i := by
          rw [hab, one_mul]
      _ = a * ((F *ᵥ (K₁ *ᵥ w)) i + (G *ᵥ w) i) + b * ((F *ᵥ (K₂ *ᵥ w)) i + (G *ᵥ w) i) := by ring
  have h1 := (convexOn_dotProduct_posSemidef hQ).2
    (Set.mem_univ (F *ᵥ (K₁ *ᵥ w) + G *ᵥ w)) (Set.mem_univ (F *ᵥ (K₂ *ᵥ w) + G *ᵥ w)) ha hb hab
  have h2 := (convexOn_dotProduct_posSemidef hR.posSemidef).2
    (Set.mem_univ (K₁ *ᵥ w)) (Set.mem_univ (K₂ *ᵥ w)) ha hb hab
  dsimp only at h1 h2 ⊢; simp only [quadControlCost_def, smul_eq_mul] at h1 h2 ⊢
  rw [hstate, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]; linarith

end QuadraticControlCost

section NoncausalAndRegret
variable {ι_x ι_u : Type*} [Fintype ι_x] [Fintype ι_u] [DecidableEq ι_u]

section NoncausalDefs
variable (F : Matrix ι_x ι_u ℝ) (G Q : Matrix ι_x ι_x ℝ) (R : Matrix ι_u ι_u ℝ)

/-- Optimal noncausal linear disturbance-feedback gain `K^\star := -(R + Fᵀ Q F)⁻¹ Fᵀ Q G`. -/
def optimalNoncausalGain : Matrix ι_u ι_x ℝ := -(controlHessian F Q R)⁻¹ * Fᵀ * Q * G

theorem optimalNoncausalGain_def :
    optimalNoncausalGain F G Q R = -(controlHessian F Q R)⁻¹ * Fᵀ * Q * G := rfl

/-- Optimal noncausal control policy `u^\star(w) := K^\star w`. -/
def optimalNoncausalControl (w : ι_x → ℝ) : ι_u → ℝ := optimalNoncausalGain F G Q R *ᵥ w

theorem optimalNoncausalControl_def (w : ι_x → ℝ) :
    optimalNoncausalControl F G Q R w = optimalNoncausalGain F G Q R *ᵥ w := rfl

@[simp, grind =] theorem optimalNoncausalControl_apply (w : ι_x → ℝ) :
    optimalNoncausalControl F G Q R w = optimalNoncausalGain F G Q R *ᵥ w := rfl

/-- Regret `R(K, w) := J(K w, w) - J(u^\star(w), w)` incurred by controller `K` at `w`. -/
def controllerRegret (K : Matrix ι_u ι_x ℝ) (w : ι_x → ℝ) : ℝ :=
  quadControlCost F G Q R (K *ᵥ w) w - quadControlCost F G Q R (optimalNoncausalControl F G Q R w) w

theorem controllerRegret_def (K : Matrix ι_u ι_x ℝ) (w : ι_x → ℝ) : controllerRegret F G Q R K w =
    quadControlCost F G Q R (K *ᵥ w) w -
      quadControlCost F G Q R (optimalNoncausalControl F G Q R w) w := rfl

@[simp, grind =] theorem controllerRegret_apply (K : Matrix ι_u ι_x ℝ) (w : ι_x → ℝ) :
    controllerRegret F G Q R K w = quadControlCost F G Q R (K *ᵥ w) w -
      quadControlCost F G Q R (optimalNoncausalControl F G Q R w) w := rfl

/-- Regret matrix `C_K := (K - K^\star)ᵀ D (K - K^\star)`. -/
def regretMatrix (K : Matrix ι_u ι_x ℝ) : Matrix ι_x ι_x ℝ :=
  (K - optimalNoncausalGain F G Q R)ᵀ * controlHessian F Q R * (K - optimalNoncausalGain F G Q R)

theorem regretMatrix_def (K : Matrix ι_u ι_x ℝ) : regretMatrix F G Q R K =
    (K - optimalNoncausalGain F G Q R)ᵀ * controlHessian F Q R *
      (K - optimalNoncausalGain F G Q R) := rfl

@[simp] theorem regretMatrix_optimalNoncausalGain :
    regretMatrix F G Q R (optimalNoncausalGain F G Q R) = 0 := by simp [regretMatrix_def]

end NoncausalDefs

variable {F : Matrix ι_x ι_u ℝ} {G Q : Matrix ι_x ι_x ℝ} {R : Matrix ι_u ι_u ℝ}

/-- Under `hQ : Q.PosSemidef` and `hR : R.PosDef`, `controlHessian F Q R` is invertible. -/
theorem isUnit_controlHessian (hQ : Q.PosSemidef) (hR : R.PosDef) :
    IsUnit (controlHessian F Q R) := (posDef_controlHessian hQ hR).isUnit

/-- Under `hQ : Q.PosSemidef` and `hR : R.PosDef`, `(controlHessian F Q R)⁻¹` is PD. -/
theorem posDef_inv_controlHessian (hQ : Q.PosSemidef) (hR : R.PosDef) :
    (controlHessian F Q R)⁻¹.PosDef := (posDef_controlHessian hQ hR).inv

private lemma controlHessian_mul_optimalNoncausalGain (hQ : Q.PosSemidef) (hR : R.PosDef) :
    controlHessian F Q R * optimalNoncausalGain F G Q R = -(Fᵀ * Q * G) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det (controlHessian F Q R)).mp
    (isUnit_controlHessian hQ hR)
  rw [optimalNoncausalGain_def, show controlHessian F Q R * (-(controlHessian F Q R)⁻¹ * Fᵀ * Q * G)
      = -(controlHessian F Q R * (controlHessian F Q R)⁻¹) * Fᵀ * Q * G by
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc],
    Matrix.mul_nonsing_inv _ hdet]; simp

/-- Completing the square: `J(u, w) = (u - u^\star(w))ᵀ D (u - u^\star(w)) + J(u^\star(w), w)`. -/
theorem quadControlCost_eq_add_optimal (hQ : Q.PosSemidef) (hR : R.PosDef)
    (u : ι_u → ℝ) (w : ι_x → ℝ) : quadControlCost F G Q R u w =
      (u - optimalNoncausalControl F G Q R w) ⬝ᵥ
          (controlHessian F Q R *ᵥ (u - optimalNoncausalControl F G Q R w)) +
        quadControlCost F G Q R (optimalNoncausalControl F G Q R w) w := by
  set ustar := optimalNoncausalControl F G Q R w; set δ := u - ustar
  have h1 := dotProduct_add_symm_mulVec (Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian)
    (F *ᵥ δ) (F *ᵥ ustar + G *ᵥ w)
  have h2 := dotProduct_add_symm_mulVec (Matrix.isHermitian_iff_isSymm.mp hR.isHermitian) δ ustar
  have hquad : (F *ᵥ δ) ⬝ᵥ (Q *ᵥ (F *ᵥ δ)) + δ ⬝ᵥ (R *ᵥ δ) =
      δ ⬝ᵥ (controlHessian F Q R *ᵥ δ) := by
    rw [mulVec_dotProduct_mulVec, controlHessian_def, Matrix.add_mulVec, dotProduct_add, add_comm]
  have hcross : (F *ᵥ δ) ⬝ᵥ (Q *ᵥ (F *ᵥ ustar + G *ᵥ w)) + δ ⬝ᵥ (R *ᵥ ustar) = 0 := by
    rw [Matrix.mulVec_add, dotProduct_add, mulVec_dotProduct_mulVec, mulVec_dotProduct_mulVec,
      ← dotProduct_add, ← dotProduct_add,
      show (Fᵀ * Q * F) *ᵥ ustar + (Fᵀ * Q * G) *ᵥ w + R *ᵥ ustar =
        controlHessian F Q R *ᵥ (optimalNoncausalGain F G Q R *ᵥ w) + (Fᵀ * Q * G) *ᵥ w by
        rw [controlHessian_def, Matrix.add_mulVec]; dsimp [ustar]; abel,
      Matrix.mulVec_mulVec, controlHessian_mul_optimalNoncausalGain hQ hR, Matrix.neg_mulVec,
      neg_add_cancel, dotProduct_zero]
  rw [show quadControlCost F G Q R u w =
      ((F *ᵥ δ + (F *ᵥ ustar + G *ᵥ w)) ⬝ᵥ (Q *ᵥ (F *ᵥ δ + (F *ᵥ ustar + G *ᵥ w)))) +
        ((δ + ustar) ⬝ᵥ (R *ᵥ (δ + ustar))) by
      rw [quadControlCost_def, (sub_add_cancel u ustar).symm, Matrix.mulVec_add, add_assoc],
    h1, h2, quadControlCost_def]; linarith

/-- Closed-form optimal noncausal cost: `J(u^\star(w), w) = wᵀ Gᵀ (Q - Q F D⁻¹ Fᵀ Q) G w`. -/
theorem quadControlCost_optimalNoncausalControl (hQ : Q.PosSemidef) (hR : R.PosDef) (w : ι_x → ℝ) :
    quadControlCost F G Q R (optimalNoncausalControl F G Q R w) w =
      w ⬝ᵥ ((Gᵀ * (Q - Q * F * (controlHessian F Q R)⁻¹ * Fᵀ * Q) * G) *ᵥ w) := by
  have h0 := quadControlCost_eq_add_optimal (F := F) (G := G) hQ hR 0 w
  set D := controlHessian F Q R; set ustar := optimalNoncausalControl F G Q R w
  have hJ0 : quadControlCost F G Q R 0 w = w ⬝ᵥ ((Gᵀ * Q * G) *ᵥ w) := by
    rw [quadControlCost_def, Matrix.mulVec_zero, zero_add, Matrix.mulVec_zero, zero_dotProduct,
      add_zero, mulVec_dotProduct_mulVec]
  have hquad : (0 - ustar) ⬝ᵥ (D *ᵥ (0 - ustar)) =
      w ⬝ᵥ ((Gᵀ * (Q * F * D⁻¹ * Fᵀ * Q) * G) *ᵥ w) := by
    rw [zero_sub, Matrix.mulVec_neg, neg_dotProduct_neg,
      show D *ᵥ ustar = -((Fᵀ * Q * G) *ᵥ w) by
        change D *ᵥ (optimalNoncausalGain F G Q R *ᵥ w) = _
        rw [Matrix.mulVec_mulVec, controlHessian_mul_optimalNoncausalGain hQ hR, Matrix.neg_mulVec],
      show ustar = -(D⁻¹ *ᵥ ((Fᵀ * Q * G) *ᵥ w)) by
        change (-(D⁻¹) * Fᵀ * Q * G) *ᵥ w = _
        simp only [Matrix.neg_mul, Matrix.mul_assoc, Matrix.neg_mulVec, Matrix.mulVec_mulVec],
      neg_dotProduct_neg, dotProduct_comm, mulVec_dotProduct_mulVec]
    congr 1; simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
      (Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian).eq, Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mulVec, dotProduct_sub]; linarith

/-- Global noncausal optimality: `u^\star(w)` minimizes `u ↦ J(u, w)` over `u ∈ ℝ^{N_u}`. -/
theorem isLeast_quadControlCost_optimalNoncausalControl (hQ : Q.PosSemidef) (hR : R.PosDef)
    (w : ι_x → ℝ) : IsLeast (Set.range fun u ↦ quadControlCost F G Q R u w)
      (quadControlCost F G Q R (optimalNoncausalControl F G Q R w) w) := by
  refine ⟨⟨optimalNoncausalControl F G Q R w, rfl⟩, ?_⟩
  rintro _ ⟨u, rfl⟩; dsimp only; rw [quadControlCost_eq_add_optimal (F := F) (G := G) hQ hR u w]
  have hnn := (posDef_controlHessian (F := F) hQ hR).posSemidef.dotProduct_mulVec_nonneg
    (u - optimalNoncausalControl F G Q R w)
  simp only [star_trivial] at hnn; linarith

/-- Pointwise uniqueness of `u^\star(w)`: `J(u, w) = J(u^\star(w), w) ↔ u = u^\star(w)`. -/
theorem quadControlCost_eq_optimal_iff (hQ : Q.PosSemidef) (hR : R.PosDef)
    (u : ι_u → ℝ) (w : ι_x → ℝ) : quadControlCost F G Q R u w =
        quadControlCost F G Q R (optimalNoncausalControl F G Q R w) w ↔
      u = optimalNoncausalControl F G Q R w := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hD := posDef_controlHessian (F := F) hQ hR
  have hquad : (u - optimalNoncausalControl F G Q R w) ⬝ᵥ
      (controlHessian F Q R *ᵥ (u - optimalNoncausalControl F G Q R w)) = 0 := by
    linarith [quadControlCost_eq_add_optimal (F := F) (G := G) hQ hR u w]
  exact sub_eq_zero.mp (hD.mulVec_injective
    (by simpa using hD.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using hquad)))

/-- Among all (possibly nonlinear) noncausal policies `π : (ι_x → ℝ) → ι_u → ℝ`,
`optimalNoncausalControl` uniquely minimizes `J(π w, w)` at every `w`. -/
theorem isMin_policy_optimalNoncausalControl (hQ : Q.PosSemidef) (hR : R.PosDef)
    (π : (ι_x → ℝ) → ι_u → ℝ) :
    (∀ w, quadControlCost F G Q R (optimalNoncausalControl F G Q R w) w ≤
      quadControlCost F G Q R (π w) w) ∧
    ((∀ w, quadControlCost F G Q R (π w) w =
        quadControlCost F G Q R (optimalNoncausalControl F G Q R w) w) ↔
      π = optimalNoncausalControl F G Q R) :=
  ⟨fun w ↦ (isLeast_quadControlCost_optimalNoncausalControl (F := F) (G := G) hQ hR w).2 ⟨π w, rfl⟩,
    ⟨fun h ↦ funext fun w ↦ (quadControlCost_eq_optimal_iff (F := F) (G := G) hQ hR (π w) w).mp
      (h w), fun h _ ↦ h ▸ rfl⟩⟩

/-- Pointwise quadratic-form representation of regret: `R(K, w) = wᵀ C_K w`. -/
theorem controllerRegret_eq_dotProduct_regretMatrix (hQ : Q.PosSemidef) (hR : R.PosDef)
    (K : Matrix ι_u ι_x ℝ) (w : ι_x → ℝ) :
    controllerRegret F G Q R K w = w ⬝ᵥ (regretMatrix F G Q R K *ᵥ w) := by
  rw [controllerRegret_def, quadControlCost_eq_add_optimal hQ hR (K *ᵥ w) w, add_sub_cancel_right,
    optimalNoncausalControl_apply, ← Matrix.sub_mulVec, mulVec_dotProduct_mulVec, regretMatrix_def]

/-- Under `hQ : Q.PosSemidef` and `hR : R.PosDef`, `regretMatrix F G Q R K` is PSD. -/
theorem posSemidef_regretMatrix (hQ : Q.PosSemidef) (hR : R.PosDef) (K : Matrix ι_u ι_x ℝ) :
    (regretMatrix F G Q R K).PosSemidef :=
  (posDef_controlHessian hQ hR).posSemidef.conjTranspose_mul_mul_same
    (K - optimalNoncausalGain F G Q R)

/-- Under `hQ : Q.PosSemidef` and `hR : R.PosDef`, `regretMatrix F G Q R K` is Hermitian. -/
theorem isHermitian_regretMatrix (hQ : Q.PosSemidef) (hR : R.PosDef) (K : Matrix ι_u ι_x ℝ) :
    (regretMatrix F G Q R K).IsHermitian := (posSemidef_regretMatrix hQ hR K).isHermitian

/-- Under `hQ : Q.PosSemidef` and `hR : R.PosDef`, `regretMatrix F G Q R K` is symmetric. -/
theorem isSymm_regretMatrix (hQ : Q.PosSemidef) (hR : R.PosDef) (K : Matrix ι_u ι_x ℝ) :
    (regretMatrix F G Q R K).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_regretMatrix hQ hR K)

/-- Pointwise nonnegativity of regret: `0 ≤ R(K, w)`. -/
theorem controllerRegret_nonneg (hQ : Q.PosSemidef) (hR : R.PosDef)
    (K : Matrix ι_u ι_x ℝ) (w : ι_x → ℝ) : 0 ≤ controllerRegret F G Q R K w := by
  rw [controllerRegret_eq_dotProduct_regretMatrix hQ hR K w]
  simpa using (posSemidef_regretMatrix hQ hR K).dotProduct_mulVec_nonneg w

/-- Under `hQ : Q.PosSemidef` and `hR : R.PosDef`, `K ↦ R(K, w)` is convex on `Set.univ`. -/
theorem convexOn_controllerRegret (hQ : Q.PosSemidef) (hR : R.PosDef) (w : ι_x → ℝ) :
    ConvexOn ℝ Set.univ (fun K : Matrix ι_u ι_x ℝ ↦ controllerRegret F G Q R K w) := by
  refine ⟨convex_univ, fun K₁ h₁ K₂ h₂ a b ha hb hab ↦ ?_⟩
  have h := (convexOn_quadControlCost_feedback (F := F) (G := G) hQ hR w).2 h₁ h₂ ha hb hab
  dsimp only at h ⊢; simp only [controllerRegret_def, smul_eq_mul] at h ⊢
  calc quadControlCost F G Q R ((a • K₁ + b • K₂) *ᵥ w) w -
        quadControlCost F G Q R (optimalNoncausalControl F G Q R w) w
      ≤ (a * quadControlCost F G Q R (K₁ *ᵥ w) w + b * quadControlCost F G Q R (K₂ *ᵥ w) w) -
          (a + b) * quadControlCost F G Q R (optimalNoncausalControl F G Q R w) w := by
        rw [hab, one_mul]; linarith
    _ = _ := by ring

end NoncausalAndRegret

/-! ### Expected regret, second-moment dependence, MROC, and DROC -/

section MomentsAndMinimax

section EuclideanQuadForm
variable {ι_x : Type*} [Fintype ι_x]

private lemma quadForm_eq_prod_sum (M : Matrix ι_x ι_x ℝ) (w : EuclideanSpace ℝ ι_x) :
    w.ofLp ⬝ᵥ (M *ᵥ w.ofLp) = ∑ p : ι_x × ι_x, M p.1 p.2 * (w p.2 * w p.1) := by
  simp only [Fintype.sum_prod_type, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integrable_quad_term {P : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment 2 P) (M : Matrix ι_x ι_x ℝ) (p : ι_x × ι_x) :
    Integrable (fun w : EuclideanSpace ℝ ι_x ↦ M p.1 p.2 * (w p.2 * w p.1)) P := by
  have hc (k : ι_x) : MemLp (fun w : EuclideanSpace ℝ ι_x ↦ w k) 2 P := by
    simpa only [Function.comp_def, EuclideanSpace.coe_proj, id_eq] using
      (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hP.memLp_id
  exact ((hc p.2).integrable_mul (hc p.1)).const_mul _

/-- Quadratic forms `w ↦ wᵀ M w` are integrable under `TauCeti.HasFiniteMoment 2 P`. -/
theorem integrable_quadForm_euclidean {P : Measure (EuclideanSpace ℝ ι_x)}
    [IsProbabilityMeasure P] (hP : TauCeti.HasFiniteMoment 2 P) (M : Matrix ι_x ι_x ℝ) :
    Integrable (fun w : EuclideanSpace ℝ ι_x ↦ w.ofLp ⬝ᵥ (M *ᵥ w.ofLp)) P := by
  simp_rw [quadForm_eq_prod_sum]
  exact integrable_finsetSum _ fun p _ ↦ integrable_quad_term hP M p

/-- Expected value of `w ↦ wᵀ M w` under `P` equals `tr(M * secondMomentMatrix P id)`. -/
theorem integral_quadForm_eq_trace_mul_secondMomentMatrix {P : Measure (EuclideanSpace ℝ ι_x)}
    [IsProbabilityMeasure P] (hP : TauCeti.HasFiniteMoment 2 P) (M : Matrix ι_x ι_x ℝ) :
    (∫ w : EuclideanSpace ℝ ι_x, w.ofLp ⬝ᵥ (M *ᵥ w.ofLp) ∂P) =
      (M * ProbabilityTheory.secondMomentMatrix P id).trace := by
  simp_rw [quadForm_eq_prod_sum]
  rw [integral_finsetSum _ fun p _ ↦ integrable_quad_term hP M p, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, secondMomentMatrix_apply, id_eq,
    integral_const_mul]

end EuclideanQuadForm

section ExpectedCostAndDROC
variable {ι_x ι_u : Type*} [Fintype ι_x] [Fintype ι_u]

section CostMoments
variable (F : Matrix ι_x ι_u ℝ) (G Q : Matrix ι_x ι_x ℝ) (R : Matrix ι_u ι_u ℝ)
  (K : Matrix ι_u ι_x ℝ)

/-- Expected quadratic cost `𝔼_P[J(K w, w)]` of linear feedback controller `K` under `P`. -/
def expectedCost (P : Measure (EuclideanSpace ℝ ι_x)) : ℝ :=
  ∫ w : EuclideanSpace ℝ ι_x, quadControlCost F G Q R (K *ᵥ w.ofLp) w.ofLp ∂P

theorem expectedCost_def (P : Measure (EuclideanSpace ℝ ι_x)) : expectedCost F G Q R K P =
    ∫ w : EuclideanSpace ℝ ι_x, quadControlCost F G Q R (K *ᵥ w.ofLp) w.ofLp ∂P := rfl

/-- Integrability of `w ↦ J(K w, w)` under any probability measure `P` with finite second moment. -/
theorem integrable_quadControlCost {P : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment 2 P) :
    Integrable (fun w : EuclideanSpace ℝ ι_x ↦ quadControlCost F G Q R (K *ᵥ w.ofLp) w.ofLp) P := by
  simp_rw [quadControlCost_feedback_eq_dotProduct]; exact integrable_quadForm_euclidean hP _

/-- Trace representation of `expectedCost` against `secondMomentMatrix P id`. -/
theorem expectedCost_eq_trace_secondMoment {P : Measure (EuclideanSpace ℝ ι_x)}
    [IsProbabilityMeasure P] (hP : TauCeti.HasFiniteMoment 2 P) : expectedCost F G Q R K P =
      (((F * K + G)ᵀ * Q * (F * K + G) + Kᵀ * R * K) *
        ProbabilityTheory.secondMomentMatrix P id).trace := by
  rw [expectedCost_def]; simp_rw [quadControlCost_feedback_eq_dotProduct]
  exact integral_quadForm_eq_trace_mul_secondMomentMatrix hP _

end CostMoments

/-- Optimal value `\inf_{K ∈ \mathcal{K}} \sup_{P ∈ \mathcal{P}} 𝔼_P[J(K w, w)]` of DROC. -/
def drocOptimalValue (Kset : Set (Matrix ι_u ι_x ℝ)) (Pset : Set (Measure (EuclideanSpace ℝ ι_x)))
    (F : Matrix ι_x ι_u ℝ) (G Q : Matrix ι_x ι_x ℝ) (R : Matrix ι_u ι_u ℝ) : EReal :=
  ⨅ K ∈ Kset, ⨆ P ∈ Pset, (expectedCost F G Q R K P : EReal)

theorem drocOptimalValue_def (Kset : Set (Matrix ι_u ι_x ℝ))
    (Pset : Set (Measure (EuclideanSpace ℝ ι_x))) (F : Matrix ι_x ι_u ℝ) (G Q : Matrix ι_x ι_x ℝ)
    (R : Matrix ι_u ι_u ℝ) : drocOptimalValue Kset Pset F G Q R =
      ⨅ K ∈ Kset, ⨆ P ∈ Pset, (expectedCost F G Q R K P : EReal) := rfl

end ExpectedCostAndDROC

section ExpectedRegretAndMROC
variable {ι_x ι_u : Type*} [Fintype ι_x] [Fintype ι_u] [DecidableEq ι_u]

section RegretMoments
variable (F : Matrix ι_x ι_u ℝ) (G Q : Matrix ι_x ι_x ℝ) (R : Matrix ι_u ι_u ℝ)

/-- Expected regret `𝔼_P[R(K, w)]` of linear disturbance-feedback controller `K` under `P`. -/
def expectedRegret (K : Matrix ι_u ι_x ℝ) (P : Measure (EuclideanSpace ℝ ι_x)) : ℝ :=
  ∫ w : EuclideanSpace ℝ ι_x, controllerRegret F G Q R K w.ofLp ∂P

theorem expectedRegret_def (K : Matrix ι_u ι_x ℝ) (P : Measure (EuclideanSpace ℝ ι_x)) :
    expectedRegret F G Q R K P =
      ∫ w : EuclideanSpace ℝ ι_x, controllerRegret F G Q R K w.ofLp ∂P := rfl

@[simp] theorem expectedRegret_optimalNoncausalGain (P : Measure (EuclideanSpace ℝ ι_x)) :
    expectedRegret F G Q R (optimalNoncausalGain F G Q R) P = 0 := by
  simp [expectedRegret_def, optimalNoncausalControl_apply]

/-- Integrability of `w ↦ R(K, w)` under any probability measure `P` with finite second moment. -/
theorem integrable_controllerRegret (K : Matrix ι_u ι_x ℝ) {P : Measure (EuclideanSpace ℝ ι_x)}
    [IsProbabilityMeasure P] (hP : TauCeti.HasFiniteMoment 2 P) :
    Integrable (fun w : EuclideanSpace ℝ ι_x ↦ controllerRegret F G Q R K w.ofLp) P :=
  (integrable_quadControlCost F G Q R K hP).sub
    (integrable_quadControlCost F G Q R (optimalNoncausalGain F G Q R) hP)

/-- Decomposition `𝔼_P[J(K w, w)] = 𝔼_P[J(K^\star w, w)] + 𝔼_P[R(K, w)]`. -/
theorem expectedCost_eq_optimal_add_expectedRegret (K : Matrix ι_u ι_x ℝ)
    {P : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment 2 P) : expectedCost F G Q R K P =
      expectedCost F G Q R (optimalNoncausalGain F G Q R) P + expectedRegret F G Q R K P := by
  rw [expectedRegret_def, show (fun w : EuclideanSpace ℝ ι_x ↦ controllerRegret F G Q R K w.ofLp) =
      fun w ↦ quadControlCost F G Q R (K *ᵥ w.ofLp) w.ofLp -
        quadControlCost F G Q R (optimalNoncausalGain F G Q R *ᵥ w.ofLp) w.ofLp from rfl,
    integral_sub (integrable_quadControlCost F G Q R K hP)
      (integrable_quadControlCost F G Q R (optimalNoncausalGain F G Q R) hP),
    ← expectedCost_def, ← expectedCost_def]; ring

end RegretMoments

section RegretTrace
variable {F : Matrix ι_x ι_u ℝ} {G Q : Matrix ι_x ι_x ℝ} {R : Matrix ι_u ι_u ℝ}

/-- Quadratic-form integral representation `𝔼_P[R(K, w)] = ∫ w, wᵀ C_K w ∂P`. -/
theorem integral_controllerRegret_eq_quadForm (hQ : Q.PosSemidef) (hR : R.PosDef)
    (K : Matrix ι_u ι_x ℝ) (P : Measure (EuclideanSpace ℝ ι_x)) : expectedRegret F G Q R K P =
      ∫ w : EuclideanSpace ℝ ι_x, w.ofLp ⬝ᵥ (regretMatrix F G Q R K *ᵥ w.ofLp) ∂P := by
  rw [expectedRegret_def]
  exact integral_congr_ae <| Filter.Eventually.of_forall fun w ↦
    controllerRegret_eq_dotProduct_regretMatrix hQ hR K w.ofLp

/-- Second-moment trace formula `𝔼_P[R(K, w)] = tr(C_K * 𝔼_P[w wᵀ])`. -/
theorem integral_controllerRegret_eq_trace_secondMoment (hQ : Q.PosSemidef) (hR : R.PosDef)
    (K : Matrix ι_u ι_x ℝ) {P : Measure (EuclideanSpace ℝ ι_x)} [IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment 2 P) : expectedRegret F G Q R K P =
      (regretMatrix F G Q R K * ProbabilityTheory.secondMomentMatrix P id).trace := by
  rw [integral_controllerRegret_eq_quadForm hQ hR K P,
    integral_quadForm_eq_trace_mul_secondMomentMatrix hP]

/-- Expected regret depends on `P` solely through its raw second-moment matrix. -/
theorem expectedRegret_eq_of_secondMomentMatrix_eq (hQ : Q.PosSemidef) (hR : R.PosDef)
    (K : Matrix ι_u ι_x ℝ) {P₁ P₂ : Measure (EuclideanSpace ℝ ι_x)}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₁ : TauCeti.HasFiniteMoment 2 P₁) (hP₂ : TauCeti.HasFiniteMoment 2 P₂)
    (hmom : ProbabilityTheory.secondMomentMatrix P₁ id =
      ProbabilityTheory.secondMomentMatrix P₂ id) :
    expectedRegret F G Q R K P₁ = expectedRegret F G Q R K P₂ := by
  rw [integral_controllerRegret_eq_trace_secondMoment hQ hR K hP₁,
    integral_controllerRegret_eq_trace_secondMoment hQ hR K hP₂, hmom]

end RegretTrace

/-- Worst-case expected regret `\sup_{P ∈ \mathcal{P}} 𝔼_P[R(K, w)]` (in `EReal`). -/
def worstCaseExpectedRegret (Pset : Set (Measure (EuclideanSpace ℝ ι_x)))
    (F : Matrix ι_x ι_u ℝ) (G Q : Matrix ι_x ι_x ℝ) (R : Matrix ι_u ι_u ℝ)
    (K : Matrix ι_u ι_x ℝ) : EReal := ⨆ P ∈ Pset, (expectedRegret F G Q R K P : EReal)

theorem worstCaseExpectedRegret_def (Pset : Set (Measure (EuclideanSpace ℝ ι_x)))
    (F : Matrix ι_x ι_u ℝ) (G Q : Matrix ι_x ι_x ℝ) (R : Matrix ι_u ι_u ℝ)
    (K : Matrix ι_u ι_x ℝ) :
    worstCaseExpectedRegret Pset F G Q R K = ⨆ P ∈ Pset, (expectedRegret F G Q R K P : EReal) :=
  rfl

/-- Optimal value `\inf_{K ∈ \mathcal{K}} \sup_{P ∈ \mathcal{P}} 𝔼_P[R(K, w)]` of MROC. -/
def mrocOptimalValue (Kset : Set (Matrix ι_u ι_x ℝ)) (Pset : Set (Measure (EuclideanSpace ℝ ι_x)))
    (F : Matrix ι_x ι_u ℝ) (G Q : Matrix ι_x ι_x ℝ) (R : Matrix ι_u ι_u ℝ) : EReal :=
  ⨅ K ∈ Kset, worstCaseExpectedRegret Pset F G Q R K

theorem mrocOptimalValue_def (Kset : Set (Matrix ι_u ι_x ℝ))
    (Pset : Set (Measure (EuclideanSpace ℝ ι_x))) (F : Matrix ι_x ι_u ℝ) (G Q : Matrix ι_x ι_x ℝ)
    (R : Matrix ι_u ι_u ℝ) :
    mrocOptimalValue Kset Pset F G Q R = ⨅ K ∈ Kset, worstCaseExpectedRegret Pset F G Q R K := rfl

/-- Quadratic-form reformulation of the MROC problem. -/
theorem mrocOptimalValue_eq_iInf_iSup_quadForm (Kset : Set (Matrix ι_u ι_x ℝ))
    (Pset : Set (Measure (EuclideanSpace ℝ ι_x))) {F : Matrix ι_x ι_u ℝ} {G Q : Matrix ι_x ι_x ℝ}
    {R : Matrix ι_u ι_u ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) :
    mrocOptimalValue Kset Pset F G Q R = ⨅ K ∈ Kset, ⨆ P ∈ Pset,
      ((∫ w : EuclideanSpace ℝ ι_x,
          w.ofLp ⬝ᵥ (regretMatrix F G Q R K *ᵥ w.ofLp) ∂P : ℝ) : EReal) := by
  simp only [mrocOptimalValue_def, worstCaseExpectedRegret_def,
    integral_controllerRegret_eq_quadForm hQ hR]

end ExpectedRegretAndMROC

end MomentsAndMinimax

end Papers.arxiv_2304_06783
