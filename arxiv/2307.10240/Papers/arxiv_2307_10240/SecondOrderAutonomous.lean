module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Thurnher, George Haller, Shobhit
   Jain, "Nonautonomous Spectral Submanifolds for Model Reduction of Nonlinear Mechanical
   Systems under Parametric Resonance", arXiv:2307.10240v1, https://arxiv.org/abs/2307.10240.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2307_10240.FirstOrderSetup
public import Papers.arxiv_2307_10240.MultiIndex

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Second-Order Autonomous Spectral Submanifold Equations

Section IV.B and Appendix A.2 (autonomous part) of Thomas Thurnher, George Haller, and Shobhit
Jain, *Nonautonomous Spectral Submanifolds for Model Reduction of Nonlinear Mechanical Systems under
Parametric Resonance* (`arXiv:2307.10240v1`), under standard Lean axioms.

## Main declarations and source correspondence

* `\label{eq:AutSSMParam}`, `\label{eq:leading_eig}`: `secondOrderForceLift`,
  `secondOrderAutBlockInvarianceAt`, `secondOrderAutBlockInvarianceAt_single_one_iff`,
  `secondOrderAutBlockInvarianceAt_leading_iff`,
  `secondOrderAutBlockInvarianceAt_leading_modal_iff`.
* `\label{lem:HomAut}`, `\label{app_eq:Hom_aut}`: `secondOrderAutOp`,
  `secondOrderAutMatrixD`, `secondOrderAutV`, `secondOrderAutY`, `secondOrderAutRHS`,
  `secondOrderAutRHS_congr_lt`, `secondOrderAutBlockInvarianceAt_iff_highOrderBlock`,
  `secondOrderAutBlockInvarianceAt_iff`, `secondOrder_aut_force_sign_counterexample`.
* `\label{lem:HomAutVel}`, `\label{app_eq:RD_Aut_Second}`:
  `coeff_formalDirDeriv_displacement_eq_vel`, `coeff_vel_eq_sum_antidiagonal`,
  `formalDirDeriv_displacement_eq_relation_aut`, `hasDerivAt_displacement_expansion`,
  `secondOrderAut_normalForm_projection`, `secondOrderAut_exactResonance_coeff`,
  `spectralSum_conjugatePair_nearResonance`.

## Formalization Notes

* In `arXiv:2307.10240v1` (`\label{eq:expF}`, line 1243; line 1351), lifting $\bm{M}\ddot{\bm{y}} +
  \bm{C}\dot{\bm{y}} + \bm{K}\bm{y} + \bm{f}(\bm{y},\dot{\bm{y}}) = \bm{0}$ via $\bm{F}(\bm{z}) =
  (-\bm{f}, \bm{0})$ contributes $+\sum_{\bm{n}} \bm{f}_{\bm{n}}
  H_{\bm{n},\bm{m}}$ in $\bm{Y}_{\bm{m}}$; see `secondOrderAutY` and
  `secondOrder_aut_force_sign_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2307_10240

open Matrix MvPowerSeries

private lemma mulVec_eq_of_isUnit_det {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin n) (Fin n) R} (hM : IsUnit M.det) {u v : Fin n → R} (h : M *ᵥ u = M *ᵥ v) :
    u = v := by
  rw [← one_mulVec u, ← nonsing_inv_mul M hM, ← mulVec_mulVec, h, mulVec_mulVec,
    nonsing_inv_mul M hM, one_mulVec]

private lemma sumElim_eq_iff {α β γ : Type*} {u₁ v₁ : α → γ} {u₂ v₂ : β → γ} :
    Sum.elim u₁ u₂ = Sum.elim v₁ v₂ ↔ u₁ = v₁ ∧ u₂ = v₂ :=
  ⟨fun h ↦ ⟨funext fun i ↦ congr_fun h (.inl i), funext fun j ↦ congr_fun h (.inr j)⟩,
    fun ⟨h₁, h₂⟩ ↦ by ext (i | j) <;> [exact congr_fun h₁ i; exact congr_fun h₂ j]⟩

/-! ### 1. Phase-Space Power Series Lift and Leading-Order Eigenproblem -/

section
variable {n M_ssm : ℕ} (M C K_mat : Matrix (Fin n) (Fin n) ℂ)
  (f : Fin n → MvPowerSeries (Fin n ⊕ Fin n) ℂ) (w dw : Fin n → MvPowerSeries (Fin M_ssm) ℂ)
  (R : Fin M_ssm → MvPowerSeries (Fin M_ssm) ℂ) (phi theta : Fin M_ssm → Fin n → ℂ)
  (lam : Fin M_ssm → ℂ) (m : Fin M_ssm →₀ ℕ)

/-- Phase-space power series lift `Sum.elim (-f) 0` of the internal mechanical nonlinearity. -/
noncomputable def secondOrderForceLift : Fin n ⊕ Fin n → MvPowerSeries (Fin n ⊕ Fin n) ℂ :=
  Sum.elim (-f) 0
theorem secondOrderForceLift_def : secondOrderForceLift f = Sum.elim (-f) 0 := rfl
@[simp] theorem secondOrderForceLift_inl (i : Fin n) : secondOrderForceLift f (.inl i) = -f i := rfl
@[simp] theorem secondOrderForceLift_inr (i : Fin n) : secondOrderForceLift f (.inr i) = 0 := rfl

/-- Multi-index `m` coefficient equation of `B (DW(p)) R(p) = A W(p) + F(W(p))` on phase space. -/
def secondOrderAutBlockInvarianceAt : Prop :=
  firstOrderMatrixB M C *ᵥ (fun idx ↦ coeff m (formalDirDeriv (Sum.elim w dw) R idx)) =
    firstOrderMatrixA M K_mat *ᵥ (fun idx ↦ coeff m (Sum.elim w dw idx)) +
      fun idx ↦ coeff m (MvPowerSeries.subst (Sum.elim w dw) (secondOrderForceLift f idx))
theorem secondOrderAutBlockInvarianceAt_def :
    secondOrderAutBlockInvarianceAt M C K_mat f w dw R m ↔
      firstOrderMatrixB M C *ᵥ (fun idx ↦ coeff m (formalDirDeriv (Sum.elim w dw) R idx)) =
        firstOrderMatrixA M K_mat *ᵥ (fun idx ↦ coeff m (Sum.elim w dw idx)) +
          fun idx ↦ coeff m (MvPowerSeries.subst (Sum.elim w dw) (secondOrderForceLift f idx)) :=
  Iff.rfl

private lemma formalDirDeriv_sumElim_inl (i : Fin n) :
    formalDirDeriv (Sum.elim w dw) R (.inl i) = formalDirDeriv w R i := by
  rw [formalDirDeriv_def, formalDirDeriv_def]; rfl
private lemma formalDirDeriv_sumElim_inr (i : Fin n) :
    formalDirDeriv (Sum.elim w dw) R (.inr i) = formalDirDeriv dw R i := by
  rw [formalDirDeriv_def, formalDirDeriv_def]; rfl
private lemma constantCoeff_sumElim_zero {w dw : Fin n → MvPowerSeries (Fin M_ssm) ℂ}
    (hW0 : ∀ i, constantCoeff (w i) = 0 ∧ constantCoeff (dw i) = 0) :
    ∀ idx : Fin n ⊕ Fin n, constantCoeff (Sum.elim w dw idx) = 0 := by
  rintro (i | i) <;> simp [(hW0 i).1, (hW0 i).2]

private lemma coeff_subst_secondOrderForceLift_inl {w dw : Fin n → MvPowerSeries (Fin M_ssm) ℂ}
    (hW0 : ∀ i, constantCoeff (w i) = 0 ∧ constantCoeff (dw i) = 0) (i : Fin n) :
    coeff m (MvPowerSeries.subst (Sum.elim w dw) (secondOrderForceLift f (.inl i))) =
      -∑ᶠ ab : (Fin n ⊕ Fin n) →₀ ℕ, coeff ab (f i) * vecCompCoeff (Sum.elim w dw) ab m := by
  have hW := constantCoeff_sumElim_zero hW0
  have ha := hasSubst_of_constantCoeff_zero hW
  rw [secondOrderForceLift_inl, ← substAlgHom_apply ha, map_neg, substAlgHom_apply ha, map_neg,
    coeff_subst_eq_finsum_vecCompCoeff hW]

private lemma coeff_subst_secondOrderForceLift_inr (i : Fin n) :
    coeff m (MvPowerSeries.subst (Sum.elim w dw) (secondOrderForceLift f (.inr i))) = 0 := by
  rw [secondOrderForceLift_inr, ← map_zero MvPowerSeries.C, subst_C, map_zero, map_zero]

private lemma coeff_single_one_formalDirDeriv (g : Fin n → MvPowerSeries (Fin M_ssm) ℂ)
    {R : Fin M_ssm → MvPowerSeries (Fin M_ssm) ℂ} (hR0 : ∀ j, constantCoeff (R j) = 0)
    (i : Fin M_ssm) (l : Fin n) : coeff (Finsupp.single i 1) (formalDirDeriv g R l) =
      ∑ j : Fin M_ssm, coeff (Finsupp.single i 1) (R j) * coeff (Finsupp.single j 1) (g l) := by
  rw [coeff_formalDirDeriv_nonaut_left g R (fun j m ↦ coeff (Finsupp.single j 1) (g m)) l
    (fun _ ↦ rfl) (Finsupp.single i 1), Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun uk h ↦
      by
        have hk0 := (Finsupp.degree_eq_zero_iff uk.2).mp
          (by have := (Finset.mem_filter.mp h).2; simp at this; omega)
        rw [hk0, coeff_zero_eq_constantCoeff, hR0 j, mul_zero], add_zero]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- At `Finsupp.single i 1`, `secondOrderAutBlockInvarianceAt` reduces to linear invariance. -/
theorem secondOrderAutBlockInvarianceAt_single_one_iff
    {f : Fin n → MvPowerSeries (Fin n ⊕ Fin n) ℂ}
    {w dw : Fin n → MvPowerSeries (Fin M_ssm) ℂ} {R : Fin M_ssm → MvPowerSeries (Fin M_ssm) ℂ}
    (hW0 : ∀ l, constantCoeff (w l) = 0 ∧ constantCoeff (dw l) = 0)
    (hR0 : ∀ j, constantCoeff (R j) = 0)
    (hf : ∀ l (ab : (Fin n ⊕ Fin n) →₀ ℕ), ab.degree ≤ 1 → coeff ab (f l) = 0) (i : Fin M_ssm) :
    secondOrderAutBlockInvarianceAt M C K_mat f w dw R (Finsupp.single i 1) ↔
      firstOrderMatrixB M C *ᵥ (∑ j : Fin M_ssm, coeff (Finsupp.single i 1) (R j) •
          Sum.elim (fun l ↦ coeff (Finsupp.single j 1) (w l))
            (fun l ↦ coeff (Finsupp.single j 1) (dw l))) =
        firstOrderMatrixA M K_mat *ᵥ Sum.elim (fun l ↦ coeff (Finsupp.single i 1) (w l))
          (fun l ↦ coeff (Finsupp.single i 1) (dw l)) := by
  rw [secondOrderAutBlockInvarianceAt_def,
    show (fun idx ↦ coeff (Finsupp.single i 1) (formalDirDeriv (Sum.elim w dw) R idx)) =
      ∑ j, coeff (Finsupp.single i 1) (R j) • Sum.elim (fun l ↦ coeff (Finsupp.single j 1) (w l))
        (fun l ↦ coeff (Finsupp.single j 1) (dw l)) by
      ext (l | l) <;> [rw [formalDirDeriv_sumElim_inl]; rw [formalDirDeriv_sumElim_inr]] <;>
        rw [coeff_single_one_formalDirDeriv _ hR0] <;> simp,
    show (fun idx ↦ coeff (Finsupp.single i 1)
      (MvPowerSeries.subst (Sum.elim w dw) (secondOrderForceLift f idx))) = 0 by
      ext (l | l)
      · rw [coeff_subst_secondOrderForceLift_inl f _ hW0, Pi.zero_apply, neg_eq_zero]
        refine finsum_eq_zero_of_forall_eq_zero fun ab ↦ ?_
        by_cases hab : ab.degree ≤ 1
        · simp [hf l ab hab]
        · rw [vecCompCoeff_eq_zero_of_degree_lt (constantCoeff_sumElim_zero hW0) (by simp; omega),
            mul_zero]
      · exact coeff_subst_secondOrderForceLift_inr f w dw _ l,
    add_zero, show (fun idx ↦ coeff (Finsupp.single i 1) (Sum.elim w dw idx)) =
      Sum.elim (fun l ↦ coeff (Finsupp.single i 1) (w l))
        (fun l ↦ coeff (Finsupp.single i 1) (dw l)) by ext (l | l) <;> rfl]

/-- Eliminating leading-order velocities yields the second-order leading eigenproblem. -/
theorem secondOrderAutBlockInvarianceAt_leading_iff {M : Matrix (Fin n) (Fin n) ℂ}
    {f : Fin n → MvPowerSeries (Fin n ⊕ Fin n) ℂ} {w dw : Fin n → MvPowerSeries (Fin M_ssm) ℂ}
    {R : Fin M_ssm → MvPowerSeries (Fin M_ssm) ℂ} (hM : IsUnit M.det)
    (hW0 : ∀ l, constantCoeff (w l) = 0 ∧ constantCoeff (dw l) = 0)
    (hR0 : ∀ j, constantCoeff (R j) = 0)
    (hf : ∀ l (ab : (Fin n ⊕ Fin n) →₀ ℕ), ab.degree ≤ 1 → coeff ab (f l) = 0) :
    (∀ i : Fin M_ssm, secondOrderAutBlockInvarianceAt M C K_mat f w dw R (Finsupp.single i 1)) ↔
      (∀ i : Fin M_ssm, (fun l ↦ coeff (Finsupp.single i 1) (dw l)) =
          ∑ j : Fin M_ssm, coeff (Finsupp.single i 1) (R j) •
            (fun l ↦ coeff (Finsupp.single j 1) (w l))) ∧
        ∀ i : Fin M_ssm, M *ᵥ (∑ j : Fin M_ssm, ∑ k : Fin M_ssm,
              (coeff (Finsupp.single j 1) (R k) * coeff (Finsupp.single i 1) (R j)) •
                (fun l ↦ coeff (Finsupp.single k 1) (w l))) +
            C *ᵥ (∑ j : Fin M_ssm, coeff (Finsupp.single i 1) (R j) •
              (fun l ↦ coeff (Finsupp.single j 1) (w l))) +
            K_mat *ᵥ (fun l ↦ coeff (Finsupp.single i 1) (w l)) = 0 := by
  let w₁ (j : Fin M_ssm) : Fin n → ℂ := fun l ↦ coeff (Finsupp.single j 1) (w l)
  let dw₁ (j : Fin M_ssm) : Fin n → ℂ := fun l ↦ coeff (Finsupp.single j 1) (dw l)
  let r (j i : Fin M_ssm) : ℂ := coeff (Finsupp.single i 1) (R j)
  have hstep : ∀ i, secondOrderAutBlockInvarianceAt M C K_mat f w dw R (Finsupp.single i 1) ↔
      dw₁ i = ∑ j, r j i • w₁ j ∧
        M *ᵥ (∑ j, r j i • dw₁ j) + C *ᵥ (∑ j, r j i • w₁ j) + K_mat *ᵥ w₁ i = 0 := fun i ↦ by
    rw [secondOrderAutBlockInvarianceAt_single_one_iff M C K_mat hW0 hR0 hf i,
      firstOrderMatrixB_mulVec, firstOrderMatrixA_mulVec,
      show (∑ j, r j i • Sum.elim (w₁ j) (dw₁ j)) ∘ Sum.inl = ∑ j, r j i • w₁ j by ext l; simp,
      show (∑ j, r j i • Sum.elim (w₁ j) (dw₁ j)) ∘ Sum.inr = ∑ j, r j i • dw₁ j by ext l; simp,
      Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_eq_iff, and_comm]
    refine and_congr
      ⟨fun h ↦ (mulVec_eq_of_isUnit_det hM h).symm, fun h ↦ congr_arg (M *ᵥ ·) h.symm⟩
      ⟨fun h ↦ funext fun l ↦ ?_, fun h ↦ funext fun l ↦ ?_⟩ <;>
      { have hl := congr_fun h l; simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hl ⊢
        linear_combination hl }
  have hsub : ∀ (hdw_all : ∀ j, dw₁ j = ∑ k, r k j • w₁ k) (i : Fin M_ssm),
      (∑ j, r j i • dw₁ j) = ∑ j, ∑ k, (r k j * r j i) • w₁ k := fun hdw_all i ↦
    Finset.sum_congr rfl fun j _ ↦ by
      rw [hdw_all j, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, mul_comm]
  exact ⟨fun hall ↦ let hdw_all := fun i ↦ ((hstep i).mp (hall i)).1
      ⟨hdw_all, fun i ↦ hsub hdw_all i ▸ ((hstep i).mp (hall i)).2⟩,
    fun ⟨hdw_all, heig⟩ i ↦ (hstep i).mpr ⟨hdw_all i, (hsub hdw_all i).symm ▸ heig i⟩⟩

/-- Modal specialization `w_{e_j} = phi j`, `R^j_{e_i} = δ_{ji} lam_j` of leading invariance. -/
theorem secondOrderAutBlockInvarianceAt_leading_modal_iff {M : Matrix (Fin n) (Fin n) ℂ}
    {f : Fin n → MvPowerSeries (Fin n ⊕ Fin n) ℂ} {w dw : Fin n → MvPowerSeries (Fin M_ssm) ℂ}
    {R : Fin M_ssm → MvPowerSeries (Fin M_ssm) ℂ} (hM : IsUnit M.det)
    (hW0 : ∀ l, constantCoeff (w l) = 0 ∧ constantCoeff (dw l) = 0)
    (hR0 : ∀ j, constantCoeff (R j) = 0)
    (hf : ∀ l (ab : (Fin n ⊕ Fin n) →₀ ℕ), ab.degree ≤ 1 → coeff ab (f l) = 0)
    (hw1 : ∀ j, (fun l ↦ coeff (Finsupp.single j 1) (w l)) = phi j)
    (hR1 : ∀ j i, coeff (Finsupp.single i 1) (R j) = if j = i then lam j else 0) :
    (∀ i : Fin M_ssm, secondOrderAutBlockInvarianceAt M C K_mat f w dw R (Finsupp.single i 1)) ↔
      ∀ i : Fin M_ssm, (fun l ↦ coeff (Finsupp.single i 1) (dw l)) = lam i • phi i ∧
        quadraticPencil M C K_mat (lam i) *ᵥ phi i = 0 := by
  rw [secondOrderAutBlockInvarianceAt_leading_iff C K_mat hM hW0 hR0 hf, forall_and]
  refine and_congr (forall_congr' fun i ↦ by simp [hw1, hR1]) (forall_congr' fun i ↦ ?_)
  rw [show (∑ j : Fin M_ssm, coeff (Finsupp.single i 1) (R j) •
        (fun l ↦ coeff (Finsupp.single j 1) (w l))) = lam i • phi i by simp [hw1, hR1],
    show (∑ j : Fin M_ssm, ∑ k : Fin M_ssm,
        (coeff (Finsupp.single j 1) (R k) * coeff (Finsupp.single i 1) (R j)) •
          (fun l ↦ coeff (Finsupp.single k 1) (w l))) = (lam i ^ 2) • phi i by simp [hw1, hR1, sq],
    hw1 i, quadraticPencil_def, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, mulVec_smul,
    mulVec_smul]

/-! ### 2. Higher-Order Autonomous Homological Operators and Displacement Reduction -/

/-- Autonomous second-order homological operator `K_mat + spectralSum lam m • C +
(spectralSum lam m) ^ 2 • M`. -/
def secondOrderAutOp : Matrix (Fin n) (Fin n) ℂ :=
  K_mat + spectralSum lam m • C + (spectralSum lam m) ^ 2 • M
theorem secondOrderAutOp_def : secondOrderAutOp M C K_mat lam m =
    K_mat + spectralSum lam m • C + (spectralSum lam m) ^ 2 • M := rfl
@[simp] theorem secondOrderAutOp_eq_quadraticPencil :
    secondOrderAutOp M C K_mat lam m = quadraticPencil M C K_mat (spectralSum lam m) := by
  ext i j; simp [secondOrderAutOp]; ring

/-- Modal coupling matrix `D_m` with `j`-th column `-(((spectralSum lam m + lam j) • M + C) *ᵥ
phi j)`. -/
def secondOrderAutMatrixD : Matrix (Fin n) (Fin M_ssm) ℂ :=
  Matrix.of fun i j ↦ -((((spectralSum lam m + lam j) • M + C) *ᵥ phi j) i)
theorem secondOrderAutMatrixD_def : secondOrderAutMatrixD M C phi lam m =
    Matrix.of fun i j ↦ -((((spectralSum lam m + lam j) • M + C) *ᵥ phi j) i) := rfl
@[simp] theorem secondOrderAutMatrixD_apply (i : Fin n) (j : Fin M_ssm) :
    secondOrderAutMatrixD M C phi lam m i j =
      -((((spectralSum lam m + lam j) • M + C) *ᵥ phi j) i) := rfl

/-- Action of `secondOrderAutMatrixD` on a reduced-dynamics coefficient vector `r`. -/
theorem secondOrderAutMatrixD_mulVec (r : Fin M_ssm → ℂ) :
    secondOrderAutMatrixD M C phi lam m *ᵥ r =
      -∑ j : Fin M_ssm, r j • (((spectralSum lam m + lam j) • M + C) *ᵥ phi j) := by
  ext i; change (∑ j, secondOrderAutMatrixD M C phi lam m i j * r j) = _
  simp only [secondOrderAutMatrixD_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Strict lower-order displacement-reduced-dynamics convolution vector `V_m`. -/
noncomputable def secondOrderAutV : Fin n → ℂ :=
  ∑ j : Fin M_ssm, ∑ uk ∈ (Finset.antidiagonal (m + Finsupp.single j 1)).filter
      (fun uk ↦ 1 < uk.1.degree ∧ uk.1.degree < m.degree),
    (((uk.1 : Fin M_ssm →₀ ℕ) j : ℂ) * coeff uk.2 (R j)) • (fun i ↦ coeff uk.1 (w i))
theorem secondOrderAutV_def : secondOrderAutV w R m = ∑ j : Fin M_ssm,
    ∑ uk ∈ (Finset.antidiagonal (m + Finsupp.single j 1)).filter
        (fun uk ↦ 1 < uk.1.degree ∧ uk.1.degree < m.degree),
      (((uk.1 : Fin M_ssm →₀ ℕ) j : ℂ) * coeff uk.2 (R j)) • (fun i ↦ coeff uk.1 (w i)) := rfl
@[simp] theorem secondOrderAutV_apply (i : Fin n) : secondOrderAutV w R m i = ∑ j : Fin M_ssm,
    ∑ uk ∈ (Finset.antidiagonal (m + Finsupp.single j 1)).filter
        (fun uk ↦ 1 < uk.1.degree ∧ uk.1.degree < m.degree),
      ((uk.1 : Fin M_ssm →₀ ℕ) j : ℂ) * coeff uk.2 (R j) * coeff uk.1 (w i) := by
  simp [secondOrderAutV]

/-- Strict lower-order velocity, damping, and nonlinear internal-force vector `Y_m` with the
`+ ∑ᶠ ab, coeff ab (f i) * vecCompCoeff (Sum.elim w dw) ab m` sign from `secondOrderForceLift`. -/
noncomputable def secondOrderAutY : Fin n → ℂ :=
  (∑ j : Fin M_ssm, ∑ uk ∈ (Finset.antidiagonal (m + Finsupp.single j 1)).filter
        (fun uk ↦ 1 < uk.1.degree ∧ uk.1.degree < m.degree),
      (((uk.1 : Fin M_ssm →₀ ℕ) j : ℂ) * coeff uk.2 (R j)) • (M *ᵥ fun i ↦ coeff uk.1 (dw i))) +
    C *ᵥ secondOrderAutV w R m +
    fun i ↦ ∑ᶠ ab : (Fin n ⊕ Fin n) →₀ ℕ, coeff ab (f i) * vecCompCoeff (Sum.elim w dw) ab m
theorem secondOrderAutY_def : secondOrderAutY M C f w dw R m =
    (∑ j : Fin M_ssm, ∑ uk ∈ (Finset.antidiagonal (m + Finsupp.single j 1)).filter
          (fun uk ↦ 1 < uk.1.degree ∧ uk.1.degree < m.degree),
        (((uk.1 : Fin M_ssm →₀ ℕ) j : ℂ) * coeff uk.2 (R j)) • (M *ᵥ fun i ↦ coeff uk.1 (dw i))) +
      C *ᵥ secondOrderAutV w R m +
      fun i ↦ ∑ᶠ ab : (Fin n ⊕ Fin n) →₀ ℕ,
        coeff ab (f i) * vecCompCoeff (Sum.elim w dw) ab m := rfl

/-- Lower-order right-hand side `C_m = - spectralSum lam m • (M *ᵥ V_m) - Y_m`. -/
noncomputable def secondOrderAutRHS : Fin n → ℂ :=
  -spectralSum lam m • (M *ᵥ secondOrderAutV w R m) - secondOrderAutY M C f w dw R m
theorem secondOrderAutRHS_def : secondOrderAutRHS M C f w dw R lam m =
    -spectralSum lam m • (M *ᵥ secondOrderAutV w R m) - secondOrderAutY M C f w dw R m := rfl

section
variable {f : Fin n → MvPowerSeries (Fin n ⊕ Fin n) ℂ}
  {w₁ dw₁ w₂ dw₂ : Fin n → MvPowerSeries (Fin M_ssm) ℂ}
  {R₁ R₂ : Fin M_ssm → MvPowerSeries (Fin M_ssm) ℂ} {m : Fin M_ssm →₀ ℕ}

/-- `secondOrderAutV` at `m` depends strictly on coefficients of `w` and `R` of degree `< |m|`. -/
theorem secondOrderAutV_congr_lt
    (hw : ∀ i (u : Fin M_ssm →₀ ℕ), u.degree < m.degree → coeff u (w₁ i) = coeff u (w₂ i))
    (hR : ∀ j (u : Fin M_ssm →₀ ℕ), u.degree < m.degree → coeff u (R₁ j) = coeff u (R₂ j)) :
    secondOrderAutV w₁ R₁ m = secondOrderAutV w₂ R₂ m := by
  rw [secondOrderAutV_def, secondOrderAutV_def]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun uk huk ↦ ?_
  rw [Finset.mem_filter, Finset.mem_antidiagonal] at huk
  have hdeg : uk.1.degree + uk.2.degree = m.degree + 1 := by
    simpa [map_add] using congr_arg Finsupp.degree huk.1
  rw [hR j uk.2 (by omega)]; exact congr_arg _ (funext fun i ↦ hw i uk.1 huk.2.2)

/-- `secondOrderAutY` at `m` depends strictly on coefficients of `w, dw, R` of degree `< |m|`. -/
theorem secondOrderAutY_congr_lt
    (hW₁ : ∀ i, constantCoeff (w₁ i) = 0 ∧ constantCoeff (dw₁ i) = 0)
    (hW₂ : ∀ i, constantCoeff (w₂ i) = 0 ∧ constantCoeff (dw₂ i) = 0)
    (hf : ∀ i (ab : (Fin n ⊕ Fin n) →₀ ℕ), ab.degree ≤ 1 → coeff ab (f i) = 0)
    (hw : ∀ i (u : Fin M_ssm →₀ ℕ), u.degree < m.degree → coeff u (w₁ i) = coeff u (w₂ i))
    (hdw : ∀ i (u : Fin M_ssm →₀ ℕ), u.degree < m.degree → coeff u (dw₁ i) = coeff u (dw₂ i))
    (hR : ∀ j (u : Fin M_ssm →₀ ℕ), u.degree < m.degree → coeff u (R₁ j) = coeff u (R₂ j)) :
    secondOrderAutY M C f w₁ dw₁ R₁ m = secondOrderAutY M C f w₂ dw₂ R₂ m := by
  rw [secondOrderAutY_def, secondOrderAutY_def, secondOrderAutV_congr_lt hw hR]
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ rfl) (funext fun i ↦ finsum_congr fun ab ↦ ?_)
  · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun uk huk ↦ ?_
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at huk
    have hdeg : uk.1.degree + uk.2.degree = m.degree + 1 := by
      simpa [map_add] using congr_arg Finsupp.degree huk.1
    rw [hR j uk.2 (by omega)]
    exact congr_arg _ (congr_arg (M *ᵥ ·) (funext fun i ↦ hdw i uk.1 huk.2.2))
  · by_cases hab : ab.degree ≤ 1
    · simp [hf i ab hab]
    · rw [vecCompCoeff_congr_lt (constantCoeff_sumElim_zero hW₁) (constantCoeff_sumElim_zero hW₂)
        (by omega : 2 ≤ ab.degree)]
      rintro (l | l) u hu <;> [exact hw l u hu; exact hdw l u hu]

/-- `secondOrderAutRHS` at `m` depends strictly on coefficients of `w, dw, R` of degree `< |m|`. -/
theorem secondOrderAutRHS_congr_lt
    (hW₁ : ∀ i, constantCoeff (w₁ i) = 0 ∧ constantCoeff (dw₁ i) = 0)
    (hW₂ : ∀ i, constantCoeff (w₂ i) = 0 ∧ constantCoeff (dw₂ i) = 0)
    (hf : ∀ i (ab : (Fin n ⊕ Fin n) →₀ ℕ), ab.degree ≤ 1 → coeff ab (f i) = 0)
    (hw : ∀ i (u : Fin M_ssm →₀ ℕ), u.degree < m.degree → coeff u (w₁ i) = coeff u (w₂ i))
    (hdw : ∀ i (u : Fin M_ssm →₀ ℕ), u.degree < m.degree → coeff u (dw₁ i) = coeff u (dw₂ i))
    (hR : ∀ j (u : Fin M_ssm →₀ ℕ), u.degree < m.degree → coeff u (R₁ j) = coeff u (R₂ j)) :
    secondOrderAutRHS M C f w₁ dw₁ R₁ lam m = secondOrderAutRHS M C f w₂ dw₂ R₂ lam m := by
  rw [secondOrderAutRHS_def, secondOrderAutRHS_def, secondOrderAutV_congr_lt hw hR,
    secondOrderAutY_congr_lt M C hW₁ hW₂ hf hw hdw hR]

end

/-- For `2 ≤ m.degree`, `[Dw · R]_m = spectralSum lam m • w_m + ∑_j R^j_m • phi_j + V_m`. -/
theorem formalDirDeriv_displacement_eq_relation_aut (hR0 : ∀ j, constantCoeff (R j) = 0)
    (hw1 : ∀ j, (fun i ↦ coeff (Finsupp.single j 1) (w i)) = phi j)
    (hR1 : ∀ j i, coeff (Finsupp.single i 1) (R j) = if j = i then lam j else 0)
    {m : Fin M_ssm →₀ ℕ} (hm : 2 ≤ m.degree) :
    (fun i ↦ coeff m (formalDirDeriv w R i)) = spectralSum lam m • (fun i ↦ coeff m (w i)) +
      (∑ j : Fin M_ssm, coeff m (R j) • phi j) + secondOrderAutV w R m := by
  ext i
  rw [coeff_formalDirDeriv_autonomous_decomp w R phi lam i hR0 (fun j ↦ congr_fun (hw1 j) i) hR1 hm]
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, secondOrderAutV_apply]
  congr 1; · congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun uk _ ↦ by ring

/-- Higher-order $2n$-dimensional block invariance equation at `m` (`2 ≤ m.degree`). -/
theorem secondOrderAutBlockInvarianceAt_iff_highOrderBlock
    (hW0 : ∀ i, constantCoeff (w i) = 0 ∧ constantCoeff (dw i) = 0)
    (hR0 : ∀ j, constantCoeff (R j) = 0)
    (hw1 : ∀ j, (fun i ↦ coeff (Finsupp.single j 1) (w i)) = phi j)
    (hdw1 : ∀ j, (fun i ↦ coeff (Finsupp.single j 1) (dw i)) = lam j • phi j)
    (hR1 : ∀ j i, coeff (Finsupp.single i 1) (R j) = if j = i then lam j else 0)
    {m : Fin M_ssm →₀ ℕ} (hm : 2 ≤ m.degree) :
    secondOrderAutBlockInvarianceAt M C K_mat f w dw R m ↔
      (firstOrderMatrixA M K_mat - spectralSum lam m • firstOrderMatrixB M C) *ᵥ
          Sum.elim (fun i ↦ coeff m (w i)) (fun i ↦ coeff m (dw i)) =
        (∑ j : Fin M_ssm, coeff m (R j) •
            (firstOrderMatrixB M C *ᵥ rightModalLift (phi j) (lam j))) +
          fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 M *ᵥ
            Sum.elim (secondOrderAutY M C f w dw R m) (secondOrderAutV w R m) := by
  rw [secondOrderAutBlockInvarianceAt_def, ← sub_eq_zero (a := firstOrderMatrixB _ _ *ᵥ _),
    ← sub_eq_zero (a := (firstOrderMatrixA _ _ - _) *ᵥ _),
    ← neg_eq_zero (a := (firstOrderMatrixA _ _ - _) *ᵥ _ - _)]
  refine Eq.congr_left ?_
  let U_dw : Fin n → ℂ := ∑ j : Fin M_ssm,
    ∑ uk ∈ (Finset.antidiagonal (m + Finsupp.single j 1)).filter
        (fun uk ↦ 1 < uk.1.degree ∧ uk.1.degree < m.degree),
      (((uk.1 : Fin M_ssm →₀ ℕ) j : ℂ) * coeff uk.2 (R j)) • (fun i ↦ coeff uk.1 (dw i))
  have hderiv_inl : (fun idx ↦ coeff m (formalDirDeriv (Sum.elim w dw) R idx)) ∘ Sum.inl =
      spectralSum lam m • (fun i ↦ coeff m (w i)) +
        (∑ j : Fin M_ssm, coeff m (R j) • phi j) + secondOrderAutV w R m := by
    rw [← formalDirDeriv_displacement_eq_relation_aut w R phi lam hR0 hw1 hR1 hm]
    ext i; exact congr_arg (coeff m) (formalDirDeriv_sumElim_inl w dw R i)
  have hderiv_inr : (fun idx ↦ coeff m (formalDirDeriv (Sum.elim w dw) R idx)) ∘ Sum.inr =
      spectralSum lam m • (fun i ↦ coeff m (dw i)) +
        (∑ j : Fin M_ssm, coeff m (R j) • (lam j • phi j)) + U_dw := by
    ext i; rw [Function.comp_apply, formalDirDeriv_sumElim_inr,
      coeff_formalDirDeriv_autonomous_decomp dw R (fun j ↦ lam j • phi j) lam i hR0
        (fun j ↦ congr_fun (hdw1 j) i) hR1 hm]
    simp only [U_dw, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    congr 1; · congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun uk _ ↦ by ring
  have hmodal : C *ᵥ (∑ j : Fin M_ssm, coeff m (R j) • phi j) +
      M *ᵥ (∑ j : Fin M_ssm, coeff m (R j) • (lam j • phi j)) =
        ∑ j : Fin M_ssm, coeff m (R j) • (C *ᵥ phi j + M *ᵥ (lam j • phi j)) := by
    simp only [mulVec_sum, mulVec_smul, ← Finset.sum_add_distrib, smul_add]
  rw [show (fun idx ↦ coeff m (Sum.elim w dw idx)) =
      Sum.elim (fun i ↦ coeff m (w i)) (fun i ↦ coeff m (dw i)) by ext (i | i) <;> rfl,
    firstOrderMatrixB_mulVec, firstOrderMatrixA_mulVec, hderiv_inl, hderiv_inr, sub_mulVec,
    smul_mulVec, firstOrderMatrixA_mulVec, firstOrderMatrixB_mulVec, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, firstOrderMatrixB_mulVec,
    rightModalLift_comp_inl, rightModalLift_comp_inr, mulVec_add, one_mulVec, zero_mulVec,
    add_zero, zero_add, secondOrderAutY_def]
  rw [show (∑ j : Fin M_ssm, ∑ uk ∈ (Finset.antidiagonal (m + Finsupp.single j 1)).filter
        (fun uk ↦ 1 < uk.1.degree ∧ uk.1.degree < m.degree),
      (((uk.1 : Fin M_ssm →₀ ℕ) j : ℂ) * coeff uk.2 (R j)) • (M *ᵥ fun i ↦ coeff uk.1 (dw i))) =
    M *ᵥ U_dw by simp only [U_dw, mulVec_sum, mulVec_smul]]
  ext (i | i)
  · have hm_i := congr_fun hmodal i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
      coeff_subst_secondOrderForceLift_inl f m hW0, mulVec_smul, Sum.elim_inl, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul] at hm_i ⊢
    linear_combination hm_i
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, coeff_subst_secondOrderForceLift_inr,
      mulVec_smul, mulVec_sum, Sum.elim_inr, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]; ring

/-- For nonsingular `M` and `2 ≤ m.degree` under modal leading-order assumptions, block invariance
at `m` is equivalent to `L_m w_m = D_m R_m + C_m` and the explicit velocity relation for `dw_m`. -/
theorem secondOrderAutBlockInvarianceAt_iff {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsUnit M.det)
    (hW0 : ∀ i, constantCoeff (w i) = 0 ∧ constantCoeff (dw i) = 0)
    (hR0 : ∀ j, constantCoeff (R j) = 0)
    (hw1 : ∀ j, (fun i ↦ coeff (Finsupp.single j 1) (w i)) = phi j)
    (hdw1 : ∀ j, (fun i ↦ coeff (Finsupp.single j 1) (dw i)) = lam j • phi j)
    (hR1 : ∀ j i, coeff (Finsupp.single i 1) (R j) = if j = i then lam j else 0)
    {m : Fin M_ssm →₀ ℕ} (hm : 2 ≤ m.degree) :
    secondOrderAutBlockInvarianceAt M C K_mat f w dw R m ↔
      secondOrderAutOp M C K_mat lam m *ᵥ (fun i ↦ coeff m (w i)) =
          secondOrderAutMatrixD M C phi lam m *ᵥ (fun j ↦ coeff m (R j)) +
            secondOrderAutRHS M C f w dw R lam m ∧
        (fun i ↦ coeff m (dw i)) = spectralSum lam m • (fun i ↦ coeff m (w i)) +
          (∑ j : Fin M_ssm, coeff m (R j) • phi j) + secondOrderAutV w R m := by
  rw [secondOrderAutBlockInvarianceAt_iff_highOrderBlock M C K_mat f w dw R phi lam
    hW0 hR0 hw1 hdw1 hR1 hm]
  let w_m : Fin n → ℂ := fun i ↦ coeff m (w i)
  let dw_m : Fin n → ℂ := fun i ↦ coeff m (dw i)
  let R_m : Fin M_ssm → ℂ := fun j ↦ coeff m (R j)
  let Λ_m : ℂ := spectralSum lam m
  have hsum_D : Λ_m • (∑ j, R_m j • (M *ᵥ phi j)) +
      (∑ j, R_m j • (C *ᵥ phi j + M *ᵥ (lam j • phi j))) =
        -(secondOrderAutMatrixD M C phi lam m *ᵥ R_m) := by
    rw [secondOrderAutMatrixD_mulVec, neg_neg, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ext i; simp only [add_mulVec, smul_mulVec, mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Λ_m]; ring
  simp only [sub_mulVec, smul_mulVec, firstOrderMatrixA_mulVec, firstOrderMatrixB_mulVec,
    fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, rightModalLift_comp_inl,
    rightModalLift_comp_inr, one_mulVec, zero_mulVec, add_zero, zero_add]
  rw [show (∑ j, R_m j • Sum.elim (C *ᵥ phi j + M *ᵥ (lam j • phi j)) (M *ᵥ phi j)) +
        Sum.elim (secondOrderAutY M C f w dw R m) (M *ᵥ secondOrderAutV w R m) =
      Sum.elim ((∑ j, R_m j • (C *ᵥ phi j + M *ᵥ (lam j • phi j))) +
        secondOrderAutY M C f w dw R m)
        ((∑ j, R_m j • (M *ᵥ phi j)) + M *ᵥ secondOrderAutV w R m) by
      ext (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply],
    show Sum.elim (-(K_mat *ᵥ w_m)) (M *ᵥ dw_m) -
        Λ_m • Sum.elim (C *ᵥ w_m + M *ᵥ dw_m) (M *ᵥ w_m) =
      Sum.elim (-(K_mat *ᵥ w_m) - Λ_m • (C *ᵥ w_m + M *ᵥ dw_m))
        (M *ᵥ dw_m - Λ_m • (M *ᵥ w_m)) by
      ext (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.smul_apply],
    sumElim_eq_iff]
  have hbot : M *ᵥ dw_m - Λ_m • (M *ᵥ w_m) =
      (∑ j, R_m j • (M *ᵥ phi j)) + M *ᵥ secondOrderAutV w R m ↔
        dw_m = Λ_m • w_m + (∑ j, R_m j • phi j) + secondOrderAutV w R m :=
    ⟨fun h ↦ mulVec_eq_of_isUnit_det hM <| funext fun i ↦ by
      have hi := congr_fun h i
      simp only [mulVec_add, mulVec_smul, mulVec_sum, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        Finset.sum_apply] at hi ⊢; linear_combination hi,
    fun h ↦ funext fun i ↦ by
      have hi := congr_fun (congr_arg (M *ᵥ ·) h) i
      simp only [mulVec_add, mulVec_smul, mulVec_sum, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        Finset.sum_apply] at hi ⊢; linear_combination hi⟩
  rw [hbot]
  refine and_congr_left fun hdw_eq ↦ ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  all_goals
    have hi := congr_fun h i
    have hMdw := congr_fun (congr_arg (M *ᵥ ·) hdw_eq) i
    have hDi := congr_fun hsum_D i
    simp only [mulVec_add, mulVec_smul, mulVec_sum] at hMdw
    rw [secondOrderAutOp_def, secondOrderAutRHS_def] at *
    simp only [add_mulVec, smul_mulVec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, Λ_m] at hi hMdw hDi ⊢
    linear_combination -hi - spectralSum lam m * hMdw - hDi

/-! ### 3. Velocity Parametrization from Displacement and Smooth Chain Rule -/

/-- For nonsingular `M`, `secondOrderAutBlockInvarianceAt` gives `coeff m (dw i) = coeff m
(formalDirDeriv w R i)`. -/
theorem coeff_formalDirDeriv_displacement_eq_vel {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : IsUnit M.det) {m : Fin M_ssm →₀ ℕ}
    (hinv : secondOrderAutBlockInvarianceAt M C K_mat f w dw R m) (i : Fin n) :
    coeff m (dw i) = coeff m (formalDirDeriv w R i) := by
  rw [secondOrderAutBlockInvarianceAt_def] at hinv
  have hinr : M *ᵥ (fun k ↦ coeff m (formalDirDeriv w R k)) = M *ᵥ (fun k ↦ coeff m (dw k)) := by
    ext l; have hl := congr_fun hinv (.inr l)
    rw [firstOrderMatrixB_mulVec, firstOrderMatrixA_mulVec,
      show (fun idx ↦ coeff m (formalDirDeriv (Sum.elim w dw) R idx)) ∘ Sum.inl =
        fun k ↦ coeff m (formalDirDeriv w R k) from
        funext fun k ↦ congr_arg (coeff m) (formalDirDeriv_sumElim_inl w dw R k),
      show (fun idx ↦ coeff m (Sum.elim w dw idx)) ∘ Sum.inr = fun k ↦ coeff m (dw k) from rfl,
      Pi.add_apply, coeff_subst_secondOrderForceLift_inr, add_zero, Sum.elim_inr, Sum.elim_inr]
      at hl
    exact hl
  exact congr_fun (mulVec_eq_of_isUnit_det hM hinr).symm i

/-- Multi-index convolution expansion of `coeff m (dw i)` from `w` and `R`. -/
theorem coeff_vel_eq_sum_antidiagonal {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsUnit M.det)
    {m : Fin M_ssm →₀ ℕ} (hinv : secondOrderAutBlockInvarianceAt M C K_mat f w dw R m)
    (i : Fin n) : coeff m (dw i) = ∑ j : Fin M_ssm,
      ∑ uk ∈ Finset.antidiagonal (m + Finsupp.single j 1),
        coeff uk.1 (w i) * (uk.1 j : ℂ) * coeff uk.2 (R j) := by
  rw [coeff_formalDirDeriv_displacement_eq_vel C K_mat f w dw R hM hinv i, coeff_formalDirDeriv]

/-- Smooth chain-rule identity along a reduced trajectory `p' = R_eval (p t)`. -/
theorem hasDerivAt_displacement_expansion (supp : Finset (Fin M_ssm →₀ ℕ))
    (w_coeff : (Fin M_ssm →₀ ℕ) → Fin n → ℂ) (R_eval : (Fin M_ssm → ℂ) → Fin M_ssm → ℂ)
    {p : ℝ → Fin M_ssm → ℂ} {t : ℝ} (hp : ∀ j, HasDerivAt (fun τ ↦ p τ j) (R_eval (p t) j) t) :
    HasDerivAt (fun τ ↦ ∑ m ∈ supp, evalMonomial (p τ) m • w_coeff m)
      (∑ m ∈ supp, ∑ j : Fin M_ssm,
        ((m j : ℂ) * evalMonomial (p t) (m - Finsupp.single j 1) * R_eval (p t) j) •
          w_coeff m) t :=
  (HasDerivAt.fun_sum fun m _ ↦
    (hasDerivAt_evalMonomial m hp).smul_const (w_coeff m)).congr_deriv
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_smul)

/-! ### 4. Autonomous Normal-Form Projection and Lightly Damped Near-Resonance -/

/-- At exact resonance `spectralSum lam m = lam i`, any left quadratic eigenvector `theta_i`
annihilates `secondOrderAutOp M C K_mat lam m *ᵥ w_m`. -/
theorem dotProduct_leftEigenvec_secondOrderAutOp_eq_zero {theta_i : Fin n → ℂ} {i : Fin M_ssm}
    {m : Fin M_ssm →₀ ℕ} (htheta : vecMul (star theta_i) (quadraticPencil M C K_mat (lam i)) = 0)
    (hres : spectralSum lam m = lam i) (w_m : Fin n → ℂ) :
    dotProduct (star theta_i) (secondOrderAutOp M C K_mat lam m *ᵥ w_m) = 0 := by
  rw [secondOrderAutOp_eq_quadraticPencil, hres, dotProduct_mulVec, htheta, zero_dotProduct]

/-- Autonomous normal-form scalar projection equation determining `R_m i` when `R_m` is supported
on mode `i` and `L_m *ᵥ w_m` is orthogonal to `theta i`. -/
theorem secondOrderAut_normalForm_projection {m : Fin M_ssm →₀ ℕ} {i : Fin M_ssm}
    {w_m : Fin n → ℂ} {R_m : Fin M_ssm → ℂ}
    (hhom : secondOrderAutOp M C K_mat lam m *ᵥ w_m =
      secondOrderAutMatrixD M C phi lam m *ᵥ R_m + secondOrderAutRHS M C f w dw R lam m)
    (hsupp : ∀ j, j ≠ i → R_m j = 0)
    (horth : dotProduct (star (theta i)) (secondOrderAutOp M C K_mat lam m *ᵥ w_m) = 0) :
    dotProduct (star (theta i)) (((spectralSum lam m + lam i) • M + C) *ᵥ phi i) * R_m i =
      -dotProduct (star (theta i))
        (spectralSum lam m • (M *ᵥ secondOrderAutV w R m) + secondOrderAutY M C f w dw R m) := by
  have hDsingle : secondOrderAutMatrixD M C phi lam m *ᵥ R_m =
      -(R_m i • (((spectralSum lam m + lam i) • M + C) *ᵥ phi i)) := by
    rw [secondOrderAutMatrixD_mulVec, Finset.sum_eq_single i]
    · intro j _ hji; simp [hsupp j hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hpair := congr_arg (dotProduct (star (theta i))) hhom
  rw [horth, hDsingle, secondOrderAutRHS_def, dotProduct_add, dotProduct_neg, dotProduct_smul,
    smul_eq_mul, show -spectralSum lam m • (M *ᵥ secondOrderAutV w R m) -
      secondOrderAutY M C f w dw R m = -(spectralSum lam m • (M *ᵥ secondOrderAutV w R m) +
        secondOrderAutY M C f w dw R m) by ext l; simp; ring, dotProduct_neg] at hpair
  linear_combination hpair

/-- At exact resonance `spectralSum lam m = lam i`, unit `B`-normalization makes the modal coupling
coefficient equal to `1`. -/
theorem dotProduct_modalCoupling_eq_one_of_resonance {phi_i theta_i : Fin n → ℂ}
    {lam : Fin M_ssm → ℂ} {m : Fin M_ssm →₀ ℕ} {i : Fin M_ssm} (hres : spectralSum lam m = lam i)
    (hnorm : dotProduct (star (leftModalLift theta_i (lam i)))
      (firstOrderMatrixB M C *ᵥ rightModalLift phi_i (lam i)) = 1) :
    dotProduct (star theta_i) (((spectralSum lam m + lam i) • M + C) *ᵥ phi_i) = 1 := by
  rw [dotProduct_firstOrderMatrixB_modalLift] at hnorm
  rw [hres, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linear_combination hnorm

/-- Explicit resonant reduced-dynamics coefficient `R_m i` at exact internal resonance
`spectralSum lam m = lam i` under left-eigenvector annihilation and unit `B`-normalization. -/
theorem secondOrderAut_exactResonance_coeff {m : Fin M_ssm →₀ ℕ} {i : Fin M_ssm}
    {w_m : Fin n → ℂ} {R_m : Fin M_ssm → ℂ}
    (hhom : secondOrderAutOp M C K_mat lam m *ᵥ w_m =
      secondOrderAutMatrixD M C phi lam m *ᵥ R_m + secondOrderAutRHS M C f w dw R lam m)
    (hsupp : ∀ j, j ≠ i → R_m j = 0) (hres : spectralSum lam m = lam i)
    (htheta : vecMul (star (theta i)) (quadraticPencil M C K_mat (lam i)) = 0)
    (hnorm : dotProduct (star (leftModalLift (theta i) (lam i)))
      (firstOrderMatrixB M C *ᵥ rightModalLift (phi i) (lam i)) = 1) :
    R_m i = -dotProduct (star (theta i))
      (lam i • (M *ᵥ secondOrderAutV w R m) + secondOrderAutY M C f w dw R m) := by
  have hproj := secondOrderAut_normalForm_projection M C K_mat f w dw R phi theta lam hhom hsupp
    (dotProduct_leftEigenvec_secondOrderAutOp_eq_zero M C K_mat lam htheta hres w_m)
  rw [dotProduct_modalCoupling_eq_one_of_resonance M C hres hnorm, one_mul, hres] at hproj
  exact hproj

end

/-- For a complex-conjugate eigenvalue pair `(lam 0, star (lam 0))` on a 2D SSM and `1 ≤ l`,
the multi-index `(l, l - 1)` has `spectralSum` equal to `lam 0 + (2 * l - 2) * (lam 0).re`. -/
theorem spectralSum_conjugatePair_nearResonance {lam : Fin 2 → ℂ}
    (hconj : lam 1 = star (lam 0)) {l : ℕ} (hl : 1 ≤ l) :
    spectralSum lam (Finsupp.single 0 l + Finsupp.single 1 (l - 1)) =
      lam 0 + (2 * (l : ℂ) - 2) * ((lam 0).re : ℂ) := by
  have hre : lam 0 + star (lam 0) = 2 * ((lam 0).re : ℂ) := by
    simpa [Complex.star_def] using Complex.add_conj (lam 0)
  let m : Fin 2 →₀ ℕ := Finsupp.single 0 l + Finsupp.single 1 (l - 1)
  change spectralSum lam m = _
  rw [spectralSum_def, Fin.sum_univ_two, show m 0 = l by simp [m], show m 1 = l - 1 by simp [m],
    hconj, Nat.cast_sub hl]
  linear_combination ((l : ℂ) - 1) * hre

/-! ### 5. Internal-Force Sign Counterexample on a Hyperbolic Stable Oscillator -/

/-- On the 1-DOF real hyperbolic stable oscillator $\ddot{y} + 4\dot{y} + 3y + y^2 = 0$ with
eigenvalues $-1, -3 < 0$, master mode $\lambda_0 = -1$, $\phi_0 = [1]$, $f(y,\dot{y}) = [y_0^2]$,
and non-resonant $m = 2 e_0$ ($R_{2e_0} = 0$), `secondOrderAutY` yields $w_{2e_0} = [1]$
($\dot{w}_{2e_0} = [-2]$) satisfying `secondOrderAutBlockInvarianceAt`, whereas flipping $+\sum$
to $-\sum$ yields $w_{2e_0} = [-1]$, failing `secondOrderAutBlockInvarianceAt` for every
$\dot{w}_{2e_0}$. -/
theorem secondOrder_aut_force_sign_counterexample :
    let M : Matrix (Fin 1) (Fin 1) ℂ := 1; let C : Matrix (Fin 1) (Fin 1) ℂ := 4
    let K_mat : Matrix (Fin 1) (Fin 1) ℂ := 3; let lam : Fin 1 → ℂ := ![-1]
    let phi : Fin 1 → Fin 1 → ℂ := ![![1]]
    let f : Fin 1 → MvPowerSeries (Fin 1 ⊕ Fin 1) ℂ := fun _ ↦ MvPowerSeries.X (Sum.inl 0) ^ 2
    let R : Fin 1 → MvPowerSeries (Fin 1) ℂ := fun _ ↦ -MvPowerSeries.X 0
    let w : Fin 1 → MvPowerSeries (Fin 1) ℂ := fun _ ↦ MvPowerSeries.X 0 + MvPowerSeries.X 0 ^ 2
    let dw : Fin 1 → MvPowerSeries (Fin 1) ℂ :=
      fun _ ↦ -MvPowerSeries.X 0 - 2 * MvPowerSeries.X 0 ^ 2
    let m : Fin 1 →₀ ℕ := Finsupp.single 0 2
    let Y_paper : Fin 1 → ℂ :=
      (∑ j : Fin 1, ∑ uk ∈ (Finset.antidiagonal (m + Finsupp.single j 1)).filter
            (fun uk ↦ 1 < uk.1.degree ∧ uk.1.degree < m.degree),
          (((uk.1 : Fin 1 →₀ ℕ) j : ℂ) * coeff uk.2 (R j)) • (M *ᵥ fun i ↦ coeff uk.1 (dw i))) +
        C *ᵥ secondOrderAutV w R m -
        fun i ↦ ∑ᶠ ab : (Fin 1 ⊕ Fin 1) →₀ ℕ, coeff ab (f i) * vecCompCoeff (Sum.elim w dw) ab m
    let RHS_paper : Fin 1 → ℂ := -spectralSum lam m • (M *ᵥ secondOrderAutV w R m) - Y_paper
    IsUnit M.det ∧ M.map star = M ∧ C.map star = C ∧ K_mat.map star = K_mat ∧
      (lam 0).re < 0 ∧ (-3 : ℂ).re < 0 ∧ quadraticPencil M C K_mat (lam 0) *ᵥ phi 0 = 0 ∧
      quadraticPencil M C K_mat (-3) *ᵥ ![1] = 0 ∧ IsUnit (secondOrderAutOp M C K_mat lam m).det ∧
      (fun i ↦ coeff m (w i)) = ![1] ∧ (fun i ↦ coeff m (dw i)) = ![-2] ∧
      secondOrderAutOp M C K_mat lam m *ᵥ (fun i ↦ coeff m (w i)) =
        secondOrderAutMatrixD M C phi lam m *ᵥ (fun j ↦ coeff m (R j)) +
          secondOrderAutRHS M C f w dw R lam m ∧
      secondOrderAutBlockInvarianceAt M C K_mat f w dw R m ∧
      (∀ w_paper : Fin 1 → ℂ, secondOrderAutOp M C K_mat lam m *ᵥ w_paper =
          secondOrderAutMatrixD M C phi lam m *ᵥ (fun j ↦ coeff m (R j)) + RHS_paper ↔
            w_paper = ![-1]) ∧
      (∀ dw₂ : Fin 1 → ℂ, ¬ secondOrderAutBlockInvarianceAt M C K_mat f
          (fun _ ↦ MvPowerSeries.X 0 - MvPowerSeries.X 0 ^ 2)
          (fun i ↦ -MvPowerSeries.X 0 + MvPowerSeries.C (dw₂ i) * MvPowerSeries.X 0 ^ 2) R m) := by
  intro M C K_mat lam phi f R w dw m Y_paper RHS_paper
  have hM0 : M 0 0 = 1 := rfl; have hC0 : C 0 0 = 4 := rfl; have hK0 : K_mat 0 0 = 3 := rfl
  have hX2 : ∀ (σ : Type) [DecidableEq σ] (s : σ) (u : σ →₀ ℕ),
      coeff u ((MvPowerSeries.X s : MvPowerSeries σ ℂ) ^ 2) =
        if u = Finsupp.single s 2 then 1 else 0 := fun σ _ s u ↦ by
    rw [sq, MvPowerSeries.X, monomial_mul_monomial, mul_one, ← Finsupp.single_add, coeff_monomial]
  have hm_ne1 : m ≠ Finsupp.single 0 1 := fun h ↦ by
    have := congr_arg (fun u : Fin 1 →₀ ℕ ↦ u 0) h; simp [m] at this
  let q (a b : ℂ) : MvPowerSeries (Fin 1) ℂ :=
    MvPowerSeries.C a * MvPowerSeries.X 0 + MvPowerSeries.C b * MvPowerSeries.X 0 ^ 2
  have hq0 : ∀ a b, constantCoeff (q a b) = 0 := fun a b ↦ by simp [q, map_pow]
  have hq1 : ∀ a b, coeff (Finsupp.single 0 1) (q a b) = a := fun a b ↦ by
    rw [show q a b = _ from rfl, map_add, coeff_C_mul, coeff_C_mul, coeff_X, hX2]; simp
  have hqm : ∀ a b, coeff m (q a b) = b := fun a b ↦ by
    rw [show q a b = _ from rfl, map_add, coeff_C_mul, coeff_C_mul, coeff_X, hX2]; simp [m, hm_ne1]
  have hq_lt : ∀ a b (u : Fin 1 →₀ ℕ), u.degree < m.degree →
      coeff u (q a b) = coeff u (MvPowerSeries.C a * MvPowerSeries.X 0) := fun a b u hu ↦ by
    have hu0 : coeff u ((MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2) = 0 := by
      rw [hX2, ite_eq_right_iff]; intro heq; simp [heq, m] at hu
    simp [q, hu0]
  let wb (b : ℂ) : Fin 1 → MvPowerSeries (Fin 1) ℂ := fun _ ↦ q 1 b
  let dwb (b : ℂ) : Fin 1 → MvPowerSeries (Fin 1) ℂ := fun _ ↦ q (-1) b
  have hw_eq : w = wb 1 := by ext i; simp [w, wb, q]
  have hdw_eq : dw = dwb (-2) := by ext i; simp [dw, dwb, q, map_ofNat]; ring
  have hWb0 : ∀ b₁ b₂ i, constantCoeff (wb b₁ i) = 0 ∧ constantCoeff (dwb b₂ i) = 0 :=
    fun _ _ _ ↦ ⟨hq0 _ _, hq0 _ _⟩
  have hR0 : ∀ j, constantCoeff (R j) = 0 := fun _ ↦ by simp [R]
  have hwb1 : ∀ b j, (fun i ↦ coeff (Finsupp.single j 1) (wb b i)) = phi j := fun b j ↦ by
    ext i; rw [Subsingleton.elim j 0, Subsingleton.elim i 0]; simp [wb, hq1, phi]
  have hdwb1 : ∀ b j, (fun i ↦ coeff (Finsupp.single j 1) (dwb b i)) = lam j • phi j := fun b j ↦ by
    ext i; rw [Subsingleton.elim j 0, Subsingleton.elim i 0]; simp [dwb, hq1, lam, phi]
  have hR1 : ∀ j i, coeff (Finsupp.single i 1) (R j) = if j = i then lam j else 0 := fun j i ↦ by
    rw [Subsingleton.elim j 0, Subsingleton.elim i 0]; simp [R, lam, coeff_X]
  have hwbm : ∀ b, (fun i ↦ coeff m (wb b i)) = ![b] := fun b ↦ by
    ext i; rw [Subsingleton.elim i 0]; simp [wb, hqm]
  have hRm : (fun j ↦ coeff m (R j)) = 0 := by
    ext j; rw [Subsingleton.elim j 0]; simp [R, coeff_X, hm_ne1]
  have hwm : (fun i ↦ coeff m (w i)) = ![1] := hw_eq ▸ hwbm 1
  have hdwm : (fun i ↦ coeff m (dw i)) = ![-2] := by
    rw [hdw_eq]; ext i; rw [Subsingleton.elim i 0]; simp [dwb, hqm]
  have hspec : spectralSum lam m = -2 := by simp [spectralSum_def, m, lam]
  have hL : secondOrderAutOp M C K_mat lam m = -1 := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, secondOrderAutOp_eq_quadraticPencil,
      quadraticPencil_apply, hspec, hM0, hC0, hK0, Matrix.neg_apply, one_apply_eq]; norm_num
  have hV : secondOrderAutV w R m = 0 := by
    ext i; rw [secondOrderAutV_apply]; refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero ?_
    intro uk huk; rw [Finset.mem_filter] at huk; simp only [m, Finsupp.degree_single] at huk; omega
  have hUdw : (∑ j : Fin 1, ∑ uk ∈ (Finset.antidiagonal (m + Finsupp.single j 1)).filter
        (fun uk ↦ 1 < uk.1.degree ∧ uk.1.degree < m.degree),
      (((uk.1 : Fin 1 →₀ ℕ) j : ℂ) * coeff uk.2 (R j)) • (M *ᵥ fun i ↦ coeff uk.1 (dw i))) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun uk huk ↦ by
      rw [Finset.mem_filter] at huk; simp only [m, Finsupp.degree_single] at huk; omega
  have hf_deg : ∀ i (ab : (Fin 1 ⊕ Fin 1) →₀ ℕ), ab.degree ≤ 1 → coeff ab (f i) = 0 :=
    fun i ab hab ↦ by
      rw [show f i = MvPowerSeries.X (Sum.inl 0) ^ 2 from rfl, hX2, ite_eq_right_iff]
      intro heq; rw [heq, Finsupp.degree_single] at hab; omega
  have hf_sum : (fun i ↦ ∑ᶠ ab : (Fin 1 ⊕ Fin 1) →₀ ℕ,
      coeff ab (f i) * vecCompCoeff (Sum.elim w dw) ab m) = ![1] := by
    have hW₀ := constantCoeff_sumElim_zero (hWb0 0 0)
    have ha := hasSubst_of_constantCoeff_zero hW₀
    ext i; rw [Subsingleton.elim i 0]
    have hcongr : (∑ᶠ ab, coeff ab (f 0) * vecCompCoeff (Sum.elim w dw) ab m) =
        ∑ᶠ ab, coeff ab (f 0) * vecCompCoeff (Sum.elim (wb 0) (dwb 0)) ab m :=
      finsum_congr fun ab ↦ by
        by_cases hab : ab.degree ≤ 1
        · simp [hf_deg 0 ab hab]
        · rw [vecCompCoeff_congr_lt (constantCoeff_sumElim_zero (hw_eq ▸ hdw_eq ▸ hWb0 1 (-2))) hW₀
            (by omega)]
          rintro (l | l) u hu <;> [rw [hw_eq]; rw [hdw_eq]] <;>
            simp only [wb, dwb, Sum.elim_inl, Sum.elim_inr, hq_lt _ _ u hu]
    rw [hcongr, ← coeff_subst_eq_finsum_vecCompCoeff hW₀,
      show f 0 = MvPowerSeries.X (Sum.inl 0) ^ 2 from rfl, subst_pow ha, subst_X ha,
      show Sum.elim (wb 0) (dwb 0) (Sum.inl 0) = MvPowerSeries.X 0 by simp [wb, q], hX2]; simp [m]
  have hRHS : secondOrderAutRHS M C f w dw R lam m = ![-1] := by
    rw [secondOrderAutRHS_def, secondOrderAutY_def, hV, hUdw, hf_sum]
    ext i; rw [Subsingleton.elim i 0]; simp
  have hRHS_paper : RHS_paper = ![1] := by
    dsimp only [RHS_paper, Y_paper]; rw [hV, hUdw, hf_sum]; ext i; rw [Subsingleton.elim i 0]; simp
  have hhom : secondOrderAutOp M C K_mat lam m *ᵥ (fun i ↦ coeff m (w i)) =
      secondOrderAutMatrixD M C phi lam m *ᵥ (fun j ↦ coeff m (R j)) +
        secondOrderAutRHS M C f w dw R lam m := by
    rw [hL, hwm, hRm, hRHS, neg_mulVec, one_mulVec, mulVec_zero, zero_add]
    ext i; rw [Subsingleton.elim i 0]; simp
  have hinv : secondOrderAutBlockInvarianceAt M C K_mat f w dw R m :=
    (secondOrderAutBlockInvarianceAt_iff C K_mat f w dw R phi lam (by simp [M])
      (hw_eq ▸ hdw_eq ▸ hWb0 1 (-2)) hR0 (hw_eq ▸ hwb1 1) (hdw_eq ▸ hdwb1 (-2)) hR1
      (by simp [m])).mpr ⟨hhom, by
        rw [hdwm, hspec, hwm, Fin.sum_univ_one, congr_fun hRm 0, Pi.zero_apply, zero_smul,
          add_zero, hV, add_zero]; ext i; rw [Subsingleton.elim i 0]; norm_num⟩
  have hpaper_sol : ∀ w_paper : Fin 1 → ℂ,
      secondOrderAutOp M C K_mat lam m *ᵥ w_paper =
        secondOrderAutMatrixD M C phi lam m *ᵥ (fun j ↦ coeff m (R j)) + RHS_paper ↔
          w_paper = ![-1] := fun w_paper ↦ by
    rw [hL, hRm, hRHS_paper, neg_mulVec, one_mulVec, mulVec_zero, zero_add]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ext i; rw [Subsingleton.elim i 0]; norm_num⟩
    ext i; rw [Subsingleton.elim i 0]; have hi := congr_fun h 0
    simp only [Pi.neg_apply, cons_val_zero] at hi ⊢; linear_combination -hi
  have hbad : ∀ dw₂ : Fin 1 → ℂ, ¬ secondOrderAutBlockInvarianceAt M C K_mat f
      (fun _ ↦ MvPowerSeries.X 0 - MvPowerSeries.X 0 ^ 2)
      (fun i ↦ -MvPowerSeries.X 0 + MvPowerSeries.C (dw₂ i) * MvPowerSeries.X 0 ^ 2) R m := by
    intro dw₂ hbad_inv
    rw [show (fun _ : Fin 1 ↦ MvPowerSeries.X 0 - MvPowerSeries.X 0 ^ 2) = wb (-1) by
        ext i; simp [wb, q]; ring,
      show (fun i : Fin 1 ↦ -MvPowerSeries.X 0 + MvPowerSeries.C (dw₂ i) * MvPowerSeries.X 0 ^ 2) =
        dwb (dw₂ 0) by ext i; rw [Subsingleton.elim i 0]; simp [dwb, q]] at hbad_inv
    have hRHS' : secondOrderAutRHS M C f (wb (-1)) (dwb (dw₂ 0)) R lam m = ![-1] := by
      rw [← hRHS]; exact secondOrderAutRHS_congr_lt M C lam (hWb0 _ _)
        (hw_eq ▸ hdw_eq ▸ hWb0 1 (-2)) hf_deg
        (fun i u hu ↦ by rw [hw_eq]; simp only [wb, hq_lt _ _ u hu])
        (fun i u hu ↦ by rw [hdw_eq]; simp only [dwb, hq_lt _ _ u hu]) (fun _ _ _ ↦ rfl)
    have hhom' := ((secondOrderAutBlockInvarianceAt_iff C K_mat f _ _ R phi lam (by simp [M])
      (hWb0 _ _) hR0 (hwb1 _) (hdwb1 _) hR1 (by simp [m])).mp hbad_inv).1
    rw [hL, hwbm (-1), hRm, hRHS'] at hhom'
    have h0 := congr_fun hhom' 0
    simp only [neg_mulVec, one_mulVec, mulVec_zero, zero_add, Pi.neg_apply, cons_val_zero] at h0
    norm_num at h0
  have hreal : ∀ A : Matrix (Fin 1) (Fin 1) ℂ, star (A 0 0) = A 0 0 → A.map star = A :=
    fun A h ↦ by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, map_apply, h]
  have hpencil : ∀ μ : ℂ, 3 + 4 * μ + μ ^ 2 = 0 → quadraticPencil M C K_mat μ *ᵥ ![1] = 0 :=
    fun μ hμ ↦ by
      ext i; rw [Subsingleton.elim i 0, mulVec, dotProduct, Fin.sum_univ_one, quadraticPencil_apply,
        hM0, hC0, hK0, cons_val_zero, mul_one, Pi.zero_apply]; linear_combination hμ
  exact ⟨by simp [M], hreal M (by rw [hM0]; simp), hreal C (by rw [hC0]; norm_num [map_ofNat]),
    hreal K_mat (by rw [hK0]; norm_num [map_ofNat]), by norm_num [lam], by norm_num,
    by simpa [lam, phi] using hpencil (-1) (by norm_num), hpencil (-3) (by norm_num),
    by rw [hL]; simp, hwm, hdwm, hhom, hinv, hpaper_sol, hbad⟩

end Papers.arxiv_2307_10240
