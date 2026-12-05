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
public import Papers.arxiv_2307_10240.SecondOrderAutonomous

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Second-Order Non-Autonomous Spectral Submanifold Equations

Section IV.C and Appendix A.2 (non-autonomous part) of Thomas Thurnher, George Haller, and Shobhit
Jain, *Nonautonomous Spectral Submanifolds for Model Reduction of Nonlinear Mechanical Systems
under Parametric Resonance* (`arXiv:2307.10240v1`), under standard Lean axioms.

## Main declarations and source correspondence

* `\label{eq:expandNonAutSSM}`–`\label{app_eq:2ndOrderSytemNonAutinvEq}`:
  `secondOrderExcitationLift`, `secondOrderNonautBlockInvarianceAt`,
  `secondOrderNonautBlockInvarianceAt_iff_block`.
* `\label{Lem:HomNonaut}`, `\label{app_eq:HomolEq_nonaut_2ndorder}`:
  `secondOrderNonautOp`, `secondOrderNonautMatrixD`, `secondOrderNonautV`, `secondOrderNonautY`,
  `secondOrderNonautRHS`, `secondOrderNonautV_congr_lt`, `secondOrderNonautY_congr_lt`,
  `secondOrderNonautRHS_congr_lt`, `secondOrderNonautBlockInvarianceAt_iff`,
  `secondOrderNonautBlockInvarianceAt_zero_iff`, `secondOrder_nonaut_force_sign_counterexample`.
* `\label{Lem:HomNonautVel}`, `\label{eq:vel_exp}`: `nonaut_vel_dirDeriv_eq_antidiagonal`,
  `nonaut_vel_dirDeriv_eq_relation`, `coeff_nonaut_vel_eq`,
  `hasDerivAt_eps_timeDeriv_displacement`, `vel_exp_missing_phase_term_counterexample`.
* `\label{eq:ResCond_nonaut}`, `\label{eq:normal_form_nonauto}`:
  `dotProduct_leftEigenvec_secondOrderNonautOp_eq_zero`, `secondOrderNonaut_normalForm_projection`,
  `dotProduct_nonautModalCoupling_eq_one_of_resonance`, `secondOrderNonaut_exactResonance_coeff`,
  `shiftedSpectralSum_externalResonance`, `shiftedSpectralSum_principalParametricResonance`.

## Formalization Notes

* In `arXiv:2307.10240v1` (`\label{app_eq:2ndOrderSytemNonAutinvEq}`, line 1482), lifting
  $\bm{F}(\bm{z}) = (-\bm{f}, \bm{0})$ contributes $+\sum_{\bm{n}}
  \bm{f}_{\bm{n}} \sum_{j=1}^{2n} n_j \sum_{\bm{u}+\bm{h}=\bm{m}} H_{\bm{n}-\bm{e}_j,\bm{h}}
  X^j_{\bm{u},\bm{\kappa}}$ in $\bm{Y}_{\bm{m},\bm{\kappa}}$, while $\bm{G} = (\bm{g}, \bm{0})$
  keeps $-\sum_{\bm{n}} \bm{g}_{\bm{n},\bm{\kappa}}
  H_{\bm{n},\bm{m}}$ (`secondOrderNonautY`, `secondOrder_nonaut_force_sign_counterexample`).
* In `arXiv:2307.10240v1` (`\label{eq:vel_exp}`, line 1551), restricting
  $D\bm{w}(\bm{p})\cdot\bm{S} + D_{\bm{p}}\bm{x}\cdot\bm{R} +
  D_{\bm{\phi}}\bm{x}\cdot\bm{\Omega}$ to $(\bm{m},\bm{\kappa})$ retains
  $+ i\langle\bm{\Omega},\bm{\kappa}\rangle \bm{x}_{\bm{m},\bm{\kappa}}$, matching
  `\label{app_eq:Hom_eq_nonaut_withvelocity}` (`coeff_nonaut_vel_eq`,
  `vel_exp_missing_phase_term_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2307_10240

open scoped BigOperators
open Matrix MvPowerSeries

private lemma mulVec_eq_of_isUnit_det {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin n) (Fin n) R} (hM : IsUnit M.det) {u v : Fin n → R} (h : M *ᵥ u = M *ᵥ v) :
    u = v := by
  rw [← one_mulVec u, ← nonsing_inv_mul M hM, ← mulVec_mulVec, h, mulVec_mulVec,
    nonsing_inv_mul M hM, one_mulVec]
private lemma sum_fun_eq_iff {α β γ : Type*} {u v : α ⊕ β → γ} :
    u = v ↔ u ∘ Sum.inl = v ∘ Sum.inl ∧ u ∘ Sum.inr = v ∘ Sum.inr :=
  ⟨fun h ↦ ⟨congr_arg (· ∘ Sum.inl) h, congr_arg (· ∘ Sum.inr) h⟩,
    fun ⟨h₁, h₂⟩ ↦ by ext (i | j) <;> [exact congr_fun h₁ i; exact congr_fun h₂ j]⟩
private lemma degree_sub_single_one {ι : Type*} {ab : ι →₀ ℕ} {idx : ι} (h0 : ab idx ≠ 0) :
    (ab - Finsupp.single idx 1).degree + 1 = ab.degree := by
  classical
  have hle : Finsupp.single idx 1 ≤ ab := fun k ↦ by
    by_cases hk : k = idx <;> [subst hk; skip] <;> simp_all [Nat.one_le_iff_ne_zero]
  simpa [map_add] using congr_arg Finsupp.degree (tsub_add_cancel_of_le hle)

/-! ### 1. Second-Order Non-Autonomous Phase-Space Invariance -/

section NonautSetup
variable {n M_ssm K : ℕ} (M C K_mat : Matrix (Fin n) (Fin n) ℂ)
  (f g_k : Fin n → MvPowerSeries (Fin n ⊕ Fin n) ℂ)
  (w dw : Fin n → MvPowerSeries (Fin M_ssm) ℂ) (R : Fin M_ssm → MvPowerSeries (Fin M_ssm) ℂ)
  (x_k dx_k : Fin n → MvPowerSeries (Fin M_ssm) ℂ) (S_k : Fin M_ssm → MvPowerSeries (Fin M_ssm) ℂ)
  (phi theta : Fin M_ssm → Fin n → ℂ) (lam : Fin M_ssm → ℂ)
  (Omega : Fin K → ℝ) (m : Fin M_ssm →₀ ℕ) (kappa : Fin K → ℤ)

/-- Phase-space power series lift `Sum.elim g_k 0` of a harmonic mechanical excitation `g_k`. -/
noncomputable def secondOrderExcitationLift : Fin n ⊕ Fin n → MvPowerSeries (Fin n ⊕ Fin n) ℂ :=
  Sum.elim g_k 0
theorem secondOrderExcitationLift_def : secondOrderExcitationLift g_k = Sum.elim g_k 0 := rfl
@[simp] theorem secondOrderExcitationLift_inl (i : Fin n) :
    secondOrderExcitationLift g_k (.inl i) = g_k i := rfl
@[simp] theorem secondOrderExcitationLift_inr (i : Fin n) :
    secondOrderExcitationLift g_k (.inr i) = 0 := rfl

/-- Multi-index `m` and harmonic `kappa` Fourier-Taylor equation of `B (DW · S + ∂_p X · R +
∂_φ X · Ω) = A X + DF(W) X + G(W, φ)` on phase space. -/
def secondOrderNonautBlockInvarianceAt : Prop :=
  firstOrderMatrixB M C *ᵥ (fun idx ↦ coeff m (formalDirDeriv (Sum.elim w dw) S_k idx) +
      coeff m (formalDirDeriv (Sum.elim x_k dx_k) R idx) +
      (Complex.I * ∑ r : Fin K, (Omega r : ℂ) * (kappa r : ℂ)) * coeff m (Sum.elim x_k dx_k idx)) =
    firstOrderMatrixA M K_mat *ᵥ (fun idx ↦ coeff m (Sum.elim x_k dx_k idx)) +
      (fun idx ↦ coeff m (∑ idx' : Fin n ⊕ Fin n,
        MvPowerSeries.subst (Sum.elim w dw) (pderiv idx' (secondOrderForceLift f idx)) *
          Sum.elim x_k dx_k idx')) +
      fun idx ↦ coeff m (MvPowerSeries.subst (Sum.elim w dw) (secondOrderExcitationLift g_k idx))
theorem secondOrderNonautBlockInvarianceAt_def :
    secondOrderNonautBlockInvarianceAt M C K_mat f g_k w dw R x_k dx_k S_k Omega m kappa ↔
      firstOrderMatrixB M C *ᵥ (fun idx ↦ coeff m (formalDirDeriv (Sum.elim w dw) S_k idx) +
          coeff m (formalDirDeriv (Sum.elim x_k dx_k) R idx) +
          (Complex.I * ∑ r : Fin K, (Omega r : ℂ) * (kappa r : ℂ)) *
            coeff m (Sum.elim x_k dx_k idx)) =
        firstOrderMatrixA M K_mat *ᵥ (fun idx ↦ coeff m (Sum.elim x_k dx_k idx)) +
          (fun idx ↦ coeff m (∑ idx' : Fin n ⊕ Fin n,
            MvPowerSeries.subst (Sum.elim w dw) (pderiv idx' (secondOrderForceLift f idx)) *
              Sum.elim x_k dx_k idx')) +
          fun idx ↦ coeff m
            (MvPowerSeries.subst (Sum.elim w dw) (secondOrderExcitationLift g_k idx)) := Iff.rfl

private lemma formalDirDeriv_sumElim_inl {u du : Fin n → MvPowerSeries (Fin M_ssm) ℂ}
    {F_red : Fin M_ssm → MvPowerSeries (Fin M_ssm) ℂ} (i : Fin n) :
    formalDirDeriv (Sum.elim u du) F_red (.inl i) = formalDirDeriv u F_red i := by
  rw [formalDirDeriv_def, formalDirDeriv_def]; rfl
private lemma formalDirDeriv_sumElim_inr {u du : Fin n → MvPowerSeries (Fin M_ssm) ℂ}
    {F_red : Fin M_ssm → MvPowerSeries (Fin M_ssm) ℂ} (i : Fin n) :
    formalDirDeriv (Sum.elim u du) F_red (.inr i) = formalDirDeriv du F_red i := by
  rw [formalDirDeriv_def, formalDirDeriv_def]; rfl
private lemma constantCoeff_sumElim_zero {w dw : Fin n → MvPowerSeries (Fin M_ssm) ℂ}
    (hW0 : ∀ i, constantCoeff (w i) = 0 ∧ constantCoeff (dw i) = 0) :
    ∀ idx : Fin n ⊕ Fin n, constantCoeff (Sum.elim w dw idx) = 0 := by
  rintro (i | i) <;> simp [(hW0 i).1, (hW0 i).2]
private lemma coeff_subst_secondOrderExcitationLift_inl {w dw : Fin n → MvPowerSeries (Fin M_ssm) ℂ}
    (hW0 : ∀ i, constantCoeff (w i) = 0 ∧ constantCoeff (dw i) = 0) (i : Fin n) :
    coeff m (MvPowerSeries.subst (Sum.elim w dw) (secondOrderExcitationLift g_k (.inl i))) =
      ∑ᶠ ab : (Fin n ⊕ Fin n) →₀ ℕ, coeff ab (g_k i) * vecCompCoeff (Sum.elim w dw) ab m := by
  rw [secondOrderExcitationLift_inl,
    coeff_subst_eq_finsum_vecCompCoeff (constantCoeff_sumElim_zero hW0)]
private lemma coeff_subst_secondOrderExcitationLift_inr (i : Fin n) :
    coeff m (MvPowerSeries.subst (Sum.elim w dw) (secondOrderExcitationLift g_k (.inr i))) = 0 := by
  rw [secondOrderExcitationLift_inr, ← map_zero MvPowerSeries.C, subst_C, map_zero, map_zero]
private lemma coeff_df_mul_secondOrderForceLift_inr (i : Fin n) :
    coeff m (∑ idx' : Fin n ⊕ Fin n, MvPowerSeries.subst (Sum.elim w dw)
      (pderiv idx' (secondOrderForceLift f (.inr i))) * Sum.elim x_k dx_k idx') = 0 := by
  rw [map_sum]; refine Finset.sum_eq_zero fun idx' _ ↦ ?_
  rw [secondOrderForceLift_inr, map_zero, ← map_zero MvPowerSeries.C, subst_C, map_zero, zero_mul,
    map_zero]
private noncomputable def phaseDegFinset (D : ℕ) : Finset ((Fin n ⊕ Fin n) →₀ ℕ) :=
  (((Set.finite_Iic D).biUnion fun d (_ : d ≤ D) ↦
    (Finsupp.finite_of_degree_eq d : {ab : (Fin n ⊕ Fin n) →₀ ℕ | ab.degree = d}.Finite)).subset
      (t := {ab | ab.degree ≤ D}) fun _ hab ↦ Set.mem_biUnion hab rfl).toFinset
private lemma mem_phaseDegFinset {D : ℕ} {ab : (Fin n ⊕ Fin n) →₀ ℕ} :
    ab ∈ phaseDegFinset (n := n) D ↔ ab.degree ≤ D := by simp [phaseDegFinset]
private lemma coeff_subst_pderiv_eq_sum {w dw : Fin n → MvPowerSeries (Fin M_ssm) ℂ}
    (hW0 : ∀ l, constantCoeff (w l) = 0 ∧ constantCoeff (dw l) = 0)
    (P : MvPowerSeries (Fin n ⊕ Fin n) ℂ) (idx' : Fin n ⊕ Fin n) (D : ℕ) {h : Fin M_ssm →₀ ℕ}
    (hh : h.degree ≤ D) : coeff h (MvPowerSeries.subst (Sum.elim w dw) (pderiv idx' P)) =
      ∑ ab ∈ phaseDegFinset (n := n) (D + 1), coeff ab P * (ab idx' : ℂ) *
        vecCompCoeff (Sum.elim w dw) (ab - Finsupp.single idx' 1) h := by
  have hW := constantCoeff_sumElim_zero hW0
  rw [coeff_subst_eq_finsum_vecCompCoeff hW, finsum_eq_sum_of_support_subset _
    (s := phaseDegFinset D) fun d hd ↦ by
      rw [Function.mem_support] at hd; rw [Finset.mem_coe, mem_phaseDegFinset]; by_contra! hgt
      exact hd (by rw [vecCompCoeff_eq_zero_of_degree_lt hW (hh.trans_lt hgt), mul_zero])]
  have hbij : (∑ d ∈ phaseDegFinset D, coeff d (pderiv idx' P) * vecCompCoeff (Sum.elim w dw) d h) =
      ∑ ab ∈ (phaseDegFinset (D + 1)).filter (fun ab ↦ ab idx' ≠ 0), coeff ab P * (ab idx' : ℂ) *
        vecCompCoeff (Sum.elim w dw) (ab - Finsupp.single idx' 1) h := by
    refine Finset.sum_nbij' (· + Finsupp.single idx' 1) (· - Finsupp.single idx' 1)
      ?_ ?_ (fun d _ ↦ by ext k; simp) ?_ (fun d _ ↦ by rw [coeff_pderiv]; simp)
    · intro d hd; rw [Finset.mem_filter, mem_phaseDegFinset]; rw [mem_phaseDegFinset] at hd
      exact ⟨by simp only [map_add, Finsupp.degree_single]; omega, by simp⟩
    · intro ab hab; rw [Finset.mem_filter, mem_phaseDegFinset] at hab
      have := degree_sub_single_one hab.2; rw [mem_phaseDegFinset]; omega
    · intro ab hab; rw [Finset.mem_filter] at hab; refine tsub_add_cancel_of_le fun k ↦ ?_
      by_cases hk : k = idx' <;> [subst hk; skip] <;> simp_all [Nat.one_le_iff_ne_zero]
  rw [hbij]; refine Finset.sum_subset (Finset.filter_subset _ _) fun ab hab hnot ↦ ?_
  rw [Finset.mem_filter, not_and, not_not] at hnot; simp [hnot hab]
private lemma coeff_df_mul_secondOrderForceLift_inl {w dw : Fin n → MvPowerSeries (Fin M_ssm) ℂ}
    (hW0 : ∀ l, constantCoeff (w l) = 0 ∧ constantCoeff (dw l) = 0) (i : Fin n) :
    coeff m (∑ idx' : Fin n ⊕ Fin n, MvPowerSeries.subst (Sum.elim w dw)
      (pderiv idx' (secondOrderForceLift f (.inl i))) * Sum.elim x_k dx_k idx') =
        -∑ᶠ ab : (Fin n ⊕ Fin n) →₀ ℕ, coeff ab (f i) * ∑ idx' : Fin n ⊕ Fin n, (ab idx' : ℂ) *
          ∑ uh ∈ Finset.antidiagonal m, vecCompCoeff (Sum.elim w dw) (ab - Finsupp.single idx' 1)
            uh.2 * coeff uh.1 (Sum.elim x_k dx_k idx') := by
  have hW := constantCoeff_sumElim_zero hW0; have ha := hasSubst_of_constantCoeff_zero hW
  rw [Finset.sum_congr rfl fun idx' _ ↦ by rw [secondOrderForceLift_inl, map_neg,
      ← substAlgHom_apply ha, map_neg, substAlgHom_apply ha, neg_mul],
    Finset.sum_neg_distrib, map_neg, neg_inj, map_sum]
  have hterm : ∀ idx' : Fin n ⊕ Fin n, coeff m (MvPowerSeries.subst (Sum.elim w dw)
      (pderiv idx' (f i)) * Sum.elim x_k dx_k idx') = ∑ ab ∈ phaseDegFinset (m.degree + 1),
        coeff ab (f i) * ((ab idx' : ℂ) * ∑ uh ∈ Finset.antidiagonal m,
          vecCompCoeff (Sum.elim w dw) (ab - Finsupp.single idx' 1) uh.2 *
            coeff uh.1 (Sum.elim x_k dx_k idx')) := fun idx' ↦ by
    have hsum : ∑ uh ∈ Finset.antidiagonal m, coeff uh.1 (Sum.elim x_k dx_k idx') *
          coeff uh.2 (MvPowerSeries.subst (Sum.elim w dw) (pderiv idx' (f i))) =
        ∑ uh ∈ Finset.antidiagonal m, ∑ ab ∈ phaseDegFinset (m.degree + 1), coeff ab (f i) *
          ((ab idx' : ℂ) * (vecCompCoeff (Sum.elim w dw) (ab - Finsupp.single idx' 1) uh.2 *
            coeff uh.1 (Sum.elim x_k dx_k idx'))) := Finset.sum_congr rfl fun uh huh ↦ by
      have h := congr_arg Finsupp.degree (Finset.mem_antidiagonal.mp huh); simp [map_add] at h
      rw [coeff_subst_pderiv_eq_sum hW0 (f i) idx' m.degree (by omega), Finset.mul_sum]
      exact Finset.sum_congr rfl fun ab _ ↦ by ring
    rw [mul_comm, coeff_mul, hsum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun ab _ ↦ by simp only [← Finset.mul_sum]
  simp_rw [hterm]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  refine (finsum_eq_sum_of_support_subset _
    (s := phaseDegFinset (m.degree + 1)) fun ab hab ↦ ?_).symm
  rw [Function.mem_support] at hab; rw [Finset.mem_coe, mem_phaseDegFinset]; by_contra! hgt
  refine hab (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun idx' _ ↦ ?_))
  by_cases h0 : ab idx' = 0; · simp [h0]
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun uh huh ↦ ?_)
    have := degree_sub_single_one h0
    have huh_deg := congr_arg Finsupp.degree (Finset.mem_antidiagonal.mp huh)
    simp only [map_add] at huh_deg; rw [vecCompCoeff_eq_zero_of_degree_lt hW (by omega), zero_mul]

/-! ### 2. Non-Autonomous Homological Operators and Displacement Reduction -/

/-- Non-autonomous second-order homological operator `L_{m, kappa}`. -/
def secondOrderNonautOp : Matrix (Fin n) (Fin n) ℂ :=
  K_mat + shiftedSpectralSum lam Omega m kappa • C + (shiftedSpectralSum lam Omega m kappa) ^ 2 • M
theorem secondOrderNonautOp_def : secondOrderNonautOp M C K_mat lam Omega m kappa =
    K_mat + shiftedSpectralSum lam Omega m kappa • C +
      (shiftedSpectralSum lam Omega m kappa) ^ 2 • M := rfl
@[simp] theorem secondOrderNonautOp_eq_quadraticPencil :
    secondOrderNonautOp M C K_mat lam Omega m kappa =
      quadraticPencil M C K_mat (shiftedSpectralSum lam Omega m kappa) := by
  ext i j; simp [secondOrderNonautOp]; ring

/-- Non-autonomous modal coupling matrix `D_{m, kappa}`. -/
def secondOrderNonautMatrixD : Matrix (Fin n) (Fin M_ssm) ℂ :=
  Matrix.of fun i j ↦ -(((C + (lam j + shiftedSpectralSum lam Omega m kappa) • M) *ᵥ phi j) i)
theorem secondOrderNonautMatrixD_def : secondOrderNonautMatrixD M C phi lam Omega m kappa =
    Matrix.of fun i j ↦
      -(((C + (lam j + shiftedSpectralSum lam Omega m kappa) • M) *ᵥ phi j) i) := rfl
@[simp] theorem secondOrderNonautMatrixD_apply (i : Fin n) (j : Fin M_ssm) :
    secondOrderNonautMatrixD M C phi lam Omega m kappa i j =
      -(((C + (lam j + shiftedSpectralSum lam Omega m kappa) • M) *ᵥ phi j) i) := rfl
/-- Action of `secondOrderNonautMatrixD` on a non-autonomous reduced-dynamics vector `s`. -/
theorem secondOrderNonautMatrixD_mulVec (s : Fin M_ssm → ℂ) :
    secondOrderNonautMatrixD M C phi lam Omega m kappa *ᵥ s = -∑ j : Fin M_ssm,
      s j • ((C + (lam j + shiftedSpectralSum lam Omega m kappa) • M) *ᵥ phi j) := by
  ext i; change (∑ j, secondOrderNonautMatrixD M C phi lam Omega m kappa i j * s j) = _
  simp only [secondOrderNonautMatrixD_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Strict lower-order non-autonomous displacement convolution vector `V_{m, kappa}`. -/
noncomputable def secondOrderNonautV : Fin n → ℂ :=
  ∑ j : Fin M_ssm, ∑ uk ∈ (Finset.antidiagonal (m + Finsupp.single j 1)).filter
      (·.2.degree < m.degree),
    ((((uk.1 : Fin M_ssm →₀ ℕ) j : ℂ) * coeff uk.2 (S_k j)) • (fun i ↦ coeff uk.1 (w i)) +
      ((uk.2 j : ℂ) * coeff uk.1 (R j)) • (fun i ↦ coeff uk.2 (x_k i)))
theorem secondOrderNonautV_def : secondOrderNonautV w R x_k S_k m =
    ∑ j : Fin M_ssm, ∑ uk ∈ (Finset.antidiagonal (m + Finsupp.single j 1)).filter
        (·.2.degree < m.degree),
      ((((uk.1 : Fin M_ssm →₀ ℕ) j : ℂ) * coeff uk.2 (S_k j)) • (fun i ↦ coeff uk.1 (w i)) +
        ((uk.2 j : ℂ) * coeff uk.1 (R j)) • (fun i ↦ coeff uk.2 (x_k i))) := rfl
@[simp] theorem secondOrderNonautV_apply (i : Fin n) : secondOrderNonautV w R x_k S_k m i =
    ∑ j : Fin M_ssm, ∑ uk ∈ (Finset.antidiagonal (m + Finsupp.single j 1)).filter
        (·.2.degree < m.degree),
      (((uk.1 : Fin M_ssm →₀ ℕ) j : ℂ) * coeff uk.2 (S_k j) * coeff uk.1 (w i) +
        (uk.2 j : ℂ) * coeff uk.1 (R j) * coeff uk.2 (x_k i)) := by simp [secondOrderNonautV]
@[simp] theorem secondOrderNonautV_zero : secondOrderNonautV w R x_k S_k 0 = 0 := by
  ext i; simp [secondOrderNonautV_apply]

/-- Lower-order velocity, damping, internal-force, and excitation vector `Y_{m, kappa}`. -/
noncomputable def secondOrderNonautY : Fin n → ℂ :=
  M *ᵥ secondOrderNonautV dw R dx_k S_k m + C *ᵥ secondOrderNonautV w R x_k S_k m +
    (fun i ↦ ∑ᶠ ab, coeff ab (f i) * ∑ idx, (ab idx : ℂ) * ∑ uh ∈ Finset.antidiagonal m,
      vecCompCoeff (Sum.elim w dw) (ab - Finsupp.single idx 1) uh.2 *
        coeff uh.1 (Sum.elim x_k dx_k idx)) -
    fun i ↦ ∑ᶠ ab, coeff ab (g_k i) * vecCompCoeff (Sum.elim w dw) ab m
theorem secondOrderNonautY_def : secondOrderNonautY M C f g_k w dw R x_k dx_k S_k m =
    M *ᵥ secondOrderNonautV dw R dx_k S_k m + C *ᵥ secondOrderNonautV w R x_k S_k m +
      (fun i ↦ ∑ᶠ ab, coeff ab (f i) * ∑ idx, (ab idx : ℂ) * ∑ uh ∈ Finset.antidiagonal m,
        vecCompCoeff (Sum.elim w dw) (ab - Finsupp.single idx 1) uh.2 *
          coeff uh.1 (Sum.elim x_k dx_k idx)) -
      fun i ↦ ∑ᶠ ab, coeff ab (g_k i) * vecCompCoeff (Sum.elim w dw) ab m := rfl

/-- Non-autonomous lower-order right-hand side `C_{m, kappa}`. -/
noncomputable def secondOrderNonautRHS : Fin n → ℂ :=
  -shiftedSpectralSum lam Omega m kappa • (M *ᵥ secondOrderNonautV w R x_k S_k m) -
    secondOrderNonautY M C f g_k w dw R x_k dx_k S_k m
theorem secondOrderNonautRHS_def :
    secondOrderNonautRHS M C f g_k w dw R x_k dx_k S_k lam Omega m kappa =
      -shiftedSpectralSum lam Omega m kappa • (M *ᵥ secondOrderNonautV w R x_k S_k m) -
        secondOrderNonautY M C f g_k w dw R x_k dx_k S_k m := rfl

section LowerOrderCongr
variable {f g_k : Fin n → MvPowerSeries (Fin n ⊕ Fin n) ℂ}
  {w dw x₁ dx₁ x₂ dx₂ : Fin n → MvPowerSeries (Fin M_ssm) ℂ}
  {R S₁ S₂ : Fin M_ssm → MvPowerSeries (Fin M_ssm) ℂ} {m : Fin M_ssm →₀ ℕ}

/-- `secondOrderNonautV` at `m` depends on `x_k` and `S_k` strictly below `m.degree`. -/
theorem secondOrderNonautV_congr_lt
    (hx : ∀ i u, u.degree < m.degree → coeff u (x₁ i) = coeff u (x₂ i))
    (hS : ∀ j u, u.degree < m.degree → coeff u (S₁ j) = coeff u (S₂ j)) :
    secondOrderNonautV w R x₁ S₁ m = secondOrderNonautV w R x₂ S₂ m := by
  rw [secondOrderNonautV_def, secondOrderNonautV_def]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun uk huk ↦ ?_
  have hlt := (Finset.mem_filter.mp huk).2; rw [hS j uk.2 hlt]
  exact congr_arg₂ (· + ·) rfl (congr_arg _ (funext fun i ↦ hx i uk.2 hlt))

/-- Under zero constant autonomous terms and purely nonlinear internal force `f`,
`secondOrderNonautY` at `m` depends on `x_k`, `dx_k`, and `S_k` strictly below `m.degree`. -/
theorem secondOrderNonautY_congr_lt (hW0 : ∀ i, constantCoeff (w i) = 0 ∧ constantCoeff (dw i) = 0)
    (hf : ∀ i ab, ab.degree ≤ 1 → coeff ab (f i) = 0)
    (hx : ∀ i u, u.degree < m.degree → coeff u (x₁ i) = coeff u (x₂ i))
    (hdx : ∀ i u, u.degree < m.degree → coeff u (dx₁ i) = coeff u (dx₂ i))
    (hS : ∀ j u, u.degree < m.degree → coeff u (S₁ j) = coeff u (S₂ j)) :
    secondOrderNonautY M C f g_k w dw R x₁ dx₁ S₁ m =
      secondOrderNonautY M C f g_k w dw R x₂ dx₂ S₂ m := by
  rw [secondOrderNonautY_def, secondOrderNonautY_def, secondOrderNonautV_congr_lt hdx hS,
    secondOrderNonautV_congr_lt hx hS]
  refine congr_arg₂ (· - ·) (congr_arg₂ (· + ·) rfl (funext fun i ↦ finsum_congr fun ab ↦ ?_)) rfl
  by_cases hab : ab.degree ≤ 1; · simp [hf i ab hab]
  · refine congr_arg (coeff ab (f i) * ·) (Finset.sum_congr rfl fun idx _ ↦ ?_)
    by_cases h0 : ab idx = 0; · simp [h0]
    · refine congr_arg ((ab idx : ℂ) * ·) (Finset.sum_congr rfl fun uh huh ↦ ?_)
      by_cases hlt : uh.1.degree < m.degree
      · refine congr_arg (vecCompCoeff (Sum.elim w dw) (ab - Finsupp.single idx 1) uh.2 * ·) ?_
        cases idx with | inl l => exact hx l uh.1 hlt | inr l => exact hdx l uh.1 hlt
      · have := degree_sub_single_one h0
        have huh_deg := congr_arg Finsupp.degree (Finset.mem_antidiagonal.mp huh)
        simp only [map_add] at huh_deg
        rw [vecCompCoeff_eq_zero_of_degree_lt (constantCoeff_sumElim_zero hW0) (by omega),
          zero_mul, zero_mul]

/-- Under zero constant autonomous terms and purely nonlinear internal force `f`,
`secondOrderNonautRHS` at `m` depends on `x_k`, `dx_k`, and `S_k` strictly below `m.degree`. -/
theorem secondOrderNonautRHS_congr_lt
    (hW0 : ∀ i, constantCoeff (w i) = 0 ∧ constantCoeff (dw i) = 0)
    (hf : ∀ i ab, ab.degree ≤ 1 → coeff ab (f i) = 0)
    (hx : ∀ i u, u.degree < m.degree → coeff u (x₁ i) = coeff u (x₂ i))
    (hdx : ∀ i u, u.degree < m.degree → coeff u (dx₁ i) = coeff u (dx₂ i))
    (hS : ∀ j u, u.degree < m.degree → coeff u (S₁ j) = coeff u (S₂ j)) :
    secondOrderNonautRHS M C f g_k w dw R x₁ dx₁ S₁ lam Omega m kappa =
      secondOrderNonautRHS M C f g_k w dw R x₂ dx₂ S₂ lam Omega m kappa := by
  rw [secondOrderNonautRHS_def, secondOrderNonautRHS_def, secondOrderNonautV_congr_lt hx hS,
    secondOrderNonautY_congr_lt M C hW0 hf hx hdx hS]
end LowerOrderCongr

/-- Decomposition of `[Dw · S_k + ∂_p x_k · R + i ⟨Ω, κ⟩ x_k]_m` into the leading shifted spectral
and modal terms plus `secondOrderNonautV`. -/
theorem nonaut_vel_dirDeriv_eq_relation (hR0 : ∀ j, constantCoeff (R j) = 0)
    (hw1 : ∀ j, (fun i ↦ coeff (Finsupp.single j 1) (w i)) = phi j)
    (hR1 : ∀ j i, coeff (Finsupp.single i 1) (R j) = if j = i then lam j else 0) :
    (fun i ↦ coeff m (formalDirDeriv w S_k i) + coeff m (formalDirDeriv x_k R i) +
        (Complex.I * ∑ r : Fin K, (Omega r : ℂ) * (kappa r : ℂ)) * coeff m (x_k i)) =
      shiftedSpectralSum lam Omega m kappa • (fun i ↦ coeff m (x_k i)) +
        (∑ j : Fin M_ssm, coeff m (S_k j) • phi j) + secondOrderNonautV w R x_k S_k m := by
  ext i
  have h1 := coeff_formalDirDeriv_nonaut_left w S_k phi i (fun j ↦ congr_fun (hw1 j) i) m
  have h2 := coeff_formalDirDeriv_nonaut_right_swap x_k R lam i hR0 hR1 m
  have hV : secondOrderNonautV w R x_k S_k m i =
      (∑ j, ∑ uk ∈ (Finset.antidiagonal (m + Finsupp.single j 1)).filter (·.2.degree < m.degree),
        coeff uk.1 (w i) * ((uk.1 : Fin M_ssm →₀ ℕ) j : ℂ) * coeff uk.2 (S_k j)) +
      ∑ j, ∑ uk ∈ (Finset.antidiagonal (m + Finsupp.single j 1)).filter (·.2.degree < m.degree),
        coeff uk.2 (x_k i) * ((uk.2 : Fin M_ssm →₀ ℕ) j : ℂ) * coeff uk.1 (R j) := by
    rw [secondOrderNonautV_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hS : (∑ j : Fin M_ssm, coeff m (S_k j) • phi j) i = ∑ j, phi j i * coeff m (S_k j) := by
    simp [mul_comm]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, shiftedSpectralSum_def, hS]
  linear_combination h1 + h2 - hV

/-- Phase-space $2n$-block reformulation `(A - Λ_{m, κ} B) X_{m, κ} = ∑_j S^j_{m, κ} B v_j +
diag(1, M) (Y_{m, κ}, V_{m, κ})` of `secondOrderNonautBlockInvarianceAt` for all `m` and `kappa`. -/
theorem secondOrderNonautBlockInvarianceAt_iff_block
    (hW0 : ∀ i, constantCoeff (w i) = 0 ∧ constantCoeff (dw i) = 0)
    (hR0 : ∀ j, constantCoeff (R j) = 0)
    (hw1 : ∀ j, (fun i ↦ coeff (Finsupp.single j 1) (w i)) = phi j)
    (hdw1 : ∀ j, (fun i ↦ coeff (Finsupp.single j 1) (dw i)) = lam j • phi j)
    (hR1 : ∀ j i, coeff (Finsupp.single i 1) (R j) = if j = i then lam j else 0) :
    secondOrderNonautBlockInvarianceAt M C K_mat f g_k w dw R x_k dx_k S_k Omega m kappa ↔
      (firstOrderMatrixA M K_mat - shiftedSpectralSum lam Omega m kappa • firstOrderMatrixB M C) *ᵥ
          Sum.elim (fun i ↦ coeff m (x_k i)) (fun i ↦ coeff m (dx_k i)) =
        (∑ j : Fin M_ssm, coeff m (S_k j) •
            (firstOrderMatrixB M C *ᵥ rightModalLift (phi j) (lam j))) +
          fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 M *ᵥ
            Sum.elim (secondOrderNonautY M C f g_k w dw R x_k dx_k S_k m)
              (secondOrderNonautV w R x_k S_k m) := by
  rw [secondOrderNonautBlockInvarianceAt_def, ← sub_eq_zero (a := firstOrderMatrixB _ _ *ᵥ _),
    ← sub_eq_zero (a := (firstOrderMatrixA _ _ - _) *ᵥ _),
    ← neg_eq_zero (a := (firstOrderMatrixA _ _ - _) *ᵥ _ - _)]; refine Eq.congr_left ?_
  let D_vec : Fin n ⊕ Fin n → ℂ := fun idx ↦ coeff m (formalDirDeriv (Sum.elim w dw) S_k idx) +
    coeff m (formalDirDeriv (Sum.elim x_k dx_k) R idx) +
    (Complex.I * ∑ r : Fin K, (Omega r : ℂ) * (kappa r : ℂ)) * coeff m (Sum.elim x_k dx_k idx)
  have hD_inl : D_vec ∘ Sum.inl = shiftedSpectralSum lam Omega m kappa •
      (fun i ↦ coeff m (x_k i)) + (∑ j : Fin M_ssm, coeff m (S_k j) • phi j) +
      secondOrderNonautV w R x_k S_k m := by
    rw [← nonaut_vel_dirDeriv_eq_relation w R x_k S_k phi lam Omega m kappa hR0 hw1 hR1]
    ext i; simp [D_vec, formalDirDeriv_sumElim_inl]
  have hD_inr : D_vec ∘ Sum.inr = shiftedSpectralSum lam Omega m kappa •
      (fun i ↦ coeff m (dx_k i)) + (∑ j : Fin M_ssm, coeff m (S_k j) • (lam j • phi j)) +
      secondOrderNonautV dw R dx_k S_k m := by
    rw [← nonaut_vel_dirDeriv_eq_relation dw R dx_k S_k (fun j ↦ lam j • phi j) lam Omega m kappa
      hR0 hdw1 hR1]; ext i; simp [D_vec, formalDirDeriv_sumElim_inr]
  have hmodal : C *ᵥ (∑ j : Fin M_ssm, coeff m (S_k j) • phi j) +
      M *ᵥ (∑ j : Fin M_ssm, coeff m (S_k j) • (lam j • phi j)) =
        ∑ j : Fin M_ssm, coeff m (S_k j) • (C *ᵥ phi j + M *ᵥ (lam j • phi j)) := by
    simp only [mulVec_sum, mulVec_smul, ← Finset.sum_add_distrib, smul_add]
  change firstOrderMatrixB M C *ᵥ D_vec - _ = _
  rw [show (fun idx ↦ coeff m (Sum.elim x_k dx_k idx)) =
      Sum.elim (fun i ↦ coeff m (x_k i)) (fun i ↦ coeff m (dx_k i)) by ext (i | i) <;> rfl,
    firstOrderMatrixB_mulVec, firstOrderMatrixA_mulVec, hD_inl, hD_inr, sub_mulVec, smul_mulVec,
    firstOrderMatrixA_mulVec, firstOrderMatrixB_mulVec, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, firstOrderMatrixB_mulVec,
    rightModalLift_comp_inl, rightModalLift_comp_inr, mulVec_add, one_mulVec, zero_mulVec,
    add_zero, zero_add]
  ext (i | i)
  · have hm_i := congr_fun hmodal i; rw [secondOrderNonautY_def]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
      coeff_df_mul_secondOrderForceLift_inl f x_k dx_k m hW0,
      coeff_subst_secondOrderExcitationLift_inl g_k m hW0, mulVec_smul, Sum.elim_inl,
      Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hm_i ⊢; linear_combination hm_i
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, coeff_df_mul_secondOrderForceLift_inr,
      coeff_subst_secondOrderExcitationLift_inr, mulVec_smul, mulVec_sum, Sum.elim_inr,
      Pi.smul_apply, Finset.sum_apply, smul_eq_mul]; ring

/-- For nonsingular `M` and every `(m, kappa)` under leading-order modal autonomous assumptions,
`secondOrderNonautBlockInvarianceAt` is equivalent to `L_{m, κ} x_{m, κ} = D_{m, κ} S_{m, κ} +
C_{m, κ}` paired with `dx_{m, κ} = Λ_{m, κ} • x_{m, κ} + ∑_j S^j_{m, κ} • phi_j + V_{m, κ}`. -/
theorem secondOrderNonautBlockInvarianceAt_iff {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsUnit M.det)
    (hW0 : ∀ i, constantCoeff (w i) = 0 ∧ constantCoeff (dw i) = 0)
    (hR0 : ∀ j, constantCoeff (R j) = 0)
    (hw1 : ∀ j, (fun i ↦ coeff (Finsupp.single j 1) (w i)) = phi j)
    (hdw1 : ∀ j, (fun i ↦ coeff (Finsupp.single j 1) (dw i)) = lam j • phi j)
    (hR1 : ∀ j i, coeff (Finsupp.single i 1) (R j) = if j = i then lam j else 0) :
    secondOrderNonautBlockInvarianceAt M C K_mat f g_k w dw R x_k dx_k S_k Omega m kappa ↔
      secondOrderNonautOp M C K_mat lam Omega m kappa *ᵥ (fun i ↦ coeff m (x_k i)) =
          secondOrderNonautMatrixD M C phi lam Omega m kappa *ᵥ (fun j ↦ coeff m (S_k j)) +
            secondOrderNonautRHS M C f g_k w dw R x_k dx_k S_k lam Omega m kappa ∧
        (fun i ↦ coeff m (dx_k i)) =
          shiftedSpectralSum lam Omega m kappa • (fun i ↦ coeff m (x_k i)) +
            (∑ j : Fin M_ssm, coeff m (S_k j) • phi j) + secondOrderNonautV w R x_k S_k m := by
  rw [secondOrderNonautBlockInvarianceAt_iff_block M C K_mat f g_k w dw R x_k dx_k S_k phi lam
    Omega m kappa hW0 hR0 hw1 hdw1 hR1, sum_fun_eq_iff]
  let x_m : Fin n → ℂ := fun i ↦ coeff m (x_k i); let dx_m : Fin n → ℂ := fun i ↦ coeff m (dx_k i)
  let S_m : Fin M_ssm → ℂ := fun j ↦ coeff m (S_k j)
  let Λ_mk : ℂ := shiftedSpectralSum lam Omega m kappa
  have hsum_D : Λ_mk • (∑ j, S_m j • (M *ᵥ phi j)) +
      (∑ j, S_m j • (C *ᵥ phi j + M *ᵥ (lam j • phi j))) =
        -(secondOrderNonautMatrixD M C phi lam Omega m kappa *ᵥ S_m) := by
    rw [secondOrderNonautMatrixD_mulVec, neg_neg, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ext i
    simp only [add_mulVec, smul_mulVec, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Λ_mk]; ring
  have hbot : (((firstOrderMatrixA M K_mat - Λ_mk • firstOrderMatrixB M C) *ᵥ Sum.elim x_m dx_m) ∘
        Sum.inr = ((∑ j, S_m j • (firstOrderMatrixB M C *ᵥ rightModalLift (phi j) (lam j))) +
          fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 M *ᵥ
            Sum.elim (secondOrderNonautY M C f g_k w dw R x_k dx_k S_k m)
              (secondOrderNonautV w R x_k S_k m)) ∘ Sum.inr) ↔
      dx_m = Λ_mk • x_m + (∑ j, S_m j • phi j) + secondOrderNonautV w R x_k S_k m := by
    refine ⟨fun h ↦ mulVec_eq_of_isUnit_det hM (funext fun i ↦ ?_), fun h ↦ funext fun i ↦ ?_⟩ <;>
      [have hi := congr_fun h i; have hi := congr_fun (congr_arg (M *ᵥ ·) h) i] <;>
      { simp only [Function.comp_apply, sub_mulVec, smul_mulVec, firstOrderMatrixA_mulVec,
          firstOrderMatrixB_mulVec, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
          rightModalLift_comp_inl, rightModalLift_comp_inr, zero_mulVec, zero_add, Sum.elim_inr,
          mulVec_add, mulVec_smul, mulVec_sum, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          Finset.sum_apply] at hi ⊢; linear_combination hi }
  rw [hbot]
  refine and_congr_left fun hdx_eq ↦ ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  all_goals
    have hi := congr_fun h i; have hMdx := congr_fun (congr_arg (M *ᵥ ·) hdx_eq) i
    have hDi := congr_fun hsum_D i; simp only [mulVec_add, mulVec_smul, mulVec_sum] at hMdx
    rw [secondOrderNonautOp_def, secondOrderNonautRHS_def] at *
    simp only [Function.comp_apply, sub_mulVec, smul_mulVec, firstOrderMatrixA_mulVec,
      firstOrderMatrixB_mulVec, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      rightModalLift_comp_inl, rightModalLift_comp_inr, one_mulVec, zero_mulVec, add_zero,
      Sum.elim_inl, add_mulVec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, x_m, dx_m, S_m, Λ_mk] at hi hMdx hDi ⊢
    linear_combination -hi - shiftedSpectralSum lam Omega m kappa * hMdx - hDi

/-- At spatial multi-index `m = 0`, `secondOrderNonautY` reduces to `-g_{0, kappa}`. -/
theorem secondOrderNonautY_zero (hW0 : ∀ i, constantCoeff (w i) = 0 ∧ constantCoeff (dw i) = 0)
    (hf : ∀ i ab, ab.degree ≤ 1 → coeff ab (f i) = 0) :
    secondOrderNonautY M C f g_k w dw R x_k dx_k S_k 0 = fun i ↦ -constantCoeff (g_k i) := by
  have hW := constantCoeff_sumElim_zero hW0
  ext i; rw [secondOrderNonautY_def, secondOrderNonautV_zero, secondOrderNonautV_zero, mulVec_zero,
    mulVec_zero, add_zero, zero_add, Pi.sub_apply, finsum_eq_zero_of_forall_eq_zero fun ab ↦ ?_,
    finsum_eq_single _ 0 fun ab hab ↦ ?_, zero_sub]; · simp
  · rw [vecCompCoeff_eq_zero_of_degree_lt hW
      (Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff _).mp hab)), mul_zero]
  · by_cases hab : ab.degree ≤ 1; · simp [hf i ab hab]
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun idx _ ↦ ?_)
      by_cases h0 : ab idx = 0; · simp [h0]
      · have := degree_sub_single_one h0; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero
          fun uh huh ↦ by rw [(add_eq_zero.mp (Finset.mem_antidiagonal.mp huh)).2,
            vecCompCoeff_eq_zero_of_degree_lt hW (by simp; omega), zero_mul])

/-- At spatial multi-index `m = 0`, `secondOrderNonautRHS` reduces to `g_{0, kappa}`. -/
theorem secondOrderNonautRHS_zero (hW0 : ∀ i, constantCoeff (w i) = 0 ∧ constantCoeff (dw i) = 0)
    (hf : ∀ i ab, ab.degree ≤ 1 → coeff ab (f i) = 0) :
    secondOrderNonautRHS M C f g_k w dw R x_k dx_k S_k lam Omega 0 kappa =
      fun i ↦ constantCoeff (g_k i) := by
  rw [secondOrderNonautRHS_def, secondOrderNonautV_zero, mulVec_zero, smul_zero, zero_sub,
    secondOrderNonautY_zero M C f g_k w dw R x_k dx_k S_k hW0 hf]; ext i; simp

/-- Leading-order (`m = 0`) periodic-response specialization of `secondOrderNonautBlockInvarianceAt`
driven by external forcing harmonic `g_{0, kappa}`. -/
theorem secondOrderNonautBlockInvarianceAt_zero_iff {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : IsUnit M.det) (hW0 : ∀ i, constantCoeff (w i) = 0 ∧ constantCoeff (dw i) = 0)
    (hR0 : ∀ j, constantCoeff (R j) = 0) (hf : ∀ i ab, ab.degree ≤ 1 → coeff ab (f i) = 0)
    (hw1 : ∀ j, (fun i ↦ coeff (Finsupp.single j 1) (w i)) = phi j)
    (hdw1 : ∀ j, (fun i ↦ coeff (Finsupp.single j 1) (dw i)) = lam j • phi j)
    (hR1 : ∀ j i, coeff (Finsupp.single i 1) (R j) = if j = i then lam j else 0) :
    secondOrderNonautBlockInvarianceAt M C K_mat f g_k w dw R x_k dx_k S_k Omega 0 kappa ↔
      secondOrderNonautOp M C K_mat lam Omega 0 kappa *ᵥ (fun i ↦ constantCoeff (x_k i)) =
          secondOrderNonautMatrixD M C phi lam Omega 0 kappa *ᵥ (fun j ↦ constantCoeff (S_k j)) +
            (fun i ↦ constantCoeff (g_k i)) ∧
        (fun i ↦ constantCoeff (dx_k i)) = (Complex.I * ∑ r, (Omega r : ℂ) * (kappa r : ℂ)) •
          (fun i ↦ constantCoeff (x_k i)) + ∑ j : Fin M_ssm, constantCoeff (S_k j) • phi j := by
  rw [secondOrderNonautBlockInvarianceAt_iff C K_mat f g_k w dw R x_k dx_k S_k phi lam Omega 0 kappa
    hM hW0 hR0 hw1 hdw1 hR1, secondOrderNonautRHS_zero M C f g_k w dw R x_k dx_k S_k lam Omega kappa
    hW0 hf, secondOrderNonautV_zero, add_zero, shiftedSpectralSum_zero_left]
  simp only [coeff_zero_eq_constantCoeff]

/-! ### 3. Velocity Parametrization and Non-Autonomous Normal-Form Projection -/

/-- Multi-index antidiagonal expansion of `[Dw · S_k + ∂_p x_k · R + ∂_φ x_k · Ω]_{m, κ}`
including the harmonic phase-derivative term `(I * ∑ r, Omega r * kappa r) * coeff m (x_k i)`. -/
theorem nonaut_vel_dirDeriv_eq_antidiagonal (i : Fin n) :
    coeff m (formalDirDeriv w S_k i) + coeff m (formalDirDeriv x_k R i) +
        (Complex.I * ∑ r : Fin K, (Omega r : ℂ) * (kappa r : ℂ)) * coeff m (x_k i) =
      (∑ j : Fin M_ssm, ∑ uk ∈ Finset.antidiagonal (m + Finsupp.single j 1),
          (coeff uk.1 (w i) * (uk.1 j : ℂ) * coeff uk.2 (S_k j) +
            coeff uk.2 (x_k i) * (uk.2 j : ℂ) * coeff uk.1 (R j))) +
        (Complex.I * ∑ r : Fin K, (Omega r : ℂ) * (kappa r : ℂ)) * coeff m (x_k i) := by
  congr 1; rw [coeff_formalDirDeriv, coeff_formalDirDeriv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hswap : (∑ uk ∈ Finset.antidiagonal (m + Finsupp.single j 1),
        coeff uk.1 (x_k i) * (uk.1 j : ℂ) * coeff uk.2 (R j)) =
      ∑ uk ∈ Finset.antidiagonal (m + Finsupp.single j 1),
        coeff uk.2 (x_k i) * (uk.2 j : ℂ) * coeff uk.1 (R j) :=
    Finset.sum_nbij' Prod.swap Prod.swap
      (fun uk h ↦ Finset.mem_antidiagonal.mpr (add_comm uk.1 uk.2 ▸ Finset.mem_antidiagonal.mp h))
      (fun uk h ↦ Finset.mem_antidiagonal.mpr (add_comm uk.1 uk.2 ▸ Finset.mem_antidiagonal.mp h))
      (fun uk _ ↦ Prod.swap_swap uk) (fun uk _ ↦ Prod.swap_swap uk) (fun _ _ ↦ rfl)
  rw [hswap, ← Finset.sum_add_distrib]

/-- Direct computation of the non-autonomous velocity coefficient `coeff m (dx_k i)` from the
displacement series `w`, `x_k`, reduced dynamics `R`, `S_k`, and phase velocity `Omega`. -/
theorem coeff_nonaut_vel_eq {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsUnit M.det)
    (hinv : secondOrderNonautBlockInvarianceAt M C K_mat f g_k w dw R x_k dx_k S_k Omega m kappa)
    (i : Fin n) : coeff m (dx_k i) = coeff m (formalDirDeriv w S_k i) +
        coeff m (formalDirDeriv x_k R i) +
        (Complex.I * ∑ r : Fin K, (Omega r : ℂ) * (kappa r : ℂ)) * coeff m (x_k i) ∧
      coeff m (dx_k i) = (∑ j : Fin M_ssm, ∑ uk ∈ Finset.antidiagonal (m + Finsupp.single j 1),
          (coeff uk.1 (w i) * (uk.1 j : ℂ) * coeff uk.2 (S_k j) +
            coeff uk.2 (x_k i) * (uk.2 j : ℂ) * coeff uk.1 (R j))) +
        (Complex.I * ∑ r : Fin K, (Omega r : ℂ) * (kappa r : ℂ)) * coeff m (x_k i) := by
  rw [secondOrderNonautBlockInvarianceAt_def] at hinv
  let D_vec : Fin n ⊕ Fin n → ℂ := fun idx ↦ coeff m (formalDirDeriv (Sum.elim w dw) S_k idx) +
    coeff m (formalDirDeriv (Sum.elim x_k dx_k) R idx) +
    (Complex.I * ∑ r : Fin K, (Omega r : ℂ) * (kappa r : ℂ)) * coeff m (Sum.elim x_k dx_k idx)
  have hinr : M *ᵥ (D_vec ∘ Sum.inl) = M *ᵥ (fun l ↦ coeff m (dx_k l)) := funext fun l ↦ by
    have hl := congr_fun hinv (.inr l); change (firstOrderMatrixB M C *ᵥ D_vec) (.inr l) = _ at hl
    rw [firstOrderMatrixB_mulVec, firstOrderMatrixA_mulVec, Pi.add_apply, Pi.add_apply,
      coeff_df_mul_secondOrderForceLift_inr, coeff_subst_secondOrderExcitationLift_inr, add_zero,
      add_zero, Sum.elim_inr, Sum.elim_inr] at hl; exact hl
  have hdir : coeff m (dx_k i) = (D_vec ∘ Sum.inl) i :=
    congr_fun (mulVec_eq_of_isUnit_det hM hinr).symm i
  simp only [Function.comp_apply, D_vec, formalDirDeriv_sumElim_inl, Sum.elim_inl] at hdir
  exact ⟨hdir, hdir.trans (nonaut_vel_dirDeriv_eq_antidiagonal w R x_k S_k Omega m kappa i)⟩

/-- At exact resonance `shiftedSpectralSum lam Omega m kappa = lam i`, any left quadratic
eigenvector `theta_i` annihilates `secondOrderNonautOp M C K_mat lam Omega m kappa *ᵥ x_mk`. -/
theorem dotProduct_leftEigenvec_secondOrderNonautOp_eq_zero {theta_i : Fin n → ℂ} {i : Fin M_ssm}
    (htheta : vecMul (star theta_i) (quadraticPencil M C K_mat (lam i)) = 0)
    (hres : shiftedSpectralSum lam Omega m kappa = lam i) (x_mk : Fin n → ℂ) :
    dotProduct (star theta_i) (secondOrderNonautOp M C K_mat lam Omega m kappa *ᵥ x_mk) = 0 := by
  rw [secondOrderNonautOp_eq_quadraticPencil, hres, dotProduct_mulVec, htheta, zero_dotProduct]

/-- Non-autonomous normal-form scalar projection equation determining `S_mk i` when `S_mk` is
supported on mode `i` and `L_{m, κ} *ᵥ x_mk` is orthogonal to `theta i`. -/
theorem secondOrderNonaut_normalForm_projection {i : Fin M_ssm} {x_mk : Fin n → ℂ}
    {S_mk : Fin M_ssm → ℂ} (hhom : secondOrderNonautOp M C K_mat lam Omega m kappa *ᵥ x_mk =
      secondOrderNonautMatrixD M C phi lam Omega m kappa *ᵥ S_mk +
        secondOrderNonautRHS M C f g_k w dw R x_k dx_k S_k lam Omega m kappa)
    (hsupp : ∀ j, j ≠ i → S_mk j = 0) (horth : dotProduct (star (theta i))
      (secondOrderNonautOp M C K_mat lam Omega m kappa *ᵥ x_mk) = 0) :
    dotProduct (star (theta i))
        ((C + (lam i + shiftedSpectralSum lam Omega m kappa) • M) *ᵥ phi i) * S_mk i =
      -dotProduct (star (theta i)) (shiftedSpectralSum lam Omega m kappa •
        (M *ᵥ secondOrderNonautV w R x_k S_k m) +
          secondOrderNonautY M C f g_k w dw R x_k dx_k S_k m) := by
  have hDsingle : secondOrderNonautMatrixD M C phi lam Omega m kappa *ᵥ S_mk =
      -(S_mk i • ((C + (lam i + shiftedSpectralSum lam Omega m kappa) • M) *ᵥ phi i)) := by
    rw [secondOrderNonautMatrixD_mulVec,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hji ↦ by simp [hsupp j hji]]
  have hpair := congr_arg (dotProduct (star (theta i))) hhom
  rw [horth, hDsingle, secondOrderNonautRHS_def] at hpair
  simp only [dotProduct_add, dotProduct_sub, dotProduct_neg, dotProduct_smul,
    smul_eq_mul] at hpair ⊢; linear_combination hpair

/-- At exact resonance `shiftedSpectralSum lam Omega m kappa = lam i`, unit `B`-normalization makes
the non-autonomous modal coupling prefactor equal to `1`. -/
theorem dotProduct_nonautModalCoupling_eq_one_of_resonance {phi_i theta_i : Fin n → ℂ}
    {i : Fin M_ssm} (hres : shiftedSpectralSum lam Omega m kappa = lam i)
    (hnorm : dotProduct (star (leftModalLift theta_i (lam i)))
      (firstOrderMatrixB M C *ᵥ rightModalLift phi_i (lam i)) = 1) :
    dotProduct (star theta_i) ((C + (lam i + shiftedSpectralSum lam Omega m kappa) • M) *ᵥ phi_i) =
      1 := by
  rw [dotProduct_firstOrderMatrixB_modalLift] at hnorm
  rw [hres, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linear_combination hnorm

/-- Explicit resonant non-autonomous reduced-dynamics coefficient `S_mk i` at exact resonance
under left-eigenvector annihilation and unit `B`-normalization. -/
theorem secondOrderNonaut_exactResonance_coeff {i : Fin M_ssm} {x_mk : Fin n → ℂ}
    {S_mk : Fin M_ssm → ℂ} (hhom : secondOrderNonautOp M C K_mat lam Omega m kappa *ᵥ x_mk =
      secondOrderNonautMatrixD M C phi lam Omega m kappa *ᵥ S_mk +
        secondOrderNonautRHS M C f g_k w dw R x_k dx_k S_k lam Omega m kappa)
    (hsupp : ∀ j, j ≠ i → S_mk j = 0) (hres : shiftedSpectralSum lam Omega m kappa = lam i)
    (htheta : vecMul (star (theta i)) (quadraticPencil M C K_mat (lam i)) = 0)
    (hnorm : dotProduct (star (leftModalLift (theta i) (lam i)))
      (firstOrderMatrixB M C *ᵥ rightModalLift (phi i) (lam i)) = 1) :
    S_mk i = -dotProduct (star (theta i)) (lam i • (M *ᵥ secondOrderNonautV w R x_k S_k m) +
      secondOrderNonautY M C f g_k w dw R x_k dx_k S_k m) := by
  have hproj := secondOrderNonaut_normalForm_projection M C K_mat f g_k w dw R x_k dx_k S_k phi
    theta lam Omega m kappa hhom hsupp (dotProduct_leftEigenvec_secondOrderNonautOp_eq_zero M C
      K_mat lam Omega m kappa htheta hres x_mk)
  rw [dotProduct_nonautModalCoupling_eq_one_of_resonance M C lam Omega m kappa hres hnorm,
    one_mul, hres] at hproj; exact hproj
end NonautSetup

/-! ### 4. Smooth Perturbation Chain Rule, Parametric Resonance, and Phase-Derivative Erratum -/

/-- Differentiating the perturbed displacement time derivative with respect to `eps` at `eps = 0`
yields `Dw(p) · S(p, phi) + ∂_p x(p, phi) · R(p) + ∂_φ x(p, phi) · Omega`. -/
theorem hasDerivAt_eps_timeDeriv_displacement {P E : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ}
    {w : P → E} {x : P → (Fin K → ℝ) → E} (R : P → P) (S : P → (Fin K → ℝ) → P)
    (Omega : Fin K → ℝ) {p : P} {phi : Fin K → ℝ}
    (hw : DifferentiableAt ℝ w p) (hxp : DifferentiableAt ℝ (fun q ↦ x q phi) p) :
    HasDerivAt (fun eps : ℝ ↦ fderiv ℝ (fun q ↦ w q + eps • x q phi) p (R p + eps • S p phi) +
        fderiv ℝ (fun ph ↦ w p + eps • x p ph) phi Omega)
      (fderiv ℝ w p (S p phi) + fderiv ℝ (fun q ↦ x q phi) p (R p) +
        fderiv ℝ (fun ph ↦ x p ph) phi Omega) 0 := by
  let V₁ := fderiv ℝ w p (S p phi) + fderiv ℝ (fun q ↦ x q phi) p (R p) +
    fderiv ℝ (fun ph ↦ x p ph) phi Omega
  let V₂ := fderiv ℝ (fun q ↦ x q phi) p (S p phi)
  have hfn : (fun eps : ℝ ↦ fderiv ℝ (fun q ↦ w q + eps • x q phi) p (R p + eps • S p phi) +
        fderiv ℝ (fun ph ↦ w p + eps • x p ph) phi Omega) =
      fun eps : ℝ ↦ fderiv ℝ w p (R p) + eps • V₁ + (eps * eps) • V₂ := by
    ext eps
    have hfp := (fderiv_fun_add hw (hxp.fun_const_smul eps)).trans
      (congr_arg (fderiv ℝ w p + ·) (fderiv_fun_const_smul hxp eps))
    have hfphi : fderiv ℝ (fun ph ↦ w p + eps • x p ph) phi =
        eps • fderiv ℝ (fun ph ↦ x p ph) phi := by
      rw [fderiv_const_add]
      exact congr_fun (fderiv_const_smul_field (𝕜 := ℝ) (f := fun ph ↦ x p ph) eps) phi
    simp only [hfp, hfphi, V₁, V₂, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, map_add, map_smul, smul_add, smul_smul]; module
  rw [hfn]
  simpa using (((hasDerivAt_const (0 : ℝ) (fderiv ℝ w p (R p))).fun_add
    ((hasDerivAt_id (0 : ℝ)).smul_const V₁)).fun_add
      (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).smul_const V₂))

/-- Leading-order (`m = 0`, `kappa = ![1]`) external periodic resonance shift `I * Omega 0`. -/
theorem shiftedSpectralSum_externalResonance {M_ssm : ℕ} (lam : Fin M_ssm → ℂ)
    (Omega : Fin 1 → ℝ) : shiftedSpectralSum lam Omega 0 ![1] = Complex.I * (Omega 0 : ℂ) := by
  simp [shiftedSpectralSum_zero_left]

/-- Principal parametric resonance on a 2D conjugate-pair SSM (`lam 1 = star (lam 0)`): at
`m = Finsupp.single 1 1` and `kappa = ![1]`, `shiftedSpectralSum` is `star (lam 0) + I * Omega 0`
and equals `lam 0` if and only if `Omega 0 = 2 * (lam 0).im`. -/
theorem shiftedSpectralSum_principalParametricResonance {lam : Fin 2 → ℂ}
    (hconj : lam 1 = star (lam 0)) (Omega : Fin 1 → ℝ) :
    shiftedSpectralSum lam Omega (Finsupp.single 1 1) ![1] =
        star (lam 0) + Complex.I * (Omega 0 : ℂ) ∧
      star (lam 0) + Complex.I * (Omega 0 : ℂ) - lam 0 =
        Complex.I * (((Omega 0 - 2 * (lam 0).im : ℝ) : ℂ)) ∧
      (shiftedSpectralSum lam Omega (Finsupp.single 1 1) ![1] = lam 0 ↔
        Omega 0 = 2 * (lam 0).im) := by
  have hshift : shiftedSpectralSum lam Omega (Finsupp.single 1 1) ![1] =
      star (lam 0) + Complex.I * (Omega 0 : ℂ) := by simp [hconj]
  have hdiff : star (lam 0) + Complex.I * (Omega 0 : ℂ) - lam 0 =
      Complex.I * (((Omega 0 - 2 * (lam 0).im : ℝ) : ℂ)) := by
    rw [Complex.ext_iff]; constructor <;> simp; ring
  refine ⟨hshift, hdiff, ?_⟩
  rw [hshift, ← sub_eq_zero, hdiff, mul_eq_zero, or_iff_right Complex.I_ne_zero,
    Complex.ofReal_eq_zero, sub_eq_zero]

/-- On the 1-DOF real hyperbolic stable oscillator `M = 1, C = 2, K_mat = 2` with conjugate master
eigenvalues `-1 ± I`, non-resonant harmonic `m = 0, kappa = ![1], Omega = ![3], g_{0, 1} = ![1]`,
and `S_k = 0`, the invariant response satisfies `dx_{0, 1} = (3 * I) • x_{0, 1} ≠ 0`, whereas
omitting `+ i ⟨Ω, κ⟩ x_{0, 1}` yields `0` and violates `secondOrderNonautBlockInvarianceAt`. -/
theorem vel_exp_missing_phase_term_counterexample :
    let M : Matrix (Fin 1) (Fin 1) ℂ := 1; let C : Matrix (Fin 1) (Fin 1) ℂ := 2
    let K_mat : Matrix (Fin 1) (Fin 1) ℂ := 2; let phi : Fin 2 → Fin 1 → ℂ := ![![1], ![1]]
    let lam : Fin 2 → ℂ := ![-1 + Complex.I, -1 - Complex.I]
    let w : Fin 1 → MvPowerSeries (Fin 2) ℂ := fun _ ↦ MvPowerSeries.X 0 + MvPowerSeries.X 1
    let dw : Fin 1 → MvPowerSeries (Fin 2) ℂ := fun _ ↦
      MvPowerSeries.C (lam 0) * MvPowerSeries.X 0 + MvPowerSeries.C (lam 1) * MvPowerSeries.X 1
    let R : Fin 2 → MvPowerSeries (Fin 2) ℂ :=
      ![MvPowerSeries.C (lam 0) * MvPowerSeries.X 0, MvPowerSeries.C (lam 1) * MvPowerSeries.X 1]
    let Omega : Fin 1 → ℝ := ![3]; let kappa : Fin 1 → ℤ := ![1]
    let g_k : Fin 1 → MvPowerSeries (Fin 1 ⊕ Fin 1) ℂ := fun _ ↦ 1
    let S_k : Fin 2 → MvPowerSeries (Fin 2) ℂ := 0
    let x_k : Fin 1 → MvPowerSeries (Fin 2) ℂ := fun _ ↦ MvPowerSeries.C ((-7 + 6 * Complex.I)⁻¹)
    let dx_k : Fin 1 → MvPowerSeries (Fin 2) ℂ :=
      fun _ ↦ MvPowerSeries.C (3 * Complex.I * (-7 + 6 * Complex.I)⁻¹)
    let vel_paper : Fin 1 → ℂ := fun i ↦ ∑ j : Fin 2,
      ∑ uk ∈ Finset.antidiagonal (0 + Finsupp.single j 1),
        (coeff uk.1 (w i) * (uk.1 j : ℂ) * coeff uk.2 (S_k j) +
          coeff uk.2 (x_k i) * (uk.2 j : ℂ) * coeff uk.1 (R j))
    IsUnit M.det ∧ M.map star = M ∧ C.map star = C ∧ K_mat.map star = K_mat ∧
      (∀ j, (lam j).re < 0) ∧ (∀ j, quadraticPencil M C K_mat (lam j) *ᵥ phi j = 0) ∧
      (∀ j, shiftedSpectralSum lam Omega 0 kappa ≠ lam j) ∧
      IsUnit (secondOrderNonautOp M C K_mat lam Omega 0 kappa).det ∧
      secondOrderNonautBlockInvarianceAt M C K_mat 0 g_k w dw R x_k dx_k S_k Omega 0 kappa ∧
      (fun i ↦ constantCoeff (dx_k i)) = (3 * Complex.I) • (fun i ↦ constantCoeff (x_k i)) ∧
      (fun i ↦ constantCoeff (dx_k i)) ≠ 0 ∧ vel_paper = 0 ∧
      ¬ secondOrderNonautBlockInvarianceAt M C K_mat 0 g_k w dw R x_k
          (fun i ↦ MvPowerSeries.C (vel_paper i)) S_k Omega 0 kappa := by
  intro M C K_mat phi lam w dw R Omega kappa g_k S_k x_k dx_k vel_paper
  have hM0 : M 0 0 = 1 := rfl; have hC0 : C 0 0 = 2 := rfl; have hK0 : K_mat 0 0 = 2 := rfl
  have hreal : ∀ A : Matrix (Fin 1) (Fin 1) ℂ, star (A 0 0) = A 0 0 → A.map star = A :=
    fun A h ↦ by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, map_apply, h]
  have hcX : ∀ (c : ℂ) (j k : Fin 2), coeff (Finsupp.single j 1)
      (MvPowerSeries.C c * MvPowerSeries.X k) = if j = k then c else 0 := fun c j k ↦ by
    simp [coeff_C_mul, coeff_X, Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)]
  have hW0 : ∀ i, constantCoeff (w i) = 0 ∧ constantCoeff (dw i) = 0 := fun _ ↦ by simp [w, dw]
  have hR0 : ∀ j, constantCoeff (R j) = 0 := fun j ↦ by fin_cases j <;> simp [R]
  have hw1 : ∀ j, (fun i ↦ coeff (Finsupp.single j 1) (w i)) = phi j := fun j ↦ by
    ext i; rw [Subsingleton.elim i 0]
    fin_cases j <;> simp [w, phi, coeff_X, Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)]
  have hdw1 : ∀ j, (fun i ↦ coeff (Finsupp.single j 1) (dw i)) = lam j • phi j := fun j ↦ by
    ext i; rw [Subsingleton.elim i 0]; dsimp only [dw]; rw [map_add, hcX, hcX]
    fin_cases j <;> simp [phi]
  have hR1 : ∀ j i, coeff (Finsupp.single i 1) (R j) = if j = i then lam j else 0 := fun j i ↦ by
    fin_cases j <;> fin_cases i <;> simp [R, hcX]
  have hshift : shiftedSpectralSum lam Omega 0 kappa = 3 * Complex.I := by
    rw [shiftedSpectralSum_zero_left]; simp [Omega, kappa]; ring
  have hne_76 : (-7 + 6 * Complex.I : ℂ) ≠ 0 := fun h ↦ by
    have := congr_arg Complex.re h; norm_num at this
  have hL : secondOrderNonautOp M C K_mat lam Omega 0 kappa =
      Matrix.of ![![-7 + 6 * Complex.I]] := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0,
      secondOrderNonautOp_eq_quadraticPencil, quadraticPencil_apply, hshift, hM0, hC0, hK0,
      of_apply, cons_val_zero, cons_val_zero]; ring_nf; norm_num [Complex.I_sq]; ring
  have hdx_rel : (fun i ↦ constantCoeff (dx_k i)) =
      (3 * Complex.I) • (fun i ↦ constantCoeff (x_k i)) := funext fun i ↦ by
    rw [Subsingleton.elim i 0]; simp [dx_k, x_k]
  have hinv : secondOrderNonautBlockInvarianceAt M C K_mat 0 g_k w dw R x_k dx_k S_k Omega 0
      kappa := by
    rw [secondOrderNonautBlockInvarianceAt_zero_iff C K_mat 0 g_k w dw R x_k dx_k S_k phi lam Omega
      kappa (by simp [M]) hW0 hR0 (fun _ _ _ ↦ by simp) hw1 hdw1 hR1]; refine ⟨?_, ?_⟩
    · rw [hL, show (fun j ↦ constantCoeff (S_k j)) = 0 from rfl, mulVec_zero, zero_add]
      ext i; rw [Subsingleton.elim i 0, mulVec, dotProduct, Fin.sum_univ_one, of_apply,
        cons_val_zero, cons_val_zero, show constantCoeff (x_k 0) = (-7 + 6 * Complex.I)⁻¹ by rfl,
        mul_inv_cancel₀ hne_76]; simp [g_k]
    · rw [hdx_rel]; ext i; rw [Subsingleton.elim i 0]; simp [S_k, Omega, kappa, mul_comm]
  have hvel0 : vel_paper = 0 := funext fun i ↦ by
    rw [Pi.zero_apply]
    have h1 := (nonaut_vel_dirDeriv_eq_antidiagonal w R x_k S_k Omega 0 kappa i).symm.trans
      (congr_fun (nonaut_vel_dirDeriv_eq_relation w R x_k S_k phi lam Omega 0 kappa hR0 hw1 hR1) i)
    rw [shiftedSpectralSum_zero_left, secondOrderNonautV_zero] at h1
    change vel_paper i + _ = _ at h1; simp only [S_k, Pi.zero_apply, map_zero, zero_smul,
      Finset.sum_const_zero, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    linear_combination h1
  have hdx_ne0 : (fun i ↦ constantCoeff (dx_k i)) ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0; simp only [dx_k, constantCoeff_C, Pi.zero_apply] at h0
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (inv_ne_zero hne_76) h0
  have hbad : ¬ secondOrderNonautBlockInvarianceAt M C K_mat 0 g_k w dw R x_k
      (fun i ↦ MvPowerSeries.C (vel_paper i)) S_k Omega 0 kappa := fun hbad_inv ↦
    hdx_ne0 <| funext fun i ↦ by
      have h0 := (coeff_nonaut_vel_eq C K_mat 0 g_k w _ R x_k _ S_k Omega 0 kappa (by simp [M])
        hbad_inv 0).1
      have hg := (coeff_nonaut_vel_eq C K_mat 0 g_k w dw R x_k dx_k S_k Omega 0 kappa (by simp [M])
        hinv 0).1
      rw [Subsingleton.elim i 0]; simpa [hvel0] using hg.trans h0.symm
  exact ⟨by simp [M], hreal M (by rw [hM0]; simp), hreal C (by rw [hC0]; norm_num [map_ofNat]),
    hreal K_mat (by rw [hK0]; norm_num [map_ofNat]), fun j ↦ by fin_cases j <;> simp [lam],
    fun j ↦ funext fun i ↦ by
      rw [Subsingleton.elim i 0, mulVec, dotProduct, Fin.sum_univ_one, quadraticPencil_apply, hM0,
        hC0, hK0]; fin_cases j <;> simp [lam, phi] <;> ring_nf <;> norm_num [Complex.I_sq],
    fun j h ↦ by
      rw [hshift] at h; have hre := congr_arg Complex.re h; fin_cases j <;> simp [lam] at hre,
    by rw [hL, det_fin_one]; exact hne_76.isUnit, hinv, hdx_rel, hdx_ne0, hvel0, hbad⟩

/-- On the 1-DOF real hyperbolic stable oscillator `M = 1, C = 4, K_mat = 3` (eigenvalues `-1, -3 <
0`, master mode `lam 0 = -1`, `phi 0 = ![1]`) with quadratic internal force `f(y) = [y_0^2]` and
non-resonant harmonic `(m = e_0, kappa = ![1], Omega = ![1])`, `secondOrderNonautY` yields
`x_{e_0, 1} = [(-2) * (-1 + 2i)⁻¹]` satisfying `secondOrderNonautBlockInvarianceAt`, whereas
flipping `+ ∑_n f_n` to `- ∑_n f_n` yields `[2 * (-1 + 2i)⁻¹]` and violates invariance for every
velocity coefficient `dx₁`. -/
theorem secondOrder_nonaut_force_sign_counterexample :
    let M : Matrix (Fin 1) (Fin 1) ℂ := 1; let C : Matrix (Fin 1) (Fin 1) ℂ := 4
    let K_mat : Matrix (Fin 1) (Fin 1) ℂ := 3; let lam : Fin 1 → ℂ := ![-1]
    let phi : Fin 1 → Fin 1 → ℂ := ![![1]]
    let f : Fin 1 → MvPowerSeries (Fin 1 ⊕ Fin 1) ℂ := fun _ ↦ MvPowerSeries.X (Sum.inl 0) ^ 2
    let w : Fin 1 → MvPowerSeries (Fin 1) ℂ := fun _ ↦ MvPowerSeries.X 0
    let dw : Fin 1 → MvPowerSeries (Fin 1) ℂ := fun _ ↦ -MvPowerSeries.X 0
    let R : Fin 1 → MvPowerSeries (Fin 1) ℂ := fun _ ↦ -MvPowerSeries.X 0
    let Omega : Fin 1 → ℝ := ![1]; let kappa : Fin 1 → ℤ := ![1]
    let m : Fin 1 →₀ ℕ := Finsupp.single 0 1
    let S_k : Fin 1 → MvPowerSeries (Fin 1) ℂ := 0
    let b_true : ℂ := (-2) * (-1 + 2 * Complex.I)⁻¹
    let b_paper : ℂ := 2 * (-1 + 2 * Complex.I)⁻¹
    let x_k : Fin 1 → MvPowerSeries (Fin 1) ℂ :=
      fun _ ↦ 1 + MvPowerSeries.C b_true * MvPowerSeries.X 0
    let dx_k : Fin 1 → MvPowerSeries (Fin 1) ℂ := fun _ ↦
      MvPowerSeries.C Complex.I + MvPowerSeries.C ((-1 + Complex.I) * b_true) * MvPowerSeries.X 0
    let Y_paper : Fin 1 → ℂ :=
      M *ᵥ secondOrderNonautV dw R dx_k S_k m + C *ᵥ secondOrderNonautV w R x_k S_k m -
        (fun i ↦ ∑ᶠ ab, coeff ab (f i) * ∑ idx, (ab idx : ℂ) * ∑ uh ∈ Finset.antidiagonal m,
          vecCompCoeff (Sum.elim w dw) (ab - Finsupp.single idx 1) uh.2 *
            coeff uh.1 (Sum.elim x_k dx_k idx))
    let RHS_paper : Fin 1 → ℂ :=
      -shiftedSpectralSum lam Omega m kappa • (M *ᵥ secondOrderNonautV w R x_k S_k m) - Y_paper
    IsUnit M.det ∧ M.map star = M ∧ C.map star = C ∧ K_mat.map star = K_mat ∧
      (lam 0).re < 0 ∧ (-3 : ℂ).re < 0 ∧ quadraticPencil M C K_mat (lam 0) *ᵥ phi 0 = 0 ∧
      quadraticPencil M C K_mat (-3) *ᵥ ![1] = 0 ∧
      IsUnit (secondOrderNonautOp M C K_mat lam Omega m kappa).det ∧
      secondOrderNonautBlockInvarianceAt M C K_mat f 0 w dw R x_k dx_k S_k Omega m kappa ∧
      (∀ x₁ : Fin 1 → ℂ, secondOrderNonautOp M C K_mat lam Omega m kappa *ᵥ x₁ =
          secondOrderNonautMatrixD M C phi lam Omega m kappa *ᵥ (fun j ↦ coeff m (S_k j)) +
            RHS_paper ↔ x₁ = ![b_paper]) ∧
      ∀ dx₁ : Fin 1 → ℂ, ¬ secondOrderNonautBlockInvarianceAt M C K_mat f 0 w dw R
          (fun _ ↦ 1 + MvPowerSeries.C b_paper * MvPowerSeries.X 0)
          (fun i ↦ MvPowerSeries.C Complex.I + MvPowerSeries.C (dx₁ i) * MvPowerSeries.X 0)
          S_k Omega m kappa := by
  intro M C K_mat lam phi f w dw R Omega kappa m S_k b_true b_paper x_k dx_k Y_paper RHS_paper
  have hreal : ∀ A : Matrix (Fin 1) (Fin 1) ℂ, star (A 0 0) = A 0 0 → A.map star = A :=
    fun A h ↦ by ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, map_apply, h]
  have hW0 : ∀ i, constantCoeff (w i) = 0 ∧ constantCoeff (dw i) = 0 := fun _ ↦ by simp [w, dw]
  have hR0 : ∀ j, constantCoeff (R j) = 0 := fun _ ↦ by simp [R]
  have hw1 : ∀ j, (fun i ↦ coeff (Finsupp.single j 1) (w i)) = phi j := fun j ↦ by
    ext i; rw [Subsingleton.elim j 0, Subsingleton.elim i 0]; simp [w, phi, coeff_X]
  have hdw1 : ∀ j, (fun i ↦ coeff (Finsupp.single j 1) (dw i)) = lam j • phi j := fun j ↦ by
    ext i; rw [Subsingleton.elim j 0, Subsingleton.elim i 0]; simp [dw, lam, phi, coeff_X]
  have hR1 : ∀ j i, coeff (Finsupp.single i 1) (R j) = if j = i then lam j else 0 := fun j i ↦ by
    rw [Subsingleton.elim j 0, Subsingleton.elim i 0]; simp [R, lam, coeff_X]
  have hshift : shiftedSpectralSum lam Omega m kappa = -1 + Complex.I := by
    simp [m, lam, Omega, kappa]
  have hne : (-1 + 2 * Complex.I : ℂ) ≠ 0 := fun h ↦ by
    have := congr_arg Complex.im h; simp at this
  have hL : secondOrderNonautOp M C K_mat lam Omega m kappa =
      Matrix.of ![![-1 + 2 * Complex.I]] := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0,
      secondOrderNonautOp_eq_quadraticPencil, quadraticPencil_apply, hshift]
    change (-1 + Complex.I) ^ 2 * 1 + (-1 + Complex.I) * 4 + 3 = -1 + 2 * Complex.I
    ring_nf; norm_num [Complex.I_sq]; ring
  have hV0 : ∀ (u : Fin 1 → MvPowerSeries (Fin 1) ℂ) (x : Fin 1 → MvPowerSeries (Fin 1) ℂ),
      secondOrderNonautV u R x S_k m = 0 := fun u x ↦ by
    ext i; rw [secondOrderNonautV_apply]; refine Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun uk huk ↦ ?_
    have hk0 : uk.2 = 0 := (Finsupp.degree_eq_zero_iff _).mp
      (by have := (Finset.mem_filter.mp huk).2; simp [m] at this; omega)
    simp [hk0, S_k]
  have hdf_eval : ∀ (b : ℂ) (dv : Fin 1 → MvPowerSeries (Fin 1) ℂ),
      (fun i : Fin 1 ↦ ∑ᶠ ab, coeff ab (f i) * ∑ idx, (ab idx : ℂ) *
        ∑ uh ∈ Finset.antidiagonal m,
          vecCompCoeff (Sum.elim w dw) (ab - Finsupp.single idx 1) uh.2 *
            coeff uh.1 (Sum.elim (fun _ ↦ 1 + MvPowerSeries.C b * MvPowerSeries.X 0) dv idx)) =
        ![2] := fun b dv ↦ by
    ext i; rw [Subsingleton.elim i 0, cons_val_zero]
    have h1 := coeff_df_mul_secondOrderForceLift_inl f
      (fun _ ↦ 1 + MvPowerSeries.C b * MvPowerSeries.X 0) dv m hW0 0
    have hsub : HasSubst (Sum.elim w dw) :=
      hasSubst_of_constantCoeff_zero (constantCoeff_sumElim_zero hW0)
    have hsub_term : MvPowerSeries.subst (Sum.elim w dw)
        (-(2 * MvPowerSeries.X (Sum.inl 0) : MvPowerSeries (Fin 1 ⊕ Fin 1) ℂ)) =
        -(2 * MvPowerSeries.X (0 : Fin 1)) := by
      rw [← substAlgHom_apply (R := ℂ) hsub, map_neg, map_mul, map_ofNat, substAlgHom_apply,
        subst_X hsub]; rfl
    have hcalc : coeff m (∑ idx' : Fin 1 ⊕ Fin 1, MvPowerSeries.subst (Sum.elim w dw)
        (pderiv idx' (secondOrderForceLift f (.inl 0))) *
          Sum.elim (fun _ ↦ 1 + MvPowerSeries.C b * MvPowerSeries.X 0) dv idx') = -2 := by
      rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one, secondOrderForceLift_inl,
        map_neg, map_neg, show pderiv (Sum.inl 0) (MvPowerSeries.X (Sum.inl 0) ^ 2 :
          MvPowerSeries (Fin 1 ⊕ Fin 1) ℂ) = 2 * MvPowerSeries.X (Sum.inl 0) by
          rw [pderiv_pow, pderiv_X_self]; ring,
        show pderiv (Sum.inr 0) (MvPowerSeries.X (Sum.inl 0) ^ 2 :
          MvPowerSeries (Fin 1 ⊕ Fin 1) ℂ) = 0 by
          rw [pderiv_pow, pderiv_X_of_ne (by decide)]; simp,
        neg_zero, ← map_zero MvPowerSeries.C, subst_C, map_zero, zero_mul, add_zero,
        hsub_term, Sum.elim_inl]
      have hexp : -(2 * MvPowerSeries.X (0 : Fin 1)) * (1 + MvPowerSeries.C b * MvPowerSeries.X 0) =
          MvPowerSeries.C (-2 : ℂ) * MvPowerSeries.X 0 +
            MvPowerSeries.C (-2 * b) * (MvPowerSeries.X 0 * MvPowerSeries.X 0) := by
        simp only [map_neg, map_mul, map_ofNat]; ring
      have hX2_m : coeff m ((MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) * MvPowerSeries.X 0) =
          0 := by
        rw [MvPowerSeries.X, monomial_mul_monomial, mul_one, ← Finsupp.single_add, coeff_monomial,
          ite_eq_right_iff]
        intro h; have := congr_arg (· 0) h; simp [m] at this
      rw [hexp, map_add, coeff_C_mul, coeff_C_mul, coeff_X, hX2_m]; simp [m]
    exact neg_inj.mp (h1.symm.trans hcalc)
  have hRHS_val : ∀ (b : ℂ) (dv : Fin 1 → MvPowerSeries (Fin 1) ℂ),
      secondOrderNonautRHS M C f 0 w dw R
        (fun _ ↦ 1 + MvPowerSeries.C b * MvPowerSeries.X 0) dv S_k lam Omega m kappa = ![-2] :=
    fun b dv ↦ by
      rw [secondOrderNonautRHS_def, secondOrderNonautY_def, hV0, hV0, mulVec_zero, mulVec_zero,
        smul_zero, add_zero, zero_add, hdf_eval b dv]
      have hg0 : (fun i : Fin 1 ↦ ∑ᶠ ab,
          coeff ab ((0 : Fin 1 → MvPowerSeries (Fin 1 ⊕ Fin 1) ℂ) i) *
            vecCompCoeff (Sum.elim w dw) ab m) = 0 := funext fun _ ↦ by simp
      rw [hg0, sub_zero, zero_sub]; ext i; rw [Subsingleton.elim i 0]; rfl
  have hRHS_paper : RHS_paper = ![2] := by
    dsimp only [RHS_paper, Y_paper, x_k]
    rw [hV0, hV0, mulVec_zero, mulVec_zero, smul_zero, add_zero, hdf_eval]
    ext i; rw [Subsingleton.elim i 0]; simp
  have hcm : ∀ (a b : ℂ), coeff m (MvPowerSeries.C a + MvPowerSeries.C b * MvPowerSeries.X 0) =
      b := fun a b ↦ by
    rw [map_add, coeff_C, coeff_C_mul, coeff_X]; simp [m]
  have hcm1 : ∀ (b : ℂ), coeff m (1 + MvPowerSeries.C b * MvPowerSeries.X 0) = b := fun b ↦ by
    simpa using hcm 1 b
  have hSm : (fun j ↦ coeff m (S_k j)) = 0 := rfl
  have hinv : secondOrderNonautBlockInvarianceAt M C K_mat f 0 w dw R x_k dx_k S_k Omega m kappa :=
    by
      rw [secondOrderNonautBlockInvarianceAt_iff C K_mat f 0 w dw R x_k dx_k S_k phi lam Omega m
        kappa (by simp [M]) hW0 hR0 hw1 hdw1 hR1, hL, hSm, mulVec_zero, zero_add]
      refine ⟨?_, ?_⟩
      · dsimp only [x_k]; rw [hRHS_val]
        ext i; rw [Subsingleton.elim i 0, mulVec, dotProduct, Fin.sum_univ_one, of_apply,
          cons_val_zero, cons_val_zero, hcm1, show b_true = (-2) * (-1 + 2 * Complex.I)⁻¹ from rfl,
          mul_comm (-2 : ℂ), ← mul_assoc, mul_inv_cancel₀ hne, one_mul]; rfl
      · rw [hV0, add_zero, hshift]; ext i; rw [Subsingleton.elim i 0]; dsimp only [x_k, dx_k]
        rw [hcm, hcm1]; simp [S_k]
  have hsol_paper : ∀ x₁ : Fin 1 → ℂ,
      secondOrderNonautOp M C K_mat lam Omega m kappa *ᵥ x₁ =
        secondOrderNonautMatrixD M C phi lam Omega m kappa *ᵥ (fun j ↦ coeff m (S_k j)) +
          RHS_paper ↔ x₁ = ![b_paper] := fun x₁ ↦ by
    rw [hL, hSm, mulVec_zero, zero_add, hRHS_paper]
    refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
    · rw [Subsingleton.elim i 0, cons_val_zero]
      have h0 : (-1 + 2 * Complex.I) * x₁ 0 = 2 := by
        simpa only [mulVec, dotProduct, Fin.sum_univ_one, of_apply, cons_val_zero] using
          congr_fun h 0
      calc x₁ 0 = ((-1 + 2 * Complex.I) * x₁ 0) * (-1 + 2 * Complex.I)⁻¹ := by
            rw [mul_comm (-1 + 2 * Complex.I), mul_assoc, mul_inv_cancel₀ hne, mul_one]
        _ = b_paper := by rw [h0]
    · rw [h, Subsingleton.elim i 0, mulVec, dotProduct, Fin.sum_univ_one, of_apply, cons_val_zero,
        cons_val_zero, cons_val_zero, show b_paper = 2 * (-1 + 2 * Complex.I)⁻¹ from rfl,
        mul_comm (2 : ℂ) (-1 + 2 * Complex.I)⁻¹, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]; rfl
  have hbad : ∀ dx₁ : Fin 1 → ℂ, ¬ secondOrderNonautBlockInvarianceAt M C K_mat f 0 w dw R
      (fun _ ↦ 1 + MvPowerSeries.C b_paper * MvPowerSeries.X 0)
      (fun i ↦ MvPowerSeries.C Complex.I + MvPowerSeries.C (dx₁ i) * MvPowerSeries.X 0)
      S_k Omega m kappa := fun dx₁ hbad_inv ↦ by
    have hhom := ((secondOrderNonautBlockInvarianceAt_iff C K_mat f 0 w dw R _ _ S_k phi lam Omega
      m kappa (by simp [M]) hW0 hR0 hw1 hdw1 hR1).mp hbad_inv).1
    have hx_eq : (fun i : Fin 1 ↦ coeff m (1 + MvPowerSeries.C b_paper * MvPowerSeries.X 0)) =
        ![b_paper] := funext fun i ↦ by rw [Subsingleton.elim i 0, hcm1, cons_val_zero]
    rw [hx_eq, hRHS_val, hL, hSm, mulVec_zero, zero_add] at hhom
    have h0 : (-1 + 2 * Complex.I) * b_paper = -2 := by
      simpa only [mulVec, dotProduct, Fin.sum_univ_one, of_apply, cons_val_zero] using
        congr_fun hhom 0
    dsimp only [b_paper] at h0
    rw [mul_comm (2 : ℂ) (-1 + 2 * Complex.I)⁻¹, ← mul_assoc, mul_inv_cancel₀ hne, one_mul] at h0
    norm_num at h0
  have hM0 : M 0 0 = 1 := rfl
  have hC0 : C 0 0 = 4 := rfl
  have hK0 : K_mat 0 0 = 3 := rfl
  exact ⟨by simp [M], hreal M (by rw [hM0]; simp), hreal C (by rw [hC0]; norm_num [map_ofNat]),
    hreal K_mat (by rw [hK0]; norm_num [map_ofNat]), by simp [lam], by norm_num,
    by ext i; rw [Subsingleton.elim i 0, mulVec, dotProduct, Fin.sum_univ_one,
         quadraticPencil_apply, hM0, hC0, hK0]; simp [lam, phi]; ring,
    by ext i; rw [Subsingleton.elim i 0, mulVec, dotProduct, Fin.sum_univ_one,
         quadraticPencil_apply, hM0, hC0, hK0]; simp; ring,
    by rw [hL, det_fin_one]; exact hne.isUnit, hinv, hsol_paper, hbad⟩

end Papers.arxiv_2307_10240
