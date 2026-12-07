module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yin, Bayu Jayawardhana, Stephan Trenn,
   "Contraction analysis of time-varying DAE systems via auxiliary ODE systems",
   arXiv:2312.06180 (v1), https://arxiv.org/abs/2312.06180. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06180.VariationalEquivalence

import Papers.arxiv_2312_06180.MatrixMeasure

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Reduced-System Contraction and Local Stability of Time-Invariant DAEs

Formalizes Section IV-B (Eq. (47), Corollary IV.2, and
Eq. (49)) of Yin, Jayawardhana, and Trenn (*Contraction analysis of time-varying DAE
systems via auxiliary ODE systems*, arXiv:2312.06180v1) under standard Lean axioms:

1. **Equilibria and exponential convergence of contracting time-invariant DAEs**:
   `TimeInvariantDAE.isSolution_const_of_isEquilibrium`,
   `TimeInvariantDAE.exp_convergence_to_equilibrium_of_isContracting`, and
   `TimeInvariantDAE.exp_convergence_to_equilibrium_of_isContractingOn`.
2. **Weighted reduced Jacobian and variational DAE decay**:
   `weightedReducedJacobian`, `hasDerivAt_transformed_reducedVariational`, and
   `reduced_and_variational_exp_decay_of_weightedReducedJacobian_lpLogNorm_le`.
3. **Nonlinear local contraction and Corollary IV.2**:
   `TimeInvariantDAE.stateWeightedReducedJacobian`, state-dependent $M(w, z)$ local $\ell^q$
   contraction and exponential convergence
   (`TimeInvariantDAE.isContractingOn_of_weightedReducedJacobian_lpLogNorm_le`,
   `TimeInvariantDAE.exp_convergence_of_weightedReducedJacobian_lpLogNorm_le`), and constant-$M$
   local contraction and exponential convergence
   (`TimeInvariantDAE.isContractingOn_of_const_weightedReducedJacobian_lpLogNorm_le`,
   `TimeInvariantDAE.exp_convergence_of_const_weightedReducedJacobian_lpLogNorm_le`).

## Main declarations

* `TimeInvariantDAE.isSolution_const_of_isEquilibrium`,
  `TimeInvariantDAE.exp_convergence_to_equilibrium_of_isContracting`,
  `TimeInvariantDAE.exp_convergence_to_equilibrium_of_isContractingOn`.
* `weightedReducedJacobian`, `hasDerivAt_transformed_reducedVariational`,
  `reduced_and_variational_exp_decay_of_weightedReducedJacobian_lpLogNorm_le`.
* `TimeInvariantDAE.stateWeightedReducedJacobian`,
  `TimeInvariantDAE.isContractingOn_of_weightedReducedJacobian_lpLogNorm_le`,
  `TimeInvariantDAE.exp_convergence_of_weightedReducedJacobian_lpLogNorm_le`,
  `TimeInvariantDAE.isContractingOn_of_const_weightedReducedJacobian_lpLogNorm_le`,
  `TimeInvariantDAE.exp_convergence_of_const_weightedReducedJacobian_lpLogNorm_le`.

## Source correspondence

* `ieeecolor.tex` (`arXiv:2312.06180v1`):
  - Time-invariant DAE (Eq. (47)) and equilibrium convergence (lines 981–988, 1008–1010) ↔
    `TimeInvariantDAE.isSolution_const_of_isEquilibrium`,
    `TimeInvariantDAE.exp_convergence_to_equilibrium_of_isContracting`,
    `TimeInvariantDAE.exp_convergence_to_equilibrium_of_isContractingOn`.
  - Variational system (Eq. (48)) and variational decay (lines 989–1009) ↔
    `weightedReducedJacobian`, `TimeInvariantDAE.stateWeightedReducedJacobian`,
    `hasDerivAt_transformed_reducedVariational`,
    `reduced_and_variational_exp_decay_of_weightedReducedJacobian_lpLogNorm_le`.
  - Corollary IV.2 (Eq. (49), lines 999–1010) ↔
    `TimeInvariantDAE.isContractingOn_of_weightedReducedJacobian_lpLogNorm_le`,
    `TimeInvariantDAE.exp_convergence_of_weightedReducedJacobian_lpLogNorm_le`,
    `TimeInvariantDAE.isContractingOn_of_const_weightedReducedJacobian_lpLogNorm_le`,
    `TimeInvariantDAE.exp_convergence_of_const_weightedReducedJacobian_lpLogNorm_le`.

## Formalization Notes

* In Corollary IV.2 and `reduced_and_variational_exp_decay_of_weightedReducedJacobian_lpLogNorm_le`,
  the uniform two-point condition bound $\|M(w_1, z_1)^{-1}\|_q \|M(w_2, z_2)\|_q \le C_M$ on
  $W \times Z$ (and two-time $\|M(t)^{-1}\|_q \|M(t_0)\|_q \le C_M$ on $[t_0, \infty)$) is stated
  explicitly (matching Theorem III.4), and $\nu(t) = -F(t)^{-1} E(t) \xi(t)$ (line 1008 omits the
  minus sign).
* General state-dependent $M(w, z)$ contraction via Proposition III.1 uses forward invariance of
  $W \times Z$ under the local $C^1$ DAE flow $(\varphi, \psi)$; for direct nonlinear local
  contraction without assuming forward invariance of homotopy trajectories, $M$ is taken constant
  and nonsingular ($\dot{M} = 0$, as in Example IV.3).
-/

public section

namespace Papers.arxiv_2312_06180

open Filter Function MeasureTheory Matrix Set
open scoped ENNReal NNReal Topology

/-! ### 1. Equilibria and exponential convergence of contracting time-invariant DAEs -/

section TimeInvariantEquilibrium
variable {n m : Type*}

/-- Every equilibrium $(w^*, z^*)$ of a time-invariant DAE system generates a constant stationary
solution $(t \mapsto w^*, t \mapsto z^*)$ on $[t_0, \infty)$. -/
theorem TimeInvariantDAE.isSolution_const_of_isEquilibrium {sys : TimeInvariantDAE n m}
    {w_eq : n → ℝ} {z_eq : m → ℝ} (heq : sys.IsEquilibrium w_eq z_eq) (t₀ : ℝ) :
    sys.toTimeVaryingDAE.IsSolution t₀ (fun _ ↦ w_eq) (fun _ ↦ z_eq) := by
  rw [TimeInvariantDAE.isEquilibrium_iff] at heq
  rw [TimeVaryingDAE.isSolution_iff]; intro t _
  refine ⟨hasDerivAt_pi.mpr fun i ↦ ?_, by rw [TimeInvariantDAE.toTimeVaryingDAE_g]; exact heq.2⟩
  rw [TimeInvariantDAE.toTimeVaryingDAE_f, heq.1, Pi.zero_apply]
  exact hasDerivAt_const t (w_eq i)

/-- **Global exponential convergence to equilibrium**: if `sys.toTimeVaryingDAE` is contracting in
$\ell^q$ from $t_0$ and $(w^*, z^*)$ is an equilibrium, every solution on $[t_0, \infty)$ converges
exponentially to $(w^*, z^*)$. -/
theorem TimeInvariantDAE.exp_convergence_to_equilibrium_of_isContracting
    [Fintype n] [Fintype m] {sys : TimeInvariantDAE n m} {q : ℝ≥0∞} {t₀ : ℝ}
    {w_eq : n → ℝ} {z_eq : m → ℝ}
    (hcontr : sys.toTimeVaryingDAE.IsContracting q t₀) (heq : sys.IsEquilibrium w_eq z_eq) :
    ∃ c > 0, ∃ α > 0, ∀ w z, sys.toTimeVaryingDAE.IsSolution t₀ w z → ∀ t ≥ t₀,
      ‖WithLp.toLp q (Sum.elim (w t - w_eq) (z t - z_eq))‖ ≤
        c * Real.exp (-α * t) * ‖WithLp.toLp q (Sum.elim (w t₀ - w_eq) (z t₀ - z_eq))‖ := by
  rw [TimeVaryingDAE.isContracting_iff] at hcontr
  obtain ⟨c, hc, α, hα, hbound⟩ := hcontr
  exact ⟨c, hc, α, hα, fun w z hwz t ht ↦ hbound w z (fun _ ↦ w_eq) (fun _ ↦ z_eq) hwz
    (sys.isSolution_const_of_isEquilibrium heq t₀) t ht⟩

/-- **Local exponential convergence to equilibrium on $W \times Z$**: if `sys.toTimeVaryingDAE` is
locally contracting on $W \times Z$ and $(w^*, z^*) \in W \times Z$ is an equilibrium, every
solution remaining in $W \times Z$ converges exponentially to $(w^*, z^*)$. -/
theorem TimeInvariantDAE.exp_convergence_to_equilibrium_of_isContractingOn
    [Fintype n] [Fintype m] {sys : TimeInvariantDAE n m} {q : ℝ≥0∞} {t₀ : ℝ}
    {W : Set (n → ℝ)} {Z : Set (m → ℝ)} {w_eq : n → ℝ} {z_eq : m → ℝ}
    (hcontr : sys.toTimeVaryingDAE.IsContractingOn q t₀ W Z)
    (heq : sys.IsEquilibrium w_eq z_eq) (hw_eq : w_eq ∈ W) (hz_eq : z_eq ∈ Z) :
    ∃ c > 0, ∃ α > 0, ∀ w z,
      sys.toTimeVaryingDAE.IsSolution t₀ w z → (∀ t ≥ t₀, w t ∈ W ∧ z t ∈ Z) → ∀ t ≥ t₀,
        ‖WithLp.toLp q (Sum.elim (w t - w_eq) (z t - z_eq))‖ ≤
          c * Real.exp (-α * t) * ‖WithLp.toLp q (Sum.elim (w t₀ - w_eq) (z t₀ - z_eq))‖ := by
  rw [TimeVaryingDAE.isContractingOn_iff] at hcontr
  obtain ⟨c, hc, α, hα, hbound⟩ := hcontr
  exact ⟨c, hc, α, hα, fun w z hwz hmem t ht ↦ hbound w z (fun _ ↦ w_eq) (fun _ ↦ z_eq) hwz hmem
    (sys.isSolution_const_of_isEquilibrium heq t₀) (fun _ _ ↦ ⟨hw_eq, hz_eq⟩) t ht⟩

end TimeInvariantEquilibrium

/-! ### 2. Weighted reduced Jacobian, variational decay, and nonlinear local contraction -/

private lemma hasDerivAt_matrix_mulVec {k l : Type*} [Fintype l]
    {M : ℝ → Matrix k l ℝ} {dM : Matrix k l ℝ} {v : ℝ → l → ℝ} {dv : l → ℝ} {t : ℝ}
    (hM : HasDerivAt M dM t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun s ↦ M s *ᵥ v s) (dM *ᵥ v t + M t *ᵥ dv) t := by
  rw [hasDerivAt_pi] at hv ⊢; intro i
  have hM_row := hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i)
  refine (HasDerivAt.fun_sum fun j _ ↦ (hM_row j).mul (hv j)).congr_deriv ?_
  simp only [Pi.add_apply, mulVec, dotProduct, Finset.sum_add_distrib]

private lemma norm_le_exp_of_pointwise_linear_logNorm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x x' : ℝ → E} {a b β : ℝ} (hab : a ≤ b)
    (hx_deriv : ∀ s ∈ Icc a b, HasDerivAt x (x' s) s) (hx'_cont : ContinuousOn x' (Icc a b))
    (hlog : ∀ s ∈ Icc a b, ∃ L : E →L[ℝ] E, x' s = L (x s) ∧ L.logNorm ≤ -β) :
    ‖x b‖ ≤ Real.exp (-β * (b - a)) * ‖x a‖ := by
  have hx_cont : ContinuousOn x (Icc a b) := fun s hs ↦
    (hx_deriv s hs).continuousAt.continuousWithinAt
  have hx_ac : AbsolutelyContinuousOnInterval x a b :=
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (s := ∅) (by simpa only [uIcc_of_le hab] using hx_cont) countable_empty
      (fun s hs ↦ hx_deriv s ⟨(min_eq_left hab ▸ hs.1.1).le, (max_eq_right hab ▸ hs.1.2).le⟩)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (hx'_cont.integrableOn_compact isCompact_Icc))
  let v : ℝ → ℝ := fun s ↦ ‖x s‖
  have hv_ac : AbsolutelyContinuousOnInterval v a b :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hx_ac
  let K : ℝ → ℝ := fun s ↦ Real.exp (β * (s - a))
  have hK_deriv : ∀ s : ℝ, HasDerivAt K (K s * β) s := fun s ↦ by
    simpa [K] using (((hasDerivAt_id s).sub_const a).const_mul β).exp
  have hK_ac : AbsolutelyContinuousOnInterval K a b :=
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (s := ∅) (fun s _ ↦ (hK_deriv s).continuousAt.continuousWithinAt) countable_empty
      (fun s _ ↦ hK_deriv s) (Continuous.intervalIntegrable (by continuity) a b)
  let Φ : ℝ → ℝ := fun s ↦ v s * K s
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ a b := hv_ac.mul hK_ac
  have hd_np : ∀ᵐ s ∂volume.restrict (Icc a b), deriv Φ s ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hv_ac.ae_differentiableAt] with s hsv hst
    have hsv_d : DifferentiableAt ℝ v s := hsv (uIcc_of_le hab ▸ hst)
    obtain ⟨L, hLx, hLβ⟩ := hlog s hst
    have hdv : deriv v s ≤ -β * v s := by
      have h1 := (ODE.deriv_norm_comp_bounds (hx_deriv s hst) hsv_d).2
      rw [hLx] at h1
      exact (h1.trans (ContinuousLinearMap.normTangentPos_apply_le_logNorm_mul_norm L (x s))).trans
        (mul_le_mul_of_nonneg_right hLβ (norm_nonneg _))
    have hdΦ : HasDerivAt Φ ((deriv v s + β * v s) * K s) s :=
      (hsv_d.hasDerivAt.mul (hK_deriv s)).congr_deriv (by ring)
    rw [hdΦ.deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_nonneg _)
  have hint_le : Φ b - Φ a ≤ 0 := by
    rw [← hΦ_ac.integral_deriv_eq_sub, ← intervalIntegral.integral_zero (a := a) (b := b)]
    exact intervalIntegral.integral_mono_ae_restrict hab hΦ_ac.intervalIntegrable_deriv
      intervalIntegrable_const hd_np
  have hvb : ‖x b‖ * Real.exp (β * (b - a)) ≤ ‖x a‖ := by
    linarith [show Φ a = ‖x a‖ by simp [Φ, v, K]]
  calc ‖x b‖ = Real.exp (-β * (b - a)) * (‖x b‖ * Real.exp (β * (b - a))) := by
        rw [mul_left_comm, ← Real.exp_add, show -β * (b - a) + β * (b - a) = 0 by ring,
          Real.exp_zero, mul_one]
    _ ≤ Real.exp (-β * (b - a)) * ‖x a‖ := mul_le_mul_of_nonneg_left hvb (Real.exp_nonneg _)

private lemma fderiv_comp_implicit_apply {n m E : Type*} [Finite n] [Finite m]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : (n → ℝ) → (m → ℝ) → E}
    {ψ : (n → ℝ) → (m → ℝ)} {w : n → ℝ}
    (hΦ : DifferentiableAt ℝ (fun p : (n → ℝ) × (m → ℝ) ↦ Φ p.1 p.2) (w, ψ w))
    (hψ : DifferentiableAt ℝ ψ w) :
    HasFDerivAt (fun w' ↦ Φ w' (ψ w'))
      (fderiv ℝ (fun w' ↦ Φ w' (ψ w)) w +
        (fderiv ℝ (fun z' ↦ Φ w z') (ψ w)).comp (fderiv ℝ ψ w)) w := by
  cases nonempty_fintype n; cases nonempty_fintype m
  let Φu : (n → ℝ) × (m → ℝ) → E := fun p ↦ Φ p.1 p.2
  let ι₁ := ContinuousLinearMap.inl ℝ (n → ℝ) (m → ℝ)
  let ι₂ := ContinuousLinearMap.inr ℝ (n → ℝ) (m → ℝ)
  have hΦw_d := HasFDerivAt.comp w (g := Φu) hΦ.hasFDerivAt
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) w (ψ w))
  have hΦw : fderiv ℝ (fun w' ↦ Φ w' (ψ w)) w = (fderiv ℝ Φu (w, ψ w)).comp ι₁ := hΦw_d.fderiv
  have hΦz_d := HasFDerivAt.comp (ψ w) (g := Φu) hΦ.hasFDerivAt
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) w (ψ w))
  have hΦz : fderiv ℝ (fun z' ↦ Φ w z') (ψ w) = (fderiv ℝ Φu (w, ψ w)).comp ι₂ := hΦz_d.fderiv
  have hpair : HasFDerivAt (fun w' : n → ℝ ↦ (w', ψ w'))
      ((ContinuousLinearMap.id ℝ (n → ℝ)).prod (fderiv ℝ ψ w)) w :=
    (hasFDerivAt_id w).prodMk hψ.hasFDerivAt
  refine (HasFDerivAt.comp w hΦ.hasFDerivAt hpair).congr_fderiv ?_
  ext v; rw [hΦw, hΦz]
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, ι₁, ι₂, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ← map_add]
  congr 1; ext <;> simp

section WeightedReducedJacobian
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The **weighted reduced Jacobian matrix**
$J_M(t) = \dot{M}(t) M(t)^{-1} + M(t)(A(t) - B(t) F(t)^{-1} E(t)) M(t)^{-1}$. -/
noncomputable def weightedReducedJacobian (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (E : ℝ → Matrix m n ℝ) (F : ℝ → Matrix m m ℝ) (M dM : ℝ → Matrix n n ℝ) (t : ℝ) :
    Matrix n n ℝ :=
  dM t * (M t)⁻¹ + M t * reducedVariationalMatrix A B E F t * (M t)⁻¹

/-- Definitional unfolding of `weightedReducedJacobian`. -/
theorem weightedReducedJacobian_def (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (E : ℝ → Matrix m n ℝ) (F : ℝ → Matrix m m ℝ) (M dM : ℝ → Matrix n n ℝ) :
    weightedReducedJacobian A B E F M dM = fun t ↦
      dM t * (M t)⁻¹ + M t * reducedVariationalMatrix A B E F t * (M t)⁻¹ := by rfl

@[simp, grind =]
theorem weightedReducedJacobian_apply (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (E : ℝ → Matrix m n ℝ) (F : ℝ → Matrix m m ℝ) (M dM : ℝ → Matrix n n ℝ) (t : ℝ) :
    weightedReducedJacobian A B E F M dM t =
      dM t * (M t)⁻¹ + M t * reducedVariationalMatrix A B E F t * (M t)⁻¹ := by rfl

/-- Along any solution $(\xi, \nu)$ of the variational DAE with invertible $F(t)$ and
differentiable invertible $M(t)$, $\eta(t) = M(t)\xi(t)$ solves $\dot{\eta}(t) = J_M(t)\eta(t)$. -/
theorem hasDerivAt_transformed_reducedVariational
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {E : ℝ → Matrix m n ℝ} {F : ℝ → Matrix m m ℝ}
    {M dM : ℝ → Matrix n n ℝ} {t₀ : ℝ} {ξ : ℝ → n → ℝ} {ν : ℝ → m → ℝ}
    (hsol : IsVariationalDAESolution A B E F t₀ ξ ν) (hF : ∀ t ≥ t₀, IsUnit (F t).det)
    (hM_unit : ∀ t ≥ t₀, IsUnit (M t).det) (hM_deriv : ∀ t ≥ t₀, HasDerivAt M (dM t) t) :
    ∀ t ≥ t₀, HasDerivAt (fun s ↦ M s *ᵥ ξ s)
      (weightedReducedJacobian A B E F M dM t *ᵥ (M t *ᵥ ξ t)) t := by
  intro t ht
  have hξ := hasDerivAt_reducedVariational_of_isVariationalDAESolution hsol hF t ht
  refine (hasDerivAt_matrix_mulVec (hM_deriv t ht) hξ).congr_deriv ?_
  symm
  rw [weightedReducedJacobian_apply, mulVec_mulVec, add_mul, Matrix.mul_assoc (dM t),
    Matrix.mul_assoc (M t * reducedVariationalMatrix A B E F t), nonsing_inv_mul _ (hM_unit t ht),
    Matrix.mul_one, Matrix.mul_one, add_mulVec, mulVec_mulVec]

/-- **Reduced and full variational DAE exponential decay from the weighted reduced Jacobian**:
if $\mu_q(J_M(t)) \le -\beta$, $\|M(t)^{-1}\|_q \|M(t_0)\|_q \le C_M$, and
$\|F(t)^{-1} E(t)\|_q \le K_{\mathrm{alg}}$ on $[t_0, \infty)$, then both $\xi(t)$ and
$(\xi(t), \nu(t))$ decay exponentially at rate $\beta$. -/
theorem reduced_and_variational_exp_decay_of_weightedReducedJacobian_lpLogNorm_le
    (q : ℝ≥0∞) [Fact (1 ≤ q)] {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {E : ℝ → Matrix m n ℝ} {F : ℝ → Matrix m m ℝ} {M dM : ℝ → Matrix n n ℝ}
    {t₀ β C_M K_alg : ℝ} {ξ : ℝ → n → ℝ} {ν : ℝ → m → ℝ}
    (hsol : IsVariationalDAESolution A B E F t₀ ξ ν) (hF : ∀ t ≥ t₀, IsUnit (F t).det)
    (hM_unit : ∀ t ≥ t₀, IsUnit (M t).det) (hM_deriv : ∀ t ≥ t₀, HasDerivAt M (dM t) t)
    (hJ_cont : ContinuousOn (weightedReducedJacobian A B E F M dM) (Ici t₀))
    (hJ_log : ∀ t ≥ t₀, Matrix.lpLogNorm q (weightedReducedJacobian A B E F M dM t) ≤ -β)
    (hM_cond : ∀ t ≥ t₀, ‖Matrix.toLpCLM q (M t)⁻¹‖ * ‖Matrix.toLpCLM q (M t₀)‖ ≤ C_M)
    (hK_alg : ∀ t ≥ t₀, ‖(Matrix.toLpLin q q ((F t)⁻¹ * E t)).toContinuousLinearMap‖ ≤ K_alg) :
    ∀ t ≥ t₀,
      ‖WithLp.toLp q (ξ t)‖ ≤ C_M * Real.exp (-β * (t - t₀)) * ‖WithLp.toLp q (ξ t₀)‖ ∧
      ‖WithLp.toLp q (Sum.elim (ξ t) (ν t))‖ ≤
        C_M * (1 + K_alg) * Real.exp (-β * (t - t₀)) *
          ‖WithLp.toLp q (Sum.elim (ξ t₀) (ν t₀))‖ := by
  intro t ht
  let J := weightedReducedJacobian A B E F M dM
  let z : ℝ → WithLp q (n → ℝ) := fun s ↦ WithLp.toLp q (M s *ᵥ ξ s)
  let e := (PiLp.continuousLinearEquiv q ℝ (fun _ : n ↦ ℝ)).symm
  have hz_deriv : ∀ s ∈ Icc t₀ t, HasDerivAt z (Matrix.toLpCLM q (J s) (z s)) s := fun s hs ↦
    (e.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_transformed_reducedVariational hsol hF hM_unit hM_deriv s hs.1)).congr_deriv
      (Matrix.toLpCLM_apply q (J s) (z s)).symm
  have hz_cont : ContinuousOn z (Icc t₀ t) := fun s hs ↦
    (hz_deriv s hs).continuousAt.continuousWithinAt
  have hA_cont : ContinuousOn (fun s ↦ Matrix.toLpCLM q (J s)) (Icc t₀ t) :=
    (Matrix.continuous_toLpCLM q).comp_continuousOn (hJ_cont.mono Icc_subset_Ici_self)
  have hz'_cont : ContinuousOn (fun s ↦ Matrix.toLpCLM q (J s) (z s)) (Icc t₀ t) :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn (hA_cont.prodMk hz_cont)
  have hdini2 : ‖z t‖ ≤ Real.exp (-β * (t - t₀)) * ‖z t₀‖ :=
    norm_le_exp_of_pointwise_linear_logNorm_le ht hz_deriv hz'_cont fun s hs ↦
      ⟨Matrix.toLpCLM q (J s), rfl, by rw [← Matrix.lpLogNorm_def]; exact hJ_log s hs.1⟩
  let x : ℝ → WithLp q (n → ℝ) := fun s ↦ WithLp.toLp q (ξ s)
  have hzx : ∀ s, z s = Matrix.toLpCLM q (M s) (x s) := fun s ↦
    (Matrix.toLpCLM_apply q (M s) (x s)).symm
  have hxt : x t = Matrix.toLpCLM q (M t)⁻¹ (z t) := by
    rw [hzx t]; change x t = (Matrix.toLpCLM q (M t)⁻¹ ∘L Matrix.toLpCLM q (M t)) (x t)
    rw [← Matrix.toLpCLM_mul, nonsing_inv_mul _ (hM_unit t ht), Matrix.toLpCLM_one,
      one_apply_eq_self]
  have hzt₀ : ‖z t₀‖ ≤ ‖Matrix.toLpCLM q (M t₀)‖ * ‖x t₀‖ := by
    rw [hzx t₀]; exact (Matrix.toLpCLM q (M t₀)).le_opNorm (x t₀)
  have hξ_decay : ‖x t‖ ≤ C_M * Real.exp (-β * (t - t₀)) * ‖x t₀‖ := by
    calc ‖x t‖ = ‖Matrix.toLpCLM q (M t)⁻¹ (z t)‖ := by rw [hxt]
      _ ≤ ‖Matrix.toLpCLM q (M t)⁻¹‖ * (Real.exp (-β * (t - t₀)) * ‖z t₀‖) :=
          ((Matrix.toLpCLM q (M t)⁻¹).le_opNorm (z t)).trans
            (mul_le_mul_of_nonneg_left hdini2 (norm_nonneg _))
      _ ≤ (‖Matrix.toLpCLM q (M t)⁻¹‖ * ‖Matrix.toLpCLM q (M t₀)‖) *
            (Real.exp (-β * (t - t₀)) * ‖x t₀‖) := by
          have := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hzt₀ (Real.exp_nonneg (-β * (t - t₀))))
            (norm_nonneg (Matrix.toLpCLM q (M t)⁻¹))
          linarith
      _ ≤ C_M * Real.exp (-β * (t - t₀)) * ‖x t₀‖ := by
          have := mul_le_mul_of_nonneg_right (hM_cond t ht)
            (mul_nonneg (Real.exp_nonneg (-β * (t - t₀))) (norm_nonneg (x t₀)))
          linarith
  refine ⟨hξ_decay, ?_⟩
  let S_t := (Matrix.toLpLin q q ((F t)⁻¹ * E t)).toContinuousLinearMap
  have hν_eq : WithLp.toLp q (ν t) = -(S_t (x t)) := by
    have halg := algebraic_eq_of_isVariationalDAESolution hsol hF t ht
    ext j; simp [S_t, x, halg, Matrix.toLpLin_apply, mulVec_mulVec, neg_mulVec]
  have hν_bound : ‖WithLp.toLp q (ν t)‖ ≤ K_alg * ‖x t‖ := by
    rw [hν_eq, norm_neg]
    exact (S_t.le_opNorm (x t)).trans (mul_le_mul_of_nonneg_right (hK_alg t ht) (norm_nonneg _))
  have hK_nn : 0 ≤ K_alg := (norm_nonneg S_t).trans (hK_alg t ht)
  have hCM_nn : 0 ≤ C_M := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hM_cond t ht)
  have hinit_le := norm_toLp_left_le_norm_toLp_sumElim q (ξ t₀) (ν t₀)
  calc ‖WithLp.toLp q (Sum.elim (ξ t) (ν t))‖
    _ ≤ ‖x t‖ + ‖WithLp.toLp q (ν t)‖ := norm_toLp_sumElim_le_add q (ξ t) (ν t)
    _ ≤ C_M * (1 + K_alg) * Real.exp (-β * (t - t₀)) * ‖WithLp.toLp q (ξ t₀)‖ := by
        dsimp only [x] at hξ_decay hν_bound
        nlinarith [mul_le_mul_of_nonneg_left hξ_decay (show 0 ≤ 1 + K_alg by linarith)]
    _ ≤ C_M * (1 + K_alg) * Real.exp (-β * (t - t₀)) *
          ‖WithLp.toLp q (Sum.elim (ξ t₀) (ν t₀))‖ :=
        mul_le_mul_of_nonneg_left hinit_le
          (mul_nonneg (mul_nonneg hCM_nn (add_nonneg zero_le_one hK_nn)) (Real.exp_nonneg _))

private lemma implicit_fderiv_and_reduced_deriv
    {sys : TimeInvariantDAE n m} {U : Set (n → ℝ)} {ψ : (n → ℝ) → (m → ℝ)} {w : n → ℝ}
    (hU : IsOpen U) (hwU : w ∈ U) (hψ_diff : DifferentiableAt ℝ ψ w)
    (hψ_zero : ∀ w' ∈ U, sys.g w' (ψ w') = 0)
    (hf_diff : DifferentiableAt ℝ (fun p : (n → ℝ) × (m → ℝ) ↦ sys.f p.1 p.2) (w, ψ w))
    (hg_diff : DifferentiableAt ℝ (fun p : (n → ℝ) × (m → ℝ) ↦ sys.g p.1 p.2) (w, ψ w))
    (hGz_unit : IsUnit (sys.toTimeVaryingDAE.jacGz 0 w (ψ w)).det) :
    (∀ v : n → ℝ,
      fderiv ℝ ψ w v =
        -((sys.toTimeVaryingDAE.jacGz 0 w (ψ w))⁻¹ * sys.toTimeVaryingDAE.jacGw 0 w (ψ w)) *ᵥ v) ∧
    HasFDerivAt (fun w' ↦ sys.f w' (ψ w')) ((Matrix.toLin'
      (sys.toTimeVaryingDAE.jacFw 0 w (ψ w) - sys.toTimeVaryingDAE.jacFz 0 w (ψ w) *
        (sys.toTimeVaryingDAE.jacGz 0 w (ψ w))⁻¹ *
        sys.toTimeVaryingDAE.jacGw 0 w (ψ w))).toContinuousLinearMap) w := by
  have hg_zero : HasFDerivAt (fun w' ↦ sys.g w' (ψ w')) (0 : (n → ℝ) →L[ℝ] (m → ℝ)) w :=
    (hasFDerivAt_const (0 : m → ℝ) w).congr_of_eventuallyEq
      (by filter_upwards [hU.mem_nhds hwU] with w' hw' using hψ_zero w' hw')
  have hg_eq := (fderiv_comp_implicit_apply hg_diff hψ_diff).unique hg_zero
  have hψ_vec : ∀ v : n → ℝ, fderiv ℝ ψ w v =
      -((sys.toTimeVaryingDAE.jacGz 0 w (ψ w))⁻¹ * sys.toTimeVaryingDAE.jacGw 0 w (ψ w)) *ᵥ v :=
    fun v ↦ by
      have hv0 := ContinuousLinearMap.ext_iff.mp hg_eq v
      simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply] at hv0
      have hGw : fderiv ℝ (fun w' ↦ sys.g w' (ψ w)) w v =
          sys.toTimeVaryingDAE.jacGw 0 w (ψ w) *ᵥ v := by
        rw [TimeVaryingDAE.jacGw_def]; simp_rw [TimeInvariantDAE.toTimeVaryingDAE_g]
        exact (LinearMap.toMatrix'_mulVec _ v).symm
      have hGz : fderiv ℝ (fun z' ↦ sys.g w z') (ψ w) (fderiv ℝ ψ w v) =
          sys.toTimeVaryingDAE.jacGz 0 w (ψ w) *ᵥ (fderiv ℝ ψ w v) := by
        rw [TimeVaryingDAE.jacGz_def]; simp_rw [TimeInvariantDAE.toTimeVaryingDAE_g]
        exact (LinearMap.toMatrix'_mulVec _ _).symm
      rw [hGw, hGz] at hv0
      have hmul := congrArg ((sys.toTimeVaryingDAE.jacGz 0 w (ψ w))⁻¹ *ᵥ ·)
        (eq_neg_of_add_eq_zero_right hv0)
      rwa [mulVec_mulVec, nonsing_inv_mul _ hGz_unit, one_mulVec, mulVec_neg,
        mulVec_mulVec, ← neg_mulVec] at hmul
  refine ⟨hψ_vec, (fderiv_comp_implicit_apply hf_diff hψ_diff).congr_fderiv ?_⟩
  ext v i
  have hFw : fderiv ℝ (fun w' ↦ sys.f w' (ψ w)) w v =
      sys.toTimeVaryingDAE.jacFw 0 w (ψ w) *ᵥ v := by
    rw [TimeVaryingDAE.jacFw_def]; simp_rw [TimeInvariantDAE.toTimeVaryingDAE_f]
    exact (LinearMap.toMatrix'_mulVec _ v).symm
  have hFz : fderiv ℝ (fun z' ↦ sys.f w z') (ψ w) (fderiv ℝ ψ w v) =
      sys.toTimeVaryingDAE.jacFz 0 w (ψ w) *ᵥ (fderiv ℝ ψ w v) := by
    rw [TimeVaryingDAE.jacFz_def]; simp_rw [TimeInvariantDAE.toTimeVaryingDAE_f]
    exact (LinearMap.toMatrix'_mulVec _ _).symm
  simp only [add_apply, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    toLin'_apply]
  rw [hFw, hFz, hψ_vec v, sub_mulVec, neg_mulVec, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc,
    sub_eq_add_neg]

/-- **Nonlinear local contraction on $W \times Z$ under a constant invertible weighting matrix
$M$**: if $W \subseteq U$ is convex with $U$ open, $\psi : \mathbb{R}^n \to \mathbb{R}^m$ uniquely
resolves $g(w, z) = 0$ on $W \times Z$, $\|(G_z)^{-1} G_w\|_q \le K_{\mathrm{alg}}$, and
$\mu_q(M A_{\mathrm{red}}(w, z) M^{-1}) \le -\beta < 0$ on $W \times Z$ for invertible $M$, then
`sys.toTimeVaryingDAE` is locally contracting on $W \times Z$ in $\ell^q$. -/
theorem TimeInvariantDAE.isContractingOn_of_const_weightedReducedJacobian_lpLogNorm_le
    {sys : TimeInvariantDAE n m} (q : ℝ≥0∞) [Fact (1 ≤ q)] (t₀ : ℝ)
    {W U : Set (n → ℝ)} {Z : Set (m → ℝ)} {ψ : (n → ℝ) → (m → ℝ)} {M : Matrix n n ℝ} {β K_alg : ℝ}
    (hW_conv : Convex ℝ W) (hU_open : IsOpen U) (hWU : W ⊆ U)
    (hψ_diff : ∀ w ∈ W, DifferentiableAt ℝ ψ w) (hψ_mem : ∀ w ∈ W, ψ w ∈ Z)
    (hψ_zero : ∀ w ∈ U, sys.g w (ψ w) = 0) (hψ_unique : ∀ w ∈ W, ∀ z ∈ Z, sys.g w z = 0 → z = ψ w)
    (hf_diff : ∀ w ∈ W, DifferentiableAt ℝ (fun p : (n → ℝ) × (m → ℝ) ↦ sys.f p.1 p.2) (w, ψ w))
    (hg_diff : ∀ w ∈ W, DifferentiableAt ℝ (fun p : (n → ℝ) × (m → ℝ) ↦ sys.g p.1 p.2) (w, ψ w))
    (hGz_unit : ∀ w ∈ W, ∀ z ∈ Z, IsUnit (sys.toTimeVaryingDAE.jacGz 0 w z).det)
    (hAred_cont : ContinuousOn (fun p : (n → ℝ) × (m → ℝ) ↦ sys.toTimeVaryingDAE.jacFw 0 p.1 p.2 -
      sys.toTimeVaryingDAE.jacFz 0 p.1 p.2 * (sys.toTimeVaryingDAE.jacGz 0 p.1 p.2)⁻¹ *
        sys.toTimeVaryingDAE.jacGw 0 p.1 p.2) (W ×ˢ Z))
    (hM_unit : IsUnit M.det) (hβ : 0 < β)
    (hJ_log : ∀ w ∈ W, ∀ z ∈ Z, Matrix.lpLogNorm q (M * (sys.toTimeVaryingDAE.jacFw 0 w z -
      sys.toTimeVaryingDAE.jacFz 0 w z * (sys.toTimeVaryingDAE.jacGz 0 w z)⁻¹ *
        sys.toTimeVaryingDAE.jacGw 0 w z) * M⁻¹) ≤ -β)
    (hK_alg : ∀ w ∈ W, ∀ z ∈ Z, ‖(Matrix.toLpLin q q ((sys.toTimeVaryingDAE.jacGz 0 w z)⁻¹ *
      sys.toTimeVaryingDAE.jacGw 0 w z)).toContinuousLinearMap‖ ≤ K_alg) :
    sys.toTimeVaryingDAE.IsContractingOn q t₀ W Z := by
  rw [TimeVaryingDAE.isContractingOn_iff]
  let K₀ : ℝ := max K_alg 0
  let C_M : ℝ := ‖Matrix.toLpCLM q M⁻¹‖ * ‖Matrix.toLpCLM q M‖
  let C₀ : ℝ := max (C_M * (1 + K₀)) 1
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨C₀ * Real.exp (β * t₀), mul_pos hC₀_pos (Real.exp_pos _), β, hβ,
    fun w₁ z₁ w₂ z₂ hsol₁ hmem₁ hsol₂ hmem₂ t ht ↦ ?_⟩
  rw [TimeVaryingDAE.isSolution_iff] at hsol₁ hsol₂
  let h : (n → ℝ) → (n → ℝ) := fun w ↦ sys.f w (ψ w)
  let Ared : (n → ℝ) × (m → ℝ) → Matrix n n ℝ := fun p ↦ sys.toTimeVaryingDAE.jacFw 0 p.1 p.2 -
    sys.toTimeVaryingDAE.jacFz 0 p.1 p.2 * (sys.toTimeVaryingDAE.jacGz 0 p.1 p.2)⁻¹ *
      sys.toTimeVaryingDAE.jacGw 0 p.1 p.2
  have hψ_cont : ContinuousOn ψ W := fun w hw ↦ (hψ_diff w hw).continuousAt.continuousWithinAt
  have hz₁_eq : ∀ s ≥ t₀, z₁ s = ψ (w₁ s) := fun s hs ↦
    hψ_unique (w₁ s) (hmem₁ s hs).1 (z₁ s) (hmem₁ s hs).2 (by simpa using (hsol₁ s hs).2)
  have hz₂_eq : ∀ s ≥ t₀, z₂ s = ψ (w₂ s) := fun s hs ↦
    hψ_unique (w₂ s) (hmem₂ s hs).1 (z₂ s) (hmem₂ s hs).2 (by simpa using (hsol₂ s hs).2)
  let e_n := (PiLp.continuousLinearEquiv q ℝ (fun _ : n ↦ ℝ)).symm
  let e_m := (PiLp.continuousLinearEquiv q ℝ (fun _ : m ↦ ℝ)).symm
  let η : ℝ → WithLp q (n → ℝ) := fun s ↦ WithLp.toLp q (M *ᵥ (w₁ s - w₂ s))
  let η' : ℝ → WithLp q (n → ℝ) := fun s ↦ WithLp.toLp q (M *ᵥ (h (w₁ s) - h (w₂ s)))
  have hη_deriv : ∀ s ∈ Icc t₀ t, HasDerivAt η (η' s) s := fun s hs ↦ by
    have hw₁_d : HasDerivAt w₁ (h (w₁ s)) s := by
      have hd := (hsol₁ s hs.1).1; rwa [TimeInvariantDAE.toTimeVaryingDAE_f, hz₁_eq s hs.1] at hd
    have hw₂_d : HasDerivAt w₂ (h (w₂ s)) s := by
      have hd := (hsol₂ s hs.1).1; rwa [TimeInvariantDAE.toTimeVaryingDAE_f, hz₂_eq s hs.1] at hd
    have hM_const : HasDerivAt (fun _ : ℝ ↦ M) (0 : Matrix n n ℝ) s :=
      hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hasDerivAt_const s (M i j)
    exact e_n.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_matrix_mulVec hM_const (hw₁_d.sub hw₂_d)).congr_deriv (by simp))
  have h_cont : ContinuousOn h W := fun w hw ↦
    (implicit_fderiv_and_reduced_deriv hU_open (hWU hw) (hψ_diff w hw) hψ_zero (hf_diff w hw)
      (hg_diff w hw) (hGz_unit w hw (ψ w) (hψ_mem w hw))).2.continuousAt.continuousWithinAt
  have hw₁_cont : ContinuousOn w₁ (Icc t₀ t) := fun s hs ↦
    (hsol₁ s hs.1).1.continuousAt.continuousWithinAt
  have hw₂_cont : ContinuousOn w₂ (Icc t₀ t) := fun s hs ↦
    (hsol₂ s hs.1).1.continuousAt.continuousWithinAt
  have hη'_cont : ContinuousOn η' (Icc t₀ t) := by
    have hh₁ := h_cont.comp hw₁_cont fun s hs ↦ (hmem₁ s hs.1).1
    have hh₂ := h_cont.comp hw₂_cont fun s hs ↦ (hmem₂ s hs.1).1
    have hM_clm : Continuous (fun v : n → ℝ ↦ WithLp.toLp q (M *ᵥ v)) :=
      ((Matrix.toLpCLM q M).continuous.comp e_n.continuous).congr fun v ↦ by
        simp [e_n, Matrix.toLpCLM_apply]
    exact hM_clm.comp_continuousOn (hh₁.sub hh₂)
  have hη_log : ∀ τ ∈ Icc t₀ t,
      ∃ L : WithLp q (n → ℝ) →L[ℝ] WithLp q (n → ℝ), η' τ = L (η τ) ∧ L.logNorm ≤ -β := by
    intro τ hτ
    let γ : ℝ → n → ℝ := fun r ↦ (1 - r) • w₂ τ + r • w₁ τ
    have hγ_mem : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ W := fun r hr ↦
      hW_conv (hmem₂ τ hτ.1).1 (hmem₁ τ hτ.1).1 (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
    have hγ_deriv : ∀ r : ℝ, HasDerivAt γ (w₁ τ - w₂ τ) r := fun r ↦ hasDerivAt_pi.mpr fun i ↦
      ((((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).mul_const (w₂ τ i)).add
        ((hasDerivAt_id r).mul_const (w₁ τ i))).congr_deriv (by simp [Pi.sub_apply]; ring)
    have hγ_cont : Continuous γ := ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
    let J_seg : ℝ → Matrix n n ℝ := fun r ↦ M * Ared (γ r, ψ (γ r)) * M⁻¹
    let Φ_seg : ℝ → WithLp q (n → ℝ) →L[ℝ] WithLp q (n → ℝ) := fun r ↦ Matrix.toLpCLM q (J_seg r)
    have hJ_seg_cont : ContinuousOn J_seg (Icc 0 1) := by
      have hpair_cont := hγ_cont.continuousOn.prodMk (hψ_cont.comp hγ_cont.continuousOn hγ_mem)
      have hA_seg := hAred_cont.comp hpair_cont fun r hr ↦ ⟨hγ_mem r hr, hψ_mem _ (hγ_mem r hr)⟩
      exact (continuousOn_const.mul hA_seg).mul continuousOn_const
    have hΦ_cont : ContinuousOn Φ_seg (Icc 0 1) :=
      (Matrix.continuous_toLpCLM q).comp_continuousOn hJ_seg_cont
    have hΦ_int : IntervalIntegrable Φ_seg volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        (hΦ_cont.integrableOn_compact isCompact_Icc)
    let L : WithLp q (n → ℝ) →L[ℝ] WithLp q (n → ℝ) := ∫ r in (0 : ℝ)..1, Φ_seg r
    refine ⟨L, ?_, ?_⟩
    · let g_seg : ℝ → WithLp q (n → ℝ) := fun r ↦ WithLp.toLp q (M *ᵥ h (γ r))
      have hg_seg_deriv : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt g_seg (Φ_seg r (η τ)) r := by
        intro r hr; have hw_r := hγ_mem r (by rwa [uIcc_of_le zero_le_one] at hr)
        have hh_fderiv := (implicit_fderiv_and_reduced_deriv hU_open (hWU hw_r)
          (hψ_diff (γ r) hw_r) hψ_zero (hf_diff (γ r) hw_r) (hg_diff (γ r) hw_r)
          (hGz_unit (γ r) hw_r (ψ (γ r)) (hψ_mem (γ r) hw_r))).2
        have hh_d : HasDerivAt (fun u ↦ h (γ u)) (Ared (γ r, ψ (γ r)) *ᵥ (w₁ τ - w₂ τ)) r :=
          (hh_fderiv.comp_hasDerivAt r (hγ_deriv r)).congr_deriv rfl
        have hM_const : HasDerivAt (fun _ : ℝ ↦ M) (0 : Matrix n n ℝ) r :=
          hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hasDerivAt_const r (M i j)
        have hMh_d := (hasDerivAt_matrix_mulVec hM_const hh_d).congr_deriv
          (by rw [zero_mulVec, zero_add])
        refine (e_n.hasFDerivAt.comp_hasDerivAt r hMh_d).congr_deriv ?_
        simp only [Φ_seg, J_seg, η, e_n, Matrix.toLpCLM_apply]
        change WithLp.toLp q (M *ᵥ (Ared (γ r, ψ (γ r)) *ᵥ (w₁ τ - w₂ τ))) = _
        congr 1; rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc (M * Ared (γ r, ψ (γ r))),
          nonsing_inv_mul _ hM_unit, Matrix.mul_one]
      have hg_app_int : IntervalIntegrable (fun r ↦ Φ_seg r (η τ)) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
          (((ContinuousLinearMap.apply ℝ (WithLp q (n → ℝ)) (η τ)).continuous.comp_continuousOn
            hΦ_cont).integrableOn_compact isCompact_Icc)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_seg_deriv hg_app_int
      have hsub : g_seg 1 - g_seg 0 = η' τ := by ext i; simp [g_seg, γ, η', mulVec_sub]
      rw [← hsub, ← hftc, ← ContinuousLinearMap.intervalIntegral_apply hΦ_int (η τ)]
    · calc L.logNorm
        _ ≤ ∫ r in (0 : ℝ)..1, (Φ_seg r).logNorm :=
            ContinuousLinearMap.logNorm_intervalIntegral_zero_one_le hΦ_int
        _ ≤ ∫ _ in (0 : ℝ)..1, (-β) := intervalIntegral.integral_mono_on zero_le_one
            (ContinuousLinearMap.intervalIntegrable_logNorm_comp hΦ_int) intervalIntegrable_const
            fun r hr ↦ by
              rw [← Matrix.lpLogNorm_def]
              exact hJ_log (γ r) (hγ_mem r hr) (ψ (γ r)) (hψ_mem (γ r) (hγ_mem r hr))
        _ = -β := by simp
  have hη_decay := norm_le_exp_of_pointwise_linear_logNorm_le ht hη_deriv hη'_cont hη_log
  let Δw : ℝ → WithLp q (n → ℝ) := fun s ↦ WithLp.toLp q (w₁ s - w₂ s)
  have hη_eq : ∀ s, η s = Matrix.toLpCLM q M (Δw s) := fun s ↦
    (Matrix.toLpCLM_apply q M (Δw s)).symm
  have hΔw_t : Δw t = Matrix.toLpCLM q M⁻¹ (η t) := by
    rw [hη_eq t]; change Δw t = (Matrix.toLpCLM q M⁻¹ ∘L Matrix.toLpCLM q M) (Δw t)
    rw [← Matrix.toLpCLM_mul, nonsing_inv_mul _ hM_unit, Matrix.toLpCLM_one, one_apply_eq_self]
  have hη_t₀ : ‖η t₀‖ ≤ ‖Matrix.toLpCLM q M‖ * ‖Δw t₀‖ := by
    rw [hη_eq t₀]; exact (Matrix.toLpCLM q M).le_opNorm (Δw t₀)
  have hΔw_decay : ‖Δw t‖ ≤ C_M * Real.exp (-β * (t - t₀)) * ‖Δw t₀‖ := by
    calc ‖Δw t‖ = ‖Matrix.toLpCLM q M⁻¹ (η t)‖ := by rw [hΔw_t]
      _ ≤ ‖Matrix.toLpCLM q M⁻¹‖ * (Real.exp (-β * (t - t₀)) * ‖η t₀‖) :=
          ((Matrix.toLpCLM q M⁻¹).le_opNorm (η t)).trans
            (mul_le_mul_of_nonneg_left hη_decay (norm_nonneg _))
      _ ≤ C_M * Real.exp (-β * (t - t₀)) * ‖Δw t₀‖ := by
          have := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hη_t₀ (Real.exp_nonneg (-β * (t - t₀))))
            (norm_nonneg (Matrix.toLpCLM q M⁻¹))
          dsimp only [C_M]; linarith
  let ψ_lp : WithLp q (n → ℝ) → WithLp q (m → ℝ) := fun x ↦ e_m (ψ (e_n.symm x))
  let W_lp : Set (WithLp q (n → ℝ)) := e_n.symm ⁻¹' W
  have hW_lp_conv : Convex ℝ W_lp := hW_conv.linear_preimage e_n.symm.toLinearMap
  have hψ_lp_fderiv : ∀ x ∈ W_lp, HasFDerivAt ψ_lp
      (-(Matrix.toLpLin q q ((sys.toTimeVaryingDAE.jacGz 0 (e_n.symm x) (ψ (e_n.symm x)))⁻¹ *
        sys.toTimeVaryingDAE.jacGw 0 (e_n.symm x) (ψ (e_n.symm x)))).toContinuousLinearMap) x := by
    intro x hx; have hψ_x := hψ_diff (e_n.symm x) hx
    refine (e_m.hasFDerivAt.comp x (hψ_x.hasFDerivAt.comp x e_n.symm.hasFDerivAt)).congr_fderiv ?_
    have hvec := (implicit_fderiv_and_reduced_deriv hU_open (hWU hx) hψ_x hψ_zero
      (hf_diff (e_n.symm x) hx) (hg_diff (e_n.symm x) hx)
      (hGz_unit (e_n.symm x) hx (ψ (e_n.symm x)) (hψ_mem (e_n.symm x) hx))).1
    ext v j
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, neg_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, PiLp.neg_apply]
    simpa [e_m, e_n, PiLp.coe_continuousLinearEquiv, neg_mulVec, Pi.neg_apply] using
      congrFun (hvec v.ofLp) j
  have hψ_lp_diff : ∀ x ∈ W_lp, DifferentiableAt ℝ ψ_lp x := fun x hx ↦
    (hψ_lp_fderiv x hx).differentiableAt
  have hψ_lp_bound : ∀ x ∈ W_lp, ‖fderiv ℝ ψ_lp x‖ ≤ K₀ := fun x hx ↦ by
    rw [(hψ_lp_fderiv x hx).fderiv, norm_neg]
    exact (hK_alg (e_n.symm x) hx (ψ (e_n.symm x)) (hψ_mem (e_n.symm x) hx)).trans
      (le_max_left K_alg 0)
  have hz_diff_le : ‖WithLp.toLp q (z₁ t - z₂ t)‖ ≤ K₀ * ‖Δw t‖ := by
    rw [hz₁_eq t ht, hz₂_eq t ht]
    have hlip := hW_lp_conv.norm_image_sub_le_of_norm_fderiv_le hψ_lp_diff hψ_lp_bound
      (by simpa [W_lp, e_n, PiLp.coe_continuousLinearEquiv] using (hmem₂ t ht).1)
      (by simpa [W_lp, e_n, PiLp.coe_continuousLinearEquiv] using (hmem₁ t ht).1)
    have hsub1 : ψ_lp (WithLp.toLp q (w₁ t)) - ψ_lp (WithLp.toLp q (w₂ t)) =
        WithLp.toLp q (ψ (w₁ t) - ψ (w₂ t)) := by
      ext j; simp [ψ_lp, e_m, e_n, PiLp.coe_continuousLinearEquiv]
    have hsub2 : WithLp.toLp q (w₁ t) - WithLp.toLp q (w₂ t) = Δw t := by ext i; simp [Δw]
    rwa [hsub1, hsub2] at hlip
  have hK₀_nn : 0 ≤ K₀ := le_max_right K_alg 0
  have hC₀_ge : C_M * (1 + K₀) ≤ C₀ := le_max_left _ _
  have hinit_le := norm_toLp_left_le_norm_toLp_sumElim q (w₁ t₀ - w₂ t₀) (z₁ t₀ - z₂ t₀)
  have hexp : C₀ * Real.exp (β * t₀) * Real.exp (-β * t) = C₀ * Real.exp (-β * (t - t₀)) := by
    rw [mul_assoc C₀, ← Real.exp_add]; congr 2; ring
  calc ‖WithLp.toLp q (Sum.elim (w₁ t - w₂ t) (z₁ t - z₂ t))‖
    _ ≤ ‖Δw t‖ + ‖WithLp.toLp q (z₁ t - z₂ t)‖ :=
        norm_toLp_sumElim_le_add q (w₁ t - w₂ t) (z₁ t - z₂ t)
    _ ≤ (C_M * (1 + K₀)) * (Real.exp (-β * (t - t₀)) * ‖Δw t₀‖) := by
        nlinarith [mul_le_mul_of_nonneg_left hΔw_decay (show 0 ≤ 1 + K₀ by linarith)]
    _ ≤ C₀ * (Real.exp (-β * (t - t₀)) *
          ‖WithLp.toLp q (Sum.elim (w₁ t₀ - w₂ t₀) (z₁ t₀ - z₂ t₀))‖) := by
        have h1 := mul_le_mul_of_nonneg_right hC₀_ge
          (mul_nonneg (Real.exp_nonneg (-β * (t - t₀))) (norm_nonneg (Δw t₀)))
        have h2 := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hinit_le (Real.exp_nonneg (-β * (t - t₀)))) hC₀_pos.le
        linarith
    _ = C₀ * Real.exp (β * t₀) * Real.exp (-β * t) *
          ‖WithLp.toLp q (Sum.elim (w₁ t₀ - w₂ t₀) (z₁ t₀ - z₂ t₀))‖ := by rw [hexp]; ring

/-- **Local exponential convergence to equilibrium on $W \times Z$ under a constant invertible
weighting matrix $M$**: under the hypotheses of
`TimeInvariantDAE.isContractingOn_of_const_weightedReducedJacobian_lpLogNorm_le`, if
$(w^*, z^*) \in W \times Z$ is an equilibrium, every solution remaining in $W \times Z$ converges
exponentially to $(w^*, z^*)$ in $\ell^q$. -/
theorem TimeInvariantDAE.exp_convergence_of_const_weightedReducedJacobian_lpLogNorm_le
    {sys : TimeInvariantDAE n m} (q : ℝ≥0∞) [Fact (1 ≤ q)] (t₀ : ℝ)
    {W U : Set (n → ℝ)} {Z : Set (m → ℝ)} {ψ : (n → ℝ) → (m → ℝ)}
    {M : Matrix n n ℝ} {β K_alg : ℝ} {w_eq : n → ℝ} {z_eq : m → ℝ}
    (hW_conv : Convex ℝ W) (hU_open : IsOpen U) (hWU : W ⊆ U)
    (hψ_diff : ∀ w ∈ W, DifferentiableAt ℝ ψ w) (hψ_mem : ∀ w ∈ W, ψ w ∈ Z)
    (hψ_zero : ∀ w ∈ U, sys.g w (ψ w) = 0) (hψ_unique : ∀ w ∈ W, ∀ z ∈ Z, sys.g w z = 0 → z = ψ w)
    (hf_diff : ∀ w ∈ W, DifferentiableAt ℝ (fun p : (n → ℝ) × (m → ℝ) ↦ sys.f p.1 p.2) (w, ψ w))
    (hg_diff : ∀ w ∈ W, DifferentiableAt ℝ (fun p : (n → ℝ) × (m → ℝ) ↦ sys.g p.1 p.2) (w, ψ w))
    (hGz_unit : ∀ w ∈ W, ∀ z ∈ Z, IsUnit (sys.toTimeVaryingDAE.jacGz 0 w z).det)
    (hAred_cont : ContinuousOn (fun p : (n → ℝ) × (m → ℝ) ↦ sys.toTimeVaryingDAE.jacFw 0 p.1 p.2 -
      sys.toTimeVaryingDAE.jacFz 0 p.1 p.2 * (sys.toTimeVaryingDAE.jacGz 0 p.1 p.2)⁻¹ *
        sys.toTimeVaryingDAE.jacGw 0 p.1 p.2) (W ×ˢ Z))
    (hM_unit : IsUnit M.det) (hβ : 0 < β)
    (hJ_log : ∀ w ∈ W, ∀ z ∈ Z, Matrix.lpLogNorm q (M * (sys.toTimeVaryingDAE.jacFw 0 w z -
      sys.toTimeVaryingDAE.jacFz 0 w z * (sys.toTimeVaryingDAE.jacGz 0 w z)⁻¹ *
        sys.toTimeVaryingDAE.jacGw 0 w z) * M⁻¹) ≤ -β)
    (hK_alg : ∀ w ∈ W, ∀ z ∈ Z, ‖(Matrix.toLpLin q q ((sys.toTimeVaryingDAE.jacGz 0 w z)⁻¹ *
      sys.toTimeVaryingDAE.jacGw 0 w z)).toContinuousLinearMap‖ ≤ K_alg)
    (heq : sys.IsEquilibrium w_eq z_eq) (hw_eq : w_eq ∈ W) (hz_eq : z_eq ∈ Z) :
    ∃ c > 0, ∃ α > 0, ∀ w z,
      sys.toTimeVaryingDAE.IsSolution t₀ w z → (∀ t ≥ t₀, w t ∈ W ∧ z t ∈ Z) → ∀ t ≥ t₀,
        ‖WithLp.toLp q (Sum.elim (w t - w_eq) (z t - z_eq))‖ ≤
          c * Real.exp (-α * t) * ‖WithLp.toLp q (Sum.elim (w t₀ - w_eq) (z t₀ - z_eq))‖ :=
  sys.exp_convergence_to_equilibrium_of_isContractingOn
    (sys.isContractingOn_of_const_weightedReducedJacobian_lpLogNorm_le q t₀ hW_conv hU_open hWU
      hψ_diff hψ_mem hψ_zero hψ_unique hf_diff hg_diff hGz_unit hAred_cont hM_unit hβ hJ_log
      hK_alg) heq hw_eq hz_eq

end WeightedReducedJacobian

/-! ### 3. State-dependent weighting matrix $M(w, z)$ local contraction -/

private lemma continuous_toMatrix'_partial_left {n m k : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype k] {h : (n → ℝ) → (m → ℝ) → (k → ℝ)}
    (hh : ContDiff ℝ 1 (fun p : (n → ℝ) × (m → ℝ) ↦ h p.1 p.2)) :
    Continuous (fun p : (n → ℝ) × (m → ℝ) ↦
      LinearMap.toMatrix' (fderiv ℝ (fun w' ↦ h w' p.2) p.1).toLinearMap) := by
  let inW : (n → ℝ) →L[ℝ] (n → ℝ) × (m → ℝ) := ContinuousLinearMap.inl ℝ (n → ℝ) (m → ℝ)
  have heq : (fun p : (n → ℝ) × (m → ℝ) ↦ fderiv ℝ (fun w' ↦ h w' p.2) p.1) =
      fun p ↦ (fderiv ℝ (fun q : (n → ℝ) × (m → ℝ) ↦ h q.1 q.2) p).comp inW := by
    funext p
    have hc := ((hh.differentiable one_ne_zero p).hasFDerivAt.comp p.1
      ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) p.2 p.1))).fderiv
    exact hc.trans (by ext u; simp [inW])
  exact (LinearMap.continuous_of_finiteDimensional
    (LinearMap.toMatrix'.comp (ContinuousLinearMap.coeLM ℝ))).comp
    (heq ▸ (((ContinuousLinearMap.compL ℝ (n → ℝ) ((n → ℝ) × (m → ℝ)) (k → ℝ)).flip
      inW).continuous.comp (hh.continuous_fderiv one_ne_zero)))

private lemma continuous_toMatrix'_partial_right {n m k : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [Fintype k] {h : (n → ℝ) → (m → ℝ) → (k → ℝ)}
    (hh : ContDiff ℝ 1 (fun p : (n → ℝ) × (m → ℝ) ↦ h p.1 p.2)) :
    Continuous (fun p : (n → ℝ) × (m → ℝ) ↦
      LinearMap.toMatrix' (fderiv ℝ (fun z' ↦ h p.1 z') p.2).toLinearMap) := by
  let inZ : (m → ℝ) →L[ℝ] (n → ℝ) × (m → ℝ) := ContinuousLinearMap.inr ℝ (n → ℝ) (m → ℝ)
  have heq : (fun p : (n → ℝ) × (m → ℝ) ↦ fderiv ℝ (fun z' ↦ h p.1 z') p.2) =
      fun p ↦ (fderiv ℝ (fun q : (n → ℝ) × (m → ℝ) ↦ h q.1 q.2) p).comp inZ := by
    funext p
    have hc := ((hh.differentiable one_ne_zero p).hasFDerivAt.comp p.2
      ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))).fderiv
    exact hc.trans (by ext u; simp [inZ])
  exact (LinearMap.continuous_of_finiteDimensional
    (LinearMap.toMatrix'.comp (ContinuousLinearMap.coeLM ℝ))).comp
    (heq ▸ (((ContinuousLinearMap.compL ℝ (m → ℝ) ((n → ℝ) × (m → ℝ)) (k → ℝ)).flip
      inZ).continuous.comp (hh.continuous_fderiv one_ne_zero)))

private lemma continuousOn_mat_mul {k l r : Type*} [Fintype l] {S : Set ℝ}
    {M : ℝ → Matrix k l ℝ} {N : ℝ → Matrix l r ℝ} (hM : ContinuousOn M S) (hN : ContinuousOn N S) :
    ContinuousOn (fun t ↦ M t * N t) S :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
    continuousOn_finsetSum Finset.univ fun u _ ↦
      ((continuousOn_pi.mp ((continuousOn_pi.mp hM) i)) u).mul
        ((continuousOn_pi.mp ((continuousOn_pi.mp hN) u)) j)

private lemma continuousOn_mat_mulVec {k l : Type*} [Fintype l] {S : Set ℝ}
    {M : ℝ → Matrix k l ℝ} {v : ℝ → l → ℝ} (hM : ContinuousOn M S) (hv : ContinuousOn v S) :
    ContinuousOn (fun t ↦ M t *ᵥ v t) S :=
  continuousOn_pi.mpr fun i ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
    ((continuousOn_pi.mp ((continuousOn_pi.mp hM) i)) j).mul ((continuousOn_pi.mp hv) j)

private lemma toTimeVaryingDAE_jacs {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (sys : TimeInvariantDAE n m) (t : ℝ) (w : n → ℝ) (z : m → ℝ) :
    sys.toTimeVaryingDAE.jacFw t w z = sys.toTimeVaryingDAE.jacFw 0 w z ∧
    sys.toTimeVaryingDAE.jacFz t w z = sys.toTimeVaryingDAE.jacFz 0 w z ∧
    sys.toTimeVaryingDAE.jacGw t w z = sys.toTimeVaryingDAE.jacGw 0 w z ∧
    sys.toTimeVaryingDAE.jacGz t w z = sys.toTimeVaryingDAE.jacGz 0 w z := by
  simp only [TimeVaryingDAE.jacFw_def, TimeVaryingDAE.jacFz_def, TimeVaryingDAE.jacGw_def,
    TimeVaryingDAE.jacGz_def, TimeInvariantDAE.toTimeVaryingDAE_f,
    TimeInvariantDAE.toTimeVaryingDAE_g, and_self]

section StateDependentReducedJacobian
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The **state-dependent weighted reduced Jacobian matrix**
$J_M(w, z) = \dot{M}(w, z) M(w, z)^{-1} + M(w, z) A_{\mathrm{red}}(w, z) M(w, z)^{-1}$ of a
time-invariant index-1 DAE system, where $\dot{M}(w, z)$ is the entrywise orbital derivative of
$M(w, z)$ along $\bigl(f(w, z),\, -(G_z)^{-1} G_w f(w, z)\bigr)$. -/
noncomputable def TimeInvariantDAE.stateWeightedReducedJacobian (sys : TimeInvariantDAE n m)
    (M : (n → ℝ) → (m → ℝ) → Matrix n n ℝ) (w : n → ℝ) (z : m → ℝ) : Matrix n n ℝ :=
  (Matrix.of fun i j ↦ fderiv ℝ (fun p : (n → ℝ) × (m → ℝ) ↦ M p.1 p.2 i j) (w, z)
    (sys.f w z, -(sys.toTimeVaryingDAE.jacGz 0 w z)⁻¹ *ᵥ
      (sys.toTimeVaryingDAE.jacGw 0 w z *ᵥ sys.f w z))) * (M w z)⁻¹ +
  M w z * (sys.toTimeVaryingDAE.jacFw 0 w z - sys.toTimeVaryingDAE.jacFz 0 w z *
    (sys.toTimeVaryingDAE.jacGz 0 w z)⁻¹ * sys.toTimeVaryingDAE.jacGw 0 w z) * (M w z)⁻¹

/-- Definitional unfolding of `TimeInvariantDAE.stateWeightedReducedJacobian`. -/
theorem TimeInvariantDAE.stateWeightedReducedJacobian_def (sys : TimeInvariantDAE n m)
    (M : (n → ℝ) → (m → ℝ) → Matrix n n ℝ) :
    sys.stateWeightedReducedJacobian M = fun w z ↦
      (Matrix.of fun i j ↦ fderiv ℝ (fun p : (n → ℝ) × (m → ℝ) ↦ M p.1 p.2 i j) (w, z)
        (sys.f w z, -(sys.toTimeVaryingDAE.jacGz 0 w z)⁻¹ *ᵥ
          (sys.toTimeVaryingDAE.jacGw 0 w z *ᵥ sys.f w z))) * (M w z)⁻¹ +
      M w z * (sys.toTimeVaryingDAE.jacFw 0 w z - sys.toTimeVaryingDAE.jacFz 0 w z *
        (sys.toTimeVaryingDAE.jacGz 0 w z)⁻¹ * sys.toTimeVaryingDAE.jacGw 0 w z) * (M w z)⁻¹ := by
  rfl

@[simp, grind =]
theorem TimeInvariantDAE.stateWeightedReducedJacobian_apply (sys : TimeInvariantDAE n m)
    (M : (n → ℝ) → (m → ℝ) → Matrix n n ℝ) (w : n → ℝ) (z : m → ℝ) :
    sys.stateWeightedReducedJacobian M w z =
      (Matrix.of fun i j ↦ fderiv ℝ (fun p : (n → ℝ) × (m → ℝ) ↦ M p.1 p.2 i j) (w, z)
        (sys.f w z, -(sys.toTimeVaryingDAE.jacGz 0 w z)⁻¹ *ᵥ
          (sys.toTimeVaryingDAE.jacGw 0 w z *ᵥ sys.f w z))) * (M w z)⁻¹ +
      M w z * (sys.toTimeVaryingDAE.jacFw 0 w z - sys.toTimeVaryingDAE.jacFz 0 w z *
        (sys.toTimeVaryingDAE.jacGz 0 w z)⁻¹ * sys.toTimeVaryingDAE.jacGw 0 w z) * (M w z)⁻¹ := by
  rfl

/-- For a constant weighting matrix $M_0$, `stateWeightedReducedJacobian` reduces to
$M_0 A_{\mathrm{red}}(w, z) M_0^{-1}$. -/
theorem TimeInvariantDAE.stateWeightedReducedJacobian_const (sys : TimeInvariantDAE n m)
    (M₀ : Matrix n n ℝ) (w : n → ℝ) (z : m → ℝ) :
    sys.stateWeightedReducedJacobian (fun _ _ ↦ M₀) w z =
      M₀ * (sys.toTimeVaryingDAE.jacFw 0 w z - sys.toTimeVaryingDAE.jacFz 0 w z *
        (sys.toTimeVaryingDAE.jacGz 0 w z)⁻¹ * sys.toTimeVaryingDAE.jacGw 0 w z) * M₀⁻¹ := by
  have hzero : (Matrix.of fun i j : n ↦ fderiv ℝ (fun _ : (n → ℝ) × (m → ℝ) ↦ M₀ i j) (w, z)
      (sys.f w z, -(sys.toTimeVaryingDAE.jacGz 0 w z)⁻¹ *ᵥ
        (sys.toTimeVaryingDAE.jacGw 0 w z *ᵥ sys.f w z))) = 0 := by ext i j; simp
  rw [TimeInvariantDAE.stateWeightedReducedJacobian_apply, hzero, Matrix.zero_mul, zero_add]

/-- **Nonlinear local contraction under a state-dependent weighting matrix $M(w, z)$**: for a $C^1$
time-invariant DAE `sys` with a $C^1$ local flow $(\varphi, \psi)$ leaving $W \times Z$
forward-invariant on convex $W \subseteq U$, bounded algebraic sensitivity
$\|(G_z)^{-1} G_w\|_q \le K_{\mathrm{alg}}$ on $W \times Z$, and an entrywise $C^1$ invertible
state-dependent matrix $M(w, z)$ satisfying $\|M(w_1, z_1)^{-1}\|_q \|M(w_2, z_2)\|_q \le C_M$ and
$\mu_q(J_M(w, z)) \le -\beta < 0$ on $W \times Z$, `sys.toTimeVaryingDAE.IsContractingOn q t₀ W Z`
holds. -/
theorem TimeInvariantDAE.isContractingOn_of_weightedReducedJacobian_lpLogNorm_le
    {sys : TimeInvariantDAE n m} (q : ℝ≥0∞) [Fact (1 ≤ q)] (t₀ : ℝ)
    {W U : Set (n → ℝ)} {Z : Set (m → ℝ)} {O : Set ((n → ℝ) × (m → ℝ))}
    {φ : ℝ → (n → ℝ) → (n → ℝ)} {ψ : ℝ → (n → ℝ) → (m → ℝ)}
    {M : (n → ℝ) → (m → ℝ) → Matrix n n ℝ} {β C_M K_alg : ℝ}
    (hW_conv : Convex ℝ W) (hU_open : IsOpen U) (hWU : W ⊆ U) (hO_open : IsOpen O)
    (hWZO : W ×ˢ Z ⊆ O) (hf_smooth : ContDiff ℝ 1 (fun p : (n → ℝ) × (m → ℝ) ↦ sys.f p.1 p.2))
    (hg_smooth : ContDiff ℝ 1 (fun p : (n → ℝ) × (m → ℝ) ↦ sys.g p.1 p.2))
    (hφ_init : ∀ w₀ ∈ U, φ t₀ w₀ = w₀)
    (hφ_sol : ∀ w₀ ∈ U, sys.toTimeVaryingDAE.IsSolution t₀ (fun t ↦ φ t w₀) (fun t ↦ ψ t w₀))
    (hφ_inv : ∀ w₀ ∈ W, ∀ t ≥ t₀, φ t w₀ ∈ W ∧ ψ t w₀ ∈ Z)
    (hφ_uniq : ∀ w z, sys.toTimeVaryingDAE.IsSolution t₀ w z → (∀ t ≥ t₀, w t ∈ W ∧ z t ∈ Z) →
      ∀ t ≥ t₀, w t = φ t (w t₀) ∧ z t = ψ t (w t₀))
    (hφ_smooth : ContDiffOn ℝ 1 (Function.uncurry φ) (univ ×ˢ U))
    (hψ_smooth : ContDiffOn ℝ 1 (Function.uncurry ψ) (univ ×ˢ U))
    (hGz_unit : ∀ w ∈ W, ∀ z ∈ Z, IsUnit (sys.toTimeVaryingDAE.jacGz 0 w z).det)
    (hK_alg : ∀ w ∈ W, ∀ z ∈ Z, ‖(Matrix.toLpLin q q ((sys.toTimeVaryingDAE.jacGz 0 w z)⁻¹ *
      sys.toTimeVaryingDAE.jacGw 0 w z)).toContinuousLinearMap‖ ≤ K_alg)
    (hM_smooth : ∀ i j, ContDiffOn ℝ 1 (fun p : (n → ℝ) × (m → ℝ) ↦ M p.1 p.2 i j) O)
    (hM_unit : ∀ w ∈ W, ∀ z ∈ Z, IsUnit (M w z).det)
    (hM_cond : ∀ w₁ ∈ W, ∀ z₁ ∈ Z, ∀ w₂ ∈ W, ∀ z₂ ∈ Z,
      ‖Matrix.toLpCLM q (M w₁ z₁)⁻¹‖ * ‖Matrix.toLpCLM q (M w₂ z₂)‖ ≤ C_M) (hβ : 0 < β)
    (hJ_log : ∀ w ∈ W, ∀ z ∈ Z, Matrix.lpLogNorm q (sys.stateWeightedReducedJacobian M w z) ≤ -β) :
    sys.toTimeVaryingDAE.IsContractingOn q t₀ W Z := by
  let K₀ : ℝ := max K_alg 0; let C₀ : ℝ := max C_M 1
  have hK₀_nn : 0 ≤ K₀ := le_max_right K_alg 0
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le (le_max_right C_M 1)
  have hf_tv : ContDiff ℝ 1
      (fun p : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.toTimeVaryingDAE.f p.1 p.2.1 p.2.2) := by
    simp_rw [TimeInvariantDAE.toTimeVaryingDAE_f]; exact hf_smooth.comp contDiff_snd
  have hg_tv : ∀ t ≥ t₀,
      Differentiable ℝ (fun p : (n → ℝ) × (m → ℝ) ↦ sys.toTimeVaryingDAE.g t p.1 p.2) := by
    intro t _; simp_rw [TimeInvariantDAE.toTimeVaryingDAE_g]
    exact hg_smooth.differentiable one_ne_zero
  refine sys.toTimeVaryingDAE.isContractingOn_of_isVariationalUGES q (K₀ := K₀) hW_conv hU_open hWU
    ⟨C₀ * (1 + K₀) * Real.exp (β * t₀), by positivity, β, hβ, fun w z hsol hmem ξ ν hξν t ht ↦ ?_⟩
    hf_tv hg_tv hφ_init hφ_sol hφ_inv hφ_uniq hφ_smooth hψ_smooth hK₀_nn
    (fun w₀ hw₀ ↦ by
      obtain ⟨_, _, hGw0, hGz0⟩ := toTimeVaryingDAE_jacs sys t₀ w₀ (ψ t₀ w₀); rw [hGz0, hGw0]
      exact ⟨hGz_unit w₀ hw₀ _ (hφ_inv w₀ hw₀ t₀ le_rfl).2,
        (hK_alg w₀ hw₀ _ (hφ_inv w₀ hw₀ t₀ le_rfl).2).trans (le_max_left K_alg 0)⟩)
  let w₀ := w t₀
  have hw₀_W : w₀ ∈ W := (hmem t₀ le_rfl).1; have hw₀_U : w₀ ∈ U := hWU hw₀_W
  let w_fl : ℝ → n → ℝ := fun s ↦ φ s w₀; let z_fl : ℝ → m → ℝ := fun s ↦ ψ s w₀
  have hsol_fl := hφ_sol w₀ hw₀_U; have hmem_fl := hφ_inv w₀ hw₀_W
  let A : ℝ → Matrix n n ℝ := fun s ↦ sys.toTimeVaryingDAE.jacFw 0 (w_fl s) (z_fl s)
  let B : ℝ → Matrix n m ℝ := fun s ↦ sys.toTimeVaryingDAE.jacFz 0 (w_fl s) (z_fl s)
  let E : ℝ → Matrix m n ℝ := fun s ↦ sys.toTimeVaryingDAE.jacGw 0 (w_fl s) (z_fl s)
  let F : ℝ → Matrix m m ℝ := fun s ↦ sys.toTimeVaryingDAE.jacGz 0 (w_fl s) (z_fl s)
  let dz : (n → ℝ) → (m → ℝ) → m → ℝ := fun w' z' ↦ -(sys.toTimeVaryingDAE.jacGz 0 w' z')⁻¹ *ᵥ
    (sys.toTimeVaryingDAE.jacGw 0 w' z' *ᵥ sys.f w' z')
  let M_t : ℝ → Matrix n n ℝ := fun s ↦ M (w_fl s) (z_fl s)
  let dM_t : ℝ → Matrix n n ℝ := fun s ↦ Matrix.of fun i j ↦
    fderiv ℝ (fun p : (n → ℝ) × (m → ℝ) ↦ M p.1 p.2 i j) (w_fl s, z_fl s)
      (sys.f (w_fl s) (z_fl s), dz (w_fl s) (z_fl s))
  have hξν_fl : IsVariationalDAESolution A B E F t₀ ξ ν := by
    rw [TimeVaryingDAE.isVariationalSolutionAlong_iff, isVariationalDAESolution_iff] at hξν
    rw [isVariationalDAESolution_iff]; intro s hs
    obtain ⟨hw_s, hz_s⟩ := hφ_uniq w z hsol hmem s hs
    obtain ⟨hFw, hFz, hGw, hGz⟩ := toTimeVaryingDAE_jacs sys s (w s) (z s)
    have hpt_s := hξν s hs; rwa [hFw, hFz, hGw, hGz, hw_s, hz_s] at hpt_s
  have hF_unit : ∀ s ≥ t₀, IsUnit (F s).det := fun s hs ↦
    hGz_unit (w_fl s) (hmem_fl s hs).1 (z_fl s) (hmem_fl s hs).2
  have hMt_unit : ∀ s ≥ t₀, IsUnit (M_t s).det := fun s hs ↦
    hM_unit (w_fl s) (hmem_fl s hs).1 (z_fl s) (hmem_fl s hs).2
  have hw_deriv : ∀ s ≥ t₀, HasDerivAt w_fl (sys.f (w_fl s) (z_fl s)) s := fun s hs ↦ by
    simpa only [TimeInvariantDAE.toTimeVaryingDAE_f] using
      ((TimeVaryingDAE.isSolution_iff _ _ _ _).mp hsol_fl s hs).1
  have hz_deriv : ∀ s ≥ t₀, HasDerivAt z_fl (dz (w_fl s) (z_fl s)) s := fun s hs ↦ by
    have hpt : (s, w₀) ∈ (univ : Set ℝ) ×ˢ U := ⟨trivial, hw₀_U⟩
    have hz_diff : DifferentiableAt ℝ z_fl s :=
      ((hψ_smooth.differentiableOn one_ne_zero (s, w₀) hpt).differentiableAt
        ((isOpen_univ.prod hU_open).mem_nhds hpt)).comp (g := Function.uncurry ψ)
        (f := fun r : ℝ ↦ (r, w₀)) s (differentiableAt_id.prodMk (differentiableAt_const w₀))
    have hg_joint : DifferentiableAt ℝ
        (fun q : ℝ × (n → ℝ) × (m → ℝ) ↦ sys.toTimeVaryingDAE.g q.1 q.2.1 q.2.2)
        (s, w_fl s, z_fl s) := by
      simp_rw [TimeInvariantDAE.toTimeVaryingDAE_g]
      exact ((hg_smooth.comp contDiff_snd).differentiable one_ne_zero) (s, w_fl s, z_fl s)
    obtain ⟨_, _, hGw_s, hGz_s⟩ := toTimeVaryingDAE_jacs sys s (w_fl s) (z_fl s)
    have halg := sys.toTimeVaryingDAE.hasDerivAt_alg_of_isSolution hs hsol_fl hz_diff
      hg_joint (hGz_s ▸ hF_unit s hs)
    have hgt : sys.toTimeVaryingDAE.jacGt s (w_fl s) (z_fl s) = 0 := by
      rw [TimeVaryingDAE.jacGt_def]; simp only [TimeInvariantDAE.toTimeVaryingDAE_g]
      exact deriv_const s _
    exact halg.congr_deriv (by
      rw [hgt, zero_add, hGw_s, hGz_s, TimeInvariantDAE.toTimeVaryingDAE_f])
  have hMt_deriv : ∀ s ≥ t₀, HasDerivAt M_t (dM_t s) s := fun s hs ↦ by
    have hO_mem : (w_fl s, z_fl s) ∈ O := hWZO ⟨(hmem_fl s hs).1, (hmem_fl s hs).2⟩
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    exact (((hM_smooth i j).differentiableOn one_ne_zero _ hO_mem).differentiableAt
      (hO_open.mem_nhds hO_mem)).hasFDerivAt.comp_hasDerivAt s
      ((hw_deriv s hs).prodMk (hz_deriv s hs))
  have hJ_cont : ContinuousOn (weightedReducedJacobian A B E F M_t dM_t) (Ici t₀) := by
    have hwz_cont : ContinuousOn (fun s ↦ (w_fl s, z_fl s)) (Ici t₀) :=
      ContinuousOn.prodMk (fun s hs ↦ (hw_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hz_deriv s hs).continuousAt.continuousWithinAt)
    have hmem_O : MapsTo (fun s ↦ (w_fl s, z_fl s)) (Ici t₀) O :=
      fun s hs ↦ hWZO ⟨(hmem_fl s hs).1, (hmem_fl s hs).2⟩
    have hA_cont : ContinuousOn A (Ici t₀) :=
      ((continuous_toMatrix'_partial_left hf_smooth).comp_continuousOn hwz_cont).congr fun s _ ↦ by
        simp [A, TimeVaryingDAE.jacFw_def]
    have hB_cont : ContinuousOn B (Ici t₀) :=
      ((continuous_toMatrix'_partial_right hf_smooth).comp_continuousOn hwz_cont).congr fun s _ ↦ by
        simp [B, TimeVaryingDAE.jacFz_def]
    have hE_cont : ContinuousOn E (Ici t₀) :=
      ((continuous_toMatrix'_partial_left hg_smooth).comp_continuousOn hwz_cont).congr fun s _ ↦ by
        simp [E, TimeVaryingDAE.jacGw_def]
    have hF_cont : ContinuousOn F (Ici t₀) :=
      ((continuous_toMatrix'_partial_right hg_smooth).comp_continuousOn hwz_cont).congr fun s _ ↦ by
        simp [F, TimeVaryingDAE.jacGz_def]
    have hFinv_cont : ContinuousOn (fun s ↦ (F s)⁻¹) (Ici t₀) :=
      fun s hs ↦ continuousWithinAt_matrix_inv (hF_cont s hs) (hF_unit s hs)
    have hMt_cont : ContinuousOn M_t (Ici t₀) :=
      continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
        (hM_smooth i j).continuousOn.comp hwz_cont hmem_O
    have hMinv_cont : ContinuousOn (fun s ↦ (M_t s)⁻¹) (Ici t₀) :=
      fun s hs ↦ continuousWithinAt_matrix_inv (hMt_cont s hs) (hMt_unit s hs)
    have hf_t_cont : ContinuousOn (fun s ↦ sys.f (w_fl s) (z_fl s)) (Ici t₀) :=
      hf_smooth.continuous.comp_continuousOn hwz_cont
    have hdz_cont : ContinuousOn (fun s ↦ dz (w_fl s) (z_fl s)) (Ici t₀) :=
      (continuousOn_mat_mulVec hFinv_cont (continuousOn_mat_mulVec hE_cont hf_t_cont)).neg.congr
        fun s _ ↦ by simp [dz, E, F, neg_mulVec]
    have hdM_cont : ContinuousOn dM_t (Ici t₀) :=
      continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
        isBoundedBilinearMap_apply.continuous.comp_continuousOn
          ((((hM_smooth i j).continuousOn_fderiv_of_isOpen hO_open le_rfl).comp
            hwz_cont hmem_O).prodMk (hf_t_cont.prodMk hdz_cont))
    have hAred_cont : ContinuousOn (reducedVariationalMatrix A B E F) (Ici t₀) := by
      rw [reducedVariationalMatrix_def]
      exact hA_cont.sub (continuousOn_mat_mul (continuousOn_mat_mul hB_cont hFinv_cont) hE_cont)
    rw [weightedReducedJacobian_def]
    exact (continuousOn_mat_mul hdM_cont hMinv_cont).add
      (continuousOn_mat_mul (continuousOn_mat_mul hMt_cont hAred_cont) hMinv_cont)
  have hdecay := (reduced_and_variational_exp_decay_of_weightedReducedJacobian_lpLogNorm_le q
    hξν_fl hF_unit hMt_unit hMt_deriv hJ_cont
    (fun s hs ↦ by
      rw [weightedReducedJacobian_apply, reducedVariationalMatrix_apply,
        ← TimeInvariantDAE.stateWeightedReducedJacobian_apply]
      exact hJ_log _ (hmem_fl s hs).1 _ (hmem_fl s hs).2)
    (fun s hs ↦ (hM_cond _ (hmem_fl s hs).1 _ (hmem_fl s hs).2
      _ (hmem_fl t₀ le_rfl).1 _ (hmem_fl t₀ le_rfl).2).trans (le_max_left C_M 1))
    (fun s hs ↦ (hK_alg _ (hmem_fl s hs).1 _ (hmem_fl s hs).2).trans (le_max_left K_alg 0))
    t ht).2
  have hexp : C₀ * (1 + K₀) * Real.exp (β * t₀) * Real.exp (-β * t) =
      C₀ * (1 + K₀) * Real.exp (-β * (t - t₀)) := by
    rw [mul_assoc (C₀ * (1 + K₀)), ← Real.exp_add]; congr 2; ring
  rwa [hexp]

/-- **Local exponential convergence to equilibrium under a state-dependent weighting matrix
$M(w, z)$**: under the hypotheses of
`TimeInvariantDAE.isContractingOn_of_weightedReducedJacobian_lpLogNorm_le`, if
$(w^*, z^*) \in W \times Z$ is an equilibrium of `sys`, every trajectory on $[t_0, \infty)$
remaining inside $W \times Z$ converges exponentially to $(w^*, z^*)$ in $\ell^q$. -/
theorem TimeInvariantDAE.exp_convergence_of_weightedReducedJacobian_lpLogNorm_le
    {sys : TimeInvariantDAE n m} (q : ℝ≥0∞) [Fact (1 ≤ q)] (t₀ : ℝ)
    {W U : Set (n → ℝ)} {Z : Set (m → ℝ)} {O : Set ((n → ℝ) × (m → ℝ))}
    {φ : ℝ → (n → ℝ) → (n → ℝ)} {ψ : ℝ → (n → ℝ) → (m → ℝ)}
    {M : (n → ℝ) → (m → ℝ) → Matrix n n ℝ} {β C_M K_alg : ℝ} {w_eq : n → ℝ} {z_eq : m → ℝ}
    (hW_conv : Convex ℝ W) (hU_open : IsOpen U) (hWU : W ⊆ U) (hO_open : IsOpen O)
    (hWZO : W ×ˢ Z ⊆ O) (hf_smooth : ContDiff ℝ 1 (fun p : (n → ℝ) × (m → ℝ) ↦ sys.f p.1 p.2))
    (hg_smooth : ContDiff ℝ 1 (fun p : (n → ℝ) × (m → ℝ) ↦ sys.g p.1 p.2))
    (hφ_init : ∀ w₀ ∈ U, φ t₀ w₀ = w₀)
    (hφ_sol : ∀ w₀ ∈ U, sys.toTimeVaryingDAE.IsSolution t₀ (fun t ↦ φ t w₀) (fun t ↦ ψ t w₀))
    (hφ_inv : ∀ w₀ ∈ W, ∀ t ≥ t₀, φ t w₀ ∈ W ∧ ψ t w₀ ∈ Z)
    (hφ_uniq : ∀ w z, sys.toTimeVaryingDAE.IsSolution t₀ w z → (∀ t ≥ t₀, w t ∈ W ∧ z t ∈ Z) →
      ∀ t ≥ t₀, w t = φ t (w t₀) ∧ z t = ψ t (w t₀))
    (hφ_smooth : ContDiffOn ℝ 1 (Function.uncurry φ) (univ ×ˢ U))
    (hψ_smooth : ContDiffOn ℝ 1 (Function.uncurry ψ) (univ ×ˢ U))
    (hGz_unit : ∀ w ∈ W, ∀ z ∈ Z, IsUnit (sys.toTimeVaryingDAE.jacGz 0 w z).det)
    (hK_alg : ∀ w ∈ W, ∀ z ∈ Z, ‖(Matrix.toLpLin q q ((sys.toTimeVaryingDAE.jacGz 0 w z)⁻¹ *
      sys.toTimeVaryingDAE.jacGw 0 w z)).toContinuousLinearMap‖ ≤ K_alg)
    (hM_smooth : ∀ i j, ContDiffOn ℝ 1 (fun p : (n → ℝ) × (m → ℝ) ↦ M p.1 p.2 i j) O)
    (hM_unit : ∀ w ∈ W, ∀ z ∈ Z, IsUnit (M w z).det)
    (hM_cond : ∀ w₁ ∈ W, ∀ z₁ ∈ Z, ∀ w₂ ∈ W, ∀ z₂ ∈ Z,
      ‖Matrix.toLpCLM q (M w₁ z₁)⁻¹‖ * ‖Matrix.toLpCLM q (M w₂ z₂)‖ ≤ C_M) (hβ : 0 < β)
    (hJ_log : ∀ w ∈ W, ∀ z ∈ Z, Matrix.lpLogNorm q (sys.stateWeightedReducedJacobian M w z) ≤ -β)
    (heq : sys.IsEquilibrium w_eq z_eq) (hw_eq : w_eq ∈ W) (hz_eq : z_eq ∈ Z) :
    ∃ c > 0, ∃ α > 0, ∀ w z,
      sys.toTimeVaryingDAE.IsSolution t₀ w z → (∀ t ≥ t₀, w t ∈ W ∧ z t ∈ Z) → ∀ t ≥ t₀,
        ‖WithLp.toLp q (Sum.elim (w t - w_eq) (z t - z_eq))‖ ≤
          c * Real.exp (-α * t) * ‖WithLp.toLp q (Sum.elim (w t₀ - w_eq) (z t₀ - z_eq))‖ :=
  sys.exp_convergence_to_equilibrium_of_isContractingOn
    (sys.isContractingOn_of_weightedReducedJacobian_lpLogNorm_le q t₀ hW_conv hU_open hWU
      hO_open hWZO hf_smooth hg_smooth hφ_init hφ_sol hφ_inv hφ_uniq hφ_smooth hψ_smooth
      hGz_unit hK_alg hM_smooth hM_unit hM_cond hβ hJ_log) heq hw_eq hz_eq

end StateDependentReducedJacobian

end Papers.arxiv_2312_06180
