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

public import Papers.arxiv_2312_06180.AuxiliaryODEStability

import Papers.arxiv_2312_06180.MatrixMeasure

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Observer Design for Time-Varying ODE Systems (Corollary IV.4 and Example IV.5)

Formalizes Section IV-C (Eq. (51), Corollary IV.4, and Example IV.5 / Eq. (54), lines 1109–1215)
of Yin, Jayawardhana, and Trenn (*Contraction analysis of time-varying DAE systems via auxiliary ODE
systems*, arXiv:2312.06180v1).
-/

public section

namespace Papers.arxiv_2312_06180

open Filter Function MeasureTheory Matrix Set
open scoped ENNReal InnerProductSpace NNReal Topology

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma toMatrix'_fderiv_eq {n m : ℕ} {F : (Fin n → ℝ) → (Fin m → ℝ)} {x : Fin n → ℝ}
    {M : Matrix (Fin m) (Fin n) ℝ}
    (hF : ∀ i : Fin m,
      HasFDerivAt (fun y ↦ F y i)
        (∑ j : Fin n, M i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) x) :
    LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap = M := by
  rw [(hasFDerivAt_pi.mpr hF).fderiv]
  ext i k; simp [LinearMap.toMatrix'_apply, Pi.single_apply]

private lemma hasFDerivAt_comp_proj {n : ℕ} {φ : ℝ → ℝ} {dφ : ℝ}
    {x : Fin n → ℝ} (j : Fin n) (hφ : HasDerivAt φ dφ (x j)) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ φ (y j))
      (dφ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) x := by
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt (x := x)
  exact (hφ.comp_hasFDerivAt x hproj).congr_fderiv (by ext; simp)

private lemma hasFDerivAt_fin1 {g : (Fin 1 → ℝ) → ℝ} {φ : ℝ → ℝ} {d : ℝ} {x : Fin 1 → ℝ}
    (hg : ∀ y, g y = φ (y 0)) (hφ : HasDerivAt φ d (x 0)) :
    HasFDerivAt g
      (∑ j : Fin 1, d • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) j) x := by
  rw [funext hg]
  exact (hasFDerivAt_comp_proj 0 hφ).congr_fderiv (by ext; simp)

private lemma hasFDerivAt_affine_fin2 {g : (Fin 2 → ℝ) → ℝ} {a b c : ℝ} {x : Fin 2 → ℝ}
    (hg : ∀ y, g y = a * y 0 + b * y 1 + c) :
    HasFDerivAt g
      (∑ j : Fin 2,
        (if j = 0 then a else b) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j) x := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [funext hg]
  have h0 := hasFDerivAt_comp_proj (0 : Fin 2)
    (((hasDerivAt_id' (x 0)).const_mul a).congr_deriv (mul_one a))
  have h1 := hasFDerivAt_comp_proj (1 : Fin 2)
    (((hasDerivAt_id' (x 1)).const_mul b).congr_deriv (mul_one b))
  exact ((h0.fun_add h1).fun_add (hasFDerivAt_const c x)).congr_fderiv
    (by ext v; simp [Fin.sum_univ_two, h10])

private lemma inv_matrix_fin_one {c : ℝ} (hc : c ≠ 0) :
    (Matrix.of fun _ _ : Fin 1 ↦ c)⁻¹ = Matrix.of fun _ _ ↦ c⁻¹ := by
  apply Matrix.inv_eq_right_inv
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [Matrix.mul_apply, mul_inv_cancel₀ hc]

private lemma inv_one_matrix {I : Type*} [Fintype I] [DecidableEq I] :
    (1 : Matrix I I ℝ)⁻¹ = 1 := by
  exact Matrix.inv_eq_right_inv (mul_one (1 : Matrix I I ℝ))

section ObserverDAE
variable {n m : Type*}

/-- **Plant trajectory embedding into the observer DAE**: every solution $(w, z)$ of the plant
(Eq. (51)) on $[t_0, \infty)$ is also a solution of the observer DAE `obs.toDAE z` on
$[t_0, \infty)$. -/
theorem TimeVaryingObserver.isSolution_plant_toDAE {obs : TimeVaryingObserver n m} {t₀ : ℝ}
    {w : ℝ → n → ℝ} {z : ℝ → m → ℝ}
    (hsol : obs.toTimeVaryingPlant.IsSolution t₀ w z) :
    (obs.toDAE z).IsSolution t₀ w z := by
  rw [TimeVaryingDAE.isSolution_iff]
  rw [TimeVaryingPlant.isSolution_iff] at hsol
  intro t ht
  obtain ⟨hw, hz⟩ := hsol t ht
  exact ⟨by simpa [obs.l_diag_zero t (z t)] using hw,
    by rw [TimeVaryingObserver.toDAE_g, ← hz, sub_self]⟩

/-- **Observer tracking from DAE contraction**: if the embedded observer DAE
`obs.toDAE z` is contracting with respect to the $\ell^q$ norm on $[t_0, \infty)$, $(w, z)$ solves
the plant, and $(\hat{w}, \hat{z})$ solves the observer DAE, then the state estimation error
$\hat{w}(t) - w(t)$ decays exponentially on $[t_0, \infty)$. -/
theorem TimeVaryingObserver.exp_tracking_of_isContracting [Fintype n] [Fintype m]
    {obs : TimeVaryingObserver n m} (q : ℝ≥0∞) [Fact (1 ≤ q)] {t₀ : ℝ}
    {w : ℝ → n → ℝ} {z : ℝ → m → ℝ}
    (hplant : obs.toTimeVaryingPlant.IsSolution t₀ w z)
    (hcontr : (obs.toDAE z).IsContracting q t₀) :
    ∃ c > 0, ∃ α > 0, ∀ w_hat z_hat, (obs.toDAE z).IsSolution t₀ w_hat z_hat → ∀ t ≥ t₀,
      ‖WithLp.toLp q (w_hat t - w t)‖ ≤
        c * Real.exp (-α * t) *
          ‖WithLp.toLp q (Sum.elim (w_hat t₀ - w t₀) (z_hat t₀ - z t₀))‖ := by
  rw [TimeVaryingDAE.isContracting_iff] at hcontr
  obtain ⟨c, hc, α, hα, hbound⟩ := hcontr
  exact ⟨c, hc, α, hα, fun w_hat z_hat hobs t ht ↦
    (norm_toLp_left_le_norm_toLp_sumElim q (w_hat t - w t) (z_hat t - z t)).trans
      (hbound w_hat z_hat w z hobs (obs.isSolution_plant_toDAE hplant) t ht)⟩

/-- **Pure-state exponential observer tracking**: when `obs.toDAE z` is
$\ell^q$-contracting on $[t_0, \infty)$ and the output map $w_0 \mapsto h(t_0, w_0)$ satisfies
$\|h(t_0, \hat{w}_0) - h(t_0, w(t_0))\|_q \le L_h \|\hat{w}_0 - w(t_0)\|_q$, the state estimation
error satisfies $\|\hat{w}(t) - w(t)\|_q \le c' e^{-\alpha t} \|\hat{w}(t_0) - w(t_0)\|_q$. -/
theorem TimeVaryingObserver.exp_tracking_state_of_isContracting [Fintype n] [Fintype m]
    {obs : TimeVaryingObserver n m} (q : ℝ≥0∞) [Fact (1 ≤ q)] {t₀ L_h : ℝ} (hLh : 0 ≤ L_h)
    {w : ℝ → n → ℝ} {z : ℝ → m → ℝ}
    (hplant : obs.toTimeVaryingPlant.IsSolution t₀ w z)
    (hcontr : (obs.toDAE z).IsContracting q t₀)
    (hh_lip : ∀ w_hat₀,
      ‖WithLp.toLp q (obs.h t₀ w_hat₀ - obs.h t₀ (w t₀))‖ ≤
        L_h * ‖WithLp.toLp q (w_hat₀ - w t₀)‖) :
    ∃ c > 0, ∃ α > 0, ∀ w_hat z_hat, (obs.toDAE z).IsSolution t₀ w_hat z_hat → ∀ t ≥ t₀,
      ‖WithLp.toLp q (w_hat t - w t)‖ ≤
        c * Real.exp (-α * t) * ‖WithLp.toLp q (w_hat t₀ - w t₀)‖ := by
  obtain ⟨c, hc, α, hα, htrack⟩ := obs.exp_tracking_of_isContracting q hplant hcontr
  refine ⟨c * (1 + L_h), mul_pos hc (by linarith), α, hα, fun w_hat z_hat hobs t ht ↦ ?_⟩
  have hobs₀ := ((TimeVaryingDAE.isSolution_iff _ _ _ _).mp hobs t₀ le_rfl).2
  simp only [TimeVaryingObserver.toDAE_g, sub_eq_zero] at hobs₀
  have hplant₀ := ((TimeVaryingPlant.isSolution_iff _ _ _ _).mp hplant t₀ le_rfl).2
  have hz_bound : ‖WithLp.toLp q (z_hat t₀ - z t₀)‖ ≤ L_h * ‖WithLp.toLp q (w_hat t₀ - w t₀)‖ := by
    rw [← hobs₀, hplant₀]; exact hh_lip (w_hat t₀)
  have hsum_bound :
      ‖WithLp.toLp q (Sum.elim (w_hat t₀ - w t₀) (z_hat t₀ - z t₀))‖ ≤
        (1 + L_h) * ‖WithLp.toLp q (w_hat t₀ - w t₀)‖ := by
    calc ‖WithLp.toLp q (Sum.elim (w_hat t₀ - w t₀) (z_hat t₀ - z t₀))‖
      _ ≤ ‖WithLp.toLp q (w_hat t₀ - w t₀)‖ + ‖WithLp.toLp q (z_hat t₀ - z t₀)‖ :=
          norm_toLp_sumElim_le_add q _ _
      _ ≤ ‖WithLp.toLp q (w_hat t₀ - w t₀)‖ + L_h * ‖WithLp.toLp q (w_hat t₀ - w t₀)‖ := by
          gcongr
      _ = (1 + L_h) * ‖WithLp.toLp q (w_hat t₀ - w t₀)‖ := by ring
  calc ‖WithLp.toLp q (w_hat t - w t)‖
    _ ≤ c * Real.exp (-α * t) *
          ‖WithLp.toLp q (Sum.elim (w_hat t₀ - w t₀) (z_hat t₀ - z t₀))‖ :=
        htrack w_hat z_hat hobs t ht
    _ ≤ c * Real.exp (-α * t) * ((1 + L_h) * ‖WithLp.toLp q (w_hat t₀ - w t₀)‖) := by
        gcongr
    _ = c * (1 + L_h) * Real.exp (-α * t) * ‖WithLp.toLp q (w_hat t₀ - w t₀)‖ := by ring

end ObserverDAE

section ObserverCriterion
variable {n m : Type*}

/-- The observer auxiliary block matrix
$C(t) = \gamma \frac{\partial h}{\partial \hat{w}} +
\frac{\mathrm{d}}{\mathrm{d}t}\left(\frac{\partial h}{\partial \hat{w}}\right) +
\frac{\partial h}{\partial \hat{w}} \frac{\partial k}{\partial \hat{w}}$
(Corollary IV.4, line 1136). -/
def observerAuxBlockC [Fintype n] (H dH : ℝ → Matrix m n ℝ) (A : ℝ → Matrix n n ℝ)
    (γ t : ℝ) : Matrix m n ℝ :=
  γ • H t + dH t + H t * A t

/-- Definitional unfolding of `observerAuxBlockC`. -/
theorem observerAuxBlockC_def [Fintype n] (H dH : ℝ → Matrix m n ℝ)
    (A : ℝ → Matrix n n ℝ) (γ : ℝ) :
    observerAuxBlockC H dH A γ = fun t ↦ γ • H t + dH t + H t * A t := by rfl

@[simp, grind =]
theorem observerAuxBlockC_apply [Fintype n] (H dH : ℝ → Matrix m n ℝ)
    (A : ℝ → Matrix n n ℝ) (γ t : ℝ) :
    observerAuxBlockC H dH A γ t = γ • H t + dH t + H t * A t := by rfl

/-- The observer auxiliary block matrix
$D(t) = -\gamma I + \frac{\partial h}{\partial \hat{w}} \frac{\partial l}{\partial \hat{z}}$
(Corollary IV.4, line 1136) corresponding to $F(t) = -I$. -/
def observerAuxBlockD [Fintype n] [DecidableEq m] (H : ℝ → Matrix m n ℝ)
    (B : ℝ → Matrix n m ℝ) (γ t : ℝ) : Matrix m m ℝ :=
  -(γ • (1 : Matrix m m ℝ)) + H t * B t

/-- Definitional unfolding of `observerAuxBlockD`. -/
theorem observerAuxBlockD_def [Fintype n] [DecidableEq m] (H : ℝ → Matrix m n ℝ)
    (B : ℝ → Matrix n m ℝ) (γ : ℝ) :
    observerAuxBlockD H B γ = fun t ↦ -(γ • (1 : Matrix m m ℝ)) + H t * B t := by rfl

@[simp, grind =]
theorem observerAuxBlockD_apply [Fintype n] [DecidableEq m] (H : ℝ → Matrix m n ℝ)
    (B : ℝ → Matrix n m ℝ) (γ t : ℝ) :
    observerAuxBlockD H B γ t = -(γ • (1 : Matrix m m ℝ)) + H t * B t := by rfl

/-- Specialization of `auxiliaryBlockC`, `auxiliaryBlockD`, and `auxiliaryODEMatrix`
to the observer constraint $g(t, \hat{w}, \hat{z}) = h(t, \hat{w}) - \hat{z}$ where
$E(t) = \frac{\partial h}{\partial \hat{w}}$ and $F(t) = -I$, $\dot{F}(t) = 0$
(Corollary IV.4, line 1136). -/
theorem auxiliaryODEMatrix_observer_eq [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (H dH : ℝ → Matrix m n ℝ) (γ t : ℝ) :
    auxiliaryBlockC H dH A γ t = observerAuxBlockC H dH A γ t ∧
    auxiliaryBlockD (fun _ ↦ -(1 : Matrix m m ℝ)) (fun _ ↦ 0) H B γ t =
      observerAuxBlockD H B γ t ∧
    auxiliaryODEMatrix A B H (fun _ ↦ -(1 : Matrix m m ℝ)) dH (fun _ ↦ 0) γ t =
      Matrix.fromBlocks (A t) (B t)
        (observerAuxBlockC H dH A γ t) (observerAuxBlockD H B γ t) := by
  have hC : auxiliaryBlockC H dH A γ t = observerAuxBlockC H dH A γ t := by
    rw [auxiliaryBlockC_apply, observerAuxBlockC_apply]
  have hD :
      auxiliaryBlockD (fun _ ↦ -(1 : Matrix m m ℝ)) (fun _ ↦ 0) H B γ t =
        observerAuxBlockD H B γ t := by
    simp [auxiliaryBlockD_apply, observerAuxBlockD_apply]
  have hinv : (-(1 : Matrix m m ℝ))⁻¹ = -(1 : Matrix m m ℝ) :=
    Matrix.inv_eq_left_inv (by simp)
  refine ⟨hC, hD, ?_⟩
  rw [auxiliaryODEMatrix_apply, hC, hD, hinv, neg_neg, Matrix.one_mul, Matrix.one_mul]

/-- **Observer variational DAE exponential decay** (Corollary IV.4, lines 1135–1137): if
$(\xi, \nu)$ solves the observer variational DAE system
$\dot{\xi} = A(t)\xi + B(t)\nu$, $0 = H(t)\xi - \nu$ on $[t_0, \infty)$ with differentiable output
Jacobian $H(t)$ and differentiable algebraic component $\nu(t)$, and there exist $\gamma \in
\mathbb{R}$ and a differentiable invertible matrix $M(t)$ such that the weighted auxiliary Jacobian
$J_M(t)$ is continuous on $[t_0, \infty)$ with $\mu_q(J_M(t)) \le -\beta$ and
$\|M(t)^{-1}\|_q \|M(t_0)\|_q \le C_M$, then the observer variation $(\xi(t), \nu(t))$ decays
exponentially at rate $\beta$ on $[t_0, \infty)$. -/
theorem observer_variational_exp_decay_of_lpLogNorm_le
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {H dH : ℝ → Matrix m n ℝ}
    {γ t₀ β C_M : ℝ} {ξ : ℝ → n → ℝ} {ν : ℝ → m → ℝ}
    {M dM : ℝ → Matrix (n ⊕ m) (n ⊕ m) ℝ}
    (hsol : IsVariationalDAESolution A B H (fun _ ↦ -(1 : Matrix m m ℝ)) t₀ ξ ν)
    (hdH : ∀ t ≥ t₀, HasDerivAt H (dH t) t)
    (hν_diff : ∀ t ≥ t₀, DifferentiableAt ℝ ν t)
    (hM_unit : ∀ t ≥ t₀, IsUnit (M t).det)
    (hM_deriv : ∀ t ≥ t₀, HasDerivAt M (dM t) t)
    (hJ_cont : ContinuousOn
      (weightedAuxiliaryJacobian A B H (fun _ ↦ -(1 : Matrix m m ℝ)) dH (fun _ ↦ 0) γ M dM)
      (Ici t₀))
    (hJ_log : ∀ t ≥ t₀,
      Matrix.lpLogNorm q
        (weightedAuxiliaryJacobian A B H (fun _ ↦ -(1 : Matrix m m ℝ)) dH (fun _ ↦ 0) γ M dM t) ≤
        -β)
    (hM_cond : ∀ t ≥ t₀,
      ‖Matrix.toLpCLM q (M t)⁻¹‖ * ‖Matrix.toLpCLM q (M t₀)‖ ≤ C_M) :
    ∀ t ≥ t₀,
      ‖WithLp.toLp q (Sum.elim (ξ t) (ν t))‖ ≤
        C_M * Real.exp (-β * (t - t₀)) * ‖WithLp.toLp q (Sum.elim (ξ t₀) (ν t₀))‖ := by
  have hF_unit : IsUnit (-(1 : Matrix m m ℝ)).det := by
    have h1 : (-(1 : Matrix m m ℝ)) * (-(1 : Matrix m m ℝ)) = 1 := by simp
    exact isUnit_iff_exists_inv.mpr ⟨(-(1 : Matrix m m ℝ)).det, by rw [← det_mul, h1, det_one]⟩
  have hF_deriv : ∀ t : ℝ,
      HasDerivAt (fun _ : ℝ ↦ -(1 : Matrix m m ℝ)) (0 : Matrix m m ℝ) t :=
    fun t ↦ hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hasDerivAt_const t _
  have hEF : ∀ t ≥ t₀,
      IsUnit (-(1 : Matrix m m ℝ)).det ∧
        HasDerivAt H (dH t) t ∧
        HasDerivAt (fun _ : ℝ ↦ -(1 : Matrix m m ℝ)) (0 : Matrix m m ℝ) t :=
    fun t ht ↦ ⟨hF_unit, hdH t ht, hF_deriv t⟩
  have haux := isAuxiliaryODESolution_of_isVariationalDAESolution hEF hsol hν_diff γ
  intro t ht
  exact (auxiliaryODE_exp_decay_of_lpLogNorm_le q haux hM_unit hM_deriv hJ_cont hJ_log
    hM_cond t ht).2

/-- For every observer DAE `obs.toDAE z_out`, the algebraic Jacobian with respect to $\hat{z}$ is
always the negative identity matrix $\frac{\partial g}{\partial \hat{z}} = -I$. -/
theorem TimeVaryingObserver.jacGz_toDAE [Fintype m] [DecidableEq m]
    (obs : TimeVaryingObserver n m) (z_out : ℝ → m → ℝ)
    (t : ℝ) (w_hat : n → ℝ) (z_hat : m → ℝ) :
    (obs.toDAE z_out).jacGz t w_hat z_hat = -(1 : Matrix m m ℝ) := by
  rw [TimeVaryingDAE.jacGz_def]
  have hfd : HasFDerivAt (fun z' : m → ℝ ↦ obs.h t w_hat - z')
      (-(ContinuousLinearMap.id ℝ (m → ℝ))) z_hat :=
    ((hasFDerivAt_const (𝕜 := ℝ) (obs.h t w_hat) z_hat).fun_sub
      (hasFDerivAt_id z_hat)).congr_fderiv (by ext; simp)
  have hfeq : (fun z' ↦ (obs.toDAE z_out).g t w_hat z') = fun z' ↦ obs.h t w_hat - z' :=
    funext fun z' ↦ obs.toDAE_g z_out t w_hat z'
  rw [hfeq, hfd.fderiv]
  ext i j
  simp [LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply]

/-- Every observer DAE `obs.toDAE z_out` satisfies the global index-1 condition unconditionally. -/
theorem TimeVaryingObserver.isIndexOne_toDAE [Fintype m] [DecidableEq m]
    (obs : TimeVaryingObserver n m) (z_out : ℝ → m → ℝ) :
    (obs.toDAE z_out).IsIndexOne := by
  rw [TimeVaryingDAE.isIndexOne_iff]
  intro t _ w_hat z_hat
  rw [obs.jacGz_toDAE z_out]
  have h1 : (-(1 : Matrix m m ℝ)) * (-(1 : Matrix m m ℝ)) = 1 := by simp
  exact isUnit_iff_exists_inv.mpr ⟨(-(1 : Matrix m m ℝ)).det, by rw [← det_mul, h1, det_one]⟩

/-- **Nonlinear observer DAE contraction (Corollary IV.4, lines 1135–1137)**: if the observer
DAE `obs.toDAE z_out` has $C^1$ vector field $f$, differentiable constraint $g$, a $C^1$ global
flow $(\varphi, \psi)$ with bounded initial output Jacobian $\|H(t_0, w_0)\|_q \le K_0$, and a
differentiable invertible matrix $M(t)$ whose two-time condition number is bounded and whose
observer weighted auxiliary Jacobian $J_M(t)$ is continuous with $\mu_q(J_M(t)) \le -\beta < 0$
along every observer trajectory, then `obs.toDAE z_out` is $\ell^q$-contracting on
$[t_0, \infty)$. -/
theorem TimeVaryingObserver.isContracting_toDAE_of_lpLogNorm_le
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (obs : TimeVaryingObserver n m) (z_out : ℝ → m → ℝ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] {t₀ K₀ : ℝ}
    (hf_smooth : ContDiff ℝ 1
      (fun p : ℝ × (n → ℝ) × (m → ℝ) ↦ (obs.toDAE z_out).f p.1 p.2.1 p.2.2))
    (hg_diff : ∀ t ≥ t₀,
      Differentiable ℝ (fun p : (n → ℝ) × (m → ℝ) ↦ (obs.toDAE z_out).g t p.1 p.2))
    {φ : ℝ → (n → ℝ) → (n → ℝ)} {ψ : ℝ → (n → ℝ) → (m → ℝ)}
    (hφ_init : ∀ w₀, φ t₀ w₀ = w₀)
    (hφ_sol : ∀ w₀, (obs.toDAE z_out).IsSolution t₀ (fun t ↦ φ t w₀) (fun t ↦ ψ t w₀))
    (hφ_uniq : ∀ w z, (obs.toDAE z_out).IsSolution t₀ w z →
      ∀ t ≥ t₀, w t = φ t (w t₀) ∧ z t = ψ t (w t₀))
    (hφ_smooth : ContDiff ℝ 1 (Function.uncurry φ))
    (hψ_smooth : ContDiff ℝ 1 (Function.uncurry ψ)) (hK₀ : 0 ≤ K₀)
    (hH_bound : ∀ w₀,
      ‖LinearMap.toContinuousLinearMap
        (Matrix.toLpLin q q ((obs.toDAE z_out).jacGw t₀ w₀ (ψ t₀ w₀)))‖ ≤ K₀)
    {dH : (ℝ → n → ℝ) → (ℝ → m → ℝ) → ℝ → Matrix m n ℝ}
    (hdH : ∀ w z, (obs.toDAE z_out).IsSolution t₀ w z → ∀ t ≥ t₀,
      HasDerivAt (fun s ↦ (obs.toDAE z_out).jacGw s (w s) (z s)) (dH w z t) t)
    {M dM : (ℝ → n → ℝ) → (ℝ → m → ℝ) → ℝ → Matrix (n ⊕ m) (n ⊕ m) ℝ}
    {γ β C_M : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hCM : 0 < C_M)
    (hM_unit : ∀ w z, (obs.toDAE z_out).IsSolution t₀ w z → ∀ t ≥ t₀, IsUnit (M w z t).det)
    (hM_deriv : ∀ w z, (obs.toDAE z_out).IsSolution t₀ w z → ∀ t ≥ t₀,
      HasDerivAt (M w z) (dM w z t) t)
    (hJ_cont : ∀ w z, (obs.toDAE z_out).IsSolution t₀ w z →
      ContinuousOn (fun t ↦
        let A := fun s ↦ (obs.toDAE z_out).jacFw s (w s) (z s)
        let B := fun s ↦ (obs.toDAE z_out).jacFz s (w s) (z s)
        let H := fun s ↦ (obs.toDAE z_out).jacGw s (w s) (z s)
        let A_obs := Matrix.fromBlocks (A t) (B t)
          (observerAuxBlockC H (dH w z) A γ t) (observerAuxBlockD H B γ t)
        dM w z t * (M w z t)⁻¹ + M w z t * A_obs * (M w z t)⁻¹) (Ici t₀))
    (hJ_log : ∀ w z, (obs.toDAE z_out).IsSolution t₀ w z → ∀ t ≥ t₀,
      Matrix.lpLogNorm q
        (let A := fun s ↦ (obs.toDAE z_out).jacFw s (w s) (z s)
         let B := fun s ↦ (obs.toDAE z_out).jacFz s (w s) (z s)
         let H := fun s ↦ (obs.toDAE z_out).jacGw s (w s) (z s)
         let A_obs := Matrix.fromBlocks (A t) (B t)
           (observerAuxBlockC H (dH w z) A γ t) (observerAuxBlockD H B γ t)
         dM w z t * (M w z t)⁻¹ + M w z t * A_obs * (M w z t)⁻¹) ≤ -β)
    (hM_cond : ∀ w z, (obs.toDAE z_out).IsSolution t₀ w z → ∀ t ≥ t₀,
      ‖Matrix.toLpCLM q (M w z t)⁻¹‖ * ‖Matrix.toLpCLM q (M w z t₀)‖ ≤ C_M) :
    (obs.toDAE z_out).IsContracting q t₀ := by
  have hF_eq : ∀ (w : ℝ → n → ℝ) (z : ℝ → m → ℝ) (s : ℝ),
      (obs.toDAE z_out).jacGz s (w s) (z s) = -(1 : Matrix m m ℝ) :=
    fun w z s ↦ obs.jacGz_toDAE z_out s (w s) (z s)
  have hF_unit : ∀ t w z, IsUnit ((obs.toDAE z_out).jacGz t w z).det := fun t w z ↦ by
    rw [obs.jacGz_toDAE z_out]
    have h1 : (-(1 : Matrix m m ℝ)) * (-(1 : Matrix m m ℝ)) = 1 := by simp
    exact isUnit_iff_exists_inv.mpr ⟨(-(1 : Matrix m m ℝ)).det, by rw [← det_mul, h1, det_one]⟩
  have hF_inv : (-(1 : Matrix m m ℝ))⁻¹ = -(1 : Matrix m m ℝ) := Matrix.inv_eq_left_inv (by simp)
  have hinit_sens : ∀ w₀, IsUnit ((obs.toDAE z_out).jacGz t₀ w₀ (ψ t₀ w₀)).det ∧
      ‖LinearMap.toContinuousLinearMap (Matrix.toLpLin q q
        (((obs.toDAE z_out).jacGz t₀ w₀ (ψ t₀ w₀))⁻¹ *
          (obs.toDAE z_out).jacGw t₀ w₀ (ψ t₀ w₀)))‖ ≤ K₀ := by
    intro w₀
    refine ⟨hF_unit t₀ w₀ (ψ t₀ w₀), ?_⟩
    rw [obs.jacGz_toDAE z_out, hF_inv, Matrix.neg_mul, Matrix.one_mul]
    have hneg :
        LinearMap.toContinuousLinearMap
          (Matrix.toLpLin q q (-((obs.toDAE z_out).jacGw t₀ w₀ (ψ t₀ w₀)))) =
        -(LinearMap.toContinuousLinearMap
          (Matrix.toLpLin q q ((obs.toDAE z_out).jacGw t₀ w₀ (ψ t₀ w₀)))) := by
      ext x i
      simp
    rw [hneg, norm_neg]
    exact hH_bound w₀
  have hEF : ∀ w z, (obs.toDAE z_out).IsSolution t₀ w z → ∀ t ≥ t₀,
      IsUnit ((obs.toDAE z_out).jacGz t (w t) (z t)).det ∧
      HasDerivAt (fun s ↦ (obs.toDAE z_out).jacGw s (w s) (z s)) (dH w z t) t ∧
      HasDerivAt (fun s ↦ (obs.toDAE z_out).jacGz s (w s) (z s)) 0 t := by
    intro w z hwz t ht
    refine ⟨hF_unit t (w t) (z t), hdH w z hwz t ht, ?_⟩
    simp_rw [hF_eq w z]
    exact hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_const t _
  have hJ_eq : ∀ (w : ℝ → n → ℝ) (z : ℝ → m → ℝ) (t : ℝ),
      weightedAuxiliaryJacobian
        (fun s ↦ (obs.toDAE z_out).jacFw s (w s) (z s))
        (fun s ↦ (obs.toDAE z_out).jacFz s (w s) (z s))
        (fun s ↦ (obs.toDAE z_out).jacGw s (w s) (z s))
        (fun s ↦ (obs.toDAE z_out).jacGz s (w s) (z s))
        (dH w z) (fun _ ↦ 0) γ (M w z) (dM w z) t =
      (let A := fun s ↦ (obs.toDAE z_out).jacFw s (w s) (z s)
       let B := fun s ↦ (obs.toDAE z_out).jacFz s (w s) (z s)
       let H := fun s ↦ (obs.toDAE z_out).jacGw s (w s) (z s)
       let A_obs := Matrix.fromBlocks (A t) (B t)
         (observerAuxBlockC H (dH w z) A γ t) (observerAuxBlockD H B γ t)
       dM w z t * (M w z t)⁻¹ + M w z t * A_obs * (M w z t)⁻¹) := by
    intro w z t
    rw [weightedAuxiliaryJacobian_apply]
    simp_rw [hF_eq w z]
    have haux := (auxiliaryODEMatrix_observer_eq
      (fun s ↦ (obs.toDAE z_out).jacFw s (w s) (z s))
      (fun s ↦ (obs.toDAE z_out).jacFz s (w s) (z s))
      (fun s ↦ (obs.toDAE z_out).jacGw s (w s) (z s)) (dH w z) γ t).2.2
    rw [haux]
  refine (obs.toDAE z_out).isContracting_of_weightedAuxiliaryJacobian_lpLogNorm_le q hf_smooth
    hg_diff hφ_init hφ_sol hφ_uniq hφ_smooth hψ_smooth hK₀ hinit_sens hEF hγ.le hβ hCM
    hM_unit hM_deriv (fun w z hwz ↦ ?_) (fun w z hwz t ht ↦ ?_) hM_cond
  · exact (hJ_cont w z hwz).congr fun s _ ↦ hJ_eq w z s
  · rw [hJ_eq w z t]
    exact hJ_log w z hwz t ht

/-- **Exponential observer tracking under Corollary IV.4**:
under the weighted auxiliary Jacobian hypotheses of
`TimeVaryingObserver.isContracting_toDAE_of_lpLogNorm_le` for a plant solution $(w, z)$, every
observer trajectory $(\hat{w}, \hat{z})$ exponentially tracks $w(t)$ as
$\|\hat{w}(t) - w(t)\|_q \le c e^{-\alpha t} \|\hat{w}(t_0) - w(t_0)\|_q$, where Lipschitz
continuity of $w_0 \mapsto h(t_0, w_0)$ with constant $K_0$ follows from the initial output
Jacobian bound `hH_bound`. -/
theorem TimeVaryingObserver.isObserver_of_lpLogNorm_le
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (obs : TimeVaryingObserver n m) (q : ℝ≥0∞) [Fact (1 ≤ q)] {t₀ K₀ : ℝ}
    {w : ℝ → n → ℝ} {z : ℝ → m → ℝ}
    (hplant : obs.toTimeVaryingPlant.IsSolution t₀ w z)
    (hf_smooth : ContDiff ℝ 1
      (fun p : ℝ × (n → ℝ) × (m → ℝ) ↦ (obs.toDAE z).f p.1 p.2.1 p.2.2))
    (hg_diff : ∀ t ≥ t₀,
      Differentiable ℝ (fun p : (n → ℝ) × (m → ℝ) ↦ (obs.toDAE z).g t p.1 p.2))
    {φ : ℝ → (n → ℝ) → (n → ℝ)} {ψ : ℝ → (n → ℝ) → (m → ℝ)}
    (hφ_init : ∀ w₀, φ t₀ w₀ = w₀)
    (hφ_sol : ∀ w₀, (obs.toDAE z).IsSolution t₀ (fun t ↦ φ t w₀) (fun t ↦ ψ t w₀))
    (hφ_uniq : ∀ w' z', (obs.toDAE z).IsSolution t₀ w' z' →
      ∀ t ≥ t₀, w' t = φ t (w' t₀) ∧ z' t = ψ t (w' t₀))
    (hφ_smooth : ContDiff ℝ 1 (Function.uncurry φ))
    (hψ_smooth : ContDiff ℝ 1 (Function.uncurry ψ)) (hK₀ : 0 ≤ K₀)
    (hH_bound : ∀ w₀,
      ‖LinearMap.toContinuousLinearMap
        (Matrix.toLpLin q q ((obs.toDAE z).jacGw t₀ w₀ (ψ t₀ w₀)))‖ ≤ K₀)
    {dH : (ℝ → n → ℝ) → (ℝ → m → ℝ) → ℝ → Matrix m n ℝ}
    (hdH : ∀ w' z', (obs.toDAE z).IsSolution t₀ w' z' → ∀ t ≥ t₀,
      HasDerivAt (fun s ↦ (obs.toDAE z).jacGw s (w' s) (z' s)) (dH w' z' t) t)
    {M dM : (ℝ → n → ℝ) → (ℝ → m → ℝ) → ℝ → Matrix (n ⊕ m) (n ⊕ m) ℝ}
    {γ β C_M : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hCM : 0 < C_M)
    (hM_unit : ∀ w' z', (obs.toDAE z).IsSolution t₀ w' z' → ∀ t ≥ t₀, IsUnit (M w' z' t).det)
    (hM_deriv : ∀ w' z', (obs.toDAE z).IsSolution t₀ w' z' → ∀ t ≥ t₀,
      HasDerivAt (M w' z') (dM w' z' t) t)
    (hJ_cont : ∀ w' z', (obs.toDAE z).IsSolution t₀ w' z' →
      ContinuousOn (fun t ↦
        let A := fun s ↦ (obs.toDAE z).jacFw s (w' s) (z' s)
        let B := fun s ↦ (obs.toDAE z).jacFz s (w' s) (z' s)
        let H := fun s ↦ (obs.toDAE z).jacGw s (w' s) (z' s)
        let A_obs := Matrix.fromBlocks (A t) (B t)
          (observerAuxBlockC H (dH w' z') A γ t) (observerAuxBlockD H B γ t)
        dM w' z' t * (M w' z' t)⁻¹ + M w' z' t * A_obs * (M w' z' t)⁻¹) (Ici t₀))
    (hJ_log : ∀ w' z', (obs.toDAE z).IsSolution t₀ w' z' → ∀ t ≥ t₀,
      Matrix.lpLogNorm q
        (let A := fun s ↦ (obs.toDAE z).jacFw s (w' s) (z' s)
         let B := fun s ↦ (obs.toDAE z).jacFz s (w' s) (z' s)
         let H := fun s ↦ (obs.toDAE z).jacGw s (w' s) (z' s)
         let A_obs := Matrix.fromBlocks (A t) (B t)
           (observerAuxBlockC H (dH w' z') A γ t) (observerAuxBlockD H B γ t)
         dM w' z' t * (M w' z' t)⁻¹ + M w' z' t * A_obs * (M w' z' t)⁻¹) ≤ -β)
    (hM_cond : ∀ w' z', (obs.toDAE z).IsSolution t₀ w' z' → ∀ t ≥ t₀,
      ‖Matrix.toLpCLM q (M w' z' t)⁻¹‖ * ‖Matrix.toLpCLM q (M w' z' t₀)‖ ≤ C_M) :
    ∃ c > 0, ∃ α > 0, ∀ w_hat z_hat, (obs.toDAE z).IsSolution t₀ w_hat z_hat → ∀ t ≥ t₀,
      ‖WithLp.toLp q (w_hat t - w t)‖ ≤
        c * Real.exp (-α * t) * ‖WithLp.toLp q (w_hat t₀ - w t₀)‖ := by
  have hF_inv : (-(1 : Matrix m m ℝ))⁻¹ = -(1 : Matrix m m ℝ) := Matrix.inv_eq_left_inv (by simp)
  have hF_unit : ∀ w₀, IsUnit ((obs.toDAE z).jacGz t₀ w₀ (ψ t₀ w₀)).det := fun w₀ ↦ by
    rw [obs.jacGz_toDAE z]
    have h1 : (-(1 : Matrix m m ℝ)) * (-(1 : Matrix m m ℝ)) = 1 := by simp
    exact isUnit_iff_exists_inv.mpr ⟨(-(1 : Matrix m m ℝ)).det, by rw [← det_mul, h1, det_one]⟩
  have hψ_eq_h : ∀ w₀, ψ t₀ w₀ = obs.h t₀ w₀ := fun w₀ ↦ by
    have h0 := ((TimeVaryingDAE.isSolution_iff _ _ _ _).mp (hφ_sol w₀) t₀ le_rfl).2
    simp only [TimeVaryingObserver.toDAE_g, hφ_init w₀, sub_eq_zero] at h0
    exact h0.symm
  have hψ_diff : Differentiable ℝ (ψ t₀) :=
    (hψ_smooth.differentiable one_ne_zero).comp
      ((differentiable_const t₀).prodMk differentiable_id)
  have hh_lip : ∀ w_hat₀,
      ‖WithLp.toLp q (obs.h t₀ w_hat₀ - obs.h t₀ (w t₀))‖ ≤
        K₀ * ‖WithLp.toLp q (w_hat₀ - w t₀)‖ := by
    intro w_hat₀
    let d : n → ℝ := w_hat₀ - w t₀
    let e_m := (PiLp.continuousLinearEquiv q ℝ (fun _ : m ↦ ℝ)).symm
    let Γ : ℝ → WithLp q (m → ℝ) := fun θ ↦ e_m (ψ t₀ (w t₀ + θ • d))
    let Γ' : ℝ → WithLp q (m → ℝ) :=
      fun θ ↦ e_m (fderiv ℝ (ψ t₀) (w t₀ + θ • d) d)
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Γ) (f' := Γ') (s := Icc (0 : ℝ) 1) (x := 0) (y := 1)
      (C := K₀ * ‖WithLp.toLp q d‖)
      (fun θ _ ↦ by
        have hline : HasDerivAt (fun s : ℝ ↦ w t₀ + s • d) d θ :=
          (((hasDerivAt_id θ).smul_const d).const_add (w t₀)).congr_deriv (by simp)
        exact (e_m.hasFDerivAt.comp_hasDerivAt θ
          ((hψ_diff _).hasFDerivAt.comp_hasDerivAt θ hline)).hasDerivWithinAt)
      (fun θ _ ↦ by
        let u := w t₀ + θ • d
        have hadm : ∀ᶠ w' in 𝓝 u, (obs.toDAE z).g t₀ w' (ψ t₀ w') = 0 :=
          Filter.Eventually.of_forall fun w' ↦ by
            simpa [hφ_init w'] using
              ((TimeVaryingDAE.isSolution_iff _ _ _ _).mp (hφ_sol w') t₀ le_rfl).2
        have hsens : ‖LinearMap.toContinuousLinearMap
            (Matrix.toLpLin q q (((obs.toDAE z).jacGz t₀ u (ψ t₀ u))⁻¹ *
              (obs.toDAE z).jacGw t₀ u (ψ t₀ u)))‖ ≤ K₀ := by
          rw [obs.jacGz_toDAE z, hF_inv, Matrix.neg_mul, Matrix.one_mul]
          have hneg : LinearMap.toContinuousLinearMap
              (Matrix.toLpLin q q (-((obs.toDAE z).jacGw t₀ u (ψ t₀ u)))) =
              -(LinearMap.toContinuousLinearMap
                (Matrix.toLpLin q q ((obs.toDAE z).jacGw t₀ u (ψ t₀ u)))) := by
            ext x i; simp
          rw [hneg, norm_neg]
          exact hH_bound u
        have hvar := ((obs.toDAE z).norm_initial_algebraic_variation_le q
          (hψ_diff u) hadm (hg_diff t₀ le_rfl (u, ψ t₀ u)) (hF_unit u) hsens d).1
        let H_clm := LinearMap.toContinuousLinearMap
          (Matrix.toLpLin q q ((obs.toDAE z).jacGw t₀ u (ψ t₀ u)))
        have heq : Γ' θ = H_clm (WithLp.toLp q d) := by
          have hvar' : fderiv ℝ (ψ t₀) (w t₀ + θ • d) d =
              (obs.toDAE z).jacGw t₀ u (ψ t₀ u) *ᵥ d := by
            rw [hvar, obs.jacGz_toDAE z, hF_inv, Matrix.neg_mul, Matrix.one_mul, neg_neg]
          ext j
          change (e_m (fderiv ℝ (ψ t₀) (w t₀ + θ • d) d)) j = (H_clm (WithLp.toLp q d)) j
          rw [hvar']
          simp [e_m, H_clm, Matrix.toLpLin_apply]
        rw [heq]
        exact (H_clm.le_opNorm _).trans (mul_le_mul_of_nonneg_right (hH_bound u) (norm_nonneg _)))
      (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    simp only [sub_zero, norm_one, mul_one] at hmv
    have hdiff_eq : Γ 1 - Γ 0 = WithLp.toLp q (obs.h t₀ w_hat₀ - obs.h t₀ (w t₀)) := by
      have h1 : w t₀ + (1 : ℝ) • d = w_hat₀ := by simp [d]
      have h0 : w t₀ + (0 : ℝ) • d = w t₀ := by simp
      ext j
      change ψ t₀ (w t₀ + (1 : ℝ) • d) j - ψ t₀ (w t₀ + (0 : ℝ) • d) j =
        obs.h t₀ w_hat₀ j - obs.h t₀ (w t₀) j
      rw [h1, h0, hψ_eq_h, hψ_eq_h]
    rwa [hdiff_eq] at hmv
  exact obs.exp_tracking_state_of_isContracting q hK₀ hplant
    (obs.isContracting_toDAE_of_lpLogNorm_le z q hf_smooth hg_diff hφ_init hφ_sol hφ_uniq
      hφ_smooth hψ_smooth hK₀ hH_bound hdH hγ hβ hCM hM_unit hM_deriv hJ_cont hJ_log hM_cond)
    hh_lip

end ObserverCriterion

/-! ### Example IV.5: Khalil's unstable time-varying ODE system and Luenberger observer -/

/-- Khalil's unstable time-varying state matrix (Eq. (54)). -/
noncomputable def khalilPlantMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then -1 + (3 / 2 : ℝ) * Real.cos t ^ 2
      else 1 - (3 / 2 : ℝ) * Real.sin t * Real.cos t
    else (if j = 0 then -1 - (3 / 2 : ℝ) * Real.sin t * Real.cos t
      else -1 + (3 / 2 : ℝ) * Real.sin t ^ 2)

/-- Definitional unfolding of `khalilPlantMatrix`. -/
theorem khalilPlantMatrix_def (t : ℝ) :
    khalilPlantMatrix t =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then -1 + (3 / 2 : ℝ) * Real.cos t ^ 2
          else 1 - (3 / 2 : ℝ) * Real.sin t * Real.cos t
        else (if j = 0 then -1 - (3 / 2 : ℝ) * Real.sin t * Real.cos t
          else -1 + (3 / 2 : ℝ) * Real.sin t ^ 2) := by rfl

@[simp, grind =]
theorem khalilPlantMatrix_apply (t : ℝ) (i j : Fin 2) :
    khalilPlantMatrix t i j =
      if i = 0 then
        if j = 0 then -1 + (3 / 2 : ℝ) * Real.cos t ^ 2
        else 1 - (3 / 2 : ℝ) * Real.sin t * Real.cos t
      else (if j = 0 then -1 - (3 / 2 : ℝ) * Real.sin t * Real.cos t
        else -1 + (3 / 2 : ℝ) * Real.sin t ^ 2) := by rfl

/-- The explicit exponentially growing trajectory
$w(t) = \begin{bmatrix} e^{t/2}\cos t \\ -e^{t/2}\sin t \end{bmatrix}$
witnessing the instability of Khalil's time-varying plant (Eq. (54)). -/
noncomputable def khalilUnstableTrajectory (t : ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then Real.exp (t / 2) * Real.cos t else -Real.exp (t / 2) * Real.sin t

/-- Definitional unfolding of `khalilUnstableTrajectory`. -/
theorem khalilUnstableTrajectory_def (t : ℝ) :
    khalilUnstableTrajectory t =
      fun i ↦
        if i = 0 then Real.exp (t / 2) * Real.cos t else -Real.exp (t / 2) * Real.sin t := by rfl

@[simp, grind =]
theorem khalilUnstableTrajectory_apply (t : ℝ) (i : Fin 2) :
    khalilUnstableTrajectory t i =
      if i = 0 then Real.exp (t / 2) * Real.cos t else -Real.exp (t / 2) * Real.sin t := by rfl

/-- The trajectory `khalilUnstableTrajectory` is an exact solution of Khalil's time-varying
linear ODE system $\dot{w}(t) = A(t) w(t)$ (Eq. (54)) for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_khalilPlant_unstable_trajectory (t : ℝ) :
    HasDerivAt khalilUnstableTrajectory
      (khalilPlantMatrix t *ᵥ khalilUnstableTrajectory t) t := by
  rw [hasDerivAt_pi]
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (s / 2)) (Real.exp (t / 2) * (1 / 2)) t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).div_const (2 : ℝ)).exp
  intro i
  fin_cases i
  · have hd0 : HasDerivAt (fun s : ℝ ↦ Real.exp (s / 2) * Real.cos s)
        (Real.exp (t / 2) * (1 / 2) * Real.cos t + Real.exp (t / 2) * (-Real.sin t)) t :=
      hexp.mul (Real.hasDerivAt_cos t)
    simp only [Fin.zero_eta, Fin.isValue, khalilUnstableTrajectory_apply, ↓reduceIte]
    refine hd0.congr_deriv ?_
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, khalilPlantMatrix_apply,
      ↓reduceIte, one_ne_zero, khalilUnstableTrajectory_apply]
    linear_combination -(3 / 2 : ℝ) * Real.exp (t / 2) * Real.cos t * Real.sin_sq_add_cos_sq t
  · have hd1 : HasDerivAt (fun s : ℝ ↦ -Real.exp (s / 2) * Real.sin s)
        (-(Real.exp (t / 2) * (1 / 2)) * Real.sin t + -Real.exp (t / 2) * Real.cos t) t :=
      (hexp.neg).mul (Real.hasDerivAt_sin t)
    simp only [Fin.mk_one, Fin.isValue, khalilUnstableTrajectory_apply, one_ne_zero, ↓reduceIte]
    refine hd1.congr_deriv ?_
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, khalilPlantMatrix_apply,
      one_ne_zero, ↓reduceIte, khalilUnstableTrajectory_apply]
    linear_combination (3 / 2 : ℝ) * Real.exp (t / 2) * Real.sin t * Real.sin_sq_add_cos_sq t

/-- The Euclidean norm of `khalilUnstableTrajectory t` grows exponentially as $e^{t/2}$ for all
$t \in \mathbb{R}$. -/
theorem norm_khalilPlant_unstable_trajectory_eq_exp (t : ℝ) :
    ‖WithLp.toLp 2 (khalilUnstableTrajectory t)‖ = Real.exp (t / 2) := by
  have hsq : ‖WithLp.toLp 2 (khalilUnstableTrajectory t)‖ ^ 2 = Real.exp (t / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, khalilUnstableTrajectory_apply, ↓reduceIte,
      one_ne_zero, Real.norm_eq_abs, sq_abs]
    calc (Real.exp (t / 2) * Real.cos t) ^ 2 + (-Real.exp (t / 2) * Real.sin t) ^ 2
      _ = Real.exp (t / 2) ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
      _ = Real.exp (t / 2) ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (Real.exp_nonneg _)]

/-- First Luenberger observer gain $k_1(t) = -\frac{3}{2}\cos^2 t$ (Example IV.5, line 1188). -/
noncomputable def khalilGainK1 (t : ℝ) : ℝ := -(3 / 2 : ℝ) * Real.cos t ^ 2

/-- Definitional unfolding of `khalilGainK1`. -/
theorem khalilGainK1_def (t : ℝ) : khalilGainK1 t = -(3 / 2 : ℝ) * Real.cos t ^ 2 := by rfl

/-- Second Luenberger observer gain $k_2(t) = -1 + \frac{3}{2}\sin t\cos t$
(Example IV.5, line 1188). -/
noncomputable def khalilGainK2 (t : ℝ) : ℝ := -1 + (3 / 2 : ℝ) * Real.sin t * Real.cos t

/-- Definitional unfolding of `khalilGainK2`. -/
theorem khalilGainK2_def (t : ℝ) :
    khalilGainK2 t = -1 + (3 / 2 : ℝ) * Real.sin t * Real.cos t := by rfl

/-- The $3 \times 3$ auxiliary ODE matrix of Khalil's Luenberger observer at $\gamma = 1$
(Example IV.5, lines 1180–1185). -/
noncomputable def khalilObserverAuxMatrix (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then -1 + (3 / 2 : ℝ) * Real.cos t ^ 2
      else if j = 1 then 1 - (3 / 2 : ℝ) * Real.sin t * Real.cos t else khalilGainK1 t
    else if i = 1 then
      if j = 0 then -1 - (3 / 2 : ℝ) * Real.sin t * Real.cos t
      else if j = 1 then -1 + (3 / 2 : ℝ) * Real.sin t ^ 2 else khalilGainK2 t
    else
      if j = 0 then (3 / 2 : ℝ) * Real.cos t ^ 2
      else if j = 1 then 1 - (3 / 2 : ℝ) * Real.sin t * Real.cos t else khalilGainK1 t - 1

/-- Definitional unfolding of `khalilObserverAuxMatrix`. -/
theorem khalilObserverAuxMatrix_def (t : ℝ) :
    khalilObserverAuxMatrix t =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then -1 + (3 / 2 : ℝ) * Real.cos t ^ 2
          else if j = 1 then 1 - (3 / 2 : ℝ) * Real.sin t * Real.cos t else khalilGainK1 t
        else if i = 1 then
          if j = 0 then -1 - (3 / 2 : ℝ) * Real.sin t * Real.cos t
          else if j = 1 then -1 + (3 / 2 : ℝ) * Real.sin t ^ 2 else khalilGainK2 t
        else
          if j = 0 then (3 / 2 : ℝ) * Real.cos t ^ 2
          else if j = 1 then 1 - (3 / 2 : ℝ) * Real.sin t * Real.cos t else khalilGainK1 t - 1 := by
  rfl

@[simp, grind =]
theorem khalilObserverAuxMatrix_apply (t : ℝ) (i j : Fin 3) :
    khalilObserverAuxMatrix t i j =
      if i = 0 then
        if j = 0 then -1 + (3 / 2 : ℝ) * Real.cos t ^ 2
        else if j = 1 then 1 - (3 / 2 : ℝ) * Real.sin t * Real.cos t else khalilGainK1 t
      else if i = 1 then
        if j = 0 then -1 - (3 / 2 : ℝ) * Real.sin t * Real.cos t
        else if j = 1 then -1 + (3 / 2 : ℝ) * Real.sin t ^ 2 else khalilGainK2 t
      else
        if j = 0 then (3 / 2 : ℝ) * Real.cos t ^ 2
        else if j = 1 then 1 - (3 / 2 : ℝ) * Real.sin t * Real.cos t else khalilGainK1 t - 1 := by
  rfl

/-- The bottom row of `khalilObserverAuxMatrix t` coincides with the observer auxiliary
blocks `observerAuxBlockC` and `observerAuxBlockD` at $\gamma = 1$ for output Jacobian
$H = \begin{bmatrix} 1 & 0 \end{bmatrix}$ and gain matrix
$B(t) = \begin{bmatrix} k_1(t) \\ k_2(t) \end{bmatrix}$. -/
theorem khalilObserverAuxMatrix_block_eq (t : ℝ) :
    let H : ℝ → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let dH : ℝ → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ 0
    let B : ℝ → Matrix (Fin 2) (Fin 1) ℝ :=
      fun s ↦ Matrix.of fun i _ ↦ if i = 0 then khalilGainK1 s else khalilGainK2 s
    observerAuxBlockC H dH khalilPlantMatrix 1 t 0 0 = khalilObserverAuxMatrix t 2 0 ∧
    observerAuxBlockC H dH khalilPlantMatrix 1 t 0 1 = khalilObserverAuxMatrix t 2 1 ∧
    observerAuxBlockD H B 1 t 0 0 = khalilObserverAuxMatrix t 2 2 := by
  dsimp only
  refine ⟨by simp [observerAuxBlockC_apply, Matrix.mul_apply, Fin.sum_univ_two],
    by simp [observerAuxBlockC_apply, Matrix.mul_apply, Fin.sum_univ_two],
    by simp [observerAuxBlockD_apply, Matrix.mul_apply, Fin.sum_univ_two]; ring⟩

/-- The symmetric Riccati matrix factor (Example IV.5, line 1196). -/
noncomputable def khalilRiccatiMatrix (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then -4 + 3 * Real.cos t ^ 2 else if j = 1 then -3 * Real.sin t * Real.cos t else 0
    else if i = 1 then
      if j = 0 then -3 * Real.sin t * Real.cos t else if j = 1 then -4 + 3 * Real.sin t ^ 2 else 0
    else (if j = 0 then 0 else if j = 1 then 0 else -3 * Real.cos t ^ 2 - 4)

/-- Definitional unfolding of `khalilRiccatiMatrix`. -/
theorem khalilRiccatiMatrix_def (t : ℝ) :
    khalilRiccatiMatrix t =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then -4 + 3 * Real.cos t ^ 2
          else if j = 1 then -3 * Real.sin t * Real.cos t else 0
        else if i = 1 then
          if j = 0 then -3 * Real.sin t * Real.cos t
          else if j = 1 then -4 + 3 * Real.sin t ^ 2 else 0
        else (if j = 0 then 0 else if j = 1 then 0 else -3 * Real.cos t ^ 2 - 4) := by rfl

@[simp, grind =]
theorem khalilRiccatiMatrix_apply (t : ℝ) (i j : Fin 3) :
    khalilRiccatiMatrix t i j =
      if i = 0 then
        if j = 0 then -4 + 3 * Real.cos t ^ 2 else if j = 1 then -3 * Real.sin t * Real.cos t else 0
      else if i = 1 then
        if j = 0 then -3 * Real.sin t * Real.cos t else if j = 1 then -4 + 3 * Real.sin t ^ 2 else 0
      else (if j = 0 then 0 else if j = 1 then 0 else -3 * Real.cos t ^ 2 - 4) := by rfl

/-- **Quadratic form bound for Khalil's observer Riccati matrix** (line 1196):
for all $t \in \mathbb{R}$ and $x \in \mathbb{R}^3$,
$\langle x, J_{\mathrm{Ric}}(t) x \rangle \le -\|x\|_2^2$. -/
theorem inner_khalilRiccatiMatrix_le_neg_norm_sq (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, Matrix.toLpCLM 2 (khalilRiccatiMatrix t) x⟫_ℝ ≤ -‖x‖ ^ 2 := by
  rw [PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Matrix.toLpCLM_apply, WithLp.ofLp_toLp, mulVec, dotProduct, Fin.sum_univ_three,
    Fin.isValue, khalilRiccatiMatrix_apply, ↓reduceIte, one_ne_zero,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  have hid :
      -(x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2) -
        (((-4 + 3 * Real.cos t ^ 2) * x.ofLp 0 + -3 * Real.sin t * Real.cos t * x.ofLp 1 +
            0 * x.ofLp 2) * x.ofLp 0 +
          (-3 * Real.sin t * Real.cos t * x.ofLp 0 + (-4 + 3 * Real.sin t ^ 2) * x.ofLp 1 +
            0 * x.ofLp 2) * x.ofLp 1 +
          (0 * x.ofLp 0 + 0 * x.ofLp 1 + (-3 * Real.cos t ^ 2 - 4) * x.ofLp 2) * x.ofLp 2) =
        3 * (x.ofLp 0 * Real.sin t + x.ofLp 1 * Real.cos t) ^ 2 +
          3 * x.ofLp 2 ^ 2 + 3 * (x.ofLp 2 * Real.cos t) ^ 2 := by
    linear_combination -3 * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * Real.sin_sq_add_cos_sq t
  nlinarith [sq_nonneg (x.ofLp 0 * Real.sin t + x.ofLp 1 * Real.cos t),
    sq_nonneg (x.ofLp 2), sq_nonneg (x.ofLp 2 * Real.cos t)]

/-- **Uniform Euclidean matrix measure bound for Khalil's observer Riccati factor**:
$\mu_2(J_{\mathrm{Ric}}(t)) \le -1$ for all $t \in \mathbb{R}$. -/
theorem lpLogNorm_two_khalilRiccatiMatrix_le_neg_one (t : ℝ) :
    Matrix.lpLogNorm 2 (khalilRiccatiMatrix t) ≤ -1 := by
  refine (lpLogNorm_two_le_iff_inner_le (khalilRiccatiMatrix t) (-1)).mpr fun x ↦ ?_
  linarith [inner_khalilRiccatiMatrix_le_neg_norm_sq t x]

/-- The unstable time-varying ODE plant (Eq. (54), lines 1140–1154; Example IV.5) with
output $z = w_1$. -/
noncomputable def ex3Plant : TimeVaryingPlant (Fin 2) (Fin 1) where
  k t w i :=
    if i = 0 then
      (-1 + (3 / 2 : ℝ) * Real.cos t ^ 2) * w 0 + (1 - (3 / 2 : ℝ) * Real.sin t * Real.cos t) * w 1
    else
      (-1 - (3 / 2 : ℝ) * Real.sin t * Real.cos t) * w 0 + (-1 + (3 / 2 : ℝ) * Real.sin t ^ 2) * w 1
  h _ w _ := w 0

/-- Definitional unfolding of `ex3Plant`. -/
theorem ex3Plant_def :
    ex3Plant =
      { k := fun t w i ↦
          if i = 0 then
            (-1 + (3 / 2 : ℝ) * Real.cos t ^ 2) * w 0 +
              (1 - (3 / 2 : ℝ) * Real.sin t * Real.cos t) * w 1
          else
            (-1 - (3 / 2 : ℝ) * Real.sin t * Real.cos t) * w 0 +
              (-1 + (3 / 2 : ℝ) * Real.sin t ^ 2) * w 1
        h := fun _ w _ ↦ w 0 } := by rfl

@[simp, grind =]
theorem ex3Plant_k (t : ℝ) (w : Fin 2 → ℝ) (i : Fin 2) :
    ex3Plant.k t w i =
      if i = 0 then
        (-1 + (3 / 2 : ℝ) * Real.cos t ^ 2) * w 0 +
          (1 - (3 / 2 : ℝ) * Real.sin t * Real.cos t) * w 1
      else
        (-1 - (3 / 2 : ℝ) * Real.sin t * Real.cos t) * w 0 +
          (-1 + (3 / 2 : ℝ) * Real.sin t ^ 2) * w 1 := by rfl

@[simp, grind =]
theorem ex3Plant_h (t : ℝ) (w : Fin 2 → ℝ) (i : Fin 1) : ex3Plant.h t w i = w 0 := by rfl

/-- The Luenberger observer (Example IV.5, lines 1158–1188) with gains
$k_1(t) = -\frac{3}{2}\cos^2 t$ and $k_2(t) = -1 + \frac{3}{2}\sin t \cos t$. -/
noncomputable def ex3Observer : TimeVaryingObserver (Fin 2) (Fin 1) where
  toTimeVaryingPlant := ex3Plant
  l t z_hat z i :=
    if i = 0 then (-(3 / 2 : ℝ) * Real.cos t ^ 2) * (z_hat 0 - z 0)
    else (-1 + (3 / 2 : ℝ) * Real.sin t * Real.cos t) * (z_hat 0 - z 0)
  l_diag_zero := by intro t z; ext i; simp

/-- Definitional unfolding of `ex3Observer`. -/
theorem ex3Observer_def :
    ex3Observer.toTimeVaryingPlant = ex3Plant ∧
    ∀ t z_hat z i,
      ex3Observer.l t z_hat z i =
        if i = 0 then (-(3 / 2 : ℝ) * Real.cos t ^ 2) * (z_hat 0 - z 0)
        else (-1 + (3 / 2 : ℝ) * Real.sin t * Real.cos t) * (z_hat 0 - z 0) := by
  exact ⟨rfl, fun _ _ _ _ ↦ rfl⟩

@[simp, grind =]
theorem ex3Observer_k (t : ℝ) (w : Fin 2 → ℝ) : ex3Observer.k t w = ex3Plant.k t w := by rfl

@[simp, grind =]
theorem ex3Observer_h (t : ℝ) (w : Fin 2 → ℝ) : ex3Observer.h t w = ex3Plant.h t w := by rfl

@[simp, grind =]
theorem ex3Observer_l (t : ℝ) (z_hat z : Fin 1 → ℝ) (i : Fin 2) :
    ex3Observer.l t z_hat z i =
      if i = 0 then (-(3 / 2 : ℝ) * Real.cos t ^ 2) * (z_hat 0 - z 0)
      else (-1 + (3 / 2 : ℝ) * Real.sin t * Real.cos t) * (z_hat 0 - z 0) := by rfl

/-- For any $C^\infty$ output signal $z_{\mathrm{out}}$, the observer DAE
`ex3Observer.toDAE z_out` is $C^\infty$ smooth on $\mathbb{R} \times \mathbb{R}^2 \times
\mathbb{R}^1$. -/
theorem contDiff_ex3Observer {z_out : ℝ → Fin 1 → ℝ} (hz : ContDiff ℝ (⊤ : ℕ∞) z_out) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun x : ℝ × (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦
        ((ex3Observer.toDAE z_out).f x.1 x.2.1 x.2.2,
          (ex3Observer.toDAE z_out).g x.1 x.2.1 x.2.2)) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ContDiff.prodMk (contDiff_pi.mpr fun i ↦ ?_) (contDiff_pi.mpr fun j ↦ ?_)
  · rcases fin_two_cases i with rfl | rfl
    · simp only [TimeVaryingObserver.toDAE_f, Pi.add_apply, ex3Observer_k, ex3Plant_k,
        ex3Observer_l, ↓reduceIte]
      fun_prop
    · simp only [TimeVaryingObserver.toDAE_f, Pi.add_apply, ex3Observer_k, ex3Plant_k,
        ex3Observer_l, h10, ↓reduceIte]
      fun_prop
  · rw [Subsingleton.elim j 0]
    simp only [TimeVaryingObserver.toDAE_g, Pi.sub_apply, ex3Observer_h, ex3Plant_h]
    fun_prop

/-- The symmetric $3 \times 3$ matrix
$K(t) = \begin{bmatrix} -4 + 3\cos^2 t & -3\sin t\cos t & 0 \\
-3\sin t\cos t & -4 + 3\sin^2 t & 0 \\ 0 & 0 & -3\cos^2 t - 4 \end{bmatrix}$
appearing in the displayed expression $K(t) e^{-2t} \le -I_3$ on lines 1196–1200 of
`ieeecolor.tex`. -/
noncomputable def ex3SymmetricMatrix (t : ℝ) : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then -4 + 3 * Real.cos t ^ 2 else -3 * Real.sin t * Real.cos t)
      else (if j = 0 then -3 * Real.sin t * Real.cos t else -4 + 3 * Real.sin t ^ 2))
    0 0 (Matrix.of fun _ _ : Fin 1 ↦ -3 * Real.cos t ^ 2 - 4)

/-- Definitional unfolding of `ex3SymmetricMatrix`. -/
theorem ex3SymmetricMatrix_def (t : ℝ) :
    ex3SymmetricMatrix t =
      Matrix.fromBlocks
        (Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then -4 + 3 * Real.cos t ^ 2 else -3 * Real.sin t * Real.cos t)
          else (if j = 0 then -3 * Real.sin t * Real.cos t else -4 + 3 * Real.sin t ^ 2))
        0 0 (Matrix.of fun _ _ : Fin 1 ↦ -3 * Real.cos t ^ 2 - 4) := by rfl

private lemma ex3SymmetricMatrix_quad (t : ℝ) (y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) :
    ⟪y, Matrix.toLpCLM 2 (ex3SymmetricMatrix t) y⟫_ℝ =
      -‖y‖ ^ 2 -
        3 * (Real.sin t * y.ofLp (Sum.inl 0) + Real.cos t * y.ofLp (Sum.inl 1)) ^ 2 -
        (3 + 3 * Real.cos t ^ 2) * (y.ofLp (Sum.inr 0)) ^ 2 := by
  have htrig : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hnorm : ‖y‖ ^ 2 =
      (y.ofLp (Sum.inl 0)) ^ 2 + (y.ofLp (Sum.inl 1)) ^ 2 + (y.ofLp (Sum.inr 0)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fin.sum_univ_one]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [hnorm, Matrix.toLpCLM_apply, PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
    Fin.sum_univ_one]
  simp only [RCLike.inner_apply, conj_trivial, ex3SymmetricMatrix_def, mulVec, dotProduct,
    Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.of_apply,
    Matrix.zero_apply, ↓reduceIte, h10]
  linear_combination (3 * (y.ofLp (Sum.inl 0)) ^ 2 + 3 * (y.ofLp (Sum.inl 1)) ^ 2) * htrig

private noncomputable def ex3UnitTestVec (t : ℝ) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
  WithLp.toLp 2
    (Sum.elim (fun i : Fin 2 ↦ if i = 0 then Real.cos t else -Real.sin t) (fun _ : Fin 1 ↦ 0))

private lemma ex3UnitTestVec_norm_sq (t : ℝ) : ‖ex3UnitTestVec t‖ ^ 2 = 1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
    Fin.sum_univ_one]
  simp only [ex3UnitTestVec, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, h10, RCLike.inner_apply,
    conj_trivial]
  linear_combination Real.cos_sq_add_sin_sq t

private lemma ex3UnitTestVec_quad (t : ℝ) :
    ⟪ex3UnitTestVec t, Matrix.toLpCLM 2 (ex3SymmetricMatrix t) (ex3UnitTestVec t)⟫_ℝ = -1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [ex3SymmetricMatrix_quad, ex3UnitTestVec_norm_sq]
  simp only [ex3UnitTestVec, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, h10]; ring

/-- Refutation of the displayed matrix inequality $K(t) e^{-2t} \le -I_3$
(Example IV.5, lines 1196–1200): for every $t > 0$, the unit Euclidean vector
$x(t) = [\cos t, -\sin t, 0]^\top$ satisfies $\|x(t)\|_2 = 1$ and
$\langle x(t), (e^{-2t} K(t)) x(t) \rangle = -e^{-2t} > -\|x(t)\|_2^2$, while the Riccati bound
$\langle y, (e^{-2t} K(t)) y \rangle \le -e^{-2t} \|y\|_2^2$ holds for all $y$. -/
theorem ex3DisplayedMatrix_not_le_neg_one {t : ℝ} (ht : 0 < t) :
    (∃ x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1),
      ‖x‖ = 1 ∧
      ⟪x, Matrix.toLpCLM 2 (Real.exp (-2 * t) • ex3SymmetricMatrix t) x⟫_ℝ =
        -Real.exp (-2 * t) ∧
      -‖x‖ ^ 2 < ⟪x, Matrix.toLpCLM 2 (Real.exp (-2 * t) • ex3SymmetricMatrix t) x⟫_ℝ) ∧
    (∀ y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1),
      ⟪y, Matrix.toLpCLM 2 (Real.exp (-2 * t) • ex3SymmetricMatrix t) y⟫_ℝ ≤
        -Real.exp (-2 * t) * ‖y‖ ^ 2) := by
  refine ⟨?_, fun y ↦ ?_⟩
  · let u := ex3UnitTestVec t
    have hu_sq : ‖u‖ ^ 2 = 1 := ex3UnitTestVec_norm_sq t
    have hu_norm : ‖u‖ = 1 := by nlinarith [norm_nonneg u, hu_sq]
    have hu_inner :
        ⟪u, Matrix.toLpCLM 2 (Real.exp (-2 * t) • ex3SymmetricMatrix t) u⟫_ℝ =
          -Real.exp (-2 * t) := by
      rw [Matrix.toLpCLM_smul, smul_apply, real_inner_smul_right,
        ex3UnitTestVec_quad]
      ring
    refine ⟨u, hu_norm, hu_inner, ?_⟩
    rw [hu_sq, hu_inner]; linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0)]
  · rw [Matrix.toLpCLM_smul, smul_apply, real_inner_smul_right,
      ex3SymmetricMatrix_quad]
    have hle :
        -‖y‖ ^ 2 -
          3 * (Real.sin t * y.ofLp (Sum.inl 0) + Real.cos t * y.ofLp (Sum.inl 1)) ^ 2 -
          (3 + 3 * Real.cos t ^ 2) * (y.ofLp (Sum.inr 0)) ^ 2 ≤ -‖y‖ ^ 2 := by
      nlinarith [sq_nonneg (Real.sin t * y.ofLp (Sum.inl 0) + Real.cos t * y.ofLp (Sum.inl 1)),
        sq_nonneg (y.ofLp (Sum.inr 0)), sq_nonneg (Real.cos t)]
    nlinarith [Real.exp_pos (-2 * t)]

private lemma jacFw_ex3Observer (z_out : ℝ → Fin 1 → ℝ) (t : ℝ) (w : Fin 2 → ℝ) (z : Fin 1 → ℝ) :
    (ex3Observer.toDAE z_out).jacFw t w z =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then
          if j = 0 then -1 + (3 / 2 : ℝ) * Real.cos t ^ 2
          else 1 - (3 / 2 : ℝ) * Real.sin t * Real.cos t
        else
          if j = 0 then -1 - (3 / 2 : ℝ) * Real.sin t * Real.cos t
          else -1 + (3 / 2 : ℝ) * Real.sin t ^ 2 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [TimeVaryingDAE.jacFw_def]
  refine toMatrix'_fderiv_eq fun i ↦ ?_
  rcases fin_two_cases i with rfl | rfl
  · exact (hasFDerivAt_affine_fin2
      (a := -1 + (3 / 2 : ℝ) * Real.cos t ^ 2)
      (b := 1 - (3 / 2 : ℝ) * Real.sin t * Real.cos t)
      (c := (-(3 / 2 : ℝ) * Real.cos t ^ 2) * (z 0 - z_out t 0))
      fun y ↦ by simp).congr_fderiv (by ext v; simp [Fin.sum_univ_two, h10])
  · exact (hasFDerivAt_affine_fin2
      (a := -1 - (3 / 2 : ℝ) * Real.sin t * Real.cos t)
      (b := -1 + (3 / 2 : ℝ) * Real.sin t ^ 2)
      (c := (-1 + (3 / 2 : ℝ) * Real.sin t * Real.cos t) * (z 0 - z_out t 0))
      fun y ↦ by simp [h10]).congr_fderiv (by ext v; simp [Fin.sum_univ_two, h10])

private lemma jacFz_ex3Observer (z_out : ℝ → Fin 1 → ℝ) (t : ℝ) (w : Fin 2 → ℝ) (z : Fin 1 → ℝ) :
    (ex3Observer.toDAE z_out).jacFz t w z =
      Matrix.of fun i _ ↦
        if i = 0 then -(3 / 2 : ℝ) * Real.cos t ^ 2
        else -1 + (3 / 2 : ℝ) * Real.sin t * Real.cos t := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [TimeVaryingDAE.jacFz_def]
  refine toMatrix'_fderiv_eq fun i ↦ ?_
  rcases fin_two_cases i with rfl | rfl
  · refine (hasFDerivAt_fin1 (d := -(3 / 2 : ℝ) * Real.cos t ^ 2)
      (φ := fun s ↦
        (-1 + (3 / 2 : ℝ) * Real.cos t ^ 2) * w 0 +
          (1 - (3 / 2 : ℝ) * Real.sin t * Real.cos t) * w 1 +
          (-(3 / 2 : ℝ) * Real.cos t ^ 2) * (s - z_out t 0))
      (fun y ↦ by simp) ?_).congr_fderiv (by ext; simp)
    exact ((hasDerivAt_const (z 0) _).add
      (((hasDerivAt_id' (z 0)).sub_const _).const_mul _)).congr_deriv (by ring)
  · refine (hasFDerivAt_fin1 (d := -1 + (3 / 2 : ℝ) * Real.sin t * Real.cos t)
      (φ := fun s ↦
        (-1 - (3 / 2 : ℝ) * Real.sin t * Real.cos t) * w 0 +
          (-1 + (3 / 2 : ℝ) * Real.sin t ^ 2) * w 1 +
          (-1 + (3 / 2 : ℝ) * Real.sin t * Real.cos t) * (s - z_out t 0))
      (fun y ↦ by simp [h10]) ?_).congr_fderiv (by ext; simp [h10])
    exact ((hasDerivAt_const (z 0) _).add
      (((hasDerivAt_id' (z 0)).sub_const _).const_mul _)).congr_deriv (by ring)

private lemma jacGw_ex3Observer (z_out : ℝ → Fin 1 → ℝ) (t : ℝ) (w : Fin 2 → ℝ) (z : Fin 1 → ℝ) :
    (ex3Observer.toDAE z_out).jacGw t w z =
      Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0 := by
  rw [TimeVaryingDAE.jacGw_def]
  refine toMatrix'_fderiv_eq fun i ↦ ?_
  rw [Subsingleton.elim i 0]
  exact (hasFDerivAt_affine_fin2 (a := 1) (b := 0) (c := -z 0)
    fun y ↦ by simp; ring).congr_fderiv (by ext v; simp)

private lemma jacGz_ex3Observer (z_out : ℝ → Fin 1 → ℝ) (t : ℝ) (w : Fin 2 → ℝ) (z : Fin 1 → ℝ) :
    (ex3Observer.toDAE z_out).jacGz t w z = Matrix.of fun _ _ ↦ (-1 : ℝ) := by
  rw [ex3Observer.jacGz_toDAE z_out t w z]
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp

private lemma inner_toLpCLM_transpose_eq {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (x : EuclideanSpace ℝ I) :
    ⟪x, Matrix.toLpCLM 2 Mᵀ x⟫_ℝ = ⟪x, Matrix.toLpCLM 2 M x⟫_ℝ := by
  rw [Matrix.toLpCLM_apply, Matrix.toLpCLM_apply, PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mulVec, dotProduct, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For the Luenberger observer DAE (`ex3Observer.toDAE z_out`) at $\gamma = 1$ and
$M(t) = e^{-t} I_3$:
1. the observer DAE is globally index-1;
2. the unweighted auxiliary matrix $A_{\mathrm{aux}}(t)$ satisfies
   $\mu_2(A_{\mathrm{aux}}(t)) = 1/2 > 0$;
3. the weighted auxiliary Jacobian is $J_M(t) = -I_3 + A_{\mathrm{aux}}(t)$ (without the $e^{-2t}$
   factor), satisfies $J_M(t)^\top + J_M(t) = K(t)$ (`ex3SymmetricMatrix t`), and has exact
   Euclidean matrix measure $\mu_2(J_M(t)) = -1/2 > -1$. -/
theorem ex3Observer_weightedJacobian_bounds (z_out : ℝ → Fin 1 → ℝ)
    (w : ℝ → Fin 2 → ℝ) (z : ℝ → Fin 1 → ℝ) (t : ℝ) :
    let obsDAE := ex3Observer.toDAE z_out
    let A := fun s ↦ obsDAE.jacFw s (w s) (z s)
    let B := fun s ↦ obsDAE.jacFz s (w s) (z s)
    let E := fun s ↦ obsDAE.jacGw s (w s) (z s)
    let F := fun s ↦ obsDAE.jacGz s (w s) (z s)
    let M : ℝ → Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := fun s ↦ Real.exp (-s) • 1
    let dM : ℝ → Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := fun s ↦ (-Real.exp (-s)) • 1
    let A_aux := auxiliaryODEMatrix A B E F 0 0 1 t
    let J_M := weightedAuxiliaryJacobian A B E F 0 0 1 M dM t
    obsDAE.IsIndexOne ∧
    J_M = -1 + A_aux ∧
    J_Mᵀ + J_M = ex3SymmetricMatrix t ∧
    Matrix.lpLogNorm 2 A_aux = 1 / 2 ∧
    Matrix.lpLogNorm 2 J_M = -1 / 2 := by
  dsimp only
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hidx : (ex3Observer.toDAE z_out).IsIndexOne := ex3Observer.isIndexOne_toDAE z_out
  set A := fun s ↦ (ex3Observer.toDAE z_out).jacFw s (w s) (z s)
  set B := fun s ↦ (ex3Observer.toDAE z_out).jacFz s (w s) (z s)
  set E := fun s ↦ (ex3Observer.toDAE z_out).jacGw s (w s) (z s)
  set F := fun s ↦ (ex3Observer.toDAE z_out).jacGz s (w s) (z s)
  set A_aux := auxiliaryODEMatrix A B E F 0 0 1 t
  set M : ℝ → Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := fun s ↦ Real.exp (-s) • 1
  set dM : ℝ → Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := fun s ↦ (-Real.exp (-s)) • 1
  set J_M := weightedAuxiliaryJacobian A B E F 0 0 1 M dM t
  have hMinv : (M t)⁻¹ = Real.exp t • (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) := by
    apply Matrix.inv_eq_right_inv; dsimp only [M]
    rw [smul_mul_smul_comm, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have hJM_eq : J_M = -1 + A_aux := by
    dsimp only [J_M]; rw [weightedAuxiliaryJacobian_apply, hMinv]; dsimp only [M, dM]
    rw [smul_mul_smul_comm, mul_one, neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      neg_one_smul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_smul]
  have hFinv : (F t)⁻¹ = Matrix.of fun _ _ ↦ (-1 : ℝ) := by
    dsimp only [F]
    rw [jacGz_ex3Observer, inv_matrix_fin_one (by norm_num : (-1 : ℝ) ≠ 0)]; ext; simp
  have hsym : J_Mᵀ + J_M = ex3SymmetricMatrix t := by
    rw [hJM_eq]; dsimp only [A_aux]
    rw [auxiliaryODEMatrix_apply, auxiliaryBlockC_apply, auxiliaryBlockD_apply, hFinv]
    dsimp only [A, B, E, F]
    rw [jacFw_ex3Observer, jacFz_ex3Observer, jacGw_ex3Observer, jacGz_ex3Observer,
      ex3SymmetricMatrix_def]
    ext (i | i) (j | j)
    · fin_cases i <;> fin_cases j <;> simp [h10] <;> ring
    · rw [Subsingleton.elim j 0]; fin_cases i <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h10]
    · rw [Subsingleton.elim i 0]; fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h10]
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [Matrix.mul_apply, Fin.sum_univ_two, h10]; ring
  have hquad_JM : ∀ x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1),
      ⟪x, Matrix.toLpCLM 2 J_M x⟫_ℝ =
        (1 / 2 : ℝ) * ⟪x, Matrix.toLpCLM 2 (ex3SymmetricMatrix t) x⟫_ℝ := fun x ↦ by
    have hadd : ⟪x, Matrix.toLpCLM 2 (J_Mᵀ + J_M) x⟫_ℝ = 2 * ⟪x, Matrix.toLpCLM 2 J_M x⟫_ℝ := by
      rw [Matrix.toLpCLM_add, add_apply, inner_add_right, inner_toLpCLM_transpose_eq]
      ring
    rw [← hsym, hadd]; ring
  have hJM_log : Matrix.lpLogNorm 2 J_M = -1 / 2 := by
    refine le_antisymm ?_ ?_
    · rw [lpLogNorm_two_le_iff_inner_le]; intro x
      rw [hquad_JM x, ex3SymmetricMatrix_quad]
      nlinarith [sq_nonneg (Real.sin t * x.ofLp (Sum.inl 0) + Real.cos t * x.ofLp (Sum.inl 1)),
        sq_nonneg (x.ofLp (Sum.inr 0)), sq_nonneg (Real.cos t)]
    · have hle := ContinuousLinearMap.inner_le_logNorm_mul_norm_sq
        (Matrix.toLpCLM 2 J_M) (ex3UnitTestVec t)
      rw [← Matrix.lpLogNorm_def 2 J_M, hquad_JM, ex3UnitTestVec_quad,
        ex3UnitTestVec_norm_sq] at hle
      linarith
  have hAaux_log : Matrix.lpLogNorm 2 A_aux = 1 / 2 := by
    have : Nontrivial (EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) :=
      ⟨0, PiLp.single 2 (Sum.inl 0) 1, fun h ↦
        zero_ne_one (congrArg (fun x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) ↦ x.ofLp (Sum.inl 0)) h)⟩
    have hshift : A_aux = J_M + (1 : ℝ) • 1 := by rw [hJM_eq, one_smul]; abel
    rw [hshift, Matrix.lpLogNorm_def, Matrix.toLpCLM_add, Matrix.toLpCLM_smul,
      Matrix.toLpCLM_one, ContinuousLinearMap.logNorm_add_smul_one, ← Matrix.lpLogNorm_def,
      hJM_log]
    norm_num
  exact ⟨hidx, hJM_eq, hsym, hAaux_log, hJM_log⟩

/-- The weight $M(t) = e^{-t} I_3$ violates the two-time condition-number hypothesis of the
weighted auxiliary Jacobian contraction criterion: $\|M(t)^{-1}\|_2 \|M(t_0)\|_2 = e^{t - t_0}$,
which is unbounded on $[t_0, \infty)$. -/
theorem ex3Observer_exp_weight_cond_unbounded (t₀ : ℝ) :
    let M : ℝ → Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := fun s ↦ Real.exp (-s) • 1
    (∀ t : ℝ, ‖Matrix.toLpCLM 2 (M t)⁻¹‖ * ‖Matrix.toLpCLM 2 (M t₀)‖ = Real.exp (t - t₀)) ∧
    ∀ C_M : ℝ, ∃ t ≥ t₀, C_M < ‖Matrix.toLpCLM 2 (M t)⁻¹‖ * ‖Matrix.toLpCLM 2 (M t₀)‖ := by
  dsimp only
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) :=
    ⟨0, PiLp.single 2 (Sum.inl 0) 1, fun h ↦
      zero_ne_one (congrArg (fun x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) ↦ x.ofLp (Sum.inl 0)) h)⟩
  have hnorm : ∀ a : ℝ, ‖Matrix.toLpCLM 2
      (a • (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ))‖ = |a| := fun a ↦ by
    have hid : (1 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) →L[ℝ]
        EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) = ContinuousLinearMap.id ℝ _ := rfl
    rw [Matrix.toLpCLM_smul, Matrix.toLpCLM_one, norm_smul, hid, ContinuousLinearMap.norm_id,
      Real.norm_eq_abs, mul_one]
  have hcond : ∀ t : ℝ,
      ‖Matrix.toLpCLM 2 (Real.exp (-t) • (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ))⁻¹‖ *
        ‖Matrix.toLpCLM 2 (Real.exp (-t₀) • (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ))‖ =
        Real.exp (t - t₀) := fun t ↦ by
    have hinv : (Real.exp (-t) • (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ))⁻¹ =
        Real.exp t • 1 := by
      apply Matrix.inv_eq_right_inv
      rw [smul_mul_smul_comm, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    rw [hinv, hnorm, hnorm, abs_of_pos (Real.exp_pos t), abs_of_pos (Real.exp_pos (-t₀)),
      ← Real.exp_add, sub_eq_add_neg]
  refine ⟨hcond, fun C_M ↦ ?_⟩
  refine ⟨max t₀ (t₀ + Real.log (max C_M 1 + 1)), le_max_left _ _, ?_⟩
  rw [hcond]
  have hge : Real.log (max C_M 1 + 1) ≤ max t₀ (t₀ + Real.log (max C_M 1 + 1)) - t₀ := by
    linarith [le_max_right t₀ (t₀ + Real.log (max C_M 1 + 1))]
  calc C_M < max C_M 1 + 1 := by linarith [le_max_left C_M 1]
    _ = Real.exp (Real.log (max C_M 1 + 1)) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp (max t₀ (t₀ + Real.log (max C_M 1 + 1)) - t₀) := Real.exp_le_exp.mpr hge

private noncomputable def ex3ErrorMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -1 else 1 - (3 / 4 : ℝ) * Real.sin (2 * t))
    else (if j = 0 then -2 else -(1 / 4 : ℝ) - (3 / 4 : ℝ) * Real.cos (2 * t))

private noncomputable def ex3LyapP (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 16 + 2 * Real.cos (2 * t) + 7 * Real.sin (2 * t)
      else -4 - 3 * Real.sin (2 * t))
    else (if j = 0 then -4 - 3 * Real.sin (2 * t)
      else 10 + Real.cos (2 * t) + 3 * Real.sin (2 * t))

private lemma ex3_le_of_2t_sos (t : ℝ) (x : Fin 2 → ℝ) {lhs rhs : ℝ}
    (sos poly : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hsos : ∀ c s x0 x1, 0 ≤ sos c s x0 x1)
    (hid : let c := Real.cos (2 * t); let s := Real.sin (2 * t); let x0 := x 0; let x1 := x 1
      rhs - lhs = sos c s x0 x1 - poly c s x0 x1 * (c ^ 2 + s ^ 2 - 1)) :
    lhs ≤ rhs := by
  have h := hid
  dsimp only at h
  rw [Real.cos_sq_add_sin_sq (2 * t), sub_self, mul_zero, sub_zero] at h
  linarith [hsos (Real.cos (2 * t)) (Real.sin (2 * t)) (x 0) (x 1)]

private lemma ex3LyapP_quad_ge (t : ℝ) (x : Fin 2 → ℝ) :
    5 * (x 0 ^ 2 + x 1 ^ 2) ≤
      ex3LyapP t 0 0 * x 0 ^ 2 + 2 * ex3LyapP t 0 1 * x 0 * x 1 + ex3LyapP t 1 1 * x 1 ^ 2 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [ex3LyapP, Matrix.of_apply, ↓reduceIte, h10]
  exact ex3_le_of_2t_sos t x
    (fun c s x0 x1 ↦
      (15 / 2 : ℝ) * (2 / 15 * c * x0 + 1 / 30 * c * x1 + 7 / 15 * s * x0 -
          1 / 5 * s * x1 + x0 - 2 / 5 * x1) ^ 2 +
        (9 / 5 : ℝ) * (1 / 12 * c * x0 + 1 / 3 * c * x1 - 1 / 18 * s * x0 +
          1 / 2 * s * x1 + x1) ^ 2 +
        (161 / 48 : ℝ) * (c * x0 - 52 / 161 * c * x1 - 22 / 161 * s * x0 -
          6 / 161 * s * x1) ^ 2 +
        (2606 / 1449 : ℝ) * (27 / 2606 * c * x1 + s * x0 - 387 / 2606 * s * x1) ^ 2 +
        (15027 / 10424 : ℝ) * (c * x1 - 2998 / 15027 * s * x1) ^ 2 +
        (34511 / 30054 : ℝ) * (s * x1) ^ 2)
    (fun _ _ x0 x1 ↦ 7 / 2 * x0 ^ 2 - 2 * x0 * x1 + 2 * x1 ^ 2)
    (fun _ _ _ _ ↦ by positivity) (by dsimp only; ring)

private lemma ex3LyapP_quad_le (t : ℝ) (x : Fin 2 → ℝ) :
    ex3LyapP t 0 0 * x 0 ^ 2 + 2 * ex3LyapP t 0 1 * x 0 * x 1 + ex3LyapP t 1 1 * x 1 ^ 2 ≤
      28 * (x 0 ^ 2 + x 1 ^ 2) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [ex3LyapP, Matrix.of_apply, ↓reduceIte, h10]
  exact ex3_le_of_2t_sos t x
    (fun c s x0 x1 ↦
      (31 / 4 : ℝ) * (-4 / 31 * c * x0 - 14 / 31 * s * x0 + 7 / 31 * s * x1 + x0 +
          21 / 31 * x1) ^ 2 +
        (1419 / 124 : ℝ) * (28 / 473 * c * x0 - 62 / 1419 * c * x1 + 449 / 1419 * s * x0 -
          111 / 473 * s * x1 + x1) ^ 2 +
        (7721 / 1892 : ℝ) * (c * x0 - 2309 / 7721 * c * x1 - 180 / 1103 * s * x0 +
          255 / 7721 * s * x1) ^ 2 +
        (4682 / 3309 : ℝ) * (2767 / 18728 * c * x1 + s * x0 + 2727 / 9364 * s * x1) ^ 2 +
        (1354117 / 524384 : ℝ) * (c * x1 - 72318 / 1354117 * s * x1) ^ 2 +
        (9981539 / 5416468 : ℝ) * (s * x1) ^ 2)
    (fun _ _ x0 x1 ↦ 17 / 4 * x0 ^ 2 - 5 / 2 * x0 * x1 + 3 * x1 ^ 2)
    (fun _ _ _ _ ↦ by positivity) (by dsimp only; ring)

private lemma ex3Lyap_riccati_quad_le (t : ℝ) (x : Fin 2 → ℝ) :
    let c := Real.cos (2 * t)
    let s := Real.sin (2 * t)
    let P00 := 16 + 2 * c + 7 * s
    let P01 := -4 - 3 * s
    let P11 := 10 + c + 3 * s
    let dP00 := 14 * c - 4 * s
    let dP01 := -6 * c
    let dP11 := 6 * c - 2 * s
    let dx0 := -x 0 + (1 - (3 / 4 : ℝ) * s) * x 1
    let dx1 := -2 * x 0 + (-(1 / 4 : ℝ) - (3 / 4 : ℝ) * c) * x 1
    dP00 * x 0 ^ 2 + 2 * P00 * x 0 * dx0 + 2 * dP01 * x 0 * x 1 +
      2 * P01 * (dx0 * x 1 + x 0 * dx1) + dP11 * x 1 ^ 2 + 2 * P11 * x 1 * dx1 ≤
      -(x 0 ^ 2 + x 1 ^ 2) := by
  dsimp only
  exact ex3_le_of_2t_sos t x
    (fun c s x0 x1 ↦
      (21 / 2 : ℝ) * (-10 / 21 * c * x0 + 3 / 7 * c * x1 + 2 / 7 * s * x0 +
          10 / 21 * s * x1 + x0 + 2 / 7 * x1) ^ 2 +
        (22 / 7 : ℝ) * (-1 / 44 * c * x0 + 97 / 88 * c * x1 + 39 / 88 * s * x0 +
          9 / 88 * s * x1 + x1) ^ 2 +
        (559 / 264 : ℝ) * (c * x0 - 939 / 1118 * c * x1 + 771 / 1118 * s * x0 -
          59 / 1118 * s * x1) ^ 2 +
        (9027 / 4472 : ℝ) * (695 / 9027 * c * x1 + s * x0 - 1091 / 9027 * s * x1) ^ 2 +
        (40571 / 18054 : ℝ) * (c * x1 - 11635 / 81142 * s * x1) ^ 2 +
        (326057 / 324568 : ℝ) * (s * x1) ^ 2)
    (fun _ _ x0 x1 ↦ 9 / 2 * x0 ^ 2 - 8 * x0 * x1 + 8 * x1 ^ 2)
    (fun _ _ _ _ ↦ by positivity) (by dsimp only; ring)

private lemma ex3Observer_error_hasDerivAt {z_out : ℝ → Fin 1 → ℝ} {t₀ : ℝ}
    {w₁ w₂ : ℝ → Fin 2 → ℝ} {z₁ z₂ : ℝ → Fin 1 → ℝ}
    (hsol₁ : (ex3Observer.toDAE z_out).IsSolution t₀ w₁ z₁)
    (hsol₂ : (ex3Observer.toDAE z_out).IsSolution t₀ w₂ z₂) {s : ℝ} (hs : s ≥ t₀) :
    let e : ℝ → Fin 2 → ℝ := fun r ↦ w₁ r - w₂ r
    HasDerivAt (fun r ↦ e r 0) (-(e s 0) + (1 - (3 / 4 : ℝ) * Real.sin (2 * s)) * e s 1) s ∧
    HasDerivAt (fun r ↦ e r 1)
      (-2 * e s 0 + (-(1 / 4 : ℝ) - (3 / 4 : ℝ) * Real.cos (2 * s)) * e s 1) s := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [TimeVaryingDAE.isSolution_iff] at hsol₁ hsol₂
  obtain ⟨hw1, hg1⟩ := hsol₁ s hs
  obtain ⟨hw2, hg2⟩ := hsol₂ s hs
  have hz1 : z₁ s 0 = w₁ s 0 := by
    have h := congrFun hg1 0
    simp only [TimeVaryingObserver.toDAE_g, Pi.sub_apply, Pi.zero_apply, ex3Observer_h,
      ex3Plant_h] at h
    linarith
  have hz2 : z₂ s 0 = w₂ s 0 := by
    have h := congrFun hg2 0
    simp only [TimeVaryingObserver.toDAE_g, Pi.sub_apply, Pi.zero_apply, ex3Observer_h,
      ex3Plant_h] at h
    linarith
  have hsin2 : Real.sin (2 * s) = 2 * Real.sin s * Real.cos s := Real.sin_two_mul s
  have hcos2 : Real.cos (2 * s) = 1 - 2 * Real.sin s ^ 2 := by
    rw [Real.cos_two_mul']; linarith [Real.cos_sq_add_sin_sq s]
  have htrig : Real.cos s ^ 2 + Real.sin s ^ 2 = 1 := Real.cos_sq_add_sin_sq s
  constructor
  · have hd := (hasDerivAt_pi.mp hw1 0).sub (hasDerivAt_pi.mp hw2 0)
    refine hd.congr_deriv ?_
    simp only [TimeVaryingObserver.toDAE_f, Pi.add_apply, Pi.sub_apply, ex3Observer_k, ex3Plant_k,
      ex3Observer_l, ↓reduceIte, hz1, hz2, hsin2]
    ring
  · have hd := (hasDerivAt_pi.mp hw1 1).sub (hasDerivAt_pi.mp hw2 1)
    refine hd.congr_deriv ?_
    simp only [TimeVaryingObserver.toDAE_f, Pi.add_apply, Pi.sub_apply, ex3Observer_k, ex3Plant_k,
      ex3Observer_l, h10, ↓reduceIte, hz1, hz2, hcos2]
    ring

/-- **Global Euclidean contraction of the Luenberger observer DAE**: for every
measured signal $z_{\mathrm{out}} : \mathbb{R} \to \mathbb{R}^1$ and every $t_0 \in \mathbb{R}$,
`ex3Observer.toDAE z_out` is globally $\ell^2$-contracting on $[t_0, \infty)$ with exponential
rate $\alpha = 1/56$, established via a bounded $\pi$-periodic quadratic Lyapunov metric. -/
theorem ex3Observer_isContracting (z_out : ℝ → Fin 1 → ℝ) (t₀ : ℝ) :
    (ex3Observer.toDAE z_out).IsContracting 2 t₀ := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [TimeVaryingDAE.isContracting_iff]
  refine ⟨2 * Real.sqrt (28 / 5) * Real.exp ((1 / 56 : ℝ) * t₀), by positivity, (1 / 56 : ℝ),
    by norm_num, fun w₁ z₁ w₂ z₂ hsol₁ hsol₂ t ht ↦ ?_⟩
  let e : ℝ → Fin 2 → ℝ := fun r ↦ w₁ r - w₂ r
  let V : ℝ → ℝ := fun r ↦
    ex3LyapP r 0 0 * e r 0 ^ 2 + 2 * ex3LyapP r 0 1 * e r 0 * e r 1 +
      ex3LyapP r 1 1 * e r 1 ^ 2
  let K : ℝ → ℝ := fun r ↦ Real.exp ((1 / 28 : ℝ) * (r - t₀))
  let Φ : ℝ → ℝ := fun r ↦ K r * V r
  have hV_low : ∀ r : ℝ, 5 * (e r 0 ^ 2 + e r 1 ^ 2) ≤ V r := fun r ↦ ex3LyapP_quad_ge r (e r)
  have hV_high : ∀ r : ℝ, V r ≤ 28 * (e r 0 ^ 2 + e r 1 ^ 2) := fun r ↦ ex3LyapP_quad_le r (e r)
  have hΦ_deriv : ∀ r ≥ t₀, ∃ dΦ ≤ (0 : ℝ), HasDerivAt Φ dΦ r := by
    intro r hr
    obtain ⟨he0, he1⟩ := ex3Observer_error_hasDerivAt hsol₁ hsol₂ hr
    have h2r : HasDerivAt (fun s : ℝ ↦ 2 * s) (2 * 1) r := (hasDerivAt_id' r).const_mul 2
    have hP00 : HasDerivAt (fun s ↦ ex3LyapP s 0 0)
        (14 * Real.cos (2 * r) - 4 * Real.sin (2 * r)) r := by
      have hfn : (fun s ↦ ex3LyapP s 0 0) =
          fun s ↦ 16 + 2 * Real.cos (2 * s) + 7 * Real.sin (2 * s) := by
        ext s; simp [ex3LyapP]
      rw [hfn]
      exact (((hasDerivAt_const r (16 : ℝ)).add (h2r.cos.const_mul 2)).add
        (h2r.sin.const_mul 7)).congr_deriv (by ring)
    have hP01 : HasDerivAt (fun s ↦ ex3LyapP s 0 1) (-6 * Real.cos (2 * r)) r := by
      have hfn : (fun s ↦ ex3LyapP s 0 1) = fun s ↦ -4 - 3 * Real.sin (2 * s) := by
        ext s; simp [ex3LyapP, h10]
      rw [hfn]
      exact ((hasDerivAt_const r (-4 : ℝ)).sub (h2r.sin.const_mul 3)).congr_deriv (by ring)
    have hP11 : HasDerivAt (fun s ↦ ex3LyapP s 1 1)
        (6 * Real.cos (2 * r) - 2 * Real.sin (2 * r)) r := by
      have hfn : (fun s ↦ ex3LyapP s 1 1) =
          fun s ↦ 10 + Real.cos (2 * s) + 3 * Real.sin (2 * s) := by
        ext s; simp [ex3LyapP, h10]
      rw [hfn]
      exact (((hasDerivAt_const r (10 : ℝ)).add h2r.cos).add
        (h2r.sin.const_mul 3)).congr_deriv (by ring)
    have hdV := ((hP00.mul (he0.pow 2)).add
        (((hP01.const_mul 2).mul he0).mul he1)).add
      (hP11.mul (he1.pow 2))
    let dx0 := -e r 0 + (1 - (3 / 4 : ℝ) * Real.sin (2 * r)) * e r 1
    let dx1 := -2 * e r 0 + (-(1 / 4 : ℝ) - (3 / 4 : ℝ) * Real.cos (2 * r)) * e r 1
    let dV := (14 * Real.cos (2 * r) - 4 * Real.sin (2 * r)) * e r 0 ^ 2 +
        2 * ex3LyapP r 0 0 * e r 0 * dx0 + 2 * (-6 * Real.cos (2 * r)) * e r 0 * e r 1 +
        2 * ex3LyapP r 0 1 * (dx0 * e r 1 + e r 0 * dx1) +
        (6 * Real.cos (2 * r) - 2 * Real.sin (2 * r)) * e r 1 ^ 2 +
        2 * ex3LyapP r 1 1 * e r 1 * dx1
    have hdV' : HasDerivAt V dV r := by
      have hV_eq : V = fun s ↦
          ex3LyapP s 0 0 * e s 0 ^ 2 + 2 * ex3LyapP s 0 1 * e s 0 * e s 1 +
            ex3LyapP s 1 1 * e s 1 ^ 2 := rfl
      rw [hV_eq]
      refine hdV.congr_deriv ?_
      dsimp only [dV, dx0, dx1]
      simp only [Pi.mul_apply, Pi.pow_apply]
      ring
    have hdV_le : dV ≤ -(e r 0 ^ 2 + e r 1 ^ 2) := by
      have hric := ex3Lyap_riccati_quad_le r (e r)
      dsimp only at hric
      simpa only [dV, dx0, dx1, ex3LyapP, Matrix.of_apply, ↓reduceIte, h10] using hric
    have hK : HasDerivAt K ((1 / 28 : ℝ) * K r) r := by
      have hlin := (((hasDerivAt_id' r).sub_const t₀).const_mul (1 / 28 : ℝ)).exp
      exact hlin.congr_deriv (by dsimp only [K]; ring)
    have hdΦ : HasDerivAt Φ (K r * ((1 / 28 : ℝ) * V r + dV)) r :=
      (hK.mul hdV').congr_deriv (by ring)
    have hle0 : K r * ((1 / 28 : ℝ) * V r + dV) ≤ 0 := by
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) ?_
      linarith [hV_high r]
    exact ⟨_, hle0, hdΦ⟩
  have hΦ_le : Φ t ≤ Φ t₀ := by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact le_rfl
    · have hcont : ContinuousOn Φ (Icc t₀ t) := fun r hr ↦ by
        obtain ⟨_, _, hdr⟩ := hΦ_deriv r hr.1
        exact hdr.continuousAt.continuousWithinAt
      have hdiff : ∀ r ∈ Ioo t₀ t, HasDerivAt Φ (deriv Φ r) r := fun r hr ↦ by
        obtain ⟨_, _, hdr⟩ := hΦ_deriv r hr.1.le
        rwa [hdr.deriv]
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Φ (deriv Φ) hlt hcont hdiff
      obtain ⟨dc, hdc_le, hdc⟩ := hΦ_deriv c hc.1.le
      rw [hdc.deriv] at hslope
      have ht0_pos : 0 < t - t₀ := sub_pos.mpr hlt
      have hdiv_le : (Φ t - Φ t₀) / (t - t₀) ≤ 0 := by rw [← hslope]; exact hdc_le
      have hmul : Φ t - Φ t₀ = ((Φ t - Φ t₀) / (t - t₀)) * (t - t₀) :=
        (div_mul_cancel₀ _ ht0_pos.ne').symm
      linarith [mul_nonpos_of_nonpos_of_nonneg hdiv_le ht0_pos.le]
  have hVt_le : V t ≤ Real.exp (-(1 / 28 : ℝ) * (t - t₀)) * V t₀ := by
    have hK0 : Φ t₀ = V t₀ := by simp [Φ, K]
    have hKt : Φ t = Real.exp ((1 / 28 : ℝ) * (t - t₀)) * V t := rfl
    rw [hKt, hK0] at hΦ_le
    calc V t = Real.exp (-(1 / 28 : ℝ) * (t - t₀)) *
            (Real.exp ((1 / 28 : ℝ) * (t - t₀)) * V t) := by
          rw [← mul_assoc, ← Real.exp_add, show -(1 / 28 : ℝ) * (t - t₀) +
            (1 / 28 : ℝ) * (t - t₀) = 0 by ring, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-(1 / 28 : ℝ) * (t - t₀)) * V t₀ :=
          mul_le_mul_of_nonneg_left hΦ_le (Real.exp_nonneg _)
  have hnorm_e : ∀ r : ℝ, ‖WithLp.toLp 2 (e r)‖ ^ 2 = e r 0 ^ 2 + e r 1 ^ 2 := fun r ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Real.norm_eq_abs, sq_abs]
  have hsq_le : ‖WithLp.toLp 2 (e t)‖ ^ 2 ≤
      ((28 / 5 : ℝ) * Real.exp (-(1 / 28 : ℝ) * (t - t₀))) * ‖WithLp.toLp 2 (e t₀)‖ ^ 2 := by
    have h5 := hV_low t
    have h28 := hV_high t₀
    rw [← hnorm_e t] at h5
    rw [← hnorm_e t₀] at h28
    have hexp_nn : 0 ≤ Real.exp (-(1 / 28 : ℝ) * (t - t₀)) := Real.exp_nonneg _
    nlinarith
  have hw_bound : ‖WithLp.toLp 2 (w₁ t - w₂ t)‖ ≤
      Real.sqrt (28 / 5) * Real.exp (-(1 / 56 : ℝ) * (t - t₀)) *
        ‖WithLp.toLp 2 (w₁ t₀ - w₂ t₀)‖ := by
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (norm_nonneg _)] at hsqrt
    have hfac : Real.sqrt ((28 / 5 : ℝ) * Real.exp (-(1 / 28 : ℝ) * (t - t₀)) *
          ‖WithLp.toLp 2 (e t₀)‖ ^ 2) =
        Real.sqrt (28 / 5) * Real.exp (-(1 / 56 : ℝ) * (t - t₀)) *
          ‖WithLp.toLp 2 (e t₀)‖ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (norm_nonneg _)]
      congr 1
      have hexp_sq : Real.exp (-(1 / 28 : ℝ) * (t - t₀)) =
          Real.exp (-(1 / 56 : ℝ) * (t - t₀)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hexp_sq, Real.sqrt_sq (Real.exp_nonneg _)]
    rwa [hfac] at hsqrt
  rw [TimeVaryingDAE.isSolution_iff] at hsol₁ hsol₂
  have hz_eq_t : z₁ t 0 - z₂ t 0 = w₁ t 0 - w₂ t 0 := by
    have h1 := congrFun (hsol₁ t ht).2 0
    have h2 := congrFun (hsol₂ t ht).2 0
    simp only [TimeVaryingObserver.toDAE_g, Pi.sub_apply, Pi.zero_apply, ex3Observer_h,
      ex3Plant_h] at h1 h2
    linarith
  have hz_norm_t : ‖WithLp.toLp 2 (z₁ t - z₂ t)‖ ≤ ‖WithLp.toLp 2 (w₁ t - w₂ t)‖ := by
    have hz_sq : ‖WithLp.toLp 2 (z₁ t - z₂ t)‖ ^ 2 = (w₁ t 0 - w₂ t 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [Fin.isValue, Pi.sub_apply, Real.norm_eq_abs, sq_abs, hz_eq_t]
    have hle_sq : ‖WithLp.toLp 2 (z₁ t - z₂ t)‖ ^ 2 ≤ ‖WithLp.toLp 2 (w₁ t - w₂ t)‖ ^ 2 := by
      rw [hz_sq, hnorm_e t]
      dsimp only [e]; simp only [Pi.sub_apply]; linarith [sq_nonneg (w₁ t 1 - w₂ t 1)]
    have hsqrt := Real.sqrt_le_sqrt hle_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hfull_t : ‖WithLp.toLp 2 (Sum.elim (w₁ t - w₂ t) (z₁ t - z₂ t))‖ ≤
      2 * ‖WithLp.toLp 2 (w₁ t - w₂ t)‖ := by
    linarith [norm_toLp_sumElim_le_add 2 (w₁ t - w₂ t) (z₁ t - z₂ t)]
  have hleft_0 : ‖WithLp.toLp 2 (w₁ t₀ - w₂ t₀)‖ ≤
      ‖WithLp.toLp 2 (Sum.elim (w₁ t₀ - w₂ t₀) (z₁ t₀ - z₂ t₀))‖ :=
    norm_toLp_left_le_norm_toLp_sumElim 2 (w₁ t₀ - w₂ t₀) (z₁ t₀ - z₂ t₀)
  calc ‖WithLp.toLp 2 (Sum.elim (w₁ t - w₂ t) (z₁ t - z₂ t))‖
    _ ≤ 2 * ‖WithLp.toLp 2 (w₁ t - w₂ t)‖ := hfull_t
    _ ≤ 2 * (Real.sqrt (28 / 5) * Real.exp (-(1 / 56 : ℝ) * (t - t₀)) *
          ‖WithLp.toLp 2 (w₁ t₀ - w₂ t₀)‖) := by gcongr
    _ ≤ 2 * (Real.sqrt (28 / 5) * Real.exp (-(1 / 56 : ℝ) * (t - t₀)) *
          ‖WithLp.toLp 2 (Sum.elim (w₁ t₀ - w₂ t₀) (z₁ t₀ - z₂ t₀))‖) := by gcongr
    _ = 2 * Real.sqrt (28 / 5) * Real.exp ((1 / 56 : ℝ) * t₀) *
          Real.exp (-(1 / 56 : ℝ) * t) *
          ‖WithLp.toLp 2 (Sum.elim (w₁ t₀ - w₂ t₀) (z₁ t₀ - z₂ t₀))‖ := by
        have hexp : Real.exp (-(1 / 56 : ℝ) * (t - t₀)) =
            Real.exp ((1 / 56 : ℝ) * t₀) * Real.exp (-(1 / 56 : ℝ) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring

/-- **Global exponential tracking of the Luenberger observer**:
for every $t_0 \in \mathbb{R}$, every plant trajectory $(w, z)$ of `ex3Plant`, and every observer
trajectory $(\hat{w}, \hat{z})$ of `ex3Observer.toDAE z`, the estimation error satisfies
$\|\hat{w}(t) - w(t)\|_2 \le c e^{-\alpha t} \|\hat{w}(t_0) - w(t_0)\|_2$ for all $t \ge t_0$. -/
theorem ex3Observer_exp_tracking (t₀ : ℝ) {w : ℝ → Fin 2 → ℝ} {z : ℝ → Fin 1 → ℝ}
    (hplant : ex3Observer.toTimeVaryingPlant.IsSolution t₀ w z) :
    ∃ c > 0, ∃ α > 0, ∀ w_hat z_hat, (ex3Observer.toDAE z).IsSolution t₀ w_hat z_hat → ∀ t ≥ t₀,
      ‖WithLp.toLp 2 (w_hat t - w t)‖ ≤
        c * Real.exp (-α * t) * ‖WithLp.toLp 2 (w_hat t₀ - w t₀)‖ := by
  refine ex3Observer.exp_tracking_state_of_isContracting 2 zero_le_one hplant
    (ex3Observer_isContracting z t₀) fun w_hat₀ ↦ ?_
  have hsq : ‖WithLp.toLp 2 (ex3Observer.h t₀ w_hat₀ - ex3Observer.h t₀ (w t₀))‖ ^ 2 ≤
      (1 : ℝ) ^ 2 * ‖WithLp.toLp 2 (w_hat₀ - w t₀)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [Fin.isValue, Pi.sub_apply, ex3Observer_h, ex3Plant_h, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (w_hat₀ 1 - w t₀ 1)]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_one,
    Real.sqrt_sq (norm_nonneg _)] at hsqrt
  exact hsqrt

/-- **Concrete instability-vs-tracking witness for Khalil's plant and Luenberger observer**:
letting $z_{\mathrm{un}}(t) = w_{\mathrm{un},0}(t)$ be the output of `khalilUnstableTrajectory`,
$(w_{\mathrm{un}}, z_{\mathrm{un}})$ solves `ex3Plant` on $[0, \infty)$ with norm growing
exponentially as $e^{t/2}$, while every observer solution $(\hat{w}, \hat{z})$ of
`ex3Observer.toDAE z` (for $z = z_{\mathrm{un}}$) tracks $w_{\mathrm{un}}(t)$ at rate
$\alpha > 0$. -/
theorem ex3Observer_tracks_khalilUnstableTrajectory :
    let z_un : ℝ → Fin 1 → ℝ := fun t _ ↦ khalilUnstableTrajectory t 0
    ex3Observer.toTimeVaryingPlant.IsSolution 0 khalilUnstableTrajectory z_un ∧
    (∀ t : ℝ, ‖WithLp.toLp 2 (khalilUnstableTrajectory t)‖ = Real.exp (t / 2)) ∧
    ∃ c > 0, ∃ α > 0, ∀ w_hat z_hat,
      (ex3Observer.toDAE z_un).IsSolution 0 w_hat z_hat → ∀ t ≥ 0,
        ‖WithLp.toLp 2 (w_hat t - khalilUnstableTrajectory t)‖ ≤
          c * Real.exp (-α * t) *
            ‖WithLp.toLp 2 (w_hat 0 - khalilUnstableTrajectory 0)‖ := by
  intro z_un
  have hplant : ex3Observer.toTimeVaryingPlant.IsSolution 0 khalilUnstableTrajectory z_un := by
    rw [TimeVaryingPlant.isSolution_iff]
    intro t _
    refine ⟨?_, by ext i; rw [Subsingleton.elim i 0]; rfl⟩
    refine (hasDerivAt_khalilPlant_unstable_trajectory t).congr_deriv ?_
    ext i
    fin_cases i <;>
      simp [ex3Observer, ex3Plant, khalilPlantMatrix, mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨hplant, norm_khalilPlant_unstable_trajectory_eq_exp, ex3Observer_exp_tracking 0 hplant⟩

end Papers.arxiv_2312_06180
