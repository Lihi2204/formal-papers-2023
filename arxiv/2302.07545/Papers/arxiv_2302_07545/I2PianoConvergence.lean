/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Bonettini, Peter Ochs, Marco Prato,
   Simone Rebegoldi, "An abstract convergence framework with application to inertial inexact
   forward--backward methods", arXiv:2302.07545 (v1), https://arxiv.org/abs/2302.07545v1, DOI:
   https://doi.org/10.1007/s10589-022-00441-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07545.I2Piano

/-!
# Merit Sandwich, Relative Error, and Global KL Convergence of `i²Piano`

Establishes the merit-function sandwich condition, relative error bound, instantiation of the
abstract descent scheme, global Kurdyka–Łojasiewicz convergence theorem, primal-KL and
coercive-Lyapunov corollaries, and concrete 2D intended-domain non-vacuity for `i²Piano` in
Section 4.2 and Appendix A.2 of Silvia Bonettini, Peter Ochs, Marco Prato, and Simone Rebegoldi,
*An abstract convergence framework with application to inertial inexact forward--backward
methods*, Computational Optimization and Applications **84** (2023), 319--361
(`arXiv:2302.07545v1`), under standard Lean axioms.

## Main declarations
- `i2PianoExactStep`, `i2PianoAuxRho`, `i2PianoSandwichError`, `i2Piano_meritSandwichCond`,
  `i2Piano_relativeErrorCond`, `i2Piano_isAbstractDescentScheme`.
- `i2Piano_convergence`, `i2Piano_convergence_of_isKLFunction`,
  `i2Piano_convergence_of_hasBoundedSublevels`, `exists_nontrivial_i2Piano_convergence_2D`.

## Source correspondence (`arXiv:2302.07545v1`)
- `Section_convergence_COAP.tex:275–398` (`\def\yk`, `\eqref{def:F}`, ,
  `\eqref{H21ok}`, `\eqref{sigmadef}`, , `\eqref{wend}`, `\eqref{ine444}`,
  `\eqref{ine555}`): `i2PianoExactStep`, `i2PianoAuxRho`, `i2PianoSandwichError`,
  `i2Piano_meritSandwichCond`, `i2Piano_relativeErrorCond`.
- `Section_applications_COAP.tex:205–221` and `Section_convergence_COAP.tex:422–430`:
  `i2Piano_isAbstractDescentScheme`, `i2Piano_convergence`,
  `i2Piano_convergence_of_isKLFunction`, `i2Piano_convergence_of_hasBoundedSublevels`,
  `exists_nontrivial_i2Piano_convergence_2D`.

## Formalization Notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2302_07545
open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal RealInnerProductSpace Gradient

/-! ### Merit Sandwich, Relative Error, and Abstract Scheme Instantiation -/
section MeritSandwichAndRelativeError
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Exact inertial proximal reference point $\hat{x}^{(k+1)}$ at iteration `k` of `i²Piano`. -/
noncomputable def i2PianoExactStep (f₀ : H → ℝ) (f₁ : H → EReal)
    (δ γ τ ω : ℝ) (x_prev₀ : H) (x : ℕ → H) (L_seq : ℕ → ℝ) (k : ℕ) : H :=
  exactInertialProx f₀ f₁ (i2PianoAlpha δ γ τ ω (L_seq k))
    (i2PianoBeta δ γ τ ω (L_seq k)) (x k) (xPrev x_prev₀ x k)

/-- Definitional unfolding of `i2PianoExactStep`. -/
theorem i2PianoExactStep_def (f₀ : H → ℝ) (f₁ : H → EReal)
    (δ γ τ ω : ℝ) (x_prev₀ : H) (x : ℕ → H) (L_seq : ℕ → ℝ) (k : ℕ) :
    i2PianoExactStep f₀ f₁ δ γ τ ω x_prev₀ x L_seq k =
      exactInertialProx f₀ f₁ (i2PianoAlpha δ γ τ ω (L_seq k))
        (i2PianoBeta δ γ τ ω (L_seq k)) (x k) (xPrev x_prev₀ x k) := rfl

/-- Auxiliary scalar merit coordinate $\rho^{(k)}$ for `i²Piano` (covering both $\omega = 1$ and
$\omega < 1$). -/
noncomputable def i2PianoAuxRho (f₀ : H → ℝ) (f₁ : H → EReal)
    (L δ γ η L_min L_max τ ω : ℝ) (x_prev₀ : H) (x : ℕ → H) (L_seq : ℕ → ℝ) (k : ℕ) : ℝ :=
  let L_bar := max L_max (η * L)
  let α_min := (1 + inexactTheta τ * ω) / (2 * (L_bar + 2 * δ))
  let α_max := 2 / L_min
  let β_max := (1 + inexactTheta τ * ω) / 2
  let c := crucialConstC L α_min α_max β_max τ
  let d_c := crucialConstD α_min β_max
  let h_k := i2PianoSubproblemVal f₀ f₁ δ γ τ ω x_prev₀ x L_seq k
  if ω = 1 then Real.sqrt (2 * δ) * ‖x (k + 1) - x k‖
  else Real.sqrt (2 * (δ * ‖x (k + 1) - x k‖ ^ 2 - c * h_k +
    d_c * ‖x k - xPrev x_prev₀ x k‖ ^ 2))

/-- Vanishing upper-sandwich residual $r_k \ge 0$ for `i²Piano` (covering both $\omega = 1$ and
$\omega < 1$). -/
noncomputable def i2PianoSandwichError (f₀ : H → ℝ) (f₁ : H → EReal)
    (L δ γ η L_min L_max τ ω : ℝ) (x_prev₀ : H) (x : ℕ → H) (L_seq : ℕ → ℝ) (k : ℕ) : ℝ :=
  let L_bar := max L_max (η * L)
  let α_min := (1 + inexactTheta τ * ω) / (2 * (L_bar + 2 * δ))
  let α_max := 2 / L_min
  let β_max := (1 + inexactTheta τ * ω) / 2
  let c := crucialConstC L α_min α_max β_max τ
  let d_c := crucialConstD α_min β_max
  let bar_c := crucialConstBarC L α_max β_max τ
  let bar_d := crucialConstBarD α_min β_max
  let h_k := i2PianoSubproblemVal f₀ f₁ δ γ τ ω x_prev₀ x L_seq k
  if ω = 1 then 0
  else -(c + bar_c) * h_k + (d_c + bar_d) * ‖x k - xPrev x_prev₀ x k‖ ^ 2 +
    δ * ‖x (k + 1) - x k‖ ^ 2

private lemma i2PianoExactStep_eq_succ_of_omega_eq_one {f₀ : H → ℝ} {f₁ : H → EReal}
    {δ γ η L_min L_max τ ω : ℝ} {x_prev₀ : H} {x : ℕ → H} {L_seq : ℕ → ℝ}
    (hf₁ : IsProperClosedConvex f₁)
    (traj : IsI2PianoTrajectory f₀ f₁ δ γ η L_min L_max τ ω x_prev₀ x L_seq)
    (hω1 : ω = 1) (k : ℕ) :
    i2PianoExactStep f₀ f₁ δ γ τ ω x_prev₀ x L_seq k = x (k + 1) := by
  have hτ0 : τ = 0 := le_antisymm
    (not_lt.1 fun hpos ↦ (traj.omega_lt_one_of_tau_pos hpos).ne hω1) traj.tau_nonneg
  have hα_pos := i2PianoAlpha_pos traj.gamma_pos traj.gamma_le_delta traj.tau_nonneg
    traj.omega_nonneg (lt_of_lt_of_le traj.lmin_pos (traj.lmin_le_lseq k))
  have hin0 : IsInexactInertialProx f₀ f₁
      (i2PianoAlpha δ γ τ ω (L_seq k)) (i2PianoBeta δ γ τ ω (L_seq k)) 0
      (x k) (xPrev x_prev₀ x k) (x (k + 1)) := by
    have hin := traj.inexact_step k
    conv at hin => arg 5; rw [hτ0]
    exact hin
  exact (eq_exactInertialProx_of_tau_zero hf₁ hα_pos hin0).symm

/-- **Merit sandwich (`MeritSandwichCond`) and $\rho^{(k)} \to 0$ for `i²Piano`**. -/
theorem i2Piano_meritSandwichCond {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H}
    {L δ γ η L_min L_max τ ω : ℝ} {x_prev₀ : H} {x : ℕ → H} {L_seq : ℕ → ℝ}
    (hf₁ : IsProperClosedConvex f₁) (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀)
    (hlip : HasLipschitzGradOnDomain f₀ f₁ L) (hbdd : IsCompositeBoundedBelow f₀ f₁)
    (traj : IsI2PianoTrajectory f₀ f₁ δ γ η L_min L_max τ ω x_prev₀ x L_seq) :
    MeritSandwichCond (meritF (TauCeti.erealCompositeObj f₀ f₁)) (i2PianoLyapunov f₀ f₁ δ)
      x (i2PianoExactStep f₀ f₁ δ γ τ ω x_prev₀ x L_seq)
      (i2PianoAuxRho f₀ f₁ L δ γ η L_min L_max τ ω x_prev₀ x L_seq)
      (xPrev x_prev₀ x)
      (i2PianoSandwichError f₀ f₁ L δ γ η L_min L_max τ ω x_prev₀ x L_seq) ∧
      Tendsto (i2PianoAuxRho f₀ f₁ L δ γ η L_min L_max τ ω x_prev₀ x L_seq) atTop (𝓝 0) := by
  have hδ_pos : 0 < δ := traj.gamma_pos.trans_le traj.gamma_le_delta
  obtain ⟨_, hstep_lim, hh_lim_fn⟩ := i2Piano_tendsto_step_and_subproblem hf₁ hbdd traj
  have hstep_succ : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
    simpa only [xPrev_succ] using (tendsto_add_atTop_iff_nat 1).2 hstep_lim
  set L_bar := max L_max (η * L)
  set α_min := (1 + inexactTheta τ * ω) / (2 * (L_bar + 2 * δ))
  set α_max := 2 / L_min
  set β_max := (1 + inexactTheta τ * ω) / 2
  have hL_bar_pos : 0 < L_bar :=
    (traj.lmin_pos.trans_le traj.lmin_le_lmax).trans_le (le_max_left _ _)
  have hθω_nn : 0 ≤ inexactTheta τ * ω :=
    mul_nonneg (inexactTheta_pos traj.tau_nonneg).le traj.omega_nonneg
  have hα_min_pos : 0 < α_min := div_pos (by linarith) (by linarith)
  have hα_max_pos : 0 < α_max := div_pos zero_lt_two traj.lmin_pos
  have hβ_max_nn : 0 ≤ β_max := div_nonneg (by linarith) zero_le_two
  by_cases hω1 : ω = 1
  · have hu_eq := i2PianoExactStep_eq_succ_of_omega_eq_one hf₁ traj hω1
    have hρ_eq : ∀ k, i2PianoAuxRho f₀ f₁ L δ γ η L_min L_max τ ω x_prev₀ x L_seq k =
        Real.sqrt (2 * δ) * ‖x (k + 1) - x k‖ :=
      fun _ ↦ ite_eq_left_iff.2 fun h ↦ False.elim (h hω1)
    have hr_eq : ∀ k, i2PianoSandwichError f₀ f₁ L δ γ η L_min L_max τ ω x_prev₀ x L_seq k = 0 :=
      fun _ ↦ ite_eq_left_iff.2 fun h ↦ False.elim (h hω1)
    have hdesc := (i2Piano_sufficientDecreaseCond hf₁ traj).2
    refine ⟨⟨fun k ↦ by rw [hr_eq k], by rw [funext hr_eq]; exact tendsto_const_nhds,
      fun k ↦ ?_⟩, by rw [funext hρ_eq]; simpa using hstep_succ.const_mul (Real.sqrt (2 * δ))⟩
    rw [meritF_apply, hu_eq k, hρ_eq k, hr_eq k, EReal.coe_zero, add_zero, xPrev_succ,
      i2PianoLyapunov_apply]
    have hsq : 1 / 2 * (Real.sqrt (2 * δ) * ‖x (k + 1) - x k‖) ^ 2 =
        δ * ‖x (k + 1) - x k‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hsq]; refine ⟨le_rfl, ?_⟩
    have hd_nn : (0 : EReal) ≤ ((1 * i2PianoDecreaseTerm f₀ f₁ δ γ τ ω x_prev₀ x L_seq k ^ 2 :
        ℝ) : EReal) := EReal.coe_nonneg.2 (by positivity)
    exact (le_add_of_nonneg_right hd_nn).trans
      (by simpa only [xPrev_succ, i2PianoLyapunov_apply] using hdesc k)
  · have hω_lt : ω < 1 := lt_of_le_of_ne traj.omega_le_one hω1
    have hh_lim := hh_lim_fn hω_lt
    set c := crucialConstC L α_min α_max β_max τ
    set d_c := crucialConstD α_min β_max
    set bar_c := crucialConstBarC L α_max β_max τ
    set bar_d := crucialConstBarD α_min β_max
    have hc_nn :=
      crucialConstC_nonneg hlip.1.le hα_min_pos hα_max_pos.le hβ_max_nn traj.tau_nonneg
    have hd_nn := crucialConstD_nonneg hα_min_pos hβ_max_nn
    have hbc_nn := crucialConstBarC_nonneg hlip.1.le hα_max_pos.le hβ_max_nn traj.tau_nonneg
    have hbd_nn := crucialConstBarD_nonneg hα_min_pos hβ_max_nn
    let Q : ℕ → ℝ := fun k ↦ δ * ‖x (k + 1) - x k‖ ^ 2 -
      c * i2PianoSubproblemVal f₀ f₁ δ γ τ ω x_prev₀ x L_seq k +
      d_c * ‖x k - xPrev x_prev₀ x k‖ ^ 2
    have hQ_nn : ∀ k, 0 ≤ Q k := fun k ↦ by
      have hh := i2PianoSubproblemVal_nonpos hf₁ traj k
      dsimp only [Q]; nlinarith [sq_nonneg ‖x (k + 1) - x k‖, sq_nonneg ‖x k - xPrev x_prev₀ x k‖]
    have hρ_eq : ∀ k, i2PianoAuxRho f₀ f₁ L δ γ η L_min L_max τ ω x_prev₀ x L_seq k =
        Real.sqrt (2 * Q k) := fun _ ↦ ite_eq_right_iff.2 fun h ↦ False.elim (hω1 h)
    have hr_eq : ∀ k, i2PianoSandwichError f₀ f₁ L δ γ η L_min L_max τ ω x_prev₀ x L_seq k =
        -(c + bar_c) * i2PianoSubproblemVal f₀ f₁ δ γ τ ω x_prev₀ x L_seq k +
          (d_c + bar_d) * ‖x k - xPrev x_prev₀ x k‖ ^ 2 + δ * ‖x (k + 1) - x k‖ ^ 2 :=
      fun _ ↦ ite_eq_right_iff.2 fun h ↦ False.elim (hω1 h)
    have hr_nn : ∀ k, 0 ≤ i2PianoSandwichError f₀ f₁ L δ γ η L_min L_max τ ω x_prev₀ x L_seq k :=
      fun k ↦ by
        rw [hr_eq k]; have hh := i2PianoSubproblemVal_nonpos hf₁ traj k
        nlinarith [sq_nonneg ‖x k - xPrev x_prev₀ x k‖, sq_nonneg ‖x (k + 1) - x k‖]
    have hr_lim : Tendsto (i2PianoSandwichError f₀ f₁ L δ γ η L_min L_max τ ω x_prev₀ x L_seq)
        atTop (𝓝 0) := by
      rw [funext hr_eq]
      simpa using ((hh_lim.const_mul (-(c + bar_c))).add
        ((hstep_lim.pow 2).const_mul (d_c + bar_d))).add ((hstep_succ.pow 2).const_mul δ)
    have hQ_lim : Tendsto Q atTop (𝓝 0) := by
      simpa [Q] using (((hstep_succ.pow 2).const_mul δ).sub (hh_lim.const_mul c)).add
        ((hstep_lim.pow 2).const_mul d_c)
    have hρ_lim : Tendsto (i2PianoAuxRho f₀ f₁ L δ γ η L_min L_max τ ω x_prev₀ x L_seq)
        atTop (𝓝 0) := by
      rw [funext hρ_eq]
      simpa [Function.comp_def] using
        (Real.continuous_sqrt.tendsto (2 * 0)).comp (hQ_lim.const_mul 2)
    refine ⟨⟨hr_nn, hr_lim, fun k ↦ ?_⟩, hρ_lim⟩
    obtain ⟨hLk_lo, hLk_hi⟩ := traj.lseq_bounds hf₁ hsm hlip k
    obtain ⟨⟨hβ_lo, hβ_hi⟩, ⟨hα_lo, hα_hi⟩, -, -⟩ := i2Piano_param_relations traj.gamma_pos
      traj.gamma_le_delta traj.tau_nonneg traj.omega_nonneg traj.omega_le_one traj.lmin_pos
      hLk_lo hLk_hi
    have hge := toReal_erealCompositeObj_exactInertialProx_ge hf₁ hsm hlip hα_min_pos hα_lo hα_hi
      hβ_lo hβ_hi traj.tau_nonneg (traj.mem_dom k) (traj.inexact_step k)
    have hle := toReal_erealCompositeObj_exactInertialProx_le hf₁ hsm hlip hα_min_pos hα_lo hα_hi
      hβ_lo hβ_hi traj.tau_nonneg (traj.mem_dom k) (traj.inexact_step k)
    have hu_dom : i2PianoExactStep f₀ f₁ δ γ τ ω x_prev₀ x L_seq k ∈ effectiveDomain f₁ :=
      exactInertialProx_mem_effectiveDomain f₀ _ hf₁ (lt_of_lt_of_le hα_min_pos hα_lo) _ _
    have hfin' : ∀ y ∈ effectiveDomain f₁, TauCeti.erealCompositeObj f₀ f₁ y =
        (((TauCeti.erealCompositeObj f₀ f₁ y).toReal : ℝ) : EReal) := fun y hy ↦
      (EReal.coe_toReal (by rwa [← mem_effectiveDomain_iff, effectiveDomain_erealCompositeObj])
        (TauCeti.erealCompositeObj_ne_bot hf₁.ne_bot y)).symm
    rw [xPrev_succ, i2PianoLyapunov_apply, i2PianoLyapunov_apply, meritF_apply, hρ_eq k, hr_eq k,
      hfin' _ (traj.mem_dom (k + 1)), hfin' _ hu_dom, hfin' _ (traj.mem_dom k),
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    have hsq_Q : 1 / 2 * Real.sqrt (2 * Q k) ^ 2 = Q k := by
      rw [Real.sq_sqrt (mul_nonneg zero_le_two (hQ_nn k))]; ring
    rw [hsq_Q]; dsimp only [Q] at *
    rw [i2PianoExactStep_def, i2PianoSubproblemVal_def] at *
    exact ⟨by linarith, by linarith [mul_nonneg hδ_pos.le (sq_nonneg ‖x k - xPrev x_prev₀ x k‖)]⟩

/-- **Relative error (`RelativeErrorCond`) for `i²Piano`** with `bSeq = 1` and `ζ = 0`. -/
theorem i2Piano_relativeErrorCond {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H}
    {L δ γ η L_min L_max τ ω : ℝ} {x_prev₀ : H} {x : ℕ → H} {L_seq : ℕ → ℝ}
    (hf₁ : IsProperClosedConvex f₁) (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀)
    (hlip : HasLipschitzGradOnDomain f₀ f₁ L)
    (traj : IsI2PianoTrajectory f₀ f₁ δ γ η L_min L_max τ ω x_prev₀ x L_seq) :
    RelativeErrorCond (meritF (TauCeti.erealCompositeObj f₀ f₁))
      (i2PianoExactStep f₀ f₁ δ γ τ ω x_prev₀ x L_seq)
      (i2PianoAuxRho f₀ f₁ L δ γ η L_min L_max τ ω x_prev₀ x L_seq)
      (i2PianoDecreaseTerm f₀ f₁ δ γ τ ω x_prev₀ x L_seq) (fun _ ↦ 1) := by
  have hδ_pos : 0 < δ := traj.gamma_pos.trans_le traj.gamma_le_delta
  have hrt_γ_pos : 0 < Real.sqrt γ := Real.sqrt_pos.2 traj.gamma_pos
  set L_bar := max L_max (η * L)
  set α_min := (1 + inexactTheta τ * ω) / (2 * (L_bar + 2 * δ))
  set α_max := 2 / L_min
  set β_max := (1 + inexactTheta τ * ω) / 2
  have hL_bar_pos : 0 < L_bar :=
    (traj.lmin_pos.trans_le traj.lmin_le_lmax).trans_le (le_max_left _ _)
  have hθω_nn : 0 ≤ inexactTheta τ * ω :=
    mul_nonneg (inexactTheta_pos traj.tau_nonneg).le traj.omega_nonneg
  have hα_min_pos : 0 < α_min := div_pos (by linarith) (by linarith)
  have hα_max_pos : 0 < α_max := div_pos zero_lt_two traj.lmin_pos
  have hβ_max_nn : 0 ≤ β_max := div_nonneg (by linarith) zero_le_two
  set u := i2PianoExactStep f₀ f₁ δ γ τ ω x_prev₀ x L_seq
  set ρ := i2PianoAuxRho f₀ f₁ L δ γ η L_min L_max τ ω x_prev₀ x L_seq
  set d := i2PianoDecreaseTerm f₀ f₁ δ γ τ ω x_prev₀ x L_seq
  have hsl_pt : ∀ k, lazySlope (meritF (TauCeti.erealCompositeObj f₀ f₁))
      (WithLp.toLp 2 (u k, ρ k)) ≤ ENNReal.ofReal
        (‖exactInertialSubgrad f₀ f₁ (i2PianoAlpha δ γ τ ω (L_seq k))
            (i2PianoBeta δ γ τ ω (L_seq k)) (x k) (xPrev x_prev₀ x k)‖ + |ρ k|) := fun k ↦ by
    have hα_pos := i2PianoAlpha_pos traj.gamma_pos traj.gamma_le_delta traj.tau_nonneg
      traj.omega_nonneg (lt_of_lt_of_le traj.lmin_pos (traj.lmin_le_lseq k))
    have hmem := toDual_exactInertialSubgrad_mem_limitingSubdiff
      (β := i2PianoBeta δ γ τ ω (L_seq k)) hf₁ hsm hα_pos (x k) (xPrev x_prev₀ x k)
    exact (lazySlope_meritF_le_of_mem (z := WithLp.toLp 2 (u k, ρ k)) hmem).trans_eq
      (by rw [(InnerProductSpace.toDual ℝ H).norm_map, WithLp.toLp_snd])
  have hstep_le_d : ∀ k, ‖x k - xPrev x_prev₀ x k‖ ≤ d k / Real.sqrt γ := fun k ↦ by
    rw [le_div_iff₀ hrt_γ_pos]
    have hsq : (‖x k - xPrev x_prev₀ x k‖ * Real.sqrt γ) ^ 2 ≤ d k ^ 2 := by
      rw [mul_pow, Real.sq_sqrt traj.gamma_pos.le, sq_i2PianoDecreaseTerm hf₁ traj k]
      have hh := i2PianoSubproblemVal_nonpos hf₁ traj k
      nlinarith [sub_nonneg.2 traj.omega_le_one]
    exact (Real.sqrt_sq (mul_nonneg (norm_nonneg _) hrt_γ_pos.le)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _)))
  by_cases hω1 : ω = 1
  · set p := subgradBoundP L α_min β_max
    have hp_pos := subgradBoundP_pos (β_max := β_max) hlip.1 hα_min_pos
    let b : ℝ := 2 * (p + Real.sqrt (2 * δ)) / Real.sqrt γ
    refine ⟨b, div_pos (by positivity) hrt_γ_pos, fun _ ↦ 0, fun _ ↦ le_rfl, summable_zero,
      {0, 1}, ⟨0, by simp⟩, fun _ ↦ 1 / 2, fun _ _ ↦ by norm_num, by simp, fun _ ↦ one_pos,
      fun k ↦ ?_⟩
    rw [ENNReal.ofReal_one, one_mul, add_zero]
    refine (hsl_pt k).trans (ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨hLk_lo, hLk_hi⟩ := traj.lseq_bounds hf₁ hsm hlip k
    obtain ⟨⟨hβ_lo, hβ_hi⟩, ⟨hα_lo, _⟩, -, -⟩ := i2Piano_param_relations traj.gamma_pos
      traj.gamma_le_delta traj.tau_nonneg traj.omega_nonneg traj.omega_le_one traj.lmin_pos
      hLk_lo hLk_hi
    have hv_le := norm_exactInertialSubgrad_le_add hf₁ hlip hα_min_pos hα_lo hβ_lo hβ_hi
      (xPrev x_prev₀ x k) (traj.mem_dom k)
    have hu_eq : u k = x (k + 1) := i2PianoExactStep_eq_succ_of_omega_eq_one hf₁ traj hω1 k
    have hρ_abs : |ρ k| = Real.sqrt (2 * δ) * ‖x (k + 1) - x k‖ := by
      have hρk : ρ k = Real.sqrt (2 * δ) * ‖x (k + 1) - x k‖ :=
        ite_eq_left_iff.2 fun h ↦ False.elim (h hω1)
      rw [hρk, abs_of_nonneg (by positivity)]
    have hd1 := hstep_le_d (k + 1); rw [xPrev_succ] at hd1
    have hd0 := hstep_le_d k
    have hsum_I : ∑ i ∈ ({0, 1} : Finset ℤ), (1 / 2 : ℝ) * zeroExtendNeg d ((k : ℤ) + 1 - i) =
        1 / 2 * (d (k + 1) + d k) := by
      rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1), sub_zero, add_sub_cancel_right,
        ((by omega : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ))), zeroExtendNeg_natCast,
        zeroExtendNeg_natCast]; ring
    rw [hsum_I, hρ_abs]; change _ ≤ (2 * (p + Real.sqrt (2 * δ)) / Real.sqrt γ) * _
    rw [← hu_eq] at hd1 ⊢
    have hv_d : p * (‖u k - x k‖ + ‖x k - xPrev x_prev₀ x k‖) ≤
        p * (d (k + 1) / Real.sqrt γ + d k / Real.sqrt γ) :=
      mul_le_mul_of_nonneg_left (add_le_add hd1 hd0) hp_pos.le
    have hρ_d : Real.sqrt (2 * δ) * ‖u k - x k‖ ≤
        Real.sqrt (2 * δ) * (d (k + 1) / Real.sqrt γ) :=
      mul_le_mul_of_nonneg_left hd1 (Real.sqrt_nonneg _)
    have hd_nn : 0 ≤ d k / Real.sqrt γ := div_nonneg (Real.sqrt_nonneg _) hrt_γ_pos.le
    have hrhs_id : (2 * (p + Real.sqrt (2 * δ)) / Real.sqrt γ) * (1 / 2 * (d (k + 1) + d k)) =
        p * (d (k + 1) / Real.sqrt γ + d k / Real.sqrt γ) +
          Real.sqrt (2 * δ) * (d (k + 1) / Real.sqrt γ) +
          Real.sqrt (2 * δ) * (d k / Real.sqrt γ) := by field_simp [hrt_γ_pos.ne']; ring
    rw [hrhs_id]
    dsimp only [p, β_max, u, i2PianoExactStep] at hv_le hv_d hρ_d ⊢
    linarith [mul_nonneg (Real.sqrt_nonneg (2 * δ)) hd_nn]
  · have hω_lt : ω < 1 := lt_of_le_of_ne traj.omega_le_one hω1
    have h1ω_pos : 0 < 1 - ω := sub_pos.2 hω_lt
    have hrt_1ω_pos : 0 < Real.sqrt (1 - ω) := Real.sqrt_pos.2 h1ω_pos
    set q := subgradBoundQ L α_min α_max β_max τ
    have hq_pos := subgradBoundQ_pos (α_max := α_max) (β_max := β_max) (τ := τ) hlip.1 hα_min_pos
    set c := crucialConstC L α_min α_max β_max τ
    set d_c := crucialConstD α_min β_max
    have hc_nn :=
      crucialConstC_nonneg hlip.1.le hα_min_pos hα_max_pos.le hβ_max_nn traj.tau_nonneg
    have hd_c_nn := crucialConstD_nonneg hα_min_pos hβ_max_nn
    have hθ_pos := inexactTheta_pos traj.tau_nonneg
    let M_ρ : ℝ := max ((2 * δ * α_max / inexactTheta τ + c) / (1 - ω)) (d_c / γ)
    have hM_ρ_nn : 0 ≤ M_ρ := (div_nonneg hd_c_nn traj.gamma_pos.le).trans (le_max_right _ _)
    let b : ℝ := q * (1 / Real.sqrt (1 - ω) + 1 / Real.sqrt γ) + Real.sqrt (2 * M_ρ)
    have hb_pos : 0 < b := add_pos_of_pos_of_nonneg (mul_pos hq_pos (by positivity))
      (Real.sqrt_nonneg _)
    refine ⟨b, hb_pos, fun _ ↦ 0, fun _ ↦ le_rfl, summable_zero, {1}, Finset.singleton_nonempty 1,
      fun _ ↦ 1, fun _ _ ↦ zero_le_one, by simp, fun _ ↦ one_pos, fun k ↦ ?_⟩
    rw [ENNReal.ofReal_one, one_mul, Finset.sum_singleton, one_mul, add_sub_cancel_right,
      zeroExtendNeg_natCast, add_zero]
    refine (hsl_pt k).trans (ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨hLk_lo, hLk_hi⟩ := traj.lseq_bounds hf₁ hsm hlip k
    obtain ⟨⟨hβ_lo, hβ_hi⟩, ⟨hα_lo, hα_hi⟩, -, -⟩ := i2Piano_param_relations traj.gamma_pos
      traj.gamma_le_delta traj.tau_nonneg traj.omega_nonneg traj.omega_le_one traj.lmin_pos
      hLk_lo hLk_hi
    have hα_pos : 0 < i2PianoAlpha δ γ τ ω (L_seq k) := lt_of_lt_of_le hα_min_pos hα_lo
    have hv_le := norm_exactInertialSubgrad_le_sqrt_add hf₁ hlip hα_min_pos hα_lo hα_hi hβ_lo
      hβ_hi traj.tau_nonneg (traj.mem_dom k) (traj.inexact_step k)
    set nh := -i2PianoSubproblemVal f₀ f₁ δ γ τ ω x_prev₀ x L_seq k
    have hnh_nn : 0 ≤ nh := neg_nonneg.2 (i2PianoSubproblemVal_nonpos hf₁ traj k)
    have hrt_nh_le : Real.sqrt nh ≤ d k / Real.sqrt (1 - ω) := by
      rw [le_div_iff₀ hrt_1ω_pos]
      have hsq : (Real.sqrt nh * Real.sqrt (1 - ω)) ^ 2 ≤ d k ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hnh_nn, Real.sq_sqrt h1ω_pos.le,
          sq_i2PianoDecreaseTerm hf₁ traj k]
        dsimp only [nh]
        linarith [mul_nonneg traj.gamma_pos.le (sq_nonneg ‖x k - xPrev x_prev₀ x k‖)]
      exact (Real.sqrt_sq (by positivity)).symm.trans_le
        ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _)))
    have hdist33 := inexact_dist_approx_sq_le hf₁ hα_pos traj.tau_nonneg (traj.mem_dom k)
      (traj.inexact_step k)
    have hx_step_sq : ‖x (k + 1) - x k‖ ^ 2 ≤ (2 * α_max / inexactTheta τ) * nh := by
      have hm := mul_le_mul_of_nonneg_left hdist33
        (by positivity : 0 ≤ 2 * i2PianoAlpha δ γ τ ω (L_seq k) / inexactTheta τ)
      have hl : 2 * i2PianoAlpha δ γ τ ω (L_seq k) / inexactTheta τ *
          (inexactTheta τ / (2 * i2PianoAlpha δ γ τ ω (L_seq k)) * ‖x (k + 1) - x k‖ ^ 2) =
          ‖x (k + 1) - x k‖ ^ 2 := by field_simp [hα_pos.ne', hθ_pos.ne']
      have h2α : 2 * i2PianoAlpha δ γ τ ω (L_seq k) ≤ 2 * α_max := by
        dsimp only [α_max]; linarith [hα_hi]
      have hr : 2 * i2PianoAlpha δ γ τ ω (L_seq k) / inexactTheta τ * nh ≤
          (2 * α_max / inexactTheta τ) * nh :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2α hθ_pos.le) hnh_nn
      dsimp only [nh] at *; rw [i2PianoSubproblemVal_def] at *; linarith
    have hρ_le : |ρ k| ≤ Real.sqrt (2 * M_ρ) * d k := by
      have hρk : ρ k = Real.sqrt (2 * (δ * ‖x (k + 1) - x k‖ ^ 2 -
          c * i2PianoSubproblemVal f₀ f₁ δ γ τ ω x_prev₀ x L_seq k +
          d_c * ‖x k - xPrev x_prev₀ x k‖ ^ 2)) :=
        ite_eq_right_iff.2 fun h ↦ False.elim (hω1 h)
      rw [hρk, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hrad : 2 * (δ * ‖x (k + 1) - x k‖ ^ 2 -
          c * i2PianoSubproblemVal f₀ f₁ δ γ τ ω x_prev₀ x L_seq k +
          d_c * ‖x k - xPrev x_prev₀ x k‖ ^ 2) ≤ (Real.sqrt (2 * M_ρ) * d k) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), sq_i2PianoDecreaseTerm hf₁ traj k]
        have hm1 : 2 * δ * α_max / inexactTheta τ + c ≤ M_ρ * (1 - ω) :=
          (div_le_iff₀ h1ω_pos).1 (le_max_left _ _)
        have hm2 : d_c ≤ M_ρ * γ := (div_le_iff₀ traj.gamma_pos).1 (le_max_right _ _)
        have hp1 := mul_le_mul_of_nonneg_right hm1 hnh_nn
        have hp2 := mul_le_mul_of_nonneg_right hm2 (sq_nonneg ‖x k - xPrev x_prev₀ x k‖)
        have hp3 := mul_le_mul_of_nonneg_left hx_step_sq hδ_pos.le
        dsimp only [nh] at *; linarith [(by ring : δ * (2 * α_max / inexactTheta τ *
          -i2PianoSubproblemVal f₀ f₁ δ γ τ ω x_prev₀ x L_seq k) =
          (2 * δ * α_max / inexactTheta τ) *
            -i2PianoSubproblemVal f₀ f₁ δ γ τ ω x_prev₀ x L_seq k)]
      exact (Real.sqrt_le_sqrt hrad).trans_eq
        (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    have hv_d : q * (Real.sqrt nh + ‖x k - xPrev x_prev₀ x k‖) ≤
        q * (1 / Real.sqrt (1 - ω) + 1 / Real.sqrt γ) * d k := by
      have hsum_le := add_le_add hrt_nh_le (hstep_le_d k)
      exact (mul_le_mul_of_nonneg_left hsum_le hq_pos.le).trans_eq (by ring)
    dsimp only [b, q, α_max, β_max, nh] at hv_le hv_d ⊢
    rw [i2PianoSubproblemVal_def] at hv_d; linarith

/-- **Instantiation of `IsAbstractDescentScheme` for `i²Piano`**. -/
theorem i2Piano_isAbstractDescentScheme {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H}
    {L δ γ η L_min L_max τ ω : ℝ} {x_prev₀ : H} {x : ℕ → H} {L_seq : ℕ → ℝ}
    (hf₁ : IsProperClosedConvex f₁) (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀)
    (hlip : HasLipschitzGradOnDomain f₀ f₁ L) (hbdd : IsCompositeBoundedBelow f₀ f₁)
    (traj : IsI2PianoTrajectory f₀ f₁ δ γ η L_min L_max τ ω x_prev₀ x L_seq) :
    IsAbstractDescentScheme (meritF (TauCeti.erealCompositeObj f₀ f₁))
      (i2PianoLyapunov f₀ f₁ δ) x
      (i2PianoExactStep f₀ f₁ δ γ τ ω x_prev₀ x L_seq)
      (i2PianoAuxRho f₀ f₁ L δ γ η L_min L_max τ ω x_prev₀ x L_seq)
      (xPrev x_prev₀ x)
      (i2PianoDecreaseTerm f₀ f₁ δ γ τ ω x_prev₀ x L_seq) := by
  have hδ_pos : 0 < δ := traj.gamma_pos.trans_le traj.gamma_le_delta
  have hbdd_Φ := bddBelow_i2PianoLyapunov hbdd hδ_pos.le
  have hdesc := i2Piano_sufficientDecreaseCond hf₁ traj
  have hms := (i2Piano_meritSandwichCond hf₁ hsm hlip hbdd traj).1
  have hrel := i2Piano_relativeErrorCond hf₁ hsm hlip traj
  obtain ⟨_, hstep_lim, hh_lim_fn⟩ := i2Piano_tendsto_step_and_subproblem hf₁ hbdd traj
  have hdiff : Tendsto (fun k ↦ ‖i2PianoExactStep f₀ f₁ δ γ τ ω x_prev₀ x L_seq k - x k‖)
      atTop (𝓝 0) := by
    by_cases hω1 : ω = 1
    · have heq : ∀ k, ‖i2PianoExactStep f₀ f₁ δ γ τ ω x_prev₀ x L_seq k - x k‖ =
          ‖x (k + 1) - xPrev x_prev₀ x (k + 1)‖ := fun k ↦ by
        rw [i2PianoExactStep_eq_succ_of_omega_eq_one hf₁ traj hω1 k, xPrev_succ]
      rw [funext heq]; exact (tendsto_add_atTop_iff_nat 1).2 hstep_lim
    · have hh_lim := hh_lim_fn (lt_of_le_of_ne traj.omega_le_one hω1)
      set α_max := 2 / L_min
      have hsq_lim : Tendsto (fun k ↦ ‖i2PianoExactStep f₀ f₁ δ γ τ ω x_prev₀ x L_seq k -
          x k‖ ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
          (by simpa using (hh_lim.neg).const_mul (2 * α_max * (1 + τ / 2)))
        obtain ⟨hLk_lo, hLk_hi⟩ := traj.lseq_bounds hf₁ hsm hlip k
        obtain ⟨_, ⟨_, hα_hi⟩, -, -⟩ := i2Piano_param_relations traj.gamma_pos
          traj.gamma_le_delta traj.tau_nonneg traj.omega_nonneg traj.omega_le_one traj.lmin_pos
          hLk_lo hLk_hi
        have hα_pos := i2PianoAlpha_pos traj.gamma_pos traj.gamma_le_delta traj.tau_nonneg
          traj.omega_nonneg (lt_of_lt_of_le traj.lmin_pos hLk_lo)
        have hd1 := inexact_dist_exact_sq_le hf₁ hα_pos (traj.mem_dom k) (traj.inexact_step k)
        have hm := mul_le_mul_of_nonneg_left hd1
          (by positivity : 0 ≤ 2 * i2PianoAlpha δ γ τ ω (L_seq k))
        have hl : 2 * i2PianoAlpha δ γ τ ω (L_seq k) *
            (1 / (2 * i2PianoAlpha δ γ τ ω (L_seq k)) *
              ‖i2PianoExactStep f₀ f₁ δ γ τ ω x_prev₀ x L_seq k - x k‖ ^ 2) =
            ‖i2PianoExactStep f₀ f₁ δ γ τ ω x_prev₀ x L_seq k - x k‖ ^ 2 := by
          rw [i2PianoExactStep_def]; field_simp [hα_pos.ne']
        have hnh_nn : 0 ≤ (1 + τ / 2) * -i2PianoSubproblemVal f₀ f₁ δ γ τ ω x_prev₀ x L_seq k :=
          mul_nonneg (by linarith [traj.tau_nonneg])
            (neg_nonneg.2 (i2PianoSubproblemVal_nonpos hf₁ traj k))
        have h2α : 2 * i2PianoAlpha δ γ τ ω (L_seq k) ≤ 2 * α_max := by
          dsimp only [α_max]; linarith [hα_hi]
        have hr : 2 * i2PianoAlpha δ γ τ ω (L_seq k) *
            ((1 + τ / 2) * -i2PianoSubproblemVal f₀ f₁ δ γ τ ω x_prev₀ x L_seq k) ≤
            2 * α_max * (1 + τ / 2) * -i2PianoSubproblemVal f₀ f₁ δ γ τ ω x_prev₀ x L_seq k :=
          (mul_le_mul_of_nonneg_right h2α hnh_nn).trans_eq (by ring)
        dsimp only [i2PianoExactStep] at *; rw [i2PianoSubproblemVal_def] at *; linarith
      exact ((by simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq_lim :
        Tendsto (fun k ↦ Real.sqrt (‖i2PianoExactStep f₀ f₁ δ γ τ ω x_prev₀ x L_seq k -
          x k‖ ^ 2)) atTop (𝓝 0))).congr fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  have hrt_γ_pos : 0 < Real.sqrt γ := Real.sqrt_pos.2 traj.gamma_pos
  exact
    { proper_F := isProperPotential_meritF
        (isProperPotential_erealCompositeObj f₀ hf₁.isProperPotential)
      lsc_F := lowerSemicontinuous_meritF (lowerSemicontinuous_erealCompositeObj hf₁ hsm)
      proper_Φ := isProperPotential_i2PianoLyapunov f₀ δ hf₁.isProperPotential
      lsc_Φ := lowerSemicontinuous_i2PianoLyapunov δ hf₁ hsm
      bddBelow_Φ := hbdd_Φ
      nonneg_d := fun _ ↦ Real.sqrt_nonneg _
      exists_seq := ⟨fun _ ↦ 1, fun _ ↦ 1, _, hdesc, hms, hrel,
        parameterSeqCond_const one_pos one_pos⟩
      subseq_cont := subseqContinuityCond_meritF_of_tendsto_diff hf₁ hsm hbdd_Φ
        (fun _ ↦ Real.sqrt_nonneg _) hdesc (by simp [Set.range_const]) hms hrel
        (by simp [Set.range_const]) hdiff
      step_dist := ⟨1 / Real.sqrt γ, by positivity, 1, fun k ↦ by
        rw [((by omega : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ))), zeroExtendNeg_natCast,
          one_div_mul_eq_div, le_div_iff₀ hrt_γ_pos]
        have hsq : (‖x (k + 1) - x k‖ * Real.sqrt γ) ^ 2 ≤
            i2PianoDecreaseTerm f₀ f₁ δ γ τ ω x_prev₀ x L_seq (k + 1) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt traj.gamma_pos.le,
            sq_i2PianoDecreaseTerm hf₁ traj (k + 1), xPrev_succ]
          have hh := i2PianoSubproblemVal_nonpos hf₁ traj (k + 1)
          nlinarith [sub_nonneg.2 traj.omega_le_one]
        exact (Real.sqrt_sq (mul_nonneg (norm_nonneg _) hrt_γ_pos.le)).symm.trans_le
          ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _)))⟩ }

end MeritSandwichAndRelativeError

/-! ### Main Convergence Theorem, Corollaries, and 2D Non-Vacuity -/
section GlobalConvergence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Global convergence of `i²Piano`**: on a finite-dimensional real Hilbert space, if the
quadratic-augmented merit function `meritF (TauCeti.erealCompositeObj f₀ f₁)` is a KL function and
the `i²Piano` iterate sequence `x` is bounded, then `x` has finite trajectory length and converges
to a stationary point of `TauCeti.erealCompositeObj f₀ f₁`. -/
theorem i2Piano_convergence {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H}
    {L δ γ η L_min L_max τ ω : ℝ} {x_prev₀ : H} {x : ℕ → H} {L_seq : ℕ → ℝ}
    (hf₁ : IsProperClosedConvex f₁) (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀)
    (hlip : HasLipschitzGradOnDomain f₀ f₁ L) (hbdd_f : IsCompositeBoundedBelow f₀ f₁)
    (traj : IsI2PianoTrajectory f₀ f₁ δ γ η L_min L_max τ ω x_prev₀ x L_seq)
    (hkl : IsKLFunction (meritF (TauCeti.erealCompositeObj f₀ f₁)))
    (hbdd_x : Bornology.IsBounded (Set.range x)) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      ∃ x_star : H, Tendsto x atTop (𝓝 x_star) ∧
        IsStationaryPoint (TauCeti.erealCompositeObj f₀ f₁) x_star := by
  have hscheme := i2Piano_isAbstractDescentScheme hf₁ hsm hlip hbdd_f traj
  have hρ_lim := (i2Piano_meritSandwichCond hf₁ hsm hlip hbdd_f traj).2
  set ρ := i2PianoAuxRho f₀ f₁ L δ γ η L_min L_max τ ω x_prev₀ x L_seq
  obtain ⟨Cx, hCx⟩ := Metric.isBounded_iff.1 hbdd_x
  obtain ⟨Cρ, hCρ⟩ := Metric.isBounded_iff.1 (Metric.isBounded_range_of_tendsto _ hρ_lim)
  have hbdd_pair : Bornology.IsBounded (Set.range (fun k ↦ WithLp.toLp 2 (x k, ρ k))) := by
    refine Metric.isBounded_iff.2 ⟨|Cx| + |Cρ|, ?_⟩
    rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
    have hdx : dist (x j) (x k) ≤ |Cx| :=
      (hCx (mem_range_self j) (mem_range_self k)).trans (le_abs_self Cx)
    have hdρ : dist (ρ j) (ρ k) ≤ |Cρ| :=
      (hCρ (mem_range_self j) (mem_range_self k)).trans (le_abs_self Cρ)
    rw [WithLp.prod_dist_eq_of_L2]
    change Real.sqrt (dist (x j) (x k) ^ 2 + dist (ρ j) (ρ k) ^ 2) ≤ |Cx| + |Cρ|
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
    nlinarith [dist_nonneg (x := x j) (y := x k), dist_nonneg (x := ρ j) (y := ρ k),
      abs_nonneg Cx, abs_nonneg Cρ]
  obtain ⟨_, hsum_step, _, hstat_fn⟩ := abstract_scheme_convergence hscheme hbdd_pair hkl
  obtain ⟨x_star, hz_lim, hstat_z⟩ := hstat_fn 0 hρ_lim
  have hx_lim : Tendsto x atTop (𝓝 x_star) :=
    ((WithLp.continuous_fst 2 H ℝ).tendsto (WithLp.toLp 2 (x_star, 0))).comp hz_lim
  exact ⟨hsum_step, x_star, hx_lim, (isStationaryPoint_meritF_iff.1 hstat_z).1⟩

/-- **Primal-KL convergence corollary**: if `TauCeti.erealCompositeObj f₀ f₁` is a KL function and
`x` is bounded, `i²Piano` has finite trajectory length and converges to a stationary point. -/
theorem i2Piano_convergence_of_isKLFunction {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H}
    {L δ γ η L_min L_max τ ω : ℝ} {x_prev₀ : H} {x : ℕ → H} {L_seq : ℕ → ℝ}
    (hf₁ : IsProperClosedConvex f₁) (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀)
    (hlip : HasLipschitzGradOnDomain f₀ f₁ L) (hbdd_f : IsCompositeBoundedBelow f₀ f₁)
    (traj : IsI2PianoTrajectory f₀ f₁ δ γ η L_min L_max τ ω x_prev₀ x L_seq)
    (hkl : IsKLFunction (TauCeti.erealCompositeObj f₀ f₁))
    (hbdd_x : Bornology.IsBounded (Set.range x)) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      ∃ x_star : H, Tendsto x atTop (𝓝 x_star) ∧
        IsStationaryPoint (TauCeti.erealCompositeObj f₀ f₁) x_star :=
  i2Piano_convergence hf₁ hsm hlip hbdd_f traj (isKLFunction_meritF hkl) hbdd_x

/-- **Coercive-Lyapunov convergence corollary**: when `i2PianoLyapunov f₀ f₁ δ` has bounded
sublevel sets, boundedness of `x` holds automatically and `i²Piano` converges to a stationary
point. -/
theorem i2Piano_convergence_of_hasBoundedSublevels {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H}
    {L δ γ η L_min L_max τ ω : ℝ} {x_prev₀ : H} {x : ℕ → H} {L_seq : ℕ → ℝ}
    (hf₁ : IsProperClosedConvex f₁) (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀)
    (hlip : HasLipschitzGradOnDomain f₀ f₁ L) (hbdd_f : IsCompositeBoundedBelow f₀ f₁)
    (traj : IsI2PianoTrajectory f₀ f₁ δ γ η L_min L_max τ ω x_prev₀ x L_seq)
    (hkl : IsKLFunction (meritF (TauCeti.erealCompositeObj f₀ f₁)))
    (hcoercive : HasBoundedSublevels (i2PianoLyapunov f₀ f₁ δ)) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      ∃ x_star : H, Tendsto x atTop (𝓝 x_star) ∧
        IsStationaryPoint (TauCeti.erealCompositeObj f₀ f₁) x_star := by
  have htop : i2PianoLyapunov f₀ f₁ δ (WithLp.toLp 2 (x 0, xPrev x_prev₀ x 0)) ≠ ⊤ := by
    rw [i2PianoLyapunov_apply]
    refine EReal.add_ne_top ?_ (EReal.coe_ne_top _)
    rw [← mem_effectiveDomain_iff, effectiveDomain_erealCompositeObj]; exact traj.mem_dom_zero
  have hbdd_x := (isBounded_range_fst_of_hasBoundedSublevels_sufficientDecrease hcoercive htop
    (i2Piano_sufficientDecreaseCond hf₁ traj)).2
  exact i2Piano_convergence hf₁ hsm hlip hbdd_f traj hkl hbdd_x

end GlobalConvergence

section Benchmark2D

/-- **Concrete 2D non-vacuity on `EuclideanSpace ℝ (Fin 2)`**: for `quadSmooth2D` + `zeroConvex2D`
with positive inexactness tolerance `τ = 1`, nontrivial inertia `δ = 2 > γ = 1 > 0`, and
non-origin initial iterate `x 0 = ![1, 2]` (`x 0 0 ≠ 0`), the canonical `i²Piano` trajectory
satisfies all hypotheses of `i2Piano_convergence`, maintains strictly positive inertial weights
`β_k > 0`, has finite trajectory length, and converges to the unique stationary point `0`. -/
theorem exists_nontrivial_i2Piano_convergence_2D :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin 2)) (L_seq : ℕ → ℝ) (x_prev₀ : EuclideanSpace ℝ (Fin 2)),
      x 0 0 ≠ 0 ∧
      IsI2PianoTrajectory quadSmooth2D zeroConvex2D 2 1 2 (1 / 2) 2 1 (1 / 2) x_prev₀ x L_seq ∧
      (∀ k, 0 < i2PianoBeta 2 1 1 (1 / 2) (L_seq k)) ∧
      Bornology.IsBounded (Set.range x) ∧
      Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      Tendsto x atTop (𝓝 0) ∧
      IsStationaryPoint (TauCeti.erealCompositeObj quadSmooth2D zeroConvex2D) 0 := by
  let x_prev₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let x := i2PianoCanonicalTrajectory quadSmooth2D zeroConvex2D 2 1 2 1 1 (1 / 2) x_prev₀ x₀
  let L_seq := i2PianoCanonicalLSeq quadSmooth2D zeroConvex2D 2 1 2 1 1 (1 / 2) x_prev₀ x₀
  have hdom : ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ effectiveDomain zeroConvex2D :=
    fun _ ↦ EReal.zero_ne_top
  have htraj : IsI2PianoTrajectory quadSmooth2D zeroConvex2D 2 1 2 (1 / 2) 2 1 (1 / 2)
      x_prev₀ x L_seq :=
    isI2PianoTrajectory_canonical isProperClosedConvex_zeroConvex2D
      isSmoothOnDomainClosure_quadSmooth2D hasLipschitzGradOnDomain_quadSmooth2D
      (hdom x_prev₀) (hdom x₀) one_pos (by norm_num) one_lt_two (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩ zero_le_one (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
  have hcoercive : HasBoundedSublevels (i2PianoLyapunov quadSmooth2D zeroConvex2D 2) :=
    hasBoundedSublevels_quadLyapunov2D zero_lt_two
  obtain ⟨hsum, x_star, hx_lim, hstat⟩ := i2Piano_convergence_of_hasBoundedSublevels
    isProperClosedConvex_zeroConvex2D isSmoothOnDomainClosure_quadSmooth2D
    hasLipschitzGradOnDomain_quadSmooth2D isCompositeBoundedBelow_quadSmooth2D
    htraj isKLFunction_meritF_quadComposite2D hcoercive
  have hx_star0 : x_star = 0 := (isStationaryPoint_quadComposite2D_iff x_star).1 hstat
  subst hx_star0
  have hx0_ne : x 0 0 ≠ 0 := by change x₀ 0 ≠ 0; exact one_ne_zero
  have hβ_pos : ∀ k, 0 < i2PianoBeta 2 1 1 (1 / 2) (L_seq k) := fun k ↦
    i2PianoBeta_pos_of_lt one_pos one_lt_two zero_le_one (by norm_num)
      (lt_of_lt_of_le (by norm_num) (htraj.lmin_le_lseq k))
  exact ⟨x, L_seq, x_prev₀, hx0_ne, htraj, hβ_pos,
    Metric.isBounded_range_of_tendsto x hx_lim, hsum, hx_lim, hstat⟩

end Benchmark2D
end Papers.arxiv_2302_07545
