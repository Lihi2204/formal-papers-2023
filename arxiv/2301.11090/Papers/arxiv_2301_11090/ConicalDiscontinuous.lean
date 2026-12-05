module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodoros Katsaounis, Ioanna Mousikou,
   Athanasios E. Tzavaras, "Self-similar axisymmetric flows with swirl", arXiv:2301.11090,
   https://arxiv.org/abs/2301.11090. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11090.ConicalFlows

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Non-Existence of Single-Point Discontinuous Conical Self-Similar Euler Solutions (Theorem 2)

Formalizes Section 4.2 ("Discontinuous Solutions", `\eqref{th-con}`, Theorem 2, and
`\eqref{jump-con}`) of Katsaounis–Mousikou–Tzavaras (`arXiv:2301.11090v1`), together with
intended-domain weak-solution non-vacuity and non-integrability of the continuous conical Euler
solutions `\eqref{sol-con}`.

## Main declarations

* `IsConicalDiscontinuousEulerCandidate`,
  `IsConicalDiscontinuousEulerCandidate.leftLim_and_rightLim_deriv_half_sq`: single-point
  discontinuous conical candidate `\eqref{th-con}` and one-sided derivative limits at
  $\xi = \sigma$.
* `theorem_2_no_discontinuous_conical_euler`, `theorem_2_case_analysis_contradiction`,
  `theorem_2_no_single_point_discontinuous_conical_solution`: **Theorem 2** (both the sharp
  ODE-derived theorem for all $\sigma \in (\xi_0, \infty) \setminus \{0\}$ with zero ansatz
  smuggling and the paper's explicit Case 1 / Case 2a / Case 2b contradiction via
  `\eqref{jump-con}`, $J_{\mathrm{con}}(\xi)$, and $F(\xi)$).
* `isWeakSelfSimilarEulerOn_continuousConicalStreamPos`,
  `not_integrableOn_continuousConicalStreamPos`,
  `exists_nontrivial_continuous_conical_euler_solution`: intended-domain $W^{1,1}_{\mathrm{loc}}$
  weak-solution witness and global $L^1$ non-integrability for continuous conical solutions
  `\eqref{sol-con}`.

## Source correspondence

* `KMT-HYP2022.tex` (`arXiv:2301.11090v1`), Section 4.1–4.2
  (`\eqref{sol-con}`, `\eqref{th-con}`, Theorem 2, `\eqref{jump-con}`, lines 273–358).

## Formalization Notes

See `README.md#formalization-notes` for (1) the $W^{1,1}_{\mathrm{loc}}((\xi_0, \infty))$
generalization of the regularity class, and (2) the sharpness condition $\sigma \neq 0$ in
Theorem 2 when $\xi_0 < 0$ (counterexamples proved in `ConicalZeroJumpCounterexample.lean`).
-/

public section
noncomputable section
namespace Papers.arxiv_2301_11090

open MeasureTheory Set Filter Topology TauCeti.PDE

/-! ### 1. Discontinuous conical candidate (`\eqref{th-con}`) and Theorem 2 -/

/-- A single-point discontinuous solution candidate $(\theta, V, P, U)$ on a conical domain
$(\xi_0, \infty)$ with jump at $\sigma \in (\xi_0, \infty) \setminus \{0\}$ of the form
`\eqref{th-con}` (Section 4.2, lines 310–339). -/
structure IsConicalDiscontinuousEulerCandidate
    (ξ₀ σ k_minus k_plus : ℝ) (θ V P U : ℝ → ℝ) : Prop where
  /-- Jump location $\sigma \in (\xi_0, \infty)$ with $\sigma \neq 0$. -/
  xi0_lt_sigma : ξ₀ < σ
  sigma_ne_zero : σ ≠ 0
  /-- Weak solution of `\eqref{theta-eq}`–`\eqref{p-eq}` on $(\xi_0, \infty)$ of class
  $\theta \in W^{1,1}_{\mathrm{loc}}((\xi_0, \infty))$ and
  $V, P \in BV((\xi_0, \infty)) \cap L^\infty((\xi_0, \infty))$. -/
  weak_solution : IsWeakSelfSimilarEulerOn ξ₀ θ V P U
  /-- Non-trivial stream profile $\theta(\xi) \neq 0$ on $(\xi_0, \sigma)$ and
  $(\sigma, \infty)$. -/
  theta_ne_zero_left : ∀ ξ ∈ Ioo ξ₀ σ, θ ξ ≠ 0
  theta_ne_zero_right : ∀ ξ ∈ Ioi σ, θ ξ ≠ 0
  /-- Stream-function profile `\eqref{th-con}`a on $(\xi_0, \sigma)$:
  $\frac{\theta^2(\xi)}{2} = k_- J_{\mathrm{con}}(\xi)$. -/
  theta_sq_left : ∀ ξ ∈ Ioo ξ₀ σ, (θ ξ) ^ 2 / 2 = k_minus * conicalAuxJ ξ₀ σ ξ
  /-- Stream-function profile `\eqref{th-con}`a on $(\sigma, \infty)$:
  $\frac{\theta^2(\xi)}{2} = k_+ (\phi(\xi) - \phi(\sigma))$. -/
  theta_sq_right : ∀ ξ ∈ Ioi σ, (θ ξ) ^ 2 / 2 = k_plus * (eulerPhi ξ - eulerPhi σ)

/-- One-sided limits of $\left(\frac{\theta^2}{2}\right)'$ at $\xi = \sigma$ for a conical
discontinuous candidate `\eqref{th-con}`:
$k_- (\phi'(\sigma) - 2 F(\xi_0) \sigma)$ from the left and $k_+ \phi'(\sigma)$ from the right. -/
theorem IsConicalDiscontinuousEulerCandidate.leftLim_and_rightLim_deriv_half_sq
    {ξ₀ σ k_minus k_plus : ℝ} {θ V P U : ℝ → ℝ}
    (h : IsConicalDiscontinuousEulerCandidate ξ₀ σ k_minus k_plus θ V P U) :
    Function.leftLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) σ =
      k_minus * (deriv eulerPhi σ - 2 * conicalSlopeF σ ξ₀ * σ) ∧
    Function.rightLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) σ =
      k_plus * deriv eulerPhi σ := by
  have hL_eq : ∀ ξ ∈ Ioo ξ₀ σ,
      deriv (fun s ↦ (θ s) ^ 2 / 2) ξ = k_minus * deriv (conicalAuxJ ξ₀ σ) ξ := by
    intro ξ hξ
    have hloc : (fun s ↦ (θ s) ^ 2 / 2) =ᶠ[𝓝 ξ] (fun s ↦ k_minus * conicalAuxJ ξ₀ σ s) :=
      Eventually.mono (isOpen_Ioo.mem_nhds hξ) h.theta_sq_left
    rw [hloc.deriv_eq,
      (((differentiable_conicalAuxJ ξ₀ σ ξ).hasDerivAt).const_mul k_minus).deriv]
  have hR_eq : ∀ ξ ∈ Ioi σ,
      deriv (fun s ↦ (θ s) ^ 2 / 2) ξ = k_plus * deriv eulerPhi ξ := by
    intro ξ hξ
    have hloc : (fun s ↦ (θ s) ^ 2 / 2) =ᶠ[𝓝 ξ]
        (fun s ↦ k_plus * (eulerPhi s - eulerPhi σ)) :=
      Eventually.mono (isOpen_Ioi.mem_nhds hξ) h.theta_sq_right
    rw [hloc.deriv_eq,
      ((((differentiable_eulerPhi ξ).hasDerivAt).sub_const (eulerPhi σ)).const_mul k_plus).deriv]
  have hL_tendsto : Tendsto (deriv (fun s ↦ (θ s) ^ 2 / 2)) (𝓝[<] σ)
      (𝓝 (k_minus * (deriv eulerPhi σ - 2 * conicalSlopeF σ ξ₀ * σ))) := by
    have hcont : Continuous (fun ξ ↦ k_minus * deriv (conicalAuxJ ξ₀ σ) ξ) := by
      have : (fun ξ ↦ k_minus * deriv (conicalAuxJ ξ₀ σ) ξ) =
          (fun ξ ↦ k_minus * (deriv eulerPhi ξ - 2 * conicalSlopeF σ ξ₀ * ξ)) := by
        ext ξ; rw [deriv_conicalAuxJ]
      rw [this]
      exact continuous_const.mul
        (differentiable_deriv_eulerPhi.continuous.sub (continuous_const.mul continuous_id))
    have hlim : Tendsto (fun ξ ↦ k_minus * deriv (conicalAuxJ ξ₀ σ) ξ) (𝓝[<] σ)
        (𝓝 (k_minus * (deriv eulerPhi σ - 2 * conicalSlopeF σ ξ₀ * σ))) := by
      rw [← deriv_conicalAuxJ ξ₀ σ σ]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds h.xi0_lt_sigma] with ξ hξ0 hξσ
    exact (hL_eq ξ ⟨hξ0, hξσ⟩).symm
  have hR_tendsto : Tendsto (deriv (fun s ↦ (θ s) ^ 2 / 2)) (𝓝[>] σ)
      (𝓝 (k_plus * deriv eulerPhi σ)) := by
    have hcont : Continuous (fun ξ ↦ k_plus * deriv eulerPhi ξ) :=
      continuous_const.mul differentiable_deriv_eulerPhi.continuous
    have hlim : Tendsto (fun ξ ↦ k_plus * deriv eulerPhi ξ) (𝓝[>] σ)
        (𝓝 (k_plus * deriv eulerPhi σ)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    exact Eventually.of_forall fun ξ hξ ↦ (hR_eq ξ hξ).symm
  exact ⟨leftLim_eq_of_tendsto hL_tendsto, rightLim_eq_of_tendsto hR_tendsto⟩

/-- **Theorem 2** (`KMT-HYP2022.tex`, lines 333–358):
There does not exist a weak solution $(\theta, V, P, U)$ of `\eqref{theta-eq}`–`\eqref{p-eq}` on a
conical domain $(\xi_0, \infty)$ of class $\theta \in W^{1,1}_{\mathrm{loc}}((\xi_0, \infty))$,
$V, P \in BV((\xi_0, \infty)) \cap L^\infty((\xi_0, \infty))$ with a single-point discontinuity at
$\sigma \in (\xi_0, \infty) \setminus \{0\}$ of the form `\eqref{th-con}`. The Rankine–Hugoniot
jump conditions `\eqref{jump}` are derived directly from `weak_solution` via Proposition 1. -/
theorem theorem_2_no_discontinuous_conical_euler
    (ξ₀ σ k_minus k_plus : ℝ) (θ V P U : ℝ → ℝ) :
    ¬ IsConicalDiscontinuousEulerCandidate ξ₀ σ k_minus k_plus θ V P U := by
  intro h
  -- Step 1: Positivity of `k_plus` on `(σ, ∞)` (proof of Theorem 2, line 347)
  have hk_plus_pos : 0 < k_plus := by
    have hmem : σ + 1 ∈ Ioi σ := by simp
    have hsq_pos : 0 < (θ (σ + 1)) ^ 2 / 2 :=
      div_pos (sq_pos_of_ne_zero (h.theta_ne_zero_right (σ + 1) hmem)) zero_lt_two
    rw [h.theta_sq_right (σ + 1) hmem] at hsq_pos
    have hphi_pos : 0 < eulerPhi (σ + 1) - eulerPhi σ :=
      sub_pos.2 (strictMono_eulerPhi (by linarith))
    exact pos_of_mul_pos_left hsq_pos hphi_pos.le
  -- Step 2: Right derivative at `σ` is strictly positive: `k_plus * deriv eulerPhi σ > 0`
  have hright_deriv_pos : 0 < k_plus * deriv eulerPhi σ :=
    mul_pos hk_plus_pos (deriv_eulerPhi_pos σ)
  -- Step 3: Left derivative at `σ` is non-positive because `k_minus * conicalAuxJ ξ₀ σ ξ > 0`
  -- on `(ξ₀, σ)` and vanishes at the right endpoint `σ`
  have hleft_deriv_nonpos :
      k_minus * (deriv eulerPhi σ - 2 * conicalSlopeF σ ξ₀ * σ) ≤ 0 := by
    have hhas : HasDerivAt (fun ξ ↦ k_minus * conicalAuxJ ξ₀ σ ξ)
        (k_minus * (deriv eulerPhi σ - 2 * conicalSlopeF σ ξ₀ * σ)) σ :=
      (hasDerivAt_conicalAuxJ ξ₀ σ σ).const_mul k_minus
    have hlim : Tendsto (slope (fun ξ ↦ k_minus * conicalAuxJ ξ₀ σ ξ) σ)
        (𝓝[<] σ) (𝓝 (k_minus * (deriv eulerPhi σ - 2 * conicalSlopeF σ ξ₀ * σ))) :=
      hhas.tendsto_slope.mono_left (nhdsWithin_mono σ fun x hx ↦ ne_of_lt hx)
    refine le_of_tendsto hlim ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds h.xi0_lt_sigma] with ξ hξ0 hξσ
    rw [slope_def_field, conicalAuxJ_right, mul_zero, sub_zero]
    have hnum_pos : 0 < k_minus * conicalAuxJ ξ₀ σ ξ := by
      rw [← h.theta_sq_left ξ ⟨hξ0, hξσ⟩]
      exact div_pos (sq_pos_of_ne_zero (h.theta_ne_zero_left ξ ⟨hξ0, hξσ⟩)) zero_lt_two
    have hden_neg : ξ - σ < 0 := sub_neg.2 hξσ
    exact (div_neg_of_pos_of_neg hnum_pos hden_neg).le
  -- Step 4: Derive `\eqref{jump}` from Proposition 1 and contradict at `σ ≠ 0`
  have hjump : HasEulerJumpConditionsAt θ V P σ :=
    hasEulerJumpConditionsAt_of_isWeakSelfSimilarEulerOn h.weak_solution h.xi0_lt_sigma
  obtain ⟨hL, hR⟩ := h.leftLim_and_rightLim_deriv_half_sq
  have heq := hjump.rightLim_deriv_half_sq_eq_leftLim h.sigma_ne_zero
  rw [hL, hR] at heq
  linarith

/-- Explicit case-split proof of **Theorem 2** for $\sigma > 0$ via `\eqref{jump-con}`,
`conicalAuxJ_pos_of_abs_lt` (Case 1: $\xi_0 > 0$ and Case 2a: $\xi_0 < 0, |\xi_0| < \sigma$), and
`conicalAuxJ_neg_of_lt_neg` (Case 2b: $\xi_0 < 0, |\xi_0| > \sigma$), matching lines 341–358 of
`KMT-HYP2022.tex`. -/
theorem theorem_2_case_analysis_contradiction
    {ξ₀ σ k_minus k_plus : ℝ} (hσ : 0 < σ) (hlt : ξ₀ < σ) (hne : ξ₀ ^ 2 - σ ^ 2 ≠ 0)
    (hk_plus : 0 < k_plus)
    (hsign_left : ∀ ξ ∈ Ioo ξ₀ σ, 0 < k_minus * conicalAuxJ ξ₀ σ ξ)
    (hjump : k_plus * deriv eulerPhi σ =
      k_minus * (deriv eulerPhi σ - 2 * conicalSlopeF σ ξ₀ * σ)) :
    False := by
  have hk_minus_ne : k_minus ≠ 0 := by
    intro h0
    have hmid : (ξ₀ + σ) / 2 ∈ Ioo ξ₀ σ := ⟨by linarith, by linarith⟩
    have hpos := hsign_left ((ξ₀ + σ) / 2) hmid
    rw [h0, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  have hd : deriv eulerPhi σ ≠ 0 := (deriv_eulerPhi_pos σ).ne'
  have hratio : k_plus / k_minus = conicalJumpRatio ξ₀ σ := by
    rw [div_eq_iff hk_minus_ne, conicalJumpRatio_apply, ← conicalSlopeF_apply]
    have h1 : k_plus =
        (k_minus * (deriv eulerPhi σ - 2 * conicalSlopeF σ ξ₀ * σ)) / deriv eulerPhi σ := by
      rw [← hjump, mul_div_cancel_right₀ _ hd]
    rw [h1]
    field_simp [hd]
  have hsub_ne : ξ₀ - σ ≠ 0 := sub_ne_zero.2 hlt.ne
  have hadd_ne : ξ₀ + σ ≠ 0 := by
    intro hadd
    apply hne
    calc ξ₀ ^ 2 - σ ^ 2 = (ξ₀ - σ) * (ξ₀ + σ) := by ring
      _ = 0 := by rw [hadd, mul_zero]
  have hscaled : ((ξ₀ + σ) / (2 * σ)) * (k_plus / k_minus) = conicalScaledJumpRHS ξ₀ σ := by
    rw [hratio, conical_jump_relation_eq hσ.ne' hsub_ne hadd_ne]
  have hrhs_neg : conicalScaledJumpRHS ξ₀ σ < 0 := conicalScaledJumpRHS_neg hσ hlt
  have hmid : (ξ₀ + σ) / 2 ∈ Ioo ξ₀ σ := ⟨by linarith, by linarith⟩
  have hJ_mid := hsign_left ((ξ₀ + σ) / 2) hmid
  rcases lt_or_gt_of_ne hadd_ne with hadd_neg | hadd_pos
  · -- Case 2b: `ξ₀ + σ < 0` (`ξ₀ < -σ < 0 < σ`)
    have hlt_neg : ξ₀ < -σ := by linarith
    have hJ_neg : conicalAuxJ ξ₀ σ ((ξ₀ + σ) / 2) < 0 :=
      conicalAuxJ_neg_of_lt_neg hσ.le hlt_neg hmid
    have hk_minus_neg : k_minus < 0 := neg_of_mul_pos_left hJ_mid hJ_neg.le
    have hfac1 : (ξ₀ + σ) / (2 * σ) < 0 := div_neg_of_neg_of_pos hadd_neg (by positivity)
    have hfac2 : k_plus / k_minus < 0 := div_neg_of_pos_of_neg hk_plus hk_minus_neg
    have hlhs_pos : 0 < ((ξ₀ + σ) / (2 * σ)) * (k_plus / k_minus) :=
      mul_pos_of_neg_of_neg hfac1 hfac2
    linarith
  · -- Case 1 (`ξ₀ ≥ 0`) and Case 2a (`-σ < ξ₀ < 0`): `|ξ₀| < σ`
    have habs : |ξ₀| < σ := abs_lt.2 ⟨by linarith, hlt⟩
    have hJ_pos : 0 < conicalAuxJ ξ₀ σ ((ξ₀ + σ) / 2) :=
      conicalAuxJ_pos_of_abs_lt habs hmid
    have hk_minus_pos : 0 < k_minus := pos_of_mul_pos_left hJ_mid hJ_pos.le
    have hfac1 : 0 < (ξ₀ + σ) / (2 * σ) := div_pos hadd_pos (by positivity)
    have hfac2 : 0 < k_plus / k_minus := div_pos hk_plus hk_minus_pos
    have hlhs_pos : 0 < ((ξ₀ + σ) / (2 * σ)) * (k_plus / k_minus) :=
      mul_pos hfac1 hfac2
    linarith

/-- **Full ODE-derived Theorem 2** (`KMT-HYP2022.tex`,
lines 333–358):
For any cone angle $\xi_0 \in \mathbb{R}$, a weak self-similar Euler solution $(\theta, V, P, U)$
on $(\xi_0, \infty)$ of class $\theta \in W^{1,1}_{\mathrm{loc}}((\xi_0, \infty))$,
$V, P \in BV((\xi_0, \infty)) \cap L^\infty((\xi_0, \infty))$ satisfying $\theta'(\infty) = 0$
cannot have a single-point discontinuity at any $\sigma \in (\xi_0, \infty)$ with $\sigma \neq 0$
separating a differentiable left region $(\xi_0, \sigma)$ from a smooth ODE region
$(\sigma, \infty)$ with $\theta \neq 0$. The Rankine–Hugoniot jump conditions `\eqref{jump}`,
$\theta(\sigma) = 0$, and the profile `\eqref{th-con}` on $(\sigma, \infty)$ are all derived
directly from the weak formulation and ODEs, with no $\xi_0^2 \neq \sigma^2$ restriction. The
condition $\sigma \neq 0$ is sharp when $\xi_0 < 0$ (see `ConicalZeroJumpCounterexample.lean`). -/
theorem theorem_2_no_single_point_discontinuous_conical_solution
    {ξ₀ : ℝ} {θ V P U : ℝ → ℝ}
    (hweak : IsWeakSelfSimilarEulerOn ξ₀ θ V P U)
    (hθinf : Tendsto (deriv θ) atTop (𝓝 0)) :
    ¬ ∃ σ : ℝ, ξ₀ < σ ∧ σ ≠ 0 ∧
        DifferentiableOn ℝ θ (Ioo ξ₀ σ) ∧
        (∀ ξ ∈ Ioi σ, θ ξ ≠ 0 ∧ IsSelfSimilarEulerODEAt θ V P ξ) ∧
        DifferentiableOn ℝ θ (Ioi σ) ∧ DifferentiableOn ℝ V (Ioi σ) ∧
        DifferentiableOn ℝ P (Ioi σ) ∧
        DifferentiableOn ℝ (selfSimilarMomentumFlux θ P) (Ioi σ) ∧
        (Function.rightLim V σ ≠ Function.leftLim V σ ∨
          Function.rightLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) σ ≠
            Function.leftLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) σ) := by
  rintro ⟨σ, hξσ, hσ0, hθL, hR_ode, hθR, hVR, hPR, hMR, hdisc⟩
  have hjump : HasEulerJumpConditionsAt θ V P σ :=
    hasEulerJumpConditionsAt_of_isWeakSelfSimilarEulerOn hweak hξσ
  have hθσ_zero : θ σ = 0 := by
    by_contra hθσ_ne
    have hRlim : Function.rightLim θ σ ≠ 0 := by rwa [hweak.rightLim_theta hξσ]
    obtain ⟨_, hVeq, hdeq⟩ := continuous_at_jump_of_stream_ne_zero hjump hσ0 hRlim
    exact hdisc.elim (fun h ↦ h hVeq) (fun h ↦ h hdeq)
  have hθ_cont_σ : ContinuousAt θ σ :=
    hweak.continuousOn_theta.continuousAt (isOpen_Ioi.mem_nhds hξσ)
  have hθσR : Tendsto θ (𝓝[>] σ) (𝓝 0) := by
    rw [← hθσ_zero]; exact hθ_cont_σ.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨_, k_plus, hk_plus_pos, _, hsqR⟩ := selfSimilarEulerODE_Ioi_of_bc
    hθR hVR hPR hMR (fun ξ hξ ↦ (hR_ode ξ hξ).1) (fun ξ hξ ↦ (hR_ode ξ hξ).2) hθσR hθinf
  have hR_tendsto : Tendsto (deriv (fun s ↦ (θ s) ^ 2 / 2)) (𝓝[>] σ)
      (𝓝 (k_plus * deriv eulerPhi σ)) := by
    have hcont : Continuous (fun ξ ↦ k_plus * deriv eulerPhi ξ) :=
      continuous_const.mul differentiable_deriv_eulerPhi.continuous
    refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    refine Eventually.of_forall fun ξ hξ ↦ ?_
    have hloc : (fun s ↦ (θ s) ^ 2 / 2) =ᶠ[𝓝 ξ] (fun s ↦ k_plus * (eulerPhi s - eulerPhi σ)) :=
      Eventually.mono (isOpen_Ioi.mem_nhds hξ) hsqR
    rw [hloc.deriv_eq,
      ((((differentiable_eulerPhi ξ).hasDerivAt).sub_const (eulerPhi σ)).const_mul k_plus).deriv]
  have hR_lim : Function.rightLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) σ =
      k_plus * deriv eulerPhi σ := rightLim_eq_of_tendsto hR_tendsto
  have hL_pos : 0 < Function.leftLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) σ := by
    rw [← hjump.rightLim_deriv_half_sq_eq_leftLim hσ0, hR_lim]
    exact mul_pos hk_plus_pos (deriv_eulerPhi_pos σ)
  obtain ⟨⟨L, hL_tendsto⟩, _⟩ := hweak.exists_limits_half_sq_deriv σ hξσ
  have hLeq : Function.leftLim (deriv (fun s ↦ (θ s) ^ 2 / 2)) σ = L :=
    leftLim_eq_of_tendsto hL_tendsto
  rw [hLeq] at hL_pos
  have hmem : ∀ᶠ s in 𝓝[<] σ, L / 2 < deriv (fun r ↦ (θ r) ^ 2 / 2) s :=
    hL_tendsto.eventually (Ioi_mem_nhds (half_lt_self hL_pos))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmem
  obtain ⟨ε, hε_pos, hε⟩ := hmem
  let x : ℝ := (max (σ - ε) ξ₀ + σ) / 2
  have hmax_lt : max (σ - ε) ξ₀ < σ := max_lt (by linarith) hξσ
  have hx_lt_σ : x < σ := by dsimp [x]; linarith
  have hx_gt_a : σ - ε < x := by dsimp [x]; linarith [le_max_left (σ - ε) ξ₀]
  have hx_gt_ξ₀ : ξ₀ < x := by dsimp [x]; linarith [le_max_right (σ - ε) ξ₀]
  have hf_cont : ContinuousOn (fun s ↦ (θ s) ^ 2 / 2) (Icc x σ) :=
    ((hweak.continuousOn_theta.mono fun s (hs : s ∈ Icc x σ) ↦ hx_gt_ξ₀.trans_le hs.1).pow
      2).div_const 2
  have hf_diff : DifferentiableOn ℝ (fun s ↦ (θ s) ^ 2 / 2) (Ioo x σ) := fun s hs ↦
    (((hθL s ⟨hx_gt_ξ₀.trans hs.1, hs.2⟩).mono fun r (hr : r ∈ Ioo x σ) ↦
      ⟨hx_gt_ξ₀.trans hr.1, hr.2⟩).pow 2).div_const 2
  obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope (fun s ↦ (θ s) ^ 2 / 2) hx_lt_σ hf_cont hf_diff
  have hc_pos : L / 2 < deriv (fun s ↦ (θ s) ^ 2 / 2) c := by
    refine hε ?_ hc.2
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hc_nonpos : deriv (fun s ↦ (θ s) ^ 2 / 2) c ≤ 0 := by
    rw [hc_eq, hθσ_zero]
    have hnum : (0 : ℝ) ^ 2 / 2 - (θ x) ^ 2 / 2 ≤ 0 := by nlinarith [sq_nonneg (θ x)]
    exact div_nonpos_of_nonpos_of_nonneg hnum (sub_pos.2 hx_lt_σ).le
  linarith

/-! ### 2. Intended-domain $W^{1,1}_{\mathrm{loc}}$ non-vacuity and global $L^1$ failure -/

/-- Every nontrivial continuous conical self-similar Euler solution `\eqref{sol-con}`
($\frac{V_0^2}{2} + E_0 > 0$) is a genuine weak solution of `\eqref{theta-eq}`–`\eqref{p-eq}`
in $W^{1,1}_{\mathrm{loc}}((\xi_0, \infty)) \times (BV \cap L^\infty)^2$. -/
theorem isWeakSelfSimilarEulerOn_continuousConicalStreamPos
    (ξ₀ : ℝ) {E₀ V₀ : ℝ} (hE : 0 < V₀ ^ 2 / 2 + E₀) :
    IsWeakSelfSimilarEulerOn ξ₀ (continuousConicalStreamPos ξ₀ E₀ V₀) (fun _ ↦ V₀)
      (continuousConicalPressure ξ₀ E₀ V₀)
      (radialProfileOfStream (continuousConicalStreamPos ξ₀ E₀ V₀)) := by
  have hk_pos : 0 < conicalConstK0 ξ₀ E₀ V₀ := conicalConstK0_pos hE
  have hk_rel : conicalConstK0 ξ₀ E₀ V₀ * (1 - 2 * eulerPhi ξ₀) = V₀ ^ 2 / 2 + E₀ := by
    have h1 : 1 - 2 * eulerPhi ξ₀ ≠ 0 := (one_sub_two_mul_eulerPhi_pos ξ₀).ne'
    rw [conicalConstK0_apply]
    field_simp [h1]
  have hθ_eq : continuousConicalStreamPos ξ₀ E₀ V₀ =
      fun ξ ↦ Real.sqrt (2 * conicalConstK0 ξ₀ E₀ V₀ * (eulerPhi ξ - eulerPhi ξ₀)) :=
    funext (continuousConicalStreamPos_apply ξ₀ E₀ V₀)
  have hP_eq : continuousConicalPressure ξ₀ E₀ V₀ =
      fun ξ ↦ E₀ - 2 * conicalConstK0 ξ₀ E₀ V₀ * (eulerPhi ξ - eulerPhi ξ₀) +
        ξ * conicalConstK0 ξ₀ E₀ V₀ * deriv eulerPhi ξ :=
    funext (continuousConicalPressure_apply ξ₀ E₀ V₀)
  rw [hθ_eq, hP_eq]
  exact isWeakSelfSimilarEulerOn_eulerPhi_shift ξ₀ E₀ V₀ (conicalConstK0 ξ₀ E₀ V₀) hk_pos hk_rel

/-- No nontrivial continuous conical self-similar Euler solution `\eqref{sol-con}`
($\frac{V_0^2}{2} + E_0 > 0$) belongs to global $L^1((\xi_0, \infty))$, demonstrating why the
natural weak solution space is $W^{1,1}_{\mathrm{loc}}((\xi_0, \infty))$ rather than literal
global $W^{1,1}((\xi_0, \infty))$. -/
theorem not_integrableOn_continuousConicalStreamPos
    (ξ₀ : ℝ) {E₀ V₀ : ℝ} (hE : 0 < V₀ ^ 2 / 2 + E₀) :
    ¬ IntegrableOn (continuousConicalStreamPos ξ₀ E₀ V₀) (Ioi ξ₀) volume := by
  have hθ_eq : continuousConicalStreamPos ξ₀ E₀ V₀ =
      fun ξ ↦ Real.sqrt (2 * conicalConstK0 ξ₀ E₀ V₀ * (eulerPhi ξ - eulerPhi ξ₀)) :=
    funext (continuousConicalStreamPos_apply ξ₀ E₀ V₀)
  rw [hθ_eq]
  exact not_integrableOn_sqrt_eulerPhi_shift ξ₀ (conicalConstK0 ξ₀ E₀ V₀) (conicalConstK0_pos hE)

/-- **Intended-domain non-vacuity witness** (Fig. 1 parameters $V_0 = 1, E_0 = 1$):
For any cone angle $\xi_0 \in \mathbb{R}$, the continuous conical solution
$(\theta, V, P) = (\text{continuousConicalStreamPos }\xi_0\,1\,1, 1,
\text{continuousConicalPressure }\xi_0\,1\,1)$ is a genuine weak solution in
$W^{1,1}_{\mathrm{loc}}((\xi_0, \infty)) \times (BV \cap L^\infty)^2$ satisfying the stationary
self-similar Euler ODE system `\eqref{theta-eq}`–`\eqref{p-eq}` on $(\xi_0, \infty)$, the conical
boundary conditions $\theta(\xi_0) = 0$, $P(\xi_0) = 1 + \frac{3}{2}\frac{\xi_0}{\sqrt{1+\xi_0^2}}$,
and $\theta'(\infty) = 0$ of Theorem 2, strict positivity $\theta(\xi) > 0$ on $(\xi_0, \infty)$,
and the Rankine–Hugoniot jump conditions `\eqref{jump}` at every interior point $\sigma > \xi_0$. -/
theorem exists_nontrivial_continuous_conical_euler_solution (ξ₀ : ℝ) :
    ∃ (θ V P : ℝ → ℝ),
      IsWeakSelfSimilarEulerOn ξ₀ θ V P (radialProfileOfStream θ) ∧
      θ ξ₀ = 0 ∧
      V ξ₀ = 1 ∧
      P ξ₀ = conicalBoundaryPressure ξ₀ 1 1 ∧
      Tendsto (deriv θ) atTop (𝓝 0) ∧
      (∀ ξ ∈ Ioi ξ₀, 0 < θ ξ) ∧
      (∀ ξ ∈ Ioi ξ₀, IsSelfSimilarEulerODEAt θ V P ξ) ∧
      (∀ σ ∈ Ioi ξ₀, HasEulerJumpConditionsAt θ V P σ) := by
  have hE : (0 : ℝ) < (1 : ℝ) ^ 2 / 2 + 1 := by norm_num
  have hweak := isWeakSelfSimilarEulerOn_continuousConicalStreamPos ξ₀ hE
  refine ⟨continuousConicalStreamPos ξ₀ 1 1, fun _ ↦ 1,
    continuousConicalPressure ξ₀ 1 1, hweak,
    continuousConicalStreamPos_self ξ₀ 1 1, rfl,
    continuousConicalPressure_self ξ₀ 1 1, ?_, ?_, ?_, ?_⟩
  · have hθ_eq : continuousConicalStreamPos ξ₀ 1 1 =
        fun ξ ↦ Real.sqrt (2 * conicalConstK0 ξ₀ 1 1 * (eulerPhi ξ - eulerPhi ξ₀)) :=
      funext (continuousConicalStreamPos_apply ξ₀ 1 1)
    rw [hθ_eq]
    exact tendsto_deriv_sqrt_eulerPhi_shift_atTop ξ₀ (conicalConstK0 ξ₀ 1 1) (conicalConstK0_pos hE)
  · intro ξ hξ
    rw [continuousConicalStreamPos_apply]
    refine Real.sqrt_pos.2 ?_
    have hk : 0 < conicalConstK0 ξ₀ 1 1 := conicalConstK0_pos hE
    have hphi : 0 < eulerPhi ξ - eulerPhi ξ₀ := sub_pos.2 (strictMono_eulerPhi hξ)
    positivity
  · intro ξ hξ
    exact isSelfSimilarEulerODEAt_continuousConicalStreamPos hE hξ
  · intro σ hσ
    exact hasEulerJumpConditionsAt_of_isWeakSelfSimilarEulerOn hweak hσ

end Papers.arxiv_2301_11090
end
