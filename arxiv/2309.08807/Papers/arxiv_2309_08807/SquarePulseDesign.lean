module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Luiz P. de Lima, Andrew K. Harter,
   Michael J. Martin, Anatoly Zlotnik, "Optimal Ensemble Control of Matter-Wave Splitting in
   Bose-Einstein Condensates", arXiv:2309.08807, https://arxiv.org/abs/2309.08807. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Andre Luiz P. de Lima, Andrew K. Harter,
Michael J. Martin, and Anatoly Zlotnik, "Optimal Ensemble Control of Matter-Wave Splitting in
Bose-Einstein Condensates", arXiv:2309.08807 (v1), https://arxiv.org/abs/2309.08807.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See Papers/arxiv_2309_08807/README.md.
-/

public import Papers.arxiv_2309_08807.RamanNathEnsemble

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Double Square-Pulse Matter-Wave Splitting Design

This module formalizes Section III of Andre Luiz P. de Lima, Andrew K.
Harter, Michael J. Martin, and Anatoly Zlotnik, *"Optimal Ensemble Control of Matter-Wave Splitting
in Bose-Einstein Condensates"*, `arXiv:2309.08807v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_08807.SquarePulseParams`,
  `Papers.arxiv_2309_08807.SquarePulseParams.totalTime`,
  `Papers.arxiv_2309_08807.SquarePulseParams.ValidDurations`,
  `Papers.arxiv_2309_08807.squarePulseEnvelope`, `Papers.arxiv_2309_08807.squarePulseBox`:
  five-parameter double square-pulse sequence, total duration
  $\tau_{ps} = \tau_1 + \tau_2 + \tau_3$, piecewise-constant envelope, and compact parameter boxes.
- `Papers.arxiv_2309_08807.becPropagator`, `Papers.arxiv_2309_08807.squarePulseEvolution`,
  `Papers.arxiv_2309_08807.squarePulseTrajectory`,
  `Papers.arxiv_2309_08807.squarePulseTerminalFromRest`,
  `Papers.arxiv_2309_08807.eq_squarePulseEvolution_of_piecewise_becComplexODE`,
  `Papers.arxiv_2309_08807.squarePulseEvolution_eq_unique_ode_terminal`: single-stage propagator,
  three-stage evolution, piecewise-smooth trajectory, and ODE existence and uniqueness.
- `Papers.arxiv_2309_08807.stateModulusVec`, `Papers.arxiv_2309_08807.IsTargetMomentumState`,
  `Papers.arxiv_2309_08807.modulusStateError`,
  `Papers.arxiv_2309_08807.nominalSquarePulseCost`,
  `Papers.arxiv_2309_08807.uniformEnsembleSample`,
  `Papers.arxiv_2309_08807.sampledSquarePulseCost`,
  `Papers.arxiv_2309_08807.exists_isMinOn_nominalSquarePulseCost`,
  `Papers.arxiv_2309_08807.exists_isMinOn_sampledSquarePulseCost`: target momentum manifold,
  modulus error $\lVert |C_f^+| - |C^+| \rVert_2$, single/sampled costs, and compact-domain
  minimizer existence.

## Source correspondence

Corresponds to Section III of `arXiv:2309.08807v1`:
- Single-system double square-pulse design (`\label{sec:singlesq}`, `\eqref{eq:time_evolution}`,
  `\eqref{eq:Square_Design_one}`): `SquarePulseParams`, `squarePulseEnvelope`, `becPropagator`,
  `squarePulseEvolution`, `squarePulseTrajectory`, `nominalSquarePulseCost`.
- Multi-system sampled design (`\label{sec:multisq}`, `\eqref{eq:Square_Design_multi}`):
  `uniformEnsembleSample`, `sampledSquarePulseCost`, `exists_isMinOn_sampledSquarePulseCost`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_08807

noncomputable section
/-! ### 1. Five-parameter double square-pulse sequence, propagators, and piecewise ODE dynamics -/

/-- Parameter vector $(\Omega_1, \Omega_2, \tau_1, \tau_2, \tau_3) \in \mathbb{R}^5$ specifying a
two-pulse optical sequence with amplitudes $\Omega_1, \Omega_2$, pulse durations $\tau_1, \tau_3$,
and inter-pulse free-evolution duration $\tau_2$. -/
@[ext] structure SquarePulseParams where
  /-- Amplitude $\Omega_1$ of the first optical square pulse on $[0, \tau_1)$. -/
  Ω₁ : ℝ
  /-- Amplitude $\Omega_2$ of the second optical square pulse on $[\tau_1 + \tau_2, \tau_{ps})$. -/
  Ω₂ : ℝ
  /-- Duration $\tau_1$ of the first optical square pulse. -/
  τ₁ : ℝ
  /-- Free-evolution duration $\tau_2$ between the two optical square pulses. -/
  τ₂ : ℝ
  /-- Duration $\tau_3$ of the second optical square pulse. -/
  τ₃ : ℝ

/-- Coordinate equivalence between `SquarePulseParams` and $\mathbb{R}^5$. -/
def SquarePulseParams.toProdEquiv : SquarePulseParams ≃ ℝ × ℝ × ℝ × ℝ × ℝ where
  toFun p := (p.Ω₁, p.Ω₂, p.τ₁, p.τ₂, p.τ₃)
  invFun q := ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp, grind =] theorem SquarePulseParams.toProdEquiv_apply (p : SquarePulseParams) :
    p.toProdEquiv = (p.Ω₁, p.Ω₂, p.τ₁, p.τ₂, p.τ₃) := rfl
@[simp, grind =] theorem SquarePulseParams.toProdEquiv_symm_apply (q : ℝ × ℝ × ℝ × ℝ × ℝ) :
    SquarePulseParams.toProdEquiv.symm q = ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2⟩ := rfl

/-- Product topology on `SquarePulseParams` induced by `SquarePulseParams.toProdEquiv`. -/
instance instTopologicalSpaceSquarePulseParams : TopologicalSpace SquarePulseParams :=
  TopologicalSpace.induced SquarePulseParams.toProdEquiv inferInstance

/-- Homeomorphism between `SquarePulseParams` and $\mathbb{R}^5$ under the product topology. -/
def SquarePulseParams.toProdHomeomorph : SquarePulseParams ≃ₜ ℝ × ℝ × ℝ × ℝ × ℝ where
  toEquiv := SquarePulseParams.toProdEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id
@[fun_prop] theorem SquarePulseParams.continuous_Ω₁ : Continuous SquarePulseParams.Ω₁ :=
  SquarePulseParams.toProdHomeomorph.continuous.fst
@[fun_prop] theorem SquarePulseParams.continuous_Ω₂ : Continuous SquarePulseParams.Ω₂ :=
  SquarePulseParams.toProdHomeomorph.continuous.snd.fst
@[fun_prop] theorem SquarePulseParams.continuous_τ₁ : Continuous SquarePulseParams.τ₁ :=
  SquarePulseParams.toProdHomeomorph.continuous.snd.snd.fst
@[fun_prop] theorem SquarePulseParams.continuous_τ₂ : Continuous SquarePulseParams.τ₂ :=
  SquarePulseParams.toProdHomeomorph.continuous.snd.snd.snd.fst
@[fun_prop] theorem SquarePulseParams.continuous_τ₃ : Continuous SquarePulseParams.τ₃ :=
  SquarePulseParams.toProdHomeomorph.continuous.snd.snd.snd.snd

/-- Total pulse-sequence horizon $\tau_{ps} = \tau_1 + \tau_2 + \tau_3$. -/
def SquarePulseParams.totalTime (p : SquarePulseParams) : ℝ := p.τ₁ + p.τ₂ + p.τ₃
@[simp, grind =] theorem SquarePulseParams.totalTime_def (p : SquarePulseParams) :
    p.totalTime = p.τ₁ + p.τ₂ + p.τ₃ := rfl

/-- Nonnegativity condition $\tau_1 \ge 0$, $\tau_2 \ge 0$, $\tau_3 \ge 0$ on stage durations. -/
def SquarePulseParams.ValidDurations (p : SquarePulseParams) : Prop :=
  0 ≤ p.τ₁ ∧ 0 ≤ p.τ₂ ∧ 0 ≤ p.τ₃
theorem SquarePulseParams.validDurations_def (p : SquarePulseParams) :
    p.ValidDurations = (0 ≤ p.τ₁ ∧ 0 ≤ p.τ₂ ∧ 0 ≤ p.τ₃) := rfl
@[simp, grind =] theorem SquarePulseParams.validDurations_iff {p : SquarePulseParams} :
    p.ValidDurations ↔ 0 ≤ p.τ₁ ∧ 0 ≤ p.τ₂ ∧ 0 ≤ p.τ₃ := Iff.rfl

/-- Under `p.ValidDurations`, the total pulse-sequence duration `p.totalTime` is nonnegative. -/
theorem SquarePulseParams.totalTime_nonneg {p : SquarePulseParams} (hp : p.ValidDurations) :
    0 ≤ p.totalTime := by rcases hp with ⟨h1, h2, h3⟩; rw [totalTime_def]; linarith

/-- Piecewise-constant optical envelope $\Omega(t)$: $\Omega_1$ on $(-\infty, \tau_1)$, $0$ on
$[\tau_1, \tau_1 + \tau_2)$, and $\Omega_2$ on $[\tau_1 + \tau_2, \infty)$. -/
def squarePulseEnvelope (p : SquarePulseParams) (t : ℝ) : ℝ :=
  if t < p.τ₁ then p.Ω₁ else if t < p.τ₁ + p.τ₂ then 0 else p.Ω₂
theorem squarePulseEnvelope_def (p : SquarePulseParams) (t : ℝ) :
    squarePulseEnvelope p t =
      if t < p.τ₁ then p.Ω₁ else if t < p.τ₁ + p.τ₂ then 0 else p.Ω₂ := rfl

/-- On $t < \tau_1$, `squarePulseEnvelope p t` equals $\Omega_1$. -/
theorem squarePulseEnvelope_stage1 {p : SquarePulseParams} {t : ℝ} (ht : t < p.τ₁) :
    squarePulseEnvelope p t = p.Ω₁ := by simp [squarePulseEnvelope_def, ht]

/-- On $\tau_1 \le t < \tau_1 + \tau_2$, `squarePulseEnvelope p t` vanishes. -/
theorem squarePulseEnvelope_stage2 {p : SquarePulseParams} {t : ℝ}
    (ht₁ : p.τ₁ ≤ t) (ht₂ : t < p.τ₁ + p.τ₂) :
    squarePulseEnvelope p t = 0 := by simp [squarePulseEnvelope_def, not_lt.mpr ht₁, ht₂]

/-- For $\tau_2 \ge 0$ and $\tau_1 + \tau_2 \le t$, `squarePulseEnvelope p t` equals $\Omega_2$. -/
theorem squarePulseEnvelope_stage3 {p : SquarePulseParams} (hτ₂ : 0 ≤ p.τ₂) {t : ℝ}
    (ht : p.τ₁ + p.τ₂ ≤ t) : squarePulseEnvelope p t = p.Ω₂ := by
  simp [squarePulseEnvelope_def, show ¬ t < p.τ₁ by linarith, not_lt.mpr ht]

/-- Single-stage BEC propagator $\exp(\tau \, L(\omega_r, \varepsilon, \Omega))$. -/
def becPropagator (Nplus : ℕ) (ωr ε Ω τ : ℝ) :
    EuclideanSpace ℂ (Fin (Nplus + 1)) →L[ℝ] EuclideanSpace ℂ (Fin (Nplus + 1)) :=
  NormedSpace.exp (τ • becComplexCLM Nplus ωr ε Ω)
theorem becPropagator_def (Nplus : ℕ) (ωr ε Ω τ : ℝ) :
    becPropagator Nplus ωr ε Ω τ = NormedSpace.exp (τ • becComplexCLM Nplus ωr ε Ω) := rfl
@[simp] theorem becPropagator_zero_time (Nplus : ℕ) (ωr ε Ω : ℝ) :
    becPropagator Nplus ωr ε Ω 0 =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin (Nplus + 1))) := by
  rw [becPropagator_def, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_def]

/-- `becPropagator` for duration $\tau$ agrees with `becConstControlTrajectory` at $\tau$. -/
theorem becPropagator_apply_eq_becConstControlTrajectory (Nplus : ℕ) (ωr ε Ω τ : ℝ)
    (ψ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    becPropagator Nplus ωr ε Ω τ ψ = becConstControlTrajectory Nplus ωr ε Ω ψ τ := by
  rw [becPropagator_def, becConstControlTrajectory_def]

/-- `becPropagator` preserves the Euclidean $L^2$ norm. -/
@[simp] theorem norm_becPropagator_apply (Nplus : ℕ) (ωr ε Ω τ : ℝ)
    (ψ : EuclideanSpace ℂ (Fin (Nplus + 1))) : ‖becPropagator Nplus ωr ε Ω τ ψ‖ = ‖ψ‖ := by
  rw [becPropagator_apply_eq_becConstControlTrajectory, norm_becConstControlTrajectory]

/-- One-parameter group law for `becPropagator`: evolving under constant control $\Omega$ for time
$\tau_1 + \tau_2$ equals composing the propagators for durations $\tau_1$ and $\tau_2$. -/
theorem becPropagator_add_time (Nplus : ℕ) (ωr ε Ω τ₁ τ₂ : ℝ) :
    becPropagator Nplus ωr ε Ω (τ₁ + τ₂) =
      (becPropagator Nplus ωr ε Ω τ₁).comp (becPropagator Nplus ωr ε Ω τ₂) := by
  let A := EuclideanSpace ℂ (Fin (Nplus + 1)) →L[ℝ] EuclideanSpace ℂ (Fin (Nplus + 1))
  let L : A := becComplexCLM Nplus ωr ε Ω
  have hcomm : Commute (τ₁ • L) (τ₂ • L) := ((Commute.refl L).smul_left τ₁).smul_right τ₂
  have hball : ∀ X : A, X ∈ Metric.eball (0 : A) (NormedSpace.expSeries ℝ A).radius :=
    fun X ↦ (NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top X 0
  rw [becPropagator_def, becPropagator_def, becPropagator_def, add_smul,
    NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm (hball _) (hball _),
    ContinuousLinearMap.mul_def]

private lemma becComplexCLM_decomp (Nplus : ℕ) (ωr ε Ω : ℝ) :
    becComplexCLM Nplus ωr ε Ω = becComplexCLM Nplus ωr 1 0 +
      (ε * Ω) • (becComplexCLM Nplus ωr 1 1 - becComplexCLM Nplus ωr 1 0) := by
  ext ψ i; simp only [add_apply, smul_apply, sub_apply, becComplexCLM_apply, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, Complex.real_smul]
  rw [becComplexRHS_apply, becComplexRHS_apply, becComplexRHS_apply, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [becMatrix_apply, becMatrix_apply, becMatrix_apply]; push_cast; ring

/-- Joint continuity of `becPropagator` in $(\varepsilon, \Omega, \tau, \psi)$. -/
theorem continuous_becPropagator_joint {X : Type*} [TopologicalSpace X] {Nplus : ℕ} {ωr : ℝ}
    {ε Ω τ : X → ℝ} {ψ : X → EuclideanSpace ℂ (Fin (Nplus + 1))}
    (hε : Continuous ε) (hΩ : Continuous Ω) (hτ : Continuous τ) (hψ : Continuous ψ) :
    Continuous fun x ↦ becPropagator Nplus ωr (ε x) (Ω x) (τ x) (ψ x) := by
  let A := EuclideanSpace ℂ (Fin (Nplus + 1)) →L[ℝ] EuclideanSpace ℂ (Fin (Nplus + 1))
  have hexp : Continuous (NormedSpace.exp : A → A) := continuousOn_univ.mp <|
    AnalyticOnNhd.continuousOn fun T _ ↦ NormedSpace.analyticAt_exp_of_mem_ball T
      ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)
  have hgen : Continuous fun x ↦ τ x • becComplexCLM Nplus ωr (ε x) (Ω x) := by
    rw [show (fun x ↦ τ x • becComplexCLM Nplus ωr (ε x) (Ω x)) =
      fun x ↦ τ x • (becComplexCLM Nplus ωr 1 0 +
        (ε x * Ω x) • (becComplexCLM Nplus ωr 1 1 - becComplexCLM Nplus ωr 1 0)) from
      funext fun x ↦ by rw [becComplexCLM_decomp]]
    exact hτ.smul (continuous_const.add ((hε.mul hΩ).smul continuous_const))
  exact (hexp.comp hgen).clm_apply hψ

/-- Continuity of `becPropagator Nplus ωr ε Ω τ ψ` in $\varepsilon \in \mathbb{R}$. -/
theorem continuous_becPropagator_eps (Nplus : ℕ) (ωr Ω τ : ℝ)
    (ψ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    Continuous fun ε : ℝ ↦ becPropagator Nplus ωr ε Ω τ ψ :=
  continuous_becPropagator_joint continuous_id continuous_const continuous_const continuous_const

/-- Three-stage terminal state operator at $\tau_{ps} = \tau_1 + \tau_2 + \tau_3$. -/
def squarePulseEvolution (Nplus : ℕ) (ωr : ℝ) (p : SquarePulseParams) (ε : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin (Nplus + 1))) : EuclideanSpace ℂ (Fin (Nplus + 1)) :=
  becPropagator Nplus ωr ε p.Ω₂ p.τ₃
    (becPropagator Nplus ωr ε 0 p.τ₂ (becPropagator Nplus ωr ε p.Ω₁ p.τ₁ ψ₀))
theorem squarePulseEvolution_def (Nplus : ℕ) (ωr : ℝ) (p : SquarePulseParams) (ε : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    squarePulseEvolution Nplus ωr p ε ψ₀ = becPropagator Nplus ωr ε p.Ω₂ p.τ₃
      (becPropagator Nplus ωr ε 0 p.τ₂ (becPropagator Nplus ωr ε p.Ω₁ p.τ₁ ψ₀)) := rfl
@[simp] theorem norm_squarePulseEvolution (Nplus : ℕ) (ωr : ℝ) (p : SquarePulseParams) (ε : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    ‖squarePulseEvolution Nplus ωr p ε ψ₀‖ = ‖ψ₀‖ := by simp [squarePulseEvolution_def]

/-- Piecewise-smooth trajectory across $(-\infty, \tau_1]$, $[\tau_1, \tau_1 + \tau_2]$, and
$[\tau_1 + \tau_2, \infty)$ of a double square-pulse sequence. -/
def squarePulseTrajectory (Nplus : ℕ) (ωr : ℝ) (p : SquarePulseParams) (ε : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin (Nplus + 1))) (t : ℝ) : EuclideanSpace ℂ (Fin (Nplus + 1)) :=
  if t ≤ p.τ₁ then becPropagator Nplus ωr ε p.Ω₁ t ψ₀
  else if t ≤ p.τ₁ + p.τ₂ then
    becPropagator Nplus ωr ε 0 (t - p.τ₁) (becPropagator Nplus ωr ε p.Ω₁ p.τ₁ ψ₀)
  else becPropagator Nplus ωr ε p.Ω₂ (t - (p.τ₁ + p.τ₂))
    (becPropagator Nplus ωr ε 0 p.τ₂ (becPropagator Nplus ωr ε p.Ω₁ p.τ₁ ψ₀))
theorem squarePulseTrajectory_def (Nplus : ℕ) (ωr : ℝ) (p : SquarePulseParams) (ε : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin (Nplus + 1))) (t : ℝ) :
    squarePulseTrajectory Nplus ωr p ε ψ₀ t =
      if t ≤ p.τ₁ then becPropagator Nplus ωr ε p.Ω₁ t ψ₀
      else if t ≤ p.τ₁ + p.τ₂ then
        becPropagator Nplus ωr ε 0 (t - p.τ₁) (becPropagator Nplus ωr ε p.Ω₁ p.τ₁ ψ₀)
      else becPropagator Nplus ωr ε p.Ω₂ (t - (p.τ₁ + p.τ₂))
        (becPropagator Nplus ωr ε 0 p.τ₂ (becPropagator Nplus ωr ε p.Ω₁ p.τ₁ ψ₀)) := rfl

private lemma squarePulseTrajectory_stage1_eq (Nplus : ℕ) (ωr : ℝ) (p : SquarePulseParams) (ε : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin (Nplus + 1))) {t : ℝ} (ht : t ≤ p.τ₁) :
    squarePulseTrajectory Nplus ωr p ε ψ₀ t = becPropagator Nplus ωr ε p.Ω₁ t ψ₀ := by
  simp [squarePulseTrajectory_def, ht]

private lemma squarePulseTrajectory_stage2_eq (Nplus : ℕ) (ωr : ℝ) (p : SquarePulseParams) (ε : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin (Nplus + 1))) {t : ℝ} (ht₁ : p.τ₁ ≤ t) (ht₂ : t ≤ p.τ₁ + p.τ₂) :
    squarePulseTrajectory Nplus ωr p ε ψ₀ t =
      becPropagator Nplus ωr ε 0 (t - p.τ₁) (becPropagator Nplus ωr ε p.Ω₁ p.τ₁ ψ₀) := by
  rcases ht₁.eq_or_lt with rfl | hlt <;> simp [squarePulseTrajectory_def, *]

private lemma squarePulseTrajectory_stage3_eq (Nplus : ℕ) (ωr : ℝ) {p : SquarePulseParams}
    (hτ₂ : 0 ≤ p.τ₂) (ε : ℝ) (ψ₀ : EuclideanSpace ℂ (Fin (Nplus + 1))) {t : ℝ}
    (ht : p.τ₁ + p.τ₂ ≤ t) :
    squarePulseTrajectory Nplus ωr p ε ψ₀ t = becPropagator Nplus ωr ε p.Ω₂ (t - (p.τ₁ + p.τ₂))
      (becPropagator Nplus ωr ε 0 p.τ₂ (becPropagator Nplus ωr ε p.Ω₁ p.τ₁ ψ₀)) := by
  rcases ht.eq_or_lt with rfl | hlt
  · rcases hτ₂.eq_or_lt with hτ₂0 | hτ₂pos
    · rw [← hτ₂0]; simp [squarePulseTrajectory_def]
    · simp [squarePulseTrajectory_def, show ¬ p.τ₁ + p.τ₂ ≤ p.τ₁ by linarith]
  · simp [squarePulseTrajectory_def, show ¬ t ≤ p.τ₁ by linarith, not_le.mpr hlt]

/-- Under `p.ValidDurations`, `squarePulseTrajectory` starts at $\psi_0$ at $t = 0$. -/
theorem squarePulseTrajectory_zero (Nplus : ℕ) (ωr : ℝ) {p : SquarePulseParams}
    (hp : p.ValidDurations) (ε : ℝ) (ψ₀ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    squarePulseTrajectory Nplus ωr p ε ψ₀ 0 = ψ₀ := by
  rw [squarePulseTrajectory_stage1_eq Nplus ωr p ε ψ₀ hp.1]; simp

/-- Under `p.ValidDurations`, `squarePulseTrajectory` at `p.totalTime` equals
`squarePulseEvolution`. -/
theorem squarePulseTrajectory_totalTime (Nplus : ℕ) (ωr : ℝ) {p : SquarePulseParams}
    (hp : p.ValidDurations) (ε : ℝ) (ψ₀ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    squarePulseTrajectory Nplus ωr p ε ψ₀ p.totalTime = squarePulseEvolution Nplus ωr p ε ψ₀ := by
  rw [squarePulseTrajectory_stage3_eq Nplus ωr hp.2.1 ε ψ₀
    (by rw [SquarePulseParams.totalTime_def]; linarith [hp.2.2]),
    SquarePulseParams.totalTime_def, add_sub_cancel_left, squarePulseEvolution_def]

/-- `squarePulseTrajectory` preserves the Euclidean $L^2$ norm $\lVert \psi_0 \rVert$. -/
@[simp] theorem norm_squarePulseTrajectory (Nplus : ℕ) (ωr : ℝ) (p : SquarePulseParams) (ε : ℝ)
    (ψ₀ : EuclideanSpace ℂ (Fin (Nplus + 1))) (t : ℝ) :
    ‖squarePulseTrajectory Nplus ωr p ε ψ₀ t‖ = ‖ψ₀‖ := by
  rw [squarePulseTrajectory_def]; split_ifs <;> simp

/-- When $\tau_2 \ge 0$, `squarePulseTrajectory` is continuous on all of $\mathbb{R}$. -/
theorem continuous_squarePulseTrajectory (Nplus : ℕ) (ωr : ℝ) {p : SquarePulseParams}
    (hτ₂ : 0 ≤ p.τ₂) (ε : ℝ) (ψ₀ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    Continuous (squarePulseTrajectory Nplus ωr p ε ψ₀) := by
  let ψ₁ := becPropagator Nplus ωr ε p.Ω₁ p.τ₁ ψ₀
  let ψ₂ := becPropagator Nplus ωr ε 0 p.τ₂ ψ₁
  have hc1 := continuous_becPropagator_joint (Nplus := Nplus) (ωr := ωr)
    (ε := fun _ : ℝ ↦ ε) (Ω := fun _ ↦ p.Ω₁) continuous_const continuous_const continuous_id
    (ψ := fun _ ↦ ψ₀) continuous_const
  have hc2 := continuous_becPropagator_joint (Nplus := Nplus) (ωr := ωr)
    (ε := fun _ : ℝ ↦ ε) (Ω := fun _ ↦ 0) continuous_const continuous_const
    (continuous_id.sub (continuous_const (y := p.τ₁))) (ψ := fun _ ↦ ψ₁) continuous_const
  have hc3 := continuous_becPropagator_joint (Nplus := Nplus) (ωr := ωr)
    (ε := fun _ : ℝ ↦ ε) (Ω := fun _ ↦ p.Ω₂) continuous_const continuous_const
    (continuous_id.sub (continuous_const (y := p.τ₁ + p.τ₂))) (ψ := fun _ ↦ ψ₂) continuous_const
  have hc23 := Continuous.if_le hc2 hc3 continuous_id continuous_const
    (fun t (ht : t = p.τ₁ + p.τ₂) ↦ by subst ht; simp [ψ₂])
  refine Continuous.if_le hc1 hc23 continuous_id continuous_const fun t (ht : t = p.τ₁) ↦ ?_
  subst ht; simp [show p.τ₁ ≤ p.τ₁ + p.τ₂ by linarith]

/-- Under `p.ValidDurations`, `squarePulseTrajectory` is continuous on $[0, \tau_{ps}]$. -/
theorem continuousOn_squarePulseTrajectory (Nplus : ℕ) (ωr : ℝ) {p : SquarePulseParams}
    (hp : p.ValidDurations) (ε : ℝ) (ψ₀ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    ContinuousOn (squarePulseTrajectory Nplus ωr p ε ψ₀) (Set.Icc 0 p.totalTime) :=
  (continuous_squarePulseTrajectory Nplus ωr hp.2.1 ε ψ₀).continuousOn

private lemma hasDerivAt_becPropagator_sub (Nplus : ℕ) (ωr ε Ω a : ℝ)
    (φ : EuclideanSpace ℂ (Fin (Nplus + 1))) (t : ℝ) :
    HasDerivAt (fun s ↦ becPropagator Nplus ωr ε Ω (s - a) φ)
      (becComplexRHS Nplus ωr ε Ω (becPropagator Nplus ωr ε Ω (t - a) φ)) t := by
  simp_rw [becPropagator_apply_eq_becConstControlTrajectory]
  simpa [Function.comp_def] using
    (hasDerivAt_becConstControlTrajectory Nplus ωr ε Ω φ (t - a)).scomp t
      ((hasDerivAt_id' t).sub_const a)

/-- One-sided derivative of `squarePulseTrajectory` on $[0, \tau_1]$. -/
theorem hasDerivWithinAt_squarePulseTrajectory_stage1 (Nplus : ℕ) (ωr : ℝ) (p : SquarePulseParams)
    (ε : ℝ) (ψ₀ : EuclideanSpace ℂ (Fin (Nplus + 1))) {t : ℝ} (ht : t ∈ Set.Icc 0 p.τ₁) :
    HasDerivWithinAt (squarePulseTrajectory Nplus ωr p ε ψ₀)
      (becComplexRHS Nplus ωr ε p.Ω₁ (squarePulseTrajectory Nplus ωr p ε ψ₀ t))
      (Set.Icc 0 p.τ₁) t := by
  have hbase := (hasDerivAt_becPropagator_sub Nplus ωr ε p.Ω₁ 0 ψ₀ t).hasDerivWithinAt
    (s := Set.Icc 0 p.τ₁)
  simp only [sub_zero] at hbase; rw [squarePulseTrajectory_stage1_eq Nplus ωr p ε ψ₀ ht.2]
  exact hbase.congr (fun s hs ↦ squarePulseTrajectory_stage1_eq Nplus ωr p ε ψ₀ hs.2)
    (squarePulseTrajectory_stage1_eq Nplus ωr p ε ψ₀ ht.2)

/-- One-sided derivative of `squarePulseTrajectory` on $[\tau_1, \tau_1 + \tau_2]$. -/
theorem hasDerivWithinAt_squarePulseTrajectory_stage2 (Nplus : ℕ) (ωr : ℝ) (p : SquarePulseParams)
    (ε : ℝ) (ψ₀ : EuclideanSpace ℂ (Fin (Nplus + 1))) {t : ℝ}
    (ht : t ∈ Set.Icc p.τ₁ (p.τ₁ + p.τ₂)) :
    HasDerivWithinAt (squarePulseTrajectory Nplus ωr p ε ψ₀)
      (becComplexRHS Nplus ωr ε 0 (squarePulseTrajectory Nplus ωr p ε ψ₀ t))
      (Set.Icc p.τ₁ (p.τ₁ + p.τ₂)) t := by
  have hbase := (hasDerivAt_becPropagator_sub Nplus ωr ε 0 p.τ₁
    (becPropagator Nplus ωr ε p.Ω₁ p.τ₁ ψ₀) t).hasDerivWithinAt (s := Set.Icc p.τ₁ (p.τ₁ + p.τ₂))
  rw [squarePulseTrajectory_stage2_eq Nplus ωr p ε ψ₀ ht.1 ht.2]
  exact hbase.congr (fun s hs ↦ squarePulseTrajectory_stage2_eq Nplus ωr p ε ψ₀ hs.1 hs.2)
    (squarePulseTrajectory_stage2_eq Nplus ωr p ε ψ₀ ht.1 ht.2)

/-- Under `p.ValidDurations`, one-sided derivative of `squarePulseTrajectory` on
$[\tau_1 + \tau_2, \tau_{ps}]$. -/
theorem hasDerivWithinAt_squarePulseTrajectory_stage3 (Nplus : ℕ) (ωr : ℝ) {p : SquarePulseParams}
    (hp : p.ValidDurations) (ε : ℝ) (ψ₀ : EuclideanSpace ℂ (Fin (Nplus + 1))) {t : ℝ}
    (ht : t ∈ Set.Icc (p.τ₁ + p.τ₂) p.totalTime) :
    HasDerivWithinAt (squarePulseTrajectory Nplus ωr p ε ψ₀)
      (becComplexRHS Nplus ωr ε p.Ω₂ (squarePulseTrajectory Nplus ωr p ε ψ₀ t))
      (Set.Icc (p.τ₁ + p.τ₂) p.totalTime) t := by
  have hbase := (hasDerivAt_becPropagator_sub Nplus ωr ε p.Ω₂ (p.τ₁ + p.τ₂)
    (becPropagator Nplus ωr ε 0 p.τ₂ (becPropagator Nplus ωr ε p.Ω₁ p.τ₁ ψ₀)) t).hasDerivWithinAt
      (s := Set.Icc (p.τ₁ + p.τ₂) p.totalTime)
  rw [squarePulseTrajectory_stage3_eq Nplus ωr hp.2.1 ε ψ₀ ht.1]
  exact hbase.congr (fun s hs ↦ squarePulseTrajectory_stage3_eq Nplus ωr hp.2.1 ε ψ₀ hs.1)
    (squarePulseTrajectory_stage3_eq Nplus ωr hp.2.1 ε ψ₀ ht.1)

/-- Two-sided BEC ODE derivative of `squarePulseTrajectory` on $(0, \tau_1)$. -/
theorem hasDerivAt_squarePulseTrajectory_stage1 (Nplus : ℕ) (ωr : ℝ) (p : SquarePulseParams)
    (ε : ℝ) (ψ₀ : EuclideanSpace ℂ (Fin (Nplus + 1))) {t : ℝ} (ht : t ∈ Set.Ioo 0 p.τ₁) :
    HasDerivAt (squarePulseTrajectory Nplus ωr p ε ψ₀)
      (becComplexRHS Nplus ωr ε (squarePulseEnvelope p t)
        (squarePulseTrajectory Nplus ωr p ε ψ₀ t)) t := by
  rw [squarePulseEnvelope_stage1 ht.2]
  exact (hasDerivWithinAt_squarePulseTrajectory_stage1 Nplus ωr p ε ψ₀
    (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Two-sided BEC ODE derivative of `squarePulseTrajectory` on $(\tau_1, \tau_1 + \tau_2)$. -/
theorem hasDerivAt_squarePulseTrajectory_stage2 (Nplus : ℕ) (ωr : ℝ) (p : SquarePulseParams)
    (ε : ℝ) (ψ₀ : EuclideanSpace ℂ (Fin (Nplus + 1))) {t : ℝ}
    (ht : t ∈ Set.Ioo p.τ₁ (p.τ₁ + p.τ₂)) :
    HasDerivAt (squarePulseTrajectory Nplus ωr p ε ψ₀)
      (becComplexRHS Nplus ωr ε (squarePulseEnvelope p t)
        (squarePulseTrajectory Nplus ωr p ε ψ₀ t)) t := by
  rw [squarePulseEnvelope_stage2 ht.1.le ht.2]
  exact (hasDerivWithinAt_squarePulseTrajectory_stage2 Nplus ωr p ε ψ₀
    (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Under `p.ValidDurations`, two-sided BEC ODE derivative of `squarePulseTrajectory` on
$(\tau_1 + \tau_2, \tau_{ps})$. -/
theorem hasDerivAt_squarePulseTrajectory_stage3 (Nplus : ℕ) (ωr : ℝ) {p : SquarePulseParams}
    (hp : p.ValidDurations) (ε : ℝ) (ψ₀ : EuclideanSpace ℂ (Fin (Nplus + 1))) {t : ℝ}
    (ht : t ∈ Set.Ioo (p.τ₁ + p.τ₂) p.totalTime) :
    HasDerivAt (squarePulseTrajectory Nplus ωr p ε ψ₀)
      (becComplexRHS Nplus ωr ε (squarePulseEnvelope p t)
        (squarePulseTrajectory Nplus ωr p ε ψ₀ t)) t := by
  rw [squarePulseEnvelope_stage3 hp.2.1 ht.1.le]
  exact (hasDerivWithinAt_squarePulseTrajectory_stage3 Nplus ωr hp ε ψ₀
    (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

private lemma becComplexRHS_sub (Nplus : ℕ) (ωr ε Ω : ℝ)
    (ψ φ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    becComplexRHS Nplus ωr ε Ω (ψ - φ) =
      becComplexRHS Nplus ωr ε Ω ψ - becComplexRHS Nplus ωr ε Ω φ := by
  rw [sub_eq_add_neg, becComplexRHS_add, ← neg_one_smul ℂ φ, becComplexRHS_smul, neg_one_smul,
    ← sub_eq_add_neg]

private lemma norm_sub_eq_of_becComplexODE_Icc {Nplus : ℕ} {ωr ε Ω a b : ℝ} (hab : a ≤ b)
    {ψ φ : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1))}
    (hψ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt ψ (becComplexRHS Nplus ωr ε Ω (ψ t)) (Set.Icc a b) t)
    (hφ : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt φ (becComplexRHS Nplus ωr ε Ω (φ t)) (Set.Icc a b) t) :
    ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b, ‖ψ t₁ - φ t₁‖ = ‖ψ t₂ - φ t₂‖ := by
  intro t₁ ht₁ t₂ ht₂; rcases hab.eq_or_lt with rfl | hlt
  · rw [Set.Icc_self, Set.mem_singleton_iff] at ht₁ ht₂; rw [ht₁, ht₂]
  · let d : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1)) := fun r ↦ ψ r - φ r
    have hd : ∀ s ∈ Set.Icc a b,
        HasDerivWithinAt d (becComplexRHS Nplus ωr ε Ω (d s)) (Set.Icc a b) s := fun s hs ↦
      ((hψ s hs).sub (hφ s hs)).congr_deriv (becComplexRHS_sub Nplus ωr ε Ω (ψ s) (φ s)).symm
    have hderiv_sq : ∀ s ∈ Set.Icc a b,
        HasDerivWithinAt (fun r ↦ ‖d r‖ ^ 2) 0 (Set.Icc a b) s := fun s hs ↦ by
      rw [show (fun r ↦ ‖d r‖ ^ 2) = fun r ↦ Complex.reCLM (inner ℂ (d r) (d r)) from
        funext fun r ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) (d r)).symm]
      refine (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s
        (HasDerivWithinAt.inner ℂ (hd s hs) (hd s hs))).congr_deriv ?_
      change (inner ℂ (d s) (becComplexRHS Nplus ωr ε Ω (d s)) +
          inner ℂ (becComplexRHS Nplus ωr ε Ω (d s)) (d s)).re = 0
      have hconj : (inner ℂ (becComplexRHS Nplus ωr ε Ω (d s)) (d s)).re =
          (inner ℂ (d s) (becComplexRHS Nplus ωr ε Ω (d s))).re := by
        rw [← inner_conj_symm (𝕜 := ℂ) (becComplexRHS Nplus ωr ε Ω (d s)) (d s)]
        exact Complex.conj_re _
      rw [Complex.add_re, hconj, re_inner_becComplexRHS_self, add_zero]
    have hdiff_on : DifferentiableOn ℝ (fun r ↦ ‖d r‖ ^ 2) (Set.Icc a b) :=
      fun s hs ↦ (hderiv_sq s hs).differentiableWithinAt
    have hfderiv_zero : ∀ s ∈ Set.Icc a b,
        fderivWithin ℝ (fun r ↦ ‖d r‖ ^ 2) (Set.Icc a b) s = 0 := fun s hs ↦ by
      rw [(hderiv_sq s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hlt s hs)]; ext; simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <|
      (convex_Icc a b).is_const_of_fderivWithin_eq_zero hdiff_on hfderiv_zero ht₁ ht₂

/-- Single-stage ODE uniqueness on $[a, b]$: any trajectory satisfying the constant-control BEC ODE
within $[a, b]$ coincides with `becPropagator Nplus ωr ε Ω (t - a) (ψ a)`. -/
theorem eq_becPropagator_of_becComplexODE_Icc {Nplus : ℕ} {ωr ε Ω a b : ℝ} (hab : a ≤ b)
    {ψ : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1))}
    (hψ : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt ψ (becComplexRHS Nplus ωr ε Ω (ψ t)) (Set.Icc a b) t) :
    ∀ t ∈ Set.Icc a b, ψ t = becPropagator Nplus ωr ε Ω (t - a) (ψ a) := fun t ht ↦ by
  let φ : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1)) :=
    fun s ↦ becPropagator Nplus ωr ε Ω (s - a) (ψ a)
  have hφ : ∀ s ∈ Set.Icc a b,
      HasDerivWithinAt φ (becComplexRHS Nplus ωr ε Ω (φ s)) (Set.Icc a b) s :=
    fun s _ ↦ (hasDerivAt_becPropagator_sub Nplus ωr ε Ω a (ψ a) s).hasDerivWithinAt
  have hnorm := norm_sub_eq_of_becComplexODE_Icc hab hψ hφ t ht a (Set.left_mem_Icc.mpr hab)
  exact sub_eq_zero.mp (norm_eq_zero.mp (hnorm.trans (by simp [φ])))

/-- Global ODE uniqueness for the constant-control BEC system on $\mathbb{R}$. -/
theorem eq_becPropagator_of_becComplexODE_all {Nplus : ℕ} {ωr ε Ω : ℝ}
    {ψ : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1))}
    (hODE : ∀ t : ℝ, HasDerivAt ψ (becComplexRHS Nplus ωr ε Ω (ψ t)) t) (τ : ℝ) :
    ψ τ = becPropagator Nplus ωr ε Ω τ (ψ 0) := by
  let φ : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1)) := fun s ↦ becPropagator Nplus ωr ε Ω s (ψ 0)
  have hφ : ∀ s : ℝ, HasDerivAt φ (becComplexRHS Nplus ωr ε Ω (φ s)) s := fun s ↦ by
    simpa [φ] using hasDerivAt_becPropagator_sub Nplus ωr ε Ω 0 (ψ 0) s
  rcases le_total 0 τ with hτ | hτ
  · have hn := norm_sub_eq_of_becComplexODE_Icc hτ (fun t _ ↦ (hODE t).hasDerivWithinAt)
      (fun t _ ↦ (hφ t).hasDerivWithinAt) τ (Set.right_mem_Icc.mpr hτ) 0 (Set.left_mem_Icc.mpr hτ)
    exact sub_eq_zero.mp (norm_eq_zero.mp (hn.trans (by simp [φ])))
  · have hn := norm_sub_eq_of_becComplexODE_Icc hτ (fun t _ ↦ (hODE t).hasDerivWithinAt)
      (fun t _ ↦ (hφ t).hasDerivWithinAt) τ (Set.left_mem_Icc.mpr hτ) 0 (Set.right_mem_Icc.mpr hτ)
    exact sub_eq_zero.mp (norm_eq_zero.mp (hn.trans (by simp [φ])))

/-- Piecewise ODE uniqueness for the three-stage square-pulse sequence on $[0, \tau_{ps}]$. -/
theorem eq_squarePulseEvolution_of_piecewise_becComplexODE {Nplus : ℕ} {ωr : ℝ}
    {p : SquarePulseParams} (hp : p.ValidDurations) {ε : ℝ}
    {ψ₀ : EuclideanSpace ℂ (Fin (Nplus + 1))} {ψ : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1))}
    (h₀ : ψ 0 = ψ₀)
    (h₁ : ∀ t ∈ Set.Icc 0 p.τ₁,
      HasDerivWithinAt ψ (becComplexRHS Nplus ωr ε p.Ω₁ (ψ t)) (Set.Icc 0 p.τ₁) t)
    (h₂ : ∀ t ∈ Set.Icc p.τ₁ (p.τ₁ + p.τ₂),
      HasDerivWithinAt ψ (becComplexRHS Nplus ωr ε 0 (ψ t)) (Set.Icc p.τ₁ (p.τ₁ + p.τ₂)) t)
    (h₃ : ∀ t ∈ Set.Icc (p.τ₁ + p.τ₂) p.totalTime,
      HasDerivWithinAt ψ (becComplexRHS Nplus ωr ε p.Ω₂ (ψ t))
        (Set.Icc (p.τ₁ + p.τ₂) p.totalTime) t) :
    (∀ t ∈ Set.Icc 0 p.totalTime, ψ t = squarePulseTrajectory Nplus ωr p ε ψ₀ t) ∧
      ψ p.totalTime = squarePulseEvolution Nplus ωr p ε ψ₀ := by
  rcases hp with ⟨hτ₁, hτ₂, hτ₃⟩
  have h12 : p.τ₁ ≤ p.τ₁ + p.τ₂ := by linarith
  have h23 : p.τ₁ + p.τ₂ ≤ p.totalTime := by rw [SquarePulseParams.totalTime_def]; linarith
  have h_s1 := eq_becPropagator_of_becComplexODE_Icc hτ₁ h₁
  have hψ₁ : ψ p.τ₁ = becPropagator Nplus ωr ε p.Ω₁ p.τ₁ ψ₀ := by
    simpa [h₀] using h_s1 p.τ₁ (Set.right_mem_Icc.mpr hτ₁)
  have h_s2 := eq_becPropagator_of_becComplexODE_Icc h12 h₂
  have hψ₂ : ψ (p.τ₁ + p.τ₂) =
      becPropagator Nplus ωr ε 0 p.τ₂ (becPropagator Nplus ωr ε p.Ω₁ p.τ₁ ψ₀) := by
    simpa [hψ₁] using h_s2 (p.τ₁ + p.τ₂) (Set.right_mem_Icc.mpr h12)
  have h_s3 := eq_becPropagator_of_becComplexODE_Icc h23 h₃
  have htraj : ∀ t ∈ Set.Icc 0 p.totalTime, ψ t = squarePulseTrajectory Nplus ωr p ε ψ₀ t := by
    intro t ht; by_cases ht1 : t ≤ p.τ₁
    · rw [h_s1 t ⟨ht.1, ht1⟩, sub_zero, h₀, squarePulseTrajectory_stage1_eq Nplus ωr p ε ψ₀ ht1]
    · push Not at ht1; by_cases ht2 : t ≤ p.τ₁ + p.τ₂
      · rw [h_s2 t ⟨ht1.le, ht2⟩, hψ₁, squarePulseTrajectory_stage2_eq Nplus ωr p ε ψ₀ ht1.le ht2]
      · push Not at ht2
        rw [h_s3 t ⟨ht2.le, ht.2⟩, hψ₂, squarePulseTrajectory_stage3_eq Nplus ωr hτ₂ ε ψ₀ ht2.le]
  exact ⟨htraj, (htraj p.totalTime ⟨by linarith [SquarePulseParams.totalTime_def p], le_rfl⟩).trans
    (squarePulseTrajectory_totalTime Nplus ωr ⟨hτ₁, hτ₂, hτ₃⟩ ε ψ₀)⟩

/-- Combined ODE existence and uniqueness for the three-stage BEC pulse sequence on
$[0, \tau_{ps}]$. -/
theorem squarePulseEvolution_eq_unique_ode_terminal (Nplus : ℕ) (ωr : ℝ) {p : SquarePulseParams}
    (hp : p.ValidDurations) (ε : ℝ) (ψ₀ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    ∃ ψ : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1)),
      ContinuousOn ψ (Set.Icc 0 p.totalTime) ∧ ψ 0 = ψ₀ ∧
      (∀ t ∈ Set.Icc 0 p.totalTime, ‖ψ t‖ = ‖ψ₀‖) ∧
      (∀ t ∈ Set.Icc 0 p.τ₁,
        HasDerivWithinAt ψ (becComplexRHS Nplus ωr ε p.Ω₁ (ψ t)) (Set.Icc 0 p.τ₁) t) ∧
      (∀ t ∈ Set.Icc p.τ₁ (p.τ₁ + p.τ₂),
        HasDerivWithinAt ψ (becComplexRHS Nplus ωr ε 0 (ψ t)) (Set.Icc p.τ₁ (p.τ₁ + p.τ₂)) t) ∧
      (∀ t ∈ Set.Icc (p.τ₁ + p.τ₂) p.totalTime,
        HasDerivWithinAt ψ (becComplexRHS Nplus ωr ε p.Ω₂ (ψ t))
          (Set.Icc (p.τ₁ + p.τ₂) p.totalTime) t) ∧
      ψ p.totalTime = squarePulseEvolution Nplus ωr p ε ψ₀ ∧
      ∀ φ : ℝ → EuclideanSpace ℂ (Fin (Nplus + 1)), φ 0 = ψ₀ →
        (∀ t ∈ Set.Icc 0 p.τ₁,
          HasDerivWithinAt φ (becComplexRHS Nplus ωr ε p.Ω₁ (φ t)) (Set.Icc 0 p.τ₁) t) →
        (∀ t ∈ Set.Icc p.τ₁ (p.τ₁ + p.τ₂),
          HasDerivWithinAt φ (becComplexRHS Nplus ωr ε 0 (φ t)) (Set.Icc p.τ₁ (p.τ₁ + p.τ₂)) t) →
        (∀ t ∈ Set.Icc (p.τ₁ + p.τ₂) p.totalTime,
          HasDerivWithinAt φ (becComplexRHS Nplus ωr ε p.Ω₂ (φ t))
            (Set.Icc (p.τ₁ + p.τ₂) p.totalTime) t) →
        φ p.totalTime = squarePulseEvolution Nplus ωr p ε ψ₀ :=
  ⟨squarePulseTrajectory Nplus ωr p ε ψ₀, continuousOn_squarePulseTrajectory Nplus ωr hp ε ψ₀,
    squarePulseTrajectory_zero Nplus ωr hp ε ψ₀,
    fun t _ ↦ norm_squarePulseTrajectory Nplus ωr p ε ψ₀ t,
    fun _ ht ↦ hasDerivWithinAt_squarePulseTrajectory_stage1 Nplus ωr p ε ψ₀ ht,
    fun _ ht ↦ hasDerivWithinAt_squarePulseTrajectory_stage2 Nplus ωr p ε ψ₀ ht,
    fun _ ht ↦ hasDerivWithinAt_squarePulseTrajectory_stage3 Nplus ωr hp ε ψ₀ ht,
    squarePulseTrajectory_totalTime Nplus ωr hp ε ψ₀,
    fun _ h0 h1 h2 h3 ↦ (eq_squarePulseEvolution_of_piecewise_becComplexODE hp h0 h1 h2 h3).2⟩

/-- Terminal BEC state $C^+(\tau_{ps}, \varepsilon)$ evolved from `becRestState Nplus`. -/
def squarePulseTerminalFromRest (Nplus : ℕ) (ωr : ℝ) (p : SquarePulseParams) (ε : ℝ) :
    EuclideanSpace ℂ (Fin (Nplus + 1)) :=
  squarePulseEvolution Nplus ωr p ε (becRestState Nplus)
theorem squarePulseTerminalFromRest_def (Nplus : ℕ) (ωr : ℝ) (p : SquarePulseParams) (ε : ℝ) :
    squarePulseTerminalFromRest Nplus ωr p ε =
      squarePulseEvolution Nplus ωr p ε (becRestState Nplus) := rfl
@[simp] theorem norm_squarePulseTerminalFromRest (Nplus : ℕ) (ωr : ℝ) (p : SquarePulseParams)
    (ε : ℝ) : ‖squarePulseTerminalFromRest Nplus ωr p ε‖ = 1 := by
  rw [squarePulseTerminalFromRest_def, norm_squarePulseEvolution, norm_becRestState]

/-- Joint continuity of `squarePulseTerminalFromRest` in `(p, ε)`. -/
theorem continuous_squarePulseTerminalFromRest_joint {X : Type*} [TopologicalSpace X]
    {Nplus : ℕ} {ωr : ℝ} {p : X → SquarePulseParams} {ε : X → ℝ}
    (hp : Continuous p) (hε : Continuous ε) :
    Continuous fun x ↦ squarePulseTerminalFromRest Nplus ωr (p x) (ε x) := by
  simp_rw [squarePulseTerminalFromRest_def, squarePulseEvolution_def]
  have h1 := continuous_becPropagator_joint (Nplus := Nplus) (ωr := ωr) hε
    (SquarePulseParams.continuous_Ω₁.comp hp) (SquarePulseParams.continuous_τ₁.comp hp)
    (ψ := fun _ ↦ becRestState Nplus) continuous_const
  have h2 := continuous_becPropagator_joint (Nplus := Nplus) (ωr := ωr) (Ω := fun _ ↦ 0) hε
    continuous_const (SquarePulseParams.continuous_τ₂.comp hp) h1
  exact continuous_becPropagator_joint hε
    (SquarePulseParams.continuous_Ω₂.comp hp) (SquarePulseParams.continuous_τ₃.comp hp) h2

/-- Continuity of `squarePulseTerminalFromRest Nplus ωr p` in $\varepsilon \in \mathbb{R}$. -/
theorem continuous_squarePulseTerminalFromRest (Nplus : ℕ) (ωr : ℝ) (p : SquarePulseParams) :
    Continuous (squarePulseTerminalFromRest Nplus ωr p) :=
  continuous_squarePulseTerminalFromRest_joint continuous_const continuous_id

/-! ### 2. Target momentum manifold, modulus error, and single/sampled square-pulse objectives -/

/-- Coordinatewise modulus vector $|C^+| \in \mathbb{R}^{N^+ + 1}$ with Euclidean $L^2$ norm. -/
def stateModulusVec {Nplus : ℕ} (ψ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    EuclideanSpace ℝ (Fin (Nplus + 1)) := WithLp.toLp 2 (fun k ↦ ‖ψ k‖)
theorem stateModulusVec_def {Nplus : ℕ} (ψ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    stateModulusVec ψ = WithLp.toLp 2 (fun k ↦ ‖ψ k‖) := rfl
@[simp, grind =] theorem stateModulusVec_apply {Nplus : ℕ}
    (ψ : EuclideanSpace ℂ (Fin (Nplus + 1))) (k : Fin (Nplus + 1)) :
    stateModulusVec ψ k = ‖ψ k‖ := rfl
@[simp] theorem norm_stateModulusVec {Nplus : ℕ} (ψ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    ‖stateModulusVec ψ‖ = ‖ψ‖ := by
  have hsq : ‖stateModulusVec ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by simp [PiLp.norm_sq_eq_of_L2]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `stateModulusVec` is continuous on `EuclideanSpace ℂ (Fin (Nplus + 1))`. -/
theorem continuous_stateModulusVec (Nplus : ℕ) :
    Continuous (stateModulusVec (Nplus := Nplus)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ (PiLp.continuous_apply 2 _ k).norm)

/-- Target momentum state predicate for diffraction level $n$ (symmetric momentum order $2n$). -/
def IsTargetMomentumState {Nplus : ℕ} (n : Fin (Nplus + 1))
    (ψf : EuclideanSpace ℂ (Fin (Nplus + 1))) : Prop :=
  ‖ψf‖ = 1 ∧ ‖ψf n‖ = 1 ∧ ∀ k : Fin (Nplus + 1), k ≠ n → ‖ψf k‖ = 0
theorem isTargetMomentumState_def {Nplus : ℕ} (n : Fin (Nplus + 1))
    (ψf : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    IsTargetMomentumState n ψf =
      (‖ψf‖ = 1 ∧ ‖ψf n‖ = 1 ∧ ∀ k : Fin (Nplus + 1), k ≠ n → ‖ψf k‖ = 0) := rfl
@[simp, grind =] theorem isTargetMomentumState_iff {Nplus : ℕ} {n : Fin (Nplus + 1)}
    {ψf : EuclideanSpace ℂ (Fin (Nplus + 1))} :
    IsTargetMomentumState n ψf ↔
      ‖ψf‖ = 1 ∧ ‖ψf n‖ = 1 ∧ ∀ k : Fin (Nplus + 1), k ≠ n → ‖ψf k‖ = 0 := Iff.rfl

/-- `IsTargetMomentumState n ψf` iff `stateModulusVec ψf = EuclideanSpace.single n 1`. -/
theorem isTargetMomentumState_iff_stateModulusVec_eq_single {Nplus : ℕ} {n : Fin (Nplus + 1)}
    {ψf : EuclideanSpace ℂ (Fin (Nplus + 1))} :
    IsTargetMomentumState n ψf ↔ stateModulusVec ψf = EuclideanSpace.single n 1 := by
  rw [isTargetMomentumState_iff]; refine ⟨fun ⟨_, hn, hk⟩ ↦ ?_, fun h ↦ ?_⟩
  · ext k; by_cases hkn : k = n
    · subst hkn; simp [hn]
    · simp [hkn, hk k hkn]
  · refine ⟨by rw [← norm_stateModulusVec, h]; simp,
      by simpa using congr_arg (fun v ↦ v n) h, fun k hkn ↦ ?_⟩
    simpa [hkn] using congr_arg (fun v ↦ v k) h

/-- Every phase multiple $e^{i \theta} e_n$ satisfies `IsTargetMomentumState n`. -/
theorem isTargetMomentumState_single_phase {Nplus : ℕ} (n : Fin (Nplus + 1)) (θ : ℝ) :
    IsTargetMomentumState n (EuclideanSpace.single n (Complex.exp (Complex.I * (θ : ℂ)))) := by
  rw [isTargetMomentumState_iff_stateModulusVec_eq_single]; ext k; by_cases hkn : k = n
  · subst hkn; simp [mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I]
  · simp [hkn]

/-- `becRestState Nplus` is a target momentum state for $n = 0$. -/
theorem isTargetMomentumState_becRestState (Nplus : ℕ) :
    IsTargetMomentumState 0 (becRestState Nplus) := by
  rw [isTargetMomentumState_iff_stateModulusVec_eq_single]; ext k; by_cases hk : k = 0
  · subst hk; simp
  · simp [becRestState_apply_of_ne hk, hk]

/-- Terminal modulus-vector Euclidean error $\lVert |\psi_f| - |\psi| \rVert_2$. -/
def modulusStateError {Nplus : ℕ} (ψf ψ : EuclideanSpace ℂ (Fin (Nplus + 1))) : ℝ :=
  ‖stateModulusVec ψf - stateModulusVec ψ‖
theorem modulusStateError_def {Nplus : ℕ} (ψf ψ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    modulusStateError ψf ψ = ‖stateModulusVec ψf - stateModulusVec ψ‖ := rfl
theorem modulusStateError_nonneg {Nplus : ℕ} (ψf ψ : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    0 ≤ modulusStateError ψf ψ := norm_nonneg _

/-- `modulusStateError ψf ψ = 0` iff $\psi$ and $\psi_f$ have identical coordinate moduli. -/
theorem modulusStateError_eq_zero_iff {Nplus : ℕ} {ψf ψ : EuclideanSpace ℂ (Fin (Nplus + 1))} :
    modulusStateError ψf ψ = 0 ↔ ∀ k : Fin (Nplus + 1), ‖ψ k‖ = ‖ψf k‖ := by
  rw [modulusStateError_def, norm_sub_eq_zero_iff, PiLp.ext_iff]
  exact ⟨fun h k ↦ (h k).symm, fun h k ↦ (h k).symm⟩

/-- Continuity of `modulusStateError ψf` in the second argument. -/
theorem continuous_modulusStateError_right {Nplus : ℕ}
    (ψf : EuclideanSpace ℂ (Fin (Nplus + 1))) : Continuous (modulusStateError ψf) := by
  unfold modulusStateError; exact (continuous_const.sub (continuous_stateModulusVec Nplus)).norm

/-- Squared modulus error $\lVert |\psi_f| - |\psi| \rVert_2^2 = 2 (1 - \lVert \psi_n \rVert)$
for a target momentum state $\psi_f$ and unit-norm state $\psi$. -/
theorem modulusStateError_sq_of_isTargetMomentumState {Nplus : ℕ} {n : Fin (Nplus + 1)}
    {ψf ψ : EuclideanSpace ℂ (Fin (Nplus + 1))} (hf : IsTargetMomentumState n ψf) (hψ : ‖ψ‖ = 1) :
    modulusStateError ψf ψ ^ 2 = 2 * (1 - ‖ψ n‖) := by
  rw [modulusStateError_def, isTargetMomentumState_iff_stateModulusVec_eq_single.mp hf,
    norm_sub_sq_real, norm_stateModulusVec, hψ]
  have hnorm_e : ‖(EuclideanSpace.single n (1 : ℝ) : EuclideanSpace ℝ (Fin (Nplus + 1)))‖ = 1 := by
    simp
  have hinner : inner ℝ (EuclideanSpace.single n (1 : ℝ) : EuclideanSpace ℝ (Fin (Nplus + 1)))
      (stateModulusVec ψ) = ‖ψ n‖ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; simp [hkn]
    · intro habs; exact absurd (Finset.mem_univ n) habs
  rw [hnorm_e, hinner]; ring

/-- Closed-form identity $\lVert |\psi_f| - |\psi| \rVert_2 = \sqrt{2 (1 - \lVert \psi_n \rVert)}$
for a target momentum state $\psi_f$ and unit-norm state $\psi$. -/
theorem modulusStateError_eq_sqrt_of_isTargetMomentumState {Nplus : ℕ} {n : Fin (Nplus + 1)}
    {ψf ψ : EuclideanSpace ℂ (Fin (Nplus + 1))} (hf : IsTargetMomentumState n ψf) (hψ : ‖ψ‖ = 1) :
    modulusStateError ψf ψ = Real.sqrt (2 * (1 - ‖ψ n‖)) := by
  rw [← modulusStateError_sq_of_isTargetMomentumState hf hψ,
    Real.sqrt_sq (modulusStateError_nonneg ψf ψ)]

/-- Universal bound $\lVert |\psi_f| - |\psi| \rVert_2 \le \sqrt{2}$ on unit-norm states. -/
theorem modulusStateError_le_sqrt_two_of_isTargetMomentumState {Nplus : ℕ} {n : Fin (Nplus + 1)}
    {ψf ψ : EuclideanSpace ℂ (Fin (Nplus + 1))} (hf : IsTargetMomentumState n ψf) (hψ : ‖ψ‖ = 1) :
    modulusStateError ψf ψ ≤ Real.sqrt 2 := by
  rw [modulusStateError_eq_sqrt_of_isTargetMomentumState hf hψ]
  exact Real.sqrt_le_sqrt (by linarith [norm_nonneg (ψ n)])

/-- For target state $\psi_f$, `modulusStateError ψf ψ = 0 ↔ IsTargetMomentumState n ψ`. -/
theorem modulusStateError_eq_zero_iff_isTargetMomentumState {Nplus : ℕ} {n : Fin (Nplus + 1)}
    {ψf ψ : EuclideanSpace ℂ (Fin (Nplus + 1))} (hf : IsTargetMomentumState n ψf) :
    modulusStateError ψf ψ = 0 ↔ IsTargetMomentumState n ψ := by
  rw [modulusStateError_def, norm_sub_eq_zero_iff,
    isTargetMomentumState_iff_stateModulusVec_eq_single.mp hf, eq_comm,
    ← isTargetMomentumState_iff_stateModulusVec_eq_single]

/-- Equivalence between zero modulus error, unit population in level $n$, and vanishing population
across all levels $k \ne n$ on unit-norm states. -/
theorem modulusStateError_eq_zero_tfae_of_unit {Nplus : ℕ} {n : Fin (Nplus + 1)}
    {ψf ψ : EuclideanSpace ℂ (Fin (Nplus + 1))} (hf : IsTargetMomentumState n ψf) (hψ : ‖ψ‖ = 1) :
    (modulusStateError ψf ψ = 0 ↔ ‖ψ n‖ = 1) ∧
      (modulusStateError ψf ψ = 0 ↔ ∑ k ∈ Finset.univ.erase n, ‖ψ k‖ ^ 2 = 0) := by
  have hdecomp : ‖ψ n‖ ^ 2 + ∑ k ∈ Finset.univ.erase n, ‖ψ k‖ ^ 2 = 1 := by
    have hsq : ∑ k : Fin (Nplus + 1), ‖ψ k‖ ^ 2 = 1 := by rw [← PiLp.norm_sq_eq_of_L2, hψ, one_pow]
    rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ n)] at hsq
  have h1 : modulusStateError ψf ψ = 0 ↔ ‖ψ n‖ = 1 :=
    ⟨fun h0 ↦ by
      have hsq := modulusStateError_sq_of_isTargetMomentumState hf hψ; rw [h0] at hsq; linarith,
      fun hn1 ↦ by rw [modulusStateError_eq_sqrt_of_isTargetMomentumState hf hψ, hn1]; simp⟩
  refine ⟨h1, h1.trans ⟨fun hn1 ↦ by rw [hn1, one_pow] at hdecomp; linarith, fun hsum ↦ ?_⟩⟩
  rw [hsum, add_zero] at hdecomp; nlinarith [norm_nonneg (ψ n)]

/-- Nominal single-system objective $\lVert |C_f^+| - |C^+(\tau_{ps}, 1)| \rVert_2$. -/
def nominalSquarePulseCost (Nplus : ℕ) (ωr : ℝ)
    (ψf : EuclideanSpace ℂ (Fin (Nplus + 1))) (p : SquarePulseParams) : ℝ :=
  modulusStateError ψf (squarePulseTerminalFromRest Nplus ωr p 1)
theorem nominalSquarePulseCost_def (Nplus : ℕ) (ωr : ℝ)
    (ψf : EuclideanSpace ℂ (Fin (Nplus + 1))) (p : SquarePulseParams) :
    nominalSquarePulseCost Nplus ωr ψf p =
      modulusStateError ψf (squarePulseTerminalFromRest Nplus ωr p 1) := rfl

/-- `nominalSquarePulseCost` is continuous on `SquarePulseParams`. -/
theorem continuous_nominalSquarePulseCost (Nplus : ℕ) (ωr : ℝ)
    (ψf : EuclideanSpace ℂ (Fin (Nplus + 1))) : Continuous (nominalSquarePulseCost Nplus ωr ψf) :=
  (continuous_modulusStateError_right ψf).comp
    (continuous_squarePulseTerminalFromRest_joint continuous_id continuous_const)

/-- Uniformly spaced ensemble sample point $\varepsilon_i \in [1 - \delta, 1 + \delta]$, taking
$1 - \delta$ when $m \le 1$ and $(1 - \delta) + 2 \delta i / (m - 1)$ when $m \ge 2$. -/
def uniformEnsembleSample (δ : ℝ) (m : ℕ) (i : Fin m) : ℝ :=
  if m ≤ 1 then 1 - δ else (1 - δ) + (2 * δ * (i.1 : ℝ)) / ((m - 1 : ℕ) : ℝ)
theorem uniformEnsembleSample_def (δ : ℝ) (m : ℕ) (i : Fin m) :
    uniformEnsembleSample δ m i =
      if m ≤ 1 then 1 - δ else (1 - δ) + (2 * δ * (i.1 : ℝ)) / ((m - 1 : ℕ) : ℝ) := rfl
theorem uniformEnsembleSample_of_two_le (δ : ℝ) {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    uniformEnsembleSample δ m i = (1 - δ) + (2 * δ * (i.1 : ℝ)) / ((m - 1 : ℕ) : ℝ) := by
  simp [uniformEnsembleSample_def, show ¬ m ≤ 1 by omega]

/-- For $m \ge 2$ and $\delta \ge 0$, the first sample point equals $1 - \delta = \inf K$. -/
theorem uniformEnsembleSample_first {δ : ℝ} (hδ : 0 ≤ δ) {m : ℕ} (hm : 2 ≤ m) :
    uniformEnsembleSample δ m ⟨0, by omega⟩ = 1 - δ ∧
      uniformEnsembleSample δ m ⟨0, by omega⟩ = sInf (ensembleInterval δ) := by
  have hv : uniformEnsembleSample δ m ⟨0, by omega⟩ = 1 - δ := by
    simp [uniformEnsembleSample_of_two_le δ hm]
  exact ⟨hv, by rw [hv, ensembleInterval_def, csInf_Icc (by linarith)]⟩

/-- For $m \ge 2$ and $\delta \ge 0$, the last sample point equals $1 + \delta = \sup K$. -/
theorem uniformEnsembleSample_last {δ : ℝ} (hδ : 0 ≤ δ) {m : ℕ} (hm : 2 ≤ m) :
    uniformEnsembleSample δ m ⟨m - 1, by omega⟩ = 1 + δ ∧
      uniformEnsembleSample δ m ⟨m - 1, by omega⟩ = sSup (ensembleInterval δ) := by
  have hm_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m - 1 ≠ 0 by omega)
  have hv : uniformEnsembleSample δ m ⟨m - 1, by omega⟩ = 1 + δ := by
    rw [uniformEnsembleSample_of_two_le δ hm]; dsimp only; rw [mul_div_cancel_right₀ _ hm_ne]; ring
  exact ⟨hv, by rw [hv, ensembleInterval_def, csSup_Icc (by linarith)]⟩

/-- For $\delta \ge 0$, every `uniformEnsembleSample δ m i` lies in `ensembleInterval δ`. -/
theorem uniformEnsembleSample_mem_ensembleInterval {δ : ℝ} (hδ : 0 ≤ δ) {m : ℕ} (i : Fin m) :
    uniformEnsembleSample δ m i ∈ ensembleInterval δ := by
  rw [mem_ensembleInterval_iff, uniformEnsembleSample_def]
  split_ifs with hm
  · exact ⟨le_rfl, by linarith⟩
  · have hpos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
    have hi_le : (i.1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show i.1 ≤ m - 1 by omega)
    have hdiv_nonneg : 0 ≤ (2 * δ * (i.1 : ℝ)) / ((m - 1 : ℕ) : ℝ) := by positivity
    have hdiv_le := (div_le_iff₀ hpos).mpr (show 2 * δ * (i.1 : ℝ) ≤ 2 * δ * ((m - 1 : ℕ) : ℝ) by
      nlinarith)
    exact ⟨by linarith, by linarith⟩

/-- For $\delta > 0$ and $m \ge 2$, `uniformEnsembleSample δ m` is strictly increasing. -/
theorem strictMono_uniformEnsembleSample {δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 2 ≤ m) :
    StrictMono (uniformEnsembleSample δ m) := by
  intro i j hij; rw [uniformEnsembleSample_of_two_le δ hm, uniformEnsembleSample_of_two_le δ hm]
  have hpos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
  have hij_r : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
  linarith [div_lt_div_of_pos_right (show 2 * δ * (i.1 : ℝ) < 2 * δ * (j.1 : ℝ) by nlinarith) hpos]

/-- Adjacent sample points ($m \ge 2$) have uniform spacing $2 \delta / (m - 1)$. -/
theorem uniformEnsembleSample_succ_sub (δ : ℝ) {m k : ℕ} (hm : 2 ≤ m) (hk : k + 1 < m) :
    uniformEnsembleSample δ m ⟨k + 1, hk⟩ - uniformEnsembleSample δ m ⟨k, by omega⟩ =
      2 * δ / ((m - 1 : ℕ) : ℝ) := by
  rw [uniformEnsembleSample_of_two_le δ hm, uniformEnsembleSample_of_two_le δ hm]
  dsimp only; push_cast; ring

/-- Sampled multi-system objective
$\sum_{i = 1}^m \lVert |C_f^+| - |C^+(\tau_{ps}, \varepsilon_i)| \rVert_2$. -/
def sampledSquarePulseCost (Nplus : ℕ) (ωr δ : ℝ) (m : ℕ)
    (ψf : EuclideanSpace ℂ (Fin (Nplus + 1))) (p : SquarePulseParams) : ℝ :=
  ∑ i : Fin m,
    modulusStateError ψf (squarePulseTerminalFromRest Nplus ωr p (uniformEnsembleSample δ m i))
theorem sampledSquarePulseCost_def (Nplus : ℕ) (ωr δ : ℝ) (m : ℕ)
    (ψf : EuclideanSpace ℂ (Fin (Nplus + 1))) (p : SquarePulseParams) :
    sampledSquarePulseCost Nplus ωr δ m ψf p = ∑ i : Fin m,
      modulusStateError ψf
        (squarePulseTerminalFromRest Nplus ωr p (uniformEnsembleSample δ m i)) :=
  rfl

/-- `sampledSquarePulseCost` is continuous on `SquarePulseParams`. -/
theorem continuous_sampledSquarePulseCost (Nplus : ℕ) (ωr δ : ℝ) (m : ℕ)
    (ψf : EuclideanSpace ℂ (Fin (Nplus + 1))) :
    Continuous (sampledSquarePulseCost Nplus ωr δ m ψf) := by
  classical
  unfold sampledSquarePulseCost
  refine Finset.induction_on (Finset.univ : Finset (Fin m))
    (by simpa using continuous_const) fun i s hi ih ↦ ?_
  simp_rw [Finset.sum_insert hi]
  exact (((continuous_modulusStateError_right ψf).comp
    (continuous_squarePulseTerminalFromRest_joint continuous_id continuous_const))).add ih

/-- Compact parameter box $[\Omega_{\min}, \Omega_{\max}]^2 \times [0, \tau_{\max}]^3$. -/
def squarePulseBox (Ωmin Ωmax τmax : ℝ) : Set SquarePulseParams :=
  {p | p.Ω₁ ∈ Set.Icc Ωmin Ωmax ∧ p.Ω₂ ∈ Set.Icc Ωmin Ωmax ∧
    p.τ₁ ∈ Set.Icc 0 τmax ∧ p.τ₂ ∈ Set.Icc 0 τmax ∧ p.τ₃ ∈ Set.Icc 0 τmax}
theorem squarePulseBox_def (Ωmin Ωmax τmax : ℝ) :
    squarePulseBox Ωmin Ωmax τmax =
      {p | p.Ω₁ ∈ Set.Icc Ωmin Ωmax ∧ p.Ω₂ ∈ Set.Icc Ωmin Ωmax ∧
        p.τ₁ ∈ Set.Icc 0 τmax ∧ p.τ₂ ∈ Set.Icc 0 τmax ∧ p.τ₃ ∈ Set.Icc 0 τmax} := rfl

/-- Every pulse parameter vector in `squarePulseBox` satisfies `ValidDurations`. -/
theorem validDurations_of_mem_squarePulseBox {Ωmin Ωmax τmax : ℝ} {p : SquarePulseParams}
    (hp : p ∈ squarePulseBox Ωmin Ωmax τmax) : p.ValidDurations :=
  ⟨hp.2.2.1.1, hp.2.2.2.1.1, hp.2.2.2.2.1⟩

/-- `squarePulseBox Ωmin Ωmax τmax` is compact in `SquarePulseParams`. -/
theorem isCompact_squarePulseBox (Ωmin Ωmax τmax : ℝ) :
    IsCompact (squarePulseBox Ωmin Ωmax τmax) := by
  have heq : squarePulseBox Ωmin Ωmax τmax = SquarePulseParams.toProdHomeomorph.symm ''
      (Set.Icc Ωmin Ωmax ×ˢ Set.Icc Ωmin Ωmax ×ˢ
        Set.Icc 0 τmax ×ˢ Set.Icc 0 τmax ×ˢ Set.Icc 0 τmax) := by
    ext p; simp only [squarePulseBox_def, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod]
    refine ⟨fun h ↦ ⟨SquarePulseParams.toProdHomeomorph p, h,
      SquarePulseParams.toProdHomeomorph.symm_apply_apply p⟩, ?_⟩
    rintro ⟨⟨a, b, c, d, e⟩, h, rfl⟩; exact h
  rw [heq]
  exact (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))).image
    SquarePulseParams.toProdHomeomorph.symm.continuous

/-- If $\Omega_{\min} \le \Omega_{\max}$ and $0 \le \tau_{\max}$, `squarePulseBox` is nonempty. -/
theorem nonempty_squarePulseBox {Ωmin Ωmax τmax : ℝ} (hΩ : Ωmin ≤ Ωmax) (hτ : 0 ≤ τmax) :
    (squarePulseBox Ωmin Ωmax τmax).Nonempty :=
  ⟨⟨Ωmin, Ωmin, 0, 0, 0⟩, ⟨le_rfl, hΩ⟩, ⟨le_rfl, hΩ⟩, ⟨le_rfl, hτ⟩, ⟨le_rfl, hτ⟩, ⟨le_rfl, hτ⟩⟩

/-- Global minimizer existence for `nominalSquarePulseCost` on any nonempty compact set $B$. -/
theorem exists_isMinOn_nominalSquarePulseCost (Nplus : ℕ) (ωr : ℝ)
    (ψf : EuclideanSpace ℂ (Fin (Nplus + 1))) {B : Set SquarePulseParams}
    (hB_comp : IsCompact B) (hB_ne : B.Nonempty) :
    ∃ p_opt ∈ B, IsMinOn (nominalSquarePulseCost Nplus ωr ψf) B p_opt :=
  hB_comp.exists_isMinOn hB_ne (continuous_nominalSquarePulseCost Nplus ωr ψf).continuousOn

/-- Global minimizer existence for `sampledSquarePulseCost` on any nonempty compact set $B$. -/
theorem exists_isMinOn_sampledSquarePulseCost (Nplus : ℕ) (ωr δ : ℝ) (m : ℕ)
    (ψf : EuclideanSpace ℂ (Fin (Nplus + 1))) {B : Set SquarePulseParams}
    (hB_comp : IsCompact B) (hB_ne : B.Nonempty) :
    ∃ p_opt ∈ B, IsMinOn (sampledSquarePulseCost Nplus ωr δ m ψf) B p_opt :=
  hB_comp.exists_isMinOn hB_ne (continuous_sampledSquarePulseCost Nplus ωr δ m ψf).continuousOn

/-- Global optimal single-system square pulse existence on `squarePulseBox Ωmin Ωmax τmax`. -/
theorem exists_optimal_nominalSquarePulse_in_box (Nplus : ℕ) (ωr : ℝ)
    (ψf : EuclideanSpace ℂ (Fin (Nplus + 1))) {Ωmin Ωmax τmax : ℝ}
    (hΩ : Ωmin ≤ Ωmax) (hτ : 0 ≤ τmax) :
    ∃ p_opt ∈ squarePulseBox Ωmin Ωmax τmax, p_opt.ValidDurations ∧
      IsMinOn (nominalSquarePulseCost Nplus ωr ψf) (squarePulseBox Ωmin Ωmax τmax) p_opt := by
  rcases exists_isMinOn_nominalSquarePulseCost Nplus ωr ψf
    (isCompact_squarePulseBox Ωmin Ωmax τmax) (nonempty_squarePulseBox hΩ hτ) with ⟨p, hp, hmin⟩
  exact ⟨p, hp, validDurations_of_mem_squarePulseBox hp, hmin⟩

/-- Global optimal ensemble-sampled square pulse existence on `squarePulseBox Ωmin Ωmax τmax`. -/
theorem exists_optimal_sampledSquarePulse_in_box (Nplus : ℕ) (ωr δ : ℝ) (m : ℕ)
    (ψf : EuclideanSpace ℂ (Fin (Nplus + 1))) {Ωmin Ωmax τmax : ℝ}
    (hΩ : Ωmin ≤ Ωmax) (hτ : 0 ≤ τmax) :
    ∃ p_opt ∈ squarePulseBox Ωmin Ωmax τmax, p_opt.ValidDurations ∧
      IsMinOn (sampledSquarePulseCost Nplus ωr δ m ψf) (squarePulseBox Ωmin Ωmax τmax) p_opt := by
  rcases exists_isMinOn_sampledSquarePulseCost Nplus ωr δ m ψf
    (isCompact_squarePulseBox Ωmin Ωmax τmax) (nonempty_squarePulseBox hΩ hτ) with ⟨p, hp, hmin⟩
  exact ⟨p, hp, validDurations_of_mem_squarePulseBox hp, hmin⟩

end

end Papers.arxiv_2309_08807

end
