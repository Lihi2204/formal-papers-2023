module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Ziyin, Botao Li, Tomer Galanti,
   Masahito Ueda, "Type-II Saddles and Probabilistic Stability of Stochastic Gradient Descent",
   arXiv:2303.13093 (v1), https://arxiv.org/abs/2303.13093. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Ergodic.LyapunovExponent
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.Order.LocalExtr
public import TauCeti.Probability.Process.PathLaw.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Ergodic.BernoulliShift

/-!
# Core Definitions: Type-II Saddles, Linearized SGD, and Stability Notions

This module formalizes the foundational definitions and structural bridges of Ziyin, Li, Galanti,
and Ueda, *Type-II Saddles and Probabilistic Stability of Stochastic Gradient Descent*
(`arXiv:2303.13093v1`, Sections 3 and 4):

- **Type-II saddle points (`IsTypeIISaddle`, Definition 1)**: a parameter vector $\theta$ is a
  Type-II saddle of a per-sample loss $\ell(\theta, x)$ with respect to a projection $P$ onto the
  non-positive eigenspace of the expected Hessian and a data distribution $\mu$ if
  (1) $P \nabla_\theta \ell(\theta, x) = 0$ for every sample $x$, and
  (2) $\theta$ is not a local minimum of $L(\theta) = \mathbb{E}_{x \sim \mu}[\ell(\theta, x)]$.
- **Linearized and projected SGD dynamics (`linearizedSGDIterate`, `projectedSGDIterate`,
  Eqs. (3)–(4))**: the stochastic linear recursion
  $\theta_{t+1} - \theta^* = (I - \lambda \hat{H}_t)(\theta_t - \theta^*)$ and its
  subspace-projected form
  $P\theta_{t+1} = P\theta_t - \lambda P^\top \hat{H}_t P(\theta_t - \theta^*)$, together with
  equivalence on the image of $P$ and matrix-product representations.
- **Probabilistic stability (`IsProbabilisticallyStable`, Definition 2)**: convergence in
  probability $\theta_t \to_p \theta^*$ formalized via `MeasureTheory.TendstoInMeasure`.
- **$L_p$-norm stability (`IsLpStable`, Definition 3 / `\label{def:2}`)**: convergence of the $p$-th
  absolute moment $\lim_{t \to \infty} \mathbb{E}[\|\theta_t - \theta^*\|^p] = 0$ formalized via
  the extended Lebesgue integral `∫⁻ ω, ‖θ t ω - θ_star‖ₑ ^ p ∂P` (avoiding Bochner-integral
  totalization of infinite moments), together with its Bochner equivalence `isLpStable_iff_bochner`
  and the general implication `IsLpStable.isProbabilisticallyStable` (Markov's inequality).
- **Maximal Lyapunov exponent (`maximalLyapunovExponent`, Eq. (10))**: the asymptotic top Lyapunov
  exponent $\Lambda = \lim_{t \to \infty} \frac{1}{t}\mathbb{E}[\log \|F_t\|]$ of the i.i.d. random
  operator cocycle $F_t = \prod_{j=0}^{t-1}(I - \lambda \hat{H}_j)$ and its domination of every
  directional exponential growth rate.
- **Canonical equiprobable Bernoulli space (`uniformBoolMeasure`, `bernoulliProductMeasure`)**:
  shared probability space for two-point witnesses across `MomentInstability` and `BilinearPhases`.

## Main declarations

- `Papers.arxiv_2303_13093.IsTypeIISaddle`: Definition 1 (Type-II saddle point).
- `Papers.arxiv_2303_13093.linearizedSGDIterate`: linearized SGD sequence (Eq. (3)).
- `Papers.arxiv_2303_13093.projectedSGDIterate`: projected linearized SGD sequence (Eq. (4)).
- `Papers.arxiv_2303_13093.IsProbabilisticallyStable`: probabilistic stability (Definition 2).
- `Papers.arxiv_2303_13093.IsLpStable`: $L_p$-norm stability (Definition 3).
- `Papers.arxiv_2303_13093.isLpStable_iff_bochner`: Bochner-integral characterization of
  `IsLpStable`.
- `Papers.arxiv_2303_13093.IsLpStable.isProbabilisticallyStable`: moment stability implies
  probabilistic stability.
- `Papers.arxiv_2303_13093.maximalLyapunovExponent`: maximal Lyapunov exponent $\Lambda$
  (Eq. (10)).
- `Papers.arxiv_2303_13093.uniformBoolMeasure`, `bernoulliProductMeasure`: shared equiprobable
  Bernoulli product space.

## Source correspondence

Corresponds to `version5_arxiv.tex` (`arXiv:2303.13093v1`):
- Definition 1 (`lines 161–163`): `IsTypeIISaddle`, `isTypeIISaddle_def`, `isTypeIISaddle_iff`,
  `isTypeIISaddle_id_iff`.
- Eq. (3) (`line 158`) & Eq. (4) (`line 169`): `linearizedSGDIterate`, `linearizedSGDIterate_zero`,
  `linearizedSGDIterate_succ`, `linearizedSGDIterate_sub_eq_operatorCocycle`,
  `projectedSGDIterate`, `projectedSGDIterate_zero`, `projectedSGDIterate_succ`,
  `projectedSGDIterate_eq_linearized`.
- Definition 2 (`lines 191–195`): `IsProbabilisticallyStable`, `isProbabilisticallyStable_def`,
  `isProbabilisticallyStable_iff`, `isProbabilisticallyStable_iff_measureReal_norm`,
  `isProbabilisticallyStable_iff_measureReal_lt`.
- Definition 3 (`\label{def:2}`, `lines 197–200`) & moment-to-probability implication (`line 254`):
  `IsLpStable`, `isLpStable_def`, `isLpStable_iff`, `isLpStable_iff_bochner`,
  `IsLpStable.isProbabilisticallyStable`.
- Eq. (10) (`line 278`): `maximalLyapunovExponent`, `maximalLyapunovExponent_def`,
  `integral_log_norm_cocycle_apply_div_le`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2303_13093

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### 1. Type-II Saddle Points (Definition 1) -/

section TypeIISaddle

variable {E χ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace χ]

/-- **Definition 1 (Type-II saddle point).** Given a per-sample loss `ℓ : E → χ → ℝ`, a data
distribution `μ : Measure χ`, and an orthogonal projection `P : E →L[ℝ] E` onto the non-positive
eigenspace of the expected Hessian at `θ`, the parameter `θ` is a *Type-II saddle* if:
1. `P (gradient (fun θ' ↦ ℓ θ' x) θ) = 0` for all `x : χ` (zero projected gradient noise at `θ`),
2. `¬ IsLocalMin (fun θ' ↦ ∫ x, ℓ θ' x ∂μ) θ` (`θ` is not a local minimum of the expected loss). -/
def IsTypeIISaddle (ℓ : E → χ → ℝ) (μ : Measure χ) (P : E →L[ℝ] E) (θ : E) : Prop :=
  (∀ x : χ, P (gradient (fun θ' ↦ ℓ θ' x) θ) = 0) ∧
    ¬ IsLocalMin (fun θ' ↦ ∫ x, ℓ θ' x ∂μ) θ

/-- Definitional expansion of `IsTypeIISaddle`. -/
lemma isTypeIISaddle_def (ℓ : E → χ → ℝ) (μ : Measure χ) (P : E →L[ℝ] E) (θ : E) :
    IsTypeIISaddle ℓ μ P θ =
      ((∀ x : χ, P (gradient (fun θ' ↦ ℓ θ' x) θ) = 0) ∧
        ¬ IsLocalMin (fun θ' ↦ ∫ x, ℓ θ' x ∂μ) θ) := rfl

/-- Characterization of `IsTypeIISaddle`. -/
@[simp, grind =]
lemma isTypeIISaddle_iff {ℓ : E → χ → ℝ} {μ : Measure χ} {P : E →L[ℝ] E} {θ : E} :
    IsTypeIISaddle ℓ μ P θ ↔
      (∀ x : χ, P (gradient (fun θ' ↦ ℓ θ' x) θ) = 0) ∧
        ¬ IsLocalMin (fun θ' ↦ ∫ x, ℓ θ' x ∂μ) θ := Iff.rfl

/-- Full-space Type-II saddle characterization (`P = id`, recovering Eq. (3)): `θ` is a Type-II
saddle with respect to `ContinuousLinearMap.id ℝ E` iff `gradient (fun θ' ↦ ℓ θ' x) θ = 0` for
every sample `x` and `θ` is not a local minimum of the expected loss. -/
theorem isTypeIISaddle_id_iff {ℓ : E → χ → ℝ} {μ : Measure χ} {θ : E} :
    IsTypeIISaddle ℓ μ (ContinuousLinearMap.id ℝ E) θ ↔
      (∀ x : χ, gradient (fun θ' ↦ ℓ θ' x) θ = 0) ∧
        ¬ IsLocalMin (fun θ' ↦ ∫ x, ℓ θ' x ∂μ) θ := by
  simp [isTypeIISaddle_iff]

end TypeIISaddle

/-! ### 2. Linearized and Projected SGD Dynamics (Eqs. (3)–(4)) -/

section LinearizedSGD

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Linearized SGD dynamics around a stationary point `θ_star` (Eq. (3)).** Given a learning
rate `λ : ℝ`, a sequence of random step Hessians `H_hat : ℕ → Ω → E →L[ℝ] E`, and an initial
parameter `θ₀ : E`, the linearized SGD sequence `θ_t` satisfies `θ₀(ω) = θ₀` and
`θ_{t+1}(ω) = θ_t(ω) - λ • H_hat t ω (θ_t(ω) - θ_star)`. -/
def linearizedSGDIterate (lam : ℝ) (H_hat : ℕ → Ω → E →L[ℝ] E) (θ_star θ₀ : E) :
    ℕ → Ω → E
  | 0, _ => θ₀
  | t + 1, ω =>
      let prev := linearizedSGDIterate lam H_hat θ_star θ₀ t ω
      prev - lam • H_hat t ω (prev - θ_star)

/-- At `t = 0`, `linearizedSGDIterate` equals the initial parameter `θ₀`. -/
@[simp, grind =]
lemma linearizedSGDIterate_zero (lam : ℝ) (H_hat : ℕ → Ω → E →L[ℝ] E) (θ_star θ₀ : E) (ω : Ω) :
    linearizedSGDIterate lam H_hat θ_star θ₀ 0 ω = θ₀ := rfl

/-- One-step recursion for `linearizedSGDIterate`. -/
@[simp, grind =]
lemma linearizedSGDIterate_succ (lam : ℝ) (H_hat : ℕ → Ω → E →L[ℝ] E) (θ_star θ₀ : E)
    (t : ℕ) (ω : Ω) :
    linearizedSGDIterate lam H_hat θ_star θ₀ (t + 1) ω =
      linearizedSGDIterate lam H_hat θ_star θ₀ t ω -
        lam • H_hat t ω (linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star) := rfl

/-- Centered one-step multiplicative recursion
`θ_{t+1} - θ_star = (I - λ H_hat t) (θ_t - θ_star)`. -/
theorem linearizedSGDIterate_sub_succ (lam : ℝ) (H_hat : ℕ → Ω → E →L[ℝ] E) (θ_star θ₀ : E)
    (t : ℕ) (ω : Ω) :
    linearizedSGDIterate lam H_hat θ_star θ₀ (t + 1) ω - θ_star =
      (ContinuousLinearMap.id ℝ E - lam • H_hat t ω)
        (linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star) := by
  simp only [linearizedSGDIterate_succ, sub_apply, ContinuousLinearMap.id_apply, smul_apply]
  abel

/-- **Cocycle product representation (Eq. (9))**: when the step operators `I - λ H_hat t` are
given by an invertible operator sequence `A : Ω → E ≃L[ℝ] E` along a shift `T : Ω → Ω` with
`(A (T^[t] ω) : E →L[ℝ] E) = I - λ H_hat t ω`, the deviation `θ_t(ω) - θ_star` equals
`operatorCocycle T A t ω (θ₀ - θ_star)`. -/
theorem linearizedSGDIterate_sub_eq_operatorCocycle {T : Ω → Ω} (A : Ω → E ≃L[ℝ] E)
    (lam : ℝ) (H_hat : ℕ → Ω → E →L[ℝ] E)
    (hstep : ∀ t ω, (A (T^[t] ω) : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E - lam • H_hat t ω)
    (θ_star θ₀ : E) (t : ℕ) (ω : Ω) :
    linearizedSGDIterate lam H_hat θ_star θ₀ t ω - θ_star =
      operatorCocycle T A t ω (θ₀ - θ_star) := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [linearizedSGDIterate_sub_succ, ih, operatorCocycle_succ, ContinuousLinearMap.comp_apply,
      hstep k ω]

/-- **Projected linearized SGD dynamics (Eq. (4)).** Given an orthogonal projection `P : E →L[ℝ] E`,
`Pθ_{t+1} = Pθ_t - λ • P (H_hat t (P (θ_t - θ_star)))`, modeling the low-rank subspace dynamics
induced by parameter symmetries (`P = P^T`). -/
def projectedSGDIterate (P : E →L[ℝ] E) (lam : ℝ) (H_hat : ℕ → Ω → E →L[ℝ] E)
    (θ_star θ₀ : E) : ℕ → Ω → E
  | 0, _ => P θ₀
  | t + 1, ω =>
      let prev := projectedSGDIterate P lam H_hat θ_star θ₀ t ω
      prev - lam • P (H_hat t ω (prev - P θ_star))

/-- At `t = 0`, `projectedSGDIterate` equals `P θ₀`. -/
@[simp, grind =]
lemma projectedSGDIterate_zero (P : E →L[ℝ] E) (lam : ℝ) (H_hat : ℕ → Ω → E →L[ℝ] E)
    (θ_star θ₀ : E) (ω : Ω) :
    projectedSGDIterate P lam H_hat θ_star θ₀ 0 ω = P θ₀ := rfl

/-- One-step recursion for `projectedSGDIterate`. -/
@[simp, grind =]
lemma projectedSGDIterate_succ (P : E →L[ℝ] E) (lam : ℝ) (H_hat : ℕ → Ω → E →L[ℝ] E)
    (θ_star θ₀ : E) (t : ℕ) (ω : Ω) :
    projectedSGDIterate P lam H_hat θ_star θ₀ (t + 1) ω =
      projectedSGDIterate P lam H_hat θ_star θ₀ t ω -
        lam • P (H_hat t ω (projectedSGDIterate P lam H_hat θ_star θ₀ t ω - P θ_star)) := rfl

/-- **Reduction of Eq. (4) to Eq. (3)**: `projectedSGDIterate P lam H_hat θ_star θ₀` coincides
at every step with `linearizedSGDIterate` initialized at `P θ₀` around `P θ_star` with projected
Hessian `fun t ω ↦ P.comp ((H_hat t ω).comp P)`. -/
theorem projectedSGDIterate_eq_linearized (P : E →L[ℝ] E) (hP : IsIdempotentElem P)
    (lam : ℝ) (H_hat : ℕ → Ω → E →L[ℝ] E) (θ_star θ₀ : E) (t : ℕ) (ω : Ω) :
    projectedSGDIterate P lam H_hat θ_star θ₀ t ω =
      linearizedSGDIterate lam (fun k ω' ↦ P.comp ((H_hat k ω').comp P))
        (P θ_star) (P θ₀) t ω := by
  have hP_apply : ∀ x, P (P x) = P x := fun x ↦ congrFun (congrArg DFunLike.coe hP) x
  have hmem : ∀ k, P (projectedSGDIterate P lam H_hat θ_star θ₀ k ω) =
      projectedSGDIterate P lam H_hat θ_star θ₀ k ω := by
    intro k
    induction k with
    | zero => exact hP_apply θ₀
    | succ m ih_m =>
      simp only [projectedSGDIterate_succ, map_sub, map_smul, hP_apply, ih_m]
  induction t with
  | zero => rfl
  | succ k ih =>
    simp only [projectedSGDIterate_succ, linearizedSGDIterate_succ,
      ContinuousLinearMap.comp_apply, map_sub, hP_apply]
    rw [← ih, hmem k]

end LinearizedSGD

/-! ### 3. Probabilistic Stability and $L_p$-Norm Stability (Definitions 2 & 3) -/

section StabilityDefinitions

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]

/-- **Definition 2 (Probabilistic stability).** A sequence of random parameters `θ : ℕ → Ω → E`
is *probabilistically stable* at a deterministic vector `θ_star : E` under `P : Measure Ω` if
`θ_t →_p θ_star` as `t → ∞`, formalized via `MeasureTheory.TendstoInMeasure`. -/
def IsProbabilisticallyStable (P : Measure Ω) (θ : ℕ → Ω → E) (θ_star : E) : Prop :=
  TendstoInMeasure P θ atTop (fun _ ↦ θ_star)

/-- Definitional expansion of `IsProbabilisticallyStable`. -/
lemma isProbabilisticallyStable_def (P : Measure Ω) (θ : ℕ → Ω → E) (θ_star : E) :
    IsProbabilisticallyStable P θ θ_star = TendstoInMeasure P θ atTop (fun _ ↦ θ_star) := rfl

/-- Characterization of `IsProbabilisticallyStable` via tail probabilities
`P {ω | ε ≤ ‖θ t ω - θ_star‖} → 0` for every `ε > 0`. -/
@[simp, grind =]
lemma isProbabilisticallyStable_iff {P : Measure Ω} {θ : ℕ → Ω → E} {θ_star : E} :
    IsProbabilisticallyStable P θ θ_star ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun t ↦ P {ω | ε ≤ ‖θ t ω - θ_star‖}) atTop (𝓝 0) :=
  tendstoInMeasure_iff_norm

/-- On a finite measure space (in particular a probability space), `IsProbabilisticallyStable`
holds iff `P.real {ω | ε ≤ ‖θ t ω - θ_star‖} → 0` for all `ε > 0`. -/
theorem isProbabilisticallyStable_iff_measureReal_norm {P : Measure Ω} [IsFiniteMeasure P]
    {θ : ℕ → Ω → E} {θ_star : E} :
    IsProbabilisticallyStable P θ θ_star ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun t ↦ P.real {ω | ε ≤ ‖θ t ω - θ_star‖}) atTop (𝓝 0) :=
  tendstoInMeasure_iff_measureReal_norm

/-- Strict-inequality tail probability form matching `lim_{t→∞} P(‖θ_t - θ^*‖ > ε) = 0`: on a
probability space, `IsProbabilisticallyStable P θ θ_star` holds iff
`P.real {ω | ε < ‖θ t ω - θ_star‖} → 0` for every `ε > 0`. -/
theorem isProbabilisticallyStable_iff_measureReal_lt {P : Measure Ω} [IsFiniteMeasure P]
    {θ : ℕ → Ω → E} {θ_star : E} :
    IsProbabilisticallyStable P θ θ_star ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun t ↦ P.real {ω | ε < ‖θ t ω - θ_star‖}) atTop (𝓝 0) := by
  rw [isProbabilisticallyStable_iff_measureReal_norm]
  constructor
  · intro h ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun t ↦ ?_) (h ε hε)
    exact measureReal_mono fun _ (hx : ε < ‖θ t _ - θ_star‖) ↦ hx.le
  · intro h ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun t ↦ ?_) (h (ε / 2) (half_pos hε))
    exact measureReal_mono fun _ (hx : ε ≤ ‖θ t _ - θ_star‖) ↦ lt_of_lt_of_le (half_lt_self hε) hx

/-- **Definition 3 (`\label{def:2}`, $L_p$-norm stability).** For `p : ℝ`, a sequence of random
parameters `θ : ℕ → Ω → E` is *$L_p$-norm stable* at `θ_star : E` under `P : Measure Ω` if
`lim_{t → ∞} E[‖θ_t - θ_star‖^p] = 0`, formalized with the extended Lebesgue integral `lintegral`
so that non-integrable (infinite-$p$-th-moment) iterates are never totalized to `0`. -/
def IsLpStable (P : Measure Ω) (p : ℝ) (θ : ℕ → Ω → E) (θ_star : E) : Prop :=
  Tendsto (fun t ↦ ∫⁻ ω, ‖θ t ω - θ_star‖ₑ ^ p ∂P) atTop (𝓝 0)

/-- Definitional expansion of `IsLpStable`. -/
lemma isLpStable_def (P : Measure Ω) (p : ℝ) (θ : ℕ → Ω → E) (θ_star : E) :
    IsLpStable P p θ θ_star =
      Tendsto (fun t ↦ ∫⁻ ω, ‖θ t ω - θ_star‖ₑ ^ p ∂P) atTop (𝓝 0) := rfl

/-- Characterization of `IsLpStable`. -/
@[simp, grind =]
lemma isLpStable_iff {P : Measure Ω} {p : ℝ} {θ : ℕ → Ω → E} {θ_star : E} :
    IsLpStable P p θ θ_star ↔
      Tendsto (fun t ↦ ∫⁻ ω, ‖θ t ω - θ_star‖ₑ ^ p ∂P) atTop (𝓝 0) := Iff.rfl

/-- **Bochner-integral characterization of `IsLpStable`**: for `p > 0` and strongly measurable
iterates, `IsLpStable P p θ θ_star` holds if and only if `‖θ t - θ_star‖ ^ p` is eventually
`P`-integrable and its Bochner integral converges to `0`. -/
theorem isLpStable_iff_bochner {P : Measure Ω} {p : ℝ} (hp : 0 < p)
    {θ : ℕ → Ω → E} {θ_star : E} (hmeas : ∀ t, AEStronglyMeasurable (θ t) P) :
    IsLpStable P p θ θ_star ↔
      (∀ᶠ t in atTop, Integrable (fun ω ↦ ‖θ t ω - θ_star‖ ^ p) P) ∧
        Tendsto (fun t ↦ ∫ ω, ‖θ t ω - θ_star‖ ^ p ∂P) atTop (𝓝 0) := by
  have hnorm_meas : ∀ t, AEStronglyMeasurable (fun ω ↦ ‖θ t ω - θ_star‖ ^ p) P := fun t ↦
    (Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable
      ((hmeas t).sub aestronglyMeasurable_const).norm
  have hlint_eq : ∀ t,
      (∫⁻ ω, ‖θ t ω - θ_star‖ₑ ^ p ∂P) = ∫⁻ ω, ENNReal.ofReal (‖θ t ω - θ_star‖ ^ p) ∂P := by
    intro t
    refine lintegral_congr fun ω ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  have henorm_eq : ∀ t ω, ‖‖θ t ω - θ_star‖ ^ p‖ₑ = ‖θ t ω - θ_star‖ₑ ^ p := fun t ω ↦ by
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) p),
      ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  constructor
  · intro hLp
    have hfin : ∀ᶠ t in atTop, ∫⁻ ω, ‖θ t ω - θ_star‖ₑ ^ p ∂P < ⊤ :=
      hLp.eventually (Iio_mem_nhds ENNReal.zero_lt_top)
    have hint : ∀ᶠ t in atTop, Integrable (fun ω ↦ ‖θ t ω - θ_star‖ ^ p) P := by
      filter_upwards [hfin] with t ht
      refine ⟨hnorm_meas t, ?_⟩
      change ∫⁻ ω, ‖‖θ t ω - θ_star‖ ^ p‖ₑ ∂P < ⊤
      simpa only [henorm_eq] using ht
    refine ⟨hint, ?_⟩
    have htoReal : Tendsto (fun t ↦ (∫⁻ ω, ‖θ t ω - θ_star‖ₑ ^ p ∂P).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hLp
    refine htoReal.congr' ?_
    filter_upwards [hint] with t ht
    rw [hlint_eq t, ← ofReal_integral_eq_lintegral_ofReal ht
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (norm_nonneg _) p),
      ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) p)]
  · rintro ⟨hint, hboch⟩
    rw [isLpStable_iff]
    have hofReal :
        Tendsto (fun t ↦ ENNReal.ofReal (∫ ω, ‖θ t ω - θ_star‖ ^ p ∂P)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hboch
    refine hofReal.congr' ?_
    filter_upwards [hint] with t ht
    rw [ofReal_integral_eq_lintegral_ofReal ht
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (norm_nonneg _) p), hlint_eq t]

/-- **Moment stability implies probabilistic stability (Section 4.3, line 254).** For any `p > 0`
and strongly measurable iterates `θ t`, `IsLpStable P p θ θ_star` implies
`IsProbabilisticallyStable P θ θ_star` by Markov's inequality, without any extraneous
integrability guard. -/
theorem IsLpStable.isProbabilisticallyStable {P : Measure Ω} {p : ℝ} (hp : 0 < p)
    {θ : ℕ → Ω → E} {θ_star : E}
    (hmeas : ∀ t, AEStronglyMeasurable (θ t) P)
    (hLp : IsLpStable P p θ θ_star) :
    IsProbabilisticallyStable P θ θ_star := by
  rw [isProbabilisticallyStable_iff]
  intro ε hε
  let c : ℝ≥0∞ := ENNReal.ofReal ε ^ p
  have hc_pos : 0 < c := ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hε) ENNReal.ofReal_ne_top
  have hc_ne_top : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  have hbound : ∀ t,
      P {ω | ε ≤ ‖θ t ω - θ_star‖} ≤ (∫⁻ ω, ‖θ t ω - θ_star‖ₑ ^ p ∂P) / c := by
    intro t
    have hsub : {ω | ε ≤ ‖θ t ω - θ_star‖} ⊆ {ω | c ≤ ‖θ t ω - θ_star‖ₑ ^ p} := by
      intro ω hω
      change ENNReal.ofReal ε ^ p ≤ ‖θ t ω - θ_star‖ₑ ^ p
      rw [← ofReal_norm]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hω) hp.le
    have hae : AEMeasurable (fun ω ↦ ‖θ t ω - θ_star‖ₑ ^ p) P :=
      ((hmeas t).sub aestronglyMeasurable_const).eNorm.pow_const p
    have hmarkov : c * P {ω | c ≤ ‖θ t ω - θ_star‖ₑ ^ p} ≤ ∫⁻ ω, ‖θ t ω - θ_star‖ₑ ^ p ∂P :=
      mul_meas_ge_le_lintegral₀ hae c
    have hle_div : P {ω | c ≤ ‖θ t ω - θ_star‖ₑ ^ p} ≤ (∫⁻ ω, ‖θ t ω - θ_star‖ₑ ^ p ∂P) / c :=
      (ENNReal.le_div_iff_mul_le (Or.inl hc_pos.ne') (Or.inl hc_ne_top)).mpr (by
        rwa [mul_comm])
    exact (measure_mono hsub).trans hle_div
  have htend : Tendsto (fun t ↦ (∫⁻ ω, ‖θ t ω - θ_star‖ₑ ^ p ∂P) / c) atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) / c = 0 := ENNReal.zero_div
    rw [← h0]
    exact ENNReal.Tendsto.div_const hLp (Or.inr hc_pos.ne')
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend (fun _ ↦ zero_le) hbound

end StabilityDefinitions

/-! ### 4. Maximal Lyapunov Exponent of Linearized SGD (Eq. (10)) -/

section MaximalLyapunovExponent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  {mCLE : MeasurableSpace (E ≃L[ℝ] E)}

/-- **Maximal Lyapunov exponent $\Lambda$ (Eq. (10)).** Given a probability distribution `Q` on
invertible step operators `E ≃L[ℝ] E` (representing $A_t = I - \lambda \hat{H}_t$), the maximal
Lyapunov exponent of the i.i.d. random product cocycle over the canonical Bernoulli shift is the
subadditive asymptotic constant of `logOperatorCocycle` under `Measure.infinitePi (fun _ ↦ Q)`. -/
noncomputable def maximalLyapunovExponent (Q : Measure (E ≃L[ℝ] E)) : ℝ :=
  subadditiveConstant
    (logOperatorCocycle (TauCeti.Probability.shift (E ≃L[ℝ] E)) (fun x ↦ x 0))
    (Measure.infinitePi fun _ : ℕ ↦ Q)

omit [Nontrivial E] in
/-- Definitional expansion of `maximalLyapunovExponent`. -/
lemma maximalLyapunovExponent_def (Q : Measure (E ≃L[ℝ] E)) :
    maximalLyapunovExponent Q =
      subadditiveConstant
        (logOperatorCocycle (TauCeti.Probability.shift (E ≃L[ℝ] E)) (fun x ↦ x 0))
        (Measure.infinitePi fun _ : ℕ ↦ Q) := rfl

omit mCLE in
/-- Directional log-growth along any nonzero initial displacement `w₀ = θ₀ - θ_star ≠ 0` is
bounded above at every horizon `t ≥ 1` by the normalized expected log operator norm
`(∫ x, logOperatorCocycle shift (fun y ↦ y 0) t x ∂P) / t`. -/
theorem integral_log_norm_cocycle_apply_div_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → Ω} {A : Ω → E ≃L[ℝ] E}
    (hint_log : ∀ t, Integrable (logOperatorCocycle T A t) P)
    {w₀ : E} (hw₀ : w₀ ≠ 0) {t : ℕ}
    (hint_dir : Integrable (fun ω ↦ Real.log (‖operatorCocycle T A t ω w₀‖ / ‖w₀‖)) P) :
    (∫ ω, Real.log (‖operatorCocycle T A t ω w₀‖ / ‖w₀‖) ∂P) / (t : ℝ) ≤
      (∫ ω, logOperatorCocycle T A t ω ∂P) / (t : ℝ) := by
  by_cases ht : t = 0
  · subst ht; simp
  · have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
    refine div_le_div_of_nonneg_right ?_ ht_pos.le
    refine integral_mono hint_dir (hint_log t) fun ω ↦ ?_
    have hnorm_pos : 0 < ‖operatorCocycle T A t ω w₀‖ :=
      (linearEquivCocycle T A t ω).map_ne_zero_iff.mpr hw₀ |> norm_pos_iff.mpr
    have hdiv_pos : 0 < ‖operatorCocycle T A t ω w₀‖ / ‖w₀‖ :=
      div_pos hnorm_pos (norm_pos_iff.mpr hw₀)
    have hle : ‖operatorCocycle T A t ω w₀‖ / ‖w₀‖ ≤ ‖operatorCocycle T A t ω‖ :=
      (div_le_iff₀ (norm_pos_iff.mpr hw₀)).mpr
        ((operatorCocycle T A t ω).le_opNorm w₀)
    exact Real.log_le_log hdiv_pos hle

end MaximalLyapunovExponent

/-! ### 5. Shared Equiprobable Bernoulli Probability Space -/

section BernoulliSpace

/-- Equiprobable probability measure on `Bool`, assigning mass `1 / 2` to `true` and `false`. -/
noncomputable def uniformBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Definitional expansion of `uniformBoolMeasure`. -/
lemma uniformBoolMeasure_def :
    uniformBoolMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := rfl

@[simp, grind =]
lemma uniformBoolMeasure_singleton_true : uniformBoolMeasure {true} = 1 / 2 := by
  simp [uniformBoolMeasure_def]

@[simp, grind =]
lemma uniformBoolMeasure_singleton_false : uniformBoolMeasure {false} = 1 / 2 := by
  simp [uniformBoolMeasure_def]

instance instIsProbabilityMeasureUniformBoolMeasure : IsProbabilityMeasure uniformBoolMeasure where
  measure_univ := by
    simp [uniformBoolMeasure_def, ENNReal.inv_two_add_inv_two]

/-- Expectation under `uniformBoolMeasure` equals `(1 / 2) * (f true + f false)`. -/
@[simp, grind =]
lemma integral_uniformBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂uniformBoolMeasure = (1 / 2) * (f true + f false) := by
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [uniformBoolMeasure_def, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_div]
  ring

/-- Independent equiprobable Bernoulli product measure on `ℕ → Bool`. -/
noncomputable def bernoulliProductMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformBoolMeasure

/-- Definitional expansion of `bernoulliProductMeasure`. -/
lemma bernoulliProductMeasure_def :
    bernoulliProductMeasure = Measure.infinitePi fun _ : ℕ ↦ uniformBoolMeasure := rfl

instance instIsProbabilityMeasureBernoulliProductMeasure :
    IsProbabilityMeasure bernoulliProductMeasure := by
  unfold bernoulliProductMeasure
  infer_instance

end BernoulliSpace

end Papers.arxiv_2303_13093
