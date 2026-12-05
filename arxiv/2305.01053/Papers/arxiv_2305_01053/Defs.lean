module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gokberk Yaylali, Dionysios S. Kalogerias,
   "Robust and Reliable Stochastic Resource Allocation via Tail Waterfilling", arXiv:2305.01053
   (v1), https://arxiv.org/abs/2305.01053, DOI:
   https://doi.org/10.1109/SPAWC53906.2023.10304463. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# System Model and Primal-Dual Problem Definitions

This module formalizes the core mathematical objects of Sections II
and III, Equations (1)–(10), of Gokberk Yaylali and Dionysios S.
Kalogerias, *"Robust and Reliable Stochastic Resource Allocation via Tail Waterfilling"*
(`arXiv:2305.01053v1`).

We model an $n$-terminal parallel point-to-point fading channel over a probability space
$(\Omega, \mathcal{F}, \mathbb{P})$ with channel fading vector $\boldsymbol{h} : \Omega \to
\mathbb{R}^n$, instantaneous logarithmic rate $r_i(p_i, h_i) = \log(1 + h_i p_i / \sigma_i^2)$
(Equation 1), admissible nonnegative integrable resource allocation policies
$\boldsymbol{p} : \mathbb{R}^n \to \mathbb{R}_{\ge 0}^n$, the ergodic risk-neutral allocation
program (Equation 2), the Conditional Value-at-Risk functional $\mathrm{CV@R}^\alpha[z]$ and its
reflected reward counterpart $-\mathrm{CV@R}^\alpha[-z]$ (Equations 3 and 5), the risk-aware
primal program and its auxiliary-$t$ reformulation (Equations 6 and 7), Slater constraint
qualification, and the Lagrangian, dual function, and dual optimization problem (Equations 8–10).

## Main declarations

- `Papers.arxiv_2305_01053.channelRate`: Per-user instantaneous rate
  $r_i(p_i, h_i) = \log(1 + h_i p_i / \sigma_i^2)$ (Equation 1).
- `Papers.arxiv_2305_01053.IsAdmissiblePolicy`: Nonnegative Borel-integrable resource allocation
  policy $\boldsymbol{p} : \mathbb{R}^n \to \mathbb{R}^n$.
- `Papers.arxiv_2305_01053.expectedPolicyVec`, `Papers.arxiv_2305_01053.meanPowerL1Norm`:
  Expected power vector $\mathbb{E}[\boldsymbol{p}(\boldsymbol{h})]$ and its $\ell^1$ norm
  $\|\mathbb{E}[\boldsymbol{p}(\boldsymbol{h})]\|_1$.
- `Papers.arxiv_2305_01053.IsRiskNeutralFeasible`,
  `Papers.arxiv_2305_01053.riskNeutralPrimalOptVal`: Ergodic risk-neutral resource allocation
  problem (Equation 2).
- `Papers.arxiv_2305_01053.cvarAuxObj`, `Papers.arxiv_2305_01053.cvar`: Rockafellar–Uryasev
  auxiliary objective and Conditional Value-at-Risk $\mathrm{CV@R}^\alpha[z]$ (Equation 3).
- `Papers.arxiv_2305_01053.rewardCVaRAuxObj`, `Papers.arxiv_2305_01053.rewardCVaR`: Reflected
  reward-tail CVaR $-\mathrm{CV@R}^\alpha[-z]$ and auxiliary objective (Equation 5).
- `Papers.arxiv_2305_01053.IsRiskAwareFeasible`,
  `Papers.arxiv_2305_01053.riskAwarePrimalOptVal`: Risk-aware resource allocation problem
  (Equation 6).
- `Papers.arxiv_2305_01053.IsExpandedRiskAwareFeasible`,
  `Papers.arxiv_2305_01053.expandedRiskAwarePrimalOptVal`: Auxiliary-$t$ risk-aware resource
  allocation problem (Equation 7).
- `Papers.arxiv_2305_01053.HasSlaterCondition`,
  `Papers.arxiv_2305_01053.HasExpandedSlaterCondition`: Slater strict feasibility conditions for
  Problems (6) and (7).
- `Papers.arxiv_2305_01053.lagrangian`, `Papers.arxiv_2305_01053.dualFunction`,
  `Papers.arxiv_2305_01053.dualOptVal`: Lagrangian $\mathcal{L}$, dual function $D(\Lambda, \mu)$,
  and dual optimal value $D^*$ (Equations 8–10).
- `Papers.arxiv_2305_01053.IsRateSubproblemMaximizer`,
  `Papers.arxiv_2305_01053.PrimalDualIterate`: Rate-utility subproblem maximizer predicate
  (Equation 18) and primal-dual iterate state of Algorithm 1.

## Source correspondence

- Equation (1) (`main.tex:114-116`): `channelRate`, `channelRateVec`, `channelRate_nonneg`,
  `concaveOn_channelRate`, `integrable_channelRate`.
- `\label{eq:primal_riskneutral}` (Equation 2, `main.tex:118-125`): `IsRiskNeutralFeasible`,
  `riskNeutralPrimalOptVal`.
- Equation (3) (`main.tex:131-133`): `cvarAuxObj`, `cvar`.
- `\label{CV@R_sup}` (Equation 5, `main.tex:146-148`): `rewardCVaRAuxObj`, `rewardCVaR`.
- `\label{eq:primal_riskaware}` (Equation 6, `main.tex:152-159`): `IsRiskAwareFeasible`,
  `riskAwarePrimalOptVal`.
- `\label{eq:primal_riskaware_2}` (Equation 7, `main.tex:162-169`): `IsExpandedRiskAwareFeasible`,
  `expandedRiskAwarePrimalOptVal`.
- Section II (`main.tex:204`): `HasSlaterCondition`, `HasExpandedSlaterCondition`.
- Equation (8) (`main.tex:213-221`): `lagrangian`.
- `\label{dual_function}` (Equation 9, `main.tex:223-225`): `dualFunction`.
- `\label{dual}` (Equation 10, `main.tex:227-232`): `IsDualFeasible`, `dualOptVal`.
- `\label{eq:x_general}` (Equation 18, `main.tex:402-406`): `IsRateSubproblemMaximizer`.
- `\label{alg:gen_alg}` (Algorithm 1, `main.tex:447-465`): `PrimalDualIterate`.

## Implementation notes

Extended-real (`EReal`) optimal values are used for `riskNeutralPrimalOptVal`,
`riskAwarePrimalOptVal`, `expandedRiskAwarePrimalOptVal`, `dualFunction`, and `dualOptVal` so
that unbounded subproblems (such as $\Lambda \ne \boldsymbol{w}$ in weighted sumrate,
Section IV-D) evaluate faithfully to $\top$ rather than a totalized real zero.
-/

public section

namespace Papers.arxiv_2305_01053

open MeasureTheory BigOperators

/-! ### Instantaneous Channel Rate and Admissible Policies -/

/-- Instantaneous logarithmic communication rate for a link with noise variance $\sigma^2$,
allocated power $p$, and channel fading realization $h$:
$$r(p, h) = \log\left(1 + \frac{h p}{\sigma^2}\right).$$ -/
noncomputable def channelRate (σSq p h : ℝ) : ℝ :=
  Real.log (1 + h * p / σSq)

theorem channelRate_def (σSq p h : ℝ) :
    channelRate σSq p h = Real.log (1 + h * p / σSq) := by
  rfl

@[simp, grind =]
theorem channelRate_apply (σSq p h : ℝ) :
    channelRate σSq p h = Real.log (1 + h * p / σSq) := by
  rfl

/-- Elementwise instantaneous rate vector $\boldsymbol{r}(\boldsymbol{p}, \boldsymbol{h}) \in
\mathbb{R}^n$ across $n$ parallel channels. -/
noncomputable def channelRateVec {n : ℕ} (σSq pv hv : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ channelRate (σSq i) (pv i) (hv i)

theorem channelRateVec_def {n : ℕ} (σSq pv hv : Fin n → ℝ) :
    channelRateVec σSq pv hv = fun i ↦ channelRate (σSq i) (pv i) (hv i) := by
  rfl

@[simp, grind =]
theorem channelRateVec_apply {n : ℕ} (σSq pv hv : Fin n → ℝ) (i : Fin n) :
    channelRateVec σSq pv hv i = channelRate (σSq i) (pv i) (hv i) := by
  rfl

/-- Zero allocated power yields zero instantaneous channel rate. -/
theorem channelRate_zero_left (σSq h : ℝ) : channelRate σSq 0 h = 0 := by
  simp

/-- Zero channel fading gain yields zero instantaneous channel rate. -/
theorem channelRate_zero_right (σSq p : ℝ) : channelRate σSq p 0 = 0 := by
  simp

/-- For $\sigma^2 > 0$, $p \ge 0$, and $h \ge 0$, the instantaneous channel rate is nonnegative. -/
theorem channelRate_nonneg {σSq p h : ℝ} (hσ : 0 < σSq) (hp : 0 ≤ p) (hh : 0 ≤ h) :
    0 ≤ channelRate σSq p h := by
  rw [channelRate_apply]
  exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))

/-- Monotonicity of `channelRate` with respect to allocated power $p \ge 0$. -/
theorem channelRate_mono_power {σSq p₁ p₂ h : ℝ}
    (hσ : 0 < σSq) (hh : 0 ≤ h) (hp₁ : 0 ≤ p₁) (hp : p₁ ≤ p₂) :
    channelRate σSq p₁ h ≤ channelRate σSq p₂ h := by
  rw [channelRate_apply, channelRate_apply]
  apply Real.log_le_log (by positivity)
  have hmul : h * p₁ ≤ h * p₂ := mul_le_mul_of_nonneg_left hp hh
  exact add_le_add_right (div_le_div_of_nonneg_right hmul hσ.le) 1

/-- Pointwise linear growth bound $\log(1 + h p / \sigma^2) \le h + p / \sigma^2$ for
$\sigma^2 > 0$, $p \ge 0$, and $h \ge 0$, ensuring integrability of rates under integrable fading
and power. -/
theorem channelRate_le_add_div {σSq p h : ℝ} (hσ : 0 < σSq) (hp : 0 ≤ p) (hh : 0 ≤ h) :
    channelRate σSq p h ≤ h + p / σSq := by
  rw [channelRate_apply]
  have h1 : 1 + h * p / σSq ≤ (1 + h) * (1 + p / σSq) := by
    have hnonneg : 0 ≤ h + p / σSq := by positivity
    have hrew : (1 + h) * (1 + p / σSq) = (1 + h * p / σSq) + (h + p / σSq) := by ring
    linarith
  have hlog : Real.log (1 + h * p / σSq) ≤ Real.log ((1 + h) * (1 + p / σSq)) :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (by positivity)] at hlog
  have hlog_h : Real.log (1 + h) ≤ h := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + h)]
  have hlog_p : Real.log (1 + p / σSq) ≤ p / σSq := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + p / σSq)]
  linarith

/-- Concavity of the instantaneous rate $p \mapsto \log(1 + h p / \sigma^2)$ on $[0, \infty)$. -/
theorem concaveOn_channelRate {σSq h : ℝ} (hσ : 0 < σSq) (hh : 0 ≤ h) :
    ConcaveOn ℝ (Set.Ici 0) (fun p ↦ channelRate σSq p h) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_Ici] at hx hy
  simp only [smul_eq_mul, channelRate_apply]
  set ux := 1 + h * x / σSq
  set uy := 1 + h * y / σSq
  set uw := 1 + h * (a * x + b * y) / σSq
  have hux : 0 < ux := by positivity
  have huy : 0 < uy := by positivity
  have huw : 0 < uw := by positivity
  have hlin : uw = a * ux + b * uy := by
    calc uw = (a + b) + h * (a * x + b * y) / σSq := by dsimp [uw]; rw [hab]
      _ = a * ux + b * uy := by dsimp [ux, uy]; ring
  have h1 : Real.log ux - Real.log uw ≤ ux / uw - 1 := by
    rw [← Real.log_div hux.ne' huw.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hux huw)
  have h2 : Real.log uy - Real.log uw ≤ uy / uw - 1 := by
    rw [← Real.log_div huy.ne' huw.ne']
    exact Real.log_le_sub_one_of_pos (div_pos huy huw)
  have ha1 := mul_le_mul_of_nonneg_left h1 ha
  have hb2 := mul_le_mul_of_nonneg_left h2 hb
  have hsum : a * (ux / uw - 1) + b * (uy / uw - 1) = 0 := by
    calc a * (ux / uw - 1) + b * (uy / uw - 1)
        = (a * ux + b * uy) / uw - (a + b) := by ring
      _ = uw / uw - 1 := by rw [← hlin, hab]
      _ = 0 := by rw [div_self huw.ne', sub_self]
  have h_ab_uw : a * Real.log uw + b * Real.log uw = Real.log uw := by
    calc a * Real.log uw + b * Real.log uw = (a + b) * Real.log uw := by ring
      _ = Real.log uw := by rw [hab, one_mul]
  linarith

section MeasureDefs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An $n$-user resource allocation policy $\boldsymbol{p} : \mathbb{R}^n \to \mathbb{R}^n$ is
admissible under channel distribution $(\mathbb{P}, \boldsymbol{h})$ when it is pointwise
nonnegative ($\boldsymbol{p} \succeq \boldsymbol{0}$) and each user's induced power allocation
$\omega \mapsto p_i(\boldsymbol{h}(\omega))$ is $\mathbb{P}$-integrable. -/
def IsAdmissiblePolicy {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (p : (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  (∀ hv i, 0 ≤ p hv i) ∧ ∀ i, Integrable (fun ω ↦ p (h ω) i) ℙ

theorem isAdmissiblePolicy_def {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (p : (Fin n → ℝ) → Fin n → ℝ) :
    IsAdmissiblePolicy ℙ h p =
      ((∀ hv i, 0 ≤ p hv i) ∧ ∀ i, Integrable (fun ω ↦ p (h ω) i) ℙ) := by
  rfl

@[simp, grind =]
theorem isAdmissiblePolicy_iff {n : ℕ} {ℙ : Measure Ω} {h : Ω → Fin n → ℝ}
    {p : (Fin n → ℝ) → Fin n → ℝ} :
    IsAdmissiblePolicy ℙ h p ↔
      (∀ hv i, 0 ≤ p hv i) ∧ ∀ i, Integrable (fun ω ↦ p (h ω) i) ℙ := by
  rfl

/-- The zero policy $\boldsymbol{p} \equiv \boldsymbol{0}$ is admissible on every measure space. -/
theorem isAdmissiblePolicy_zero {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ) :
    IsAdmissiblePolicy ℙ h 0 :=
  ⟨fun _ _ ↦ le_rfl, fun _ ↦ integrable_zero Ω ℝ ℙ⟩

/-- Convex combinations (and nonnegative conic combinations) of admissible policies remain
admissible. -/
theorem IsAdmissiblePolicy.combo {n : ℕ} {ℙ : Measure Ω} {h : Ω → Fin n → ℝ}
    {p₁ p₂ : (Fin n → ℝ) → Fin n → ℝ} (hp₁ : IsAdmissiblePolicy ℙ h p₁)
    (hp₂ : IsAdmissiblePolicy ℙ h p₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsAdmissiblePolicy ℙ h (a • p₁ + b • p₂) := by
  refine ⟨fun hv i ↦ ?_, fun i ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hp₁.1 hv i)) (mul_nonneg hb (hp₂.1 hv i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((hp₁.2 i).const_mul a).add ((hp₂.2 i).const_mul b)

/-- Integrability of the instantaneous channel rate $\omega \mapsto r_i(p_i(\boldsymbol{h}(\omega)),
h_i(\omega))$ whenever the fading component $h_i$ is nonnegative and $\mathbb{P}$-integrable and
$\boldsymbol{p}$ is admissible. -/
theorem integrable_channelRate {n : ℕ} {ℙ : Measure Ω} {h : Ω → Fin n → ℝ}
    {p : (Fin n → ℝ) → Fin n → ℝ} {σSq : Fin n → ℝ} {i : Fin n}
    (hσ : 0 < σSq i) (hh_nonneg : ∀ ω, 0 ≤ h ω i)
    (hh_int : Integrable (fun ω ↦ h ω i) ℙ) (hp : IsAdmissiblePolicy ℙ h p) :
    Integrable (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i)) ℙ := by
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ Real.log (1 + h ω i * p (h ω) i / σSq i)) ℙ := by
    have hprod : AEMeasurable (fun ω ↦ 1 + h ω i * p (h ω) i / σSq i) ℙ :=
      aemeasurable_const.add ((hh_int.aemeasurable.mul (hp.2 i).aemeasurable).div_const (σSq i))
    exact Real.measurable_log.comp_aemeasurable hprod |>.aestronglyMeasurable
  refine Integrable.mono' (hh_int.add ((hp.2 i).div_const (σSq i))) hmeas
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (channelRate_nonneg hσ (hp.1 (h ω) i) (hh_nonneg ω))]
  exact channelRate_le_add_div hσ (hp.1 (h ω) i) (hh_nonneg ω)

/-- Integrability of the rate-shortfall term $\omega \mapsto (t_i - r_i(p_i(\boldsymbol{h}(\omega)),
h_i(\omega)))_+$ on any finite measure space without requiring moment bounds on $\boldsymbol{h}$
beyond `AEMeasurable`, because $r_i \ge 0$ forces $0 \le (t_i - r_i)_+ \le \max(t_i, 0)$. -/
theorem integrable_rateShortfall {n : ℕ} {ℙ : Measure Ω} [IsFiniteMeasure ℙ]
    {h : Ω → Fin n → ℝ} {p : (Fin n → ℝ) → Fin n → ℝ} {σSq : Fin n → ℝ}
    {i : Fin n} (hσ : 0 < σSq i) (hh_meas : AEMeasurable (fun ω ↦ h ω i) ℙ)
    (hh_nonneg : ∀ ω, 0 ≤ h ω i) (hp : IsAdmissiblePolicy ℙ h p) (t : ℝ) :
    Integrable (fun ω ↦ max (t - channelRate (σSq i) (p (h ω) i) (h ω i)) 0) ℙ := by
  have hrate_meas : AEMeasurable (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i)) ℙ := by
    have hprod : AEMeasurable (fun ω ↦ 1 + h ω i * p (h ω) i / σSq i) ℙ :=
      aemeasurable_const.add ((hh_meas.mul (hp.2 i).aemeasurable).div_const (σSq i))
    exact Real.measurable_log.comp_aemeasurable hprod
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ max (t - channelRate (σSq i) (p (h ω) i) (h ω i)) 0) ℙ :=
    ((aemeasurable_const.sub hrate_meas).max aemeasurable_const).aestronglyMeasurable
  refine Integrable.mono' (integrable_const (max t 0)) hmeas
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hr : 0 ≤ channelRate (σSq i) (p (h ω) i) (h ω i) :=
    channelRate_nonneg hσ (hp.1 (h ω) i) (hh_nonneg ω)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le_max_right 0 (by linarith)

/-- Expected power allocation vector
$\mathbb{E}[\boldsymbol{p}(\boldsymbol{h})] \in \mathbb{R}^n$. -/
noncomputable def expectedPolicyVec {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (p : (Fin n → ℝ) → Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ ∫ ω, p (h ω) i ∂ℙ

theorem expectedPolicyVec_def {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (p : (Fin n → ℝ) → Fin n → ℝ) :
    expectedPolicyVec ℙ h p = fun i ↦ ∫ ω, p (h ω) i ∂ℙ := by
  rfl

@[simp, grind =]
theorem expectedPolicyVec_apply {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (p : (Fin n → ℝ) → Fin n → ℝ) (i : Fin n) :
    expectedPolicyVec ℙ h p i = ∫ ω, p (h ω) i ∂ℙ := by
  rfl

/-- Total mean power $\ell^1$ norm $\|\mathbb{E}[\boldsymbol{p}(\boldsymbol{h})]\|_1$ defined via
`PiLp 1`. -/
noncomputable def meanPowerL1Norm {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (p : (Fin n → ℝ) → Fin n → ℝ) : ℝ :=
  ‖WithLp.toLp 1 (expectedPolicyVec ℙ h p)‖

theorem meanPowerL1Norm_def {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (p : (Fin n → ℝ) → Fin n → ℝ) :
    meanPowerL1Norm ℙ h p = ‖WithLp.toLp 1 (expectedPolicyVec ℙ h p)‖ := by
  rfl

@[simp, grind =]
theorem meanPowerL1Norm_eq_sum_abs {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (p : (Fin n → ℝ) → Fin n → ℝ) :
    meanPowerL1Norm ℙ h p = ∑ i : Fin n, |∫ ω, p (h ω) i ∂ℙ| := by
  rw [meanPowerL1Norm_def, PiLp.norm_eq_of_L1]
  simp [Real.norm_eq_abs]

/-- For every pointwise nonnegative policy $\boldsymbol{p} \succeq \boldsymbol{0}$, the $\ell^1$
norm $\|\mathbb{E}[\boldsymbol{p}(\boldsymbol{h})]\|_1$ equals $\sum_{i=1}^n
\mathbb{E}[p_i(\boldsymbol{h})]$. -/
theorem meanPowerL1Norm_eq_sum {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    {p : (Fin n → ℝ) → Fin n → ℝ} (hp : ∀ hv i, 0 ≤ p hv i) :
    meanPowerL1Norm ℙ h p = ∑ i : Fin n, ∫ ω, p (h ω) i ∂ℙ := by
  rw [meanPowerL1Norm_eq_sum_abs]
  refine Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg ?_
  exact integral_nonneg fun ω ↦ hp (h ω) i

/-- Feasibility predicate for the classical ergodic (risk-neutral) stochastic resource allocation
program. -/
def IsRiskNeutralFeasible {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq : Fin n → ℝ) (X : Set (Fin n → ℝ)) (P₀ : ℝ)
    (x : Fin n → ℝ) (p : (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  x ∈ X ∧ IsAdmissiblePolicy ℙ h p ∧
    (∀ i, x i ≤ ∫ ω, channelRate (σSq i) (p (h ω) i) (h ω i) ∂ℙ) ∧
    meanPowerL1Norm ℙ h p ≤ P₀

theorem isRiskNeutralFeasible_def {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq : Fin n → ℝ) (X : Set (Fin n → ℝ)) (P₀ : ℝ)
    (x : Fin n → ℝ) (p : (Fin n → ℝ) → Fin n → ℝ) :
    IsRiskNeutralFeasible ℙ h σSq X P₀ x p =
      (x ∈ X ∧ IsAdmissiblePolicy ℙ h p ∧
        (∀ i, x i ≤ ∫ ω, channelRate (σSq i) (p (h ω) i) (h ω i) ∂ℙ) ∧
        meanPowerL1Norm ℙ h p ≤ P₀) := by
  rfl

@[simp, grind =]
theorem isRiskNeutralFeasible_iff {n : ℕ} {ℙ : Measure Ω} {h : Ω → Fin n → ℝ}
    {σSq : Fin n → ℝ} {X : Set (Fin n → ℝ)} {P₀ : ℝ}
    {x : Fin n → ℝ} {p : (Fin n → ℝ) → Fin n → ℝ} :
    IsRiskNeutralFeasible ℙ h σSq X P₀ x p ↔
      x ∈ X ∧ IsAdmissiblePolicy ℙ h p ∧
        (∀ i, x i ≤ ∫ ω, channelRate (σSq i) (p (h ω) i) (h ω i) ∂ℙ) ∧
        meanPowerL1Norm ℙ h p ≤ P₀ := by
  rfl

/-- Extended-real optimal value of the ergodic risk-neutral resource allocation program. -/
noncomputable def riskNeutralPrimalOptVal {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq : Fin n → ℝ) (f₀ : (Fin n → ℝ) → ℝ) (X : Set (Fin n → ℝ)) (P₀ : ℝ) : EReal :=
  sSup {v : EReal | ∃ x p, IsRiskNeutralFeasible ℙ h σSq X P₀ x p ∧ v = (f₀ x : EReal)}

theorem riskNeutralPrimalOptVal_def {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq : Fin n → ℝ) (f₀ : (Fin n → ℝ) → ℝ) (X : Set (Fin n → ℝ)) (P₀ : ℝ) :
    riskNeutralPrimalOptVal ℙ h σSq f₀ X P₀ =
      sSup {v : EReal | ∃ x p, IsRiskNeutralFeasible ℙ h σSq X P₀ x p ∧ v = (f₀ x : EReal)} := by
  rfl

/-! ### Conditional Value-at-Risk and Risk-Aware Formulations -/

/-- Rockafellar–Uryasev auxiliary cost objective $t + \frac{1}{\alpha} \mathbb{E}[(z - t)_+]$. -/
noncomputable def cvarAuxObj (ℙ : Measure Ω) (α : ℝ) (z : Ω → ℝ) (t : ℝ) : ℝ :=
  t + (1 / α) * ∫ ω, max (z ω - t) 0 ∂ℙ

theorem cvarAuxObj_def (ℙ : Measure Ω) (α : ℝ) (z : Ω → ℝ) (t : ℝ) :
    cvarAuxObj ℙ α z t = t + (1 / α) * ∫ ω, max (z ω - t) 0 ∂ℙ := by
  rfl

@[simp, grind =]
theorem cvarAuxObj_apply (ℙ : Measure Ω) (α : ℝ) (z : Ω → ℝ) (t : ℝ) :
    cvarAuxObj ℙ α z t = t + (1 / α) * ∫ ω, max (z ω - t) 0 ∂ℙ := by
  rfl

/-- Conditional Value-at-Risk $\mathrm{CV@R}^\alpha[z] = \inf_{t \in \mathbb{R}} \left(t +
\frac{1}{\alpha} \mathbb{E}[(z - t)_+]\right)$ at confidence level $\alpha \in (0, 1]$. -/
noncomputable def cvar (ℙ : Measure Ω) (α : ℝ) (z : Ω → ℝ) : ℝ :=
  sInf (Set.range (cvarAuxObj ℙ α z))

theorem cvar_def (ℙ : Measure Ω) (α : ℝ) (z : Ω → ℝ) :
    cvar ℙ α z = sInf (Set.range (cvarAuxObj ℙ α z)) := by
  rfl

/-- Reflected Rockafellar–Uryasev reward objective
$t - \frac{1}{\alpha} \mathbb{E}[(t - z)_+]$. -/
noncomputable def rewardCVaRAuxObj (ℙ : Measure Ω) (α : ℝ) (z : Ω → ℝ) (t : ℝ) : ℝ :=
  t - (1 / α) * ∫ ω, max (t - z ω) 0 ∂ℙ

theorem rewardCVaRAuxObj_def (ℙ : Measure Ω) (α : ℝ) (z : Ω → ℝ) (t : ℝ) :
    rewardCVaRAuxObj ℙ α z t = t - (1 / α) * ∫ ω, max (t - z ω) 0 ∂ℙ := by
  rfl

@[simp, grind =]
theorem rewardCVaRAuxObj_apply (ℙ : Measure Ω) (α : ℝ) (z : Ω → ℝ) (t : ℝ) :
    rewardCVaRAuxObj ℙ α z t = t - (1 / α) * ∫ ω, max (t - z ω) 0 ∂ℙ := by
  rfl

/-- Reflected Conditional Value-at-Risk $-\mathrm{CV@R}^\alpha[-z]$ measuring lower-tail expected
rewards at confidence level $\alpha \in (0, 1]$. -/
noncomputable def rewardCVaR (ℙ : Measure Ω) (α : ℝ) (z : Ω → ℝ) : ℝ :=
  -cvar ℙ α (-z)

theorem rewardCVaR_def (ℙ : Measure Ω) (α : ℝ) (z : Ω → ℝ) :
    rewardCVaR ℙ α z = -cvar ℙ α (-z) := by
  rfl

/-- Feasibility predicate for the risk-aware resource allocation program. -/
def IsRiskAwareFeasible {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq α : Fin n → ℝ) (X : Set (Fin n → ℝ)) (P₀ : ℝ)
    (x : Fin n → ℝ) (p : (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  x ∈ X ∧ IsAdmissiblePolicy ℙ h p ∧
    (∀ i, x i ≤ rewardCVaR ℙ (α i) (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i))) ∧
    meanPowerL1Norm ℙ h p ≤ P₀

theorem isRiskAwareFeasible_def {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq α : Fin n → ℝ) (X : Set (Fin n → ℝ)) (P₀ : ℝ)
    (x : Fin n → ℝ) (p : (Fin n → ℝ) → Fin n → ℝ) :
    IsRiskAwareFeasible ℙ h σSq α X P₀ x p =
      (x ∈ X ∧ IsAdmissiblePolicy ℙ h p ∧
        (∀ i, x i ≤ rewardCVaR ℙ (α i) (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i))) ∧
        meanPowerL1Norm ℙ h p ≤ P₀) := by
  rfl

@[simp, grind =]
theorem isRiskAwareFeasible_iff {n : ℕ} {ℙ : Measure Ω} {h : Ω → Fin n → ℝ}
    {σSq α : Fin n → ℝ} {X : Set (Fin n → ℝ)} {P₀ : ℝ}
    {x : Fin n → ℝ} {p : (Fin n → ℝ) → Fin n → ℝ} :
    IsRiskAwareFeasible ℙ h σSq α X P₀ x p ↔
      x ∈ X ∧ IsAdmissiblePolicy ℙ h p ∧
        (∀ i, x i ≤ rewardCVaR ℙ (α i) (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i))) ∧
        meanPowerL1Norm ℙ h p ≤ P₀ := by
  rfl

/-- Extended-real optimal value $P^*$ of the risk-aware resource allocation program. -/
noncomputable def riskAwarePrimalOptVal {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq α : Fin n → ℝ) (f₀ : (Fin n → ℝ) → ℝ) (X : Set (Fin n → ℝ)) (P₀ : ℝ) : EReal :=
  sSup {v : EReal | ∃ x p, IsRiskAwareFeasible ℙ h σSq α X P₀ x p ∧ v = (f₀ x : EReal)}

theorem riskAwarePrimalOptVal_def {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq α : Fin n → ℝ) (f₀ : (Fin n → ℝ) → ℝ) (X : Set (Fin n → ℝ)) (P₀ : ℝ) :
    riskAwarePrimalOptVal ℙ h σSq α f₀ X P₀ =
      sSup {v : EReal | ∃ x p, IsRiskAwareFeasible ℙ h σSq α X P₀ x p ∧ v = (f₀ x : EReal)} := by
  rfl

/-- Feasibility predicate for the auxiliary-$t$ risk-aware resource allocation program. -/
def IsExpandedRiskAwareFeasible {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq α : Fin n → ℝ) (X : Set (Fin n → ℝ)) (P₀ : ℝ)
    (x : Fin n → ℝ) (p : (Fin n → ℝ) → Fin n → ℝ) (t : Fin n → ℝ) : Prop :=
  x ∈ X ∧ IsAdmissiblePolicy ℙ h p ∧
    (∀ i, x i ≤ rewardCVaRAuxObj ℙ (α i)
      (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i)) (t i)) ∧
    meanPowerL1Norm ℙ h p ≤ P₀

theorem isExpandedRiskAwareFeasible_def {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq α : Fin n → ℝ) (X : Set (Fin n → ℝ)) (P₀ : ℝ)
    (x : Fin n → ℝ) (p : (Fin n → ℝ) → Fin n → ℝ) (t : Fin n → ℝ) :
    IsExpandedRiskAwareFeasible ℙ h σSq α X P₀ x p t =
      (x ∈ X ∧ IsAdmissiblePolicy ℙ h p ∧
        (∀ i, x i ≤ rewardCVaRAuxObj ℙ (α i)
          (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i)) (t i)) ∧
        meanPowerL1Norm ℙ h p ≤ P₀) := by
  rfl

@[simp, grind =]
theorem isExpandedRiskAwareFeasible_iff {n : ℕ} {ℙ : Measure Ω} {h : Ω → Fin n → ℝ}
    {σSq α : Fin n → ℝ} {X : Set (Fin n → ℝ)} {P₀ : ℝ}
    {x : Fin n → ℝ} {p : (Fin n → ℝ) → Fin n → ℝ} {t : Fin n → ℝ} :
    IsExpandedRiskAwareFeasible ℙ h σSq α X P₀ x p t ↔
      x ∈ X ∧ IsAdmissiblePolicy ℙ h p ∧
        (∀ i, x i ≤ rewardCVaRAuxObj ℙ (α i)
          (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i)) (t i)) ∧
        meanPowerL1Norm ℙ h p ≤ P₀ := by
  rfl

/-- Extended-real optimal value $P^*$ of the auxiliary-$t$ risk-aware resource allocation
program. -/
noncomputable def expandedRiskAwarePrimalOptVal {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq α : Fin n → ℝ) (f₀ : (Fin n → ℝ) → ℝ) (X : Set (Fin n → ℝ)) (P₀ : ℝ) : EReal :=
  sSup {v : EReal | ∃ x p t, IsExpandedRiskAwareFeasible ℙ h σSq α X P₀ x p t ∧
    v = (f₀ x : EReal)}

theorem expandedRiskAwarePrimalOptVal_def {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq α : Fin n → ℝ) (f₀ : (Fin n → ℝ) → ℝ) (X : Set (Fin n → ℝ)) (P₀ : ℝ) :
    expandedRiskAwarePrimalOptVal ℙ h σSq α f₀ X P₀ =
      sSup {v : EReal | ∃ x p t, IsExpandedRiskAwareFeasible ℙ h σSq α X P₀ x p t ∧
        v = (f₀ x : EReal)} := by
  rfl

/-- Slater strict feasibility qualification for the risk-aware resource allocation program:
existence of an admissible pair $(\hat{\boldsymbol{x}}, \hat{\boldsymbol{p}})$ satisfying all
inequality constraints strictly. -/
def HasSlaterCondition {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq α : Fin n → ℝ) (X : Set (Fin n → ℝ)) (P₀ : ℝ) : Prop :=
  ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → Fin n → ℝ),
    x ∈ X ∧ IsAdmissiblePolicy ℙ h p ∧
      (∀ i, x i < rewardCVaR ℙ (α i) (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i))) ∧
      meanPowerL1Norm ℙ h p < P₀

theorem hasSlaterCondition_def {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq α : Fin n → ℝ) (X : Set (Fin n → ℝ)) (P₀ : ℝ) :
    HasSlaterCondition ℙ h σSq α X P₀ =
      (∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → Fin n → ℝ),
        x ∈ X ∧ IsAdmissiblePolicy ℙ h p ∧
          (∀ i, x i < rewardCVaR ℙ (α i) (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i))) ∧
          meanPowerL1Norm ℙ h p < P₀) := by
  rfl

@[simp, grind =]
theorem hasSlaterCondition_iff {n : ℕ} {ℙ : Measure Ω} {h : Ω → Fin n → ℝ}
    {σSq α : Fin n → ℝ} {X : Set (Fin n → ℝ)} {P₀ : ℝ} :
    HasSlaterCondition ℙ h σSq α X P₀ ↔
      ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → Fin n → ℝ),
        x ∈ X ∧ IsAdmissiblePolicy ℙ h p ∧
          (∀ i, x i < rewardCVaR ℙ (α i) (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i))) ∧
          meanPowerL1Norm ℙ h p < P₀ := by
  rfl

/-- Slater strict feasibility qualification for the auxiliary-$t$ risk-aware resource allocation
program: existence of an admissible triplet
$(\hat{\boldsymbol{x}}, \hat{\boldsymbol{p}}, \hat{\boldsymbol{t}})$ satisfying all inequality
constraints strictly. -/
def HasExpandedSlaterCondition {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq α : Fin n → ℝ) (X : Set (Fin n → ℝ)) (P₀ : ℝ) : Prop :=
  ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → Fin n → ℝ) (t : Fin n → ℝ),
    x ∈ X ∧ IsAdmissiblePolicy ℙ h p ∧
      (∀ i, x i < rewardCVaRAuxObj ℙ (α i)
        (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i)) (t i)) ∧
      meanPowerL1Norm ℙ h p < P₀

theorem hasExpandedSlaterCondition_def {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq α : Fin n → ℝ) (X : Set (Fin n → ℝ)) (P₀ : ℝ) :
    HasExpandedSlaterCondition ℙ h σSq α X P₀ =
      (∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → Fin n → ℝ) (t : Fin n → ℝ),
        x ∈ X ∧ IsAdmissiblePolicy ℙ h p ∧
          (∀ i, x i < rewardCVaRAuxObj ℙ (α i)
            (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i)) (t i)) ∧
          meanPowerL1Norm ℙ h p < P₀) := by
  rfl

@[simp, grind =]
theorem hasExpandedSlaterCondition_iff {n : ℕ} {ℙ : Measure Ω} {h : Ω → Fin n → ℝ}
    {σSq α : Fin n → ℝ} {X : Set (Fin n → ℝ)} {P₀ : ℝ} :
    HasExpandedSlaterCondition ℙ h σSq α X P₀ ↔
      ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → Fin n → ℝ) (t : Fin n → ℝ),
        x ∈ X ∧ IsAdmissiblePolicy ℙ h p ∧
          (∀ i, x i < rewardCVaRAuxObj ℙ (α i)
            (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i)) (t i)) ∧
          meanPowerL1Norm ℙ h p < P₀ := by
  rfl

/-! ### Lagrangian, Dual Function, and Dual Optimization Problem -/

/-- Lagrangian $\mathcal{L}(\boldsymbol{x}, \boldsymbol{p}, \boldsymbol{t}, \Lambda, \mu)$ of the
auxiliary-$t$ risk-aware resource allocation program:
$$f_0(\boldsymbol{x}) + \mu \left(P_0 - \|\mathbb{E}[\boldsymbol{p}(\boldsymbol{h})]\|_1\right)
  + \sum_{i=1}^n \lambda_i \left(t_i - \frac{1}{\alpha_i}
    \mathbb{E}[(t_i - r_i(p_i(\boldsymbol{h}), h_i))_+] - x_i\right).$$ -/
noncomputable def lagrangian {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq α : Fin n → ℝ) (f₀ : (Fin n → ℝ) → ℝ) (P₀ : ℝ)
    (x : Fin n → ℝ) (p : (Fin n → ℝ) → Fin n → ℝ) (t Λ : Fin n → ℝ) (μ : ℝ) : ℝ :=
  f₀ x + μ * (P₀ - meanPowerL1Norm ℙ h p) +
    ∑ i : Fin n, Λ i * (rewardCVaRAuxObj ℙ (α i)
      (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i)) (t i) - x i)

theorem lagrangian_def {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq α : Fin n → ℝ) (f₀ : (Fin n → ℝ) → ℝ) (P₀ : ℝ)
    (x : Fin n → ℝ) (p : (Fin n → ℝ) → Fin n → ℝ) (t Λ : Fin n → ℝ) (μ : ℝ) :
    lagrangian ℙ h σSq α f₀ P₀ x p t Λ μ =
      f₀ x + μ * (P₀ - meanPowerL1Norm ℙ h p) +
        ∑ i : Fin n, Λ i * (rewardCVaRAuxObj ℙ (α i)
          (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i)) (t i) - x i) := by
  rfl

@[simp, grind =]
theorem lagrangian_apply {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq α : Fin n → ℝ) (f₀ : (Fin n → ℝ) → ℝ) (P₀ : ℝ)
    (x : Fin n → ℝ) (p : (Fin n → ℝ) → Fin n → ℝ) (t Λ : Fin n → ℝ) (μ : ℝ) :
    lagrangian ℙ h σSq α f₀ P₀ x p t Λ μ =
      f₀ x + μ * (P₀ - meanPowerL1Norm ℙ h p) +
        ∑ i : Fin n, Λ i * (rewardCVaRAuxObj ℙ (α i)
          (fun ω ↦ channelRate (σSq i) (p (h ω) i) (h ω i)) (t i) - x i) := by
  rfl

/-- Extended-real dual function $D(\Lambda, \mu) = \sup_{\boldsymbol{x} \in \mathcal{X},
\boldsymbol{p} \succeq 0, \boldsymbol{t}} \mathcal{L}(\boldsymbol{x}, \boldsymbol{p},
\boldsymbol{t}, \Lambda, \mu)$. -/
noncomputable def dualFunction {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq α : Fin n → ℝ) (f₀ : (Fin n → ℝ) → ℝ) (X : Set (Fin n → ℝ)) (P₀ : ℝ)
    (Λ : Fin n → ℝ) (μ : ℝ) : EReal :=
  sSup {v : EReal | ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → Fin n → ℝ) (t : Fin n → ℝ),
    x ∈ X ∧ IsAdmissiblePolicy ℙ h p ∧ v = (lagrangian ℙ h σSq α f₀ P₀ x p t Λ μ : EReal)}

theorem dualFunction_def {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq α : Fin n → ℝ) (f₀ : (Fin n → ℝ) → ℝ) (X : Set (Fin n → ℝ)) (P₀ : ℝ)
    (Λ : Fin n → ℝ) (μ : ℝ) :
    dualFunction ℙ h σSq α f₀ X P₀ Λ μ =
      sSup {v : EReal | ∃ (x : Fin n → ℝ) (p : (Fin n → ℝ) → Fin n → ℝ) (t : Fin n → ℝ),
        x ∈ X ∧ IsAdmissiblePolicy ℙ h p ∧
          v = (lagrangian ℙ h σSq α f₀ P₀ x p t Λ μ : EReal)} := by
  rfl

/-- Dual nonnegativity constraint $(\Lambda, \mu) \succeq \boldsymbol{0}$. -/
def IsDualFeasible {n : ℕ} (Λ : Fin n → ℝ) (μ : ℝ) : Prop :=
  (∀ i, 0 ≤ Λ i) ∧ 0 ≤ μ

theorem isDualFeasible_def {n : ℕ} (Λ : Fin n → ℝ) (μ : ℝ) :
    IsDualFeasible Λ μ = ((∀ i, 0 ≤ Λ i) ∧ 0 ≤ μ) := by
  rfl

@[simp, grind =]
theorem isDualFeasible_iff {n : ℕ} {Λ : Fin n → ℝ} {μ : ℝ} :
    IsDualFeasible Λ μ ↔ (∀ i, 0 ≤ Λ i) ∧ 0 ≤ μ := by
  rfl

/-- Extended-real optimal dual value
$D^* = \inf_{(\Lambda, \mu) \succeq \boldsymbol{0}} D(\Lambda, \mu)$. -/
noncomputable def dualOptVal {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq α : Fin n → ℝ) (f₀ : (Fin n → ℝ) → ℝ) (X : Set (Fin n → ℝ)) (P₀ : ℝ) : EReal :=
  sInf {v : EReal | ∃ (Λ : Fin n → ℝ) (μ : ℝ),
    IsDualFeasible Λ μ ∧ v = dualFunction ℙ h σSq α f₀ X P₀ Λ μ}

theorem dualOptVal_def {n : ℕ} (ℙ : Measure Ω) (h : Ω → Fin n → ℝ)
    (σSq α : Fin n → ℝ) (f₀ : (Fin n → ℝ) → ℝ) (X : Set (Fin n → ℝ)) (P₀ : ℝ) :
    dualOptVal ℙ h σSq α f₀ X P₀ =
      sInf {v : EReal | ∃ (Λ : Fin n → ℝ) (μ : ℝ),
        IsDualFeasible Λ μ ∧ v = dualFunction ℙ h σSq α f₀ X P₀ Λ μ} := by
  rfl

end MeasureDefs

/-! ### Rate Subproblem Maximizer and Primal-Dual Iterate State -/

/-- Optimality predicate characterizing $\boldsymbol{x}^*(\Lambda) \in \arg\max_{\boldsymbol{x}
\in \mathcal{X}} \left(f_0(\boldsymbol{x}) - \Lambda^\top \boldsymbol{x}\right)$. -/
def IsRateSubproblemMaximizer {n : ℕ} (f₀ : (Fin n → ℝ) → ℝ) (X : Set (Fin n → ℝ))
    (Λ xStar : Fin n → ℝ) : Prop :=
  xStar ∈ X ∧ ∀ x ∈ X, f₀ x - ∑ i, Λ i * x i ≤ f₀ xStar - ∑ i, Λ i * xStar i

theorem isRateSubproblemMaximizer_def {n : ℕ} (f₀ : (Fin n → ℝ) → ℝ) (X : Set (Fin n → ℝ))
    (Λ xStar : Fin n → ℝ) :
    IsRateSubproblemMaximizer f₀ X Λ xStar =
      (xStar ∈ X ∧ ∀ x ∈ X, f₀ x - ∑ i, Λ i * x i ≤ f₀ xStar - ∑ i, Λ i * xStar i) := by
  rfl

@[simp, grind =]
theorem isRateSubproblemMaximizer_iff {n : ℕ} {f₀ : (Fin n → ℝ) → ℝ}
    {X : Set (Fin n → ℝ)} {Λ xStar : Fin n → ℝ} :
    IsRateSubproblemMaximizer f₀ X Λ xStar ↔
      xStar ∈ X ∧ ∀ x ∈ X, f₀ x - ∑ i, Λ i * x i ≤ f₀ xStar - ∑ i, Λ i * xStar i := by rfl

theorem IsRateSubproblemMaximizer.mem {n : ℕ} {f₀ : (Fin n → ℝ) → ℝ}
    {X : Set (Fin n → ℝ)} {Λ xStar : Fin n → ℝ} (h : IsRateSubproblemMaximizer f₀ X Λ xStar) :
    xStar ∈ X := h.1

theorem IsRateSubproblemMaximizer.le {n : ℕ} {f₀ : (Fin n → ℝ) → ℝ}
    {X : Set (Fin n → ℝ)} {Λ xStar : Fin n → ℝ} (h : IsRateSubproblemMaximizer f₀ X Λ xStar)
    {x : Fin n → ℝ} (hx : x ∈ X) :
    f₀ x - ∑ i, Λ i * x i ≤ f₀ xStar - ∑ i, Λ i * xStar i := h.2 x hx

/-- Primal-dual iterate $(\boldsymbol{t}, \boldsymbol{p}, \boldsymbol{x}, \mu, \Lambda)$ of the
Tail Waterfilling algorithm across $n$ parallel channels. -/
@[ext]
structure PrimalDualIterate (n : ℕ) where
  /-- Auxiliary CVaR threshold vector $\boldsymbol{t} \in \mathbb{R}^n$. -/
  t : Fin n → ℝ
  /-- Instantaneous allocated power vector $\boldsymbol{p} \in \mathbb{R}^n$. -/
  p : Fin n → ℝ
  /-- Risk-ergodic rate vector $\boldsymbol{x} \in \mathbb{R}^n$. -/
  x : Fin n → ℝ
  /-- Power-budget dual multiplier $\mu \in \mathbb{R}$. -/
  μ : ℝ
  /-- Per-user CVaR rate dual multiplier vector $\Lambda \in \mathbb{R}^n$. -/
  Λ : Fin n → ℝ

end Papers.arxiv_2305_01053
