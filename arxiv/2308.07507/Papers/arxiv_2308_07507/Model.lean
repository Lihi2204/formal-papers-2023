module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Collin Drent, Melvin Drent, Joachim Arts,
   "Condition-Based Production for Stochastically Deteriorating Systems: Optimal Policies and
   Learning", arXiv:2308.07507, https://arxiv.org/abs/2308.07507. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.RateEvolution
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.ODE.GlobalSolution

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Condition-Based Production Formulation and HJB Verification

Formalization of the single-unit condition-based production problem: system parameters,
standing monotonicity and cost-convexity assumptions, the HJB Hamiltonian, the global $C^1$
triangular HJB ODE value function, canonical extremal optimal feedback selectors, and the HJB
verification theorem proved directly against continuous-time controlled Markov flows without
external axioms.

## Main declarations

- `Papers.arxiv_2308_07507.SystemParams`, `Papers.arxiv_2308_07507.IsAssumptionOne`,
  `Papers.arxiv_2308_07507.IsCostAssumptions`, `Papers.arxiv_2308_07507.IsStandingSystem`,
  `Papers.arxiv_2308_07507.demandRevenue`.
- `Papers.arxiv_2308_07507.hjbStage`, `Papers.arxiv_2308_07507.hjbHam`,
  `Papers.arxiv_2308_07507.hjbValue`, `Papers.arxiv_2308_07507.hjbDelta`,
  `Papers.arxiv_2308_07507.hjbDelta2`.
- `Papers.arxiv_2308_07507.hasDerivAt_hjbValue`, `Papers.arxiv_2308_07507.hjbValue_zero`,
  `Papers.arxiv_2308_07507.hjbValue_top`.
- `Papers.arxiv_2308_07507.optRateMin`, `Papers.arxiv_2308_07507.optRateMax`,
  `Papers.arxiv_2308_07507.optRateMin_mem_Icc`, `Papers.arxiv_2308_07507.optRateMax_mem_Icc`,
  `Papers.arxiv_2308_07507.isMaxOn_optRateMin`, `Papers.arxiv_2308_07507.isMaxOn_optRateMax`.
- `Papers.arxiv_2308_07507.FeedbackPolicy`, `Papers.arxiv_2308_07507.IsAdmissibleFeedback`,
  `Papers.arxiv_2308_07507.feedbackGenerator`, `Papers.arxiv_2308_07507.feedbackDist`,
  `Papers.arxiv_2308_07507.feedbackProfit`,
  `Papers.arxiv_2308_07507.feedbackProfit_le_hjbValue`,
  `Papers.arxiv_2308_07507.hjbValue_eq_sSup_feedbackProfit`.

## Source correspondence

- `\label{ProbForm}`, `\label{HJEqn}` in `settings.tex`
  (lines 265--308).

## Formalization Notes

- The standing regularity assumption only requires $r(0) \le 0$, whereas the boundary equation
  $\partial_t J^*_\lambda(\xi, t) = 0$ in the HJB equation corresponds to $r(0) = 0$
  (if $r(0) < 0$, the literal profit under $s = 0$ at $x = \xi$ satisfies
  $\partial_t J^*_\lambda(\xi, t) = r(0) < 0$). The verification theorem here assumes
  `P.r 0 = 0` explicitly (see `README.md#formalization-notes`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2308_07507

section ParametersAndAssumptions

/-- Core parameters of a single-unit condition-based production system: failure threshold `xi`,
maximum production rate `sBar`, deterioration multiplier `f`, revenue rate `r`, and maintenance cost
function `cm`. -/
@[ext]
structure SystemParams where
  /-- Failure threshold $\xi \in \mathbb{N}$. -/
  xi : ℕ
  /-- Maximum admissible production rate $\bar{s} > 0$. -/
  sBar : ℝ
  /-- Deterioration rate multiplier $f : [0, \bar{s}] \to \mathbb{R}_+$. -/
  f : ℝ → ℝ
  /-- Instantaneous revenue rate $r : [0, \bar{s}] \to \mathbb{R}$. -/
  r : ℝ → ℝ
  /-- Scheduled maintenance cost $c_m : \{0, \dots, \xi\} \to \mathbb{R}_+$. -/
  cm : ℕ → ℝ

/-- Core production and revenue regularity assumptions: `0 < sBar`, `f` and `r` are continuous
and weakly increasing on `[0, sBar]`, `f 0 = 0`, and `r 0 ≤ 0`. -/
def IsAssumptionOne (P : SystemParams) : Prop :=
  0 < P.sBar ∧
    ContinuousOn P.f (Icc 0 P.sBar) ∧
    ContinuousOn P.r (Icc 0 P.sBar) ∧
    MonotoneOn P.f (Icc 0 P.sBar) ∧
    MonotoneOn P.r (Icc 0 P.sBar) ∧
    P.f 0 = 0 ∧
    P.r 0 ≤ 0

/-- Definitional unfolding of `IsAssumptionOne`. -/
theorem isAssumptionOne_def (P : SystemParams) :
    IsAssumptionOne P ↔
      0 < P.sBar ∧ ContinuousOn P.f (Icc 0 P.sBar) ∧ ContinuousOn P.r (Icc 0 P.sBar) ∧
        MonotoneOn P.f (Icc 0 P.sBar) ∧ MonotoneOn P.r (Icc 0 P.sBar) ∧
        P.f 0 = 0 ∧ P.r 0 ≤ 0 :=
  Iff.rfl

/-- Standing maintenance-cost assumptions: `cm` is nonnegative, weakly increasing, and discrete
convex on `{0, ..., xi}`. -/
def IsCostAssumptions (P : SystemParams) : Prop :=
  (∀ x ≤ P.xi, 0 ≤ P.cm x) ∧
    (∀ x y, x ≤ y → y ≤ P.xi → P.cm x ≤ P.cm y) ∧
    (∀ x, x + 2 ≤ P.xi → 2 * P.cm (x + 1) ≤ P.cm x + P.cm (x + 2))

/-- Definitional unfolding of `IsCostAssumptions`. -/
theorem isCostAssumptions_def (P : SystemParams) :
    IsCostAssumptions P ↔
      (∀ x ≤ P.xi, 0 ≤ P.cm x) ∧
        (∀ x y, x ≤ y → y ≤ P.xi → P.cm x ≤ P.cm y) ∧
        (∀ x, x + 2 ≤ P.xi → 2 * P.cm (x + 1) ≤ P.cm x + P.cm (x + 2)) :=
  Iff.rfl

/-- Combined standing assumptions for the single-unit system (`IsAssumptionOne` and
`IsCostAssumptions`). -/
def IsStandingSystem (P : SystemParams) : Prop :=
  IsAssumptionOne P ∧ IsCostAssumptions P

/-- Definitional unfolding of `IsStandingSystem`. -/
theorem isStandingSystem_def (P : SystemParams) :
    IsStandingSystem P ↔ IsAssumptionOne P ∧ IsCostAssumptions P :=
  Iff.rfl

/-- Positivity of `P.sBar` under `IsAssumptionOne`. -/
theorem IsAssumptionOne.sBar_pos {P : SystemParams} (hP : IsAssumptionOne P) : 0 < P.sBar := hP.1

/-- Nonnegativity of `P.sBar` under `IsAssumptionOne`. -/
theorem IsAssumptionOne.sBar_nonneg {P : SystemParams} (hP : IsAssumptionOne P) : 0 ≤ P.sBar :=
  hP.1.le

/-- Continuity of `P.f` on `[0, P.sBar]` under `IsAssumptionOne`. -/
theorem IsAssumptionOne.continuousOn_f {P : SystemParams} (hP : IsAssumptionOne P) :
    ContinuousOn P.f (Icc 0 P.sBar) := hP.2.1

/-- Continuity of `P.r` on `[0, P.sBar]` under `IsAssumptionOne`. -/
theorem IsAssumptionOne.continuousOn_r {P : SystemParams} (hP : IsAssumptionOne P) :
    ContinuousOn P.r (Icc 0 P.sBar) := hP.2.2.1

/-- Weak monotonicity of `P.f` on `[0, P.sBar]` under `IsAssumptionOne`. -/
theorem IsAssumptionOne.monotoneOn_f {P : SystemParams} (hP : IsAssumptionOne P) :
    MonotoneOn P.f (Icc 0 P.sBar) := hP.2.2.2.1

/-- Weak monotonicity of `P.r` on `[0, P.sBar]` under `IsAssumptionOne`. -/
theorem IsAssumptionOne.monotoneOn_r {P : SystemParams} (hP : IsAssumptionOne P) :
    MonotoneOn P.r (Icc 0 P.sBar) := hP.2.2.2.2.1

/-- Normalization `P.f 0 = 0` under `IsAssumptionOne`. -/
theorem IsAssumptionOne.f_zero {P : SystemParams} (hP : IsAssumptionOne P) : P.f 0 = 0 :=
  hP.2.2.2.2.2.1

/-- Nonpositivity `P.r 0 ≤ 0` under `IsAssumptionOne`. -/
theorem IsAssumptionOne.r_zero_nonpos {P : SystemParams} (hP : IsAssumptionOne P) : P.r 0 ≤ 0 :=
  hP.2.2.2.2.2.2

/-- Nonnegativity of `P.f` on `[0, P.sBar]` under `IsAssumptionOne`. -/
theorem IsAssumptionOne.f_nonneg {P : SystemParams} (hP : IsAssumptionOne P)
    {s : ℝ} (hs : s ∈ Icc 0 P.sBar) : 0 ≤ P.f s := by
  rw [← hP.f_zero]
  exact hP.monotoneOn_f ⟨le_rfl, hP.sBar_nonneg⟩ hs hs.1

/-- Upper bound `P.f s ≤ P.f P.sBar` on `[0, P.sBar]` under `IsAssumptionOne`. -/
theorem IsAssumptionOne.f_le_sBar {P : SystemParams} (hP : IsAssumptionOne P)
    {s : ℝ} (hs : s ∈ Icc 0 P.sBar) : P.f s ≤ P.f P.sBar :=
  hP.monotoneOn_f hs ⟨hP.sBar_nonneg, le_rfl⟩ hs.2

/-- Nonnegativity of `P.cm` on `{0, ..., P.xi}` under `IsCostAssumptions`. -/
theorem IsCostAssumptions.nonneg {P : SystemParams} (hC : IsCostAssumptions P)
    {x : ℕ} (hx : x ≤ P.xi) : 0 ≤ P.cm x := hC.1 x hx

/-- Monotonicity of `P.cm` on `{0, ..., P.xi}` under `IsCostAssumptions`. -/
theorem IsCostAssumptions.mono {P : SystemParams} (hC : IsCostAssumptions P)
    {x y : ℕ} (hxy : x ≤ y) (hy : y ≤ P.xi) : P.cm x ≤ P.cm y := hC.2.1 x y hxy hy

/-- Discrete convexity of `P.cm` on `{0, ..., P.xi}` under `IsCostAssumptions`. -/
theorem IsCostAssumptions.convex {P : SystemParams} (hC : IsCostAssumptions P)
    {x : ℕ} (hx : x + 2 ≤ P.xi) : 2 * P.cm (x + 1) ≤ P.cm x + P.cm (x + 2) := hC.2.2 x hx

/-- Demand-driven surplus/shortfall revenue function `r(s) = b * (s - D)^+ - p * (D - s)^+`. -/
def demandRevenue (b p D s : ℝ) : ℝ :=
  b * max (s - D) 0 - p * max (D - s) 0

/-- Definitional equality for `demandRevenue`. -/
theorem demandRevenue_def (b p D s : ℝ) :
    demandRevenue b p D s = b * max (s - D) 0 - p * max (D - s) 0 := rfl

/-- Continuity of `demandRevenue b p D`. -/
theorem continuous_demandRevenue (b p D : ℝ) : Continuous (demandRevenue b p D) := by
  rw [show demandRevenue b p D = fun s ↦ b * max (s - D) 0 - p * max (D - s) 0 from
    funext (demandRevenue_def b p D)]
  fun_prop

/-- Monotonicity of `demandRevenue b p D` when `0 ≤ b` and `0 ≤ p`. -/
theorem monotone_demandRevenue {b p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (D : ℝ) :
    Monotone (demandRevenue b p D) := by
  intro s₁ s₂ hs
  simp only [demandRevenue_def]
  have h1 : max (s₁ - D) 0 ≤ max (s₂ - D) 0 := max_le_max (by linarith) le_rfl
  have h2 : max (D - s₂) 0 ≤ max (D - s₁) 0 := max_le_max (by linarith) le_rfl
  nlinarith

/-- Evaluation of `demandRevenue b p D` at `s = 0` for `D ≥ 0`. -/
theorem demandRevenue_zero {b p D : ℝ} (hD : 0 ≤ D) :
    demandRevenue b p D 0 = -(p * D) := by
  simp only [demandRevenue_def, zero_sub, sub_zero, max_eq_right (neg_nonpos.mpr hD), mul_zero,
    max_eq_left hD, zero_sub]

/-- When `r` is decreasing on `[0, sBar]` and `f ≥ 0` with `f 0 = 0`, `lam ≥ 0`, and `d ≥ 0`,
every stage payoff `r s - lam * f s * d` is maximized at `s = 0`. -/
theorem isMaxOn_zero_of_antitoneOn_r {P : SystemParams} (hBar : 0 ≤ P.sBar)
    (hr_anti : AntitoneOn P.r (Icc 0 P.sBar))
    (hf0 : P.f 0 = 0) (hf_nn : ∀ s ∈ Icc 0 P.sBar, 0 ≤ P.f s)
    {lam d : ℝ} (hlam : 0 ≤ lam) (hd : 0 ≤ d) :
    IsMaxOn (fun s ↦ P.r s - lam * P.f s * d) (Icc 0 P.sBar) 0 := by
  intro s hs
  change P.r s - lam * P.f s * d ≤ P.r 0 - lam * P.f 0 * d
  have hrs : P.r s ≤ P.r 0 := hr_anti ⟨le_rfl, hBar⟩ hs hs.1
  have hfs : 0 ≤ lam * P.f s * d := mul_nonneg (mul_nonneg hlam (hf_nn s hs)) hd
  rw [hf0, mul_zero, zero_mul, sub_zero]
  linarith

end ParametersAndAssumptions

section HJBStageAndHamiltonian

/-- Stage objective $s \mapsto r(s) - \lambda f(s) d$ appearing in the HJB equation. -/
def hjbStage (r f : ℝ → ℝ) (lam d s : ℝ) : ℝ := r s - lam * f s * d

/-- Definitional equality for `hjbStage`. -/
theorem hjbStage_def (r f : ℝ → ℝ) (lam d s : ℝ) :
    hjbStage r f lam d s = r s - lam * f s * d := rfl

/-- HJB Hamiltonian $\max_{s \in [0, \bar{s}]} [r(s) - \lambda f(s) d]$, defined via `sSup`. -/
noncomputable def hjbHam (r f : ℝ → ℝ) (sBar lam d : ℝ) : ℝ :=
  sSup ((fun s ↦ hjbStage r f lam d s) '' Icc 0 sBar)

/-- Definitional equality for `hjbHam`. -/
theorem hjbHam_def (r f : ℝ → ℝ) (sBar lam d : ℝ) :
    hjbHam r f sBar lam d = sSup ((fun s ↦ hjbStage r f lam d s) '' Icc 0 sBar) := rfl

private lemma continuousOn_hjbStage {r f : ℝ → ℝ} {sBar : ℝ}
    (hr : ContinuousOn r (Icc 0 sBar)) (hf : ContinuousOn f (Icc 0 sBar)) (lam d : ℝ) :
    ContinuousOn (hjbStage r f lam d) (Icc 0 sBar) :=
  hr.sub ((continuousOn_const.mul hf).mul continuousOn_const)

private lemma hjbStage_bddAbove {r f : ℝ → ℝ} {sBar : ℝ}
    (hr : ContinuousOn r (Icc 0 sBar)) (hf : ContinuousOn f (Icc 0 sBar)) (lam d : ℝ) :
    BddAbove ((hjbStage r f lam d) '' Icc 0 sBar) :=
  (isCompact_Icc.image_of_continuousOn (continuousOn_hjbStage hr hf lam d)).bddAbove

/-- Every admissible `s ∈ [0, sBar]` has stage payoff at most `hjbHam`. -/
theorem hjbStage_le_hjbHam {r f : ℝ → ℝ} {sBar : ℝ}
    (hr : ContinuousOn r (Icc 0 sBar)) (hf : ContinuousOn f (Icc 0 sBar))
    (lam d : ℝ) {s : ℝ} (hs : s ∈ Icc 0 sBar) :
    hjbStage r f lam d s ≤ hjbHam r f sBar lam d :=
  le_csSup (hjbStage_bddAbove hr hf lam d) ⟨s, hs, rfl⟩

/-- Attainment of `hjbHam` on the compact interval `[0, sBar]`. -/
theorem exists_isMaxOn_hjbStage {r f : ℝ → ℝ} {sBar : ℝ} (hsBar : 0 ≤ sBar)
    (hr : ContinuousOn r (Icc 0 sBar)) (hf : ContinuousOn f (Icc 0 sBar)) (lam d : ℝ) :
    ∃ s ∈ Icc 0 sBar, IsMaxOn (hjbStage r f lam d) (Icc 0 sBar) s ∧
      hjbHam r f sBar lam d = hjbStage r f lam d s := by
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hsBar)
    (continuousOn_hjbStage hr hf lam d)
  refine ⟨s, hs, hmax, le_antisymm ?_ (hjbStage_le_hjbHam hr hf lam d hs)⟩
  refine csSup_le ((Set.nonempty_Icc.mpr hsBar).image _) ?_
  rintro _ ⟨s', hs', rfl⟩
  exact hmax hs'

/-- When `f 0 = 0`, `r 0 ≤ hjbHam r f sBar lam d`. -/
theorem r_zero_le_hjbHam {r f : ℝ → ℝ} {sBar : ℝ} (hsBar : 0 ≤ sBar)
    (hr : ContinuousOn r (Icc 0 sBar)) (hf : ContinuousOn f (Icc 0 sBar))
    (hf0 : f 0 = 0) (lam d : ℝ) :
    r 0 ≤ hjbHam r f sBar lam d := by
  have h := hjbStage_le_hjbHam hr hf lam d ⟨le_rfl, hsBar⟩
  simpa only [hjbStage_def, hf0, mul_zero, zero_mul, sub_zero] using h

/-- `d ↦ hjbHam r f sBar lam d` is antitone when `lam ≥ 0` and `f ≥ 0` on `[0, sBar]`. -/
theorem antitone_hjbHam {r f : ℝ → ℝ} {sBar : ℝ} (hsBar : 0 ≤ sBar)
    (hr : ContinuousOn r (Icc 0 sBar)) (hf : ContinuousOn f (Icc 0 sBar))
    (hf_nn : ∀ s ∈ Icc 0 sBar, 0 ≤ f s) {lam : ℝ} (hlam : 0 ≤ lam) :
    Antitone (hjbHam r f sBar lam) := by
  intro d₁ d₂ hd
  obtain ⟨s₂, hs₂, _, heq₂⟩ := exists_isMaxOn_hjbStage hsBar hr hf lam d₂
  rw [heq₂]
  refine le_trans ?_ (hjbStage_le_hjbHam hr hf lam d₁ hs₂)
  simp only [hjbStage_def]
  have hmul : 0 ≤ lam * f s₂ := mul_nonneg hlam (hf_nn s₂ hs₂)
  nlinarith

/-- Global Lipschitz bound for `d ↦ hjbHam r f sBar lam d`. -/
theorem lipschitzWith_hjbHam {r f : ℝ → ℝ} {sBar : ℝ} (hsBar : 0 ≤ sBar)
    (hr : ContinuousOn r (Icc 0 sBar)) (hf : ContinuousOn f (Icc 0 sBar))
    (lam : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (hjbHam r f sBar lam) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let K : ℝ≥0 := (|lam| * max M 0).toNNReal
  refine ⟨K, LipschitzWith.of_le_add_mul K fun d₁ d₂ ↦ ?_⟩
  obtain ⟨s₁, hs₁, _, heq₁⟩ := exists_isMaxOn_hjbStage hsBar hr hf lam d₁
  have hs₂ := hjbStage_le_hjbHam hr hf lam d₂ hs₁
  rw [heq₁]
  have hdiff : hjbStage r f lam d₁ s₁ - hjbStage r f lam d₂ s₁ =
      lam * f s₁ * (d₂ - d₁) := by simp only [hjbStage_def]; ring
  have hle_M : |f s₁| ≤ max M 0 := (Real.norm_eq_abs _ ▸ hM s₁ hs₁).trans (le_max_left M 0)
  have hbd : lam * f s₁ * (d₂ - d₁) ≤ (K : ℝ) * dist d₁ d₂ := by
    calc lam * f s₁ * (d₂ - d₁)
      _ ≤ |lam * f s₁ * (d₂ - d₁)| := le_abs_self _
      _ = |lam| * |f s₁| * |d₁ - d₂| := by
          rw [abs_mul, abs_mul, abs_sub_comm]
      _ ≤ |lam| * max M 0 * dist d₁ d₂ := by
          rw [Real.dist_eq]
          gcongr
      _ = (K : ℝ) * dist d₁ d₂ := by
          rw [Real.coe_toNNReal _ (mul_nonneg (abs_nonneg _) (le_max_right M 0))]
  linarith

end HJBStageAndHamiltonian

section CanonicalSelectors

/-- Smallest optimal production rate selector in `[0, sBar]` for stage marginal value `d`. -/
noncomputable def optRateSelectorMin (r f : ℝ → ℝ) (sBar lam d : ℝ) : ℝ :=
  sInf {s ∈ Icc 0 sBar | IsMaxOn (hjbStage r f lam d) (Icc 0 sBar) s}

/-- Largest optimal production rate selector in `[0, sBar]` for stage marginal value `d`. -/
noncomputable def optRateSelectorMax (r f : ℝ → ℝ) (sBar lam d : ℝ) : ℝ :=
  sSup {s ∈ Icc 0 sBar | IsMaxOn (hjbStage r f lam d) (Icc 0 sBar) s}

theorem optRateSelectorMin_def (r f : ℝ → ℝ) (sBar lam d : ℝ) :
    optRateSelectorMin r f sBar lam d =
      sInf {s ∈ Icc 0 sBar | IsMaxOn (hjbStage r f lam d) (Icc 0 sBar) s} := rfl

theorem optRateSelectorMax_def (r f : ℝ → ℝ) (sBar lam d : ℝ) :
    optRateSelectorMax r f sBar lam d =
      sSup {s ∈ Icc 0 sBar | IsMaxOn (hjbStage r f lam d) (Icc 0 sBar) s} := rfl

private lemma isClosed_argmax_hjbStage {r f : ℝ → ℝ} {sBar : ℝ} (hsBar : 0 ≤ sBar)
    (hr : ContinuousOn r (Icc 0 sBar)) (hf : ContinuousOn f (Icc 0 sBar)) (lam d : ℝ) :
    IsClosed {s ∈ Icc 0 sBar | IsMaxOn (hjbStage r f lam d) (Icc 0 sBar) s} := by
  have heq : {s ∈ Icc 0 sBar | IsMaxOn (hjbStage r f lam d) (Icc 0 sBar) s} =
      {s ∈ Icc 0 sBar | hjbStage r f lam d s = hjbHam r f sBar lam d} := by
    ext s; simp only [mem_ofPred_eq, and_congr_right_iff]
    intro hs; constructor
    · intro hmax
      obtain ⟨s₀, hs₀, _, heq₀⟩ := exists_isMaxOn_hjbStage hsBar hr hf lam d
      exact le_antisymm (hjbStage_le_hjbHam hr hf lam d hs) (heq₀ ▸ hmax hs₀)
    · intro heq s' hs'
      rw [heq]; exact hjbStage_le_hjbHam hr hf lam d hs'
  rw [heq]
  exact (continuousOn_hjbStage hr hf lam d).preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_singleton

/-- The selector `optRateSelectorMin` lies in `[0, sBar]` and maximizes `hjbStage r f lam d` on
`[0, sBar]`. -/
theorem optRateSelectorMin_mem_and_isMaxOn {r f : ℝ → ℝ} {sBar : ℝ} (hsBar : 0 ≤ sBar)
    (hr : ContinuousOn r (Icc 0 sBar)) (hf : ContinuousOn f (Icc 0 sBar)) (lam d : ℝ) :
    optRateSelectorMin r f sBar lam d ∈ Icc 0 sBar ∧
      IsMaxOn (hjbStage r f lam d) (Icc 0 sBar) (optRateSelectorMin r f sBar lam d) := by
  let S := {s ∈ Icc 0 sBar | IsMaxOn (hjbStage r f lam d) (Icc 0 sBar) s}
  obtain ⟨s₀, hs₀, hmax₀, _⟩ := exists_isMaxOn_hjbStage hsBar hr hf lam d
  have hS_ne : S.Nonempty := ⟨s₀, hs₀, hmax₀⟩
  have hS_cl : IsClosed S := isClosed_argmax_hjbStage hsBar hr hf lam d
  have hS_bdd : BddBelow S := bddBelow_Icc.mono (fun _ h ↦ h.1)
  exact hS_cl.csInf_mem hS_ne hS_bdd

/-- The selector `optRateSelectorMax` lies in `[0, sBar]` and maximizes `hjbStage r f lam d` on
`[0, sBar]`. -/
theorem optRateSelectorMax_mem_and_isMaxOn {r f : ℝ → ℝ} {sBar : ℝ} (hsBar : 0 ≤ sBar)
    (hr : ContinuousOn r (Icc 0 sBar)) (hf : ContinuousOn f (Icc 0 sBar)) (lam d : ℝ) :
    optRateSelectorMax r f sBar lam d ∈ Icc 0 sBar ∧
      IsMaxOn (hjbStage r f lam d) (Icc 0 sBar) (optRateSelectorMax r f sBar lam d) := by
  let S := {s ∈ Icc 0 sBar | IsMaxOn (hjbStage r f lam d) (Icc 0 sBar) s}
  obtain ⟨s₀, hs₀, hmax₀, _⟩ := exists_isMaxOn_hjbStage hsBar hr hf lam d
  have hS_ne : S.Nonempty := ⟨s₀, hs₀, hmax₀⟩
  have hS_cl : IsClosed S := isClosed_argmax_hjbStage hsBar hr hf lam d
  have hS_bdd : BddAbove S := bddAbove_Icc.mono (fun _ h ↦ h.1)
  exact hS_cl.csSup_mem hS_ne hS_bdd

/-- Topkis-style monotonicity of `optRateSelectorMin` in the marginal deterioration shadow cost
`p = lam * d` when `f` is monotone on `[0, sBar]`. -/
theorem antitone_optRateSelectorMin_one {r f : ℝ → ℝ} {sBar : ℝ} (hsBar : 0 ≤ sBar)
    (hr : ContinuousOn r (Icc 0 sBar)) (hf : ContinuousOn f (Icc 0 sBar))
    (hf_mono : MonotoneOn f (Icc 0 sBar)) :
    Antitone (optRateSelectorMin r f sBar 1) := by
  intro p₁ p₂ hp
  rcases eq_or_lt_of_le hp with rfl | hlt
  · exact le_rfl
  rcases optRateSelectorMin_mem_and_isMaxOn hsBar hr hf 1 p₁ with ⟨hs₁, hmax₁⟩
  rcases optRateSelectorMin_mem_and_isMaxOn hsBar hr hf 1 p₂ with ⟨hs₂, hmax₂⟩
  set s₁ := optRateSelectorMin r f sBar 1 p₁
  set s₂ := optRateSelectorMin r f sBar 1 p₂
  change s₂ ≤ s₁
  by_contra! h12
  have hle1 : hjbStage r f 1 p₁ s₂ ≤ hjbStage r f 1 p₁ s₁ := hmax₁ hs₂
  have hle2 : hjbStage r f 1 p₂ s₁ ≤ hjbStage r f 1 p₂ s₂ := hmax₂ hs₁
  have hfs : f s₁ ≤ f s₂ := hf_mono hs₁ hs₂ h12.le
  simp only [hjbStage_def, one_mul] at hle1 hle2
  have hfs_eq : f s₁ = f s₂ := by nlinarith
  have hs₁_max₂ : IsMaxOn (hjbStage r f 1 p₂) (Icc 0 sBar) s₁ := by
    intro s hs
    have hs₂_le : hjbStage r f 1 p₂ s ≤ hjbStage r f 1 p₂ s₂ := hmax₂ hs
    change hjbStage r f 1 p₂ s ≤ hjbStage r f 1 p₂ s₁
    simp only [hjbStage_def, one_mul] at hs₂_le ⊢
    rw [hfs_eq] at hle1 hle2 ⊢
    linarith
  have hs₂_le_s₁ : s₂ ≤ s₁ := csInf_le (bddBelow_Icc.mono fun _ h ↦ h.1) ⟨hs₁, hs₁_max₂⟩
  linarith

/-- Topkis-style monotonicity of `optRateSelectorMax` in the marginal deterioration shadow cost
`p = lam * d` when `f` is monotone on `[0, sBar]`. -/
theorem antitone_optRateSelectorMax_one {r f : ℝ → ℝ} {sBar : ℝ} (hsBar : 0 ≤ sBar)
    (hr : ContinuousOn r (Icc 0 sBar)) (hf : ContinuousOn f (Icc 0 sBar))
    (hf_mono : MonotoneOn f (Icc 0 sBar)) :
    Antitone (optRateSelectorMax r f sBar 1) := by
  intro p₁ p₂ hp
  rcases eq_or_lt_of_le hp with rfl | hlt
  · exact le_rfl
  rcases optRateSelectorMax_mem_and_isMaxOn hsBar hr hf 1 p₁ with ⟨hs₁, hmax₁⟩
  rcases optRateSelectorMax_mem_and_isMaxOn hsBar hr hf 1 p₂ with ⟨hs₂, hmax₂⟩
  set s₁ := optRateSelectorMax r f sBar 1 p₁
  set s₂ := optRateSelectorMax r f sBar 1 p₂
  change s₂ ≤ s₁
  by_contra! h12
  have hle1 : hjbStage r f 1 p₁ s₂ ≤ hjbStage r f 1 p₁ s₁ := hmax₁ hs₂
  have hle2 : hjbStage r f 1 p₂ s₁ ≤ hjbStage r f 1 p₂ s₂ := hmax₂ hs₁
  have hfs : f s₁ ≤ f s₂ := hf_mono hs₁ hs₂ h12.le
  simp only [hjbStage_def, one_mul] at hle1 hle2
  have hfs_eq : f s₁ = f s₂ := by nlinarith
  have hs₂_max₁ : IsMaxOn (hjbStage r f 1 p₁) (Icc 0 sBar) s₂ := by
    intro s hs
    have hs₁_le : hjbStage r f 1 p₁ s ≤ hjbStage r f 1 p₁ s₁ := hmax₁ hs
    change hjbStage r f 1 p₁ s ≤ hjbStage r f 1 p₁ s₂
    simp only [hjbStage_def, one_mul] at hs₁_le ⊢
    rw [hfs_eq] at hle1 hle2 hs₁_le
    linarith
  have hs₂_le_s₁ : s₂ ≤ s₁ := le_csSup (bddAbove_Icc.mono fun _ h ↦ h.1) ⟨hs₂, hs₂_max₁⟩
  linarith

/-- Scaling invariance of `optRateSelectorMin`: `optRateSelectorMin r f sBar lam d` equals
`optRateSelectorMin r f sBar 1 (lam * d)`. -/
theorem optRateSelectorMin_eq_one (r f : ℝ → ℝ) (sBar lam d : ℝ) :
    optRateSelectorMin r f sBar lam d = optRateSelectorMin r f sBar 1 (lam * d) := by
  simp only [optRateSelectorMin_def]
  congr 1; ext s
  simp only [mem_ofPred_eq, and_congr_right_iff]
  intro _
  have heq : hjbStage r f lam d = hjbStage r f 1 (lam * d) := by
    ext u; simp only [hjbStage_def, one_mul]; ring
  rw [heq]

/-- Scaling invariance of `optRateSelectorMax`: `optRateSelectorMax r f sBar lam d` equals
`optRateSelectorMax r f sBar 1 (lam * d)`. -/
theorem optRateSelectorMax_eq_one (r f : ℝ → ℝ) (sBar lam d : ℝ) :
    optRateSelectorMax r f sBar lam d = optRateSelectorMax r f sBar 1 (lam * d) := by
  simp only [optRateSelectorMax_def]
  congr 1; ext s
  simp only [mem_ofPred_eq, and_congr_right_iff]
  intro _
  have heq : hjbStage r f lam d = hjbStage r f 1 (lam * d) := by
    ext u; simp only [hjbStage_def, one_mul]; ring
  rw [heq]

end CanonicalSelectors

section HJBODESystem

/-- Right-hand side vector field of the finite-state HJB ODE system on `Fin (P.xi + 1) → ℝ`. -/
noncomputable def hjbField (P : SystemParams) (lam : ℝ)
    (v : Fin (P.xi + 1) → ℝ) (x : Fin (P.xi + 1)) : ℝ :=
  if h : x.val < P.xi then
    hjbHam P.r P.f P.sBar lam (v x - v ⟨x.val + 1, by omega⟩)
  else 0

theorem hjbField_def (P : SystemParams) (lam : ℝ) (v : Fin (P.xi + 1) → ℝ)
    (x : Fin (P.xi + 1)) :
    hjbField P lam v x =
      if h : x.val < P.xi then
        hjbHam P.r P.f P.sBar lam (v x - v ⟨x.val + 1, by omega⟩)
      else 0 := rfl

/-- Existence of a global Lipschitz constant for the finite-state HJB vector field
`hjbField P lam`. -/
theorem lipschitzWith_hjbField (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (hjbField P lam) := by
  obtain ⟨K₀, hK₀⟩ := lipschitzWith_hjbHam hA.sBar_nonneg hA.continuousOn_r hA.continuousOn_f lam
  refine ⟨2 * K₀, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [dist_pi_le_iff (by positivity)]
  intro x
  rw [hjbField_def, hjbField_def]
  split_ifs with hx
  · let y : Fin (P.xi + 1) := ⟨x.val + 1, by omega⟩
    calc dist (hjbHam P.r P.f P.sBar lam (v x - v y))
          (hjbHam P.r P.f P.sBar lam (w x - w y))
      _ ≤ (K₀ : ℝ) * dist (v x - v y) (w x - w y) := hK₀.dist_le_mul _ _
      _ ≤ (K₀ : ℝ) * (dist (v x) (w x) + dist (v y) (w y)) := by
          gcongr
          rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
          calc |(v x - v y) - (w x - w y)| = |(v x - w x) - (v y - w y)| := by ring_nf
            _ ≤ |v x - w x| + |v y - w y| := abs_sub _ _
      _ ≤ (K₀ : ℝ) * (dist v w + dist v w) := by
          gcongr <;> exact dist_le_pi_dist v w _
      _ = ((2 * K₀ : ℝ≥0) : ℝ) * dist v w := by push_cast; ring
  · rw [dist_self]
    exact mul_nonneg (mul_nonneg zero_le_two K₀.coe_nonneg) dist_nonneg

/-- The HJB ODE value function $J^*_\lambda(x, t)$ defined globally via the unique global
Picard-Lindelöf solution of the autonomous Lipschitz HJB system (`ODE.globalSolution`), indexed by
$x \in \mathbb{N}$ (clamped at $\xi$ for $x \ge \xi$). -/
noncomputable def hjbVec (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ) (t : ℝ) :
    Fin (P.xi + 1) → ℝ :=
  ODE.globalSolution (hjbField P lam) (lipschitzWith_hjbField P hA lam).choose_spec
    (fun x ↦ -P.cm x.val) t

theorem hjbVec_def (P : SystemParams) (hA : IsAssumptionOne P) (lam t : ℝ) :
    hjbVec P hA lam t =
      ODE.globalSolution (hjbField P lam) (lipschitzWith_hjbField P hA lam).choose_spec
        (fun x ↦ -P.cm x.val) t := rfl

/-- Initial condition `hjbVec P hA lam 0 = fun x ↦ -P.cm x.val` at `t = 0`. -/
theorem hjbVec_zero (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ) :
    hjbVec P hA lam 0 = fun x ↦ -P.cm x.val := by
  simp only [hjbVec_def, ODE.globalSolution_zero]

/-- Scalar HJB value $J^*_\lambda(x, t)$ for $x \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
noncomputable def hjbValue (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ)
    (x : ℕ) (t : ℝ) : ℝ :=
  hjbVec P hA lam t ⟨min x P.xi, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem hjbValue_def (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ)
    (x : ℕ) (t : ℝ) :
    hjbValue P hA lam x t =
      hjbVec P hA lam t ⟨min x P.xi, Nat.lt_succ_of_le (min_le_right _ _)⟩ := rfl

/-- Marginal value of one less deterioration unit, $\Delta_\lambda(x, t) =
J^*_\lambda(x, t) - J^*_\lambda(x + 1, t)$. -/
noncomputable def hjbDelta (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ)
    (x : ℕ) (t : ℝ) : ℝ :=
  hjbValue P hA lam x t - hjbValue P hA lam (x + 1) t

/-- Second difference $\Delta^2_\lambda(x, t) = \Delta_\lambda(x, t) - \Delta_\lambda(x + 1, t)$. -/
noncomputable def hjbDelta2 (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ)
    (x : ℕ) (t : ℝ) : ℝ :=
  hjbDelta P hA lam x t - hjbDelta P hA lam (x + 1) t

theorem hjbDelta_def (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ) (x : ℕ) (t : ℝ) :
    hjbDelta P hA lam x t = hjbValue P hA lam x t - hjbValue P hA lam (x + 1) t := rfl

theorem hjbDelta2_def (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ) (x : ℕ) (t : ℝ) :
    hjbDelta2 P hA lam x t = hjbDelta P hA lam x t - hjbDelta P hA lam (x + 1) t := rfl

/-- Boundary condition $J^*_\lambda(x, 0) = -c_m(x)$ for $x \le \xi$. -/
@[simp]
theorem hjbValue_zero (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ)
    {x : ℕ} (hx : x ≤ P.xi) :
    hjbValue P hA lam x 0 = -P.cm x := by
  simp only [hjbValue, hjbVec, ODE.globalSolution_zero, min_eq_left hx]

/-- Global $C^1$ derivative identity for `hjbValue`: for $x < \xi$,
$\partial_t J^*_\lambda(x, t) = \mathrm{hjbHam}(r, f, \bar{s}, \lambda, \Delta_\lambda(x, t))$,
and for $x \ge \xi$, $\partial_t J^*_\lambda(x, t) = 0$. -/
theorem hasDerivAt_hjbValue (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ)
    (x : ℕ) (t : ℝ) :
    HasDerivAt (fun u ↦ hjbValue P hA lam x u)
      (if x < P.xi then hjbHam P.r P.f P.sBar lam (hjbDelta P hA lam x t) else 0) t := by
  let idx : Fin (P.xi + 1) := ⟨min x P.xi, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hvec : HasDerivAt (hjbVec P hA lam) (hjbField P lam (hjbVec P hA lam t)) t :=
    ODE.hasDerivAt_globalSolution (hjbField P lam)
      (lipschitzWith_hjbField P hA lam).choose_spec (fun y ↦ -P.cm y.val) t
  have hproj : HasDerivAt (fun u ↦ hjbValue P hA lam x u)
      (hjbField P lam (hjbVec P hA lam t) idx) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (P.xi + 1) ↦ ℝ)
      idx).hasFDerivAt.comp_hasDerivAt t hvec
  refine hproj.congr_deriv ?_
  rw [hjbField_def]
  by_cases hx : x < P.xi
  · have hidx_lt : idx.val < P.xi := by simp only [idx, min_eq_left hx.le, hx]
    rw [ite_eq_left hx, dite_eq_left hidx_lt]
    congr 1
    simp only [hjbDelta_def, hjbValue, idx, min_eq_left hx.le, min_eq_left (Nat.succ_le_of_lt hx)]
  · have hidx_nlt : ¬ idx.val < P.xi := by
      simp only [idx, min_eq_right (Nat.le_of_not_lt hx), lt_self_iff_false, not_false_eq_true]
    rw [ite_eq_right hx, dite_eq_right hidx_nlt]

/-- Continuous differentiability / continuity of `t ↦ hjbValue P hA lam x t`. -/
theorem continuous_hjbValue (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ) (x : ℕ) :
    Continuous (fun t ↦ hjbValue P hA lam x t) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_hjbValue P hA lam x t).continuousAt

/-- At the failure boundary `x = P.xi` (or any `x ≥ P.xi`), `hjbValue` is identically
`-P.cm P.xi`. -/
@[simp]
theorem hjbValue_top (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ)
    {x : ℕ} (hx : P.xi ≤ x) (t : ℝ) :
    hjbValue P hA lam x t = -P.cm P.xi := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun s ↦ hjbValue P hA lam x s) 0 u := fun u ↦ by
    simpa only [not_lt.mpr hx, ↓reduceIte] using hasDerivAt_hjbValue P hA lam x u
  have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
    fun u ↦ (hderiv u).deriv
  have h0 : hjbValue P hA lam x 0 = -P.cm P.xi := by
    simp only [hjbValue, hjbVec, ODE.globalSolution_zero, min_eq_right hx]
  rw [hconst t 0, h0]

/-- Continuity of `t ↦ hjbDelta P hA lam x t`. -/
theorem continuous_hjbDelta (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ) (x : ℕ) :
    Continuous (fun t ↦ hjbDelta P hA lam x t) :=
  (continuous_hjbValue P hA lam x).sub (continuous_hjbValue P hA lam (x + 1))

/-- Continuity of `t ↦ hjbDelta2 P hA lam x t`. -/
theorem continuous_hjbDelta2 (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ) (x : ℕ) :
    Continuous (fun t ↦ hjbDelta2 P hA lam x t) :=
  (continuous_hjbDelta P hA lam x).sub (continuous_hjbDelta P hA lam (x + 1))

/-- Derivative of `hjbDelta`: for `x < P.xi`, `∂_t Δ = ∂_t J^*(x, t) - ∂_t J^*(x + 1, t)`. -/
theorem hasDerivAt_hjbDelta (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ)
    (x : ℕ) (t : ℝ) :
    HasDerivAt (fun u ↦ hjbDelta P hA lam x u)
      ((if x < P.xi then hjbHam P.r P.f P.sBar lam (hjbDelta P hA lam x t) else 0) -
        (if x + 1 < P.xi then hjbHam P.r P.f P.sBar lam (hjbDelta P hA lam (x + 1) t) else 0)) t :=
  (hasDerivAt_hjbValue P hA lam x t).sub (hasDerivAt_hjbValue P hA lam (x + 1) t)

/-- Uniqueness of solutions to the HJB ODE system: any global $C^1$ family $W : \mathbb{R} \to
\mathrm{Fin}(\xi + 1) \to \mathbb{R}$ solving `W' = hjbField P lam ∘ W` with `W 0 = -cm` equals
`hjbVec P hA lam`. -/
theorem eq_hjbVec_of_hasDerivAt (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ)
    {W : ℝ → Fin (P.xi + 1) → ℝ} (hW0 : W 0 = fun x ↦ -P.cm x.val)
    (hW : ∀ t, HasDerivAt W (hjbField P lam (W t)) t) :
    W = hjbVec P hA lam := by
  have heq := ODE.eq_globalSolution (hjbField P lam)
    (lipschitzWith_hjbField P hA lam).choose_spec hW
  rw [hW0] at heq
  exact heq

/-- Canonical smallest optimal feedback rate $s^*_{\min}(x, t)$ (set to $0$ for $x \ge \xi$). -/
noncomputable def optRateMin (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ)
    (x : ℕ) (t : ℝ) : ℝ :=
  if x < P.xi then optRateSelectorMin P.r P.f P.sBar lam (hjbDelta P hA lam x t) else 0

/-- Canonical largest optimal feedback rate $s^*_{\max}(x, t)$ (set to $0$ for $x \ge \xi$). -/
noncomputable def optRateMax (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ)
    (x : ℕ) (t : ℝ) : ℝ :=
  if x < P.xi then optRateSelectorMax P.r P.f P.sBar lam (hjbDelta P hA lam x t) else 0

theorem optRateMin_def (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ) (x : ℕ) (t : ℝ) :
    optRateMin P hA lam x t =
      if x < P.xi then optRateSelectorMin P.r P.f P.sBar lam (hjbDelta P hA lam x t) else 0 :=
  rfl

theorem optRateMax_def (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ) (x : ℕ) (t : ℝ) :
    optRateMax P hA lam x t =
      if x < P.xi then optRateSelectorMax P.r P.f P.sBar lam (hjbDelta P hA lam x t) else 0 :=
  rfl

/-- Admissible range `[0, P.sBar]` for `optRateMin`. -/
theorem optRateMin_mem_Icc (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ)
    (x : ℕ) (t : ℝ) : optRateMin P hA lam x t ∈ Icc 0 P.sBar := by
  rw [optRateMin_def]; split_ifs
  · exact (optRateSelectorMin_mem_and_isMaxOn hA.sBar_nonneg hA.continuousOn_r hA.continuousOn_f
      lam _).1
  · exact ⟨le_rfl, hA.sBar_nonneg⟩

/-- Admissible range `[0, P.sBar]` for `optRateMax`. -/
theorem optRateMax_mem_Icc (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ)
    (x : ℕ) (t : ℝ) : optRateMax P hA lam x t ∈ Icc 0 P.sBar := by
  rw [optRateMax_def]; split_ifs
  · exact (optRateSelectorMax_mem_and_isMaxOn hA.sBar_nonneg hA.continuousOn_r hA.continuousOn_f
      lam _).1
  · exact ⟨le_rfl, hA.sBar_nonneg⟩

/-- Pointwise stage optimality of `optRateMin` at non-failed states `x < P.xi`. -/
theorem isMaxOn_optRateMin (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ)
    {x : ℕ} (hx : x < P.xi) (t : ℝ) :
    IsMaxOn (hjbStage P.r P.f lam (hjbDelta P hA lam x t)) (Icc 0 P.sBar)
      (optRateMin P hA lam x t) := by
  rw [optRateMin_def, ite_eq_left hx]
  exact (optRateSelectorMin_mem_and_isMaxOn hA.sBar_nonneg hA.continuousOn_r hA.continuousOn_f
    lam _).2

/-- Pointwise stage optimality of `optRateMax` at non-failed states `x < P.xi`. -/
theorem isMaxOn_optRateMax (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ)
    {x : ℕ} (hx : x < P.xi) (t : ℝ) :
    IsMaxOn (hjbStage P.r P.f lam (hjbDelta P hA lam x t)) (Icc 0 P.sBar)
      (optRateMax P hA lam x t) := by
  rw [optRateMax_def, ite_eq_left hx]
  exact (optRateSelectorMax_mem_and_isMaxOn hA.sBar_nonneg hA.continuousOn_r hA.continuousOn_f
    lam _).2

/-- Attainment of `hjbHam` by `optRateMin` at non-failed states `x < P.xi`. -/
theorem hjbHam_eq_stage_optRateMin (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ)
    {x : ℕ} (hx : x < P.xi) (t : ℝ) :
    hjbHam P.r P.f P.sBar lam (hjbDelta P hA lam x t) =
      hjbStage P.r P.f lam (hjbDelta P hA lam x t) (optRateMin P hA lam x t) := by
  obtain ⟨s₀, hs₀, _, heq₀⟩ := exists_isMaxOn_hjbStage hA.sBar_nonneg hA.continuousOn_r
    hA.continuousOn_f lam (hjbDelta P hA lam x t)
  exact le_antisymm (heq₀ ▸ isMaxOn_optRateMin P hA lam hx t hs₀)
    (hjbStage_le_hjbHam hA.continuousOn_r hA.continuousOn_f lam _
      (optRateMin_mem_Icc P hA lam x t))

/-- Attainment of `hjbHam` by `optRateMax` at non-failed states `x < P.xi`. -/
theorem hjbHam_eq_stage_optRateMax (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ)
    {x : ℕ} (hx : x < P.xi) (t : ℝ) :
    hjbHam P.r P.f P.sBar lam (hjbDelta P hA lam x t) =
      hjbStage P.r P.f lam (hjbDelta P hA lam x t) (optRateMax P hA lam x t) := by
  obtain ⟨s₀, hs₀, _, heq₀⟩ := exists_isMaxOn_hjbStage hA.sBar_nonneg hA.continuousOn_r
    hA.continuousOn_f lam (hjbDelta P hA lam x t)
  exact le_antisymm (heq₀ ▸ isMaxOn_optRateMax P hA lam hx t hs₀)
    (hjbStage_le_hjbHam hA.continuousOn_r hA.continuousOn_f lam _
      (optRateMax_mem_Icc P hA lam x t))

end HJBODESystem

section HJBVerification

/-- A Markov feedback policy `π x k` giving the production rate at deterioration state
`x : Fin (xi + 1)` and remaining time `k : ℝ`. -/
abbrev FeedbackPolicy (xi : ℕ) := Fin (xi + 1) → ℝ → ℝ

/-- Admissibility of a Markov feedback policy `π`: measurable in remaining time `k`, valued in
`[0, P.sBar]`, and switched off (`π ξ k = 0`) at the failure threshold `ξ`. -/
def IsAdmissibleFeedback (P : SystemParams) (π : FeedbackPolicy P.xi) : Prop :=
  (∀ x, Measurable (π x)) ∧
    (∀ x k, π x k ∈ Icc 0 P.sBar) ∧
    (∀ k, π ⟨P.xi, Nat.lt_succ_self P.xi⟩ k = 0)

theorem isAdmissibleFeedback_def (P : SystemParams) (π : FeedbackPolicy P.xi) :
    IsAdmissibleFeedback P π ↔
      (∀ x, Measurable (π x)) ∧ (∀ x k, π x k ∈ Icc 0 P.sBar) ∧
        (∀ k, π ⟨P.xi, Nat.lt_succ_self P.xi⟩ k = 0) :=
  Iff.rfl

/-- Time-dependent forward CTMC generator `Q(s)` induced on `Fin (P.xi + 1)` over elapsed time
`s ∈ [0, T]` (remaining time `T - s`) by feedback policy `π` and base rate `lam`. -/
def feedbackGenerator (P : SystemParams) (lam : ℝ) (π : FeedbackPolicy P.xi) (T s : ℝ) :
    Matrix (Fin (P.xi + 1)) (Fin (P.xi + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.val < P.xi then
      if j.val = i.val + 1 then lam * P.f (π i (T - s))
      else if j = i then -(lam * P.f (π i (T - s)))
      else 0
    else 0

theorem feedbackGenerator_def (P : SystemParams) (lam : ℝ) (π : FeedbackPolicy P.xi)
    (T s : ℝ) (i j : Fin (P.xi + 1)) :
    feedbackGenerator P lam π T s i j =
      if i.val < P.xi then
        if j.val = i.val + 1 then lam * P.f (π i (T - s))
        else if j = i then -(lam * P.f (π i (T - s)))
        else 0
      else 0 := rfl

private lemma feedbackGenerator_row_sum_zero (P : SystemParams) (lam : ℝ)
    (π : FeedbackPolicy P.xi) (T s : ℝ) (i : Fin (P.xi + 1)) :
    ∑ j : Fin (P.xi + 1), feedbackGenerator P lam π T s i j = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  by_cases hi : i.val < P.xi
  · let iSucc : Fin (P.xi + 1) := ⟨i.val + 1, by omega⟩
    have hiSucc_ne : iSucc ≠ i := Fin.ne_of_val_ne (by simp [iSucc])
    have hdiag : feedbackGenerator P lam π T s i i = -(lam * P.f (π i (T - s))) := by
      rw [feedbackGenerator_def, ite_eq_left hi, ite_eq_right (by omega), ite_eq_left rfl]
    have hsum : ∑ j ∈ Finset.univ.erase i, feedbackGenerator P lam π T s i j =
        lam * P.f (π i (T - s)) := by
      rw [Finset.sum_eq_single iSucc]
      · rw [feedbackGenerator_def, ite_eq_left hi, ite_eq_left rfl]
      · intro j hj1 hj2
        rw [feedbackGenerator_def, ite_eq_left hi]
        have hj_ne_succ : j.val ≠ i.val + 1 := fun h ↦ hj2 (Fin.ext h)
        have hj_ne_i : j ≠ i := Finset.ne_of_mem_erase hj1
        rw [ite_eq_right hj_ne_succ, ite_eq_right hj_ne_i]
      · intro hnot
        exact absurd (Finset.mem_erase.mpr ⟨hiSucc_ne, Finset.mem_univ iSucc⟩) hnot
    rw [hdiag, hsum, neg_add_cancel]
  · have hdiag : feedbackGenerator P lam π T s i i = 0 := by
      rw [feedbackGenerator_def, ite_eq_right hi]
    have hsum : ∑ j ∈ Finset.univ.erase i, feedbackGenerator P lam π T s i j = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [feedbackGenerator_def, ite_eq_right hi]
    rw [hdiag, hsum, add_zero]

private lemma isMarkovGenerator_feedbackGenerator {P : SystemParams} (hA : IsAssumptionOne P)
    {lam : ℝ} (hlam : 0 ≤ lam) {π : FeedbackPolicy P.xi} (hπ : IsAdmissibleFeedback P π)
    (T s : ℝ) : (feedbackGenerator P lam π T s).IsMarkovGenerator := by
  refine ⟨fun {i j} hij ↦ ?_, feedbackGenerator_row_sum_zero P lam π T s⟩
  rw [feedbackGenerator_def]
  split_ifs with hi hj1 hj2
  · exact mul_nonneg hlam (hA.f_nonneg (hπ.2.1 i (T - s)))
  · exact absurd hj2.symm hij
  · exact le_rfl
  · exact le_rfl

private lemma isLocallyIntegrableGenerator_feedbackGenerator {P : SystemParams}
    (hA : IsAssumptionOne P) {lam : ℝ} (hlam : 0 ≤ lam) {π : FeedbackPolicy P.xi}
    (hπ : IsAdmissibleFeedback P π) (T : ℝ) :
    Matrix.IsLocallyIntegrableGenerator (feedbackGenerator P lam π T) := by
  have hf_meas : Measurable ((Icc 0 P.sBar).piecewise P.f 0) :=
    hA.continuousOn_f.measurable_piecewise continuousOn_const measurableSet_Icc
  have hmeas_entry (i j : Fin (P.xi + 1)) :
      Measurable (fun s ↦ feedbackGenerator P lam π T s i j) := by
    have hcomp : Measurable (fun s ↦ P.f (π i (T - s))) := by
      have heq : (fun s ↦ P.f (π i (T - s))) =
          fun s ↦ ((Icc 0 P.sBar).piecewise P.f 0) (π i (T - s)) := by
        funext s; exact (Set.piecewise_eq_of_mem _ _ _ (hπ.2.1 i (T - s))).symm
      rw [heq]
      exact hf_meas.comp ((hπ.1 i).comp (measurable_const.sub measurable_id))
    simp only [feedbackGenerator_def]
    split_ifs <;> [exact measurable_const.mul hcomp; exact (measurable_const.mul hcomp).neg;
      exact measurable_const; exact measurable_const]
  have hmeas : Measurable (feedbackGenerator P lam π T) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ hmeas_entry i j
  refine Matrix.isLocallyIntegrableGenerator_of_bounded hmeas
    (fun s _ ↦ isMarkovGenerator_feedbackGenerator hA hlam hπ T s)
    (C := (P.xi + 1 : ℝ) * (lam * P.f P.sBar)) fun s _ ↦ ?_
  rw [Matrix.totalOffDiagRate_def]
  calc ∑ i : Fin (P.xi + 1), ∑ j ∈ Finset.univ.erase i, feedbackGenerator P lam π T s i j
    _ ≤ ∑ _i : Fin (P.xi + 1), (lam * P.f P.sBar) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : i.val < P.xi
        · let iSucc : Fin (P.xi + 1) := ⟨i.val + 1, by omega⟩
          have hsum : ∑ j ∈ Finset.univ.erase i, feedbackGenerator P lam π T s i j =
              lam * P.f (π i (T - s)) := by
            rw [Finset.sum_eq_single iSucc]
            · rw [feedbackGenerator_def, ite_eq_left hi, ite_eq_left rfl]
            · intro j hj1 hj2
              rw [feedbackGenerator_def, ite_eq_left hi]
              have hj_ne_succ : j.val ≠ i.val + 1 := fun h ↦ hj2 (Fin.ext h)
              have hj_ne_i : j ≠ i := Finset.ne_of_mem_erase hj1
              rw [ite_eq_right hj_ne_succ, ite_eq_right hj_ne_i]
            · intro hnot
              exact absurd (Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp [iSucc]),
                Finset.mem_univ iSucc⟩) hnot
          rw [hsum]
          exact mul_le_mul_of_nonneg_left (hA.f_le_sBar (hπ.2.1 i (T - s))) hlam
        · rw [Finset.sum_eq_zero fun j _ ↦ by rw [feedbackGenerator_def, ite_eq_right hi]]
          exact mul_nonneg hlam (hA.f_nonneg ⟨hA.sBar_nonneg, le_rfl⟩)
    _ = (P.xi + 1 : ℝ) * (lam * P.f P.sBar) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- Initial point-mass probability vector on `EuclideanSpace ℝ (Fin (xi + 1))` concentrated at
state `x₀`. -/
noncomputable def pointMassVec (xi : ℕ) (x₀ : Fin (xi + 1)) :
    EuclideanSpace ℝ (Fin (xi + 1)) :=
  WithLp.toLp 2 (fun y ↦ if y = x₀ then (1 : ℝ) else 0)

theorem pointMassVec_apply (xi : ℕ) (x₀ y : Fin (xi + 1)) :
    pointMassVec xi x₀ y = if y = x₀ then 1 else 0 := rfl

private lemma pointMassVec_mem_simplex (xi : ℕ) (x₀ : Fin (xi + 1)) :
    (∀ y, 0 ≤ pointMassVec xi x₀ y) ∧ ∑ y, pointMassVec xi x₀ y = 1 := by
  refine ⟨fun y ↦ by rw [pointMassVec_apply]; split_ifs <;> norm_num, ?_⟩
  simp only [pointMassVec_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Forward state distribution `p(s)` on `Fin (P.xi + 1)` at elapsed time `s ∈ [0, T]` under
feedback policy `π` starting at `x₀`. -/
noncomputable def feedbackDist (P : SystemParams) (lam : ℝ) (π : FeedbackPolicy P.xi)
    (x₀ : Fin (P.xi + 1)) (T s : ℝ) : EuclideanSpace ℝ (Fin (P.xi + 1)) :=
  Matrix.markovFlow (feedbackGenerator P lam π T) (pointMassVec P.xi x₀) s

theorem feedbackDist_def (P : SystemParams) (lam : ℝ) (π : FeedbackPolicy P.xi)
    (x₀ : Fin (P.xi + 1)) (T s : ℝ) :
    feedbackDist P lam π x₀ T s =
      Matrix.markovFlow (feedbackGenerator P lam π T) (pointMassVec P.xi x₀) s := rfl

/-- Expected profit over horizon `[0, T]` starting at `(x₀, T)` under admissible feedback policy
`π`. -/
noncomputable def feedbackProfit (P : SystemParams) (lam : ℝ) (π : FeedbackPolicy P.xi)
    (x₀ : Fin (P.xi + 1)) (T : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..T, ∑ y : Fin (P.xi + 1), feedbackDist P lam π x₀ T s y * P.r (π y (T - s))) -
    ∑ y : Fin (P.xi + 1), feedbackDist P lam π x₀ T T y * P.cm y.val

theorem feedbackProfit_def (P : SystemParams) (lam : ℝ) (π : FeedbackPolicy P.xi)
    (x₀ : Fin (P.xi + 1)) (T : ℝ) :
    feedbackProfit P lam π x₀ T =
      (∫ s in (0 : ℝ)..T, ∑ y : Fin (P.xi + 1), feedbackDist P lam π x₀ T s y * P.r (π y (T - s))) -
        ∑ y : Fin (P.xi + 1), feedbackDist P lam π x₀ T T y * P.cm y.val := rfl

private lemma measurable_r_comp {P : SystemParams} (hA : IsAssumptionOne P)
    {π : FeedbackPolicy P.xi} (hπ : IsAdmissibleFeedback P π) (T : ℝ) (y : Fin (P.xi + 1)) :
    Measurable (fun s ↦ P.r (π y (T - s))) := by
  have hr_meas : Measurable ((Icc 0 P.sBar).piecewise P.r 0) :=
    hA.continuousOn_r.measurable_piecewise continuousOn_const measurableSet_Icc
  have heq : (fun s ↦ P.r (π y (T - s))) =
      fun s ↦ ((Icc 0 P.sBar).piecewise P.r 0) (π y (T - s)) := by
    funext s; exact (Set.piecewise_eq_of_mem _ _ _ (hπ.2.1 y (T - s))).symm
  rw [heq]
  exact hr_meas.comp ((hπ.1 y).comp (measurable_const.sub measurable_id))

private lemma intervalIntegrable_feedback_reward {P : SystemParams} (hA : IsAssumptionOne P)
    {lam : ℝ} (hlam : 0 ≤ lam) {π : FeedbackPolicy P.xi} (hπ : IsAdmissibleFeedback P π)
    (x₀ : Fin (P.xi + 1)) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun s ↦ ∑ y : Fin (P.xi + 1),
      feedbackDist P lam π x₀ T s y * P.r (π y (T - s))) volume 0 T := by
  have hgen := isLocallyIntegrableGenerator_feedbackGenerator hA hlam hπ T
  have hcont_flow := Matrix.continuousOn_markovFlow hgen (pointMassVec P.xi x₀) hT
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA.continuousOn_r
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ?_
  refine (integrableOn_const (C := max M 0) (hs := measure_Icc_lt_top.ne)).mono' ?_ ?_
  · refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun y _ ↦ ?_
    have hcy : ContinuousOn (fun s ↦ feedbackDist P lam π x₀ T s y) (Icc 0 T) :=
      (EuclideanSpace.proj y).continuous.comp_continuousOn hcont_flow
    exact (hcy.aestronglyMeasurable measurableSet_Icc).mul
      (measurable_r_comp hA hπ T y).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hsimp := Matrix.markovFlow_mem_simplex hgen (pointMassVec_mem_simplex P.xi x₀) hs.1
    rw [Real.norm_eq_abs]
    calc |∑ y : Fin (P.xi + 1), feedbackDist P lam π x₀ T s y * P.r (π y (T - s))|
      _ ≤ ∑ y : Fin (P.xi + 1),
            |feedbackDist P lam π x₀ T s y * P.r (π y (T - s))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : Fin (P.xi + 1), feedbackDist P lam π x₀ T s y * |P.r (π y (T - s))| := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have hnn : 0 ≤ feedbackDist P lam π x₀ T s y := hsimp.1 y
          rw [abs_mul, abs_of_nonneg hnn]
      _ ≤ ∑ y : Fin (P.xi + 1), feedbackDist P lam π x₀ T s y * max M 0 := by
          refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
            ((Real.norm_eq_abs _ ▸ hM _ (hπ.2.1 y (T - s))).trans (le_max_left M 0)) (hsimp.1 y)
      _ = max M 0 := by
          have hsum1 : ∑ y : Fin (P.xi + 1), feedbackDist P lam π x₀ T s y = 1 := hsimp.2
          rw [← Finset.sum_mul, hsum1, one_mul]

private lemma ac_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ s, f i t) a b := by
  classical
  induction s using Finset.induction with
  | empty =>
      simpa only [Finset.sum_empty] using
        ((LipschitzWith.const (0 : ℝ)).lipschitzOnWith).absolutelyContinuousOnInterval
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma ac_hjbValue_sub (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ)
    (y : Fin (P.xi + 1)) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (fun s ↦ hjbValue P hA lam y.val (T - s)) 0 T := by
  let dV : ℝ → ℝ := fun s ↦ -(if y.val < P.xi then
    hjbHam P.r P.f P.sBar lam (hjbDelta P hA lam y.val (T - s)) else 0)
  have hdV_cont : ContinuousOn dV (Icc 0 T) := by
    by_cases hy : y.val < P.xi
    · simp only [dV, ite_eq_left hy]
      exact ((lipschitzWith_hjbHam hA.sBar_nonneg hA.continuousOn_r hA.continuousOn_f
        lam).choose_spec.continuous.comp ((continuous_hjbDelta P hA lam y.val).comp
          (continuous_const.sub continuous_id))).neg.continuousOn
    · simp only [dV, ite_eq_right hy, neg_zero]
      exact continuousOn_const
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hdV_cont
  have hderiv : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun u ↦ hjbValue P hA lam y.val (T - u))
      (dV s) (Icc 0 T) s := fun s _ ↦ by
    have hv := hasDerivAt_hjbValue P hA lam y.val (T - s)
    have hlin : HasDerivAt (fun u : ℝ ↦ T - u) (-1) s := (hasDerivAt_id' s).const_sub T
    exact (hv.comp s hlin).hasDerivWithinAt.congr_deriv (by simp [dV])
  have hlip : LipschitzOnWith C.toNNReal (fun s ↦ hjbValue P hA lam y.val (T - s)) (Icc 0 T) :=
    (convex_Icc (0 : ℝ) T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun s hs ↦ hderiv s hs) fun s hs ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
          Real.coe_toNNReal _ ((norm_nonneg (dV 0)).trans (hC 0 ⟨le_rfl, hT⟩))]
        exact Real.norm_eq_abs (dV s) ▸ hC s hs
  rw [← uIcc_of_le hT] at hlip
  exact hlip.absolutelyContinuousOnInterval

private lemma ac_coord_proj {n : ℕ} (y : Fin n) {γ : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    AbsolutelyContinuousOnInterval (fun s ↦ γ s y) a b := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj y
  exact L.lipschitzWith.comp_absolutelyContinuousOnInterval hγ

private lemma feedbackFlow_coord_deriv_sum (P : SystemParams) (lam : ℝ)
    (π : FeedbackPolicy P.xi) (x₀ : Fin (P.xi + 1)) (T s : ℝ) (v : Fin (P.xi + 1) → ℝ) :
    (∑ i : Fin (P.xi + 1),
      ((∑ j ∈ Finset.univ.erase i, feedbackDist P lam π x₀ T s j *
          feedbackGenerator P lam π T s j i) -
        feedbackDist P lam π x₀ T s i *
          ∑ j ∈ Finset.univ.erase i, feedbackGenerator P lam π T s i j) * v i) =
      ∑ j : Fin (P.xi + 1), feedbackDist P lam π x₀ T s j *
        (if hj : j.val < P.xi then
          lam * P.f (π j (T - s)) * (v ⟨j.val + 1, by omega⟩ - v j) else 0) := by
  have h1 : ∀ i : Fin (P.xi + 1),
      (∑ j ∈ Finset.univ.erase i, feedbackDist P lam π x₀ T s j *
          feedbackGenerator P lam π T s j i) -
        feedbackDist P lam π x₀ T s i *
          ∑ j ∈ Finset.univ.erase i, feedbackGenerator P lam π T s i j =
      ∑ j : Fin (P.xi + 1), feedbackDist P lam π x₀ T s j *
        feedbackGenerator P lam π T s j i := by
    intro i
    have hsum0 := feedbackGenerator_row_sum_zero P lam π T s i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      eq_neg_of_add_eq_zero_right hsum0]
    ring
  simp_rw [h1, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  by_cases hj : j.val < P.xi
  · rw [dite_eq_left hj]
    let jSucc : Fin (P.xi + 1) := ⟨j.val + 1, by omega⟩
    have hjSucc_ne : jSucc ≠ j := Fin.ne_of_val_ne (by simp [jSucc])
    have hsplit : (∑ i : Fin (P.xi + 1), feedbackGenerator P lam π T s j i * v i) =
        feedbackGenerator P lam π T s j j * v j +
          feedbackGenerator P lam π T s j jSucc * v jSucc := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjSucc_ne, Finset.mem_univ jSucc⟩),
        add_left_comm]
      have hrest : ∑ i ∈ (Finset.univ.erase j).erase jSucc,
          feedbackGenerator P lam π T s j i * v i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi1 : i ≠ jSucc := (Finset.mem_erase.mp hi).1
        have hi2 : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        rw [feedbackGenerator_def, ite_eq_left hj, ite_eq_right (fun h ↦ hi1 (Fin.ext h)),
          ite_eq_right hi2, zero_mul]
      rw [hrest, add_zero, add_comm]
    have hdiag : feedbackGenerator P lam π T s j j = -(lam * P.f (π j (T - s))) := by
      rw [feedbackGenerator_def, ite_eq_left hj, ite_eq_right (by omega), ite_eq_left rfl]
    have hsucc : feedbackGenerator P lam π T s j jSucc = lam * P.f (π j (T - s)) := by
      rw [feedbackGenerator_def, ite_eq_left hj, ite_eq_left rfl]
    rw [hsplit, hdiag, hsucc]
    simp only [jSucc]; ring
  · rw [dite_eq_right hj]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [feedbackGenerator_def, ite_eq_right hj, zero_mul]

private lemma feedbackProfit_potential_bounds {P : SystemParams} (hA : IsAssumptionOne P)
    (hr0 : P.r 0 = 0) {lam : ℝ} (hlam : 0 ≤ lam) {π : FeedbackPolicy P.xi}
    (hπ : IsAdmissibleFeedback P π) (x₀ : Fin (P.xi + 1)) {T : ℝ} (hT : 0 ≤ T) :
    (∀ s ∈ Icc 0 T,
      let Φ' := ∑ y : Fin (P.xi + 1),
        (((∑ j ∈ Finset.univ.erase y, feedbackDist P lam π x₀ T s j *
            feedbackGenerator P lam π T s j y) -
          feedbackDist P lam π x₀ T s y *
            ∑ j ∈ Finset.univ.erase y, feedbackGenerator P lam π T s y j) *
          hjbValue P hA lam y.val (T - s) -
          feedbackDist P lam π x₀ T s y *
            (if y.val < P.xi then hjbHam P.r P.f P.sBar lam (hjbDelta P hA lam y.val (T - s))
              else 0))
      Φ' ≤ - ∑ y : Fin (P.xi + 1), feedbackDist P lam π x₀ T s y * P.r (π y (T - s))) ∧
    feedbackProfit P lam π x₀ T ≤ hjbValue P hA lam x₀.val T := by
  let gen := isLocallyIntegrableGenerator_feedbackGenerator hA hlam hπ T
  let Φ : ℝ → ℝ := fun s ↦ ∑ y : Fin (P.xi + 1),
    feedbackDist P lam π x₀ T s y * hjbValue P hA lam y.val (T - s)
  let Φ' : ℝ → ℝ := fun s ↦ ∑ y : Fin (P.xi + 1),
    (((∑ j ∈ Finset.univ.erase y, feedbackDist P lam π x₀ T s j *
        feedbackGenerator P lam π T s j y) -
      feedbackDist P lam π x₀ T s y *
        ∑ j ∈ Finset.univ.erase y, feedbackGenerator P lam π T s y j) *
      hjbValue P hA lam y.val (T - s) -
      feedbackDist P lam π x₀ T s y *
        (if y.val < P.xi then hjbHam P.r P.f P.sBar lam (hjbDelta P hA lam y.val (T - s))
          else 0))
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 T :=
    ac_finset_sum Finset.univ fun y _ ↦
      (ac_coord_proj y (Matrix.absolutelyContinuousOnInterval_markovFlow gen
        (pointMassVec P.xi x₀) hT)).mul (ac_hjbValue_sub P hA lam y hT)
  have hΦ_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 T), HasDerivAt Φ (Φ' s) s := by
    filter_upwards [Matrix.ae_hasDerivAt_markovFlow gen (pointMassVec P.xi x₀) hT] with s hs
    have hterm : ∀ y : Fin (P.xi + 1),
        HasDerivAt (fun u ↦ feedbackDist P lam π x₀ T u y * hjbValue P hA lam y.val (T - u))
          (((∑ j ∈ Finset.univ.erase y, feedbackDist P lam π x₀ T s j *
              feedbackGenerator P lam π T s j y) -
            feedbackDist P lam π x₀ T s y *
              ∑ j ∈ Finset.univ.erase y, feedbackGenerator P lam π T s y j) *
            hjbValue P hA lam y.val (T - s) -
            feedbackDist P lam π x₀ T s y *
              (if y.val < P.xi then hjbHam P.r P.f P.sBar lam (hjbDelta P hA lam y.val (T - s))
                else 0)) s := fun y ↦ by
      have hp_y : HasDerivAt (fun u ↦ feedbackDist P lam π x₀ T u y)
          ((EuclideanSpace.proj y : EuclideanSpace ℝ (Fin (P.xi + 1)) →L[ℝ] ℝ)
            (WithLp.toLp 2 fun i ↦
              ∑ j ∈ Finset.univ.erase i, feedbackDist P lam π x₀ T s j *
                feedbackGenerator P lam π T s j i -
              feedbackDist P lam π x₀ T s i *
                ∑ j ∈ Finset.univ.erase i, feedbackGenerator P lam π T s i j)) s :=
        (EuclideanSpace.proj y : EuclideanSpace ℝ (Fin (P.xi + 1)) →L[ℝ]
          ℝ).hasFDerivAt.comp_hasDerivAt s hs
      have hv_y : HasDerivAt (fun u ↦ hjbValue P hA lam y.val (T - u))
          ((if y.val < P.xi then hjbHam P.r P.f P.sBar lam (hjbDelta P hA lam y.val (T - s))
            else 0) * (-1)) s :=
        (hasDerivAt_hjbValue P hA lam y.val (T - s)).comp s ((hasDerivAt_id' s).const_sub T)
      refine (hp_y.mul hv_y).congr_deriv ?_
      dsimp only
      rw [PiLp.proj_apply]
      ring
    exact HasDerivAt.fun_sum fun y _ ↦ hterm y
  have hΦ_uIoc : ∀ᵐ s, s ∈ uIoc 0 T → HasDerivAt Φ (Φ' s) s := by
    have hIcc : ∀ᵐ s, s ∈ Icc 0 T → HasDerivAt Φ (Φ' s) s :=
      (ae_restrict_iff' measurableSet_Icc).mp hΦ_deriv
    filter_upwards [hIcc] with s hs hmem
    exact hs (Ioc_subset_Icc_self (uIoc_of_le hT ▸ hmem))
  have hΦ'_int : IntervalIntegrable Φ' volume 0 T :=
    hΦ_ac.intervalIntegrable_of_ae_hasDerivAt hΦ_uIoc
  have hFTC : ∫ s in (0 : ℝ)..T, Φ' s = Φ T - Φ 0 :=
    hΦ_ac.integral_eq_sub_of_ae_hasDerivAt hΦ_uIoc
  have hΦ0 : Φ 0 = hjbValue P hA lam x₀.val T := by
    simp only [Φ, feedbackDist, Matrix.markovFlow_zero, pointMassVec_apply, sub_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hΦT : Φ T = - ∑ y : Fin (P.xi + 1), feedbackDist P lam π x₀ T T y * P.cm y.val := by
    dsimp only [Φ]
    rw [Finset.sum_congr rfl fun y _ ↦ by
      rw [sub_self, hjbValue_zero P hA lam (Nat.le_of_lt_succ y.isLt), mul_neg]]
    rw [Finset.sum_neg_distrib]
  have hpt : ∀ s ∈ Icc 0 T,
      Φ' s ≤ - ∑ y : Fin (P.xi + 1), feedbackDist P lam π x₀ T s y * P.r (π y (T - s)) := by
    intro s hs
    have hsimp := Matrix.markovFlow_mem_simplex gen (pointMassVec_mem_simplex P.xi x₀) hs.1
    have hrew := feedbackFlow_coord_deriv_sum P lam π x₀ T s
      (fun y ↦ hjbValue P hA lam y.val (T - s))
    have hΦ'_eq : Φ' s = ∑ y : Fin (P.xi + 1), feedbackDist P lam π x₀ T s y *
        ((if hy : y.val < P.xi then
            lam * P.f (π y (T - s)) *
              (hjbValue P hA lam (y.val + 1) (T - s) - hjbValue P hA lam y.val (T - s))
          else 0) -
          (if y.val < P.xi then hjbHam P.r P.f P.sBar lam (hjbDelta P hA lam y.val (T - s))
            else 0)) := by
      dsimp only [Φ']
      rw [Finset.sum_sub_distrib, hrew, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [mul_sub]
    rw [hΦ'_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (hsimp.1 y)
    by_cases hy : y.val < P.xi
    · rw [dite_eq_left hy, ite_eq_left hy]
      have hle := hjbStage_le_hjbHam hA.continuousOn_r hA.continuousOn_f lam
        (hjbDelta P hA lam y.val (T - s)) (hπ.2.1 y (T - s))
      simp only [hjbStage_def, hjbDelta_def] at hle ⊢
      linarith
    · have hy_eq : y = ⟨P.xi, Nat.lt_succ_self P.xi⟩ := Fin.ext (show y.val = P.xi by omega)
      rw [dite_eq_right hy, ite_eq_right hy, zero_sub, neg_zero, neg_nonneg, hy_eq, hπ.2.2 (T - s),
        hr0]
  refine ⟨hpt, ?_⟩
  have hint_r := intervalIntegrable_feedback_reward hA hlam hπ x₀ hT
  have hint_le : (∫ s in (0 : ℝ)..T, Φ' s) ≤
      ∫ s in (0 : ℝ)..T,
        - ∑ y : Fin (P.xi + 1), feedbackDist P lam π x₀ T s y * P.r (π y (T - s)) :=
    intervalIntegral.integral_mono_on hT hΦ'_int hint_r.neg hpt
  rw [intervalIntegral.integral_neg, hFTC, hΦ0, hΦT] at hint_le
  rw [feedbackProfit_def]
  linarith

/-- HJB Verification Inequality (`Lemma \ref{lemmaHJB}`): under `P.r 0 = 0`, every admissible
Markov feedback policy `π` earns expected profit at most `hjbValue P hA lam x₀.val T`. -/
theorem feedbackProfit_le_hjbValue {P : SystemParams} (hA : IsAssumptionOne P)
    (hr0 : P.r 0 = 0) {lam : ℝ} (hlam : 0 ≤ lam) {π : FeedbackPolicy P.xi}
    (hπ : IsAdmissibleFeedback P π) (x₀ : Fin (P.xi + 1)) {T : ℝ} (hT : 0 ≤ T) :
    feedbackProfit P lam π x₀ T ≤ hjbValue P hA lam x₀.val T :=
  (feedbackProfit_potential_bounds hA hr0 hlam hπ x₀ hT).2

/-- Canonical optimal Markov feedback policy induced by `optRateMin`. -/
noncomputable def optFeedbackMin (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ) :
    FeedbackPolicy P.xi :=
  fun x t ↦ optRateMin P hA lam x.val t

@[simp]
theorem optFeedbackMin_def (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ)
    (x : Fin (P.xi + 1)) (t : ℝ) :
    optFeedbackMin P hA lam x t = optRateMin P hA lam x.val t := rfl

/-- Canonical optimal Markov feedback policy induced by `optRateMax`. -/
noncomputable def optFeedbackMax (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ) :
    FeedbackPolicy P.xi :=
  fun x t ↦ optRateMax P hA lam x.val t

@[simp]
theorem optFeedbackMax_def (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ)
    (x : Fin (P.xi + 1)) (t : ℝ) :
    optFeedbackMax P hA lam x t = optRateMax P hA lam x.val t := rfl

/-- Admissibility of `optFeedbackMin` (measurability follows from antitonicity of the selector
composed with continuous `t ↦ lam * Δ(x, t)`). -/
theorem isAdmissibleFeedback_optFeedbackMin (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ) :
    IsAdmissibleFeedback P (optFeedbackMin P hA lam) := by
  refine ⟨fun x ↦ ?_, fun x k ↦ optRateMin_mem_Icc P hA lam x.val k, fun k ↦ ?_⟩
  · unfold optFeedbackMin optRateMin
    by_cases hx : x.val < P.xi
    · have heq : (fun t ↦ if x.val < P.xi then
          optRateSelectorMin P.r P.f P.sBar lam (hjbDelta P hA lam x.val t) else 0) =
          fun t ↦ optRateSelectorMin P.r P.f P.sBar 1 (lam * hjbDelta P hA lam x.val t) :=
        funext fun t ↦ by rw [ite_eq_left hx, optRateSelectorMin_eq_one]
      rw [heq]
      have hanti := antitone_optRateSelectorMin_one hA.sBar_nonneg hA.continuousOn_r
        hA.continuousOn_f hA.monotoneOn_f
      exact hanti.measurable.comp
        ((continuous_const.mul (continuous_hjbDelta P hA lam x.val)).measurable)
    · simp_rw [ite_eq_right hx]
      exact measurable_const
  · simp [optFeedbackMin, optRateMin_def]

/-- Admissibility of `optFeedbackMax`. -/
theorem isAdmissibleFeedback_optFeedbackMax (P : SystemParams) (hA : IsAssumptionOne P) (lam : ℝ) :
    IsAdmissibleFeedback P (optFeedbackMax P hA lam) := by
  refine ⟨fun x ↦ ?_, fun x k ↦ optRateMax_mem_Icc P hA lam x.val k, fun k ↦ ?_⟩
  · unfold optFeedbackMax optRateMax
    by_cases hx : x.val < P.xi
    · have heq : (fun t ↦ if x.val < P.xi then
          optRateSelectorMax P.r P.f P.sBar lam (hjbDelta P hA lam x.val t) else 0) =
          fun t ↦ optRateSelectorMax P.r P.f P.sBar 1 (lam * hjbDelta P hA lam x.val t) :=
        funext fun t ↦ by rw [ite_eq_left hx, optRateSelectorMax_eq_one]
      rw [heq]
      have hanti := antitone_optRateSelectorMax_one hA.sBar_nonneg hA.continuousOn_r
        hA.continuousOn_f hA.monotoneOn_f
      exact hanti.measurable.comp
        ((continuous_const.mul (continuous_hjbDelta P hA lam x.val)).measurable)
    · simp_rw [ite_eq_right hx]
      exact measurable_const
  · simp [optFeedbackMax, optRateMax_def]

/-- Any admissible Markov feedback policy attaining the pointwise stage Hamiltonian maximum at
every non-failed state achieves the exact HJB optimal value `hjbValue`. -/
theorem feedbackProfit_eq_hjbValue_of_isMaxOn {P : SystemParams} (hA : IsAssumptionOne P)
    (hr0 : P.r 0 = 0) {lam : ℝ} (hlam : 0 ≤ lam) {π : FeedbackPolicy P.xi}
    (hπ : IsAdmissibleFeedback P π)
    (hmax : ∀ (y : Fin (P.xi + 1)), y.val < P.xi → ∀ t : ℝ,
      hjbStage P.r P.f lam (hjbDelta P hA lam y.val t) (π y t) =
        hjbHam P.r P.f P.sBar lam (hjbDelta P hA lam y.val t))
    (x₀ : Fin (P.xi + 1)) {T : ℝ} (hT : 0 ≤ T) :
    feedbackProfit P lam π x₀ T = hjbValue P hA lam x₀.val T := by
  let gen := isLocallyIntegrableGenerator_feedbackGenerator hA hlam hπ T
  let Φ : ℝ → ℝ := fun s ↦ ∑ y : Fin (P.xi + 1),
    feedbackDist P lam π x₀ T s y * hjbValue P hA lam y.val (T - s)
  let R : ℝ → ℝ := fun s ↦ - ∑ y : Fin (P.xi + 1),
    feedbackDist P lam π x₀ T s y * P.r (π y (T - s))
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 T :=
    ac_finset_sum Finset.univ fun y _ ↦
      (ac_coord_proj y (Matrix.absolutelyContinuousOnInterval_markovFlow gen
        (pointMassVec P.xi x₀) hT)).mul (ac_hjbValue_sub P hA lam y hT)
  have hΦ_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 T), HasDerivAt Φ (R s) s := by
    filter_upwards [Matrix.ae_hasDerivAt_markovFlow gen (pointMassVec P.xi x₀) hT,
      ae_restrict_mem measurableSet_Icc] with s hs hs_mem
    have hterm : ∀ y : Fin (P.xi + 1),
        HasDerivAt (fun u ↦ feedbackDist P lam π x₀ T u y * hjbValue P hA lam y.val (T - u))
          (((∑ j ∈ Finset.univ.erase y, feedbackDist P lam π x₀ T s j *
              feedbackGenerator P lam π T s j y) -
            feedbackDist P lam π x₀ T s y *
              ∑ j ∈ Finset.univ.erase y, feedbackGenerator P lam π T s y j) *
            hjbValue P hA lam y.val (T - s) -
            feedbackDist P lam π x₀ T s y *
              (if y.val < P.xi then hjbHam P.r P.f P.sBar lam (hjbDelta P hA lam y.val (T - s))
                else 0)) s := fun y ↦ by
      have hp_y : HasDerivAt (fun u ↦ feedbackDist P lam π x₀ T u y)
          ((EuclideanSpace.proj y : EuclideanSpace ℝ (Fin (P.xi + 1)) →L[ℝ] ℝ)
            (WithLp.toLp 2 fun i ↦
              ∑ j ∈ Finset.univ.erase i, feedbackDist P lam π x₀ T s j *
                feedbackGenerator P lam π T s j i -
              feedbackDist P lam π x₀ T s i *
                ∑ j ∈ Finset.univ.erase i, feedbackGenerator P lam π T s i j)) s :=
        (EuclideanSpace.proj y : EuclideanSpace ℝ (Fin (P.xi + 1)) →L[ℝ]
          ℝ).hasFDerivAt.comp_hasDerivAt s hs
      have hv_y : HasDerivAt (fun u ↦ hjbValue P hA lam y.val (T - u))
          ((if y.val < P.xi then hjbHam P.r P.f P.sBar lam (hjbDelta P hA lam y.val (T - s))
            else 0) * (-1)) s :=
        (hasDerivAt_hjbValue P hA lam y.val (T - s)).comp s ((hasDerivAt_id' s).const_sub T)
      refine (hp_y.mul hv_y).congr_deriv ?_
      dsimp only
      rw [PiLp.proj_apply]
      ring
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun y _ ↦ hterm y
    refine hsum.congr_deriv ?_
    have hrew := feedbackFlow_coord_deriv_sum P lam π x₀ T s
      (fun y ↦ hjbValue P hA lam y.val (T - s))
    rw [Finset.sum_sub_distrib, hrew, ← Finset.sum_sub_distrib]
    dsimp only [R]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← mul_sub, ← mul_neg]
    congr 1
    by_cases hy : y.val < P.xi
    · rw [dite_eq_left hy, ite_eq_left hy]
      have hmy := hmax y hy (T - s)
      simp only [hjbStage_def, hjbDelta_def] at hmy
      change lam * P.f (π y (T - s)) *
          (hjbValue P hA lam (y.val + 1) (T - s) - hjbValue P hA lam y.val (T - s)) -
          hjbHam P.r P.f P.sBar lam (hjbValue P hA lam y.val (T - s) -
            hjbValue P hA lam (y.val + 1) (T - s)) =
        -P.r (π y (T - s))
      rw [← hmy]; ring
    · have hy_eq : y = ⟨P.xi, Nat.lt_succ_self P.xi⟩ := Fin.ext (show y.val = P.xi by omega)
      have hzero := hπ.2.2 (T - s)
      rw [dite_eq_right hy, ite_eq_right hy, hy_eq, hzero, hr0, sub_self, neg_zero]
  have hΦ_uIoc : ∀ᵐ s, s ∈ uIoc 0 T → HasDerivAt Φ (R s) s := by
    have hIcc : ∀ᵐ s, s ∈ Icc 0 T → HasDerivAt Φ (R s) s :=
      (ae_restrict_iff' measurableSet_Icc).mp hΦ_deriv
    filter_upwards [hIcc] with s hs hmem
    exact hs (Ioc_subset_Icc_self (uIoc_of_le hT ▸ hmem))
  have hFTC : ∫ s in (0 : ℝ)..T, R s = Φ T - Φ 0 :=
    hΦ_ac.integral_eq_sub_of_ae_hasDerivAt hΦ_uIoc
  have hΦ0 : Φ 0 = hjbValue P hA lam x₀.val T := by
    simp only [Φ, feedbackDist, Matrix.markovFlow_zero, pointMassVec_apply, sub_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hΦT : Φ T = - ∑ y : Fin (P.xi + 1), feedbackDist P lam π x₀ T T y * P.cm y.val := by
    dsimp only [Φ]
    rw [Finset.sum_congr rfl fun y _ ↦ by
      rw [sub_self, hjbValue_zero P hA lam (Nat.le_of_lt_succ y.isLt), mul_neg]]
    rw [Finset.sum_neg_distrib]
  dsimp only [R] at hFTC
  rw [intervalIntegral.integral_neg, hΦ0, hΦT] at hFTC
  rw [feedbackProfit_def]
  linarith

/-- Attainment of the HJB value function by `optFeedbackMax` (`Lemma \ref{lemmaHJB}`). -/
theorem feedbackProfit_optFeedbackMax {P : SystemParams} (hA : IsAssumptionOne P)
    (hr0 : P.r 0 = 0) {lam : ℝ} (hlam : 0 ≤ lam) (x₀ : Fin (P.xi + 1)) {T : ℝ} (hT : 0 ≤ T) :
    feedbackProfit P lam (optFeedbackMax P hA lam) x₀ T = hjbValue P hA lam x₀.val T :=
  feedbackProfit_eq_hjbValue_of_isMaxOn hA hr0 hlam (isAdmissibleFeedback_optFeedbackMax P hA lam)
    (fun _ hy t ↦ (hjbHam_eq_stage_optRateMax P hA lam hy t).symm) x₀ hT

/-- HJB Optimality Characterization (`Lemma \ref{lemmaHJB}`): the value function `hjbValue`
coincides with the supremum of `feedbackProfit` over all admissible Markov feedback policies. -/
theorem hjbValue_eq_sSup_feedbackProfit {P : SystemParams} (hA : IsAssumptionOne P)
    (hr0 : P.r 0 = 0) {lam : ℝ} (hlam : 0 ≤ lam) (x₀ : Fin (P.xi + 1)) {T : ℝ} (hT : 0 ≤ T) :
    hjbValue P hA lam x₀.val T =
      sSup {v : ℝ | ∃ π : FeedbackPolicy P.xi,
        IsAdmissibleFeedback P π ∧ feedbackProfit P lam π x₀ T = v} := by
  refine le_antisymm ?_ ?_
  · refine le_csSup ?_ ⟨optFeedbackMax P hA lam, isAdmissibleFeedback_optFeedbackMax P hA lam,
      feedbackProfit_optFeedbackMax hA hr0 hlam x₀ hT⟩
    refine ⟨hjbValue P hA lam x₀.val T, ?_⟩
    rintro _ ⟨π, hπ, rfl⟩
    exact feedbackProfit_le_hjbValue hA hr0 hlam hπ x₀ hT
  · refine csSup_le ⟨feedbackProfit P lam (optFeedbackMax P hA lam) x₀ T,
      optFeedbackMax P hA lam, isAdmissibleFeedback_optFeedbackMax P hA lam, rfl⟩ ?_
    rintro _ ⟨π, hπ, rfl⟩
    exact feedbackProfit_le_hjbValue hA hr0 hlam hπ x₀ hT

end HJBVerification

end Papers.arxiv_2308_07507
