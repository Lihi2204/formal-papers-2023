module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, Hye Kyung Kim,
   "Study on discrete degenerate Bell distributions with two parameters", arXiv:2304.05651,
   https://arxiv.org/abs/2304.05651. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05651.Distribution
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

/-!
# The Degenerate Bell Counting Process: Infinitesimal Characterization and Laplace ODE

This file formalizes the counting-process and Poisson-process preliminaries from Section 1
(`main.tex:143-171`), the infinitesimal definition of the degenerate Bell process
(`main.tex:350-355`), and Equations (20)–(29) (labeled `eq16`–`eq25` in `main.tex:359-448`)
of Taekyun Kim, Dae San Kim, and Hye Kyung Kim, *"Study on discrete degenerate Bell distributions
with two parameters"* (`arXiv:2304.05651v1`).

## Main declarations

* `Papers.«arxiv-2304.05651».IsCountingProcess` — counting process $\{N(t) \mid t \ge 0\}$ on a
  probability space $(\Omega, P)$ (`main.tex:143-153`).
* `Papers.«arxiv-2304.05651».HasStationaryIncrements` — stationary increments property
  (`main.tex:156`).
* `Papers.«arxiv-2304.05651».IsPoissonProcess` and
  `Papers.«arxiv-2304.05651».IsPoissonProcess.measureReal_increment_eq` — Poisson process of rate
  $\alpha > 0$ (`main.tex:158-171`).
* `Papers.«arxiv-2304.05651».IsInfinitesimalDegenerateBellProcess` — the first (infinitesimal)
  definition of a degenerate Bell process with parameters $(\alpha, \theta)$ (`main.tex:350-355`).
* `Papers.«arxiv-2304.05651».laplaceProcess`,
  `Papers.«arxiv-2304.05651».IsInfinitesimalDegenerateBellProcess.laplaceProcess_add`,
  `Papers.«arxiv-2304.05651».IsInfinitesimalDegenerateBellProcess.tendsto_measureReal_zero_sub`,
  `Papers.«arxiv-2304.05651».IsInfinitesimalDegenerateBellProcess.tendsto_laplaceProcess_zero_sub`,
  `Papers.«arxiv-2304.05651».IsInfinitesimalDegenerateBellProcess.hasDerivWithinAt_laplaceProcess`,
  `Papers.«arxiv-2304.05651».IsInfinitesimalDegenerateBellProcess.log_laplaceProcess_eq`, and
  `Papers.«arxiv-2304.05651».IsInfinitesimalDegenerateBellProcess.laplaceProcess_eq_exp` —
  Equations (20)–(29) (`eq16`–`eq25`, `main.tex:359-448`).
-/

public section

noncomputable section

namespace Papers.arxiv_2304_05651

open Filter MeasureTheory ProbabilityTheory Real Combinatorics TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

/-! ### Probability mass series helpers for $\mathbb{N}$-valued random variables -/

/-- For any $\mathbb{N}$-valued random variable $X$ on a probability space $(\Omega, P)$, the
singleton probabilities $P\{X = k\}$ sum to $1$. -/
theorem hasSum_measureReal_preimage_singleton {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ} (hX : AEMeasurable X P) :
    HasSum (fun k : ℕ ↦ P.real {ω | X ω = k}) 1 := by
  have := P.isFiniteMeasure_map X
  have h1 := hasSum_pgf (P.map X) (by norm_num : |(1 : ℝ)| ≤ 1)
  rw [pgf_one, measureReal_def, Measure.map_apply_of_aemeasurable hX MeasurableSet.univ,
    Set.preimage_univ, measure_univ, ENNReal.toReal_one] at h1
  refine h1.congr_fun fun k ↦ ?_
  have hpre : {ω | X ω = k} = X ⁻¹' {k} := rfl
  rw [one_pow, mul_one, hpre, measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hX (measurableSet_singleton k)]

/-- Summability of the singleton probabilities $P\{X = k\}$ for an $\mathbb{N}$-valued random
variable $X$. -/
theorem summable_measureReal_preimage_singleton {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ} (hX : AEMeasurable X P) :
    Summable (fun k : ℕ ↦ P.real {ω | X ω = k}) :=
  (hasSum_measureReal_preimage_singleton hX).summable

/-! ### Section 1: Counting processes, stationary/independent increments, and Poisson processes -/

/-- A stochastic process $\{N(t) \mid t \ge 0\}$ valued in $\mathbb{N}$ on a probability space
$(\Omega, P)$ is a counting process (`main.tex:143-153`) if $N(t)$ is measurable for every
$t \ge 0$ and every sample path $t \mapsto N(t, \omega)$ is monotone nondecreasing on
$[0, \infty)$. Nonnegativity (i) and integer-valuedness (ii) are built into the canonical codomain
$\mathbb{N}$. -/
structure IsCountingProcess {Ω : Type*} [MeasurableSpace Ω]
    (N : ℝ → Ω → ℕ) (P : Measure Ω) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  measurable : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (N t)
  monotoneOn : ∀ ω : Ω, MonotoneOn (fun t : ℝ ↦ N t ω) (Set.Ici 0)

/-- Condition (iii) of a counting process (`main.tex:150`): if $0 \le s < t$, then
$N(s) \le N(t)$. -/
theorem IsCountingProcess.le_of_lt {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {P : Measure Ω} (hN : IsCountingProcess N P)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ω : Ω) :
    N s ω ≤ N t ω :=
  hN.monotoneOn ω hs (le_trans hs hst.le) hst.le

/-- Monotonicity of a counting process for $0 \le s \le t$. -/
theorem IsCountingProcess.le_of_le {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {P : Measure Ω} (hN : IsCountingProcess N P)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ω : Ω) :
    N s ω ≤ N t ω :=
  hN.monotoneOn ω hs (le_trans hs hst) hst

/-- Condition (iv) additivity of increments (`main.tex:151`): for $0 \le s \le t$,
$(N(t) - N(s)) + N(s) = N(t)$. -/
theorem IsCountingProcess.sub_add_cancel {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {P : Measure Ω} (hN : IsCountingProcess N P)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ω : Ω) :
    N t ω - N s ω + N s ω = N t ω :=
  Nat.sub_add_cancel (hN.le_of_le hs hst ω)

/-- A counting process with $N(0) = 0$ possesses stationary increments (`main.tex:156`) if for all
$s, t \ge 0$, the increment $N(t + s) - N(t)$ has the same distribution as
$N(s) = N(s) - N(0)$. -/
def HasStationaryIncrements {Ω : Type*} [MeasurableSpace Ω]
    (N : ℝ → Ω → ℕ) (P : Measure Ω) : Prop :=
  ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → IdentDistrib (fun ω ↦ N (t + s) ω - N t ω) (N s) P P

/-- Unfolding identity for `HasStationaryIncrements`. -/
theorem hasStationaryIncrements_def {Ω : Type*} [MeasurableSpace Ω]
    (N : ℝ → Ω → ℕ) (P : Measure Ω) :
    HasStationaryIncrements N P =
      (∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s →
        IdentDistrib (fun ω ↦ N (t + s) ω - N t ω) (N s) P P) := (rfl)

/-- Under stationary increments, the probability mass of the increment $N(t + s) - N(t)$ at $k$
equals the probability mass of $N(s)$ at $k$. -/
theorem HasStationaryIncrements.measureReal_sub_eq {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {P : Measure Ω} (hstat : HasStationaryIncrements N P)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (k : ℕ) :
    P.real {ω | N (t + s) ω - N t ω = k} = P.real {ω | N s ω = k} := by
  have hid := hstat ht hs
  have h1 : {ω | N (t + s) ω - N t ω = k} = (fun ω ↦ N (t + s) ω - N t ω) ⁻¹' {k} := rfl
  have h2 : {ω | N s ω = k} = N s ⁻¹' {k} := rfl
  rw [h1, h2, measureReal_def, measureReal_def, hid.measure_mem_eq (measurableSet_singleton k)]

/-- A counting process $\{N(t) \mid t \ge 0\}$ is a Poisson process having rate $\alpha > 0$
(`main.tex:158-171`) if (i) $N(0) = 0$, (ii) it has independent increments, and (iii) the number
of events in any interval $(s, t + s]$ of length $t \ge 0$ is Poisson distributed with mean
$\alpha t$. -/
structure IsPoissonProcess {Ω : Type*} [MeasurableSpace Ω]
    (α : ℝ) (N : ℝ → Ω → ℕ) (P : Measure Ω) : Prop where
  isCountingProcess : IsCountingProcess N P
  rate_pos : 0 < α
  zero_eq : ∀ ω : Ω, N 0 ω = 0
  hasIndepIncrements : HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (N (t : ℝ) ω : ℤ)) P
  hasLaw_increment : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t →
    HasLaw (fun ω ↦ N (t + s) ω - N s ω) (poissonMeasure (Real.toNNReal (α * t))) P

/-- Display equation in Section 1 (`main.tex:166-171`): for a Poisson process of rate $\alpha > 0$
and all $s, t \ge 0$ and $n \in \mathbb{N}$,
$P\{N(t + s) - N(s) = n\} = e^{-\alpha t} \frac{(\alpha t)^n}{n!}$. -/
theorem IsPoissonProcess.measureReal_increment_eq {Ω : Type*} [MeasurableSpace Ω]
    {α : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω} (hN : IsPoissonProcess α N P)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (n : ℕ) :
    P.real {ω | N (t + s) ω - N s ω = n} =
      Real.exp (-(α * t)) * (α * t) ^ n / (n.factorial : ℝ) := by
  have hlaw := hN.hasLaw_increment hs ht
  have hpre : {ω | N (t + s) ω - N s ω = n} = (fun ω ↦ N (t + s) ω - N s ω) ⁻¹' {n} := rfl
  have hαt : 0 ≤ α * t := mul_nonneg hN.rate_pos.le ht
  rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
    (measurableSet_singleton n), hlaw.map_eq, ← measureReal_def, poissonMeasure_real_singleton,
    Real.coe_toNNReal (α * t) hαt]

/-! ### Infinitesimal definition of the degenerate Bell process and Equations (20)–(29) -/

/-- For a counting process with $N(0) = 0$ and independent increments on $\mathbb{Z}$-casts, the
$\mathbb{N}$-valued random variables $N(t)$ and $N(t + s) - N(t)$ are independent for all
$t, s \ge 0$. -/
theorem IsCountingProcess.indepFun_eval_sub {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {P : Measure Ω} (hN : IsCountingProcess N P)
    (h0 : ∀ ω : Ω, N 0 ω = 0)
    (hindep : HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (N (t : ℝ) ω : ℤ)) P)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    IndepFun (N t) (fun ω ↦ N (t + s) ω - N t ω) P := by
  let t₀ : ℝ≥0 := ⟨0, le_rfl⟩
  let t₁ : ℝ≥0 := ⟨t, ht⟩
  let t₂ : ℝ≥0 := ⟨t + s, add_nonneg ht hs⟩
  have h01 : t₀ ≤ t₁ := ht
  have h12 : t₁ ≤ t₂ := le_add_of_nonneg_right hs
  have hindZ := hindep.indepFun_eval_sub h01 h12
    (Eventually.of_forall fun ω ↦ by
      change (N 0 ω : ℤ) = 0
      simp [h0 ω])
  have hcomp := hindZ.comp (Measurable.of_discrete (f := Int.toNat))
    (Measurable.of_discrete (f := Int.toNat))
  refine hcomp.congr
    (Eventually.of_forall fun ω ↦ by
      change Int.toNat (N t ω : ℤ) = N t ω
      exact Int.toNat_natCast (N t ω))
    (Eventually.of_forall fun ω ↦ ?_)
  change Int.toNat ((N (t + s) ω : ℤ) - (N t ω : ℤ)) = N (t + s) ω - N t ω
  have hle : N t ω ≤ N (t + s) ω := hN.le_of_le ht (le_add_of_nonneg_right hs) ω
  rw [← Nat.cast_sub hle, Int.toNat_natCast]

/-- First (infinitesimal) definition of a degenerate Bell process with parameters
$(\alpha, \theta) \in \mathbb{R}_+^2$ (`main.tex:350-355`): a counting process
$\{N_\lambda(t) \mid t \ge 0\}$ satisfying:
* (i) $N_\lambda(0) = 0$,
* (ii) stationary and independent increments, and
* (iii) $P\{N_\lambda(t + s) - N_\lambda(t) = k\} = \alpha s \frac{(1)_{k,\lambda}}{k!} \theta^k +
  o(s)$ as $s \to 0^+$ for all $k \ge 1$ and $t \ge 0$. -/
structure IsInfinitesimalDegenerateBellProcess {Ω : Type*} [MeasurableSpace Ω]
    (lam α θ : ℝ) (N : ℝ → Ω → ℕ) (P : Measure Ω) : Prop where
  isCountingProcess : IsCountingProcess N P
  alpha_pos : 0 < α
  theta_pos : 0 < θ
  abs_mul_lt_one : |lam * θ| < 1
  zero_eq : ∀ ω : Ω, N 0 ω = 0
  hasStationaryIncrements : HasStationaryIncrements N P
  hasIndepIncrements : HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (N (t : ℝ) ω : ℤ)) P
  tendsto_jumpRate : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃k : ℕ⦄, 1 ≤ k →
    Tendsto (fun s : ℝ ↦
      (P.real {ω | N (t + s) ω - N t ω = k} -
        α * s * (degenerateDescFactorial lam 1 k / (k.factorial : ℝ)) * θ ^ k) / s)
      (𝓝[>] 0) (𝓝 0)

/-- Generating series identity for the positive-index jump rates:
$\sum_{k=0}^\infty \alpha \frac{(1)_{k+1,\lambda}}{(k+1)!} (u \theta)^{k+1} =
\alpha (e_\lambda(u \theta) - 1)$ whenever $|\lambda (u \theta)| < 1$. -/
theorem hasSum_jumpRate_mul_pow {lam : ℝ} (α θ u : ℝ) (hu : |lam * (u * θ)| < 1) :
    HasSum (fun k : ℕ ↦ α * (degenerateDescFactorial lam 1 (k + 1) /
        ((k + 1).factorial : ℝ)) * (u * θ) ^ (k + 1))
      (α * (degenerateExpOne lam (u * θ) - 1)) := by
  have hexp := Real.hasSum_degenerateExp (x := 1) hu
  rw [← degenerateExpOne_def] at hexp
  have hshift := (hasSum_nat_add_iff' 1).mpr hexp
  simp only [Finset.sum_range_one, degenerateDescFactorial_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, mul_one] at hshift
  refine (hshift.mul_left α).congr_fun fun k ↦ ?_
  ring

/-- Small-time jump-rate quotient limit at $t = 0$: for every $k \ge 1$,
$\lim_{s \to 0^+} \frac{P\{N_\lambda(s) = k\}}{s} = \alpha \frac{(1)_{k,\lambda}}{k!} \theta^k$.
-/
theorem IsInfinitesimalDegenerateBellProcess.tendsto_measureReal_div
    {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : IsInfinitesimalDegenerateBellProcess lam α θ N P)
    {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun s : ℝ ↦ P.real {ω | N s ω = k} / s) (𝓝[>] 0)
      (𝓝 (α * (degenerateDescFactorial lam 1 k / (k.factorial : ℝ)) * θ ^ k)) := by
  let r : ℝ := α * (degenerateDescFactorial lam 1 k / (k.factorial : ℝ)) * θ ^ k
  have h0 := (hN.tendsto_jumpRate le_rfl hk).add (tendsto_const_nhds (x := r))
  rw [zero_add] at h0
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hset : {ω | N (0 + s) ω - N 0 ω = k} = {ω | N s ω = k} := by
    ext ω
    simp [zero_add, hN.zero_eq]
  rw [hset]
  dsimp only [r]
  have hs0 : s ≠ 0 := hs.ne'
  field_simp [hs0]
  ring

/-- Every infinitesimal degenerate Bell process automatically satisfies
$(1)_{l,\lambda} \ge 0$ for all $l \in \mathbb{N}$. -/
theorem IsInfinitesimalDegenerateBellProcess.degenerateDescFactorial_nonneg
    {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : IsInfinitesimalDegenerateBellProcess lam α θ N P) (l : ℕ) :
    0 ≤ degenerateDescFactorial lam 1 l := by
  cases l with
  | zero => simp
  | succ k =>
    have hlim := hN.tendsto_measureReal_div (Nat.succ_pos k)
    have hnonneg :
        0 ≤ α * (degenerateDescFactorial lam 1 (k + 1) / ((k + 1).factorial : ℝ)) *
          θ ^ (k + 1) := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      exact div_nonneg measureReal_nonneg hs.le
    have hfac : 0 < α * θ ^ (k + 1) / ((k + 1).factorial : ℝ) :=
      div_pos (mul_pos hN.alpha_pos (pow_pos hN.theta_pos (k + 1)))
        (Nat.cast_pos.mpr (Nat.factorial_pos (k + 1)))
    have hmul : 0 ≤ (α * θ ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        degenerateDescFactorial lam 1 (k + 1) := by
      convert hnonneg using 1
      ring
    exact nonneg_of_mul_nonneg_right hmul hfac

/-- Every infinitesimal degenerate Bell process automatically satisfies
$p_{\alpha t, \theta}(k) \ge 0$ for all $t \ge 0$ and $k \in \mathbb{N}$. -/
theorem IsInfinitesimalDegenerateBellProcess.weight_nonneg
    {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : IsInfinitesimalDegenerateBellProcess lam α θ N P)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    0 ≤ degenerateBellWeight lam (α * t) θ k := by
  rw [degenerateBellWeight_def]
  exact mul_nonneg
    (mul_nonneg (Real.exp_nonneg _)
      (div_nonneg (pow_nonneg hN.theta_pos.le k) (Nat.cast_nonneg _)))
    (degenerateBellPoly_nonneg_of_descFactorial_nonneg hN.degenerateDescFactorial_nonneg
      (mul_nonneg hN.alpha_pos.le ht) k)

/-- The Laplace functional $g(t) = E[\exp(-x N_\lambda(t))]$ (`main.tex:359`). -/
def laplaceProcess {Ω : Type*} [MeasurableSpace Ω]
    (N : ℝ → Ω → ℕ) (P : Measure Ω) (x t : ℝ) : ℝ :=
  ∫ ω, Real.exp (-x * (N t ω : ℝ)) ∂P

/-- Unfolding identity for `laplaceProcess`. -/
theorem laplaceProcess_def {Ω : Type*} [MeasurableSpace Ω]
    (N : ℝ → Ω → ℕ) (P : Measure Ω) (x t : ℝ) :
    laplaceProcess N P x t = ∫ ω, Real.exp (-x * (N t ω : ℝ)) ∂P := (rfl)

/-- Bridge between `laplaceProcess` and `TauCeti.Probability.pgf`:
$E[\exp(-x N_\lambda(t))] = G_{N_\lambda(t)}(e^{-x})$. -/
theorem laplaceProcess_eq_pgf_exp_neg {Ω : Type*} [MeasurableSpace Ω]
    (N : ℝ → Ω → ℕ) (P : Measure Ω) (x t : ℝ) :
    laplaceProcess N P x t = pgf (N t) P (Real.exp (-x)) := by
  rw [laplaceProcess_def, pgf_exp, mgf]

/-- For a counting process with $N(0) = 0$ on a probability space, $g(0) = 1$. -/
@[simp, grind =]
theorem laplaceProcess_zero {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h0 : ∀ ω : Ω, N 0 ω = 0) (x : ℝ) :
    laplaceProcess N P x 0 = 1 := by
  simp [laplaceProcess_def, h0]

/-- Power-series expansion of `laplaceProcess` for $x \ge 0$ and $t \ge 0$:
$E[\exp(-x N(t))] = \sum_{k=0}^\infty e^{-xk} P\{N(t) = k\}$. -/
theorem IsCountingProcess.hasSum_laplaceProcess {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {P : Measure Ω} (hN : IsCountingProcess N P)
    {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    HasSum (fun k : ℕ ↦ P.real {ω | N t ω = k} * Real.exp (-x) ^ k)
      (laplaceProcess N P x t) := by
  have hP : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hmeas : AEMeasurable (N t) P := (hN.measurable ht).aemeasurable
  have := P.isFiniteMeasure_map (N t)
  have hle_exp : |Real.exp (-x)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith
  rw [laplaceProcess_eq_pgf_exp_neg, ← pgf_map hmeas]
  refine (hasSum_pgf (P.map (N t)) hle_exp).congr_fun fun k ↦ ?_
  have hpre : {ω | N t ω = k} = N t ⁻¹' {k} := rfl
  rw [hpre, measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hmeas (measurableSet_singleton k)]

/-- For $x \ge 0$ and $t \ge 0$, `laplaceProcess N P x t > 0`. -/
theorem IsCountingProcess.laplaceProcess_pos {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {P : Measure Ω} (hN : IsCountingProcess N P)
    {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 < laplaceProcess N P x t := by
  have hP : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hmeas : AEMeasurable (N t) P := (hN.measurable ht).aemeasurable
  have hlap := hN.hasSum_laplaceProcess hx ht
  have hprob := hasSum_measureReal_preimage_singleton hmeas
  have hex : ∃ k : ℕ, 0 < P.real {ω | N t ω = k} := by
    by_contra! hall
    have h0 : ∀ k : ℕ, P.real {ω | N t ω = k} = 0 := fun k ↦
      le_antisymm (hall k) measureReal_nonneg
    have h1 : (1 : ℝ) = 0 := by
      rw [← hprob.tsum_eq]
      simp [h0]
    norm_num at h1
  obtain ⟨k, hk⟩ := hex
  have hterm : 0 < P.real {ω | N t ω = k} * Real.exp (-x) ^ k :=
    mul_pos hk (pow_pos (Real.exp_pos _) k)
  rw [← hlap.tsum_eq]
  refine lt_of_lt_of_le hterm (hlap.summable.le_tsum k fun j _ ↦ ?_)
  exact mul_nonneg measureReal_nonneg (pow_nonneg (Real.exp_pos _).le j)

/-- Equation (20) (`eq16`, `main.tex:360-368`): for an infinitesimal degenerate Bell process and
all $t, s \ge 0$ and $x \ge 0$,
$g(t + s) = g(t) E[\exp(-x N_\lambda(s))] = g(t) g(s)$. -/
theorem IsInfinitesimalDegenerateBellProcess.laplaceProcess_add
    {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : IsInfinitesimalDegenerateBellProcess lam α θ N P)
    {x t s : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    laplaceProcess N P x (t + s) = laplaceProcess N P x t * laplaceProcess N P x s := by
  have hP : IsProbabilityMeasure P := hN.isCountingProcess.isProbabilityMeasure
  rw [laplaceProcess_eq_pgf_exp_neg, laplaceProcess_eq_pgf_exp_neg, laplaceProcess_eq_pgf_exp_neg]
  have hdecomp : N (t + s) = N t + fun ω ↦ N (t + s) ω - N t ω := by
    funext ω
    dsimp only [Pi.add_apply]
    have hle : N t ω ≤ N (t + s) ω :=
      hN.isCountingProcess.le_of_le ht (le_add_of_nonneg_right hs) ω
    omega
  have hle : |Real.exp (-x)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith
  have hindep := hN.isCountingProcess.indepFun_eval_sub hN.zero_eq hN.hasIndepIncrements ht hs
  have hmeas_t : AEMeasurable (N t) P := (hN.isCountingProcess.measurable ht).aemeasurable
  have hmeas_sub : AEMeasurable (fun ω ↦ N (t + s) ω - N t ω) P :=
    ((hN.isCountingProcess.measurable (add_nonneg ht hs)).sub
      (hN.isCountingProcess.measurable ht)).aemeasurable
  rw [hdecomp, IndepFun.pgf_add_of_abs_le_one hindep hmeas_t hmeas_sub hle]
  congr 1
  have hstat := hN.hasStationaryIncrements ht hs
  rw [← pgf_map hmeas_sub, hstat.map_eq, pgf_map (hN.isCountingProcess.measurable hs).aemeasurable]

/-- Equation (21) (`eq17`, `main.tex:371-375`): for any $s \ge 0$,
$\sum_{k=0}^\infty P\{N_\lambda(s) = k\} = 1 =
P\{N_\lambda(s) = 0\} + \sum_{k=0}^\infty P\{N_\lambda(s) = k + 1\}$. -/
theorem IsCountingProcess.measureReal_zero_add_tsum_succ
    {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ → Ω → ℕ} {P : Measure Ω} (hN : IsCountingProcess N P)
    {s : ℝ} (hs : 0 ≤ s) :
    (∑' k : ℕ, P.real {ω | N s ω = k}) = 1 ∧
      P.real {ω | N s ω = 0} + (∑' k : ℕ, P.real {ω | N s ω = k + 1}) = 1 := by
  have hP : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hsum := hasSum_measureReal_preimage_singleton (P := P) (hN.measurable hs).aemeasurable
  refine ⟨hsum.tsum_eq, ?_⟩
  rw [← hsum.tsum_eq, hsum.summable.tsum_eq_zero_add]

private lemma eq_exp_of_mul_add_antitone {f : ℝ → ℝ}
    (h0 : f 0 = 1) (hpos : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 < f t)
    (hmul : ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → f (t + s) = f t * f s)
    (hanti : AntitoneOn f (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    f t = Real.exp (Real.log (f 1) * t) := by
  let h : ℝ → ℝ := fun u ↦ -Real.log (f u)
  have hh0 : h 0 = 0 := by simp [h, h0]
  have hadd : ∀ ⦃u v : ℝ⦄, 0 ≤ u → 0 ≤ v → h (u + v) = h u + h v := fun u v hu hv ↦ by
    dsimp only [h]
    rw [hmul hu hv, Real.log_mul (hpos hu).ne' (hpos hv).ne']
    ring
  have hmono : MonotoneOn h (Set.Ici 0) := fun u hu v hv huv ↦
    neg_le_neg (Real.log_le_log (hpos hv) (hanti hu hv huv))
  have hnat : ∀ (n : ℕ) {u : ℝ}, 0 ≤ u → h ((n : ℝ) * u) = (n : ℝ) * h u := by
    intro n
    induction n with
    | zero => intro u _; simp [hh0]
    | succ n ih =>
      intro u hu
      have hnu : 0 ≤ (n : ℝ) * u := mul_nonneg (Nat.cast_nonneg n) hu
      rw [Nat.cast_succ, add_mul, one_mul, hadd hnu hu, ih hu]
      ring
  have hrat : ∀ (a b : ℕ), 0 < b → h ((a : ℝ) / (b : ℝ)) = ((a : ℝ) / (b : ℝ)) * h 1 := by
    intro a b hb
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have hab : 0 ≤ (a : ℝ) / (b : ℝ) := div_nonneg (Nat.cast_nonneg a) hb_pos.le
    have hmul_b : (b : ℝ) * h ((a : ℝ) / (b : ℝ)) = (a : ℝ) * h 1 := by
      rw [← hnat b hab, mul_div_cancel₀ _ hb_pos.ne', ← mul_one (a : ℝ), hnat a zero_le_one]
      ring
    rw [div_mul_eq_mul_div, eq_div_iff hb_pos.ne', mul_comm, hmul_b]
  have h1_nonneg : 0 ≤ h 1 := by
    rw [← hh0]
    exact hmono le_rfl zero_le_one zero_le_one
  have hht : h t = t * h 1 := by
    by_contra hne
    have hgap : 0 < |h t - t * h 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨b, hb⟩ := exists_nat_gt (h 1 / |h t - t * h 1|)
    have hb_pos : 0 < b := by
      by_contra hle
      have hb0 : b = 0 := Nat.eq_zero_of_not_pos hle
      subst hb0
      have hdiv_nn : 0 ≤ h 1 / |h t - t * h 1| := div_nonneg h1_nonneg hgap.le
      simp only [Nat.cast_zero] at hb
      linarith
    have hb_rpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
    let a : ℕ := ⌊(b : ℝ) * t⌋₊
    have ha_le : (a : ℝ) / (b : ℝ) ≤ t := by
      rw [div_le_iff₀ hb_rpos, mul_comm]
      exact Nat.floor_le (mul_nonneg hb_rpos.le ht)
    have ht_lt : t < ((a + 1 : ℕ) : ℝ) / (b : ℝ) := by
      rw [lt_div_iff₀ hb_rpos, mul_comm, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one ((b : ℝ) * t)
    have hlo : ((a : ℝ) / (b : ℝ)) * h 1 ≤ h t := by
      rw [← hrat a b hb_pos]
      exact hmono (div_nonneg (Nat.cast_nonneg a) hb_rpos.le) ht ha_le
    have hhi : h t ≤ (((a + 1 : ℕ) : ℝ) / (b : ℝ)) * h 1 := by
      rw [← hrat (a + 1) b hb_pos]
      exact hmono ht (div_nonneg (Nat.cast_nonneg _) hb_rpos.le) ht_lt.le
    have hdiff : |h t - t * h 1| ≤ h 1 / (b : ℝ) := by
      rw [abs_le]
      have hstep : (((a + 1 : ℕ) : ℝ) / (b : ℝ)) * h 1 - ((a : ℝ) / (b : ℝ)) * h 1 =
          h 1 / (b : ℝ) := by
        push_cast
        field_simp [hb_rpos.ne']
        ring
      have h1_le : ((a : ℝ) / (b : ℝ)) * h 1 ≤ t * h 1 := mul_le_mul_of_nonneg_right ha_le h1_nonneg
      have h2_le : t * h 1 ≤ (((a + 1 : ℕ) : ℝ) / (b : ℝ)) * h 1 :=
        mul_le_mul_of_nonneg_right ht_lt.le h1_nonneg
      constructor <;> linarith
    have hcontra : h 1 / (b : ℝ) < |h t - t * h 1| := by
      rw [div_lt_iff₀ hb_rpos]
      have := (div_lt_iff₀ hgap).mp hb
      linarith
    linarith
  have hlog : Real.log (f t) = Real.log (f 1) * t := by
    dsimp only [h] at hht
    linarith
  rw [← Real.exp_log (hpos ht), hlog]

private lemma IsInfinitesimalDegenerateBellProcess.measureReal_zero_add
    {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : IsInfinitesimalDegenerateBellProcess lam α θ N P)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    P.real {ω | N (t + s) ω = 0} =
      P.real {ω | N t ω = 0} * P.real {ω | N s ω = 0} := by
  have hind := hN.isCountingProcess.indepFun_eval_sub hN.zero_eq hN.hasIndepIncrements ht hs
  have hset : {ω | N (t + s) ω = 0} =
      N t ⁻¹' {0} ∩ (fun ω ↦ N (t + s) ω - N t ω) ⁻¹' {0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    have hle : N t ω ≤ N (t + s) ω :=
      hN.isCountingProcess.le_of_le ht (le_add_of_nonneg_right hs) ω
    omega
  rw [hset, measureReal_def,
    (indepFun_iff_measure_inter_preimage_eq_mul.mp hind) {0} {0}
      (measurableSet_singleton 0) (measurableSet_singleton 0),
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  have hstat := hN.hasStationaryIncrements.measureReal_sub_eq ht hs 0
  change P.real {ω | N t ω = 0} * P.real {ω | N (t + s) ω - N t ω = 0} = _
  rw [hstat]

private lemma IsInfinitesimalDegenerateBellProcess.measureReal_zero_nat_mul
    {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : IsInfinitesimalDegenerateBellProcess lam α θ N P)
    (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | N ((n : ℝ) * u) ω = 0} = (P.real {ω | N u ω = 0}) ^ n := by
  have hP : IsProbabilityMeasure P := hN.isCountingProcess.isProbabilityMeasure
  induction n with
  | zero =>
    have huniv : {ω | N ((0 : ℕ) * u) ω = 0} = Set.univ :=
      Set.eq_univ_of_forall fun ω ↦ by simp [hN.zero_eq]
    rw [huniv, probReal_univ, pow_zero]
  | succ n ih =>
    have hnu : 0 ≤ (n : ℝ) * u := mul_nonneg (Nat.cast_nonneg n) hu
    rw [Nat.cast_succ, add_mul, one_mul, hN.measureReal_zero_add hnu hu, ih, pow_succ]

private lemma IsInfinitesimalDegenerateBellProcess.measureReal_zero_one_pos
    {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : IsInfinitesimalDegenerateBellProcess lam α θ N P) :
    0 < P.real {ω | N 1 ω = 0} := by
  have hP : IsProbabilityMeasure P := hN.isCountingProcess.isProbabilityMeasure
  by_contra hnot
  have h0 : P.real {ω | N 1 ω = 0} = 0 := le_antisymm (not_lt.mp hnot) measureReal_nonneg
  have hall : ∀ k : ℕ, P.real {ω | N 1 ω = k} = 0 := by
    intro k
    let m : ℕ := k + 1
    let u : ℝ := 1 / (m : ℝ)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hu_nonneg : 0 ≤ u := div_nonneg zero_le_one hm_pos.le
    have hmu : (m : ℝ) * u = 1 := mul_one_div_cancel hm_pos.ne'
    have hpow0 : (P.real {ω | N u ω = 0}) ^ m = 0 := by
      rw [← hN.measureReal_zero_nat_mul m hu_nonneg, hmu, h0]
    have hu0 : P.real {ω | N u ω = 0} = 0 := eq_zero_of_pow_eq_zero hpow0
    let A : ℕ → Set Ω := fun j ↦ {ω | N ((j + 1 : ℕ) * u) ω - N ((j : ℝ) * u) ω = 0}
    have hsub : {ω | N 1 ω = k} ⊆ ⋃ j ∈ Finset.range m, A j := by
      intro ω hω
      by_contra hnotmem
      have hpos_inc : ∀ j < m, 1 ≤ N ((j + 1 : ℕ) * u) ω - N ((j : ℝ) * u) ω := by
        intro j hj
        have hne : N ((j + 1 : ℕ) * u) ω - N ((j : ℝ) * u) ω ≠ 0 := by
          intro heq
          exact hnotmem (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, heq⟩)
        omega
      have hge : ∀ r : ℕ, r ≤ m → r ≤ N ((r : ℝ) * u) ω := by
        intro r
        induction r with
        | zero => intro _; exact Nat.zero_le _
        | succ r ih =>
          intro hr
          have hih := ih (Nat.le_of_succ_le hr)
          have hinc := hpos_inc r (Nat.lt_of_succ_le hr)
          have hle : N ((r : ℝ) * u) ω ≤ N ((r + 1 : ℕ) * u) ω := by
            refine hN.isCountingProcess.le_of_le (mul_nonneg (Nat.cast_nonneg r) hu_nonneg) ?_ ω
            push_cast
            nlinarith
          omega
      have h1 : m ≤ N 1 ω := by
        have := hge m le_rfl
        rwa [hmu] at this
      have : N 1 ω = k := hω
      omega
    have hle_union : P.real {ω | N 1 ω = k} ≤ ∑ j ∈ Finset.range m, P.real (A j) :=
      (measureReal_mono hsub (measure_ne_top P _)).trans
        (measureReal_biUnion_finset_le (Finset.range m) A)
    have hsum0 : ∑ j ∈ Finset.range m, P.real (A j) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp only [A]
      have hju : 0 ≤ (j : ℝ) * u := mul_nonneg (Nat.cast_nonneg j) hu_nonneg
      have hstep : ((j + 1 : ℕ) : ℝ) * u = (j : ℝ) * u + u := by
        push_cast
        ring
      rw [hstep, hN.hasStationaryIncrements.measureReal_sub_eq hju hu_nonneg 0, hu0]
    exact le_antisymm (hle_union.trans hsum0.le) measureReal_nonneg
  have hprob := hasSum_measureReal_preimage_singleton (P := P)
    (hN.isCountingProcess.measurable zero_le_one).aemeasurable
  have h10 : (1 : ℝ) = 0 := by
    rw [← hprob.tsum_eq]
    simp [hall]
  norm_num at h10

private lemma IsInfinitesimalDegenerateBellProcess.measureReal_zero_eq_exp_log
    {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : IsInfinitesimalDegenerateBellProcess lam α θ N P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | N t ω = 0} = Real.exp (Real.log (P.real {ω | N 1 ω = 0}) * t) := by
  have hP : IsProbabilityMeasure P := hN.isCountingProcess.isProbabilityMeasure
  have hanti : AntitoneOn (fun u : ℝ ↦ P.real {ω | N u ω = 0}) (Set.Ici 0) := by
    intro u hu v hv huv
    refine measureReal_mono fun ω hω ↦ ?_
    have hle : N u ω ≤ N v ω := hN.isCountingProcess.le_of_le hu huv ω
    have hv0 : N v ω = 0 := hω
    change N u ω = 0
    omega
  refine eq_exp_of_mul_add_antitone ?_ ?_ (fun u v hu hv ↦ hN.measureReal_zero_add hu hv) hanti ht
  · have huniv : {ω | N 0 ω = 0} = Set.univ := Set.eq_univ_of_forall hN.zero_eq
    rw [huniv, probReal_univ]
  · intro u hu
    let n : ℕ := ⌈u⌉₊
    have hun : u ≤ (n : ℝ) := Nat.le_ceil u
    have hpos_n : 0 < P.real {ω | N (n : ℝ) ω = 0} := by
      have hmul := hN.measureReal_zero_nat_mul n zero_le_one
      rw [mul_one] at hmul
      rw [hmul]
      exact pow_pos hN.measureReal_zero_one_pos n
    exact lt_of_lt_of_le hpos_n (hanti hu (Nat.cast_nonneg n) hun)

private lemma IsInfinitesimalDegenerateBellProcess.laplaceProcess_eq_exp_log
    {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : IsInfinitesimalDegenerateBellProcess lam α θ N P)
    {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    laplaceProcess N P x t = Real.exp (Real.log (laplaceProcess N P x 1) * t) := by
  have hP : IsProbabilityMeasure P := hN.isCountingProcess.isProbabilityMeasure
  have hanti : AntitoneOn (laplaceProcess N P x) (Set.Ici 0) := by
    intro u hu v hv huv
    have hint : ∀ ⦃w : ℝ⦄, 0 ≤ w → Integrable (fun ω ↦ Real.exp (-x * (N w ω : ℝ))) P := by
      intro w hw
      refine Integrable.of_bound
        ((Real.continuous_exp.measurable.comp
          (measurable_const.mul (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))))).comp
            (hN.isCountingProcess.measurable hw)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      nlinarith [Nat.cast_nonneg (α := ℝ) (N w ω)]
    refine integral_mono (hint hv) (hint hu) fun ω ↦ ?_
    apply Real.exp_le_exp.mpr
    have hle : (N u ω : ℝ) ≤ (N v ω : ℝ) :=
      Nat.cast_le.mpr (hN.isCountingProcess.le_of_le hu huv ω)
    nlinarith
  exact eq_exp_of_mul_add_antitone (laplaceProcess_zero hN.zero_eq x)
    (fun u hu ↦ hN.isCountingProcess.laplaceProcess_pos hx hu)
    (fun u v hu hv ↦ hN.laplaceProcess_add hx hu hv) hanti ht

private lemma tendsto_one_sub_exp_div (c : ℝ) :
    Tendsto (fun s : ℝ ↦ (1 - Real.exp (-c * s)) / s) (𝓝[>] 0) (𝓝 c) := by
  have hderiv : HasDerivAt (fun s : ℝ ↦ Real.exp (-c * s)) (-c) 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -c * s) (-c) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-c)
    simpa [mul_zero, Real.exp_zero, mul_one] using hlin.exp
  have hsl := hderiv.tendsto_slope_zero_right.neg
  rw [neg_neg] at hsl
  refine hsl.congr fun s ↦ ?_
  simp only [zero_add, mul_zero, Real.exp_zero, smul_eq_mul]
  ring

private lemma IsInfinitesimalDegenerateBellProcess.neg_log_laplaceProcess_one_eq
    {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : IsInfinitesimalDegenerateBellProcess lam α θ N P)
    {x : ℝ} (hx : 0 < x) :
    -Real.log (laplaceProcess N P x 1) =
      -Real.log (P.real {ω | N 1 ω = 0}) -
        α * (degenerateExpOne lam (Real.exp (-x) * θ) - 1) := by
  have hP : IsProbabilityMeasure P := hN.isCountingProcess.isProbabilityMeasure
  let c0 : ℝ := -Real.log (P.real {ω | N 1 ω = 0})
  let cx : ℝ := -Real.log (laplaceProcess N P x 1)
  let z : ℝ := Real.exp (-x)
  let r : ℕ → ℝ := fun k ↦
    α * (degenerateDescFactorial lam 1 (k + 1) / ((k + 1).factorial : ℝ)) * θ ^ (k + 1)
  have hz_pos : 0 < z := Real.exp_pos (-x)
  have hz_lt : z < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hlim_c0 : Tendsto (fun s : ℝ ↦ (1 - P.real {ω | N s ω = 0}) / s) (𝓝[>] 0) (𝓝 c0) := by
    refine (tendsto_one_sub_exp_div c0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [hN.measureReal_zero_eq_exp_log hs.le]
    dsimp only [c0]
    rw [neg_neg]
  have hlim_cx : Tendsto (fun s : ℝ ↦ (1 - laplaceProcess N P x s) / s) (𝓝[>] 0) (𝓝 cx) := by
    refine (tendsto_one_sub_exp_div cx).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [hN.laplaceProcess_eq_exp_log hx.le hs.le]
    dsimp only [cx]
    rw [neg_neg]
  have hlim_r : ∀ k : ℕ,
      Tendsto (fun s : ℝ ↦ P.real {ω | N s ω = k + 1} / s) (𝓝[>] 0) (𝓝 (r k)) := fun k ↦
    hN.tendsto_measureReal_div (Nat.succ_pos k)
  have hbounds : ∀ K : ℕ,
      (∑ k ∈ Finset.range K, (1 - z ^ (k + 1)) * r k) +
        (1 - z ^ (K + 1)) * (c0 - ∑ k ∈ Finset.range K, r k) ≤ cx ∧
      cx ≤ c0 - ∑ k ∈ Finset.range K, z ^ (k + 1) * r k := by
    intro K
    have hts_bounds : ∀ ⦃s : ℝ⦄, 0 < s →
        (∑ k ∈ Finset.range K, (1 - z ^ (k + 1)) * (P.real {ω | N s ω = k + 1} / s)) +
          (1 - z ^ (K + 1)) *
            ((1 - P.real {ω | N s ω = 0}) / s -
              ∑ k ∈ Finset.range K, P.real {ω | N s ω = k + 1} / s) ≤
          (1 - laplaceProcess N P x s) / s ∧
        (1 - laplaceProcess N P x s) / s ≤
          (1 - P.real {ω | N s ω = 0}) / s -
            ∑ k ∈ Finset.range K, z ^ (k + 1) * (P.real {ω | N s ω = k + 1} / s) := by
      intro s hs
      let p : ℕ → ℝ := fun k ↦ P.real {ω | N s ω = k + 1}
      have hmeas : AEMeasurable (N s) P := (hN.isCountingProcess.measurable hs.le).aemeasurable
      have hp_sum : Summable p :=
        (_root_.summable_nat_add_iff 1).mpr (summable_measureReal_preimage_singleton hmeas)
      have hp_tsum : ∑' k : ℕ, p k = 1 - P.real {ω | N s ω = 0} := by
        have h := (hN.isCountingProcess.measureReal_zero_add_tsum_succ hs.le).2
        linarith
      have hlap_hasSum := hN.isCountingProcess.hasSum_laplaceProcess hx.le hs.le
      have hpz_sum : Summable (fun k : ℕ ↦ p k * z ^ (k + 1)) :=
        (_root_.summable_nat_add_iff 1).mpr hlap_hasSum.summable
      have hlap_eq : 1 - laplaceProcess N P x s = ∑' k : ℕ, (1 - z ^ (k + 1)) * p k := by
        have hsplit : laplaceProcess N P x s =
            P.real {ω | N s ω = 0} + ∑' k : ℕ, p k * z ^ (k + 1) := by
          rw [← hlap_hasSum.tsum_eq, hlap_hasSum.summable.tsum_eq_zero_add]
          simp [p, z]
        have hsub : ∑' k : ℕ, (1 - z ^ (k + 1)) * p k =
            (∑' k : ℕ, p k) - ∑' k : ℕ, p k * z ^ (k + 1) := by
          have hcongr : (fun k : ℕ ↦ (1 - z ^ (k + 1)) * p k) =
              fun k : ℕ ↦ p k - p k * z ^ (k + 1) := funext fun k ↦ by ring
          rw [hcongr]
          exact hp_sum.tsum_sub hpz_sum
        rw [hsub, hp_tsum, hsplit]
        ring
      have hdiff_sum : Summable (fun k : ℕ ↦ (1 - z ^ (k + 1)) * p k) := by
        have hcongr : (fun k : ℕ ↦ (1 - z ^ (k + 1)) * p k) =
            fun k : ℕ ↦ p k - p k * z ^ (k + 1) := funext fun k ↦ by ring
        rw [hcongr]
        exact hp_sum.sub hpz_sum
      have htail_p : ∑' k : ℕ, p (k + K) =
          (1 - P.real {ω | N s ω = 0}) - ∑ k ∈ Finset.range K, p k := by
        have hsp := hp_sum.sum_add_tsum_nat_add K
        linarith
      have htail_diff :
          1 - laplaceProcess N P x s =
            (∑ k ∈ Finset.range K, (1 - z ^ (k + 1)) * p k) +
              ∑' k : ℕ, (1 - z ^ (k + K + 1)) * p (k + K) := by
        rw [hlap_eq, ← hdiff_sum.sum_add_tsum_nat_add K]
      have hp_shift : Summable (fun k : ℕ ↦ p (k + K)) :=
        (_root_.summable_nat_add_iff K).mpr hp_sum
      have hdiff_shift : Summable (fun k : ℕ ↦ (1 - z ^ (k + K + 1)) * p (k + K)) :=
        (_root_.summable_nat_add_iff K).mpr hdiff_sum
      have htail_lo :
          (1 - z ^ (K + 1)) * (∑' k : ℕ, p (k + K)) ≤
            ∑' k : ℕ, (1 - z ^ (k + K + 1)) * p (k + K) := by
        rw [← tsum_mul_left]
        refine (hp_shift.mul_left (1 - z ^ (K + 1))).tsum_le_tsum (fun k ↦ ?_) hdiff_shift
        refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
        have hpow : z ^ (k + K + 1) ≤ z ^ (K + 1) :=
          pow_le_pow_of_le_one hz_pos.le hz_lt.le (by omega)
        linarith
      have htail_hi :
          ∑' k : ℕ, (1 - z ^ (k + K + 1)) * p (k + K) ≤ ∑' k : ℕ, p (k + K) := by
        refine hdiff_shift.tsum_le_tsum (fun k ↦ ?_) hp_shift
        have hpow : 0 ≤ z ^ (k + K + 1) := pow_nonneg hz_pos.le _
        nlinarith [measureReal_nonneg (μ := P) (s := {ω | N s ω = k + K + 1})]
      have hlo_raw :
          (∑ k ∈ Finset.range K, (1 - z ^ (k + 1)) * p k) +
            (1 - z ^ (K + 1)) * ((1 - P.real {ω | N s ω = 0}) - ∑ k ∈ Finset.range K, p k) ≤
          1 - laplaceProcess N P x s := by
        rw [htail_diff, ← htail_p]
        linarith
      have hhi_raw :
          1 - laplaceProcess N P x s ≤
            (1 - P.real {ω | N s ω = 0}) - ∑ k ∈ Finset.range K, z ^ (k + 1) * p k := by
        have hrew : (∑ k ∈ Finset.range K, (1 - z ^ (k + 1)) * p k) +
            ((1 - P.real {ω | N s ω = 0}) - ∑ k ∈ Finset.range K, p k) =
            (1 - P.real {ω | N s ω = 0}) - ∑ k ∈ Finset.range K, z ^ (k + 1) * p k := by
          have hsum_sub : ∑ k ∈ Finset.range K, (1 - z ^ (k + 1)) * p k =
              (∑ k ∈ Finset.range K, p k) - ∑ k ∈ Finset.range K, z ^ (k + 1) * p k := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
          linarith
        rw [htail_diff, ← hrew, ← htail_p]
        linarith
      constructor
      · have hdiv := div_le_div_of_nonneg_right hlo_raw hs.le
        convert hdiv using 1
        dsimp only [p]
        simp only [add_div, sub_div, mul_div_assoc, Finset.sum_div]
      · have hdiv := div_le_div_of_nonneg_right hhi_raw hs.le
        convert hdiv using 1
        dsimp only [p]
        simp only [sub_div, mul_div_assoc, Finset.sum_div]
    have htendsto_range : ∀ (M : ℕ) (f : ℕ → ℝ → ℝ) (g : ℕ → ℝ),
        (∀ k : ℕ, Tendsto (f k) (𝓝[>] 0) (𝓝 (g k))) →
        Tendsto (fun s : ℝ ↦ ∑ k ∈ Finset.range M, f k s) (𝓝[>] 0)
          (𝓝 (∑ k ∈ Finset.range M, g k)) := by
      intro M f g hf
      induction M with
      | zero => simp
      | succ n ih =>
        simpa [Finset.sum_range_succ] using ih.add (hf n)
    constructor
    · have hlo_lim : Tendsto (fun s : ℝ ↦
          (∑ k ∈ Finset.range K, (1 - z ^ (k + 1)) * (P.real {ω | N s ω = k + 1} / s)) +
            (1 - z ^ (K + 1)) *
              ((1 - P.real {ω | N s ω = 0}) / s -
                ∑ k ∈ Finset.range K, P.real {ω | N s ω = k + 1} / s)) (𝓝[>] 0)
          (𝓝 ((∑ k ∈ Finset.range K, (1 - z ^ (k + 1)) * r k) +
            (1 - z ^ (K + 1)) * (c0 - ∑ k ∈ Finset.range K, r k))) := by
        refine (htendsto_range K _ _ fun k ↦ (hlim_r k).const_mul _).add ?_
        exact (hlim_c0.sub (htendsto_range K _ _ hlim_r)).const_mul _
      exact le_of_tendsto_of_tendsto hlo_lim hlim_cx
        (Eventually.mono self_mem_nhdsWithin fun s hs ↦ (hts_bounds hs).1)
    · have hhi_lim : Tendsto (fun s : ℝ ↦
          (1 - P.real {ω | N s ω = 0}) / s -
            ∑ k ∈ Finset.range K, z ^ (k + 1) * (P.real {ω | N s ω = k + 1} / s)) (𝓝[>] 0)
          (𝓝 (c0 - ∑ k ∈ Finset.range K, z ^ (k + 1) * r k)) :=
        hlim_c0.sub (htendsto_range K _ _ fun k ↦ (hlim_r k).const_mul _)
      exact le_of_tendsto_of_tendsto hlim_cx hhi_lim
        (Eventually.mono self_mem_nhdsWithin fun s hs ↦ (hts_bounds hs).2)
  have hu : |lam * (z * θ)| < 1 := by
    have hz_abs : |z| ≤ 1 := by rw [abs_of_pos hz_pos]; exact hz_lt.le
    calc
      |lam * (z * θ)| = |lam * θ| * |z| := by rw [mul_left_comm lam, abs_mul, mul_comm |z|]
      _ ≤ |lam * θ| * 1 := mul_le_mul_of_nonneg_left hz_abs (abs_nonneg _)
      _ = |lam * θ| := mul_one _
      _ < 1 := hN.abs_mul_lt_one
  have hr_sum : HasSum r (α * (degenerateExpOne lam θ - 1)) := by
    simpa only [r, one_mul] using hasSum_jumpRate_mul_pow α θ 1 (by simpa using hN.abs_mul_lt_one)
  have hzr_sum : HasSum (fun k : ℕ ↦ z ^ (k + 1) * r k)
      (α * (degenerateExpOne lam (z * θ) - 1)) := by
    refine (hasSum_jumpRate_mul_pow α θ z hu).congr_fun fun k ↦ ?_
    dsimp only [r]
    rw [mul_pow]
    ring
  have h1zr_sum : HasSum (fun k : ℕ ↦ (1 - z ^ (k + 1)) * r k)
      (α * (degenerateExpOne lam θ - 1) - α * (degenerateExpOne lam (z * θ) - 1)) := by
    have hcongr : (fun k : ℕ ↦ (1 - z ^ (k + 1)) * r k) = fun k : ℕ ↦ r k - z ^ (k + 1) * r k :=
      funext fun k ↦ by ring
    rw [hcongr]
    exact hr_sum.sub hzr_sum
  have hz_pow_lim : Tendsto (fun K : ℕ ↦ 1 - z ^ (K + 1)) atTop (𝓝 1) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hz_pos.le hz_lt).comp
      (tendsto_add_atTop_nat 1)
    simpa using tendsto_const_nhds.sub hpow
  have hlo_atTop : Tendsto (fun K : ℕ ↦
        (∑ k ∈ Finset.range K, (1 - z ^ (k + 1)) * r k) +
          (1 - z ^ (K + 1)) * (c0 - ∑ k ∈ Finset.range K, r k)) atTop
      (𝓝 (c0 - α * (degenerateExpOne lam (z * θ) - 1))) := by
    have h1 := h1zr_sum.tendsto_sum_nat.add
      (hz_pow_lim.mul ((tendsto_const_nhds (x := c0)).sub hr_sum.tendsto_sum_nat))
    convert h1 using 2
    ring
  have hhi_atTop : Tendsto (fun K : ℕ ↦ c0 - ∑ k ∈ Finset.range K, z ^ (k + 1) * r k) atTop
      (𝓝 (c0 - α * (degenerateExpOne lam (z * θ) - 1))) :=
    tendsto_const_nhds.sub hzr_sum.tendsto_sum_nat
  have hle1 : c0 - α * (degenerateExpOne lam (z * θ) - 1) ≤ cx :=
    le_of_tendsto hlo_atTop (Eventually.of_forall fun K ↦ (hbounds K).1)
  have hle2 : cx ≤ c0 - α * (degenerateExpOne lam (z * θ) - 1) :=
    ge_of_tendsto hhi_atTop (Eventually.of_forall fun K ↦ (hbounds K).2)
  exact le_antisymm hle2 hle1

private lemma IsInfinitesimalDegenerateBellProcess.neg_log_measureReal_zero_one_eq
    {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : IsInfinitesimalDegenerateBellProcess lam α θ N P) :
    -Real.log (P.real {ω | N 1 ω = 0}) = α * (degenerateExpOne lam θ - 1) := by
  have hP : IsProbabilityMeasure P := hN.isCountingProcess.isProbabilityMeasure
  let c0 : ℝ := -Real.log (P.real {ω | N 1 ω = 0})
  have hlap_lim : Tendsto (fun x : ℝ ↦ laplaceProcess N P x 1) (𝓝[>] 0) (𝓝 1) := by
    have h1 : (1 : ℝ) = ∫ _ : Ω, (1 : ℝ) ∂P := by simp
    rw [show 𝓝 (1 : ℝ) = 𝓝 (∫ _ : Ω, (1 : ℝ) ∂P) from congrArg 𝓝 h1]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
      (integrable_const (1 : ℝ)) ?_
    · filter_upwards [self_mem_nhdsWithin] with x _
      exact ((Real.continuous_exp.measurable.comp
        (measurable_const.mul (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))))).comp
          (hN.isCountingProcess.measurable zero_le_one)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      refine Eventually.of_forall fun ω ↦ ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      nlinarith [Nat.cast_nonneg (α := ℝ) (N 1 ω)]
    · refine Eventually.of_forall fun ω ↦ ?_
      have hcont : Continuous (fun x : ℝ ↦ Real.exp (-x * (N 1 ω : ℝ))) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlhs_lim : Tendsto (fun x : ℝ ↦ -Real.log (laplaceProcess N P x 1)) (𝓝[>] 0) (𝓝 0) := by
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hlap_lim
    simpa [Real.log_one] using hlog.neg
  have hrhs_lim : Tendsto (fun x : ℝ ↦
      c0 - α * (degenerateExpOne lam (Real.exp (-x) * θ) - 1)) (𝓝[>] 0)
      (𝓝 (c0 - α * (degenerateExpOne lam θ - 1))) := by
    have hpos : 0 < 1 + lam * θ := by linarith [(abs_lt.mp hN.abs_mul_lt_one).1]
    have hcont_exp : Tendsto (fun x : ℝ ↦ Real.exp (-x) * θ) (𝓝[>] 0) (𝓝 θ) := by
      have hc : Continuous (fun x : ℝ ↦ Real.exp (-x) * θ) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hdeg := (hasDerivAt_degenerateExpOne lam hpos).continuousAt.tendsto.comp hcont_exp
    exact tendsto_const_nhds.sub ((hdeg.sub_const 1).const_mul α)
  have heq_lim : Tendsto (fun x : ℝ ↦ -Real.log (laplaceProcess N P x 1)) (𝓝[>] 0)
      (𝓝 (c0 - α * (degenerateExpOne lam θ - 1))) := by
    refine hrhs_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact (hN.neg_log_laplaceProcess_one_eq hx).symm
  have h0eq : (0 : ℝ) = c0 - α * (degenerateExpOne lam θ - 1) :=
    tendsto_nhds_unique hlhs_lim heq_lim
  linarith

/-- Exact zero-jump probability formula for an infinitesimal degenerate Bell process: for all
$t \ge 0$, $P\{N_\lambda(t) = 0\} = \exp(-\alpha t (e_\lambda(\theta) - 1))$. -/
theorem IsInfinitesimalDegenerateBellProcess.measureReal_zero_eq_exp
    {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : IsInfinitesimalDegenerateBellProcess lam α θ N P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | N t ω = 0} = Real.exp (-(α * t * (degenerateExpOne lam θ - 1))) := by
  rw [hN.measureReal_zero_eq_exp_log ht]
  have hlog : Real.log (P.real {ω | N 1 ω = 0}) = -(α * (degenerateExpOne lam θ - 1)) := by
    linarith [hN.neg_log_measureReal_zero_one_eq]
  rw [hlog]
  congr 1
  ring

/-- Equation (22) (`eq18`, `main.tex:380-385`): as $s \to 0^+$,
$P\{N_\lambda(s) = 0\} = 1 - \alpha s (e_\lambda(\theta) - 1) + o(s)$. -/
theorem IsInfinitesimalDegenerateBellProcess.tendsto_measureReal_zero_sub
    {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : IsInfinitesimalDegenerateBellProcess lam α θ N P) :
    Tendsto (fun s : ℝ ↦
      (P.real {ω | N s ω = 0} - (1 - α * s * (degenerateExpOne lam θ - 1))) / s)
      (𝓝[>] 0) (𝓝 0) := by
  let c : ℝ := α * (degenerateExpOne lam θ - 1)
  have h0 := (tendsto_one_sub_exp_div c).sub (tendsto_const_nhds (x := c))
  rw [sub_self] at h0
  have hneg := h0.neg
  rw [neg_zero] at hneg
  refine hneg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [hN.measureReal_zero_eq_exp hs.le]
  dsimp only [c]
  have hexp : -(α * s * (degenerateExpOne lam θ - 1)) =
      -(α * (degenerateExpOne lam θ - 1)) * s := by
    ring
  rw [hexp]
  have hs0 : s ≠ 0 := hs.ne'
  field_simp [hs0]
  ring

/-- Equations (28)–(29) (`eq24`, `eq25`, `main.tex:437-448`): for all $t \ge 0$ and $x \ge 0$,
$E[\exp(-x N_\lambda(t))] = g(t) = \exp(\alpha t (e_\lambda(e^{-x}\theta) - e_\lambda(\theta)))$. -/
theorem IsInfinitesimalDegenerateBellProcess.laplaceProcess_eq_exp
    {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : IsInfinitesimalDegenerateBellProcess lam α θ N P)
    {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    laplaceProcess N P x t =
      Real.exp (α * t * (degenerateExpOne lam (Real.exp (-x) * θ) - degenerateExpOne lam θ)) := by
  have hP : IsProbabilityMeasure P := hN.isCountingProcess.isProbabilityMeasure
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [laplaceProcess_def]
  · rw [hN.laplaceProcess_eq_exp_log hx ht]
    have hlog : Real.log (laplaceProcess N P x 1) =
        α * (degenerateExpOne lam (Real.exp (-x) * θ) - degenerateExpOne lam θ) := by
      have h1 := hN.neg_log_laplaceProcess_one_eq hx_pos
      have h2 := hN.neg_log_measureReal_zero_one_eq
      linarith
    rw [hlog]
    congr 1
    ring

/-- Equation (23) (`eq19`, `main.tex:389-397`): for $x \ge 0$, as $s \to 0^+$,
$E[\exp(-x N_\lambda(s))] = 1 + \alpha s (e_\lambda(e^{-x}\theta) - e_\lambda(\theta)) + o(s)$. -/
theorem IsInfinitesimalDegenerateBellProcess.tendsto_laplaceProcess_zero_sub
    {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : IsInfinitesimalDegenerateBellProcess lam α θ N P)
    {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun s : ℝ ↦
      (laplaceProcess N P x s -
        (1 + α * s * (degenerateExpOne lam (Real.exp (-x) * θ) - degenerateExpOne lam θ))) / s)
      (𝓝[>] 0) (𝓝 0) := by
  let c : ℝ := α * (degenerateExpOne lam (Real.exp (-x) * θ) - degenerateExpOne lam θ)
  have h0 := (tendsto_one_sub_exp_div (-c)).sub (tendsto_const_nhds (x := -c))
  rw [sub_self] at h0
  have hneg := h0.neg
  rw [neg_zero] at hneg
  refine hneg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [hN.laplaceProcess_eq_exp hx hs.le]
  dsimp only [c]
  have hexp : α * s * (degenerateExpOne lam (Real.exp (-x) * θ) - degenerateExpOne lam θ) =
      -(-(α * (degenerateExpOne lam (Real.exp (-x) * θ) - degenerateExpOne lam θ))) * s := by
    ring
  rw [hexp]
  have hs0 : s ≠ 0 := hs.ne'
  field_simp [hs0]
  ring

/-- Equations (24)–(25) (`eq20`, `eq21`, `main.tex:401-414`): for $t \ge 0$ and $x \ge 0$, as
$s \to 0^+$,
$g(t + s) - g(t) = g(t) \alpha s (e_\lambda(e^{-x}\theta) - e_\lambda(\theta)) + o(s)$. -/
theorem IsInfinitesimalDegenerateBellProcess.tendsto_laplaceProcess_sub
    {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : IsInfinitesimalDegenerateBellProcess lam α θ N P)
    {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    Tendsto (fun s : ℝ ↦
      (laplaceProcess N P x (t + s) - laplaceProcess N P x t -
        laplaceProcess N P x t *
          (α * s * (degenerateExpOne lam (Real.exp (-x) * θ) - degenerateExpOne lam θ))) / s)
      (𝓝[>] 0) (𝓝 0) := by
  have h0 := (hN.tendsto_laplaceProcess_zero_sub hx).const_mul (laplaceProcess N P x t)
  rw [mul_zero] at h0
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [hN.laplaceProcess_add hx ht hs.le]
  ring

/-- Right derivative of $g(t) = E[\exp(-x N_\lambda(t))]$ at $t = 0$:
$\lim_{s \to 0^+} \frac{g(s) - 1}{s} = \alpha (e_\lambda(e^{-x}\theta) - e_\lambda(\theta))$. -/
theorem IsInfinitesimalDegenerateBellProcess.tendsto_slope_laplaceProcess_zero
    {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : IsInfinitesimalDegenerateBellProcess lam α θ N P)
    {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun s : ℝ ↦ (laplaceProcess N P x s - 1) / s) (𝓝[>] 0)
      (𝓝 (α * (degenerateExpOne lam (Real.exp (-x) * θ) - degenerateExpOne lam θ))) := by
  let c : ℝ := α * (degenerateExpOne lam (Real.exp (-x) * θ) - degenerateExpOne lam θ)
  have h0 := (hN.tendsto_laplaceProcess_zero_sub hx).add (tendsto_const_nhds (x := c))
  rw [zero_add] at h0
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  dsimp only [c]
  have hs0 : s ≠ 0 := hs.ne'
  field_simp [hs0]
  ring

/-- Right-continuity of $g(t)$ at $t = 0$: $\lim_{s \to 0^+} g(s) = 1$. -/
theorem IsInfinitesimalDegenerateBellProcess.tendsto_laplaceProcess_zero
    {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : IsInfinitesimalDegenerateBellProcess lam α θ N P)
    {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (laplaceProcess N P x) (𝓝[>] 0) (𝓝 1) := by
  have hsl := hN.tendsto_slope_laplaceProcess_zero hx
  have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id'.2 nhdsWithin_le_nhds
  have hmul := (hsl.mul hid).add (tendsto_const_nhds (x := (1 : ℝ)))
  simp only [mul_zero, zero_add] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [div_mul_cancel₀ _ hs.ne', sub_add_cancel]

/-- Equation (26) (`eq22`, `main.tex:418-422`): for all $t > 0$ and $x \ge 0$, $g$ is differentiable
at $t$ with derivative
$\frac{dg(t)}{dt} = g(t) \alpha (e_\lambda(e^{-x}\theta) - e_\lambda(\theta))$. -/
theorem IsInfinitesimalDegenerateBellProcess.hasDerivAt_laplaceProcess_of_pos
    {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : IsInfinitesimalDegenerateBellProcess lam α θ N P)
    {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    HasDerivAt (laplaceProcess N P x)
      (laplaceProcess N P x t *
        (α * (degenerateExpOne lam (Real.exp (-x) * θ) - degenerateExpOne lam θ))) t := by
  let c : ℝ := α * (degenerateExpOne lam (Real.exp (-x) * θ) - degenerateExpOne lam θ)
  have hexp_deriv : HasDerivAt (fun u : ℝ ↦ Real.exp (c * u)) (Real.exp (c * t) * c) t := by
    have hlin : HasDerivAt (fun u : ℝ ↦ c * u) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    simpa [mul_comm] using hlin.exp
  have hev : laplaceProcess N P x =ᶠ[𝓝 t] fun u : ℝ ↦ Real.exp (c * u) := by
    filter_upwards [Ioi_mem_nhds ht] with u (hu : 0 < u)
    rw [hN.laplaceProcess_eq_exp hx hu.le]
    dsimp only [c]
    congr 1
    ring
  have hgt : laplaceProcess N P x t = Real.exp (c * t) := by
    rw [hN.laplaceProcess_eq_exp hx ht.le]
    dsimp only [c]
    congr 1
    ring
  rw [hgt]
  exact hexp_deriv.congr_of_eventuallyEq hev

/-- Equation (26) (`eq22`, `main.tex:418-422`) on $[0, \infty)$: for all $t \ge 0$ and $x \ge 0$,
$g$ has right/interior derivative $g(t) \alpha (e_\lambda(e^{-x}\theta) - e_\lambda(\theta))$ within
$[0, \infty)$ at $t$. -/
theorem IsInfinitesimalDegenerateBellProcess.hasDerivWithinAt_laplaceProcess
    {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : IsInfinitesimalDegenerateBellProcess lam α θ N P)
    {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    HasDerivWithinAt (laplaceProcess N P x)
      (laplaceProcess N P x t *
        (α * (degenerateExpOne lam (Real.exp (-x) * θ) - degenerateExpOne lam θ)))
      (Set.Ici 0) t := by
  have hP : IsProbabilityMeasure P := hN.isCountingProcess.isProbabilityMeasure
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [hasDerivWithinAt_iff_tendsto_slope]
    have hdiff : Set.Ici (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) := by
      ext u
      simp [lt_iff_le_and_ne, eq_comm]
    rw [hdiff, laplaceProcess_zero hN.zero_eq x, one_mul]
    refine (hN.tendsto_slope_laplaceProcess_zero hx).congr fun s ↦ ?_
    simp [slope_def_field, laplaceProcess_zero hN.zero_eq x]
  · exact (hN.hasDerivAt_laplaceProcess_of_pos hx hpos).hasDerivWithinAt

/-- Equation (27) (`eq23`, `main.tex:430-434`): for all $t \ge 0$ and $x \ge 0$,
$\log g(t) = \alpha t (e_\lambda(e^{-x}\theta) - e_\lambda(\theta))$. -/
theorem IsInfinitesimalDegenerateBellProcess.log_laplaceProcess_eq
    {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : IsInfinitesimalDegenerateBellProcess lam α θ N P)
    {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    Real.log (laplaceProcess N P x t) =
      α * t * (degenerateExpOne lam (Real.exp (-x) * θ) - degenerateExpOne lam θ) := by
  rw [hN.laplaceProcess_eq_exp hx ht, Real.log_exp]

end Papers.arxiv_2304_05651
