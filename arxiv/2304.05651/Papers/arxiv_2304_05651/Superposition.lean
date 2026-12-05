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

public import Papers.arxiv_2304_05651.Process
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Probability.Independence.InfinitePi
public import PaperLib.Probability.FunctionalLimit.PoissonLimit

/-!
# Marginal Law, Second Definition, and Superposition of Degenerate Bell Processes

This file formalizes the second half of Section 2 (`main.tex:450-535`) of Taekyun Kim,
Dae San Kim, and Hye Kyung Kim, *"Study on discrete degenerate Bell distributions with two
parameters"* (`arXiv:2304.05651v1`):

* **Theorem 5 (`main.tex:450-458`)**:
  `Papers.«arxiv-2304.05651».IsInfinitesimalDegenerateBellProcess.hasDegenerateBellLaw` shows that
  every degenerate Bell process $\{N_\lambda(t) \mid t \ge 0\}$ with parameters $(\alpha, \theta)$
  under the infinitesimal definition satisfies $N_\lambda(t) \sim DB_\lambda(\alpha t, \theta)$ for
  all $t \ge 0$.
* **Definition 6 (`main.tex:464-474`) and Equivalence (`main.tex:462, 533`)**:
  `Papers.«arxiv-2304.05651».IsDegenerateBellProcess` formalizes the second definition of a
  degenerate Bell process via its marginal probability mass function, and
  `Papers.«arxiv-2304.05651».isInfinitesimalDegenerateBellProcess_iff_isDegenerateBellProcess`
  proves the equivalence of the two definitions noted in the Conclusion (`main.tex:533`).
* **Equations (30)–(34) (`eq30`, `eq31`, `eq29`, `eq32`, `eq33`, `main.tex:482-515`) and Theorem 7
  (`main.tex:519-523`)**:
  `Papers.«arxiv-2304.05651».measureReal_add_eq30`,
  `Papers.«arxiv-2304.05651».measureReal_partialSumProcess_two_eq31`,
  `Papers.«arxiv-2304.05651».measureReal_partialSumProcess_add_eq32`,
  `Papers.«arxiv-2304.05651».measureReal_partialSumProcess_succ_eq33`,
  `Papers.«arxiv-2304.05651».measureReal_partialSumProcess_eq29`, and
  `Papers.«arxiv-2304.05651».isDegenerateBellProcess_partialSumProcess` formalize the superposition
  of independent degenerate Bell processes
  $\widetilde{N}_{n,\lambda}(t) = \sum_{i=1}^n N_{i,\lambda}(t)$ with cumulative rate
  $\beta_n = \sum_{i=1}^n \alpha_i$.
* **Remark 8 (`main.tex:525-527`)**:
  `Papers.«arxiv-2304.05651».not_hasDegenerateBellLaw_add_of_theta_ne` and
  `Papers.«arxiv-2304.05651».not_isDegenerateBellProcess_add_of_theta_ne` prove that for two
  independent (degenerate) Bell random variables or processes with distinct scale parameters
  $\theta_1 \ne \theta_2$ ($\lambda \notin \{1/2, 1\}$, including the classical Bell case
  $\lambda = 0$), their sum is not a (degenerate) Bell random variable or process.
* **Non-vacuity witnesses**:
  `Papers.«arxiv-2304.05651».exists_isDegenerateBellProcess_witness`,
  `Papers.«arxiv-2304.05651».exists_isDegenerateBellProcess_half_witness`, and
  `Papers.«arxiv-2304.05651».exists_hasDegenerateBellLaw_half_witness` instantiate the process and
  distribution definitions on concrete probability spaces.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_05651

open Filter MeasureTheory ProbabilityTheory Real Combinatorics TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

/-! ### Theorem 5: Marginal law of an infinitesimal degenerate Bell process -/

/-- Theorem 5 (`main.tex:450-458`): if $\{N_\lambda(t) \mid t \ge 0\}$ is a degenerate Bell process
with parameters $(\alpha, \theta)$, then $N_\lambda(t) \sim DB_\lambda(\alpha t, \theta)$ for all
$t \ge 0$. -/
theorem IsInfinitesimalDegenerateBellProcess.hasDegenerateBellLaw
    {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : IsInfinitesimalDegenerateBellProcess lam α θ N P)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDegenerateBellLaw lam (α * t) θ (N t) P := by
  have hP : IsProbabilityMeasure P := hN.isCountingProcess.isProbabilityMeasure
  have hmeas : AEMeasurable (N t) P := (hN.isCountingProcess.measurable ht).aemeasurable
  have hPlaw : IsProbabilityMeasure (degenerateBellMeasure lam (α * t) θ) :=
    isProbabilityMeasure_degenerateBellMeasure hN.abs_mul_lt_one (hN.weight_nonneg ht)
  have hmap_fin : IsFiniteMeasure (P.map (N t)) := P.isFiniteMeasure_map (N t)
  refine ⟨hP, ⟨hmeas, ?_⟩, hN.abs_mul_lt_one, hN.weight_nonneg ht⟩
  apply measure_eq_of_pgf_eqOn
  have han₁ : AnalyticOnNhd ℝ (pgf id (P.map (N t))) (Set.Ioo (-1) 1) :=
    analyticOnNhd_pgf (P.map (N t))
  have han₂ : AnalyticOnNhd ℝ (pgf id (degenerateBellMeasure lam (α * t) θ)) (Set.Ioo (-1) 1) :=
    analyticOnNhd_pgf (degenerateBellMeasure lam (α * t) θ)
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  refine han₁.eqOn_of_preconnected_of_eventuallyEq han₂ isPreconnected_Ioo hmem ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
    with u hu
  have hu_pos : 0 < u := hu.1
  have hu_lt : u < 1 := hu.2
  have hlog : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu_pos.le hu_lt.le)
  have hexp_log : Real.exp (-(-Real.log u)) = u := by
    rw [neg_neg, Real.exp_log hu_pos]
  have hθu : |lam * (θ * u)| < 1 := by
    have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨by linarith, hu_lt.le⟩
    calc
      |lam * (θ * u)| = |lam * θ| * |u| := by rw [← mul_assoc, abs_mul]
      _ ≤ |lam * θ| * 1 := mul_le_mul_of_nonneg_left hu_abs (abs_nonneg _)
      _ = |lam * θ| := mul_one _
      _ < 1 := hN.abs_mul_lt_one
  have hlap := hN.laplaceProcess_eq_exp hlog ht
  rw [laplaceProcess_eq_pgf_exp_neg, hexp_log, ← pgf_map hmeas] at hlap
  rw [hlap, pgf_degenerateBellMeasure (hN.weight_nonneg ht) hθu, mul_comm u θ]

/-! ### Definition 6 and equivalence of the two definitions -/

/-- Definition 6 (`main.tex:464-474`): a counting process $\{N_\lambda(t) \mid t \ge 0\}$ is a
degenerate Bell process with parameters $(\alpha, \theta)$ if:
* (i) $N_\lambda(0) = 0$,
* (ii) $\{N_\lambda(t) \mid t \ge 0\}$ has stationary and independent increments, and
* (iii) for all $k \in \mathbb{N} \cup \{0\}$ and $t > 0$,
  $P\{N_\lambda(t) = k\} = e^{-\alpha t (e_\lambda(\theta) - 1)} \frac{\theta^k}{k!}
  \phi_{k,\lambda}(\alpha t)$. -/
structure IsDegenerateBellProcess {Ω : Type*} [MeasurableSpace Ω]
    (lam α θ : ℝ) (N : ℝ → Ω → ℕ) (P : Measure Ω) : Prop where
  isCountingProcess : IsCountingProcess N P
  abs_mul_lt_one : |lam * θ| < 1
  weight_nonneg : ∀ t : ℝ, 0 ≤ t → ∀ k : ℕ, 0 ≤ degenerateBellWeight lam (α * t) θ k
  zero_eq : ∀ ω : Ω, N 0 ω = 0
  hasStationaryIncrements : HasStationaryIncrements N P
  hasIndepIncrements : HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (N (t : ℝ) ω : ℤ)) P
  measureReal_eq : ∀ ⦃t : ℝ⦄, 0 < t → ∀ k : ℕ,
    P.real {ω | N t ω = k} = degenerateBellWeight lam (α * t) θ k

/-- Equivalence characterization for `IsDegenerateBellProcess`. -/
@[simp, grind =]
theorem isDegenerateBellProcess_iff {Ω : Type*} [MeasurableSpace Ω]
    (lam α θ : ℝ) (N : ℝ → Ω → ℕ) (P : Measure Ω) :
    IsDegenerateBellProcess lam α θ N P ↔
      IsCountingProcess N P ∧ |lam * θ| < 1 ∧
        (∀ t : ℝ, 0 ≤ t → ∀ k : ℕ, 0 ≤ degenerateBellWeight lam (α * t) θ k) ∧
        (∀ ω : Ω, N 0 ω = 0) ∧ HasStationaryIncrements N P ∧
        HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (N (t : ℝ) ω : ℤ)) P ∧
        (∀ ⦃t : ℝ⦄, 0 < t → ∀ k : ℕ,
          P.real {ω | N t ω = k} = degenerateBellWeight lam (α * t) θ k) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

private lemma degenerateBellPoly_zero_succ (lam : ℝ) (m : ℕ) :
    degenerateBellPoly lam 0 (m + 1) = 0 := by
  simp

private lemma degenerateDescFactorial_zero_succ (lam : ℝ) (n : ℕ) :
    degenerateDescFactorial lam 0 (n + 1) = 0 := by
  simp

/-- For a degenerate Bell process in the sense of Definition 6, the probability mass formula
$P\{N_\lambda(t) = k\} = e^{-\alpha t (e_\lambda(\theta) - 1)} \frac{\theta^k}{k!}
\phi_{k,\lambda}(\alpha t)$ holds for all $t \ge 0$ (including $t = 0$). -/
theorem IsDegenerateBellProcess.measureReal_eq_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : IsDegenerateBellProcess lam α θ N P) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    P.real {ω | N t ω = k} = degenerateBellWeight lam (α * t) θ k := by
  have hP : IsProbabilityMeasure P := hN.isCountingProcess.isProbabilityMeasure
  rcases eq_or_lt_of_le ht with rfl | hpos
  · cases k with
    | zero =>
      have huniv : {ω : Ω | N 0 ω = 0} = Set.univ := Set.eq_univ_of_forall hN.zero_eq
      rw [huniv, probReal_univ, mul_zero, degenerateBellWeight_zero, neg_zero, zero_mul,
        Real.exp_zero]
    | succ m =>
      have hemp : {ω : Ω | N 0 ω = m + 1} = ∅ := by
        ext ω
        simp [hN.zero_eq ω]
      rw [hemp, measureReal_empty, mul_zero, degenerateBellWeight_def,
        degenerateBellPoly_zero_succ, mul_zero]
  · exact hN.measureReal_eq hpos k

/-- Every degenerate Bell process in the sense of Definition 6 has marginal law
$N_\lambda(t) \sim DB_\lambda(\alpha t, \theta)$ for all $t \ge 0$. -/
theorem IsDegenerateBellProcess.hasDegenerateBellLaw {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : IsDegenerateBellProcess lam α θ N P) {t : ℝ} (ht : 0 ≤ t) :
    HasDegenerateBellLaw lam (α * t) θ (N t) P := by
  have hP : IsProbabilityMeasure P := hN.isCountingProcess.isProbabilityMeasure
  have hmeas : AEMeasurable (N t) P := (hN.isCountingProcess.measurable ht).aemeasurable
  refine ⟨hP, ⟨hmeas, ?_⟩, hN.abs_mul_lt_one, hN.weight_nonneg t ht⟩
  apply Measure.ext_of_singleton
  intro k
  have hpre : N t ⁻¹' {k} = {ω | N t ω = k} := rfl
  rw [Measure.map_apply_of_aemeasurable hmeas (measurableSet_singleton k),
    degenerateBellMeasure_singleton, ← hN.measureReal_eq_of_nonneg ht k, ← hpre,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]

/-- Theorem 5 implies Definition 6: every infinitesimal degenerate Bell process satisfies
Definition 6. -/
theorem IsInfinitesimalDegenerateBellProcess.toIsDegenerateBellProcess
    {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : IsInfinitesimalDegenerateBellProcess lam α θ N P) :
    IsDegenerateBellProcess lam α θ N P where
  isCountingProcess := hN.isCountingProcess
  abs_mul_lt_one := hN.abs_mul_lt_one
  weight_nonneg := fun _ ht k ↦ hN.weight_nonneg ht k
  zero_eq := hN.zero_eq
  hasStationaryIncrements := hN.hasStationaryIncrements
  hasIndepIncrements := hN.hasIndepIncrements
  measureReal_eq _ ht k := (hN.hasDegenerateBellLaw ht.le).measureReal_eq k

/-- For $n \ge 1$, the first degenerate Stirling number of the second kind satisfies
$S_{2,\lambda}(n + 1, 1) = (1)_{n + 1,\lambda}$. -/
theorem degenerateStirlingSecond_succ_one (lam : ℝ) (n : ℕ) :
    degenerateStirlingSecond lam (n + 1) 1 = degenerateDescFactorial lam 1 (n + 1) := by
  have h := factorial_mul_degenerateStirlingSecond_eq_sum lam (n + 1) 1
  simp only [Nat.factorial_one, Nat.cast_one, one_mul, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero,
    Nat.sub_self, pow_one, pow_zero, Nat.cast_zero, degenerateDescFactorial_zero_succ,
    mul_zero] at h
  exact h

/-- When $(1)_{l,\lambda} \ge 0$ for all $l \in \mathbb{N}$ and $x \ge 0$, the linear term of
$\phi_{k+1,\lambda}(x)$ satisfies $(1)_{k+1,\lambda} x \le \phi_{k+1,\lambda}(x)$. -/
theorem mul_degenerateDescFactorial_le_degenerateBellPoly {lam x : ℝ}
    (hdesc : ∀ l : ℕ, 0 ≤ degenerateDescFactorial lam 1 l) (hx : 0 ≤ x) (k : ℕ) :
    degenerateDescFactorial lam 1 (k + 1) * x ≤ degenerateBellPoly lam x (k + 1) := by
  rw [degenerateBellPoly_def, ← degenerateStirlingSecond_succ_one]
  have hmem : (1 : ℕ) ∈ Finset.range (k + 1 + 1) :=
    Finset.mem_range.mpr (Nat.succ_lt_succ (Nat.succ_pos k))
  have hle := Finset.single_le_sum
    (f := fun j : ℕ ↦ degenerateStirlingSecond lam (k + 1) j * x ^ j)
    (fun j _ ↦ mul_nonneg (degenerateStirlingSecond_nonneg_of_descFactorial_nonneg hdesc (k + 1) j)
      (pow_nonneg hx j)) hmem
  simpa only [pow_one] using hle

/-- Infinitesimal $\ell^1$ jump-rate asymptotics for the degenerate Bell distribution weights:
when $(1)_{l,\lambda} \ge 0$ for all $l \in \mathbb{N}$, $\alpha \ge 0$, $\theta \ge 0$, and
$|\lambda \theta| < 1$,
$\sum_{k=1}^\infty |p_{\alpha s, \theta}(k) - \alpha s \frac{(1)_{k,\lambda}}{k!} \theta^k| = o(s)$
as $s \to 0^+$. -/
theorem tendsto_l1_degenerateBellWeight_sub_jumpRate {lam α θ : ℝ}
    (hdesc : ∀ l : ℕ, 0 ≤ degenerateDescFactorial lam 1 l)
    (hα : 0 ≤ α) (hθ0 : 0 ≤ θ) (hθ : |lam * θ| < 1) :
    Tendsto (fun s : ℝ ↦
      (∑' k : ℕ, |degenerateBellWeight lam (α * s) θ (k + 1) -
        α * s * (degenerateDescFactorial lam 1 (k + 1) / ((k + 1).factorial : ℝ)) *
          θ ^ (k + 1)|) / s) (𝓝[>] 0) (𝓝 0) := by
  let c : ℝ := α * (degenerateExpOne lam θ - 1)
  let E : ℝ → ℝ := fun s ↦ Real.exp (-c * s)
  let r : ℕ → ℝ := fun k ↦
    α * (degenerateDescFactorial lam 1 (k + 1) / ((k + 1).factorial : ℝ)) * θ ^ (k + 1)
  have hr_nonneg : ∀ k : ℕ, 0 ≤ r k := fun k ↦
    mul_nonneg (mul_nonneg hα (div_nonneg (hdesc (k + 1)) (Nat.cast_nonneg _)))
      (pow_nonneg hθ0 (k + 1))
  have hr_sum : HasSum r c := by
    simpa only [c, r, one_mul] using hasSum_jumpRate_mul_pow α θ 1 (by simpa using hθ)
  have hE_deriv : HasDerivAt E (-c) 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -c * s) (-c) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-c)
    simpa [E, mul_zero, Real.exp_zero, mul_one] using hlin.exp
  have hE_cont : Tendsto E (𝓝[>] 0) (𝓝 1) := by
    have h0 : E 0 = 1 := by simp [E]
    rw [← h0]
    exact hE_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hE_slope : Tendsto (fun s : ℝ ↦ (1 - E s) / s) (𝓝[>] 0) (𝓝 c) := by
    have hsl := hE_deriv.tendsto_slope_zero_right
    have hneg := hsl.neg
    rw [neg_neg] at hneg
    refine hneg.congr fun s ↦ ?_
    simp only [E, zero_add, mul_zero, Real.exp_zero, smul_eq_mul]
    ring
  have hupper : Tendsto (fun s : ℝ ↦ ((1 - E s) / s - E s * c) + |E s - 1| * c)
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ (1 - E s) / s - E s * c) (𝓝[>] 0) (𝓝 (c - 1 * c)) :=
      hE_slope.sub (hE_cont.mul_const c)
    have h2 : Tendsto (fun s : ℝ ↦ |E s - 1| * c) (𝓝[>] 0) (𝓝 (|(1 : ℝ) - 1| * c)) :=
      ((hE_cont.sub_const 1).abs).mul_const c
    have h12 := h1.add h2
    simpa using h12
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact div_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _) hs.le
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hαs : 0 ≤ α * s := mul_nonneg hα hs.le
  have hw_sum : HasSum (fun k : ℕ ↦ degenerateBellWeight lam (α * s) θ (k + 1)) (1 - E s) := by
    have hfull := (hasSum_nat_add_iff' 1).mpr (hasSum_degenerateBellWeight (α * s) hθ)
    simp only [Finset.sum_range_one, degenerateBellWeight_zero] at hfull
    convert hfull using 2
    dsimp only [E, c]
    congr 1
    ring
  have hmaj_sum : HasSum (fun k : ℕ ↦
      (degenerateBellWeight lam (α * s) θ (k + 1) - E s * (s * r k)) +
        |E s - 1| * (s * r k))
      ((1 - E s - E s * (s * c)) + |E s - 1| * (s * c)) :=
    (hw_sum.sub ((hr_sum.mul_left s).mul_left (E s))).add
      ((hr_sum.mul_left s).mul_left |E s - 1|)
  have hterm_le : ∀ k : ℕ,
      |degenerateBellWeight lam (α * s) θ (k + 1) -
          α * s * (degenerateDescFactorial lam 1 (k + 1) / ((k + 1).factorial : ℝ)) *
            θ ^ (k + 1)| ≤
        (degenerateBellWeight lam (α * s) θ (k + 1) - E s * (s * r k)) +
          |E s - 1| * (s * r k) := fun k ↦ by
    have hsr : α * s * (degenerateDescFactorial lam 1 (k + 1) / ((k + 1).factorial : ℝ)) *
        θ ^ (k + 1) = s * r k := by
      dsimp only [r]
      ring
    rw [hsr]
    have hge : E s * (s * r k) ≤ degenerateBellWeight lam (α * s) θ (k + 1) := by
      rw [degenerateBellWeight_def]
      have hE_eq : Real.exp (-(α * s) * (degenerateExpOne lam θ - 1)) = E s := by
        dsimp only [E, c]
        congr 1
        ring
      rw [hE_eq]
      have hpoly := mul_degenerateDescFactorial_le_degenerateBellPoly hdesc hαs k
      have hfac : 0 ≤ E s * (θ ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
        mul_nonneg (Real.exp_nonneg _)
          (div_nonneg (pow_nonneg hθ0 (k + 1)) (Nat.cast_nonneg _))
      calc
        E s * (s * r k) =
            E s * (θ ^ (k + 1) / ((k + 1).factorial : ℝ)) *
              (degenerateDescFactorial lam 1 (k + 1) * (α * s)) := by
          dsimp only [r]
          ring
        _ ≤ E s * (θ ^ (k + 1) / ((k + 1).factorial : ℝ)) *
              degenerateBellPoly lam (α * s) (k + 1) :=
          mul_le_mul_of_nonneg_left hpoly hfac
    have hsplit : degenerateBellWeight lam (α * s) θ (k + 1) - s * r k =
        (degenerateBellWeight lam (α * s) θ (k + 1) - E s * (s * r k)) +
          (E s - 1) * (s * r k) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_mul,
      abs_of_nonneg (mul_nonneg hs.le (hr_nonneg k))]
  have htsum_le :
      (∑' k : ℕ, |degenerateBellWeight lam (α * s) θ (k + 1) -
        α * s * (degenerateDescFactorial lam 1 (k + 1) / ((k + 1).factorial : ℝ)) *
          θ ^ (k + 1)|) ≤
      (1 - E s - E s * (s * c)) + |E s - 1| * (s * c) := by
    rw [← hmaj_sum.tsum_eq]
    exact Summable.tsum_le_tsum hterm_le
      (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le hmaj_sum.summable)
      hmaj_sum.summable
  have hdiv_le := div_le_div_of_nonneg_right htsum_le hs.le
  have hrhs_eq : ((1 - E s - E s * (s * c)) + |E s - 1| * (s * c)) / s =
      ((1 - E s) / s - E s * c) + |E s - 1| * c := by
    have hs0 : s ≠ 0 := hs.ne'
    field_simp [hs0]
  rwa [hrhs_eq] at hdiv_le

private lemma hasDerivAt_degenerateBellPoly_mul (lam α : ℝ) (m : ℕ) :
    HasDerivAt (fun s : ℝ ↦ degenerateBellPoly lam (α * s) (m + 1))
      (degenerateDescFactorial lam 1 (m + 1) * α) 0 := by
  have hfn : (fun s : ℝ ↦ degenerateBellPoly lam (α * s) (m + 1)) =
      fun s : ℝ ↦ ∑ j ∈ Finset.range (m + 2),
        degenerateStirlingSecond lam (m + 1) j * (α * s) ^ j := by
    funext s
    exact degenerateBellPoly_def lam (α * s) (m + 1)
  rw [hfn]
  have hterm : ∀ j ∈ Finset.range (m + 2),
      HasDerivAt (fun s : ℝ ↦ degenerateStirlingSecond lam (m + 1) j * (α * s) ^ j)
        (if j = 1 then degenerateStirlingSecond lam (m + 1) 1 * α else 0) 0 := by
    intro j _
    match j with
    | 0 =>
      simpa using hasDerivAt_const (0 : ℝ) (degenerateStirlingSecond lam (m + 1) 0 * (1 : ℝ))
    | 1 =>
      have h1 : HasDerivAt (fun s : ℝ ↦ α * s) α 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul α
      simpa [pow_one] using h1.const_mul (degenerateStirlingSecond lam (m + 1) 1)
    | r + 2 =>
      have h1 : HasDerivAt (fun s : ℝ ↦ α * s) α 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul α
      have hpow := (h1.pow (r + 2)).const_mul (degenerateStirlingSecond lam (m + 1) (r + 2))
      simpa [mul_zero, zero_pow (Nat.succ_ne_zero r)] using hpow
  have hsum := HasDerivAt.fun_sum hterm
  have h1mem : (1 : ℕ) ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_ite_eq' (Finset.range (m + 2)) 1] at hsum
  simp only [h1mem, ↓reduceIte, degenerateStirlingSecond_succ_one lam m] at hsum
  exact hsum

private lemma hasDerivAt_degenerateBellWeight_mul_left (lam α θ : ℝ) (m : ℕ) :
    HasDerivAt (fun s : ℝ ↦ degenerateBellWeight lam (α * s) θ (m + 1))
      (α * (degenerateDescFactorial lam 1 (m + 1) / ((m + 1).factorial : ℝ)) *
        θ ^ (m + 1)) 0 := by
  have hfn : (fun s : ℝ ↦ degenerateBellWeight lam (α * s) θ (m + 1)) =
      fun s : ℝ ↦
        (Real.exp (-(α * s) * (degenerateExpOne lam θ - 1)) *
          (θ ^ (m + 1) / ((m + 1).factorial : ℝ))) *
        degenerateBellPoly lam (α * s) (m + 1) := by
    funext s
    exact degenerateBellWeight_def lam (α * s) θ (m + 1)
  rw [hfn]
  let c : ℝ := -(α * (degenerateExpOne lam θ - 1))
  have hlin : HasDerivAt (fun s : ℝ ↦ -(α * s) * (degenerateExpOne lam θ - 1)) c 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    dsimp only [c]
    ring
  have hE : HasDerivAt
      (fun s : ℝ ↦ Real.exp (-(α * s) * (degenerateExpOne lam θ - 1)) *
        (θ ^ (m + 1) / ((m + 1).factorial : ℝ)))
      (Real.exp (-(α * 0) * (degenerateExpOne lam θ - 1)) * c *
        (θ ^ (m + 1) / ((m + 1).factorial : ℝ))) 0 :=
    hlin.exp.mul_const (θ ^ (m + 1) / ((m + 1).factorial : ℝ))
  have hmul := hE.mul (hasDerivAt_degenerateBellPoly_mul lam α m)
  convert hmul using 1
  simp only [mul_zero, neg_zero, zero_mul, Real.exp_zero, one_mul, degenerateBellPoly_zero_succ]
  ring

/-- Definition 6 implies the first (infinitesimal) definition whenever $\alpha > 0$ and
$\theta > 0$. -/
theorem IsDegenerateBellProcess.toIsInfinitesimalDegenerateBellProcess
    {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : IsDegenerateBellProcess lam α θ N P)
    (hα : 0 < α) (hθ : 0 < θ) :
    IsInfinitesimalDegenerateBellProcess lam α θ N P where
  isCountingProcess := hN.isCountingProcess
  alpha_pos := hα
  theta_pos := hθ
  abs_mul_lt_one := hN.abs_mul_lt_one
  zero_eq := hN.zero_eq
  hasStationaryIncrements := hN.hasStationaryIncrements
  hasIndepIncrements := hN.hasIndepIncrements
  tendsto_jumpRate t ht k hk := by
    cases k with
    | zero => exact absurd hk (by decide)
    | succ m =>
      let r : ℝ := α * (degenerateDescFactorial lam 1 (m + 1) / ((m + 1).factorial : ℝ)) *
        θ ^ (m + 1)
      have hderiv := hasDerivAt_degenerateBellWeight_mul_left lam α θ m
      have hsl := hderiv.tendsto_slope_zero_right.sub (tendsto_const_nhds (x := r))
      rw [sub_self] at hsl
      refine hsl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      rw [hN.hasStationaryIncrements.measureReal_sub_eq ht hs.le (m + 1),
        hN.measureReal_eq hs (m + 1)]
      have h0 : degenerateBellWeight lam (α * 0) θ (m + 1) = 0 := by
        simp [degenerateBellWeight_def]
      rw [zero_add, h0, sub_zero, smul_eq_mul]
      dsimp only [r]
      have hs0 : s ≠ 0 := hs.ne'
      field_simp [hs0]

/-- Equivalence of the two definitions of a degenerate Bell process (`main.tex:462, 533`) for
$(\alpha, \theta) \in \mathbb{R}_+^2$. -/
theorem isInfinitesimalDegenerateBellProcess_iff_isDegenerateBellProcess
    {Ω : Type*} [MeasurableSpace Ω]
    {lam α θ : ℝ} {N : ℝ → Ω → ℕ} {P : Measure Ω}
    (hα : 0 < α) (hθ : 0 < θ) :
    IsInfinitesimalDegenerateBellProcess lam α θ N P ↔
      IsDegenerateBellProcess lam α θ N P :=
  ⟨IsInfinitesimalDegenerateBellProcess.toIsDegenerateBellProcess,
    fun h ↦ h.toIsInfinitesimalDegenerateBellProcess hα hθ⟩

/-! ### Equations (30)–(34) (`eq30`, `eq31`, `eq29`, `eq32`, `eq33`) and Theorem 7: Superposition -/

/-- For two independent $\mathbb{N}$-valued random variables $X, Y$ on $(\Omega, P)$, the
probability mass function of $X + Y$ is the discrete convolution
$P\{X + Y = k\} = \sum_{i=0}^k P\{X = i\} P\{Y = k - i\}$. -/
theorem IndepFun.measureReal_add_eq_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℕ} (hIndep : IndepFun X Y P)
    (hX : Measurable X) (hY : Measurable Y) (k : ℕ) :
    P.real {ω | X ω + Y ω = k} =
      ∑ i ∈ Finset.range (k + 1), P.real {ω | X ω = i} * P.real {ω | Y ω = k - i} := by
  let A : ℕ → Set Ω := fun i ↦ X ⁻¹' {i} ∩ Y ⁻¹' {k - i}
  have hU : {ω | X ω + Y ω = k} = ⋃ i ∈ Finset.range (k + 1), A i := by
    ext ω
    simp only [A, Set.mem_ofPred, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ⟨X ω, Nat.lt_succ_of_le (by omega), rfl, by omega⟩, ?_⟩
    rintro ⟨i, _, rfl, hYi⟩
    omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (k + 1)) : Set ℕ) A := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_iff]
    rintro ω ⟨⟨hXi, _⟩, ⟨hXj, _⟩⟩
    exact hij (hXi.symm.trans hXj)
  have hmeas : ∀ i ∈ Finset.range (k + 1), MeasurableSet (A i) := fun i _ ↦
    (hX (measurableSet_singleton i)).inter (hY (measurableSet_singleton (k - i)))
  rw [hU, measureReal_biUnion_finset hdisj hmeas]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hind := (indepFun_iff_measure_inter_preimage_eq_mul.mp hIndep) {i} {k - i}
    (measurableSet_singleton i) (measurableSet_singleton (k - i))
  dsimp only [A]
  rw [measureReal_def, hind, ENNReal.toReal_mul]
  rfl

/-- Equation (30) (`eq30`, `main.tex:482-489`): for two independent degenerate Bell processes
$N_{1,\lambda}$ and $N_{2,\lambda}$ with parameters $(\alpha_1, \theta)$ and $(\alpha_2, \theta)$,
for all $t \ge 0$ and $k \in \mathbb{N}$,
$P[N_{1,\lambda}(t) + N_{2,\lambda}(t) = k] = \sum_{i=0}^k P[N_{1,\lambda}(t) = i]
P[N_{2,\lambda}(t) = k - i] = e^{-(\alpha_1 + \alpha_2)t(e_\lambda(\theta) - 1)} \frac{\theta^k}{k!}
\phi_{k,\lambda}((\alpha_1 + \alpha_2)t)$. -/
theorem measureReal_add_eq30 {Ω : Type*} [MeasurableSpace Ω]
    {lam α₁ α₂ θ : ℝ} {N₁ N₂ : ℝ → Ω → ℕ} {P : Measure Ω}
    (hN₁ : IsDegenerateBellProcess lam α₁ θ N₁ P)
    (hN₂ : IsDegenerateBellProcess lam α₂ θ N₂ P)
    {t : ℝ} (ht : 0 ≤ t) (hIndep : IndepFun (N₁ t) (N₂ t) P) (k : ℕ) :
    P.real {ω | N₁ t ω + N₂ t ω = k} =
        ∑ i ∈ Finset.range (k + 1),
          P.real {ω | N₁ t ω = i} * P.real {ω | N₂ t ω = k - i} ∧
      (∑ i ∈ Finset.range (k + 1),
          P.real {ω | N₁ t ω = i} * P.real {ω | N₂ t ω = k - i}) =
        degenerateBellWeight lam ((α₁ + α₂) * t) θ k := by
  have hP : IsProbabilityMeasure P := hN₁.isCountingProcess.isProbabilityMeasure
  have hconv := IndepFun.measureReal_add_eq_sum hIndep
    (hN₁.isCountingProcess.measurable ht) (hN₂.isCountingProcess.measurable ht) k
  refine ⟨hconv, ?_⟩
  have hsum : ∑ i ∈ Finset.range (k + 1),
        P.real {ω | N₁ t ω = i} * P.real {ω | N₂ t ω = k - i} =
      ∑ i ∈ Finset.range (k + 1),
        degenerateBellWeight lam (α₁ * t) θ i *
          degenerateBellWeight lam (α₂ * t) θ (k - i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hN₁.measureReal_eq_of_nonneg ht i, hN₂.measureReal_eq_of_nonneg ht (k - i)]
  rw [hsum, sum_range_degenerateBellWeight_mul, add_mul]

/-- The partial sum counting process $\widetilde{N}_{n,\lambda}(t) = \sum_{i < n} N_{i,\lambda}(t)$
(`main.tex:478, 521`). -/
def partialSumProcess {Ω : Type*} (N : ℕ → ℝ → Ω → ℕ) (n : ℕ) (t : ℝ) (ω : Ω) : ℕ :=
  ∑ i ∈ Finset.range n, N i t ω

/-- Unfolding identity for `partialSumProcess`. -/
theorem partialSumProcess_def {Ω : Type*} (N : ℕ → ℝ → Ω → ℕ) (n : ℕ) (t : ℝ) (ω : Ω) :
    partialSumProcess N n t ω = ∑ i ∈ Finset.range n, N i t ω := (rfl)

@[simp, grind =]
theorem partialSumProcess_zero {Ω : Type*} (N : ℕ → ℝ → Ω → ℕ) (t : ℝ) (ω : Ω) :
    partialSumProcess N 0 t ω = 0 := by
  simp [partialSumProcess_def]

@[simp, grind =]
theorem partialSumProcess_succ {Ω : Type*} (N : ℕ → ℝ → Ω → ℕ) (n : ℕ) (t : ℝ) (ω : Ω) :
    partialSumProcess N (n + 1) t ω = partialSumProcess N n t ω + N n t ω :=
  Finset.sum_range_succ (fun i ↦ N i t ω) n

/-- The cumulative rate parameter $\beta_n = \sum_{i < n} \alpha_i$ (`main.tex:478, 521`). -/
def partialSumAlpha (α : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, α i

/-- Unfolding identity for `partialSumAlpha`. -/
theorem partialSumAlpha_def (α : ℕ → ℝ) (n : ℕ) :
    partialSumAlpha α n = ∑ i ∈ Finset.range n, α i := (rfl)

@[simp, grind =]
theorem partialSumAlpha_zero (α : ℕ → ℝ) :
    partialSumAlpha α 0 = 0 := by
  simp [partialSumAlpha_def]

@[simp, grind =]
theorem partialSumAlpha_succ (α : ℕ → ℝ) (n : ℕ) :
    partialSumAlpha α (n + 1) = partialSumAlpha α n + α n :=
  Finset.sum_range_succ α n

/-- Equation (31) (`eq31`, `main.tex:491-495`): for $n = 2$,
$P[\widetilde{N}_{2,\lambda}(t) = k] = e^{-\beta_2 t (e_\lambda(\theta) - 1)} \frac{\theta^k}{k!}
\phi_{k,\lambda}(\beta_2 t)$. -/
theorem measureReal_partialSumProcess_two_eq31 {Ω : Type*} [MeasurableSpace Ω]
    {lam θ : ℝ} {α : ℕ → ℝ} {N : ℕ → ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : ∀ i : ℕ, IsDegenerateBellProcess lam (α i) θ (N i) P)
    {t : ℝ} (ht : 0 ≤ t) (hIndep : iIndepFun (fun i ω ↦ N i t ω) P) (k : ℕ) :
    P.real {ω | partialSumProcess N 2 t ω = k} =
      degenerateBellWeight lam (partialSumAlpha α 2 * t) θ k := by
  have hind01 : IndepFun (N 0 t) (N 1 t) P := hIndep.indepFun (by decide : (0 : ℕ) ≠ 1)
  obtain ⟨h1, h2⟩ := measureReal_add_eq30 (hN 0) (hN 1) ht hind01 k
  have hset : {ω | partialSumProcess N 2 t ω = k} = {ω | N 0 t ω + N 1 t ω = k} := by
    ext ω
    simp [partialSumProcess_def]
  have hβ : partialSumAlpha α 2 = α 0 + α 1 := by
    simp [partialSumAlpha_def]
  rw [hset, hβ, h1, h2]

/-- Equations (32)–(33) (`eq29`, `eq32`, `main.tex:497-509`): inductive convolution step from
$\widetilde{N}_{n,\lambda}(t)$ to $\widetilde{N}_{n,\lambda}(t) + N_{n+1,\lambda}(t)$. -/
theorem measureReal_partialSumProcess_add_eq32 {Ω : Type*} [MeasurableSpace Ω]
    {lam θ : ℝ} {α : ℕ → ℝ} {N : ℕ → ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : ∀ i : ℕ, IsDegenerateBellProcess lam (α i) θ (N i) P)
    {t : ℝ} (ht : 0 ≤ t) (hIndep : iIndepFun (fun i ω ↦ N i t ω) P)
    (n : ℕ)
    (hih : ∀ m : ℕ, P.real {ω | partialSumProcess N n t ω = m} =
      degenerateBellWeight lam (partialSumAlpha α n * t) θ m)
    (k : ℕ) :
    P.real {ω | partialSumProcess N n t ω + N n t ω = k} =
        ∑ i ∈ Finset.range (k + 1),
          P.real {ω | partialSumProcess N n t ω = i} * P.real {ω | N n t ω = k - i} ∧
      (∑ i ∈ Finset.range (k + 1),
          P.real {ω | partialSumProcess N n t ω = i} * P.real {ω | N n t ω = k - i}) =
        degenerateBellWeight lam ((partialSumAlpha α n + α n) * t) θ k := by
  have hP : IsProbabilityMeasure P := (hN 0).isCountingProcess.isProbabilityMeasure
  have hmeas_i : ∀ i : ℕ, Measurable (N i t) := fun i ↦ (hN i).isCountingProcess.measurable ht
  have hfun_eq : (∑ j ∈ Finset.range n, fun ω ↦ N j t ω) = partialSumProcess N n t := by
    ext ω
    simp [partialSumProcess_def]
  have hind_step : IndepFun (partialSumProcess N n t) (N n t) P := by
    rw [← hfun_eq]
    exact hIndep.indepFun_sum_range_succ hmeas_i n
  have hmeas_sum : Measurable (partialSumProcess N n t) :=
    (Finset.range n).measurable_sum fun i _ ↦ hmeas_i i
  have hconv := IndepFun.measureReal_add_eq_sum hind_step hmeas_sum (hmeas_i n) k
  refine ⟨hconv, ?_⟩
  have hsum : ∑ i ∈ Finset.range (k + 1),
        P.real {ω | partialSumProcess N n t ω = i} * P.real {ω | N n t ω = k - i} =
      ∑ i ∈ Finset.range (k + 1),
        degenerateBellWeight lam (partialSumAlpha α n * t) θ i *
          degenerateBellWeight lam (α n * t) θ (k - i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hih i, (hN n).measureReal_eq_of_nonneg ht (k - i)]
  rw [hsum, sum_range_degenerateBellWeight_mul, add_mul]

/-- Equation (34) (`eq33`, `main.tex:511-515`): inductive conclusion for
$\widetilde{N}_{n+1,\lambda}(t)$. -/
theorem measureReal_partialSumProcess_succ_eq33 {Ω : Type*} [MeasurableSpace Ω]
    {lam θ : ℝ} {α : ℕ → ℝ} {N : ℕ → ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : ∀ i : ℕ, IsDegenerateBellProcess lam (α i) θ (N i) P)
    {t : ℝ} (ht : 0 ≤ t) (hIndep : iIndepFun (fun i ω ↦ N i t ω) P)
    (n : ℕ)
    (hih : ∀ m : ℕ, P.real {ω | partialSumProcess N n t ω = m} =
      degenerateBellWeight lam (partialSumAlpha α n * t) θ m)
    (k : ℕ) :
    P.real {ω | partialSumProcess N (n + 1) t ω = k} =
      degenerateBellWeight lam (partialSumAlpha α (n + 1) * t) θ k := by
  obtain ⟨h1, h2⟩ := measureReal_partialSumProcess_add_eq32 hN ht hIndep n hih k
  simp only [partialSumProcess_succ, partialSumAlpha_succ]
  exact h1.trans h2

/-- Equation (32) (`eq29`, `main.tex:497-501`) proved for all $n \in \mathbb{N}$ by induction:
$P[\widetilde{N}_{n,\lambda}(t) = k] = e^{-\beta_n t (e_\lambda(\theta) - 1)} \frac{\theta^k}{k!}
\phi_{k,\lambda}(\beta_n t)$. -/
theorem measureReal_partialSumProcess_eq29 {Ω : Type*} [MeasurableSpace Ω]
    {lam θ : ℝ} {α : ℕ → ℝ} {N : ℕ → ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : ∀ i : ℕ, IsDegenerateBellProcess lam (α i) θ (N i) P)
    {t : ℝ} (ht : 0 ≤ t) (hIndep : iIndepFun (fun i ω ↦ N i t ω) P)
    (n k : ℕ) :
    P.real {ω | partialSumProcess N n t ω = k} =
      degenerateBellWeight lam (partialSumAlpha α n * t) θ k := by
  have hP : IsProbabilityMeasure P := (hN 0).isCountingProcess.isProbabilityMeasure
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      have huniv : {ω : Ω | partialSumProcess N 0 t ω = 0} = Set.univ := by
        ext ω
        simp
      rw [huniv, probReal_univ, partialSumAlpha_zero, zero_mul, degenerateBellWeight_zero,
        neg_zero, zero_mul, Real.exp_zero]
    | succ m =>
      have hemp : {ω : Ω | partialSumProcess N 0 t ω = m + 1} = ∅ := by
        ext ω
        simp
      rw [hemp, measureReal_empty, partialSumAlpha_zero, zero_mul, degenerateBellWeight_def,
        degenerateBellPoly_zero_succ, mul_zero]
  | succ n ih =>
    exact measureReal_partialSumProcess_succ_eq33 hN ht hIndep n ih k

/-- Fubini/transpose independence lemma for a 2D array of random variables: if the rows
$(X_{i,\cdot})_{i \in \iota}$ are mutually independent and each row $(X_{i,j})_{j \in \kappa}$
consists of mutually independent random variables, then the columns $(X_{\cdot,j})_{j \in \kappa}$
are mutually independent. -/
private lemma iIndepFun_swap_of_iIndepFun {Ω ι κ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {X : ι → κ → Ω → E}
    (mX : ∀ i j, Measurable (X i j))
    (h1 : iIndepFun (fun i ω j ↦ X i j ω) P)
    (h2 : ∀ i, iIndepFun (X i) P) :
    iIndepFun (fun j ω i ↦ X i j ω) P := by
  have := h1.isProbabilityMeasure
  have hprod : iIndepFun (fun (p : ι × κ) ω ↦ X p.1 p.2 ω) P := iIndepFun_uncurry' mX h1 h2
  have hcol : ∀ j : κ, iIndepFun (fun i ω ↦ X i j ω) P := fun j ↦
    hprod.precomp (g := fun i : ι ↦ (i, j)) (fun _ _ h ↦ (Prod.ext_iff.mp h).1)
  have hsig : iIndepFun (fun (p : (_ : κ) × ι) ω ↦ X p.2 p.1 ω) P :=
    hprod.precomp (g := fun p : (_ : κ) × ι ↦ (p.2, p.1))
      (fun ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ h ↦ by
        rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
        rfl)
  let 𝓧 : (_ : κ) → ι → Type _ := fun _ _ ↦ E
  have hcur : (MeasurableEquiv.piCurry 𝓧) ∘ (fun ω (p : (_ : κ) × ι) ↦ X p.2 p.1 ω) =
      fun ω j i ↦ X i j ω := by
    ext ω j i
    rfl
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop), ← hcur,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    (iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)).1 hsig,
    Measure.infinitePi_map_piCurry (fun j i ↦ P.map (X i j))]
  congrm Measure.infinitePi fun j ↦ ?_
  exact ((iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)).1 (hcol j)).symm

/-- Finite superpositions of mutually independent counting processes preserve independent
increments. -/
theorem hasIndepIncrements_partialSumProcess {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ → ℝ → Ω → ℕ} {P : Measure Ω}
    (hCount : ∀ i : ℕ, IsCountingProcess (N i) P)
    (hIndep : iIndepFun (fun i ω (t : ℝ≥0) ↦ N i (t : ℝ) ω) P)
    (hIncr : ∀ i : ℕ, HasIndepIncrements (fun t : ℝ≥0 ↦ fun ω ↦ (N i (t : ℝ) ω : ℤ)) P)
    (n : ℕ) :
    HasIndepIncrements
      (fun t : ℝ≥0 ↦ fun ω ↦ (partialSumProcess N n (t : ℝ) ω : ℤ)) P := by
  intro m t ht
  let X : ℕ → Fin m → Ω → ℤ := fun i j ω ↦
    (N i (t j.succ : ℝ) ω : ℤ) - (N i (t j.castSucc : ℝ) ω : ℤ)
  have mX : ∀ i j, Measurable (X i j) := fun i j ↦ by
    have hm1 := (hCount i).measurable (t j.succ).coe_nonneg
    have hm2 := (hCount i).measurable (t j.castSucc).coe_nonneg
    exact ((Measurable.of_discrete (f := Nat.cast)).comp hm1).sub
      ((Measurable.of_discrete (f := Nat.cast)).comp hm2)
  have h1 : iIndepFun (fun i ω j ↦ X i j ω) P := by
    let gIncr : (ℝ≥0 → ℕ) → (Fin m → ℤ) :=
      fun f j ↦ (f (t j.succ) : ℤ) - (f (t j.castSucc) : ℤ)
    have hgIncr : Measurable gIncr := by
      rw [measurable_pi_iff]
      intro j
      exact ((Measurable.of_discrete (f := Nat.cast)).comp (measurable_pi_apply (t j.succ))).sub
        ((Measurable.of_discrete (f := Nat.cast)).comp (measurable_pi_apply (t j.castSucc)))
    exact hIndep.comp (fun _ ↦ gIncr) (fun _ ↦ hgIncr)
  have h2 : ∀ i, iIndepFun (X i) P := fun i ↦ hIncr i m t ht
  have hswap := iIndepFun_swap_of_iIndepFun mX h1 h2
  let ψ : (ℕ → ℤ) → ℤ := fun g ↦ ∑ i ∈ Finset.range n, g i
  have hψ : Measurable ψ :=
    (Finset.range n).measurable_sum fun i _ ↦ measurable_pi_apply i
  have hsum := hswap.comp (fun _ ↦ ψ) (fun _ ↦ hψ)
  refine hsum.congr fun j ↦ Eventually.of_forall fun ω ↦ ?_
  change ∑ i ∈ Finset.range n,
      ((N i (t j.succ : ℝ) ω : ℤ) - (N i (t j.castSucc : ℝ) ω : ℤ)) =
    (partialSumProcess N n (t j.succ : ℝ) ω : ℤ) -
      (partialSumProcess N n (t j.castSucc : ℝ) ω : ℤ)
  simp [partialSumProcess_def, Finset.sum_sub_distrib]

/-- Theorem 7 (`main.tex:519-523`): let $\{N_{i,\lambda}(t) \mid t \ge 0\}_{i \in \mathbb{N}}$ be a
mutually independent family of degenerate Bell processes with parameters
$(\alpha_i, \theta)_{i \in \mathbb{N}}$, and let
$\widetilde{N}_{n,\lambda}(t) = \sum_{i < n} N_{i,\lambda}(t)$ and
$\beta_n = \sum_{i < n} \alpha_i$. Then for every $n \in \mathbb{N}$,
$\{\widetilde{N}_{n,\lambda}(t) \mid t \ge 0\}$ is a degenerate Bell process with parameters
$(\beta_n, \theta)$. -/
theorem isDegenerateBellProcess_partialSumProcess {Ω : Type*} [MeasurableSpace Ω]
    {lam θ : ℝ} {α : ℕ → ℝ} {N : ℕ → ℝ → Ω → ℕ} {P : Measure Ω}
    (hN : ∀ i : ℕ, IsDegenerateBellProcess lam (α i) θ (N i) P)
    (hIndep : iIndepFun (fun i ω (t : ℝ≥0) ↦ N i (t : ℝ) ω) P)
    (n : ℕ) :
    IsDegenerateBellProcess lam (partialSumAlpha α n) θ (partialSumProcess N n) P where
  isCountingProcess := {
    isProbabilityMeasure := (hN 0).isCountingProcess.isProbabilityMeasure
    measurable := fun _ ht ↦
      (Finset.range n).measurable_sum fun i _ ↦ (hN i).isCountingProcess.measurable ht
    monotoneOn := fun ω u hu v hv huv ↦ by
      simp only [partialSumProcess_def]
      exact Finset.sum_le_sum fun i _ ↦ (hN i).isCountingProcess.monotoneOn ω hu hv huv
  }
  abs_mul_lt_one := (hN 0).abs_mul_lt_one
  weight_nonneg t ht k := by
    rw [partialSumAlpha_def, Finset.sum_mul]
    exact degenerateBellWeight_sum_nonneg (Finset.range n)
      (fun i _ ↦ (hN i).weight_nonneg t ht) k
  zero_eq ω := by
    simp [partialSumProcess_def, fun i ↦ (hN i).zero_eq ω]
  hasStationaryIncrements := by
    rw [hasStationaryIncrements_def]
    intro t s ht hs
    have hP : IsProbabilityMeasure P := (hN 0).isCountingProcess.isProbabilityMeasure
    let t₀ : ℝ≥0 := ⟨t, ht⟩
    let s₀ : ℝ≥0 := ⟨s, hs⟩
    let ts₀ : ℝ≥0 := ⟨t + s, add_nonneg ht hs⟩
    have hIndep_incr : iIndepFun (fun i ω ↦ N i (t + s) ω - N i t ω) P := by
      let gSub : (ℝ≥0 → ℕ) → ℕ := fun f ↦ f ts₀ - f t₀
      have hgSub : Measurable gSub :=
        (measurable_pi_apply ts₀).sub (measurable_pi_apply t₀)
      exact hIndep.comp (fun _ ↦ gSub) (fun _ ↦ hgSub)
    have hIndep_s : iIndepFun (fun i ω ↦ N i s ω) P :=
      hIndep.comp (fun _ f ↦ f s₀) (fun _ ↦ measurable_pi_apply s₀)
    have hlaw_i_incr : ∀ i ∈ Finset.range n,
        HasDegenerateBellLaw lam (α i * s) θ (fun ω ↦ N i (t + s) ω - N i t ω) P := by
      intro i _
      have hstat_i := (hN i).hasStationaryIncrements
      rw [hasStationaryIncrements_def] at hstat_i
      have hid := hstat_i ht hs
      have hlaw_s := (hN i).hasDegenerateBellLaw hs
      exact ⟨hP, ⟨hid.aemeasurable_fst, hid.map_eq.trans hlaw_s.hasLaw.map_eq⟩,
        hlaw_s.abs_mul_lt_one, hlaw_s.weight_nonneg⟩
    have hlaw_sum_incr := HasDegenerateBellLaw.sum (hN 0).abs_mul_lt_one (Finset.range n)
      hIndep_incr hlaw_i_incr
    have hlaw_sum_s := HasDegenerateBellLaw.sum (hN 0).abs_mul_lt_one (Finset.range n)
      hIndep_s (fun i _ ↦ (hN i).hasDegenerateBellLaw hs)
    have hsub_eq : (fun ω ↦ partialSumProcess N n (t + s) ω - partialSumProcess N n t ω) =
        ∑ i ∈ Finset.range n, (fun ω ↦ N i (t + s) ω - N i t ω) := by
      ext ω
      rw [Finset.sum_apply, partialSumProcess_def, partialSumProcess_def]
      refine Nat.sub_eq_of_eq_add ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (Nat.sub_add_cancel
        ((hN i).isCountingProcess.le_of_le ht (le_add_of_nonneg_right hs) ω)).symm
    have hs_eq : partialSumProcess N n s = ∑ i ∈ Finset.range n, N i s := by
      ext ω
      simp [partialSumProcess_def]
    rw [hsub_eq, hs_eq]
    exact ⟨hlaw_sum_incr.hasLaw.aemeasurable, hlaw_sum_s.hasLaw.aemeasurable,
      hlaw_sum_incr.hasLaw.map_eq.trans hlaw_sum_s.hasLaw.map_eq.symm⟩
  hasIndepIncrements :=
    hasIndepIncrements_partialSumProcess (fun i ↦ (hN i).isCountingProcess)
      hIndep (fun i ↦ (hN i).hasIndepIncrements) n
  measureReal_eq t ht k := by
    let t₀ : ℝ≥0 := ⟨t, ht.le⟩
    have hIndep_t : iIndepFun (fun i ω ↦ N i t ω) P :=
      hIndep.comp (fun _ f ↦ f t₀) (fun _ ↦ measurable_pi_apply t₀)
    exact measureReal_partialSumProcess_eq29 hN ht.le hIndep_t n k

/-! ### Remark 8: Non-closure of Bell distributions and processes for $\theta_1 \ne \theta_2$ -/

/-- Explicit degree-2 formula for the degenerate Bell polynomial:
$\phi_{2,\lambda}(x) = (1 - \lambda)x + x^2$. -/
theorem degenerateBellPoly_two (lam x : ℝ) :
    degenerateBellPoly lam x 2 = (1 - lam) * x + x ^ 2 := by
  have h21 : degenerateStirlingSecond lam 2 1 = 1 - lam := by
    simpa [degenerateDescFactorial_def, Finset.prod_range_succ] using
      degenerateStirlingSecond_succ_one lam 1
  rw [degenerateBellPoly_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    degenerateStirlingSecond_succ_zero, zero_mul, h21, pow_one,
    degenerateStirlingSecond_self, one_mul]

/-- Explicit degree-3 formula for the degenerate Bell polynomial:
$\phi_{3,\lambda}(x) = (1 - \lambda)(1 - 2\lambda)x + 3(1 - \lambda)x^2 + x^3$. -/
theorem degenerateBellPoly_three (lam x : ℝ) :
    degenerateBellPoly lam x 3 =
      (1 - lam) * (1 - 2 * lam) * x + 3 * (1 - lam) * x ^ 2 + x ^ 3 := by
  have h21 : degenerateStirlingSecond lam 2 1 = 1 - lam := by
    simpa [degenerateDescFactorial_def, Finset.prod_range_succ] using
      degenerateStirlingSecond_succ_one lam 1
  have h31 : degenerateStirlingSecond lam 3 1 = (1 - lam) * (1 - 2 * lam) := by
    have h := degenerateStirlingSecond_succ_one lam 2
    rw [h, degenerateDescFactorial_def]
    simp [Finset.prod_range_succ]
  have h32 : degenerateStirlingSecond lam 3 2 = 3 * (1 - lam) := by
    have h := degenerateStirlingSecond_succ_succ lam 2 1
    rw [h, h21, degenerateStirlingSecond_self]
    norm_num
    ring
  rw [degenerateBellPoly_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    degenerateStirlingSecond_succ_zero, zero_mul, h31, pow_one, h32,
    degenerateStirlingSecond_self, one_mul]

private def bellCumulantInvariant (lam : ℝ) (w : ℕ → ℝ) : ℝ :=
  (1 - lam) * w 1 * (6 * w 0 ^ 2 * w 3 - 6 * w 0 * w 1 * w 2 + 2 * w 1 ^ 3) -
    (1 - 2 * lam) * (2 * w 0 * w 2 - w 1 ^ 2) ^ 2

private lemma bellCumulantInvariant_degenerateBellWeight (lam α θ : ℝ) :
    bellCumulantInvariant lam (degenerateBellWeight lam α θ) = 0 := by
  dsimp only [bellCumulantInvariant]
  rw [degenerateBellWeight_zero, degenerateBellWeight_one,
    degenerateBellWeight_def lam α θ 2, degenerateBellWeight_def lam α θ 3,
    degenerateBellPoly_two, degenerateBellPoly_three]
  norm_num [Nat.factorial]
  ring

private lemma bellCumulantInvariant_conv (lam α₁ θ₁ α₂ θ₂ : ℝ)
    {u : ℕ → ℝ}
    (hu : ∀ k : ℕ, u k = ∑ i ∈ Finset.range (k + 1),
      degenerateBellWeight lam α₁ θ₁ i * degenerateBellWeight lam α₂ θ₂ (k - i)) :
    bellCumulantInvariant lam u =
      (degenerateBellWeight lam α₁ θ₁ 0) ^ 4 * (degenerateBellWeight lam α₂ θ₂ 0) ^ 4 *
        (1 - lam) ^ 2 * (1 - 2 * lam) * α₁ * α₂ * θ₁ * θ₂ * (θ₁ - θ₂) ^ 2 := by
  have hu0 := hu 0
  have hu1 := hu 1
  have hu2 := hu 2
  have hu3 := hu 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hu0 hu1 hu2 hu3
  dsimp only [bellCumulantInvariant]
  rw [hu0, hu1, hu2, hu3,
    degenerateBellWeight_one lam α₁ θ₁, degenerateBellWeight_one lam α₂ θ₂,
    degenerateBellWeight_def lam α₁ θ₁ 2, degenerateBellWeight_def lam α₂ θ₂ 2,
    degenerateBellWeight_def lam α₁ θ₁ 3, degenerateBellWeight_def lam α₂ θ₂ 3,
    degenerateBellPoly_two, degenerateBellPoly_two,
    degenerateBellPoly_three, degenerateBellPoly_three,
    ← degenerateBellWeight_zero lam α₁ θ₁, ← degenerateBellWeight_zero lam α₂ θ₂]
  norm_num [Nat.factorial]
  ring

/-- Remark 8 (`main.tex:525-527`) at the level of random variables: if
$X_1 \sim DB_\lambda(\alpha_1, \theta_1)$ and $X_2 \sim DB_\lambda(\alpha_2, \theta_2)$ are
independent with $\alpha_1 \ne 0$, $\alpha_2 \ne 0$, $\theta_1 \ne 0$, $\theta_2 \ne 0$,
$\theta_1 \ne \theta_2$, and $\lambda \notin \{1/2, 1\}$ (including the classical Bell-Touchard
case $\lambda = 0$ and all $\lambda = 1 / m$ for $m \ge 3$), then $X_1 + X_2$ does not follow
$DB_\lambda(\alpha, \theta)$ for any parameters $(\alpha, \theta) \in \mathbb{R}^2$. -/
theorem not_hasDegenerateBellLaw_add_of_theta_ne {Ω : Type*} [MeasurableSpace Ω]
    {lam α₁ θ₁ α₂ θ₂ α θ : ℝ} {X₁ X₂ : Ω → ℕ} {P : Measure Ω}
    (hlam1 : lam ≠ 1) (hlam2 : lam ≠ 1 / 2)
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (hθ₁ : θ₁ ≠ 0) (hθ₂ : θ₂ ≠ 0) (hθ_ne : θ₁ ≠ θ₂)
    (hX₁_meas : Measurable X₁) (hX₂_meas : Measurable X₂)
    (hIndep : IndepFun X₁ X₂ P)
    (hX₁ : HasDegenerateBellLaw lam α₁ θ₁ X₁ P)
    (hX₂ : HasDegenerateBellLaw lam α₂ θ₂ X₂ P) :
    ¬ HasDegenerateBellLaw lam α θ (X₁ + X₂) P := by
  have hP : IsProbabilityMeasure P := hX₁.isProbabilityMeasure
  intro hsum
  let u : ℕ → ℝ := fun k ↦ P.real {ω | (X₁ + X₂) ω = k}
  have hu_eq : u = degenerateBellWeight lam α θ := by
    ext k
    exact hsum.measureReal_eq k
  have hu_conv : ∀ k : ℕ, u k = ∑ i ∈ Finset.range (k + 1),
      degenerateBellWeight lam α₁ θ₁ i * degenerateBellWeight lam α₂ θ₂ (k - i) := by
    intro k
    dsimp only [u, Pi.add_apply]
    rw [IndepFun.measureReal_add_eq_sum hIndep hX₁_meas hX₂_meas k]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hX₁.measureReal_eq i, hX₂.measureReal_eq (k - i)]
  have hinv0 : bellCumulantInvariant lam u = 0 := by
    rw [hu_eq, bellCumulantInvariant_degenerateBellWeight]
  have hinv_ne : bellCumulantInvariant lam u ≠ 0 := by
    rw [bellCumulantInvariant_conv lam α₁ θ₁ α₂ θ₂ hu_conv]
    have hw1 : degenerateBellWeight lam α₁ θ₁ 0 ≠ 0 := by
      rw [degenerateBellWeight_zero]
      exact (Real.exp_pos _).ne'
    have hw2 : degenerateBellWeight lam α₂ θ₂ 0 ≠ 0 := by
      rw [degenerateBellWeight_zero]
      exact (Real.exp_pos _).ne'
    have h1 : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam1.symm
    have h2 : 1 - 2 * lam ≠ 0 := by
      intro h
      apply hlam2
      linarith
    have hdiff : θ₁ - θ₂ ≠ 0 := sub_ne_zero.mpr hθ_ne
    positivity
  exact hinv_ne hinv0

/-- Remark 8 (`main.tex:525-527`) for counting processes: if $N_1$ and $N_2$ are two independent
(degenerate) Bell processes with parameters $(\alpha_1, \theta_1)$ and $(\alpha_2, \theta_2)$ where
$\alpha_1, \alpha_2 > 0$, $\theta_1, \theta_2 > 0$, $\theta_1 \ne \theta_2$, and
$\lambda \notin \{1/2, 1\}$, then $t \mapsto N_1(t) + N_2(t)$ is not a (degenerate) Bell process
for any parameters $(\alpha, \theta) \in \mathbb{R}^2$. -/
theorem not_isDegenerateBellProcess_add_of_theta_ne {Ω : Type*} [MeasurableSpace Ω]
    {lam α₁ θ₁ α₂ θ₂ α θ : ℝ} {N₁ N₂ : ℝ → Ω → ℕ} {P : Measure Ω}
    (hlam1 : lam ≠ 1) (hlam2 : lam ≠ 1 / 2)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hθ_ne : θ₁ ≠ θ₂)
    (hN₁ : IsDegenerateBellProcess lam α₁ θ₁ N₁ P)
    (hN₂ : IsDegenerateBellProcess lam α₂ θ₂ N₂ P)
    (hIndep : IndepFun (N₁ 1) (N₂ 1) P) :
    ¬ IsDegenerateBellProcess lam α θ (fun t ω ↦ N₁ t ω + N₂ t ω) P := by
  intro hsum
  have h1 : (0 : ℝ) ≤ 1 := zero_le_one
  have hlaw := hsum.hasDegenerateBellLaw h1
  rw [mul_one] at hlaw
  have hlaw₁ := hN₁.hasDegenerateBellLaw h1
  rw [mul_one] at hlaw₁
  have hlaw₂ := hN₂.hasDegenerateBellLaw h1
  rw [mul_one] at hlaw₂
  exact not_hasDegenerateBellLaw_add_of_theta_ne hlam1 hlam2 hα₁.ne' hα₂.ne'
    hθ₁.ne' hθ₂.ne' hθ_ne
    (hN₁.isCountingProcess.measurable h1) (hN₂.isCountingProcess.measurable h1)
    hIndep hlaw₁ hlaw₂ hlaw

/-! ### Non-vacuity witnesses for distributions and processes -/

/-- Joint non-vacuity witness for the degenerate Bell distribution at the non-Poisson parameter
$\lambda = 1/2 \in (0, 1]$, $\alpha_1 = 1, \alpha_2 = 2, \theta = 1$: constructs a concrete
probability space $(\mathbb{N} \times \mathbb{N}, P)$ supporting two independent random variables
$X_1 \sim DB_{1/2}(1, 1)$ and $X_2 \sim DB_{1/2}(2, 1)$ whose sum satisfies
$X_1 + X_2 \sim DB_{1/2}(3, 1)$ (Theorem 2). -/
theorem exists_hasDegenerateBellLaw_half_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X₁ X₂ : Ω → ℕ),
      (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 ∧
      IndepFun X₁ X₂ P ∧
      HasDegenerateBellLaw (1 / 2) 1 1 X₁ P ∧
      HasDegenerateBellLaw (1 / 2) 2 1 X₂ P ∧
      HasDegenerateBellLaw (1 / 2) 3 1 (X₁ + X₂) P := by
  let μ₁ : Measure ℕ := degenerateBellMeasure (1 / 2) 1 1
  let μ₂ : Measure ℕ := degenerateBellMeasure (1 / 2) 2 1
  have hlaw₁ : HasDegenerateBellLaw (1 / (2 : ℕ)) 1 1 id μ₁ :=
    hasDegenerateBellLaw_inv_nat_id (by decide : 0 < 2) zero_le_one zero_le_one (by norm_num)
  have hlaw₂ : HasDegenerateBellLaw (1 / (2 : ℕ)) 2 1 id μ₂ :=
    hasDegenerateBellLaw_inv_nat_id (by decide : 0 < 2) (by norm_num) zero_le_one (by norm_num)
  simp only [Nat.cast_ofNat] at hlaw₁ hlaw₂
  have : IsProbabilityMeasure μ₁ := hlaw₁.isProbabilityMeasure_law
  have : IsProbabilityMeasure μ₂ := hlaw₂.isProbabilityMeasure_law
  let P : Measure (ℕ × ℕ) := μ₁.prod μ₂
  have hind : IndepFun Prod.fst Prod.snd P :=
    indepFun_prod measurable_id measurable_id
  have hX₁ : HasDegenerateBellLaw (1 / 2) 1 1 Prod.fst P :=
    ⟨inferInstance, measurePreserving_fst.hasLaw, hlaw₁.abs_mul_lt_one, hlaw₁.weight_nonneg⟩
  have hX₂ : HasDegenerateBellLaw (1 / 2) 2 1 Prod.snd P :=
    ⟨inferInstance, measurePreserving_snd.hasLaw, hlaw₂.abs_mul_lt_one, hlaw₂.weight_nonneg⟩
  have hsum : HasDegenerateBellLaw (1 / 2) 3 1 (Prod.fst + Prod.snd) P := by
    have h12 : (1 : ℝ) + 2 = 3 := by norm_num
    rw [← h12]
    exact hX₁.add hind hX₂
  exact ⟨ℕ × ℕ, inferInstance, P, Prod.fst, Prod.snd,
    ⟨by norm_num, by norm_num⟩, hind, hX₁, hX₂, hsum⟩

/-- Joint non-vacuity witness for the degenerate Bell counting process definitions
(`IsInfinitesimalDegenerateBellProcess` and `IsDegenerateBellProcess`) and `IsPoissonProcess` on the
canonical exponential product probability space `(ℕ → ℝ, stdExpSpace)`. -/
theorem exists_isDegenerateBellProcess_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : ℝ → Ω → ℕ),
      IsPoissonProcess (1 / 2) N P ∧
      IsInfinitesimalDegenerateBellProcess 1 1 (1 / 2) N P ∧
      IsDegenerateBellProcess 1 1 (1 / 2) N P := by
  let N : ℝ → (ℕ → ℝ) → ℕ := fun t ω ↦
    stdPoissonProcess (Real.toNNReal ((1 / 2 : ℝ) * t)) ω
  have hCount : IsCountingProcess N stdExpSpace := {
    isProbabilityMeasure := isProbabilityMeasure_stdExpSpace
    measurable := fun t _ ↦ measurable_stdPoissonProcess (Real.toNNReal ((1 / 2 : ℝ) * t))
    monotoneOn := fun ω u _ v _ huv ↦
      monotone_stdPoissonProcess ω (Real.toNNReal_mono (by linarith))
  }
  have h0 : ∀ ω : ℕ → ℝ, N 0 ω = 0 := fun ω ↦ by
    simp [N, stdPoissonProcess_zero]
  have hIncr : HasIndepIncrements
      (fun t : ℝ≥0 ↦ fun ω ↦ (N (t : ℝ) ω : ℤ)) stdExpSpace := by
    intro m t ht
    have hnat := hasIndepIncrements_stdPoissonProcess m
      (fun j ↦ Real.toNNReal ((1 / 2 : ℝ) * (t j : ℝ)))
      (fun i j hij ↦ Real.toNNReal_mono (mul_le_mul_of_nonneg_left (ht hij) (by norm_num)))
    have hcast := hnat.comp (fun _ (k : ℕ) ↦ (k : ℤ))
      (fun _ ↦ Measurable.of_discrete)
    refine hcast.congr fun j ↦ Eventually.of_forall fun ω ↦ ?_
    change ((N (t j.succ : ℝ) ω - N (t j.castSucc : ℝ) ω : ℕ) : ℤ) =
      (N (t j.succ : ℝ) ω : ℤ) - (N (t j.castSucc : ℝ) ω : ℤ)
    have hle : N (t j.castSucc : ℝ) ω ≤ N (t j.succ : ℝ) ω :=
      monotone_stdPoissonProcess ω
        (Real.toNNReal_mono
          (mul_le_mul_of_nonneg_left (ht (Fin.castSucc_le_succ j)) (by norm_num)))
    exact Nat.cast_sub hle
  have hLaw_sub : ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t →
      HasLaw (fun ω ↦ N (t + s) ω - N s ω)
        (poissonMeasure (Real.toNNReal ((1 / 2 : ℝ) * t))) stdExpSpace := by
    intro s t hs ht
    have hle : Real.toNNReal ((1 / 2 : ℝ) * s) ≤ Real.toNNReal ((1 / 2 : ℝ) * (t + s)) :=
      Real.toNNReal_mono (by linarith)
    have hsub := hasLaw_sub_stdPoissonProcess hle
    have hdiff : Real.toNNReal ((1 / 2 : ℝ) * (t + s)) - Real.toNNReal ((1 / 2 : ℝ) * s) =
        Real.toNNReal ((1 / 2 : ℝ) * t) := by
      ext
      rw [NNReal.coe_sub hle, Real.coe_toNNReal _ (by linarith),
        Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ (by linarith)]
      ring
    rwa [hdiff] at hsub
  have hPois : IsPoissonProcess (1 / 2) N stdExpSpace := {
    isCountingProcess := hCount
    rate_pos := by norm_num
    zero_eq := h0
    hasIndepIncrements := hIncr
    hasLaw_increment := hLaw_sub
  }
  have hStat : HasStationaryIncrements N stdExpSpace := by
    rw [hasStationaryIncrements_def]
    intro t s ht hs
    have h1 := hLaw_sub ht hs
    rw [add_comm s t] at h1
    have h2 := hLaw_sub le_rfl hs
    simp only [add_zero, h0, tsub_zero] at h2
    exact ⟨h1.aemeasurable, h2.aemeasurable, h1.map_eq.trans h2.map_eq.symm⟩
  have hDB : IsDegenerateBellProcess 1 1 (1 / 2) N stdExpSpace := {
    isCountingProcess := hCount
    abs_mul_lt_one := by norm_num
    weight_nonneg := fun t ht k ↦ by
      simpa using degenerateBellWeight_inv_nat_nonneg 1 (by linarith : 0 ≤ 1 * t)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) k
    zero_eq := h0
    hasStationaryIncrements := hStat
    hasIndepIncrements := hIncr
    measureReal_eq := fun t ht k ↦ by
      have hinc := hPois.measureReal_increment_eq le_rfl ht.le k
      simp only [add_zero, h0, tsub_zero] at hinc
      rw [hinc, degenerateBellWeight_one_left, one_mul, mul_comm t (1 / 2 : ℝ)]
  }
  have hInf : IsInfinitesimalDegenerateBellProcess 1 1 (1 / 2) N stdExpSpace :=
    hDB.toIsInfinitesimalDegenerateBellProcess zero_lt_one (by norm_num)
  exact ⟨ℕ → ℝ, inferInstance, stdExpSpace, N, hPois, hInf, hDB⟩

/-- Joint non-vacuity witness for a non-Poisson degenerate Bell counting process at parameter
$\lambda = 1/2 \in (0, 1)$, $\alpha = 1$, $\theta = 1$: realized on `(Fin 2 → ℕ → ℝ)` with
independent exponential product measure as $N(t) = P_1(t) + 2 P_2(t / 4)$, where $P_1$ and $P_2$
are independent standard Poisson processes. -/
theorem exists_isDegenerateBellProcess_half_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : ℝ → Ω → ℕ),
      (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsInfinitesimalDegenerateBellProcess (1 / 2) 1 1 N P ∧
      IsDegenerateBellProcess (1 / 2) 1 1 N P := by
  have : IsProbabilityMeasure stdExpSpace := isProbabilityMeasure_stdExpSpace
  let P : Measure (Fin 2 → ℕ → ℝ) := Measure.pi fun _ : Fin 2 ↦ stdExpSpace
  let N : ℝ → (Fin 2 → ℕ → ℝ) → ℕ := fun t ω ↦
    stdPoissonProcess (Real.toNNReal t) (ω 0) +
      2 * stdPoissonProcess (Real.toNNReal ((1 / 4 : ℝ) * t)) (ω 1)
  have hcoord : iIndepFun (fun (i : Fin 2) (ω : Fin 2 → ℕ → ℝ) ↦ ω i) P :=
    iIndepFun_pi (X := fun (_ : Fin 2) (x : ℕ → ℝ) ↦ x) fun _ ↦ aemeasurable_id
  have hmp0 : MeasurePreserving (fun ω : Fin 2 → ℕ → ℝ ↦ ω 0) P stdExpSpace :=
    measurePreserving_eval (fun _ : Fin 2 ↦ stdExpSpace) 0
  have hmp1 : MeasurePreserving (fun ω : Fin 2 → ℕ → ℝ ↦ ω 1) P stdExpSpace :=
    measurePreserving_eval (fun _ : Fin 2 ↦ stdExpSpace) 1
  have hCount : IsCountingProcess N P := {
    isProbabilityMeasure := inferInstance
    measurable := fun t _ ↦
      ((measurable_stdPoissonProcess (Real.toNNReal t)).comp (measurable_pi_apply 0)).add
        (measurable_const.mul
          ((measurable_stdPoissonProcess (Real.toNNReal ((1 / 4 : ℝ) * t))).comp
            (measurable_pi_apply 1)))
    monotoneOn := fun ω u _ v _ huv ↦
      Nat.add_le_add
        (monotone_stdPoissonProcess (ω 0) (Real.toNNReal_mono huv))
        (Nat.mul_le_mul_left 2
          (monotone_stdPoissonProcess (ω 1) (Real.toNNReal_mono (by linarith))))
  }
  have h0 : ∀ ω : Fin 2 → ℕ → ℝ, N 0 ω = 0 := fun ω ↦ by
    simp [N, stdPoissonProcess_zero]
  have hIncr : HasIndepIncrements
      (fun t : ℝ≥0 ↦ fun ω ↦ (N (t : ℝ) ω : ℤ)) P := by
    intro m t ht
    let Y₀ : Fin m → (ℕ → ℝ) → ℤ := fun j x ↦
      (stdPoissonProcess (t j.succ) x : ℤ) - (stdPoissonProcess (t j.castSucc) x : ℤ)
    let Y₁ : Fin m → (ℕ → ℝ) → ℤ := fun j x ↦
      2 * ((stdPoissonProcess (Real.toNNReal ((1 / 4 : ℝ) * (t j.succ : ℝ))) x : ℤ) -
        (stdPoissonProcess (Real.toNNReal ((1 / 4 : ℝ) * (t j.castSucc : ℝ))) x : ℤ))
    have hY₀_meas : ∀ j : Fin m, Measurable (Y₀ j) := fun j ↦
      ((Measurable.of_discrete (f := Nat.cast)).comp (measurable_stdPoissonProcess _)).sub
        ((Measurable.of_discrete (f := Nat.cast)).comp (measurable_stdPoissonProcess _))
    have hY₁_meas : ∀ j : Fin m, Measurable (Y₁ j) := fun j ↦
      measurable_const.mul
        (((Measurable.of_discrete (f := Nat.cast)).comp (measurable_stdPoissonProcess _)).sub
          ((Measurable.of_discrete (f := Nat.cast)).comp (measurable_stdPoissonProcess _)))
    have hY₀_ind : iIndepFun Y₀ stdExpSpace := by
      have hnat := hasIndepIncrements_stdPoissonProcess m t ht
      refine (hnat.comp (fun _ (k : ℕ) ↦ (k : ℤ)) (fun _ ↦ Measurable.of_discrete)).congr fun j ↦
        Eventually.of_forall fun x ↦ ?_
      exact Nat.cast_sub (monotone_stdPoissonProcess x (ht (Fin.castSucc_le_succ j)))
    have hY₁_ind : iIndepFun Y₁ stdExpSpace := by
      have hnat := hasIndepIncrements_stdPoissonProcess m
        (fun j ↦ Real.toNNReal ((1 / 4 : ℝ) * (t j : ℝ)))
        (fun i j hij ↦ Real.toNNReal_mono (mul_le_mul_of_nonneg_left (ht hij) (by norm_num)))
      refine (hnat.comp (fun _ (k : ℕ) ↦ (2 : ℤ) * (k : ℤ))
        (fun _ ↦ Measurable.of_discrete)).congr fun j ↦ Eventually.of_forall fun x ↦ ?_
      have hle : stdPoissonProcess (Real.toNNReal ((1 / 4 : ℝ) * (t j.castSucc : ℝ))) x ≤
          stdPoissonProcess (Real.toNNReal ((1 / 4 : ℝ) * (t j.succ : ℝ))) x :=
        monotone_stdPoissonProcess x
          (Real.toNNReal_mono (mul_le_mul_of_nonneg_left (ht (Fin.castSucc_le_succ j))
            (by norm_num)))
      change (2 : ℤ) *
          ((stdPoissonProcess (Real.toNNReal ((1 / 4 : ℝ) * (t j.succ : ℝ))) x -
            stdPoissonProcess (Real.toNNReal ((1 / 4 : ℝ) * (t j.castSucc : ℝ))) x : ℕ) : ℤ) =
        Y₁ j x
      rw [Nat.cast_sub hle]
    let X : Fin 2 → Fin m → (Fin 2 → ℕ → ℝ) → ℤ := fun i j ω ↦
      Fin.cases (Y₀ j (ω 0)) (fun _ ↦ Y₁ j (ω 1)) i
    have mX : ∀ i j, Measurable (X i j) := fun i j ↦ by
      fin_cases i
      · exact (hY₀_meas j).comp (measurable_pi_apply 0)
      · exact (hY₁_meas j).comp (measurable_pi_apply 1)
    have h1 : iIndepFun (fun i ω j ↦ X i j ω) P := by
      let g : Fin 2 → (ℕ → ℝ) → (Fin m → ℤ) := fun i x j ↦ Fin.cases (Y₀ j x) (fun _ ↦ Y₁ j x) i
      have hg : ∀ i : Fin 2, Measurable (g i) := fun i ↦ by
        rw [measurable_pi_iff]
        intro j
        fin_cases i
        · exact hY₀_meas j
        · exact hY₁_meas j
      have hcomp := hcoord.comp g hg
      refine hcomp.congr fun i ↦ Eventually.of_forall fun ω ↦ ?_
      ext j
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    have h2 : ∀ i : Fin 2, iIndepFun (X i) P := by
      intro i
      match i with
      | ⟨0, _⟩ =>
        change iIndepFun (fun j ↦ Y₀ j ∘ fun ω ↦ ω 0) P
        rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun j ↦ (hY₀_meas j).comp hmp0.measurable)]
        have hcomp : (fun ω j ↦ (Y₀ j ∘ fun ω ↦ ω 0) ω) =
            (fun x j ↦ Y₀ j x) ∘ (fun ω : Fin 2 → ℕ → ℝ ↦ ω 0) := rfl
        rw [hcomp, ← Measure.map_map (by fun_prop) hmp0.measurable, hmp0.map_eq,
          (iIndepFun_iff_map_fun_eq_infinitePi_map hY₀_meas).1 hY₀_ind]
        congrm Measure.infinitePi fun j ↦ ?_
        rw [← Measure.map_map (hY₀_meas j) hmp0.measurable, hmp0.map_eq]
      | ⟨1, _⟩ =>
        change iIndepFun (fun j ↦ Y₁ j ∘ fun ω ↦ ω 1) P
        rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun j ↦ (hY₁_meas j).comp hmp1.measurable)]
        have hcomp : (fun ω j ↦ (Y₁ j ∘ fun ω ↦ ω 1) ω) =
            (fun x j ↦ Y₁ j x) ∘ (fun ω : Fin 2 → ℕ → ℝ ↦ ω 1) := rfl
        rw [hcomp, ← Measure.map_map (by fun_prop) hmp1.measurable, hmp1.map_eq,
          (iIndepFun_iff_map_fun_eq_infinitePi_map hY₁_meas).1 hY₁_ind]
        congrm Measure.infinitePi fun j ↦ ?_
        rw [← Measure.map_map (hY₁_meas j) hmp1.measurable, hmp1.map_eq]
    have hswap := iIndepFun_swap_of_iIndepFun mX h1 h2
    let ψ : (Fin 2 → ℤ) → ℤ := fun f ↦ f 0 + f 1
    have hψ : Measurable ψ := (measurable_pi_apply 0).add (measurable_pi_apply 1)
    refine (hswap.comp (fun _ ↦ ψ) (fun _ ↦ hψ)).congr fun j ↦ Eventually.of_forall fun ω ↦ ?_
    change Y₀ j (ω 0) + Y₁ j (ω 1) = (N (t j.succ : ℝ) ω : ℤ) - (N (t j.castSucc : ℝ) ω : ℤ)
    simp only [Y₀, Y₁, N, Real.toNNReal_coe, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hLaw_sub : ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s →
      HasLaw (fun ω ↦ N (t + s) ω - N t ω) (degenerateBellMeasure (1 / 2) (1 * s) 1) P := by
    intro t s ht hs
    let A : (Fin 2 → ℕ → ℝ) → ℕ := fun ω ↦
      stdPoissonProcess (Real.toNNReal (t + s)) (ω 0) - stdPoissonProcess (Real.toNNReal t) (ω 0)
    let B : (Fin 2 → ℕ → ℝ) → ℕ := fun ω ↦
      stdPoissonProcess (Real.toNNReal ((1 / 4 : ℝ) * (t + s))) (ω 1) -
        stdPoissonProcess (Real.toNNReal ((1 / 4 : ℝ) * t)) (ω 1)
    have hA_meas : Measurable A :=
      ((measurable_stdPoissonProcess _).comp (measurable_pi_apply 0)).sub
        ((measurable_stdPoissonProcess _).comp (measurable_pi_apply 0))
    have hB_meas : Measurable B :=
      ((measurable_stdPoissonProcess _).comp (measurable_pi_apply 1)).sub
        ((measurable_stdPoissonProcess _).comp (measurable_pi_apply 1))
    have hdecomp : (fun ω ↦ N (t + s) ω - N t ω) = A + fun ω ↦ 2 * B ω := by
      ext ω
      dsimp only [N, A, B, Pi.add_apply]
      have h1 : stdPoissonProcess (Real.toNNReal t) (ω 0) ≤
          stdPoissonProcess (Real.toNNReal (t + s)) (ω 0) :=
        monotone_stdPoissonProcess (ω 0) (Real.toNNReal_mono (by linarith))
      have h2 : stdPoissonProcess (Real.toNNReal ((1 / 4 : ℝ) * t)) (ω 1) ≤
          stdPoissonProcess (Real.toNNReal ((1 / 4 : ℝ) * (t + s))) (ω 1) :=
        monotone_stdPoissonProcess (ω 1) (Real.toNNReal_mono (by linarith))
      omega
    have hAB_ind : IndepFun A (fun ω ↦ 2 * B ω) P := by
      have hind01 := hcoord.indepFun (by decide : (0 : Fin 2) ≠ 1)
      have hA_f : Measurable (fun x : ℕ → ℝ ↦
          stdPoissonProcess (Real.toNNReal (t + s)) x - stdPoissonProcess (Real.toNNReal t) x) :=
        (measurable_stdPoissonProcess _).sub (measurable_stdPoissonProcess _)
      have hB_f : Measurable (fun x : ℕ → ℝ ↦
          2 * (stdPoissonProcess (Real.toNNReal ((1 / 4 : ℝ) * (t + s))) x -
            stdPoissonProcess (Real.toNNReal ((1 / 4 : ℝ) * t)) x)) :=
        measurable_const.mul
          ((measurable_stdPoissonProcess _).sub (measurable_stdPoissonProcess _))
      exact hind01.comp hA_f hB_f
    have hA_law : HasLaw A (poissonMeasure (Real.toNNReal s)) P := by
      have hle : Real.toNNReal t ≤ Real.toNNReal (t + s) := Real.toNNReal_mono (by linarith)
      have hsub := hasLaw_sub_stdPoissonProcess hle
      have hdiff : Real.toNNReal (t + s) - Real.toNNReal t = Real.toNNReal s := by
        ext
        rw [NNReal.coe_sub hle, Real.coe_toNNReal _ (by linarith),
          Real.coe_toNNReal _ ht, Real.coe_toNNReal _ hs]
        ring
      rw [hdiff] at hsub
      let fA : (ℕ → ℝ) → ℕ := fun x ↦
        stdPoissonProcess (Real.toNNReal (t + s)) x - stdPoissonProcess (Real.toNNReal t) x
      have hfA : Measurable fA :=
        (measurable_stdPoissonProcess _).sub (measurable_stdPoissonProcess _)
      exact ⟨hA_meas.aemeasurable, by
        have hcomp : A = fA ∘ (fun ω : Fin 2 → ℕ → ℝ ↦ ω 0) := rfl
        rw [hcomp, ← Measure.map_map hfA hmp0.measurable, hmp0.map_eq, hsub.map_eq]⟩
    have hB_law : HasLaw B (poissonMeasure (Real.toNNReal ((1 / 4 : ℝ) * s))) P := by
      have hle : Real.toNNReal ((1 / 4 : ℝ) * t) ≤ Real.toNNReal ((1 / 4 : ℝ) * (t + s)) :=
        Real.toNNReal_mono (by linarith)
      have hsub := hasLaw_sub_stdPoissonProcess hle
      have hdiff : Real.toNNReal ((1 / 4 : ℝ) * (t + s)) - Real.toNNReal ((1 / 4 : ℝ) * t) =
          Real.toNNReal ((1 / 4 : ℝ) * s) := by
        ext
        rw [NNReal.coe_sub hle, Real.coe_toNNReal _ (by linarith),
          Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ (by linarith)]
        ring
      rw [hdiff] at hsub
      let fB : (ℕ → ℝ) → ℕ := fun x ↦
        stdPoissonProcess (Real.toNNReal ((1 / 4 : ℝ) * (t + s))) x -
          stdPoissonProcess (Real.toNNReal ((1 / 4 : ℝ) * t)) x
      have hfB : Measurable fB :=
        (measurable_stdPoissonProcess _).sub (measurable_stdPoissonProcess _)
      exact ⟨hB_meas.aemeasurable, by
        have hcomp : B = fB ∘ (fun ω : Fin 2 → ℕ → ℝ ↦ ω 1) := rfl
        rw [hcomp, ← Measure.map_map hfB hmp1.measurable, hmp1.map_eq, hsub.map_eq]⟩
    have hnonneg : ∀ k : ℕ, 0 ≤ degenerateBellWeight (1 / 2) (1 * s) 1 k := by
      intro k
      simpa using degenerateBellWeight_inv_nat_nonneg 2 (by linarith : 0 ≤ 1 * s) zero_le_one k
    have hPbell : IsProbabilityMeasure (degenerateBellMeasure (1 / 2) (1 * s) 1) :=
      isProbabilityMeasure_degenerateBellMeasure (by norm_num) hnonneg
    have hmeas_sub : Measurable (fun ω ↦ N (t + s) ω - N t ω) :=
      (hCount.measurable (add_nonneg ht hs)).sub (hCount.measurable ht)
    have hmap_fin : IsFiniteMeasure (P.map (fun ω ↦ N (t + s) ω - N t ω)) := P.isFiniteMeasure_map _
    refine ⟨hmeas_sub.aemeasurable, ?_⟩
    apply measure_eq_of_pgf_eqOn
    intro u hu
    have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le, hu.2.le⟩
    have hu_half : |(1 / 2 : ℝ) * (1 * u)| < 1 := by
      have h1 : |(1 / 2 : ℝ) * (1 * u)| = (1 / 2 : ℝ) * |u| := by
        rw [one_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    rw [pgf_map hmeas_sub.aemeasurable, hdecomp,
      IndepFun.pgf_add_of_abs_le_one hAB_ind hA_meas.aemeasurable
        (measurable_const.mul hB_meas).aemeasurable hu_abs,
      TauCeti.Probability.HasLaw.pgf_eq hA_law, pgf_poissonMeasure,
      Real.coe_toNNReal s hs]
    have hpgf2B : pgf (fun ω ↦ 2 * B ω) P u = pgf B P (u ^ 2) := by
      rw [pgf_def, pgf_def]
      congr 1 with ω
      exact pow_mul u 2 (B ω)
    rw [hpgf2B, TauCeti.Probability.HasLaw.pgf_eq hB_law, pgf_poissonMeasure,
      Real.coe_toNNReal _ (by linarith), ← Real.exp_add,
      pgf_degenerateBellMeasure hnonneg hu_half]
    congr 1
    have hdeg : ∀ v : ℝ, 0 < 1 + (1 / 2 : ℝ) * v →
        degenerateExpOne (1 / 2) v = (1 + (1 / 2 : ℝ) * v) ^ 2 := by
      intro v hv
      rw [degenerateExpOne_def, Real.degenerateExp_of_ne_zero (by norm_num)]
      have hdiv : (1 : ℝ) / (1 / 2 : ℝ) = (2 : ℕ) := by norm_num
      rw [hdiv, Real.rpow_natCast]
    rw [hdeg (1 * u) (by linarith [hu.1]), hdeg 1 (by norm_num)]
    ring
  have hStat : HasStationaryIncrements N P := by
    rw [hasStationaryIncrements_def]
    intro t s ht hs
    have h1 := hLaw_sub ht hs
    have h2 := hLaw_sub le_rfl hs
    simp only [zero_add, h0, tsub_zero] at h2
    exact ⟨h1.aemeasurable, h2.aemeasurable, h1.map_eq.trans h2.map_eq.symm⟩
  have hDB : IsDegenerateBellProcess (1 / 2) 1 1 N P := {
    isCountingProcess := hCount
    abs_mul_lt_one := by norm_num
    weight_nonneg := fun t ht k ↦ by
      simpa using degenerateBellWeight_inv_nat_nonneg 2 (by linarith : 0 ≤ 1 * t) zero_le_one k
    zero_eq := h0
    hasStationaryIncrements := hStat
    hasIndepIncrements := hIncr
    measureReal_eq := fun t ht k ↦ by
      have hlaw := hLaw_sub le_rfl ht.le
      simp only [zero_add, h0, tsub_zero] at hlaw
      have hnonneg : ∀ m : ℕ, 0 ≤ degenerateBellWeight (1 / 2) (1 * t) 1 m := fun m ↦ by
        simpa using degenerateBellWeight_inv_nat_nonneg 2 (by linarith : 0 ≤ 1 * t) zero_le_one m
      have hDB_law : HasDegenerateBellLaw (1 / 2) (1 * t) 1 (N t) P :=
        ⟨inferInstance, hlaw, by norm_num, hnonneg⟩
      exact hDB_law.measureReal_eq k
  }
  have hInf : IsInfinitesimalDegenerateBellProcess (1 / 2) 1 1 N P :=
    hDB.toIsInfinitesimalDegenerateBellProcess zero_lt_one zero_lt_one
  exact ⟨Fin 2 → ℕ → ℝ, inferInstance, P, N, ⟨by norm_num, by norm_num⟩, hInf, hDB⟩

end Papers.arxiv_2304_05651
