module

/- Source paper attribution (adapted work):
   Adapted from: Gabriela Ileana Sebe, Dan Lascu, and Bilel Selmi,
   "On the Extreme Value Behavior of vartheta-Expansions" (preprint TeX:
   "Some extreme value theory for theta-expansions", G. I. Sebe and D. Lascu),
   arXiv:2309.12654, https://arxiv.org/abs/2309.12654.
   Copyright (c) 2023-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Probability.BorelCantelli.Philipp
public import Papers.arxiv_2309_12654.ExtremeValue

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2309_12654.BorelBernstein

/-!
# Iterated Logarithm Law for Largest $\theta$-Digits

Formalization of Section 5 (`lema5.1` and `th.5.2`) of Sebe, Lascu, and Selmi
(`arXiv:2309.12654`) on top of `PaperLib.Probability.BorelCantelli.Philipp` and
`Papers.«arxiv-2309.12654».ExtremeValue`:

1. **Quantitative Borel--Cantelli lemma (`lema5.1`, equations `(5.1)`--`(5.2)`)**:
   - **Divergent case (`ae_isBigO_sum_Icc_sub_of_philipp_divergent`,
     `ae_forall_pos_isBigO_sum_Icc_sub_of_philipp_divergent`)**: under 1-indexed mixing
     coefficients `c k ≥ 0` (`1 ≤ k`) with `Summable (fun k ↦ c (k + 1))` and divergent measure
     sum `¬ Summable (fun n ↦ μ.real (E (n + 1)))`, establishes literal `(5.2)`:
     `A(N, ω) - φ(N) =O[atTop] φ(N)^{1/2} (log φ(N))^{3/2 + ε}` `μ`-a.s.
   - **Convergent-case counterexample (`erratum_lemma5_1_convergent_counterexample`)**: exhibits
     a 1-indexed sequence on `volume.restrict (Icc 0 1)` with `c ≡ 0` satisfying all hypotheses
     of `lema5.1` and `φ(N) = 1` for all `N ≥ 2`, where `log φ(N) = 0` causes literal `(5.2)` to
     fail almost surely for every `ε > 0`.
   - **Unconditional repaired formulation (`ae_isBigO_sum_Icc_sub_add_one_of_philipp`,
     `ae_forall_pos_isBigO_sum_Icc_sub_add_one_of_philipp`)**: without any divergence hypothesis,
     proves `A(N, ω) - φ(N) =O[atTop] φ(N)^{1/2} (log(φ(N) + 2))^{3/2 + ε} + 1` `μ`-a.s.
   - **Infinitely-often and finitely-often corollaries (`ae_frequently_mem_of_philipp`,
     `ae_eventually_notMem_of_summable_measureReal`,
     `ae_eventually_notMem_of_philipp_summable`)**: deduces both the divergent infinitely-often
     and convergent finitely-often consequences invoked in the proof of `th.5.2`.
2. **Iterated logarithm $\liminf$ law (`th.5.2`, equations `(5.3)`--`(5.4)`)**: proves that for
   almost every $x \in [0, \theta_m]$ ($1 \le m$),
   $\liminf_{N \to \infty} \frac{L_N(x) \log\log N}{N} = \frac{1}{\log(1 + \theta_m^2)}$
   under `thetaGaussMeasure m` (on `thetaIrrationalSet m` and `paperIrrationalSet m`),
   `thetaLebesgueMeasure m` (on `Icc 0 (thetaParam m)` and `paperIrrationalSet m`), and
   `volume.restrict (Icc 0 (thetaParam m))`.
3. **Non-vacuity witnesses (`iteratedLogarithm_witness_one`, `iteratedLogarithm_witness_two`)**:
   instantiates the $\liminf$ law at $m = 1$ ($\theta_1 = 1$) and $m = 2$
   ($\theta_2 = 1 / \sqrt{2}$).

## Main declarations (in `Papers.«arxiv-2309.12654».ThetaExpansion`)

- `ae_isBigO_sum_Icc_sub_of_philipp_divergent`,
  `ae_forall_pos_isBigO_sum_Icc_sub_of_philipp_divergent`,
  `erratum_lemma5_1_convergent_counterexample`,
  `ae_forall_pos_isBigO_sum_Icc_sub_add_one_of_philipp`,
  `ae_isBigO_sum_Icc_sub_add_one_of_philipp`,
  `ae_frequently_mem_of_philipp`,
  `ae_eventually_notMem_of_summable_measureReal`,
  `ae_eventually_notMem_of_philipp_summable`.
- `ae_frequently_thetaMaxDigit_mul_log_log_div_le`,
  `ae_eventually_le_thetaMaxDigit_mul_log_log_div`,
  `ae_liminf_thetaMaxDigit_mul_log_log_div_eq`,
  `ae_liminf_paperIrrationalSet_thetaMaxDigit_mul_log_log_div_eq`,
  `ae_liminf_thetaMaxDigit_mul_log_log_div_eq_thetaLebesgueMeasure`,
  `ae_liminf_paperIrrationalSet_thetaMaxDigit_mul_log_log_div_eq_thetaLebesgueMeasure`,
  `ae_liminf_thetaMaxDigit_mul_log_log_div_eq_volume`.
- `iteratedLogarithm_witness_one`,
  `iteratedLogarithm_witness_two`.

## Source correspondence

- `main.tex` (Section 5, lines 841--961):
  - Lemma `lema5.1` (`(5.1)`--`(5.2)`):
    `ae_isBigO_sum_Icc_sub_of_philipp_divergent`,
    `ae_forall_pos_isBigO_sum_Icc_sub_of_philipp_divergent`,
    `ae_isBigO_sum_Icc_sub_add_one_of_philipp`,
    `ae_forall_pos_isBigO_sum_Icc_sub_add_one_of_philipp`,
    `ae_frequently_mem_of_philipp`,
    `ae_eventually_notMem_of_philipp_summable`.
  - Theorem `th.5.2` (`(5.3)`--`(5.4)`):
    `ae_liminf_thetaMaxDigit_mul_log_log_div_eq`,
    `ae_liminf_paperIrrationalSet_thetaMaxDigit_mul_log_log_div_eq`,
    `ae_liminf_thetaMaxDigit_mul_log_log_div_eq_thetaLebesgueMeasure`,
    `ae_liminf_paperIrrationalSet_thetaMaxDigit_mul_log_log_div_eq_thetaLebesgueMeasure`,
    `ae_liminf_thetaMaxDigit_mul_log_log_div_eq_volume`.

## Formalization notes

- In `main.tex` (Section 5, lines 845--862), Lemma `lema5.1`
  omits Philipp's standing divergence hypothesis $\varphi(N) \to \infty$ (or an additive $+ 1$ /
  shifted logarithm $\log(\varphi(N) + 2)$ in `(5.2)`). When $\varphi(N) = 1$ for all $N \ge 2$,
  $\log \varphi(N) = 0$ makes the right-hand side of `(5.2)` vanish identically while
  $A(N, x) - \varphi(N)$ is nonzero on a set of positive measure
  (`erratum_lemma5_1_convergent_counterexample`). The sharp divergent form is
  `ae_isBigO_sum_Icc_sub_of_philipp_divergent`, and the unconditional form valid for both
  convergent and divergent $\sum_n \mu(E_n)$ is `ae_isBigO_sum_Icc_sub_add_one_of_philipp`.
- See `Papers.«arxiv-2309.12654».Basic` for `thetaIrrationalSet` vs `paperIrrationalSet` and the
  Jacobian factor $m = \theta^{-2}$ in the measure equivalence bounds of line 874.
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2309_12654.ThetaExpansion

/-! ### 1. Quantitative Borel--Cantelli Lemma, Repair, and Corollaries -/

section PhilippBorelCantelli

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ k ∈ Finset.range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), Finset.sum_range_succ, ih]

private def zeroAtZero (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else c k

private lemma zeroAtZero_nonneg {c : ℕ → ℝ} (hc_nn : ∀ k, 1 ≤ k → 0 ≤ c k) (k : ℕ) :
    0 ≤ zeroAtZero c k := by
  dsimp only [zeroAtZero]; split_ifs with hk
  · exact le_rfl
  · exact hc_nn k (Nat.one_le_iff_ne_zero.mpr hk)

private lemma summable_zeroAtZero {c : ℕ → ℝ} (hc_sum : Summable fun k : ℕ ↦ c (k + 1)) :
    Summable (zeroAtZero c) :=
  (_root_.summable_nat_add_iff 1).mp (hc_sum.congr fun k ↦ by simp [zeroAtZero])

private lemma mix_zeroAtZero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : ℕ → Set Ω}
    {c : ℕ → ℝ}
    (hmix : ∀ ⦃l n : ℕ⦄, 1 ≤ l → l < n →
      μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) + μ.real (E n) * c (n - l)) :
    ∀ ⦃l n : ℕ⦄, 1 ≤ l → l < n →
      μ.real (E n ∩ E l) ≤
        μ.real (E n) * μ.real (E l) + μ.real (E n) * zeroAtZero c (n - l) := by
  intro l n hl hln
  have hne : n - l ≠ 0 := by omega
  dsimp only [zeroAtZero]; rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]; exact hmix hl hln

/-- Divergent-case 1-indexed Philipp quantitative Borel--Cantelli asymptotic: under 1-indexed
nonnegative summable mixing coefficients `c` and divergent measure sum
`¬ Summable (fun n ↦ μ.real (E (n + 1)))`, for every `ε > 0` almost surely
`A(N, ω) - φ(N) =O[atTop] φ(N)^{1/2} (log φ(N))^{3/2 + ε}`. -/
theorem ae_isBigO_sum_Icc_sub_of_philipp_divergent {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E : ℕ → Set Ω}
    (hE : ∀ n, 1 ≤ n → MeasurableSet (E n)) {c : ℕ → ℝ}
    (hc_nn : ∀ k, 1 ≤ k → 0 ≤ c k) (hc_sum : Summable fun k : ℕ ↦ c (k + 1))
    (hmix : ∀ ⦃l n : ℕ⦄, 1 ≤ l → l < n →
      μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) + μ.real (E n) * c (n - l))
    (hdiv : ¬ Summable fun n : ℕ ↦ μ.real (E (n + 1))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ,
      (fun N ↦ (∑ n ∈ Finset.Icc 1 N, (E n).indicator (1 : Ω → ℝ) ω) -
        ∑ n ∈ Finset.Icc 1 N, μ.real (E n)) =O[atTop]
      fun N ↦ (∑ n ∈ Finset.Icc 1 N, μ.real (E n)) ^ (1 / 2 : ℝ) *
        (Real.log (∑ n ∈ Finset.Icc 1 N, μ.real (E n))) ^ ((3 / 2 : ℝ) + ε) :=
  ProbabilityTheory.ae_isBigO_sum_Icc_sub_of_philipp hE (zeroAtZero_nonneg hc_nn)
    (summable_zeroAtZero hc_sum) (mix_zeroAtZero hmix)
    (fun hs ↦ hdiv ((_root_.summable_nat_add_iff 1).mpr hs)) hε

/-- Simultaneous divergent-case 1-indexed Philipp quantitative Borel--Cantelli asymptotic across
all `ε > 0` on a single full-measure event. -/
theorem ae_forall_pos_isBigO_sum_Icc_sub_of_philipp_divergent {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E : ℕ → Set Ω}
    (hE : ∀ n, 1 ≤ n → MeasurableSet (E n)) {c : ℕ → ℝ}
    (hc_nn : ∀ k, 1 ≤ k → 0 ≤ c k) (hc_sum : Summable fun k : ℕ ↦ c (k + 1))
    (hmix : ∀ ⦃l n : ℕ⦄, 1 ≤ l → l < n →
      μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) + μ.real (E n) * c (n - l))
    (hdiv : ¬ Summable fun n : ℕ ↦ μ.real (E (n + 1))) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε →
      (fun N ↦ (∑ n ∈ Finset.Icc 1 N, (E n).indicator (1 : Ω → ℝ) ω) -
        ∑ n ∈ Finset.Icc 1 N, μ.real (E n)) =O[atTop]
      fun N ↦ (∑ n ∈ Finset.Icc 1 N, μ.real (E n)) ^ (1 / 2 : ℝ) *
        (Real.log (∑ n ∈ Finset.Icc 1 N, μ.real (E n))) ^ ((3 / 2 : ℝ) + ε) :=
  ProbabilityTheory.ae_forall_pos_isBigO_sum_Icc_sub_of_philipp hE (zeroAtZero_nonneg hc_nn)
    (summable_zeroAtZero hc_sum) (mix_zeroAtZero hmix)
    (fun hs ↦ hdiv ((_root_.summable_nat_add_iff 1).mpr hs))

/-- Counterexample showing that without `φ(N) → ∞` (or an additive `+ 1` / shifted logarithm),
the literal `φ(N)^{1/2} (log φ(N))^{3/2 + ε}` error bound fails at `φ(N) = 1`: on
`μ = volume.restrict (Icc 0 1)` with `E 1 = Icc 0 (1 / 2)`, `E 2 = Icc (1 / 4) (3 / 4)`,
`E n = ∅` otherwise, and `c ≡ 0`, all 1-indexed mixing hypotheses hold and `φ(N) = 1` for all
`N ≥ 2`, yet the unshifted `IsBigO` bound fails to hold almost surely for every `ε > 0`. -/
theorem erratum_lemma5_1_convergent_counterexample :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let E : ℕ → Set ℝ := fun n ↦
      if n = 1 then Icc (0 : ℝ) (1 / 2)
      else if n = 2 then Icc (1 / 4 : ℝ) (3 / 4)
      else ∅
    let c : ℕ → ℝ := fun _ ↦ 0
    IsProbabilityMeasure μ ∧
      (∀ n, 1 ≤ n → MeasurableSet (E n)) ∧
      (∀ k, 1 ≤ k → 0 ≤ c k) ∧
      Summable (fun k : ℕ ↦ c (k + 1)) ∧
      (∀ ⦃l n : ℕ⦄, 1 ≤ l → l < n →
        μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) + μ.real (E n) * c (n - l)) ∧
      (∀ N ≥ 2, (∑ n ∈ Finset.Icc 1 N, μ.real (E n)) = 1) ∧
      (∀ ε : ℝ, 0 < ε → ¬ ∀ᵐ x ∂μ,
        (fun N ↦ (∑ n ∈ Finset.Icc 1 N, (E n).indicator (1 : ℝ → ℝ) x) -
          ∑ n ∈ Finset.Icc 1 N, μ.real (E n)) =O[atTop]
        fun N ↦ (∑ n ∈ Finset.Icc 1 N, μ.real (E n)) ^ (1 / 2 : ℝ) *
          (Real.log (∑ n ∈ Finset.Icc 1 N, μ.real (E n))) ^ ((3 / 2 : ℝ) + ε)) := by
  let μ0 : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let E0 : ℕ → Set ℝ := fun k ↦
    if k = 0 then Icc (0 : ℝ) (1 / 2) else if k = 1 then Icc (1 / 4 : ℝ) (3 / 4) else ∅
  let E1 : ℕ → Set ℝ := fun n ↦
    if n = 1 then Icc (0 : ℝ) (1 / 2) else if n = 2 then Icc (1 / 4 : ℝ) (3 / 4) else ∅
  obtain ⟨hprob, hE0_meas, _, _, hmix0, hφ0_eq, _, _, _, _, _, hnot_bigO0⟩ :=
    ProbabilityTheory.philipp_divergent_sum_sharpness
  have hshift : ∀ k : ℕ, E1 (k + 1) = E0 k := fun k ↦ by
    dsimp only [E0, E1]
    have h1 : (k + 1 = 1) ↔ (k = 0) := by omega
    have h2 : (k + 1 = 2) ↔ (k = 1) := by omega
    simp only [h1, h2]
  have hsum_meas : ∀ N : ℕ,
      (∑ n ∈ Finset.Icc 1 N, μ0.real (E1 n)) = ∑ k ∈ Finset.range N, μ0.real (E0 k) := fun N ↦ by
    rw [sum_Icc_one_eq_sum_range]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hshift k]
  have hsum_ind : ∀ (x : ℝ) (N : ℕ),
      (∑ n ∈ Finset.Icc 1 N, (E1 n).indicator (1 : ℝ → ℝ) x) =
        ProbabilityTheory.prefixEventCount E0 N x := fun x N ↦ by
    rw [sum_Icc_one_eq_sum_range, ProbabilityTheory.prefixEventCount_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hshift k]
  dsimp only
  refine ⟨hprob, ?_, fun _ _ ↦ le_rfl, summable_zero, ?_, ?_, ?_⟩
  · intro n hn
    change MeasurableSet (E1 n)
    have hn_eq : n = (n - 1) + 1 := by omega
    rw [hn_eq, hshift]; exact hE0_meas (n - 1)
  · intro l n hl hln
    change μ0.real (E1 n ∩ E1 l) ≤ μ0.real (E1 n) * μ0.real (E1 l) + μ0.real (E1 n) * 0
    have hl_eq : l = (l - 1) + 1 := by omega
    have hn_eq : n = (n - 1) + 1 := by omega
    have h : μ0.real (E0 (n - 1) ∩ E0 (l - 1)) ≤
        μ0.real (E0 (n - 1)) * μ0.real (E0 (l - 1)) + μ0.real (E0 (n - 1)) * 0 :=
      hmix0 (by omega : l - 1 < n - 1)
    rw [hl_eq, hn_eq, hshift, hshift]; exact h
  · intro N hN
    change (∑ n ∈ Finset.Icc 1 N, μ0.real (E1 n)) = 1
    rw [hsum_meas N]; exact hφ0_eq N hN
  · intro ε hε hae
    refine hnot_bigO0 ε hε (hae.mono fun x hx ↦ ?_)
    simpa only [μ0, E0, E1, hsum_meas, hsum_ind] using hx

/-- First Borel--Cantelli lemma in real-valued 1-indexed measure form: on any finite measure space,
if `Summable (fun n ↦ μ.real (E (n + 1)))`, then almost every point belongs to only finitely many
events `E n`. -/
theorem ae_eventually_notMem_of_summable_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {E : ℕ → Set Ω}
    (hsum : Summable fun n : ℕ ↦ μ.real (E (n + 1))) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ω ∉ E n := by
  have hs0 : Summable fun n : ℕ ↦ μ.real (E n) := (_root_.summable_nat_add_iff 1).mp hsum
  have htsum_ne_top : (∑' n : ℕ, μ (E n)) ≠ ⊤ := by
    have heq : (fun n : ℕ ↦ μ (E n)) = fun n : ℕ ↦ ENNReal.ofReal (μ.real (E n)) :=
      funext fun n ↦ by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ (E n))]
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hs0]
    exact ENNReal.ofReal_ne_top
  have hlim0 : μ (limsup E atTop) = 0 := measure_limsup_atTop_eq_zero htsum_ne_top
  rw [ae_iff]
  refine measure_mono_null ?_ hlim0
  intro ω hω
  rw [mem_limsup_iff_frequently_mem]
  simpa only [mem_ofPred_eq, not_eventually, Classical.not_not] using hω

/-- Simultaneous unconditional repaired 1-indexed Philipp quantitative Borel--Cantelli asymptotic:
without any divergence hypothesis on `∑ μ(E_n)`, for almost every `ω` and every `ε > 0`,
`A(N, ω) - φ(N) =O[atTop] φ(N)^{1/2} (log(φ(N) + 2))^{3/2 + ε} + 1`. -/
theorem ae_forall_pos_isBigO_sum_Icc_sub_add_one_of_philipp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E : ℕ → Set Ω}
    (hE : ∀ n, 1 ≤ n → MeasurableSet (E n)) {c : ℕ → ℝ}
    (hc_nn : ∀ k, 1 ≤ k → 0 ≤ c k) (hc_sum : Summable fun k : ℕ ↦ c (k + 1))
    (hmix : ∀ ⦃l n : ℕ⦄, 1 ≤ l → l < n →
      μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) + μ.real (E n) * c (n - l)) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε →
      (fun N ↦ (∑ n ∈ Finset.Icc 1 N, (E n).indicator (1 : Ω → ℝ) ω) -
        ∑ n ∈ Finset.Icc 1 N, μ.real (E n)) =O[atTop]
      fun N ↦ (∑ n ∈ Finset.Icc 1 N, μ.real (E n)) ^ (1 / 2 : ℝ) *
        (Real.log ((∑ n ∈ Finset.Icc 1 N, μ.real (E n)) + 2)) ^ ((3 / 2 : ℝ) + ε) + 1 := by
  let phi : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.Icc 1 N, μ.real (E n)
  have hphi_nn : ∀ N : ℕ, 0 ≤ phi N := fun N ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  have hg_ge_one : ∀ {ε : ℝ}, 0 < ε → ∀ N : ℕ,
      1 ≤ (phi N) ^ (1 / 2 : ℝ) * (Real.log (phi N + 2)) ^ ((3 / 2 : ℝ) + ε) + 1 := by
    intro ε _ N
    have hlog_pos : 0 < Real.log (phi N + 2) := Real.log_pos (by linarith [hphi_nn N])
    linarith [mul_nonneg (Real.rpow_nonneg (hphi_nn N) (1 / 2 : ℝ))
      (Real.rpow_nonneg hlog_pos.le ((3 / 2 : ℝ) + ε))]
  by_cases hsum : Summable fun n : ℕ ↦ μ.real (E (n + 1))
  · filter_upwards [ae_eventually_notMem_of_summable_measureReal hsum] with ω hω ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hω
    let B : ℝ := ∑ n ∈ Finset.Icc 1 N₀, (E n).indicator (1 : Ω → ℝ) ω
    let T : ℝ := ∑' k : ℕ, μ.real (E (k + 1))
    have hS_const : ∀ N ≥ N₀, (∑ n ∈ Finset.Icc 1 N, (E n).indicator (1 : Ω → ℝ) ω) = B := by
      intro N hN; symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hN) fun n hn hn_not ↦ ?_
      simp only [Finset.mem_Icc] at hn hn_not
      exact Set.indicator_of_notMem (hN₀ n (by omega)) _
    have hphi_le_T : ∀ N : ℕ, phi N ≤ T := fun N ↦ by
      dsimp only [phi, T]; rw [sum_Icc_one_eq_sum_range]
      exact hsum.sum_le_tsum (Finset.range N) (fun _ _ ↦ measureReal_nonneg)
    refine Asymptotics.IsBigO.of_bound (|B| + T) (eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩)
    have hM_nn : 0 ≤ |B| + T := add_nonneg (abs_nonneg B) (tsum_nonneg fun _ ↦ measureReal_nonneg)
    have hg1 := hg_ge_one hε N
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hS_const N hN,
      abs_of_nonneg (by linarith : 0 ≤ (phi N) ^ (1 / 2 : ℝ) *
        (Real.log (phi N + 2)) ^ ((3 / 2 : ℝ) + ε) + 1)]
    calc |B - phi N| ≤ |B| + |phi N| := abs_sub B (phi N)
      _ = |B| + phi N := by rw [abs_of_nonneg (hphi_nn N)]
      _ ≤ (|B| + T) * 1 := by linarith [hphi_le_T N]
      _ ≤ (|B| + T) * ((phi N) ^ (1 / 2 : ℝ) * (Real.log (phi N + 2)) ^ ((3 / 2 : ℝ) + ε) + 1) :=
          mul_le_mul_of_nonneg_left hg1 hM_nn
  · have hphi_tend : Tendsto phi atTop atTop :=
      ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ measureReal_nonneg).mp hsum).congr
        fun N ↦ (sum_Icc_one_eq_sum_range _ N).symm
    filter_upwards [ae_forall_pos_isBigO_sum_Icc_sub_of_philipp_divergent
      hE hc_nn hc_sum hmix hsum] with ω hω ε hε
    refine (hω ε hε).trans (Asymptotics.IsBigO.of_bound 1 ?_)
    filter_upwards [hphi_tend.eventually (eventually_ge_atTop (1 : ℝ))] with N hN1
    have hlog_nn : 0 ≤ Real.log (phi N) := Real.log_nonneg hN1
    have hrpow_le : (Real.log (phi N)) ^ ((3 / 2 : ℝ) + ε) ≤
        (Real.log (phi N + 2)) ^ ((3 / 2 : ℝ) + ε) :=
      Real.rpow_le_rpow hlog_nn (Real.log_le_log (zero_lt_one.trans_le hN1) (by linarith))
        (by positivity)
    have hlhs_nn : 0 ≤ (phi N) ^ (1 / 2 : ℝ) * (Real.log (phi N)) ^ ((3 / 2 : ℝ) + ε) :=
      mul_nonneg (Real.rpow_nonneg (hphi_nn N) _) (Real.rpow_nonneg hlog_nn _)
    have hrhs_ge := hg_ge_one hε N
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg hlhs_nn,
      abs_of_nonneg (by linarith : 0 ≤ (phi N) ^ (1 / 2 : ℝ) *
        (Real.log (phi N + 2)) ^ ((3 / 2 : ℝ) + ε) + 1)]
    linarith [mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg (hphi_nn N) (1 / 2 : ℝ))]

/-- Unconditional repaired 1-indexed Philipp quantitative Borel--Cantelli asymptotic for a given
`ε > 0`: without any divergence hypothesis on `∑ μ(E_n)`, almost surely
`A(N, ω) - φ(N) =O[atTop] φ(N)^{1/2} (log(φ(N) + 2))^{3/2 + ε} + 1`. -/
theorem ae_isBigO_sum_Icc_sub_add_one_of_philipp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E : ℕ → Set Ω}
    (hE : ∀ n, 1 ≤ n → MeasurableSet (E n)) {c : ℕ → ℝ}
    (hc_nn : ∀ k, 1 ≤ k → 0 ≤ c k) (hc_sum : Summable fun k : ℕ ↦ c (k + 1))
    (hmix : ∀ ⦃l n : ℕ⦄, 1 ≤ l → l < n →
      μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) + μ.real (E n) * c (n - l))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ,
      (fun N ↦ (∑ n ∈ Finset.Icc 1 N, (E n).indicator (1 : Ω → ℝ) ω) -
        ∑ n ∈ Finset.Icc 1 N, μ.real (E n)) =O[atTop]
      fun N ↦ (∑ n ∈ Finset.Icc 1 N, μ.real (E n)) ^ (1 / 2 : ℝ) *
        (Real.log ((∑ n ∈ Finset.Icc 1 N, μ.real (E n)) + 2)) ^ ((3 / 2 : ℝ) + ε) + 1 := by
  filter_upwards [ae_forall_pos_isBigO_sum_Icc_sub_add_one_of_philipp hE hc_nn hc_sum hmix]
    with ω hω
  exact hω ε hε

private lemma real_log_le_ten_mul_rpow_tenth {y : ℝ} (hy : 0 < y) :
    Real.log y ≤ 10 * y ^ (1 / 10 : ℝ) := by
  have h1 : Real.log (y ^ (1 / 10 : ℝ)) ≤ y ^ (1 / 10 : ℝ) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy _)).trans (sub_le_self _ zero_le_one)
  rw [Real.log_rpow hy] at h1; linarith

private lemma tendsto_sub_mul_rpow_half_mul_log_rpow_atTop (C : ℝ) :
    Tendsto (fun y : ℝ ↦ y - C * y ^ (1 / 2 : ℝ) * (Real.log y) ^ (5 / 2 : ℝ)) atTop atTop := by
  have h_dom : Tendsto (fun y : ℝ ↦ y - |C| * 10 ^ (5 / 2 : ℝ) * y ^ (3 / 4 : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun y : ℝ ↦ y * (1 - |C| * 10 ^ (5 / 2 : ℝ) * y ^ (-(1 / 4 : ℝ))))
        atTop atTop := by
      refine Tendsto.atTop_mul_pos one_pos tendsto_id ?_
      have h0 : Tendsto (fun y : ℝ ↦ |C| * 10 ^ (5 / 2 : ℝ) * y ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
            (|C| * 10 ^ (5 / 2 : ℝ))
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hrpow : y * y ^ (-(1 / 4 : ℝ)) = y ^ (3 / 4 : ℝ) := by
      rw [show y * y ^ (-(1 / 4 : ℝ)) = y ^ (1 : ℝ) * y ^ (-(1 / 4 : ℝ)) by rw [Real.rpow_one],
        ← Real.rpow_add hy]; norm_num
    calc y * (1 - |C| * 10 ^ (5 / 2 : ℝ) * y ^ (-(1 / 4 : ℝ)))
        = y - |C| * 10 ^ (5 / 2 : ℝ) * (y * y ^ (-(1 / 4 : ℝ))) := by ring
      _ = y - |C| * 10 ^ (5 / 2 : ℝ) * y ^ (3 / 4 : ℝ) := by rw [hrpow]
  refine tendsto_atTop_mono' atTop ?_ h_dom
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  have hlog_rpow : (Real.log y) ^ (5 / 2 : ℝ) ≤ 10 ^ (5 / 2 : ℝ) * y ^ (1 / 4 : ℝ) := by
    calc (Real.log y) ^ (5 / 2 : ℝ)
        ≤ (10 * y ^ (1 / 10 : ℝ)) ^ (5 / 2 : ℝ) :=
          Real.rpow_le_rpow (Real.log_nonneg hy) (real_log_le_ten_mul_rpow_tenth hy_pos)
            (by norm_num)
      _ = 10 ^ (5 / 2 : ℝ) * y ^ (1 / 4 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hy_pos.le _),
            ← Real.rpow_mul hy_pos.le]; norm_num
  have hprod : C * y ^ (1 / 2 : ℝ) * (Real.log y) ^ (5 / 2 : ℝ) ≤
      |C| * 10 ^ (5 / 2 : ℝ) * y ^ (3 / 4 : ℝ) := by
    calc C * y ^ (1 / 2 : ℝ) * (Real.log y) ^ (5 / 2 : ℝ)
        ≤ |C| * y ^ (1 / 2 : ℝ) * (10 ^ (5 / 2 : ℝ) * y ^ (1 / 4 : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C)
            (Real.rpow_nonneg hy_pos.le _)) hlog_rpow (Real.rpow_nonneg (Real.log_nonneg hy) _)
            (mul_nonneg (abs_nonneg C) (Real.rpow_nonneg hy_pos.le _))
      _ = |C| * 10 ^ (5 / 2 : ℝ) * (y ^ (1 / 2 : ℝ) * y ^ (1 / 4 : ℝ)) := by ring
      _ = |C| * 10 ^ (5 / 2 : ℝ) * y ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hy_pos]; norm_num
  linarith

/-- Infinitely-often consequence of Philipp's quantitative Borel--Cantelli asymptotic: under
1-indexed summable mixing coefficients `c` and divergent measure sum
`¬ Summable (fun n ↦ μ.real (E (n + 1)))`, almost every point belongs to infinitely many events
`E n`. -/
theorem ae_frequently_mem_of_philipp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : ℕ → Set Ω} (hE : ∀ n, 1 ≤ n → MeasurableSet (E n))
    {c : ℕ → ℝ} (hc_nn : ∀ k, 1 ≤ k → 0 ≤ c k) (hc_sum : Summable fun k : ℕ ↦ c (k + 1))
    (hmix : ∀ ⦃l n : ℕ⦄, 1 ≤ l → l < n →
      μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) + μ.real (E n) * c (n - l))
    (hdiv : ¬ Summable fun n : ℕ ↦ μ.real (E (n + 1))) :
    ∀ᵐ ω ∂μ, ∃ᶠ n : ℕ in atTop, ω ∈ E n := by
  have hphil := ProbabilityTheory.ae_exists_forall_abs_sum_Icc_sub_le_of_philipp
    hE (zeroAtZero_nonneg hc_nn) (summable_zeroAtZero hc_sum) (mix_zeroAtZero hmix)
    (fun hs ↦ hdiv ((_root_.summable_nat_add_iff 1).mpr hs)) one_pos
  have hphi_tend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, μ.real (E n)) atTop atTop :=
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ measureReal_nonneg).mp hdiv).congr
      fun N ↦ (sum_Icc_one_eq_sum_range _ N).symm
  filter_upwards [hphil] with ω ⟨C, _, hC⟩
  by_contra hnot
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (not_frequently.mp hnot)
  let B : ℝ := ∑ n ∈ Finset.Icc 1 N₀, (E n).indicator (1 : Ω → ℝ) ω
  have hS_const : ∀ N ≥ N₀, (∑ n ∈ Finset.Icc 1 N, (E n).indicator (1 : Ω → ℝ) ω) = B := by
    intro N hN; symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hN) fun n hn hn_not ↦ ?_
    simp only [Finset.mem_Icc] at hn hn_not
    exact Set.indicator_of_notMem (hN₀ n (by omega)) _
  have hlim : Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.Icc 1 N, μ.real (E n)) -
        C * (∑ n ∈ Finset.Icc 1 N, μ.real (E n)) ^ (1 / 2 : ℝ) *
          (Real.log (∑ n ∈ Finset.Icc 1 N, μ.real (E n))) ^ ((3 / 2 : ℝ) + 1)) atTop atTop := by
    simp_rw [show ((3 / 2 : ℝ) + 1) = (5 / 2 : ℝ) by norm_num]
    exact (tendsto_sub_mul_rpow_half_mul_log_rpow_atTop C).comp hphi_tend
  obtain ⟨N, hN_ge, hN_bound, hN_gt⟩ :=
    ((eventually_ge_atTop N₀).and (hC.and (hlim.eventually_gt_atTop B))).exists
  rw [hS_const N hN_ge] at hN_bound
  linarith [(le_abs_self ((∑ n ∈ Finset.Icc 1 N, μ.real (E n)) - B)).trans_eq (abs_sub_comm _ _)]

private lemma exists_sum_Icc_indicator_ge_of_frequently {Ω : Type*} {E : ℕ → Set Ω} {ω : Ω}
    (hfreq : ∃ᶠ n : ℕ in atTop, ω ∈ E n) (N₁ m : ℕ) :
    ∃ N ≥ N₁, (m : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (E n).indicator (1 : Ω → ℝ) ω := by
  induction m with
  | zero =>
    refine ⟨N₁, le_rfl, ?_⟩
    rw [Nat.cast_zero]
    exact Finset.sum_nonneg fun n _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  | succ m ih =>
    obtain ⟨N, hN_ge, hN_sum⟩ := ih
    obtain ⟨n', hn'_ge, hn'_mem⟩ := (frequently_atTop.mp hfreq) (max (N + 1) 1)
    refine ⟨n', hN_ge.trans (by omega), ?_⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_of_max_le_right hn'_ge, le_rfl⟩)]
    have hind_one : (E n').indicator (1 : Ω → ℝ) ω = 1 := by simp [Set.indicator_of_mem hn'_mem]
    have hsub : Finset.Icc 1 N ⊆ (Finset.Icc 1 n').erase n' := fun j hj ↦ by
      simp only [Finset.mem_Icc, Finset.mem_erase] at hj ⊢
      have := le_of_max_le_left hn'_ge; exact ⟨by omega, hj.1, by omega⟩
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun j ↦ (E j).indicator (1 : Ω → ℝ) ω) hsub
      (fun j _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    rw [hind_one]; push_cast; linarith

/-- Finitely-often consequence deduced directly from the unconditional quantitative Borel--Cantelli
asymptotic `ae_isBigO_sum_Icc_sub_add_one_of_philipp`: when `Summable (fun n ↦ μ.real (E (n + 1)))`
holds, boundedness of `φ(N)` together with the `IsBigO` bound forces `A(N, ω)` to remain bounded,
so almost every `ω` belongs to only finitely many events `E n`. -/
theorem ae_eventually_notMem_of_philipp_summable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : ℕ → Set Ω} (hE : ∀ n, 1 ≤ n → MeasurableSet (E n))
    {c : ℕ → ℝ} (hc_nn : ∀ k, 1 ≤ k → 0 ≤ c k) (hc_sum : Summable fun k : ℕ ↦ c (k + 1))
    (hmix : ∀ ⦃l n : ℕ⦄, 1 ≤ l → l < n →
      μ.real (E n ∩ E l) ≤ μ.real (E n) * μ.real (E l) + μ.real (E n) * c (n - l))
    (hsum : Summable fun n : ℕ ↦ μ.real (E (n + 1))) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ω ∉ E n := by
  let phi : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.Icc 1 N, μ.real (E n)
  let T : ℝ := ∑' k : ℕ, μ.real (E (k + 1))
  have hT_nn : 0 ≤ T := tsum_nonneg fun _ ↦ measureReal_nonneg
  have hphi_nn : ∀ N : ℕ, 0 ≤ phi N := fun N ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  have hphi_le_T : ∀ N : ℕ, phi N ≤ T := fun N ↦ by
    dsimp only [phi, T]; rw [sum_Icc_one_eq_sum_range]
    exact hsum.sum_le_tsum (Finset.range N) (fun _ _ ↦ measureReal_nonneg)
  let K : ℝ := T ^ (1 / 2 : ℝ) * (Real.log (T + 2)) ^ (5 / 2 : ℝ) + 1
  have hg_le_K : ∀ N : ℕ,
      (phi N) ^ (1 / 2 : ℝ) * (Real.log (phi N + 2)) ^ ((3 / 2 : ℝ) + 1) + 1 ≤ K := by
    intro N; rw [show ((3 / 2 : ℝ) + 1) = (5 / 2 : ℝ) by norm_num]
    have hphi2_pos : 0 < phi N + 2 := by linarith [hphi_nn N]
    have hlog_pos : 0 < Real.log (phi N + 2) := Real.log_pos (by linarith [hphi_nn N])
    have h1 := Real.rpow_le_rpow (hphi_nn N) (hphi_le_T N) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hlog_le : Real.log (phi N + 2) ≤ Real.log (T + 2) :=
      Real.log_le_log hphi2_pos (by linarith [hphi_le_T N])
    have h2 := Real.rpow_le_rpow hlog_pos.le hlog_le (by norm_num : (0 : ℝ) ≤ 5 / 2)
    dsimp only [K]
    linarith [mul_le_mul h1 h2 (Real.rpow_nonneg hlog_pos.le _) (Real.rpow_nonneg hT_nn _)]
  filter_upwards [ae_isBigO_sum_Icc_sub_add_one_of_philipp hE hc_nn hc_sum hmix one_pos]
    with ω hω
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hω
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hC
  by_contra hnot
  have hfreq : ∃ᶠ n : ℕ in atTop, ω ∈ E n := by
    simpa only [not_eventually, Classical.not_not] using hnot
  let M : ℕ := ⌊T + |C| * K⌋₊ + 1
  obtain ⟨N, hN_ge, hN_sum⟩ := exists_sum_Icc_indicator_ge_of_frequently hfreq N₁ M
  have hbound := hN₁ N hN_ge
  have hg_pos : 0 ≤ (phi N) ^ (1 / 2 : ℝ) * (Real.log (phi N + 2)) ^ ((3 / 2 : ℝ) + 1) + 1 := by
    have hlog_pos : 0 < Real.log (phi N + 2) := Real.log_pos (by linarith [hphi_nn N])
    positivity [hphi_nn N]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hg_pos] at hbound
  have hC_le : C * ((phi N) ^ (1 / 2 : ℝ) * (Real.log (phi N + 2)) ^ ((3 / 2 : ℝ) + 1) + 1) ≤
      |C| * K :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) hg_pos).trans
      (mul_le_mul_of_nonneg_left (hg_le_K N) (abs_nonneg C))
  have hM_gt : T + |C| * K < (M : ℝ) := by dsimp only [M]; push_cast; exact Nat.lt_floor_add_one _
  linarith [(le_abs_self _).trans hbound, hphi_le_T N]

end PhilippBorelCantelli

/-! ### 2. Iterated Logarithm $\liminf$ Law -/

section IteratedLogarithmLiminf

private noncomputable def iterLogThreshold (m n : ℕ) : ℝ :=
  (n : ℝ) / (Real.log (Real.log (n : ℝ)) * Real.log (1 + (thetaParam m) ^ 2))

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) ≤ (Real.exp (1 / 6 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have hexp_pos := Real.exp_pos (1 / 6 : ℝ)
  have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    have hmul := mul_le_mul_of_nonneg_right h1 hexp_pos.le
    rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul; linarith
  have hpow : Real.exp 1 ≤ (6 / 5 : ℝ) ^ 6 := by
    rw [show Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 by rw [← Real.exp_nat_mul]; norm_num]
    exact pow_le_pow_left₀ hexp_pos.le h2 6
  linarith [show (6 / 5 : ℝ) ^ 6 < 3 by norm_num]

private lemma two_lt_log_sixteen : (2 : ℝ) < Real.log 16 := by
  have hexp2 : Real.exp 2 < 16 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [exp_one_lt_three, Real.exp_pos 1]
  rw [← Real.log_exp 2]; exact Real.log_lt_log (Real.exp_pos 2) hexp2

private lemma one_lt_log_log_twentySeven : (1 : ℝ) < Real.log (Real.log 27) := by
  have hexp3 : Real.exp 3 < 27 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    nlinarith [exp_one_lt_three, Real.exp_pos 1]
  have hlog3 : (3 : ℝ) < Real.log 27 :=
    (Real.log_exp 3).symm ▸ Real.log_lt_log (Real.exp_pos 3) hexp3
  rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (exp_one_lt_three.trans hlog3)

private lemma log_log_pos_of_sixteen_le {n : ℕ} (hn : 16 ≤ n) :
    0 < Real.log (Real.log (n : ℝ)) := by
  have h16 : (16 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  exact Real.log_pos (by linarith [two_lt_log_sixteen.trans_le (Real.log_le_log (by norm_num) h16)])

private lemma iterLogThreshold_pos {m n : ℕ} (hm : 1 ≤ m) (hn : 16 ≤ n) :
    0 < iterLogThreshold m n := by
  have hloglog := log_log_pos_of_sixteen_le hn
  have hden := log_one_add_thetaParam_sq_pos hm
  dsimp only [iterLogThreshold]; positivity

private lemma iterLogThreshold_mono {m N₁ N₂ : ℕ} (hm : 1 ≤ m) (hN₁ : 27 ≤ N₁) (hN : N₁ ≤ N₂) :
    iterLogThreshold m N₁ ≤ iterLogThreshold m N₂ := by
  have hu_ge : (27 : ℝ) ≤ (N₁ : ℝ) := Nat.cast_le.mpr hN₁
  have huv : (N₁ : ℝ) ≤ (N₂ : ℝ) := Nat.cast_le.mpr hN
  have hu_pos : (0 : ℝ) < (N₁ : ℝ) := by positivity
  have hlog_u_gt2 : (2 : ℝ) < Real.log (N₁ : ℝ) :=
    two_lt_log_sixteen.trans_le (Real.log_le_log (by norm_num) (by linarith))
  have hlog_u_pos : 0 < Real.log (N₁ : ℝ) := by linarith
  have hlog_v_pos : 0 < Real.log (N₂ : ℝ) := Real.log_pos (by linarith)
  have hloglog_u_gt1 : (1 : ℝ) < Real.log (Real.log (N₁ : ℝ)) :=
    one_lt_log_log_twentySeven.trans_le
      (Real.log_le_log (by positivity) (Real.log_le_log (by norm_num) hu_ge))
  have hloglog_u_pos : 0 < Real.log (Real.log (N₁ : ℝ)) := zero_lt_one.trans hloglog_u_gt1
  have hloglog_v_pos : 0 < Real.log (Real.log (N₂ : ℝ)) := log_log_pos_of_sixteen_le (by omega)
  let t : ℝ := (N₂ : ℝ) / (N₁ : ℝ)
  have ht_ge1 : 1 ≤ t := (one_le_div hu_pos).mpr huv
  have ht_pos : 0 < t := zero_lt_one.trans_le ht_ge1
  have hlogv_le : Real.log (N₂ : ℝ) ≤ t * Real.log (N₁ : ℝ) := by
    rw [show (N₂ : ℝ) = t * (N₁ : ℝ) from (div_mul_cancel₀ _ hu_pos.ne').symm,
      Real.log_mul ht_pos.ne' hu_pos.ne']
    have hmul_t : t - 1 ≤ (t - 1) * Real.log (N₁ : ℝ) :=
      le_mul_of_one_le_right (sub_nonneg.mpr ht_ge1) (by linarith)
    linarith [Real.log_le_sub_one_of_pos ht_pos]
  have hloglogv_le : Real.log (Real.log (N₂ : ℝ)) ≤ (t - 1) + Real.log (Real.log (N₁ : ℝ)) := by
    have h1 := (Real.log_le_log hlog_v_pos hlogv_le).trans_eq
      (Real.log_mul ht_pos.ne' hlog_u_pos.ne')
    linarith [Real.log_le_sub_one_of_pos ht_pos]
  have hcross : (N₁ : ℝ) * Real.log (Real.log (N₂ : ℝ)) ≤
      (N₂ : ℝ) * Real.log (Real.log (N₁ : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hloglogv_le hu_pos.le
    have hut : (N₁ : ℝ) * (t - 1) = (N₂ : ℝ) - (N₁ : ℝ) := by
      dsimp only [t]; field_simp [hu_pos.ne']
    have h2 : (N₂ : ℝ) - (N₁ : ℝ) ≤ ((N₂ : ℝ) - (N₁ : ℝ)) * Real.log (Real.log (N₁ : ℝ)) :=
      le_mul_of_one_le_right (sub_nonneg.mpr huv) hloglog_u_gt1.le
    linarith [show (N₁ : ℝ) * ((t - 1) + Real.log (Real.log (N₁ : ℝ))) =
      (N₁ : ℝ) * (t - 1) + (N₁ : ℝ) * Real.log (Real.log (N₁ : ℝ)) by ring]
  have hden_pos := log_one_add_thetaParam_sq_pos hm
  dsimp only [iterLogThreshold]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

private lemma sixteen_le_pow_two_mul_succ {k : ℕ} (hk : 2 ≤ k) :
    16 ≤ k ^ (2 * (k + 1)) := by
  calc 16 = 2 ^ 4 := by norm_num
    _ ≤ k ^ 4 := Nat.pow_le_pow_left hk 4
    _ ≤ k ^ (2 * (k + 1)) := Nat.pow_le_pow_right (by omega) (by omega)

private lemma log_two_mul_succ_mul_log_le_rpow_half {k : ℕ} (hk : 2 ≤ k) :
    Real.log (2 * ((k : ℝ) + 1) * Real.log (k : ℝ)) ≤ 8 * (k : ℝ) ^ (1 / 2 : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge_two : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hlogk : Real.log (k : ℝ) ≤ (k : ℝ) :=
    (Real.log_le_sub_one_of_pos hk_pos).trans (sub_le_self _ zero_le_one)
  have harg_pos : 0 < 2 * ((k : ℝ) + 1) * Real.log (k : ℝ) := by
    have := Real.log_pos (by linarith : (1 : ℝ) < (k : ℝ)); positivity
  have harg_le : 2 * ((k : ℝ) + 1) * Real.log (k : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by
    calc 2 * ((k : ℝ) + 1) * Real.log (k : ℝ)
        ≤ 2 * (2 * (k : ℝ)) * (k : ℝ) := by gcongr; linarith
      _ = 4 * (k : ℝ) ^ 2 := by ring
  have h1 : Real.log ((2 * ((k : ℝ) + 1) * Real.log (k : ℝ)) ^ (1 / 4 : ℝ)) ≤
      (2 * ((k : ℝ) + 1) * Real.log (k : ℝ)) ^ (1 / 4 : ℝ) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos harg_pos _)).trans (sub_le_self _ zero_le_one)
  rw [Real.log_rpow harg_pos] at h1
  have h4 : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    calc (4 : ℝ) ^ (1 / 4 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num
  have h2 : (2 * ((k : ℝ) + 1) * Real.log (k : ℝ)) ^ (1 / 4 : ℝ) ≤ 2 * (k : ℝ) ^ (1 / 2 : ℝ) := by
    calc (2 * ((k : ℝ) + 1) * Real.log (k : ℝ)) ^ (1 / 4 : ℝ)
        ≤ (4 * (k : ℝ) ^ 2) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow harg_pos.le harg_le (by norm_num)
      _ = (4 : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast,
            ← Real.rpow_mul hk_pos.le]; norm_num
      _ ≤ 2 * (k : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hk_pos.le _)
  linarith

private lemma nat_pow_add_succ_mul_le_succ_pow (a m : ℕ) :
    a ^ (m + 1) + (m + 1) * a ^ m ≤ (a + 1) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ r ih =>
    have hmul := Nat.mul_le_mul_left (a + 1) ih
    have hexp : (a + 1) * (a ^ (r + 1) + (r + 1) * a ^ r) =
        (a ^ (r + 2) + (r + 2) * a ^ (r + 1)) + (r + 1) * a ^ r := by ring
    exact (hexp ▸ Nat.le_add_right _ _).trans (hmul.trans_eq (pow_succ' (a + 1) (r + 1)).symm)

private lemma window_gap_ge {l k : ℕ} (hl : 2 ≤ l) (hlk : l < k) :
    k - l ≤ k ^ (2 * k) + 1 - (l ^ (2 * l) + l ^ (2 * (l + 1))) := by
  have hl_le : l ≤ k - 1 := by omega
  have h1 : l ^ (2 * l) ≤ (k - 1) ^ (2 * (k - 1)) :=
    (Nat.pow_le_pow_left hl_le _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : l ^ (2 * (l + 1)) ≤ (k - 1) ^ (2 * k) :=
    (Nat.pow_le_pow_left hl_le _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hbern : (k - 1) ^ (2 * k) + (2 * k) * (k - 1) ^ (2 * k - 1) ≤ k ^ (2 * k) := by
    have h := nat_pow_add_succ_mul_le_succ_pow (k - 1) (2 * k - 1)
    rwa [show (2 * k - 1) + 1 = 2 * k by omega, show (k - 1) + 1 = k by omega] at h
  have h4 : (k - 1) ^ (2 * (k - 1)) + k ≤ (2 * k) * (k - 1) ^ (2 * k - 1) := by
    have hpow_step : (k - 1) ^ (2 * (k - 1)) ≤ (k - 1) ^ (2 * k - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hk_le_pow : k ≤ k * (k - 1) ^ (2 * k - 1) :=
      Nat.le_mul_of_pos_right k (Nat.pow_pos (by omega))
    have hsplit : (2 * k) * (k - 1) ^ (2 * k - 1) =
        k * (k - 1) ^ (2 * k - 1) + k * (k - 1) ^ (2 * k - 1) := by ring
    have hk_mul : (k - 1) ^ (2 * (k - 1)) ≤ k * (k - 1) ^ (2 * k - 1) :=
      hpow_step.trans (Nat.le_mul_of_pos_left _ (by omega))
    omega
  omega

private lemma measurableSet_thetaMaxWindowDigit_le (m M N : ℕ) (c : ℝ) :
    MeasurableSet {x : ℝ | (thetaMaxWindowDigit m M N x : ℝ) ≤ c} :=
  measurableSet_le ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
    (measurable_thetaMaxWindowDigit m M N)) measurable_const

private lemma setOf_thetaMaxWindowDigit_le_eq (m M N : ℕ) (c : ℝ) :
    {x : ℝ | (thetaMaxWindowDigit m M N x : ℝ) ≤ c} =
      (if (0 : ℝ) ≤ c then Set.univ else ∅) ∩
        ⋂ n ∈ Finset.Ioc M (M + N), {x : ℝ | (thetaDigit m x n : ℝ) ≤ c} := by
  ext x; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
  refine ⟨fun hx ↦ ⟨?_, fun n hn ↦ ?_⟩, fun ⟨hc0, hall⟩ ↦ ?_⟩
  · simp [((Nat.cast_nonneg _).trans hx)]
  · have hle : thetaDigit m x n ≤ thetaMaxWindowDigit m M N x := by
      rw [thetaMaxWindowDigit_def]; exact Finset.le_sup (f := fun k ↦ thetaDigit m x k) hn
    exact (Nat.cast_le.mpr hle).trans hx
  · have hc0' : (0 : ℝ) ≤ c := by by_contra h; simp [h] at hc0
    have hsup : thetaMaxWindowDigit m M N x ≤ ⌊c⌋₊ := by
      rw [thetaMaxWindowDigit_def]
      exact Finset.sup_le fun n hn ↦ (Nat.le_floor_iff hc0').mpr (hall n hn)
    exact (Nat.cast_le.mpr hsup).trans (Nat.floor_le hc0')

private lemma measurableSet_if_const {α : Type*} (m : MeasurableSpace α) (c : ℝ) :
    MeasurableSet[m] (if (0 : ℝ) ≤ c then (Set.univ : Set α) else ∅) := by
  split_ifs <;> [exact @MeasurableSet.univ α m; exact @MeasurableSet.empty α m]

private lemma measurableSet_thetaMaxWindowDigit_le_past (m M N : ℕ) (c : ℝ) :
    MeasurableSet[thetaPastSigma m (M + N)] {x : ℝ | (thetaMaxWindowDigit m M N x : ℝ) ≤ c} := by
  rw [setOf_thetaMaxWindowDigit_le_eq]
  refine MeasurableSet.inter (m := thetaPastSigma m (M + N))
    (measurableSet_if_const (thetaPastSigma m (M + N)) c)
    (Finset.measurableSet_biInter (m := thetaPastSigma m (M + N)) (Finset.Ioc M (M + N))
      fun n hn ↦ ?_)
  simp only [Finset.mem_Ioc] at hn
  have hlt : n - 1 < M + N := by omega
  have hidx : (⟨n - 1, hlt⟩ : Fin (M + N)).1 + 1 = n := by dsimp only; omega
  have hcast : Measurable[thetaPastSigma m (M + N)] (fun x : ℝ ↦ (thetaDigit m x n : ℝ)) := by
    rw [← hidx]
    exact measurable_iff_comap_le.mpr (le_iSup (fun i : Fin (M + N) ↦
      MeasurableSpace.comap (fun x : ℝ ↦ (thetaDigit m x (i.1 + 1) : ℝ)) inferInstance)
      ⟨n - 1, hlt⟩)
  exact measurableSet_le (mδ := thetaPastSigma m (M + N)) hcast measurable_const

private lemma measurableSet_thetaMaxWindowDigit_le_future (m M N : ℕ) (c : ℝ) :
    MeasurableSet[thetaFutureSigma m (M + 1)] {x : ℝ | (thetaMaxWindowDigit m M N x : ℝ) ≤ c} := by
  rw [setOf_thetaMaxWindowDigit_le_eq]
  refine MeasurableSet.inter (m := thetaFutureSigma m (M + 1))
    (measurableSet_if_const (thetaFutureSigma m (M + 1)) c)
    (Finset.measurableSet_biInter (m := thetaFutureSigma m (M + 1)) (Finset.Ioc M (M + N))
      fun n hn ↦ ?_)
  simp only [Finset.mem_Ioc] at hn
  have hidx : (M + 1) + (n - (M + 1)) = n := by omega
  have hcast : Measurable[thetaFutureSigma m (M + 1)] (fun x : ℝ ↦ (thetaDigit m x n : ℝ)) := by
    rw [← hidx]
    exact measurable_iff_comap_le.mpr (le_iSup (fun j : ℕ ↦
      MeasurableSpace.comap (fun x : ℝ ↦ (thetaDigit m x ((M + 1) + j) : ℝ)) inferInstance)
      (n - (M + 1)))
  exact measurableSet_le (mδ := thetaFutureSigma m (M + 1)) hcast measurable_const

private lemma thetaMaxDigit_add_le_max {m M N : ℕ} {x : ℝ} :
    thetaMaxDigit m (M + N) x ≤ max (thetaMaxDigit m M x) (thetaMaxWindowDigit m M N x) := by
  rw [thetaMaxDigit_def, thetaMaxDigit_def, thetaMaxWindowDigit_def]
  refine Finset.sup_le fun n hn ↦ ?_
  simp only [Finset.mem_Icc] at hn
  by_cases hnM : n ≤ M
  · exact le_trans (Finset.le_sup (Finset.mem_Icc.mpr ⟨hn.1, hnM⟩)) (le_max_left _ _)
  · exact le_trans (Finset.le_sup (f := thetaDigit m x) (Finset.mem_Ioc.mpr ⟨by omega, hn.2⟩))
      (le_max_right _ _)

private noncomputable def iterLogEventE (m k : ℕ) : Set ℝ :=
  if k ≤ 1 then ∅
  else {x : ℝ | (thetaMaxWindowDigit m (k ^ (2 * k)) (k ^ (2 * (k + 1))) x : ℝ) ≤
    iterLogThreshold m (k ^ (2 * (k + 1)))}

private lemma measurableSet_iterLogEventE (m k : ℕ) : MeasurableSet (iterLogEventE m k) := by
  dsimp only [iterLogEventE]; split_ifs
  · exact MeasurableSet.empty
  · exact measurableSet_thetaMaxWindowDigit_le _ _ _ _

private lemma thetaGaussMeasure_real_iterLogEventE {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    (thetaGaussMeasure m).real (iterLogEventE m k) =
      (thetaGaussMeasure m).real {x ∈ thetaIrrationalSet m |
        (thetaMaxDigit m (k ^ (2 * (k + 1))) x : ℝ) ≤ iterLogThreshold m (k ^ (2 * (k + 1)))} := by
  dsimp only [iterLogEventE]; rw [ite_eq_right_iff.mpr (by omega)]
  have hcomp : {x : ℝ | (thetaMaxWindowDigit m (k ^ (2 * k)) (k ^ (2 * (k + 1))) x : ℝ) ≤
      iterLogThreshold m (k ^ (2 * (k + 1)))} =
      (thetaMap m)^[k ^ (2 * k)] ⁻¹' {x : ℝ | (thetaMaxDigit m (k ^ (2 * (k + 1))) x : ℝ) ≤
        iterLogThreshold m (k ^ (2 * (k + 1)))} := by
    ext x; simp only [mem_ofPred_eq, mem_preimage, thetaMaxWindowDigit_eq_comp_iterate]
  rw [hcomp]
  have hmp := (measurePreserving_thetaMap hm).iterate (k ^ (2 * k))
  have hmeas_d : MeasurableSet {x : ℝ | (thetaMaxDigit m (k ^ (2 * (k + 1))) x : ℝ) ≤
      iterLogThreshold m (k ^ (2 * (k + 1)))} :=
    measurableSet_le ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (measurable_thetaMaxDigit m _)) measurable_const
  rw [measureReal_def, hmp.measure_preimage hmeas_d.nullMeasurableSet, ← measureReal_def,
    thetaGaussMeasure_real_inter_thetaIrrationalSet_eq hm]

private lemma eventually_lower_iterLogEventE {m : ℕ} (hm : 1 ≤ m) :
    ∀ᶠ k : ℕ in atTop,
      (1 / 8 : ℝ) * (1 / ((k : ℝ) * Real.log (k : ℝ))) ≤
        (thetaGaussMeasure m).real (iterLogEventE m k) := by
  have hP := isProbabilityMeasure_thetaGaussMeasure hm
  obtain ⟨C, hC_pos, hC⟩ := thetaGaussMeasure_real_thetaMaxDigit_lt_sub_rpow_half_le
  have h_ev : ∀ᶠ k : ℕ in atTop, 8 * C * Real.log (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 2)).tendsto_div_nhds_zero
    have h0 : Tendsto (fun k : ℕ ↦ 8 * C * Real.log (k : ℝ) / (k : ℝ) ^ 2) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, Real.rpow_two, mul_div_assoc, mul_zero] using
        (h1.comp tendsto_natCast_atTop_atTop).const_mul (8 * C)
    filter_upwards [eventually_ge_atTop (2 : ℕ), h0.eventually (Iio_mem_nhds one_pos)]
      with k hk hlt
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    exact ((div_lt_one (by positivity)).mp hlt).le
  filter_upwards [eventually_ge_atTop (2 : ℕ), h_ev] with k hk hC_bound
  rw [thetaGaussMeasure_real_iterLogEventE hm hk]
  let Nk := k ^ (2 * (k + 1))
  have hNk16 : 16 ≤ Nk := sixteen_le_pow_two_mul_succ hk
  have hloglog_pos : 0 < Real.log (Real.log (Nk : ℝ)) := log_log_pos_of_sixteen_le hNk16
  let yk : ℝ := 1 / Real.log (Real.log (Nk : ℝ))
  have hyk_pos : 0 < yk := one_div_pos.mpr hloglog_pos
  have hthresh : iterLogThreshold m Nk = (Nk : ℝ) * yk / Real.log (1 + (thetaParam m) ^ 2) := by
    dsimp only [iterLogThreshold, yk]; field_simp [hloglog_pos.ne']
  have hsub_meas : (thetaGaussMeasure m).real
      {x ∈ thetaIrrationalSet m |
        (thetaMaxDigit m Nk x : ℝ) < (Nk : ℝ) * yk / Real.log (1 + (thetaParam m) ^ 2)} ≤
      (thetaGaussMeasure m).real
        {x ∈ thetaIrrationalSet m | (thetaMaxDigit m Nk x : ℝ) ≤ iterLogThreshold m Nk} :=
    measureReal_mono (fun x hx ↦ ⟨hx.1, hthresh ▸ hx.2.le⟩) (measure_ne_top _ _)
  have hrate := hC hm Nk (by omega) hyk_pos
  have hexp_eq : Real.exp (-1 / yk) = (Real.log (Nk : ℝ))⁻¹ := by
    have hneg : -1 / yk = -Real.log (Real.log (Nk : ℝ)) := by
      dsimp only [yk]; field_simp [hloglog_pos.ne']
    rw [hneg, Real.exp_neg, Real.exp_log (lt_trans zero_lt_one
      ((Real.log_pos_iff (by positivity)).mp hloglog_pos))]
  have hlogNk : Real.log (Nk : ℝ) = 2 * ((k : ℝ) + 1) * Real.log (k : ℝ) := by
    dsimp only [Nk]; push_cast; rw [Real.log_pow]; push_cast; ring
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hmain_ge : (1 / 4 : ℝ) * (1 / ((k : ℝ) * Real.log (k : ℝ))) ≤ Real.exp (-1 / yk) := by
    rw [hexp_eq, hlogNk]
    calc (1 / 4 : ℝ) * (1 / ((k : ℝ) * Real.log (k : ℝ)))
        = (4 * (k : ℝ) * Real.log (k : ℝ))⁻¹ := by field_simp
      _ ≤ (2 * ((k : ℝ) + 1) * Real.log (k : ℝ))⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
  have herr_le : C * (Nk : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (1 / 8 : ℝ) * (1 / ((k : ℝ) * Real.log (k : ℝ))) := by
    have hNk_rpow : (Nk : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (k : ℝ) ^ (-3 : ℝ) := by
      have hNk_eq : (Nk : ℝ) = (k : ℝ) ^ ((2 * (k + 1) : ℕ) : ℝ) := by
        dsimp only [Nk]; exact_mod_cast (Real.rpow_natCast (k : ℝ) (2 * (k + 1))).symm
      rw [hNk_eq, ← Real.rpow_mul hk_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hk_ge_one ?_
      push_cast; linarith [show (2 : ℝ) ≤ (k : ℝ) from Nat.cast_le.mpr hk]
    calc C * (Nk : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ C * (k : ℝ) ^ (-3 : ℝ) := mul_le_mul_of_nonneg_left hNk_rpow hC_pos.le
      _ = C / (k : ℝ) ^ 3 := by
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hk_pos.le,
            Real.rpow_natCast, div_eq_mul_inv]
      _ ≤ (1 / 8 : ℝ) * (1 / ((k : ℝ) * Real.log (k : ℝ))) := by
          rw [div_le_iff₀ (by positivity)]
          calc C ≤ (k : ℝ) ^ 2 / (8 * Real.log (k : ℝ)) :=
                (le_div_iff₀ (by positivity)).mpr (by linarith)
            _ = (1 / 8 : ℝ) * (1 / ((k : ℝ) * Real.log (k : ℝ))) * (k : ℝ) ^ 3 := by
                field_simp [hk_pos.ne', hlogk_pos.ne']
  linarith [((le_abs_self _).trans_eq (abs_sub_comm _ _)).trans hrate]

private lemma ae_frequently_iterLogEventE {m : ℕ} (hm : 1 ≤ m) :
    ∀ᵐ x ∂thetaGaussMeasure m, ∃ᶠ k : ℕ in atTop, x ∈ iterLogEventE m k := by
  have hP := isProbabilityMeasure_thetaGaussMeasure hm
  have hE_div : ¬ Summable (fun k : ℕ ↦ (thetaGaussMeasure m).real (iterLogEventE m (k + 1))) := by
    intro hs1
    let gE : ℕ → ℝ := fun k ↦ (thetaGaussMeasure m).real (iterLogEventE m k)
    have hs := (_root_.summable_nat_add_iff (f := gE) 1).mp hs1
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (eventually_lower_iterLogEventE hm)
    have hs_shift := (_root_.summable_nat_add_iff (f := gE) K₀).mpr hs
    have hs_dom : Summable (fun j : ℕ ↦
        (1 / 8 : ℝ) * (1 / (((j + K₀ : ℕ) : ℝ) * Real.log ((j + K₀ : ℕ) : ℝ)))) :=
      Summable.of_nonneg_of_le (fun j ↦ by
          by_cases h0 : j + K₀ = 0
          · simp [h0]
          · have := Real.log_nonneg (Nat.one_le_cast.mpr (by omega) : 1 ≤ ((j + K₀ : ℕ) : ℝ))
            positivity)
        (fun j ↦ hK₀ (j + K₀) (Nat.le_add_left K₀ j)) hs_shift
    let g0 : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) * Real.log (k : ℝ))
    have hs8 : Summable (fun j : ℕ ↦ g0 (j + K₀)) :=
      (hs_dom.mul_left 8).congr fun j ↦ by dsimp only [g0]; ring
    exact not_summable_one_div_nat_mul_log ((_root_.summable_nat_add_iff (f := g0) K₀).mp hs8)
  let c : ℕ → ℝ := fun r ↦ 28 * thetaPsiRateMax ^ (r - 1)
  have hc_nn : ∀ r, 1 ≤ r → 0 ≤ c r := fun r _ ↦ by
    dsimp only [c]; positivity [thetaPsiRateMax_pos.le]
  have hc_sum : Summable fun r : ℕ ↦ c (r + 1) := by
    simpa only [c, Nat.add_sub_cancel] using
      (summable_geometric_of_lt_one thetaPsiRateMax_pos.le thetaPsiRateMax_lt_one).mul_left 28
  have hE_mix : ∀ ⦃l k : ℕ⦄, 1 ≤ l → l < k →
      (thetaGaussMeasure m).real (iterLogEventE m k ∩ iterLogEventE m l) ≤
        (thetaGaussMeasure m).real (iterLogEventE m k) *
          (thetaGaussMeasure m).real (iterLogEventE m l) +
          (thetaGaussMeasure m).real (iterLogEventE m k) * c (k - l) := by
    intro l k hl1 hlk
    by_cases hl2 : l ≤ 1
    · have hEl : iterLogEventE m l = ∅ := by
        dsimp only [iterLogEventE]; exact ite_eq_left_iff.mpr fun h ↦ (h hl2).elim
      simp only [hEl, inter_empty, measureReal_empty, mul_zero, zero_add]
      exact mul_nonneg measureReal_nonneg (hc_nn (k - l) (by omega))
    · have hl_ge : 2 ≤ l := by omega
      have hEl_eq : iterLogEventE m l =
          {x : ℝ | (thetaMaxWindowDigit m (l ^ (2 * l)) (l ^ (2 * (l + 1))) x : ℝ) ≤
            iterLogThreshold m (l ^ (2 * (l + 1)))} := by
        dsimp only [iterLogEventE]; exact ite_eq_right_iff.mpr (by omega)
      have hEk_eq : iterLogEventE m k =
          {x : ℝ | (thetaMaxWindowDigit m (k ^ (2 * k)) (k ^ (2 * (k + 1))) x : ℝ) ≤
            iterLogThreshold m (k ^ (2 * (k + 1)))} := by
        dsimp only [iterLogEventE]; exact ite_eq_right_iff.mpr (by omega)
      let p := l ^ (2 * l) + l ^ (2 * (l + 1))
      let g := k ^ (2 * k) + 1 - p
      have hgap_ge : k - l ≤ g := window_gap_ge hl_ge hlk
      have hgap_pos : 1 ≤ g := le_trans (by omega : 1 ≤ k - l) hgap_ge
      have hp_pos : 1 ≤ p := Nat.le_add_right_of_le (Nat.one_le_pow _ _ (by omega))
      have hidx_eq : p + g = k ^ (2 * k) + 1 := by dsimp only [p, g]; omega
      have hmix_raw := thetaGaussMeasure_real_thetaPast_inter_thetaFuture_sub_le hm
        (k := p) (n := g) hp_pos hgap_pos
        (hEl_eq ▸ measurableSet_thetaMaxWindowDigit_le_past m _ _ _)
        (hidx_eq ▸ (hEk_eq ▸ measurableSet_thetaMaxWindowDigit_le_future m _ _ _))
      have hconst_eq : thetaPsiConst m * thetaRuelleRate m ^ g =
          28 * thetaRuelleRate m ^ (g - 1) := by
        conv_lhs => rw [thetaPsiConst_def, show g = (g - 1) + 1 by omega, pow_succ]
        field_simp [(thetaRuelleRate_pos hm).ne']
      have hrate_le : thetaRuelleRate m ^ (g - 1) ≤ thetaPsiRateMax ^ (k - l - 1) :=
        (pow_le_pow_left₀ (thetaRuelleRate_pos hm).le (thetaRuelleRate_le_thetaPsiRateMax hm)
          _).trans (pow_le_pow_of_le_one thetaPsiRateMax_pos.le thetaPsiRateMax_lt_one.le
            (Nat.sub_le_sub_right hgap_ge 1))
      rw [inter_comm]
      have habs := (le_abs_self _).trans hmix_raw
      rw [hconst_eq] at habs
      have h1 : 28 * thetaRuelleRate m ^ (g - 1) ≤ 28 * thetaPsiRateMax ^ (k - l - 1) :=
        mul_le_mul_of_nonneg_left hrate_le (by norm_num)
      have h3 := mul_le_mul h1 (measureReal_le_one (μ := thetaGaussMeasure m)
        (s := iterLogEventE m l)) measureReal_nonneg (by positivity [thetaPsiRateMax_pos.le])
      have h4 := mul_le_mul_of_nonneg_right h3
        (measureReal_nonneg (μ := thetaGaussMeasure m) (s := iterLogEventE m k))
      dsimp only [c]; linarith
  exact ae_frequently_mem_of_philipp (fun k _ ↦ measurableSet_iterLogEventE m k)
    hc_nn hc_sum hE_mix hE_div

private noncomputable def iterLogEventF (m k : ℕ) : Set ℝ :=
  if k ≤ 1 then ∅
  else {x ∈ thetaIrrationalSet m |
    iterLogThreshold m (k ^ (2 * (k + 1))) < (thetaMaxDigit m (k ^ (2 * k)) x : ℝ)}

private lemma thetaGaussMeasure_real_iterLogEventF_le {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    (thetaGaussMeasure m).real (iterLogEventF m k) ≤ 8 * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hP := isProbabilityMeasure_thetaGaussMeasure hm
  dsimp only [iterLogEventF]; rw [ite_eq_right_iff.mpr (by omega)]
  let Mk := k ^ (2 * k)
  let Nk := k ^ (2 * (k + 1))
  have hNk16 : 16 ≤ Nk := sixteen_le_pow_two_mul_succ hk
  have hsub : {x ∈ thetaIrrationalSet m |
      iterLogThreshold m Nk < (thetaMaxDigit m Mk x : ℝ)} ⊆
      ⋃ n ∈ Finset.Icc 1 Mk, {x ∈ thetaIrrationalSet m |
        Nat.ceil (iterLogThreshold m Nk) ≤ thetaDigit m x n} := by
    intro x ⟨hx_irr, hlt⟩
    rw [thetaMaxDigit_def] at hlt
    have hne : (Finset.Icc 1 Mk).Nonempty :=
      Finset.nonempty_Icc.mpr (Nat.one_le_pow _ _ (by omega))
    obtain ⟨n, hn_mem, hn_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 Mk) hne (thetaDigit m x)
    exact mem_iUnion₂.mpr ⟨n, hn_mem, hx_irr, hn_eq ▸ Nat.ceil_le.mpr hlt.le⟩
  have hunion_le := (measureReal_mono (μ := thetaGaussMeasure m) hsub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)
  have hterm_le : ∀ n ∈ Finset.Icc 1 Mk,
      (thetaGaussMeasure m).real
        {x ∈ thetaIrrationalSet m | Nat.ceil (iterLogThreshold m Nk) ≤ thetaDigit m x n} ≤
      Real.log (Real.log (Nk : ℝ)) / (Nk : ℝ) := by
    intro n hn; simp only [Finset.mem_Icc] at hn
    have hloglog_pos := log_log_pos_of_sixteen_le hNk16
    have hden_pos := log_one_add_thetaParam_sq_pos hm
    have hceil_ge : m ≤ Nat.ceil (iterLogThreshold m Nk) := by
      have hm_le_thresh : (m : ℝ) ≤ iterLogThreshold m Nk := by
        have h1 := natCast_mul_log_one_add_thetaParam_sq_le_one hm
        have hNk_pos : (0 : ℝ) < (Nk : ℝ) := by positivity
        have hlog_pos : 0 < Real.log (Nk : ℝ) := by
          have h16 : (16 : ℝ) ≤ (Nk : ℝ) := Nat.cast_le.mpr hNk16
          linarith [two_lt_log_sixteen.trans_le (Real.log_le_log (by norm_num) h16)]
        have hloglog_le : Real.log (Real.log (Nk : ℝ)) ≤ (Nk : ℝ) :=
          ((Real.log_le_sub_one_of_pos hlog_pos).trans (sub_le_self _ zero_le_one)).trans
            ((Real.log_le_sub_one_of_pos hNk_pos).trans (sub_le_self _ zero_le_one))
        dsimp only [iterLogThreshold]; rw [le_div_iff₀ (by positivity)]
        calc (m : ℝ) * (Real.log (Real.log (Nk : ℝ)) * Real.log (1 + (thetaParam m) ^ 2))
            = ((m : ℝ) * Real.log (1 + (thetaParam m) ^ 2)) *
                Real.log (Real.log (Nk : ℝ)) := by ring
          _ ≤ 1 * (Nk : ℝ) := by gcongr
          _ = (Nk : ℝ) := one_mul _
      exact Nat.cast_le.mp (hm_le_thresh.trans (Nat.le_ceil _))
    rw [thetaGaussMeasure_real_thetaDigit_ge hm hn.1 hceil_ge]
    refine (thetaDigitTailProb_le hm (by omega)).trans ?_
    have hceil_pos : (0 : ℝ) < (Nat.ceil (iterLogThreshold m Nk) : ℝ) := by
      have : 1 ≤ Nat.ceil (iterLogThreshold m Nk) := hm.trans hceil_ge
      positivity
    calc ((Nat.ceil (iterLogThreshold m Nk) : ℝ) * Real.log (1 + (thetaParam m) ^ 2))⁻¹
        ≤ (iterLogThreshold m Nk * Real.log (1 + (thetaParam m) ^ 2))⁻¹ :=
          inv_anti₀ (mul_pos (iterLogThreshold_pos hm hNk16) hden_pos)
            (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hden_pos.le)
      _ = Real.log (Real.log (Nk : ℝ)) / (Nk : ℝ) := by
          dsimp only [iterLogThreshold]
          field_simp [hden_pos.ne', (show (Nk : ℝ) ≠ 0 by positivity)]
  calc (thetaGaussMeasure m).real
        {x ∈ thetaIrrationalSet m | iterLogThreshold m Nk < (thetaMaxDigit m Mk x : ℝ)}
      ≤ ∑ _n ∈ Finset.Icc 1 Mk, (Real.log (Real.log (Nk : ℝ)) / (Nk : ℝ)) :=
        hunion_le.trans (Finset.sum_le_sum hterm_le)
    _ = (Mk : ℝ) * (Real.log (Real.log (Nk : ℝ)) / (Nk : ℝ)) := by simp [Nat.card_Icc]
    _ = Real.log (Real.log (Nk : ℝ)) / (k : ℝ) ^ 2 := by
        dsimp only [Mk, Nk]
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hpow_eq : ((k ^ (2 * (k + 1)) : ℕ) : ℝ) = ((k ^ (2 * k) : ℕ) : ℝ) * (k : ℝ) ^ 2 := by
          push_cast; rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
        rw [hpow_eq]; field_simp [hk_ne]
    _ ≤ (8 * (k : ℝ) ^ (1 / 2 : ℝ)) / (k : ℝ) ^ 2 := by
        have hlogNk : Real.log (Nk : ℝ) = 2 * ((k : ℝ) + 1) * Real.log (k : ℝ) := by
          dsimp only [Nk]; push_cast; rw [Real.log_pow]; push_cast; ring
        rw [hlogNk]; gcongr; exact log_two_mul_succ_mul_log_le_rpow_half hk
    _ = 8 * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_eq_mul_inv, ← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_neg hk_pos.le]
        ring_nf; rw [← Real.rpow_add hk_pos]; norm_num

private lemma ae_eventually_not_mem_iterLogEventF {m : ℕ} (hm : 1 ≤ m) :
    ∀ᵐ x ∂thetaGaussMeasure m, ∀ᶠ k : ℕ in atTop, x ∉ iterLogEventF m k := by
  have hP := isProbabilityMeasure_thetaGaussMeasure hm
  let gR : ℕ → ℝ := fun k ↦ 8 * (k : ℝ) ^ (-(3 / 2 : ℝ))
  have hs_rpow : Summable gR := by
    refine ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 8).congr
      fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk; simp [gR, Real.zero_rpow]
    · dsimp only [gR]; rw [Real.rpow_neg (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < (k : ℝ)).le]
  let gF : ℕ → ℝ := fun k ↦ (thetaGaussMeasure m).real (iterLogEventF m k)
  have hs_F2 : Summable (fun j : ℕ ↦ gF (j + 2)) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun j ↦ thetaGaussMeasure_real_iterLogEventF_le hm (by omega))
      ((_root_.summable_nat_add_iff (f := gR) 2).mpr hs_rpow)
  have hs_real : Summable (fun k : ℕ ↦ gF (k + 1)) :=
    (_root_.summable_nat_add_iff (f := gF) 1).mpr
      ((_root_.summable_nat_add_iff (f := gF) 2).mp hs_F2)
  exact ae_eventually_notMem_of_summable_measureReal hs_real

/-- Upper $\liminf$ bound for normalized partial maxima of $\theta$-digits: for
`(thetaGaussMeasure m)`-a.e. `x ∈ thetaIrrationalSet m`,
`(L_N(x) * log log N) / N ≤ 1 / log(1 + θ_m^2)` holds for infinitely many `N`. -/
theorem ae_frequently_thetaMaxDigit_mul_log_log_div_le {m : ℕ} (hm : 1 ≤ m) :
    ∀ᵐ x ∂thetaGaussMeasure m,
      x ∈ thetaIrrationalSet m ∧
        ∃ᶠ N : ℕ in atTop,
          (thetaMaxDigit m N x : ℝ) * Real.log (Real.log (N : ℝ)) / (N : ℝ) ≤
            1 / Real.log (1 + (thetaParam m) ^ 2) := by
  have hP := isProbabilityMeasure_thetaGaussMeasure hm
  have hae_irr : ∀ᵐ x ∂thetaGaussMeasure m, x ∈ thetaIrrationalSet m := by
    rw [ae_iff]; exact (prob_compl_eq_zero_iff (measurableSet_thetaIrrationalSet m)).mpr
      (thetaGaussMeasure_thetaIrrationalSet_eq_one hm)
  filter_upwards [hae_irr, ae_frequently_iterLogEventE hm, ae_eventually_not_mem_iterLogEventF hm]
    with x hx_irr hx_E hx_F
  refine ⟨hx_irr, ?_⟩
  have hfreq_k : ∃ᶠ k : ℕ in atTop,
      (thetaMaxDigit m (k ^ (2 * (k + 1))) x : ℝ) ≤ iterLogThreshold m (k ^ (2 * (k + 1))) := by
    refine (hx_E.and_eventually (hx_F.and (eventually_ge_atTop (2 : ℕ)))).mono
      fun k ⟨hEk, hFk, hk2⟩ ↦ ?_
    dsimp only [iterLogEventE] at hEk; rw [ite_eq_right_iff.mpr (by omega)] at hEk
    dsimp only [iterLogEventF] at hFk; rw [ite_eq_right_iff.mpr (by omega)] at hFk
    have hle_M : (thetaMaxDigit m (k ^ (2 * k)) x : ℝ) ≤
        iterLogThreshold m (k ^ (2 * (k + 1))) := by
      by_contra hlt; exact hFk ⟨hx_irr, not_le.mp hlt⟩
    have hcast : (thetaMaxDigit m (k ^ (2 * k) + k ^ (2 * (k + 1))) x : ℝ) ≤
        max (thetaMaxDigit m (k ^ (2 * k)) x : ℝ)
          (thetaMaxWindowDigit m (k ^ (2 * k)) (k ^ (2 * (k + 1))) x : ℝ) := by
      exact_mod_cast thetaMaxDigit_add_le_max (m := m) (M := k ^ (2 * k))
        (N := k ^ (2 * (k + 1))) (x := x)
    have hmono : (thetaMaxDigit m (k ^ (2 * (k + 1))) x : ℝ) ≤
        (thetaMaxDigit m (k ^ (2 * k) + k ^ (2 * (k + 1))) x : ℝ) := by
      exact_mod_cast thetaMaxDigit_mono x (Nat.le_add_left _ _)
    exact hmono.trans (hcast.trans (max_le hle_M hEk))
  rw [frequently_atTop] at hfreq_k ⊢
  intro N₀
  obtain ⟨k, hk_ge, hk_le⟩ := hfreq_k (max N₀ 2)
  have hk2 : 2 ≤ k := le_of_max_le_right hk_ge
  let Nk := k ^ (2 * (k + 1))
  have hNk16 : 16 ≤ Nk := sixteen_le_pow_two_mul_succ hk2
  have hNk_ge : N₀ ≤ Nk := (le_max_left N₀ 2).trans (hk_ge.trans
    ((pow_one k).symm ▸ Nat.pow_le_pow_right (by omega) (by omega)))
  refine ⟨Nk, hNk_ge, ?_⟩
  have hloglog_pos := log_log_pos_of_sixteen_le hNk16
  have hden_pos := log_one_add_thetaParam_sq_pos hm
  dsimp only [iterLogThreshold] at hk_le
  rw [le_div_iff₀ (by positivity)] at hk_le
  rw [div_le_div_iff₀ (by positivity) hden_pos]; linarith

private lemma ae_eventually_geom_subseq_gt {m : ℕ} (hm : 1 ≤ m) {b : ℝ} (hb1 : 1 < b) :
    ∀ᵐ x ∂thetaGaussMeasure m,
      ∀ᶠ k : ℕ in atTop,
        b⁻¹ ^ 2 * iterLogThreshold m ⌊b ^ (k + 1)⌋₊ < (thetaMaxDigit m ⌊b ^ k⌋₊ x : ℝ) := by
  have hP := isProbabilityMeasure_thetaGaussMeasure hm
  let G : ℕ → Set ℝ := fun k ↦
    {x ∈ thetaIrrationalSet m |
      (thetaMaxDigit m ⌊b ^ k⌋₊ x : ℝ) ≤ b⁻¹ ^ 2 * iterLogThreshold m ⌊b ^ (k + 1)⌋₊}
  have hb_pos : 0 < b := zero_lt_one.trans hb1
  have hpow_tend := tendsto_pow_atTop_atTop_of_one_lt hb1
  have hfloor_tend := tendsto_nat_floor_atTop.comp hpow_tend
  let a : ℝ := (1 + b) / 2
  have ha_pos : 0 < a := zero_lt_one.trans (by dsimp only [a]; linarith)
  let cb : ℝ := (1 + a) / 2
  have hcb_gt1 : 1 < cb := by dsimp only [cb, a]; linarith
  have hcb_lt_a : cb < a := by dsimp only [cb, a]; linarith
  have hcb_pos : 0 < cb := zero_lt_one.trans hcb_gt1
  obtain ⟨C, hC_pos, hC⟩ := thetaGaussMeasure_real_thetaMaxDigit_lt_sub_rpow_half_le
  have h_ev_ratio : ∀ᶠ k : ℕ in atTop,
      cb ≤ (a * b) * ((⌊b ^ k⌋₊ : ℝ) / (⌊b ^ (k + 1)⌋₊ : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1,
      hpow_tend.eventually (eventually_ge_atTop (a / (a - cb)))] with k _ hbk
    have hbk1_pos : 0 < b ^ (k + 1) := pow_pos hb_pos (k + 1)
    have hfl1_pos : (0 : ℝ) < (⌊b ^ (k + 1)⌋₊ : ℝ) := by
      have : 1 ≤ ⌊b ^ (k + 1)⌋₊ :=
        (Nat.le_floor_iff hbk1_pos.le).mpr (by exact_mod_cast one_le_pow₀ hb1.le)
      positivity
    rw [div_le_iff₀ (sub_pos.mpr hcb_lt_a)] at hbk
    rw [← div_le_iff₀' (mul_pos ha_pos hb_pos), le_div_iff₀ hfl1_pos]
    calc cb / (a * b) * (⌊b ^ (k + 1)⌋₊ : ℝ)
        ≤ cb / (a * b) * (b ^ (k + 1)) := by gcongr; exact Nat.floor_le hbk1_pos.le
      _ = cb * b ^ k / a := by rw [pow_succ]; field_simp [ha_pos.ne', hb_pos.ne']
      _ ≤ b ^ k - 1 := by rw [div_le_iff₀ ha_pos]; nlinarith
      _ ≤ (⌊b ^ k⌋₊ : ℝ) := (Nat.sub_one_lt_floor _).le
  have h_ev_floor_ge_pow : ∀ᶠ k : ℕ in atTop, b ^ k ≤ (⌊b ^ (k + 1)⌋₊ : ℝ) := by
    filter_upwards [hpow_tend.eventually (eventually_ge_atTop ((1 : ℝ) / (b - 1)))] with k hbk
    rw [div_le_iff₀ (sub_pos.mpr hb1)] at hbk
    nlinarith [(Nat.sub_one_lt_floor (b ^ (k + 1))).le, pow_succ' b k]
  have h_ev_floor_half : ∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) * b ^ k ≤ (⌊b ^ k⌋₊ : ℝ) := by
    filter_upwards [hpow_tend.eventually (eventually_ge_atTop (2 : ℝ))] with k hbk
    linarith [(Nat.sub_one_lt_floor (b ^ k)).le]
  have hlogb_pos : 0 < Real.log b := Real.log_pos hb1
  have h_ev_klogb : ∀ᶠ k : ℕ in atTop, 1 ≤ (k : ℝ) * Real.log b :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hlogb_pos).eventually (eventually_ge_atTop 1)
  let gMaj : ℕ → ℝ := fun k ↦
    (Real.log b) ^ (-cb) * (k : ℝ) ^ (-cb) + C * 2 ^ (1 / 2 : ℝ) * (b ^ (-(1 / 2 : ℝ))) ^ k
  have hG_ev_le : ∀ᶠ k : ℕ in atTop, (thetaGaussMeasure m).real (G k) ≤ gMaj k := by
    filter_upwards [eventually_ge_atTop 2, hfloor_tend.eventually (eventually_ge_atTop 16),
      (hfloor_tend.comp (tendsto_add_atTop_nat 1)).eventually (eventually_ge_atTop 16),
      h_ev_ratio, h_ev_floor_ge_pow, h_ev_floor_half, h_ev_klogb] with
        k hk2 hNk16 hNk1_16 hratio hfl_pow hfl_half hklogb
    let Nk := ⌊b ^ k⌋₊
    let Nk1 := ⌊b ^ (k + 1)⌋₊
    have hNk16' : 16 ≤ Nk := hNk16
    have hNk1_16' : 16 ≤ Nk1 := hNk1_16
    have hNk_pos : (0 : ℝ) < (Nk : ℝ) :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) (Nat.cast_le.mpr hNk16')
    have hNk1_pos : (0 : ℝ) < (Nk1 : ℝ) :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) (Nat.cast_le.mpr hNk1_16')
    have hloglog_pos := log_log_pos_of_sixteen_le hNk1_16'
    let yk : ℝ := (a * b)⁻¹ * (Nk1 : ℝ) / ((Nk : ℝ) * Real.log (Real.log (Nk1 : ℝ)))
    have hyk_pos : 0 < yk :=
      div_pos (mul_pos (inv_pos.mpr (mul_pos ha_pos hb_pos)) hNk1_pos) (mul_pos hNk_pos hloglog_pos)
    have hthresh : (a * b)⁻¹ * iterLogThreshold m Nk1 =
        (Nk : ℝ) * yk / Real.log (1 + (thetaParam m) ^ 2) := by
      dsimp only [iterLogThreshold, yk]; field_simp [hNk_pos.ne', hloglog_pos.ne']
    have hsub_meas : (thetaGaussMeasure m).real (G k) ≤
        (thetaGaussMeasure m).real
          {x ∈ thetaIrrationalSet m |
            (thetaMaxDigit m Nk x : ℝ) < (Nk : ℝ) * yk / Real.log (1 + (thetaParam m) ^ 2)} := by
      refine measureReal_mono (fun x hx ↦ ⟨hx.1, ?_⟩) (measure_ne_top _ _)
      rw [← hthresh]
      have hinv_lt : b⁻¹ ^ 2 < (a * b)⁻¹ := by
        rw [show b⁻¹ ^ 2 = (b * b)⁻¹ by ring]
        exact inv_strictAnti₀ (mul_pos ha_pos hb_pos) (by dsimp only [a]; nlinarith)
      exact lt_of_le_of_lt hx.2 (mul_lt_mul_of_pos_right hinv_lt (iterLogThreshold_pos hm hNk1_16'))
    have hrate := hC hm Nk (by have : 16 ≤ Nk := hNk16'; omega) hyk_pos
    have hexp_le : Real.exp (-1 / yk) ≤ (Real.log b) ^ (-cb) * (k : ℝ) ^ (-cb) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hinv_yk : 1 / yk =
          ((a * b) * ((Nk : ℝ) / (Nk1 : ℝ))) * Real.log (Real.log (Nk1 : ℝ)) := by
        dsimp only [yk]; field_simp [ha_pos.ne', hb_pos.ne', hNk1_pos.ne']
      have hlogNk1 : (k : ℝ) * Real.log b ≤ Real.log (Nk1 : ℝ) :=
        (Real.log_pow b k).symm.trans_le (Real.log_le_log (pow_pos hb_pos k) hfl_pow)
      have hloglog_ge : Real.log (k : ℝ) + Real.log (Real.log b) ≤
          Real.log (Real.log (Nk1 : ℝ)) :=
        (Real.log_mul hk_pos.ne' hlogb_pos.ne').symm.trans_le
          (Real.log_le_log (mul_pos hk_pos hlogb_pos) hlogNk1)
      have hsum_nn : 0 ≤ Real.log (k : ℝ) + Real.log (Real.log b) :=
        (Real.log_mul hk_pos.ne' hlogb_pos.ne') ▸ Real.log_nonneg hklogb
      have hprod_ge : cb * (Real.log (k : ℝ) + Real.log (Real.log b)) ≤ 1 / yk :=
        hinv_yk ▸ mul_le_mul hratio hloglog_ge hsum_nn (hcb_pos.le.trans hratio)
      have hneg_le : -1 / yk ≤ -cb * Real.log (Real.log b) + -cb * Real.log (k : ℝ) := by
        rw [neg_div]; linarith
      calc Real.exp (-1 / yk)
          ≤ Real.exp (-cb * Real.log (Real.log b) + -cb * Real.log (k : ℝ)) :=
            Real.exp_le_exp.mpr hneg_le
        _ = Real.exp (Real.log (Real.log b) * (-cb)) *
              Real.exp (Real.log (k : ℝ) * (-cb)) := by rw [Real.exp_add]; ring_nf
        _ = (Real.log b) ^ (-cb) * (k : ℝ) ^ (-cb) := by
            rw [← Real.rpow_def_of_pos hlogb_pos, ← Real.rpow_def_of_pos hk_pos]
    have herr_le : C * (Nk : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        C * 2 ^ (1 / 2 : ℝ) * (b ^ (-(1 / 2 : ℝ))) ^ k := by
      have hrpow_le := Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) (pow_pos hb_pos k))
        hfl_half (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have hrpow_eq : ((1 / 2 : ℝ) * b ^ k) ^ (-(1 / 2 : ℝ)) =
          2 ^ (1 / 2 : ℝ) * (b ^ (-(1 / 2 : ℝ))) ^ k := by
        rw [Real.mul_rpow (by norm_num) (pow_nonneg hb_pos.le k),
          show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num), neg_neg, ← Real.rpow_natCast b k,
          ← Real.rpow_mul hb_pos.le, mul_comm (k : ℝ), Real.rpow_mul hb_pos.le, Real.rpow_natCast]
      rw [hrpow_eq] at hrpow_le
      linarith [mul_le_mul_of_nonneg_left hrpow_le hC_pos.le]
    dsimp only [gMaj]; linarith [(le_abs_self _).trans hrate]
  have hs1 : Summable (fun k : ℕ ↦ (Real.log b) ^ (-cb) * (k : ℝ) ^ (-cb)) := by
    refine ((Real.summable_nat_rpow_inv.mpr hcb_gt1).mul_left ((Real.log b) ^ (-cb))).congr
      fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk; simp [Real.zero_rpow hcb_pos.ne', Real.zero_rpow (neg_ne_zero.mpr hcb_pos.ne')]
    · rw [Real.rpow_neg (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < (k : ℝ)).le]
  have hs2 : Summable (fun k : ℕ ↦ C * 2 ^ (1 / 2 : ℝ) * (b ^ (-(1 / 2 : ℝ))) ^ k) :=
    (summable_geometric_of_lt_one (Real.rpow_nonneg hb_pos.le _)
      (Real.rpow_lt_one_of_one_lt_of_neg hb1 (by norm_num))).mul_left (C * 2 ^ (1 / 2 : ℝ))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hG_ev_le
  let gG : ℕ → ℝ := fun k ↦ (thetaGaussMeasure m).real (G k)
  have hs_GK : Summable (fun j : ℕ ↦ gG (j + K₀)) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun j ↦ hK₀ (j + K₀) (Nat.le_add_left K₀ j))
      ((_root_.summable_nat_add_iff (f := gMaj) K₀).mpr (hs1.add hs2))
  have hs_real : Summable (fun k : ℕ ↦ gG (k + 1)) :=
    (_root_.summable_nat_add_iff (f := gG) 1).mpr
      ((_root_.summable_nat_add_iff (f := gG) K₀).mp hs_GK)
  have hae_irr : ∀ᵐ x ∂thetaGaussMeasure m, x ∈ thetaIrrationalSet m := by
    rw [ae_iff]; exact (prob_compl_eq_zero_iff (measurableSet_thetaIrrationalSet m)).mpr
      (thetaGaussMeasure_thetaIrrationalSet_eq_one hm)
  filter_upwards [hae_irr, ae_eventually_notMem_of_summable_measureReal hs_real]
    with x hx_irr hx_G
  refine hx_G.mono fun k hkG ↦ ?_
  by_contra hnot; push Not at hnot; exact hkG ⟨hx_irr, hnot⟩

/-- Lower $\liminf$ bound for normalized partial maxima of $\theta$-digits: for
`(thetaGaussMeasure m)`-a.e. `x ∈ thetaIrrationalSet m` and every `ε > 0`,
`1 / log(1 + θ_m^2) - ε ≤ (L_N(x) * log log N) / N` holds for all sufficiently large `N`. -/
theorem ae_eventually_le_thetaMaxDigit_mul_log_log_div {m : ℕ} (hm : 1 ≤ m) :
    ∀ᵐ x ∂thetaGaussMeasure m,
      x ∈ thetaIrrationalSet m ∧
        ∀ ε : ℝ, 0 < ε →
          ∀ᶠ N : ℕ in atTop,
            1 / Real.log (1 + (thetaParam m) ^ 2) - ε ≤
              (thetaMaxDigit m N x : ℝ) * Real.log (Real.log (N : ℝ)) / (N : ℝ) := by
  have hP := isProbabilityMeasure_thetaGaussMeasure hm
  have hden_pos := log_one_add_thetaParam_sq_pos hm
  let bseq : ℕ → ℝ := fun r ↦ 1 + 1 / ((r : ℝ) + 1)
  have hbseq_gt1 : ∀ r : ℕ, 1 < bseq r := fun r ↦ lt_add_of_pos_right 1 (by positivity)
  have hae_all : ∀ᵐ x ∂thetaGaussMeasure m,
      ∀ r : ℕ, ∀ᶠ k : ℕ in atTop,
        (bseq r)⁻¹ ^ 2 * iterLogThreshold m ⌊(bseq r) ^ (k + 1)⌋₊ <
          (thetaMaxDigit m ⌊(bseq r) ^ k⌋₊ x : ℝ) :=
    ae_all_iff.mpr fun r ↦ ae_eventually_geom_subseq_gt hm (hbseq_gt1 r)
  have hae_irr : ∀ᵐ x ∂thetaGaussMeasure m, x ∈ thetaIrrationalSet m := by
    rw [ae_iff]; exact (prob_compl_eq_zero_iff (measurableSet_thetaIrrationalSet m)).mpr
      (thetaGaussMeasure_thetaIrrationalSet_eq_one hm)
  filter_upwards [hae_irr, hae_all] with x hx_irr hx_all
  refine ⟨hx_irr, fun ε hε ↦ ?_⟩
  have h0 : Tendsto (fun r : ℕ ↦ (1 : ℝ) / ((r : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htend_b : Tendsto (fun r : ℕ ↦ (bseq r)⁻¹ ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto bseq atTop (𝓝 1) := by
      simpa only [bseq, add_zero] using tendsto_const_nhds.add h0
    simpa using (h1.inv₀ one_ne_zero).pow 2
  have hmul_tend : Tendsto
      (fun r : ℕ ↦ (bseq r)⁻¹ ^ 2 * (1 / Real.log (1 + (thetaParam m) ^ 2))) atTop
      (𝓝 (1 / Real.log (1 + (thetaParam m) ^ 2))) := by
    simpa using htend_b.mul_const (1 / Real.log (1 + (thetaParam m) ^ 2))
  obtain ⟨r, hr_gt⟩ := (hmul_tend.eventually (Ioi_mem_nhds (sub_lt_self _ hε))).exists
  let b := bseq r
  have hb1 : 1 < b := hbseq_gt1 r
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hx_all r)
  have hfloor_tend := tendsto_nat_floor_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hfloor_tend.eventually (eventually_ge_atTop 27))
  let K := max K₀ K₁
  filter_upwards [eventually_ge_atTop (⌊b ^ K⌋₊ + 1)] with N hN_gt
  have hK_ge : 27 ≤ ⌊b ^ K⌋₊ := hK₁ K (le_max_right K₀ K₁)
  have hN27 : 27 ≤ N := hK_ge.trans (by omega)
  have hex_k : ∃ k : ℕ, K ≤ k ∧ N < ⌊b ^ (k + 1)⌋₊ := by
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hfloor_tend.eventually (eventually_gt_atTop N))
    refine ⟨max M₀ (K + 1) - 1, by omega, ?_⟩
    rw [show max M₀ (K + 1) - 1 + 1 = max M₀ (K + 1) by omega]
    exact hM₀ (max M₀ (K + 1)) (le_max_left _ _)
  let k := Nat.find hex_k
  have hk_spec : K ≤ k ∧ N < ⌊b ^ (k + 1)⌋₊ := Nat.find_spec hex_k
  have hNk_le_N : ⌊b ^ k⌋₊ ≤ N := by
    by_cases hkK : k = K
    · rw [hkK]; omega
    · have hprev_not : ¬ (K ≤ k - 1 ∧ N < ⌊b ^ (k - 1 + 1)⌋₊) := Nat.find_min hex_k (by omega)
      rw [show k - 1 + 1 = k by omega] at hprev_not
      push Not at hprev_not; exact hprev_not (by omega)
  have hstep1 := hK₀ k ((le_max_left K₀ K₁).trans hk_spec.1)
  have hstep2 : (thetaMaxDigit m ⌊b ^ k⌋₊ x : ℝ) ≤ (thetaMaxDigit m N x : ℝ) := by
    exact_mod_cast thetaMaxDigit_mono x hNk_le_N
  have hstep3 := iterLogThreshold_mono hm hN27 hk_spec.2.le
  have hcombined : b⁻¹ ^ 2 * iterLogThreshold m N < (thetaMaxDigit m N x : ℝ) := by
    have hpos_b2 : 0 < b⁻¹ ^ 2 := by positivity [zero_lt_one.trans hb1]
    exact (mul_le_mul_of_nonneg_left hstep3 hpos_b2.le).trans_lt (hstep1.trans_le hstep2)
  have hloglog_pos := log_log_pos_of_sixteen_le (by omega : 16 ≤ N)
  dsimp only [iterLogThreshold] at hcombined
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [← mul_div_assoc, div_lt_iff₀ (mul_pos hloglog_pos hden_pos)] at hcombined
  have hratio_gt : b⁻¹ ^ 2 * (1 / Real.log (1 + (thetaParam m) ^ 2)) <
      (thetaMaxDigit m N x : ℝ) * Real.log (Real.log (N : ℝ)) / (N : ℝ) := by
    rw [lt_div_iff₀ hN_pos]
    calc b⁻¹ ^ 2 * (1 / Real.log (1 + (thetaParam m) ^ 2)) * (N : ℝ)
        = (b⁻¹ ^ 2 * (N : ℝ)) / Real.log (1 + (thetaParam m) ^ 2) := by ring
      _ < (thetaMaxDigit m N x : ℝ) * Real.log (Real.log (N : ℝ)) := by
          rw [div_lt_iff₀ hden_pos]; nlinarith
  exact (hr_gt.trans hratio_gt).le

/-- Iterated logarithm $\liminf$ law under the invariant $\theta$-Gauss measure
`thetaGaussMeasure m` on `thetaIrrationalSet m`: for `(thetaGaussMeasure m)`-a.e.
`x ∈ thetaIrrationalSet m` ($1 \le m$),
`liminf_{N → ∞} L_N(x) log log N / N = 1 / log(1 + θ_m^2)`. -/
theorem ae_liminf_thetaMaxDigit_mul_log_log_div_eq {m : ℕ} (hm : 1 ≤ m) :
    ∀ᵐ x ∂thetaGaussMeasure m,
      x ∈ thetaIrrationalSet m ∧
        liminf (fun N : ℕ ↦
          (((thetaMaxDigit m N x : ℝ) * Real.log (Real.log (N : ℝ)) / (N : ℝ) : ℝ) : EReal)) atTop =
          ((1 / Real.log (1 + (thetaParam m) ^ 2) : ℝ) : EReal) := by
  filter_upwards [ae_frequently_thetaMaxDigit_mul_log_log_div_le hm,
    ae_eventually_le_thetaMaxDigit_mul_log_log_div hm] with x ⟨hx_irr, hfreq⟩ ⟨_, hev⟩
  refine ⟨hx_irr, le_antisymm ?_ ?_⟩
  · exact liminf_le_of_frequently_le' (hfreq.mono fun N hN ↦ EReal.coe_le_coe_iff.mpr hN)
  · refine (le_liminf_iff).mpr fun y hy ↦ ?_
    induction y using EReal.rec with
    | bot =>
      filter_upwards [eventually_ge_atTop (16 : ℕ)] with N hN16
      have hloglog := log_log_pos_of_sixteen_le hN16
      have hnn : 0 ≤ (thetaMaxDigit m N x : ℝ) * Real.log (Real.log (N : ℝ)) / (N : ℝ) := by
        positivity
      exact (EReal.bot_lt_coe 0).trans_le (EReal.coe_le_coe_iff.mpr hnn)
    | top => exact (not_lt_of_ge le_top hy).elim
    | coe r =>
      have hr_lt : r < 1 / Real.log (1 + (thetaParam m) ^ 2) := EReal.coe_lt_coe_iff.mp hy
      let ε := (1 / Real.log (1 + (thetaParam m) ^ 2) - r) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      refine (hev ε hε).mono fun N hN ↦ EReal.coe_lt_coe_iff.mpr ?_
      dsimp only [ε] at hN; linarith

/-- Iterated logarithm $\liminf$ law under `thetaGaussMeasure m` on `paperIrrationalSet m`
($\Omega = (0, \theta_m) \setminus \mathbb{Q}$). -/
theorem ae_liminf_paperIrrationalSet_thetaMaxDigit_mul_log_log_div_eq {m : ℕ} (hm : 1 ≤ m) :
    ∀ᵐ x ∂thetaGaussMeasure m,
      x ∈ paperIrrationalSet m ∧
        liminf (fun N : ℕ ↦
          (((thetaMaxDigit m N x : ℝ) * Real.log (Real.log (N : ℝ)) / (N : ℝ) : ℝ) : EReal)) atTop =
          ((1 / Real.log (1 + (thetaParam m) ^ 2) : ℝ) : EReal) := by
  have hP := isProbabilityMeasure_thetaGaussMeasure hm
  have hae_paper : ∀ᵐ x ∂thetaGaussMeasure m, x ∈ paperIrrationalSet m := by
    rw [ae_iff]; exact (prob_compl_eq_zero_iff (measurableSet_paperIrrationalSet m)).mpr
      (thetaGaussMeasure_paperIrrationalSet_eq_one hm)
  filter_upwards [hae_paper, ae_liminf_thetaMaxDigit_mul_log_log_div_eq hm] with x hxp ⟨_, hlim⟩
  exact ⟨hxp, hlim⟩

/-- Iterated logarithm $\liminf$ law under the normalized Lebesgue measure `thetaLebesgueMeasure m`
on `[0, θ_m]`: for `(thetaLebesgueMeasure m)`-a.e. `x ∈ [0, θ_m]` ($1 \le m$),
`liminf_{N → ∞} L_N(x) log log N / N = 1 / log(1 + θ_m^2)`. -/
theorem ae_liminf_thetaMaxDigit_mul_log_log_div_eq_thetaLebesgueMeasure {m : ℕ} (hm : 1 ≤ m) :
    ∀ᵐ x ∂thetaLebesgueMeasure m,
      x ∈ Icc (0 : ℝ) (thetaParam m) ∧
        liminf (fun N : ℕ ↦
          (((thetaMaxDigit m N x : ℝ) * Real.log (Real.log (N : ℝ)) / (N : ℝ) : ℝ) : EReal)) atTop =
          ((1 / Real.log (1 + (thetaParam m) ^ 2) : ℝ) : EReal) := by
  filter_upwards [(absolutelyContinuous_thetaLebesgue_thetaGauss hm)
    (ae_liminf_thetaMaxDigit_mul_log_log_div_eq hm)] with x ⟨hx_irr, hlim⟩
  exact ⟨⟨(mem_thetaIrrationalSet_iff.mp hx_irr).1.1.le,
    (mem_thetaIrrationalSet_iff.mp hx_irr).1.2.le⟩, hlim⟩

/-- Iterated logarithm $\liminf$ law under `thetaLebesgueMeasure m` on `paperIrrationalSet m`
($\Omega = (0, \theta_m) \setminus \mathbb{Q}$). -/
theorem ae_liminf_paperIrrationalSet_thetaMaxDigit_mul_log_log_div_eq_thetaLebesgueMeasure
    {m : ℕ} (hm : 1 ≤ m) :
    ∀ᵐ x ∂thetaLebesgueMeasure m,
      x ∈ paperIrrationalSet m ∧
        liminf (fun N : ℕ ↦
          (((thetaMaxDigit m N x : ℝ) * Real.log (Real.log (N : ℝ)) / (N : ℝ) : ℝ) : EReal)) atTop =
          ((1 / Real.log (1 + (thetaParam m) ^ 2) : ℝ) : EReal) :=
  (absolutelyContinuous_thetaLebesgue_thetaGauss hm)
    (ae_liminf_paperIrrationalSet_thetaMaxDigit_mul_log_log_div_eq hm)

/-- Iterated logarithm $\liminf$ law in restricted Lebesgue measure
`volume.restrict (Icc 0 (thetaParam m))`: for Lebesgue-almost every `x ∈ [0, θ_m]` ($1 \le m$),
`liminf_{N → ∞} L_N(x) log log N / N = 1 / log(1 + θ_m^2)`. -/
theorem ae_liminf_thetaMaxDigit_mul_log_log_div_eq_volume {m : ℕ} (hm : 1 ≤ m) :
    ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) (thetaParam m)),
      liminf (fun N : ℕ ↦
        (((thetaMaxDigit m N x : ℝ) * Real.log (Real.log (N : ℝ)) / (N : ℝ) : ℝ) : EReal)) atTop =
        ((1 / Real.log (1 + (thetaParam m) ^ 2) : ℝ) : EReal) := by
  have hae := ae_liminf_thetaMaxDigit_mul_log_log_div_eq_thetaLebesgueMeasure hm
  rw [ae_iff, thetaLebesgueMeasure_def, smul_apply, smul_eq_mul, mul_eq_zero] at hae
  have hne : ENNReal.ofReal (thetaParam m)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (thetaParam_pos hm))).ne'
  have hzero := hae.resolve_left hne
  rw [ae_iff]; refine measure_mono_null ?_ hzero
  intro x hx ⟨_, hlim⟩; exact hx hlim

end IteratedLogarithmLiminf

/-! ### 3. Non-Vacuity Witnesses (`m = 1` and `m = 2`) -/

section Witnesses

/-- Non-vacuity witness at `m = 1` (regular continued fractions, `θ_1 = 1`): verifies that
`thetaGaussMeasure 1` and `thetaLebesgueMeasure 1` are probability measures, `1 / Real.log 2 > 0`,
and the iterated logarithm $\liminf$ law holds with constant `1 / Real.log 2` under
`thetaGaussMeasure 1`, `thetaLebesgueMeasure 1`, and `volume.restrict (Icc 0 1)`. -/
theorem iteratedLogarithm_witness_one :
    IsProbabilityMeasure (thetaGaussMeasure 1) ∧
      IsProbabilityMeasure (thetaLebesgueMeasure 1) ∧
      0 < (1 / Real.log 2 : ℝ) ∧
      (∀ᵐ x ∂thetaGaussMeasure 1,
        x ∈ thetaIrrationalSet 1 ∧
          liminf (fun N : ℕ ↦
            (((thetaMaxDigit 1 N x : ℝ) * Real.log (Real.log (N : ℝ)) /
              (N : ℝ) : ℝ) : EReal)) atTop =
            ((1 / Real.log 2 : ℝ) : EReal)) ∧
      (∀ᵐ x ∂thetaLebesgueMeasure 1,
        x ∈ Icc (0 : ℝ) 1 ∧
          liminf (fun N : ℕ ↦
            (((thetaMaxDigit 1 N x : ℝ) * Real.log (Real.log (N : ℝ)) /
              (N : ℝ) : ℝ) : EReal)) atTop =
            ((1 / Real.log 2 : ℝ) : EReal)) ∧
      (∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
        liminf (fun N : ℕ ↦
          (((thetaMaxDigit 1 N x : ℝ) * Real.log (Real.log (N : ℝ)) /
            (N : ℝ) : ℝ) : EReal)) atTop =
          ((1 / Real.log 2 : ℝ) : EReal)) := by
  have hlog2 : 1 + (thetaParam 1) ^ 2 = 2 := by rw [thetaParam_one]; norm_num
  have hpos : 0 < (1 / Real.log 2 : ℝ) := one_div_pos.mpr (Real.log_pos one_lt_two)
  refine ⟨isProbabilityMeasure_thetaGaussMeasure le_rfl,
    isProbabilityMeasure_thetaLebesgueMeasure le_rfl, hpos, ?_, ?_, ?_⟩
  · have h := ae_liminf_thetaMaxDigit_mul_log_log_div_eq (m := 1) le_rfl; rwa [hlog2] at h
  · have h := ae_liminf_thetaMaxDigit_mul_log_log_div_eq_thetaLebesgueMeasure (m := 1) le_rfl
    rwa [hlog2, thetaParam_one] at h
  · have h := ae_liminf_thetaMaxDigit_mul_log_log_div_eq_volume (m := 1) le_rfl
    rwa [hlog2, thetaParam_one] at h

/-- Non-vacuity witness at `m = 2` (`θ_2 = 1 / √2`): verifies that `thetaGaussMeasure 2` and
`thetaLebesgueMeasure 2` are probability measures, `1 / Real.log (3 / 2) > 0`, and the iterated
logarithm $\liminf$ law holds with constant `1 / Real.log (3 / 2)` on `paperIrrationalSet 2` and
under `volume.restrict (Icc 0 (thetaParam 2))`. -/
theorem iteratedLogarithm_witness_two :
    IsProbabilityMeasure (thetaGaussMeasure 2) ∧
      IsProbabilityMeasure (thetaLebesgueMeasure 2) ∧
      0 < (1 / Real.log (3 / 2) : ℝ) ∧
      (∀ᵐ x ∂thetaGaussMeasure 2,
        x ∈ paperIrrationalSet 2 ∧
          liminf (fun N : ℕ ↦
            (((thetaMaxDigit 2 N x : ℝ) * Real.log (Real.log (N : ℝ)) /
              (N : ℝ) : ℝ) : EReal)) atTop =
            ((1 / Real.log (3 / 2) : ℝ) : EReal)) ∧
      (∀ᵐ x ∂thetaLebesgueMeasure 2,
        x ∈ paperIrrationalSet 2 ∧
          liminf (fun N : ℕ ↦
            (((thetaMaxDigit 2 N x : ℝ) * Real.log (Real.log (N : ℝ)) /
              (N : ℝ) : ℝ) : EReal)) atTop =
            ((1 / Real.log (3 / 2) : ℝ) : EReal)) ∧
      (∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) (thetaParam 2)),
        liminf (fun N : ℕ ↦
          (((thetaMaxDigit 2 N x : ℝ) * Real.log (Real.log (N : ℝ)) /
            (N : ℝ) : ℝ) : EReal)) atTop =
          ((1 / Real.log (3 / 2) : ℝ) : EReal)) := by
  have hm2 : (1 : ℕ) ≤ 2 := by norm_num
  have hlog32 : 1 + (thetaParam 2) ^ 2 = 3 / 2 := by rw [thetaParam_sq 2]; norm_num
  have hpos : 0 < (1 / Real.log (3 / 2) : ℝ) := one_div_pos.mpr (Real.log_pos (by norm_num))
  refine ⟨isProbabilityMeasure_thetaGaussMeasure hm2,
    isProbabilityMeasure_thetaLebesgueMeasure hm2, hpos, ?_, ?_, ?_⟩
  · have h := ae_liminf_paperIrrationalSet_thetaMaxDigit_mul_log_log_div_eq hm2; rwa [hlog32] at h
  · have h := ae_liminf_paperIrrationalSet_thetaMaxDigit_mul_log_log_div_eq_thetaLebesgueMeasure hm2
    rwa [hlog32] at h
  · have h := ae_liminf_thetaMaxDigit_mul_log_log_div_eq_volume hm2; rwa [hlog32] at h

end Witnesses

end Papers.arxiv_2309_12654.ThetaExpansion
