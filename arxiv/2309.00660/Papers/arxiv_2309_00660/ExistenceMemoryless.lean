module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Beneduci, Giovanni Mascali,
   "Forest fire spreading: a nonlinear stochastic model continuous in space and time",
   arXiv:2309.00660 (v1), https://arxiv.org/abs/2309.00660. Original paper copyright (c) 2023
   Roberto Beneduci, Giovanni Mascali, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2309_00660.BanachFieldSpace
public import Papers.arxiv_2309_00660.BurningProcess
public import Papers.arxiv_2309_00660.MemorylessModel
public import Papers.arxiv_2309_00660.MemorylessOperators
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Local Window Contraction and Existence in the Memoryless Forest Fire Model

Formalization in Lean 4 (under standard Lean axioms) of the self-map invariance
$\hat{F}_{[a, b]}(S_{[a, b]}) \subseteq S_{[a, b]}$, strict contraction estimate on the complete
nonempty metric subset $S_{[a, b]} \subset \mathcal{L}^\infty([a, b])$, and local Banach
fixed-point existence and uniqueness on $[a, b]$ from the Appendix of
Roberto Beneduci and Giovanni Mascali, *Forest fire spreading: a nonlinear stochastic model
continuous in space and time* (`arXiv:2309.00660v1`).

## Main declarations

* `Papers.arxiv_2309_00660.memorylessWindowIgnited_bounds`,
  `Papers.arxiv_2309_00660.abs_memorylessWindowBurnt_le`,
  `Papers.arxiv_2309_00660.memorylessWindowOp_pointwise_bounds`,
  `Papers.arxiv_2309_00660.memorylessWindowOp_regularity`:
  pointwise invariance bounds, time continuity, and spatial measurability of the windowed operator
  outputs on $S_{[a, b]}$.
* `Papers.arxiv_2309_00660.memorylessWindowMap`,
  `Papers.arxiv_2309_00660.memorylessWindowMap_fst_apply`,
  `Papers.arxiv_2309_00660.memorylessWindowMap_snd_apply`,
  `Papers.arxiv_2309_00660.memorylessInitialFieldPair`,
  `Papers.arxiv_2309_00660.nonempty_memorylessInvariantSet`:
  self-map $\hat{F}_{[a, b]} : S_{[a, b]} \to S_{[a, b]}$ and constant-trajectory nonemptiness
  witness.
* `Papers.arxiv_2309_00660.abs_memorylessWindowIgnited_sub_le`,
  `Papers.arxiv_2309_00660.memorylessWindowMap_component_contraction`,
  `Papers.arxiv_2309_00660.contractingWith_memorylessWindowMap`:
  bilinear ignition difference bound and $7/8$-contraction of $\hat{F}_{[a, b]}$ on $S_{[a, b]}$.
* `Papers.arxiv_2309_00660.memorylessWindowFixedPt`,
  `Papers.arxiv_2309_00660.memorylessWindowFixedPt_isFixedPt`,
  `Papers.arxiv_2309_00660.memorylessWindowFixedPt_unique`,
  `Papers.arxiv_2309_00660.memorylessWindowFixedPt_eq`:
  unique local fixed point in $S_{[a, b]}$ and pointwise windowed integral equations on $[a, b]$.

## Source correspondence

- `Beneduci_Mascali_Manuscript_Arxiv.tex`, Appendix Subsection "Existence and uniqueness of
  solutions I" (`\label{S1}`, lines 947–1043).

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Set Function
open scoped Topology Interval NNReal ENNReal BoundedContinuousFunction

namespace Papers.arxiv_2309_00660

/-! ### 1. Self-Map Invariance $\hat{F}_{[a, b]}(S_{[a, b]}) \subseteq S_{[a, b]}$ -/

section WindowSelfMap

variable {X : Type*} [MeasurableSpace X]

/-- Windowed ignition integral bound: for any $(\psi^F, \psi^G) \in S_{[a, b]}$, $t \in [a, b]$,
and $\mathbf{x} \in X$:
$$0 \le \int_a^t a(\tau, \mathbf{x})\,d\tau
  \le g_a(\mathbf{x}) \big(2 M \mu.\mathrm{real}(X)\,\overline{W}\,(b - a)\big)
  \le \frac{1}{4} g_a(\mathbf{x}) \le g_a(\mathbf{x}).$$ -/
theorem memorylessWindowIgnited_bounds {μ : Measure X}
    {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {a b M W_bar : ℝ} {fa ga : X → ℝ}
    (hp : MemorylessWindowAssumptions μ alpha W a b M W_bar fa ga)
    {psi : BoundedTimePair X a b} (hpsi : psi ∈ memorylessInvariantSet a b M ga)
    {t : ℝ} (ht : t ∈ Icc a b) (x : X) :
    0 ≤ memorylessWindowIgnited μ W a
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1)
        (boundedTimeFieldExtend hp.a_lt_b.le psi.2) t x ∧
      memorylessWindowIgnited μ W a
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1)
        (boundedTimeFieldExtend hp.a_lt_b.le psi.2) t x ≤
        ga x * (2 * M * μ.real Set.univ * W_bar * (b - a)) ∧
      ga x * (2 * M * μ.real Set.univ * W_bar * (b - a)) ≤ (1 / 4) * ga x ∧
      (1 / 4) * ga x ≤ ga x := by
  have : IsFiniteMeasure μ := hp.isFiniteMeasure
  have hint : IntervalIntegrable (fun tau ↦
      fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
        (fun s y ↦ |boundedTimeFieldExtend hp.a_lt_b.le psi.1 s y|) tau x) volume a t :=
    (intervalIntegrable_fireSpreadingFlux_of_mem hp hpsi x).mono_set
      (uIcc_subset_uIcc_left (by rw [uIcc_of_le hp.a_lt_b.le]; exact ht))
  have hflux_bounds : ∀ tau ∈ Icc a b,
      0 ≤ fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
        (fun s y ↦ |boundedTimeFieldExtend hp.a_lt_b.le psi.1 s y|) tau x ∧
      fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
        (fun s y ↦ |boundedTimeFieldExtend hp.a_lt_b.le psi.1 s y|) tau x ≤
        ga x * (2 * M * μ.real Set.univ * W_bar) := by
    intro tau htau
    have hGx := hpsi.1 ⟨tau, htau⟩ x
    have hGx_ext : 0 ≤ boundedTimeFieldExtend hp.a_lt_b.le psi.2 tau x ∧
        boundedTimeFieldExtend hp.a_lt_b.le psi.2 tau x ≤ ga x := by
      simpa only [boundedTimeFieldExtend_of_mem hp.a_lt_b.le psi.2 htau] using hGx
    have hint_y := integrable_flux_integrand_of_mem hp hpsi htau x
    refine ⟨?_, ?_⟩
    · rw [fireSpreadingFlux_def]
      refine integral_nonneg fun y ↦ ?_
      exact mul_nonneg (mul_nonneg hGx_ext.1 (hp.W_nonneg tau htau x y)) (abs_nonneg _)
    · rw [fireSpreadingFlux_def]
      calc ∫ y, boundedTimeFieldExtend hp.a_lt_b.le psi.2 tau x * W tau x y *
              |boundedTimeFieldExtend hp.a_lt_b.le psi.1 tau y| ∂μ
          ≤ ∫ _, ga x * (2 * M * W_bar) ∂μ := by
            refine integral_mono hint_y (integrable_const _) fun y ↦ ?_
            have hFy : |boundedTimeFieldExtend hp.a_lt_b.le psi.1 tau y| ≤ 2 * M := by
              rw [boundedTimeFieldExtend_of_mem hp.a_lt_b.le psi.1 htau]
              exact hpsi.2.1 ⟨tau, htau⟩ y
            have h1 : boundedTimeFieldExtend hp.a_lt_b.le psi.2 tau x * W tau x y ≤
                ga x * W_bar :=
              mul_le_mul hGx_ext.2 (hp.W_le tau htau x y)
                (hp.W_nonneg tau htau x y) (hp.ga_nonneg x)
            have h2 := mul_le_mul h1 hFy (abs_nonneg _)
              (mul_nonneg (hp.ga_nonneg x) hp.W_bar_nonneg)
            exact h2.trans_eq (by ring)
        _ = ga x * (2 * M * μ.real Set.univ * W_bar) := by
            rw [integral_const, smul_eq_mul]
            ring
  have hnn : 0 ≤ memorylessWindowIgnited μ W a
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1)
      (boundedTimeFieldExtend hp.a_lt_b.le psi.2) t x := by
    rw [memorylessWindowIgnited_def]
    refine intervalIntegral.integral_nonneg ht.1 fun tau htau ↦ ?_
    exact (hflux_bounds tau ⟨htau.1, htau.2.trans ht.2⟩).1
  have hle_const : memorylessWindowIgnited μ W a
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1)
      (boundedTimeFieldExtend hp.a_lt_b.le psi.2) t x ≤
      ga x * (2 * M * μ.real Set.univ * W_bar * (b - a)) := by
    rw [memorylessWindowIgnited_def]
    have hmono : (∫ tau in a..t, fireSpreadingFlux μ
          (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
          (fun s y ↦ |boundedTimeFieldExtend hp.a_lt_b.le psi.1 s y|) tau x) ≤
        ∫ _ in a..t, ga x * (2 * M * μ.real Set.univ * W_bar) :=
      intervalIntegral.integral_mono_on ht.1 hint intervalIntegrable_const fun tau htau ↦
        (hflux_bounds tau ⟨htau.1, htau.2.trans ht.2⟩).2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hcoeff : 0 ≤ ga x * (2 * M * μ.real Set.univ * W_bar) :=
      mul_nonneg (hp.ga_nonneg x) (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        hp.M_pos.le) ENNReal.toReal_nonneg) hp.W_bar_nonneg)
    have hlen : (t - a) * (ga x * (2 * M * μ.real Set.univ * W_bar)) ≤
        (b - a) * (ga x * (2 * M * μ.real Set.univ * W_bar)) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) hcoeff
    exact (hmono.trans hlen).trans_eq (by ring)
  have hstep : ga x * (2 * M * μ.real Set.univ * W_bar * (b - a)) ≤ (1 / 4) * ga x := by
    nlinarith [hp.ga_nonneg x, hp.step_small]
  have hquarter : (1 / 4) * ga x ≤ ga x := by linarith [hp.ga_nonneg x]
  exact ⟨hnn, hle_const, hstep, hquarter⟩

/-- Windowed burnt-tree integral bound: for any $(\psi^F, \psi^G) \in S_{[a, b]}$,
$t \in [a, b]$, and $\mathbf{x} \in X$:
$$\left|\int_a^t \alpha(\tau, \mathbf{x}) \psi^F(\tau, \mathbf{x})\,d\tau\right| \le M.$$ -/
theorem abs_memorylessWindowBurnt_le {μ : Measure X}
    {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {a b M W_bar : ℝ} {fa ga : X → ℝ}
    (hp : MemorylessWindowAssumptions μ alpha W a b M W_bar fa ga)
    {psi : BoundedTimePair X a b} (hpsi : psi ∈ memorylessInvariantSet a b M ga)
    {t : ℝ} (ht : t ∈ Icc a b) (x : X) :
    |memorylessWindowBurnt alpha a (boundedTimeFieldExtend hp.a_lt_b.le psi.1) t x| ≤ M := by
  rw [memorylessWindowBurnt_def]
  have hint_at : IntervalIntegrable
      (fun tau ↦ alpha tau x * boundedTimeFieldExtend hp.a_lt_b.le psi.1 tau x) volume a t :=
    (intervalIntegrable_windowBurnt_of_mem hp psi.1 x).mono_set
      (uIcc_subset_uIcc_left (by rw [uIcc_of_le hp.a_lt_b.le]; exact ht))
  have hint_a_at : IntervalIntegrable (fun tau ↦ alpha tau x) volume a t :=
    (hp.alpha_intervalIntegrable x).mono_set
      (uIcc_subset_uIcc_left (by rw [uIcc_of_le hp.a_lt_b.le]; exact ht))
  have hint_t_b : IntervalIntegrable (fun tau ↦ alpha tau x) volume t b :=
    (hp.alpha_intervalIntegrable x).mono_set
      (uIcc_subset_uIcc_right (by rw [uIcc_of_le hp.a_lt_b.le]; exact ht))
  calc |∫ tau in a..t, alpha tau x * boundedTimeFieldExtend hp.a_lt_b.le psi.1 tau x|
      = ‖∫ tau in a..t, alpha tau x * boundedTimeFieldExtend hp.a_lt_b.le psi.1 tau x‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ tau in a..t, ‖alpha tau x * boundedTimeFieldExtend hp.a_lt_b.le psi.1 tau x‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht.1
    _ ≤ ∫ tau in a..t, alpha tau x * (2 * M) := by
        refine intervalIntegral.integral_mono_on ht.1 hint_at.norm
          (hint_a_at.mul_const _) fun tau htau ↦ ?_
        have htau_ab : tau ∈ Icc a b := ⟨htau.1, htau.2.trans ht.2⟩
        have hF : |boundedTimeFieldExtend hp.a_lt_b.le psi.1 tau x| ≤ 2 * M := by
          rw [boundedTimeFieldExtend_of_mem hp.a_lt_b.le psi.1 htau_ab]
          exact hpsi.2.1 ⟨tau, htau_ab⟩ x
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp.alpha_nonneg tau htau_ab x)]
        exact mul_le_mul_of_nonneg_left hF (hp.alpha_nonneg tau htau_ab x)
    _ = (∫ tau in a..t, alpha tau x) * (2 * M) := intervalIntegral.integral_mul_const _ _
    _ ≤ (∫ tau in a..b, alpha tau x) * (2 * M) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg zero_le_two hp.M_pos.le)
        have hsub : ∫ tau in a..b, alpha tau x =
            (∫ tau in a..t, alpha tau x) + ∫ tau in t..b, alpha tau x :=
          (intervalIntegral.integral_add_adjacent_intervals hint_a_at hint_t_b).symm
        have htb_nn : 0 ≤ ∫ tau in t..b, alpha tau x :=
          intervalIntegral.integral_nonneg ht.2 fun tau htau ↦
            hp.alpha_nonneg tau ⟨ht.1.trans htau.1, htau.2⟩ x
        linarith
    _ ≤ (1 / 2) * (2 * M) :=
        mul_le_mul_of_nonneg_right (hp.alpha_integral_le x) (mul_nonneg zero_le_two hp.M_pos.le)
    _ = M := by ring

/-- Pointwise self-map bounds on `memorylessWindowOp`: for any $(\psi^F, \psi^G) \in S_{[a, b]}$,
$t \in [a, b]$, and $\mathbf{x} \in X$:
* $0 \le \widetilde{\psi}^G(t, \mathbf{x}) \le g_a(\mathbf{x})$,
* $|\widetilde{\psi}^F(t, \mathbf{x})| \le 2M$. -/
theorem memorylessWindowOp_pointwise_bounds {μ : Measure X}
    {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {a b M W_bar : ℝ} {fa ga : X → ℝ}
    (hp : MemorylessWindowAssumptions μ alpha W a b M W_bar fa ga)
    {psi : BoundedTimePair X a b} (hpsi : psi ∈ memorylessInvariantSet a b M ga)
    {t : ℝ} (ht : t ∈ Icc a b) (x : X) :
    (0 ≤ memorylessWindowOpG μ W a ga
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1)
        (boundedTimeFieldExtend hp.a_lt_b.le psi.2) t x ∧
      memorylessWindowOpG μ W a ga
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1)
        (boundedTimeFieldExtend hp.a_lt_b.le psi.2) t x ≤ ga x) ∧
    |memorylessWindowOpF μ alpha W a fa
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1)
        (boundedTimeFieldExtend hp.a_lt_b.le psi.2) t x| ≤ 2 * M := by
  set extF := boundedTimeFieldExtend hp.a_lt_b.le psi.1
  set extG := boundedTimeFieldExtend hp.a_lt_b.le psi.2
  obtain ⟨hI_nn, hI_le1, hI_le2, hI_le3⟩ := memorylessWindowIgnited_bounds hp hpsi ht x
  have hI_le : memorylessWindowIgnited μ W a extF extG t x ≤ ga x :=
    hI_le1.trans (hI_le2.trans hI_le3)
  have hB := abs_memorylessWindowBurnt_le hp hpsi ht x
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [memorylessWindowOpG_def]; linarith
  · rw [memorylessWindowOpG_def]; linarith
  · rw [memorylessWindowOpF_def]
    calc |fa x - memorylessWindowBurnt alpha a extF t x +
          memorylessWindowIgnited μ W a extF extG t x|
        = |(fa x + memorylessWindowIgnited μ W a extF extG t x) -
            memorylessWindowBurnt alpha a extF t x| := by congr 1; ring
      _ ≤ |fa x + memorylessWindowIgnited μ W a extF extG t x| +
            |memorylessWindowBurnt alpha a extF t x| := abs_sub _ _
      _ = fa x + memorylessWindowIgnited μ W a extF extG t x +
            |memorylessWindowBurnt alpha a extF t x| := by
          rw [abs_of_nonneg (add_nonneg (hp.fa_nonneg x) hI_nn)]
      _ ≤ fa x + ga x + M := by linarith
      _ ≤ 2 * M := by linarith [hp.fa_add_ga_le x]

/-- Continuity in $t \in [a, b]$ and spatial measurability of the outputs $\widetilde{\psi}^F$
and $\widetilde{\psi}^G$ on $S_{[a, b]}$. -/
theorem memorylessWindowOp_regularity {μ : Measure X}
    {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {a b M W_bar : ℝ} {fa ga : X → ℝ}
    (hp : MemorylessWindowAssumptions μ alpha W a b M W_bar fa ga)
    {psi : BoundedTimePair X a b} (hpsi : psi ∈ memorylessInvariantSet a b M ga) :
    (∀ x, ContinuousOn (fun t ↦ memorylessWindowOpF μ alpha W a fa
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1)
      (boundedTimeFieldExtend hp.a_lt_b.le psi.2) t x) (Icc a b)) ∧
    (∀ x, ContinuousOn (fun t ↦ memorylessWindowOpG μ W a ga
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1)
      (boundedTimeFieldExtend hp.a_lt_b.le psi.2) t x) (Icc a b)) ∧
    (∀ t ∈ Icc a b, Measurable (fun x ↦ memorylessWindowOpF μ alpha W a fa
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1)
      (boundedTimeFieldExtend hp.a_lt_b.le psi.2) t x)) ∧
    (∀ t ∈ Icc a b, Measurable (fun x ↦ memorylessWindowOpG μ W a ga
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1)
      (boundedTimeFieldExtend hp.a_lt_b.le psi.2) t x)) := by
  set extF := boundedTimeFieldExtend hp.a_lt_b.le psi.1
  set extG := boundedTimeFieldExtend hp.a_lt_b.le psi.2
  have hB_cont : ∀ x, ContinuousOn (fun t ↦ memorylessWindowBurnt alpha a extF t x) (Icc a b) :=
    fun x ↦ by
      simp_rw [memorylessWindowBurnt_def]; rw [← uIcc_of_le hp.a_lt_b.le]
      exact intervalIntegral.continuousOn_primitive_interval'
        (intervalIntegrable_windowBurnt_of_mem hp psi.1 x) left_mem_uIcc
  have hI_cont : ∀ x, ContinuousOn (fun t ↦
      memorylessWindowIgnited μ W a extF extG t x) (Icc a b) :=
    fun x ↦ by
      simp_rw [memorylessWindowIgnited_def]; rw [← uIcc_of_le hp.a_lt_b.le]
      exact intervalIntegral.continuousOn_primitive_interval'
        (intervalIntegrable_fireSpreadingFlux_of_mem hp hpsi x) left_mem_uIcc
  have hB_meas : ∀ t ∈ Icc a b, Measurable (fun x ↦ memorylessWindowBurnt alpha a extF t x) := by
    intro t ht
    have ha_m : Measurable (fun p : X × ℝ ↦ alpha p.2 p.1) := hp.alpha_meas.comp measurable_swap
    have hF_m : Measurable (fun p : X × ℝ ↦ extF p.2 p.1) :=
      (measurable_boundedTimeFieldExtend_of_measurable hp.a_lt_b.le hpsi.2.2.1).comp
        measurable_swap
    have hprod_m : StronglyMeasurable (fun p : X × ℝ ↦
        (Ioc a t).indicator (fun tau ↦ alpha tau p.1 * extF tau p.1) p.2) :=
      ((ha_m.mul hF_m).indicator (measurableSet_Ioc.preimage measurable_snd)).stronglyMeasurable
    have hint_m : Measurable (fun x ↦ ∫ tau in Ioc a t, alpha tau x * extF tau x) := by
      simpa only [integral_indicator measurableSet_Ioc] using
        (hprod_m.integral_prod_right' (ν := volume)).measurable
    have heq : (fun x ↦ memorylessWindowBurnt alpha a extF t x) =
        fun x ↦ ∫ tau in Ioc a t, alpha tau x * extF tau x := by
      ext x; rw [memorylessWindowBurnt_def, intervalIntegral.integral_of_le ht.1]
    exact heq ▸ hint_m
  have hI_meas : ∀ t ∈ Icc a b, Measurable (fun x ↦
      memorylessWindowIgnited μ W a extF extG t x) := by
    intro t ht
    have hflux_m : Measurable (fun p : X × ℝ ↦
        fireSpreadingFlux μ extG W (fun s y ↦ |extF s y|) p.2 p.1) :=
      (measurable_fireSpreadingFlux_of_mem hp hpsi).comp measurable_swap
    have hprod_m : StronglyMeasurable (fun p : X × ℝ ↦
        (Ioc a t).indicator (fun tau ↦
          fireSpreadingFlux μ extG W (fun s y ↦ |extF s y|) tau p.1) p.2) :=
      (hflux_m.indicator (measurableSet_Ioc.preimage measurable_snd)).stronglyMeasurable
    have hint_m : Measurable (fun x ↦ ∫ tau in Ioc a t,
        fireSpreadingFlux μ extG W (fun s y ↦ |extF s y|) tau x) := by
      simpa only [integral_indicator measurableSet_Ioc] using
        (hprod_m.integral_prod_right' (ν := volume)).measurable
    have heq : (fun x ↦ memorylessWindowIgnited μ W a extF extG t x) =
        fun x ↦ ∫ tau in Ioc a t, fireSpreadingFlux μ extG W (fun s y ↦ |extF s y|) tau x := by
      ext x; rw [memorylessWindowIgnited_def, intervalIntegral.integral_of_le ht.1]
    exact heq ▸ hint_m
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simp_rw [memorylessWindowOpF_def]; exact (continuousOn_const.sub (hB_cont x)).add (hI_cont x)
  · simp_rw [memorylessWindowOpG_def]; exact continuousOn_const.sub (hI_cont x)
  · simp_rw [memorylessWindowOpF_def]; exact (hp.fa_meas.sub (hB_meas t ht)).add (hI_meas t ht)
  · simp_rw [memorylessWindowOpG_def]; exact hp.ga_meas.sub (hI_meas t ht)

/-- Windowed memoryless integral operator $\hat{F}_{[a, b]}$ acting as a self-map on the
invariant subset $S_{[a, b]}$. -/
@[expose] noncomputable def memorylessWindowMap {μ : Measure X}
    {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {a b M W_bar : ℝ} {fa ga : X → ℝ}
    (hp : MemorylessWindowAssumptions μ alpha W a b M W_bar fa ga)
    (psi : memorylessInvariantSet a b M ga) :
    memorylessInvariantSet a b M ga :=
  let hreg := memorylessWindowOp_regularity hp psi.2
  have hF_bdd : ∀ t ∈ Icc a b, ∀ x, |memorylessWindowOpF μ alpha W a fa
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1.1)
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1.2) t x| ≤ 2 * M :=
    fun _ ht x ↦ (memorylessWindowOp_pointwise_bounds hp psi.2 ht x).2
  have hG_bdd : ∀ t ∈ Icc a b, ∀ x, |memorylessWindowOpG μ W a ga
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1.1)
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1.2) t x| ≤ M := fun _ ht x ↦ by
    have hb := (memorylessWindowOp_pointwise_bounds hp psi.2 ht x).1
    rw [abs_of_nonneg hb.1]
    exact hb.2.trans (hp.ga_le_M x)
  let tildeF := boundedTimeFieldMk
    (memorylessWindowOpF μ alpha W a fa
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1.1)
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1.2))
    hreg.1 (2 * M) hF_bdd
  let tildeG := boundedTimeFieldMk
    (memorylessWindowOpG μ W a ga
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1.1)
      (boundedTimeFieldExtend hp.a_lt_b.le psi.1.2))
    hreg.2.1 M hG_bdd
  ⟨(tildeF, tildeG),
    mem_memorylessInvariantSet_iff.mpr
      ⟨fun t x ↦ (memorylessWindowOp_pointwise_bounds hp psi.2 t.2 x).1,
       fun t x ↦ hF_bdd t.1 t.2 x,
       fun t ↦ hreg.2.2.1 t.1 t.2,
       fun t ↦ hreg.2.2.2 t.1 t.2⟩⟩

/-- Pointwise evaluation of the firing component of `memorylessWindowMap`. -/
@[simp, grind =]
theorem memorylessWindowMap_fst_apply {μ : Measure X}
    {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {a b M W_bar : ℝ} {fa ga : X → ℝ}
    (hp : MemorylessWindowAssumptions μ alpha W a b M W_bar fa ga)
    (psi : memorylessInvariantSet a b M ga) (x : X) (t : Icc a b) :
    (memorylessWindowMap hp psi).1.1 x t =
      memorylessWindowOpF μ alpha W a fa
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1.1)
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1.2) t.1 x := rfl

/-- Pointwise evaluation of the green component of `memorylessWindowMap`. -/
@[simp, grind =]
theorem memorylessWindowMap_snd_apply {μ : Measure X}
    {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {a b M W_bar : ℝ} {fa ga : X → ℝ}
    (hp : MemorylessWindowAssumptions μ alpha W a b M W_bar fa ga)
    (psi : memorylessInvariantSet a b M ga) (x : X) (t : Icc a b) :
    (memorylessWindowMap hp psi).1.2 x t =
      memorylessWindowOpG μ W a ga
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1.1)
        (boundedTimeFieldExtend hp.a_lt_b.le psi.1.2) t.1 x := rfl

/-- Constant trajectory $(f_a, g_a) \in S_{[a, b]}$ witnessing that $S_{[a, b]}$ is nonempty. -/
noncomputable def memorylessInitialFieldPair {μ : Measure X}
    {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {a b M W_bar : ℝ} {fa ga : X → ℝ}
    (hp : MemorylessWindowAssumptions μ alpha W a b M W_bar fa ga) :
    memorylessInvariantSet a b M ga :=
  ⟨(boundedTimeFieldMk (fun _ x ↦ fa x) (fun _ ↦ continuousOn_const) (2 * M)
      (fun _ _ x ↦ by
        rw [abs_of_nonneg (hp.fa_nonneg x)]
        linarith [hp.ga_nonneg x, hp.fa_add_ga_le x, hp.M_pos]),
    boundedTimeFieldMk (fun _ x ↦ ga x) (fun _ ↦ continuousOn_const) M
      (fun _ _ x ↦ by
        rw [abs_of_nonneg (hp.ga_nonneg x)]
        exact hp.ga_le_M x)),
   ⟨fun _ x ↦ ⟨hp.ga_nonneg x, le_rfl⟩,
    fun _ x ↦ by
      rw [boundedTimeFieldMk_apply, abs_of_nonneg (hp.fa_nonneg x)]
      linarith [hp.ga_nonneg x, hp.fa_add_ga_le x, hp.M_pos],
    fun _ ↦ hp.fa_meas,
    fun _ ↦ hp.ga_meas⟩⟩

/-- Pointwise evaluation of the firing component of `memorylessInitialFieldPair`. -/
@[simp, grind =]
theorem memorylessInitialFieldPair_fst_apply {μ : Measure X}
    {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {a b M W_bar : ℝ} {fa ga : X → ℝ}
    (hp : MemorylessWindowAssumptions μ alpha W a b M W_bar fa ga) (x : X) (t : Icc a b) :
    (memorylessInitialFieldPair hp).1.1 x t = fa x := by rfl

/-- Pointwise evaluation of the green component of `memorylessInitialFieldPair`. -/
@[simp, grind =]
theorem memorylessInitialFieldPair_snd_apply {μ : Measure X}
    {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {a b M W_bar : ℝ} {fa ga : X → ℝ}
    (hp : MemorylessWindowAssumptions μ alpha W a b M W_bar fa ga) (x : X) (t : Icc a b) :
    (memorylessInitialFieldPair hp).1.2 x t = ga x := by rfl

/-- Under `MemorylessWindowAssumptions`, the invariant subset $S_{[a, b]}$ is nonempty. -/
theorem nonempty_memorylessInvariantSet {μ : Measure X}
    {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {a b M W_bar : ℝ} {fa ga : X → ℝ}
    (hp : MemorylessWindowAssumptions μ alpha W a b M W_bar fa ga) :
    Nonempty (memorylessInvariantSet a b M ga) :=
  ⟨memorylessInitialFieldPair hp⟩

end WindowSelfMap

/-! ### 2. Strict Contraction and Local Banach Fixed Point on $[a, b]$ -/

section WindowContraction

variable {X : Type*} [MeasurableSpace X]

/-- Bilinear windowed ignition difference estimate: for any $\psi_1, \psi_2 \in S_{[a, b]}$,
$t \in [a, b]$, and $\mathbf{x} \in X$:
$$\left|\int_a^t \big(a_1(\tau, \mathbf{x}) - a_2(\tau, \mathbf{x})\big)\,d\tau\right|
  \le \|\psi_1^G - \psi_2^G\|_\infty \big(2 M \mu.\mathrm{real}(X)\,\overline{W}\,(b - a)\big)
    + \|\psi_1^F - \psi_2^F\|_\infty \big(M \mu.\mathrm{real}(X)\,\overline{W}\,(b - a)\big)$$
$$\le \frac{1}{4}\|\psi_1^G - \psi_2^G\|_\infty + \frac{1}{8}\|\psi_1^F - \psi_2^F\|_\infty
  \le \frac{1}{3}\|\psi_1^G - \psi_2^G\|_\infty + \frac{1}{6}\|\psi_1^F - \psi_2^F\|_\infty.$$ -/
theorem abs_memorylessWindowIgnited_sub_le {μ : Measure X}
    {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {a b M W_bar : ℝ} {fa ga : X → ℝ}
    (hp : MemorylessWindowAssumptions μ alpha W a b M W_bar fa ga)
    {psi1 psi2 : BoundedTimePair X a b}
    (h1 : psi1 ∈ memorylessInvariantSet a b M ga)
    (h2 : psi2 ∈ memorylessInvariantSet a b M ga)
    {t : ℝ} (ht : t ∈ Icc a b) (x : X) :
    |memorylessWindowIgnited μ W a
        (boundedTimeFieldExtend hp.a_lt_b.le psi1.1)
        (boundedTimeFieldExtend hp.a_lt_b.le psi1.2) t x -
      memorylessWindowIgnited μ W a
        (boundedTimeFieldExtend hp.a_lt_b.le psi2.1)
        (boundedTimeFieldExtend hp.a_lt_b.le psi2.2) t x| ≤
      ‖psi1.2 - psi2.2‖ * (2 * M * μ.real Set.univ * W_bar * (b - a)) +
        ‖psi1.1 - psi2.1‖ * (M * μ.real Set.univ * W_bar * (b - a)) ∧
    ‖psi1.2 - psi2.2‖ * (2 * M * μ.real Set.univ * W_bar * (b - a)) +
        ‖psi1.1 - psi2.1‖ * (M * μ.real Set.univ * W_bar * (b - a)) ≤
      (1 / 4) * ‖psi1.2 - psi2.2‖ + (1 / 8) * ‖psi1.1 - psi2.1‖ ∧
    (1 / 4) * ‖psi1.2 - psi2.2‖ + (1 / 8) * ‖psi1.1 - psi2.1‖ ≤
      (1 / 3) * ‖psi1.2 - psi2.2‖ + (1 / 6) * ‖psi1.1 - psi2.1‖ := by
  have : IsFiniteMeasure μ := hp.isFiniteMeasure
  have hint1 : IntervalIntegrable (fun tau ↦
      fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi1.2) W
        (fun s y ↦ |boundedTimeFieldExtend hp.a_lt_b.le psi1.1 s y|) tau x) volume a t :=
    (intervalIntegrable_fireSpreadingFlux_of_mem hp h1 x).mono_set
      (uIcc_subset_uIcc_left (by rw [uIcc_of_le hp.a_lt_b.le]; exact ht))
  have hint2 : IntervalIntegrable (fun tau ↦
      fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi2.2) W
        (fun s y ↦ |boundedTimeFieldExtend hp.a_lt_b.le psi2.1 s y|) tau x) volume a t :=
    (intervalIntegrable_fireSpreadingFlux_of_mem hp h2 x).mono_set
      (uIcc_subset_uIcc_left (by rw [uIcc_of_le hp.a_lt_b.le]; exact ht))
  have hdiff_tau : ∀ tau ∈ Icc a t,
      |fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi1.2) W
          (fun s y ↦ |boundedTimeFieldExtend hp.a_lt_b.le psi1.1 s y|) tau x -
        fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi2.2) W
          (fun s y ↦ |boundedTimeFieldExtend hp.a_lt_b.le psi2.1 s y|) tau x| ≤
        ‖psi1.2 - psi2.2‖ * (2 * M * μ.real Set.univ * W_bar) +
          ‖psi1.1 - psi2.1‖ * (M * μ.real Set.univ * W_bar) := by
    intro tau htau
    have htau_ab : tau ∈ Icc a b := ⟨htau.1, htau.2.trans ht.2⟩
    have hy1 := integrable_flux_integrand_of_mem hp h1 htau_ab x
    have hy2 := integrable_flux_integrand_of_mem hp h2 htau_ab x
    rw [fireSpreadingFlux_def, fireSpreadingFlux_def, ← integral_sub hy1 hy2]
    have hpt : ∀ y,
        ‖boundedTimeFieldExtend hp.a_lt_b.le psi1.2 tau x * W tau x y *
            |boundedTimeFieldExtend hp.a_lt_b.le psi1.1 tau y| -
          boundedTimeFieldExtend hp.a_lt_b.le psi2.2 tau x * W tau x y *
            |boundedTimeFieldExtend hp.a_lt_b.le psi2.1 tau y|‖ ≤
          ‖psi1.2 - psi2.2‖ * (2 * M * W_bar) +
            ‖psi1.1 - psi2.1‖ * (M * W_bar) := by
      intro y
      set g1 := boundedTimeFieldExtend hp.a_lt_b.le psi1.2 tau x
      set g2 := boundedTimeFieldExtend hp.a_lt_b.le psi2.2 tau x
      set f1 := boundedTimeFieldExtend hp.a_lt_b.le psi1.1 tau y
      set f2 := boundedTimeFieldExtend hp.a_lt_b.le psi2.1 tau y
      have hg_diff : |g1 - g2| ≤ ‖psi1.2 - psi2.2‖ :=
        abs_sub_boundedTimeFieldExtend_le_norm hp.a_lt_b.le psi1.2 psi2.2 tau x
      have hf_diff : |(|f1| - |f2|)| ≤ ‖psi1.1 - psi2.1‖ :=
        (abs_abs_sub_abs_le_abs_sub f1 f2).trans
          (abs_sub_boundedTimeFieldExtend_le_norm hp.a_lt_b.le psi1.1 psi2.1 tau y)
      have hf2_le : |f2| ≤ 2 * M := by
        rw [show f2 = boundedTimeFieldExtend hp.a_lt_b.le psi2.1 tau y from rfl,
          boundedTimeFieldExtend_of_mem hp.a_lt_b.le psi2.1 htau_ab]
        exact h2.2.1 ⟨tau, htau_ab⟩ y
      have hg1_bounds : 0 ≤ g1 ∧ g1 ≤ M := by
        rw [show g1 = boundedTimeFieldExtend hp.a_lt_b.le psi1.2 tau x from rfl,
          boundedTimeFieldExtend_of_mem hp.a_lt_b.le psi1.2 htau_ab]
        have hg := h1.1 ⟨tau, htau_ab⟩ x
        exact ⟨hg.1, hg.2.trans (hp.ga_le_M x)⟩
      have hW_b : 0 ≤ W tau x y ∧ W tau x y ≤ W_bar :=
        ⟨hp.W_nonneg tau htau_ab x y, hp.W_le tau htau_ab x y⟩
      have hid : g1 * W tau x y * |f1| - g2 * W tau x y * |f2| =
          (g1 - g2) * |f2| * W tau x y + (|f1| - |f2|) * g1 * W tau x y := by ring
      rw [Real.norm_eq_abs, hid]
      calc |(g1 - g2) * |f2| * W tau x y + (|f1| - |f2|) * g1 * W tau x y|
          ≤ |g1 - g2| * |f2| * W tau x y + |(|f1| - |f2|)| * g1 * W tau x y := by
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul, abs_mul, abs_abs, abs_of_nonneg hW_b.1,
              abs_mul, abs_mul, abs_of_nonneg hg1_bounds.1, abs_of_nonneg hW_b.1]
        _ ≤ ‖psi1.2 - psi2.2‖ * (2 * M) * W_bar + ‖psi1.1 - psi2.1‖ * M * W_bar :=
            add_le_add
              (mul_le_mul (mul_le_mul hg_diff hf2_le (abs_nonneg _) (norm_nonneg _)) hW_b.2 hW_b.1
                (mul_nonneg (norm_nonneg _) (mul_nonneg zero_le_two hp.M_pos.le)))
              (mul_le_mul (mul_le_mul hf_diff hg1_bounds.2 hg1_bounds.1 (norm_nonneg _)) hW_b.2
                hW_b.1 (mul_nonneg (norm_nonneg _) hp.M_pos.le))
        _ = ‖psi1.2 - psi2.2‖ * (2 * M * W_bar) + ‖psi1.1 - psi2.1‖ * (M * W_bar) := by ring
    calc |∫ y, (boundedTimeFieldExtend hp.a_lt_b.le psi1.2 tau x * W tau x y *
              |boundedTimeFieldExtend hp.a_lt_b.le psi1.1 tau y| -
            boundedTimeFieldExtend hp.a_lt_b.le psi2.2 tau x * W tau x y *
              |boundedTimeFieldExtend hp.a_lt_b.le psi2.1 tau y|) ∂μ|
        ≤ ∫ y, ‖boundedTimeFieldExtend hp.a_lt_b.le psi1.2 tau x * W tau x y *
              |boundedTimeFieldExtend hp.a_lt_b.le psi1.1 tau y| -
            boundedTimeFieldExtend hp.a_lt_b.le psi2.2 tau x * W tau x y *
              |boundedTimeFieldExtend hp.a_lt_b.le psi2.1 tau y|‖ ∂μ :=
          (Real.norm_eq_abs _).symm ▸ norm_integral_le_integral_norm _
      _ ≤ ∫ _, (‖psi1.2 - psi2.2‖ * (2 * M * W_bar) +
            ‖psi1.1 - psi2.1‖ * (M * W_bar)) ∂μ :=
          integral_mono (hy1.sub hy2).norm (integrable_const _) hpt
      _ = ‖psi1.2 - psi2.2‖ * (2 * M * μ.real Set.univ * W_bar) +
            ‖psi1.1 - psi2.1‖ * (M * μ.real Set.univ * W_bar) := by
          rw [integral_const, smul_eq_mul]; ring
  have hmain : |memorylessWindowIgnited μ W a
      (boundedTimeFieldExtend hp.a_lt_b.le psi1.1)
      (boundedTimeFieldExtend hp.a_lt_b.le psi1.2) t x -
      memorylessWindowIgnited μ W a
        (boundedTimeFieldExtend hp.a_lt_b.le psi2.1)
        (boundedTimeFieldExtend hp.a_lt_b.le psi2.2) t x| ≤
      ‖psi1.2 - psi2.2‖ * (2 * M * μ.real Set.univ * W_bar * (b - a)) +
        ‖psi1.1 - psi2.1‖ * (M * μ.real Set.univ * W_bar * (b - a)) := by
    rw [memorylessWindowIgnited_def, memorylessWindowIgnited_def,
      ← intervalIntegral.integral_sub hint1 hint2]
    calc |∫ tau in a..t, (fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi1.2) W
              (fun s y ↦ |boundedTimeFieldExtend hp.a_lt_b.le psi1.1 s y|) tau x -
            fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi2.2) W
              (fun s y ↦ |boundedTimeFieldExtend hp.a_lt_b.le psi2.1 s y|) tau x)|
        ≤ ∫ tau in a..t, ‖fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi1.2) W
              (fun s y ↦ |boundedTimeFieldExtend hp.a_lt_b.le psi1.1 s y|) tau x -
            fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi2.2) W
              (fun s y ↦ |boundedTimeFieldExtend hp.a_lt_b.le psi2.1 s y|) tau x‖ :=
          (Real.norm_eq_abs _).symm ▸ intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ _ in a..t, (‖psi1.2 - psi2.2‖ * (2 * M * μ.real Set.univ * W_bar) +
            ‖psi1.1 - psi2.1‖ * (M * μ.real Set.univ * W_bar)) := by
          refine intervalIntegral.integral_mono_on ht.1 (hint1.sub hint2).norm
            intervalIntegrable_const fun tau htau ↦ ?_
          simpa only [Real.norm_eq_abs] using hdiff_tau tau htau
      _ = (t - a) * (‖psi1.2 - psi2.2‖ * (2 * M * μ.real Set.univ * W_bar) +
            ‖psi1.1 - psi2.1‖ * (M * μ.real Set.univ * W_bar)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ (b - a) * (‖psi1.2 - psi2.2‖ * (2 * M * μ.real Set.univ * W_bar) +
            ‖psi1.1 - psi2.1‖ * (M * μ.real Set.univ * W_bar)) := by
          refine mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) ?_
          exact add_nonneg
            (mul_nonneg (norm_nonneg _)
              (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hp.M_pos.le) ENNReal.toReal_nonneg)
                hp.W_bar_nonneg))
            (mul_nonneg (norm_nonneg _)
              (mul_nonneg (mul_nonneg hp.M_pos.le ENNReal.toReal_nonneg) hp.W_bar_nonneg))
      _ = ‖psi1.2 - psi2.2‖ * (2 * M * μ.real Set.univ * W_bar * (b - a)) +
            ‖psi1.1 - psi2.1‖ * (M * μ.real Set.univ * W_bar * (b - a)) := by ring
  have hstep1 : 2 * M * μ.real Set.univ * W_bar * (b - a) ≤ 1 / 4 := hp.step_small
  have hstep2 : M * μ.real Set.univ * W_bar * (b - a) ≤ 1 / 8 := by linarith
  have hquarter : ‖psi1.2 - psi2.2‖ * (2 * M * μ.real Set.univ * W_bar * (b - a)) +
      ‖psi1.1 - psi2.1‖ * (M * μ.real Set.univ * W_bar * (b - a)) ≤
      (1 / 4) * ‖psi1.2 - psi2.2‖ + (1 / 8) * ‖psi1.1 - psi2.1‖ :=
    add_le_add ((mul_le_mul_of_nonneg_left hstep1 (norm_nonneg _)).trans_eq (by ring))
      ((mul_le_mul_of_nonneg_left hstep2 (norm_nonneg _)).trans_eq (by ring))
  have hthird : (1 / 4) * ‖psi1.2 - psi2.2‖ + (1 / 8) * ‖psi1.1 - psi2.1‖ ≤
      (1 / 3) * ‖psi1.2 - psi2.2‖ + (1 / 6) * ‖psi1.1 - psi2.1‖ := by
    have hn1 : 0 ≤ ‖psi1.1 - psi2.1‖ := norm_nonneg _
    have hn2 : 0 ≤ ‖psi1.2 - psi2.2‖ := norm_nonneg _
    linarith
  exact ⟨hmain, hquarter, hthird⟩

/-- Componentwise contraction bounds for `memorylessWindowMap`:
$\|\widetilde{\psi}_1^F - \widetilde{\psi}_2^F\|_\infty \le \frac{7}{8}\|(\psi_1^F, \psi_1^G) -
(\psi_2^F, \psi_2^G)\|_\infty \le \frac{11}{12}\|(\psi_1^F, \psi_1^G) - (\psi_2^F,
\psi_2^G)\|_\infty$ and
$\|\widetilde{\psi}_1^G - \widetilde{\psi}_2^G\|_\infty \le \frac{3}{8}\|(\psi_1^F, \psi_1^G) -
(\psi_2^F, \psi_2^G)\|_\infty \le \frac{1}{2}\|(\psi_1^F, \psi_1^G) - (\psi_2^F,
\psi_2^G)\|_\infty$. -/
theorem memorylessWindowMap_component_contraction {μ : Measure X}
    {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {a b M W_bar : ℝ} {fa ga : X → ℝ}
    (hp : MemorylessWindowAssumptions μ alpha W a b M W_bar fa ga)
    (psi1 psi2 : memorylessInvariantSet a b M ga) :
    ‖(memorylessWindowMap hp psi1).1.1 - (memorylessWindowMap hp psi2).1.1‖ ≤
      (7 / 8 : ℝ) * ‖psi1.1 - psi2.1‖ ∧
    (7 / 8 : ℝ) * ‖psi1.1 - psi2.1‖ ≤ (11 / 12 : ℝ) * ‖psi1.1 - psi2.1‖ ∧
    ‖(memorylessWindowMap hp psi1).1.2 - (memorylessWindowMap hp psi2).1.2‖ ≤
      (3 / 8 : ℝ) * ‖psi1.1 - psi2.1‖ ∧
    (3 / 8 : ℝ) * ‖psi1.1 - psi2.1‖ ≤ (1 / 2 : ℝ) * ‖psi1.1 - psi2.1‖ := by
  set extF1 := boundedTimeFieldExtend hp.a_lt_b.le psi1.1.1
  set extG1 := boundedTimeFieldExtend hp.a_lt_b.le psi1.1.2
  set extF2 := boundedTimeFieldExtend hp.a_lt_b.le psi2.1.1
  set extG2 := boundedTimeFieldExtend hp.a_lt_b.le psi2.1.2
  have hn_tot : 0 ≤ ‖psi1.1 - psi2.1‖ := norm_nonneg _
  have hnorm_fst : ‖psi1.1.1 - psi2.1.1‖ ≤ ‖psi1.1 - psi2.1‖ := by
    rw [Prod.norm_def]; exact le_max_left _ _
  have hnorm_snd : ‖psi1.1.2 - psi2.1.2‖ ≤ ‖psi1.1 - psi2.1‖ := by
    rw [Prod.norm_def]; exact le_max_right _ _
  have hF_le : ‖(memorylessWindowMap hp psi1).1.1 - (memorylessWindowMap hp psi2).1.1‖ ≤
      (7 / 8 : ℝ) * ‖psi1.1 - psi2.1‖ := by
    refine norm_sub_boundedTimeField_le_of_forall_le (by positivity) fun t x ↦ ?_
    rw [memorylessWindowMap_fst_apply, memorylessWindowMap_fst_apply,
      memorylessWindowOpF_def, memorylessWindowOpF_def]
    have hI := abs_memorylessWindowIgnited_sub_le hp psi1.2 psi2.2 t.2 x
    have hI_le := hI.1.trans hI.2.1
    have hsub_t : uIcc a t.1 ⊆ uIcc a b :=
      uIcc_subset_uIcc_left (by rw [uIcc_of_le hp.a_lt_b.le]; exact t.2)
    have hint1 : IntervalIntegrable (fun tau ↦ alpha tau x * extF1 tau x) volume a t.1 :=
      (intervalIntegrable_windowBurnt_of_mem hp psi1.1.1 x).mono_set hsub_t
    have hint2 : IntervalIntegrable (fun tau ↦ alpha tau x * extF2 tau x) volume a t.1 :=
      (intervalIntegrable_windowBurnt_of_mem hp psi2.1.1 x).mono_set hsub_t
    have hint_at : IntervalIntegrable (fun tau ↦ alpha tau x) volume a t.1 :=
      (hp.alpha_intervalIntegrable x).mono_set hsub_t
    have hint_tb : IntervalIntegrable (fun tau ↦ alpha tau x) volume t.1 b :=
      (hp.alpha_intervalIntegrable x).mono_set
        (uIcc_subset_uIcc_right (by rw [uIcc_of_le hp.a_lt_b.le]; exact t.2))
    have hB_le : |memorylessWindowBurnt alpha a extF1 t.1 x -
        memorylessWindowBurnt alpha a extF2 t.1 x| ≤
        (1 / 2) * ‖psi1.1.1 - psi2.1.1‖ := by
      rw [memorylessWindowBurnt_def, memorylessWindowBurnt_def,
        ← intervalIntegral.integral_sub hint1 hint2]
      calc |∫ tau in a..t.1, (alpha tau x * extF1 tau x - alpha tau x * extF2 tau x)|
          ≤ ∫ tau in a..t.1, ‖alpha tau x * extF1 tau x - alpha tau x * extF2 tau x‖ :=
            (Real.norm_eq_abs _).symm ▸ intervalIntegral.norm_integral_le_integral_norm t.2.1
        _ ≤ ∫ tau in a..t.1, alpha tau x * ‖psi1.1.1 - psi2.1.1‖ := by
            refine intervalIntegral.integral_mono_on t.2.1 (hint1.sub hint2).norm
              (hint_at.mul_const _) fun tau htau ↦ ?_
            have htau_ab : tau ∈ Icc a b := ⟨htau.1, htau.2.trans t.2.2⟩
            rw [← mul_sub, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (hp.alpha_nonneg tau htau_ab x)]
            exact mul_le_mul_of_nonneg_left
              (abs_sub_boundedTimeFieldExtend_le_norm hp.a_lt_b.le psi1.1.1 psi2.1.1 tau x)
              (hp.alpha_nonneg tau htau_ab x)
        _ = (∫ tau in a..t.1, alpha tau x) * ‖psi1.1.1 - psi2.1.1‖ :=
            intervalIntegral.integral_mul_const _ _
        _ ≤ (∫ tau in a..b, alpha tau x) * ‖psi1.1.1 - psi2.1.1‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have hsub := (intervalIntegral.integral_add_adjacent_intervals hint_at hint_tb).symm
            have htb_nn : 0 ≤ ∫ tau in t.1..b, alpha tau x :=
              intervalIntegral.integral_nonneg t.2.2 fun tau htau ↦
                hp.alpha_nonneg tau ⟨t.2.1.trans htau.1, htau.2⟩ x
            linarith
        _ ≤ (1 / 2) * ‖psi1.1.1 - psi2.1.1‖ :=
            mul_le_mul_of_nonneg_right (hp.alpha_integral_le x) (norm_nonneg _)
    calc |(fa x - memorylessWindowBurnt alpha a extF1 t.1 x +
            memorylessWindowIgnited μ W a extF1 extG1 t.1 x) -
          (fa x - memorylessWindowBurnt alpha a extF2 t.1 x +
            memorylessWindowIgnited μ W a extF2 extG2 t.1 x)|
        = |(memorylessWindowIgnited μ W a extF1 extG1 t.1 x -
            memorylessWindowIgnited μ W a extF2 extG2 t.1 x) -
           (memorylessWindowBurnt alpha a extF1 t.1 x -
            memorylessWindowBurnt alpha a extF2 t.1 x)| := by congr 1; ring
      _ ≤ (1 / 4) * ‖psi1.1.2 - psi2.1.2‖ + (1 / 8) * ‖psi1.1.1 - psi2.1.1‖ +
            (1 / 2) * ‖psi1.1.1 - psi2.1.1‖ := (abs_sub _ _).trans (add_le_add hI_le hB_le)
      _ ≤ (7 / 8 : ℝ) * ‖psi1.1 - psi2.1‖ := by linarith
  have hG_le : ‖(memorylessWindowMap hp psi1).1.2 - (memorylessWindowMap hp psi2).1.2‖ ≤
      (3 / 8 : ℝ) * ‖psi1.1 - psi2.1‖ := by
    refine norm_sub_boundedTimeField_le_of_forall_le (by positivity) fun t x ↦ ?_
    rw [memorylessWindowMap_snd_apply, memorylessWindowMap_snd_apply,
      memorylessWindowOpG_def, memorylessWindowOpG_def]
    have hI := abs_memorylessWindowIgnited_sub_le hp psi1.2 psi2.2 t.2 x
    have hI_le := hI.1.trans hI.2.1
    have hidG : (ga x - memorylessWindowIgnited μ W a extF1 extG1 t.1 x) -
        (ga x - memorylessWindowIgnited μ W a extF2 extG2 t.1 x) =
        -(memorylessWindowIgnited μ W a extF1 extG1 t.1 x -
          memorylessWindowIgnited μ W a extF2 extG2 t.1 x) := by ring
    rw [hidG, abs_neg]
    linarith
  refine ⟨hF_le, by linarith, hG_le, by linarith⟩

/-- Contraction constant $7 / 8 < 1$ for `memorylessWindowMap` on the complete nonempty metric
space `memorylessInvariantSet a b M ga`. -/
theorem contractingWith_memorylessWindowMap {μ : Measure X}
    {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {a b M W_bar : ℝ} {fa ga : X → ℝ}
    (hp : MemorylessWindowAssumptions μ alpha W a b M W_bar fa ga) :
    ContractingWith (7 / 8 : ℝ≥0) (memorylessWindowMap hp) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun psi1 psi2 ↦ ?_⟩
  have hc := memorylessWindowMap_component_contraction hp psi1 psi2
  change dist (memorylessWindowMap hp psi1).1 (memorylessWindowMap hp psi2).1 ≤
    (7 / 8 : ℝ) * dist psi1.1 psi2.1
  rw [dist_eq_norm, dist_eq_norm, Prod.norm_def]
  exact max_le hc.1 (hc.2.2.1.trans (by linarith [norm_nonneg (psi1.1 - psi2.1)]))

/-- Unique local fixed point on $[a, b]$ in $S_{[a, b]}$ obtained from Banach's fixed-point
theorem. -/
@[expose] noncomputable def memorylessWindowFixedPt {μ : Measure X}
    {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {a b M W_bar : ℝ} {fa ga : X → ℝ}
    (hp : MemorylessWindowAssumptions μ alpha W a b M W_bar fa ga) :
    memorylessInvariantSet a b M ga :=
  let : CompleteSpace (memorylessInvariantSet a b M ga) :=
    (isComplete_memorylessInvariantSet a b M ga).completeSpace_coe
  let : Nonempty (memorylessInvariantSet a b M ga) := nonempty_memorylessInvariantSet hp
  (contractingWith_memorylessWindowMap hp).fixedPoint (memorylessWindowMap hp)

/-- `memorylessWindowFixedPt hp` is a fixed point of `memorylessWindowMap hp`. -/
theorem memorylessWindowFixedPt_isFixedPt {μ : Measure X}
    {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {a b M W_bar : ℝ} {fa ga : X → ℝ}
    (hp : MemorylessWindowAssumptions μ alpha W a b M W_bar fa ga) :
    IsFixedPt (memorylessWindowMap hp) (memorylessWindowFixedPt hp) := by
  let : CompleteSpace (memorylessInvariantSet a b M ga) :=
    (isComplete_memorylessInvariantSet a b M ga).completeSpace_coe
  let : Nonempty (memorylessInvariantSet a b M ga) := nonempty_memorylessInvariantSet hp
  exact (contractingWith_memorylessWindowMap hp).fixedPoint_isFixedPt

/-- Any fixed point of `memorylessWindowMap hp` in $S_{[a, b]}$ equals
`memorylessWindowFixedPt hp`. -/
theorem memorylessWindowFixedPt_unique {μ : Measure X}
    {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {a b M W_bar : ℝ} {fa ga : X → ℝ}
    (hp : MemorylessWindowAssumptions μ alpha W a b M W_bar fa ga)
    {psi : memorylessInvariantSet a b M ga} (hpsi : IsFixedPt (memorylessWindowMap hp) psi) :
    psi = memorylessWindowFixedPt hp := by
  let : CompleteSpace (memorylessInvariantSet a b M ga) :=
    (isComplete_memorylessInvariantSet a b M ga).completeSpace_coe
  let : Nonempty (memorylessInvariantSet a b M ga) := nonempty_memorylessInvariantSet hp
  exact (contractingWith_memorylessWindowMap hp).fixedPoint_unique hpsi

/-- Pointwise windowed integral equations satisfied by `memorylessWindowFixedPt hp` for all
$t \in [a, b]$ and $\mathbf{x} \in X$. -/
theorem memorylessWindowFixedPt_eq {μ : Measure X}
    {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {a b M W_bar : ℝ} {fa ga : X → ℝ}
    (hp : MemorylessWindowAssumptions μ alpha W a b M W_bar fa ga)
    {t : ℝ} (ht : t ∈ Icc a b) (x : X) :
    boundedTimeFieldExtend hp.a_lt_b.le (memorylessWindowFixedPt hp).1.1 t x =
      memorylessWindowOpF μ alpha W a fa
        (boundedTimeFieldExtend hp.a_lt_b.le (memorylessWindowFixedPt hp).1.1)
        (boundedTimeFieldExtend hp.a_lt_b.le (memorylessWindowFixedPt hp).1.2) t x ∧
    boundedTimeFieldExtend hp.a_lt_b.le (memorylessWindowFixedPt hp).1.2 t x =
      memorylessWindowOpG μ W a ga
        (boundedTimeFieldExtend hp.a_lt_b.le (memorylessWindowFixedPt hp).1.1)
        (boundedTimeFieldExtend hp.a_lt_b.le (memorylessWindowFixedPt hp).1.2) t x := by
  have hfix := memorylessWindowFixedPt_isFixedPt hp
  have heq1 : (memorylessWindowMap hp (memorylessWindowFixedPt hp)).1.1 =
      (memorylessWindowFixedPt hp).1.1 :=
    congr_arg (fun z : memorylessInvariantSet a b M ga ↦ z.1.1) hfix.eq
  have heq2 : (memorylessWindowMap hp (memorylessWindowFixedPt hp)).1.2 =
      (memorylessWindowFixedPt hp).1.2 :=
    congr_arg (fun z : memorylessInvariantSet a b M ga ↦ z.1.2) hfix.eq
  refine ⟨?_, ?_⟩
  · rw [boundedTimeFieldExtend_of_mem hp.a_lt_b.le _ ht]
    conv_lhs => rw [← heq1]
    exact memorylessWindowMap_fst_apply hp (memorylessWindowFixedPt hp) x ⟨t, ht⟩
  · rw [boundedTimeFieldExtend_of_mem hp.a_lt_b.le _ ht]
    conv_lhs => rw [← heq2]
    exact memorylessWindowMap_snd_apply hp (memorylessWindowFixedPt hp) x ⟨t, ht⟩

end WindowContraction

end Papers.arxiv_2309_00660

end
