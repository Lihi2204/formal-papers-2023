module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Explicit Expressions for Moments of the Duration of a 3-Player Gambler's Ruin",
   arXiv:2309.08762 (arXiv:2309.08762v1), https://arxiv.org/abs/2309.08762. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Probability.Moments.Central
public import PaperLib.Probability.RandomWalk.GamblerRuin.HitBefore
public import TauCeti.Probability.GeneratingFunction
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.CoveringHittingTimes.TailBounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.MarkovChain.FiniteEntrance
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Finite-Slice Duration Moments, PGF Recurrences, and Discrete Poisson Comparison

This module develops the general discrete-time Markov chain duration framework used across the
two-player, three-player, and `k`-player gambler's ruin models in `arXiv:2309.08762v1`.

Given a Markov kernel `κS` on a state space `S` and an absorbing boundary `A ⊆ S`, whenever an
intertwining map `ι : F → S` from a finite slice `F` satisfies `(κF x).map ι = κS (ι x)` and
`ι ⁻¹' A` is accessible from every state in `F`, we establish:

* Almost-sure finiteness of `ruinTime A` and uniform exponential tail integrability.
* Analyticity of `pgf (ruinDuration A)` around `0` and `1`, Taylor expansion around `y = 1` with
  binomial-moment coefficients `binomMoment κS A (ι x) i`, and the one-step PGF and
  binomial-moment recurrences.
* Stirling conversion from binomial moments to raw moments.
* Discrete maximum-principle uniqueness (`eq_of_finite_slice_poisson_eq`) and the discrete
  superharmonic comparison inequality (`abs_le_of_finite_slice_poisson_le`), which bounds the
  solution error on a slice by the defect times the expected duration `binomMoment κS A (ι x) 1`.

## Main declarations

* `Papers.arxiv_2309_08762.ruinTime`, `Papers.arxiv_2309_08762.ruinDuration`,
  `Papers.arxiv_2309_08762.binomMoment`: hitting time, finite duration, and binomial moments.
* `Papers.arxiv_2309_08762.finite_slice_moments_api`,
  `Papers.arxiv_2309_08762.hasSum_taylor_at_one_of_ball`,
  `Papers.arxiv_2309_08762.finite_slice_pgf_hasSum_at_one`,
  `Papers.arxiv_2309_08762.pgf_ruinDuration_eq_one_of_mem`,
  `Papers.arxiv_2309_08762.finite_slice_pgf_step`,
  `Papers.arxiv_2309_08762.finite_slice_binomMoment_step`,
  `Papers.arxiv_2309_08762.rawMoment_eq_sum_stirling_binomMoment`: finite-slice PGF and moment
  API.
* `Papers.arxiv_2309_08762.eq_of_finite_poisson_eq`,
  `Papers.arxiv_2309_08762.eq_of_finite_slice_poisson_eq`,
  `Papers.arxiv_2309_08762.nonneg_of_finite_superharmonic`,
  `Papers.arxiv_2309_08762.abs_le_of_finite_slice_poisson_le`: discrete maximum principle and
  Poisson comparison bounds.

## Source correspondence

* `main.tex` lines 158, 259–309, 312–333 (PGF recurrence, Taylor
  expansion around `y = 1`, binomial-moment recurrence, Stirling conversion, and maximum principle).

## Formalization Notes

None in this module; printed discrepancies on lines 178 and 285 of `main.tex` are addressed in the
moment modules.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2309_08762

/-! ### Duration random variable, exponential tails, and PGF–binomial moment bridges -/

section GeneralDuration

/-- The first entrance time of the coordinate trajectory into a target boundary set `A ⊆ S`,
valued in `WithTop ℕ`. -/
def ruinTime {S : Type*} (A : Set S) (ω : ℕ → S) : WithTop ℕ :=
  hittingAfter (fun n w ↦ w n) A 0 ω

/-- Definitional unfolding of `ruinTime`. -/
theorem ruinTime_def {S : Type*} (A : Set S) (ω : ℕ → S) :
    ruinTime A ω = hittingAfter (fun n w ↦ w n) A 0 ω := (rfl)

/-- The finite duration random variable `D(ω) : ℕ`, obtained from `ruinTime A ω` by `WithTop.untopD
0`; on the full-measure event `{ω | ruinTime A ω ≠ ⊤}`, `(ruinDuration A ω : WithTop ℕ)` agrees
with `ruinTime A ω`. -/
def ruinDuration {S : Type*} (A : Set S) (ω : ℕ → S) : ℕ :=
  (ruinTime A ω).untopD 0

/-- Definitional unfolding of `ruinDuration`. -/
theorem ruinDuration_def {S : Type*} (A : Set S) (ω : ℕ → S) :
    ruinDuration A ω = (ruinTime A ω).untopD 0 := (rfl)

/-- Whenever `ruinTime A ω ≠ ⊤`, casting `ruinDuration A ω` back to `WithTop ℕ` recovers
`ruinTime A ω`. -/
theorem coe_ruinDuration_of_ne_top {S : Type*} {A : Set S} {ω : ℕ → S} (h : ruinTime A ω ≠ ⊤) :
    (ruinDuration A ω : WithTop ℕ) = ruinTime A ω := by
  cases hτ : ruinTime A ω with
  | top => exact absurd hτ h
  | coe n => rw [ruinDuration_def, hτ]; rfl

/-- For a measurable boundary set `A`, `ruinDuration A` is measurable. -/
@[fun_prop]
theorem measurable_ruinDuration {S : Type*} [MeasurableSpace S] {A : Set S} (hA : MeasurableSet A) :
    Measurable (ruinDuration A) := by
  have hτ : Measurable (ruinTime A) :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hA).measurable'
  exact (measurable_of_countable (fun t : WithTop ℕ ↦ t.untopD 0)).comp hτ

/-- Starting inside `A` makes `ruinDuration A ω = 0`. -/
theorem ruinDuration_eq_zero_of_mem {S : Type*} {A : Set S} {ω : ℕ → S} (h0 : ω 0 ∈ A) :
    ruinDuration A ω = 0 := by
  have hτ : ruinTime A ω = 0 := by
    rw [ruinTime_def]; exact le_bot_iff.mp (hittingAfter_le_of_mem le_rfl h0)
  rw [ruinDuration_def, hτ]; rfl

/-- Outside `A` on the finite-time locus, `ruinDuration A ω = 1 + ruinDuration A (shift S ω)`. -/
theorem ruinDuration_eq_one_add_shift_of_notMem {S : Type*} {A : Set S} {ω : ℕ → S}
    (h0 : ω 0 ∉ A) (hfin : ruinTime A ω ≠ ⊤) :
    ruinDuration A ω = 1 + ruinDuration A (shift S ω) := by
  have hshift : ruinTime A ω = 1 + ruinTime A (shift S ω) := by
    rw [ruinTime_def, ruinTime_def]
    have h01 : hittingAfter (fun n w ↦ w n) A 0 ω = hittingAfter (fun n w ↦ w n) A 1 ω := by
      apply WithTop.eq_of_forall_le_coe_iff; intro m
      rw [hittingAfter_le_iff (i := m), hittingAfter_le_iff (i := m)]
      refine ⟨fun ⟨j, ⟨_, hjm⟩, hjA⟩ ↦ ?_, fun ⟨j, ⟨_, hjm⟩, hjA⟩ ↦ ⟨j, ⟨Nat.zero_le _, hjm⟩, hjA⟩⟩
      rcases eq_or_ne j 0 with rfl | hj0
      · exact absurd hjA h0
      · exact ⟨j, ⟨Nat.pos_of_ne_zero hj0, hjm⟩, hjA⟩
    exact h01.trans (Kernel.hittingAfter_one_eq_one_add_shift A ω)
  cases hτ : ruinTime A ω with
  | top => exact absurd hτ hfin
  | coe m =>
    cases hτs : ruinTime A (shift S ω) with
    | top => rw [hτs] at hshift; exact absurd hshift (by simp [hτ])
    | coe n =>
      have hmn : m = 1 + n := by
        rw [hτ, hτs] at hshift
        exact WithTop.coe_eq_coe.mp (hshift.trans (WithTop.coe_add 1 n).symm)
      rw [ruinDuration_def, ruinDuration_def, hτ, hτs]
      exact hmn

/-- The `i`-th binomial moment `E[choose D i]` of the ruin duration started at `s`. -/
def binomMoment {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]
    (A : Set S) (s : S) (i : ℕ) : ℝ :=
  ∫ ω, ((ruinDuration A ω).choose i : ℝ) ∂markovChainLaw (Measure.dirac s) κ

/-- Definitional unfolding of `binomMoment`. -/
theorem binomMoment_def {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]
    (A : Set S) (s : S) (i : ℕ) :
    binomMoment κ A s i =
      ∫ ω, ((ruinDuration A ω).choose i : ℝ) ∂markovChainLaw (Measure.dirac s) κ := (rfl)

/-- The `0`-th binomial moment equals `1`. -/
@[simp, grind =]
theorem binomMoment_zero {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]
    (A : Set S) (s : S) : binomMoment κ A s 0 = 1 := by
  simp [binomMoment_def]

/-- Starting inside a measurable absorbing set `A`, every positive binomial moment vanishes. -/
theorem binomMoment_eq_zero_of_mem {S : Type*} [MeasurableSpace S] (κ : Kernel S S)
    [IsMarkovKernel κ] {A : Set S} (hA : MeasurableSet A) {s : S} (hs : s ∈ A) {i : ℕ}
    (hi : 0 < i) : binomMoment κ A s i = 0 := by
  rw [binomMoment_def]; refine integral_eq_zero_of_ae ?_
  filter_upwards [κ.ae_eval_zero_mem_of_mem hA hs] with ω hω
  rw [ruinDuration_eq_zero_of_mem hω, Nat.choose_eq_zero_iff.mpr hi, Nat.cast_zero]; rfl

/-- Multiplying the `i`-th binomial moment by `i!` gives the `i`-th factorial moment of
`ruinDuration`. -/
theorem factorial_mul_binomMoment_eq_factorialMoment {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (A : Set S) (s : S) (i : ℕ) :
    (i.factorial : ℝ) * binomMoment κ A s i =
      factorialMoment (fun ω ↦ (ruinDuration A ω : ℝ)) i (markovChainLaw (Measure.dirac s) κ) := by
  rw [binomMoment_def, factorialMoment_natCast, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  have h := Nat.descFactorial_eq_factorial_mul_choose (ruinDuration A ω) i
  dsimp only; exact_mod_cast h.symm

/-- For any finite-state kernel `κF` with accessible boundary `AF`, trajectories enter `AF`
almost surely and admit a uniform positive exponential moment. -/
private theorem finite_kernel_ae_ruinTime_ne_top_and_exp_integrable {F : Type*} [Finite F]
    [MeasurableSpace F] (κF : Kernel F F) [IsMarkovKernel κF]
    {AF : Set F} (hAF : MeasurableSet AF) (hreach : ∀ x : F, ∃ n, 0 < (κF ^ n) x AF) :
    (∀ x : F, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κF, ruinTime AF ω ≠ ⊤) ∧
      ∃ t : ℝ, 0 < t ∧ ∀ x : F,
        Integrable (fun ω ↦ Real.exp (t * (ruinDuration AF ω : ℝ)))
          (markovChainLaw (Measure.dirac x) κF) := by
  have hae : ∀ x : F, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κF, ruinTime AF ω ≠ ⊤ := fun x ↦
    κF.ae_hittingAfter_ne_top_of_finite hAF hreach (Measure.dirac x)
  obtain ⟨m, hm, hqm⟩ := κF.exists_maxHittingTail_lt_one_of_finite hAF hreach
  set q : ℝ≥0∞ := κF.maxHittingTail AF m
  have hq_real_lt : q.toReal < 1 := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal hqm.ne_top ENNReal.one_ne_top).mpr hqm
  let r : ℝ := max q.toReal (1 / 2)
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr_lt : r < 1 := max_lt hq_real_lt (by norm_num)
  let t : ℝ := -Real.log r / (2 * (m : ℝ))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ht_pos : 0 < t := div_pos (neg_pos.mpr (Real.log_neg hr_pos hr_lt)) (by positivity)
  have hblock : Real.exp (t * (m : ℝ)) * r < 1 := by
    have htm : t * (m : ℝ) = -Real.log r / 2 := by dsimp [t]; field_simp [hm_pos.ne']
    have het_lt : Real.exp (t * (m : ℝ)) < r⁻¹ := by
      rw [htm, neg_div, Real.exp_neg, inv_lt_inv₀ (Real.exp_pos _) hr_pos]
      calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr_pos.le).symm
        _ < Real.sqrt r := Real.sqrt_lt_sqrt (sq_nonneg r) (by nlinarith)
        _ = Real.exp (Real.log r / 2) := by
            rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr_pos, mul_one_div]
    have h := mul_lt_mul_of_pos_right het_lt hr_pos
    rwa [inv_mul_cancel₀ hr_pos.ne'] at h
  refine ⟨hae, t, ht_pos, fun x ↦ ?_⟩
  set P := markovChainLaw (Measure.dirac x) κF
  let Bk : ℕ → Set (ℕ → F) := fun k ↦
    {ω | ((k * m : ℕ) : WithTop ℕ) ≤ ruinTime AF ω} ∩
      {ω | ruinTime AF ω < (((k + 1) * m : ℕ) : WithTop ℕ)}
  have htail : ∀ k : ℕ, P.real {ω | ((k * m : ℕ) : WithTop ℕ) ≤ ruinTime AF ω} ≤ r ^ k := fun k ↦ by
    have hle := (κF.le_maxHittingTail AF (k * m) x).trans (κF.maxHittingTail_mul_le hAF k m)
    have hto := ENNReal.toReal_mono (ENNReal.pow_ne_top hqm.ne_top) hle
    rw [ENNReal.toReal_pow] at hto
    have hto' : P.real {ω | ((k * m : ℕ) : WithTop ℕ) ≤ ruinTime AF ω} ≤ q.toReal ^ k := by
      simpa only [measureReal_def, ruinTime_def] using hto
    exact hto'.trans (pow_le_pow_left₀ ENNReal.toReal_nonneg (le_max_left _ _) k)
  have hdom : ∀ k : ℕ, ∫⁻ ω in Bk k,
      ENNReal.ofReal (Real.exp (t * (ruinDuration AF ω : ℝ))) ∂P ≤
      ENNReal.ofReal (Real.exp (t * ((k + 1 : ℕ) * m : ℝ)) * r ^ k) := fun k ↦ by
    calc ∫⁻ ω in Bk k, ENNReal.ofReal (Real.exp (t * (ruinDuration AF ω : ℝ))) ∂P
        ≤ ∫⁻ _ in Bk k, ENNReal.ofReal (Real.exp (t * ((k + 1 : ℕ) * m : ℝ))) ∂P := by
          refine setLIntegral_mono (by fun_prop) fun ω hω ↦ ENNReal.ofReal_le_ofReal ?_
          rw [Real.exp_le_exp]
          have hfin : ruinTime AF ω ≠ ⊤ := (hω.2.trans_le le_top).ne
          have hlt : (ruinDuration AF ω : WithTop ℕ) < (((k + 1) * m : ℕ) : WithTop ℕ) := by
            rw [coe_ruinDuration_of_ne_top hfin]; exact hω.2
          have hle_real : (ruinDuration AF ω : ℝ) ≤ ((k + 1 : ℕ) * m : ℝ) := by
            exact_mod_cast (WithTop.coe_lt_coe.mp hlt).le
          exact mul_le_mul_of_nonneg_left hle_real ht_pos.le
      _ = ENNReal.ofReal (Real.exp (t * ((k + 1 : ℕ) * m : ℝ))) * P (Bk k) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (Real.exp (t * ((k + 1 : ℕ) * m : ℝ))) * ENNReal.ofReal (r ^ k) := by
          refine mul_le_mul_right ?_ _
          calc P (Bk k)
              ≤ P {ω | ((k * m : ℕ) : WithTop ℕ) ≤ ruinTime AF ω} :=
                measure_mono Set.inter_subset_left
            _ = ENNReal.ofReal (P.real {ω | ((k * m : ℕ) : WithTop ℕ) ≤ ruinTime AF ω}) :=
                (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
            _ ≤ ENNReal.ofReal (r ^ k) := ENNReal.ofReal_le_ofReal (htail k)
      _ = ENNReal.ofReal (Real.exp (t * ((k + 1 : ℕ) * m : ℝ)) * r ^ k) :=
          (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  have hsum : Summable fun k : ℕ ↦ Real.exp (t * ((k + 1 : ℕ) * m : ℝ)) * r ^ k := by
    have hrew : (fun k : ℕ ↦ Real.exp (t * ((k + 1 : ℕ) * m : ℝ)) * r ^ k) =
        fun k : ℕ ↦ Real.exp (t * (m : ℝ)) * (Real.exp (t * (m : ℝ)) * r) ^ k := by
      ext k
      have harg : t * ((k + 1 : ℕ) * m : ℝ) = t * (m : ℝ) + (k : ℝ) * (t * (m : ℝ)) := by
        push_cast; ring
      rw [harg, Real.exp_add, Real.exp_nat_mul, mul_pow]; ring
    rw [hrew]
    exact (summable_geometric_of_lt_one (by positivity) hblock).mul_left _
  have hmeas_exp : Measurable fun ω : ℕ → F ↦ Real.exp (t * (ruinDuration AF ω : ℝ)) :=
    (measurable_const.mul (measurable_from_top.comp (measurable_ruinDuration hAF))).exp
  refine ⟨hmeas_exp.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hfin_int : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * (ruinDuration AF ω : ℝ))) ∂P < ⊤ := by
    have hτ_meas : Measurable (ruinTime AF) :=
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hAF).measurable'
    have hBm : ∀ k, MeasurableSet (Bk k) := fun k ↦
      ((measurableSet_Ici :
        MeasurableSet (Set.Ici ((k * m : ℕ) : WithTop ℕ))).preimage hτ_meas).inter
        ((measurableSet_Iio :
          MeasurableSet (Set.Iio (((k + 1) * m : ℕ) : WithTop ℕ))).preimage hτ_meas)
    have hB_disj : Pairwise (Function.onFun Disjoint Bk) := fun i j hij ↦ by
      rw [Function.onFun, Set.disjoint_left]
      intro ω hi hj
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · have hle : (((i + 1) * m : ℕ) : WithTop ℕ) ≤ ((j * m : ℕ) : WithTop ℕ) := by
          exact_mod_cast Nat.mul_le_mul_right m (Nat.succ_le_of_lt hlt)
        exact not_lt_of_ge (hle.trans hj.1) hi.2
      · have hle : (((j + 1) * m : ℕ) : WithTop ℕ) ≤ ((i * m : ℕ) : WithTop ℕ) := by
          exact_mod_cast Nat.mul_le_mul_right m (Nat.succ_le_of_lt hlt)
        exact not_lt_of_ge (hle.trans hi.1) hj.2
    have hUnion : {ω : ℕ → F | ruinTime AF ω ≠ ⊤} = ⋃ k : ℕ, Bk k := by
      ext ω; simp only [Bk, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨fun hne ↦ ?_, fun ⟨k, hk⟩ ↦ (hk.2.trans_le le_top).ne⟩
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
      refine ⟨n / m, ?_, ?_⟩
      · rw [← hn]; exact Nat.cast_le.mpr (Nat.div_mul_le_self n m)
      · rw [← hn, mul_comm (n / m + 1) m]; exact Nat.cast_lt.mpr (Nat.lt_mul_div_succ n hm)
    have hae_mem : ∀ᵐ ω ∂P, ω ∈ ⋃ k : ℕ, Bk k := by rw [← hUnion]; exact hae x
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (t * (ruinDuration AF ω : ℝ))) ∂P
        = ∫⁻ ω, ENNReal.ofReal (Real.exp (t * (ruinDuration AF ω : ℝ)))
            ∂P.restrict (⋃ k : ℕ, Bk k) := by rw [Measure.restrict_eq_self_of_ae_mem hae_mem]
      _ = ∑' k : ℕ, ∫⁻ ω in Bk k, ENNReal.ofReal (Real.exp (t * (ruinDuration AF ω : ℝ))) ∂P := by
          rw [lintegral_iUnion hBm hB_disj]
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (Real.exp (t * ((k + 1 : ℕ) * m : ℝ)) * r ^ k) :=
          tsum_le_tsum hdom
      _ = ENNReal.ofReal (∑' k : ℕ, Real.exp (t * ((k + 1 : ℕ) * m : ℝ)) * r ^ k) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
      _ < ⊤ := ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hfin_int
  rw [Real.eNorm_of_nonneg (Real.exp_pos _).le]

/-- **Injected finite-slice theorem**: for a map `ι : F → S` from a finite slice `F` into a
discrete countable state space `S` intertwining `κF` and `κS`, if `ι ⁻¹' A` is accessible from
every state in `F`, then every start `ι x` admits almost-sure finite entrance, uniform exponential
integrability, all `Lp` moments, analyticity of `pgf` across `1`, Taylor series around `1`, and
derivative identification `iteratedDeriv i (pgf ...) 1 = i! * binomMoment ... i`. -/
theorem finite_slice_moments_api {F S : Type*} [Finite F]
    [MeasurableSpace F] [MeasurableSingletonClass F] [MeasurableSpace S]
    (κF : Kernel F F) [IsMarkovKernel κF] (κS : Kernel S S) [IsMarkovKernel κS]
    {ι : F → S} (hι_map : ∀ x : F, (κF x).map ι = κS (ι x))
    {A : Set S} (hA : MeasurableSet A)
    (hreach : ∀ x : F, ∃ n, 0 < (κF ^ n) x (ι ⁻¹' A)) :
    (∀ x : F, ∀ᵐ ω ∂markovChainLaw (Measure.dirac (ι x)) κS, ruinTime A ω ≠ ⊤) ∧
      (∃ t : ℝ, 0 < t ∧ ∀ x : F,
        Integrable (fun ω ↦ Real.exp (t * (ruinDuration A ω : ℝ)))
          (markovChainLaw (Measure.dirac (ι x)) κS)) ∧
      (∀ (x : F) (p : ℕ), MemLp (fun ω ↦ (ruinDuration A ω : ℝ)) p
        (markovChainLaw (Measure.dirac (ι x)) κS)) ∧
      (∀ (x : F) (i : ℕ),
        iteratedDeriv i (pgf (ruinDuration A) (markovChainLaw (Measure.dirac (ι x)) κS)) 1 =
          (i.factorial : ℝ) * binomMoment κS A (ι x) i) ∧
      (∃ t : ℝ, 0 < t ∧ ∀ x : F,
        HasFPowerSeriesOnBall
          (pgf (ruinDuration A) (markovChainLaw (Measure.dirac (ι x)) κS))
          (FormalMultilinearSeries.ofScalars ℝ fun k ↦
            ((markovChainLaw (Measure.dirac (ι x)) κS).map (ruinDuration A)).real {k})
          0 (ENNReal.ofReal (Real.exp t))) := by
  have hAF : MeasurableSet (ι ⁻¹' A) := MeasurableSet.of_discrete
  obtain ⟨haeF, t, ht_pos, hexpF⟩ :=
    finite_kernel_ae_ruinTime_ne_top_and_exp_integrable κF hAF hreach
  have hι_meas : Measurable ι := measurable_of_countable ι
  have hmap_meas : Measurable fun ω : ℕ → F ↦ fun n ↦ ι (ω n) :=
    measurable_pi_iff.mpr fun n ↦ hι_meas.comp (measurable_pi_apply n)
  have hpush : ∀ x : F,
      (markovChainLaw (Measure.dirac x) κF).map (fun ω n ↦ ι (ω n)) =
        markovChainLaw (Measure.dirac (ι x)) κS := fun x ↦ by
    have hc := Measure.markovChainLaw_map_comp (Measure.dirac x) κF κS hι_meas hι_map
    rwa [Measure.map_dirac' hι_meas x] at hc
  have hruin_comp : ∀ ω : ℕ → F,
      ruinTime A (fun n ↦ ι (ω n)) = ruinTime (ι ⁻¹' A) ω := fun ω ↦ by
    apply WithTop.eq_of_forall_le_coe_iff; intro m
    simp only [ruinTime_def, hittingAfter_le_iff, Set.mem_preimage]
  have hdur_comp : ∀ ω : ℕ → F,
      ruinDuration A (fun n ↦ ι (ω n)) = ruinDuration (ι ⁻¹' A) ω := fun ω ↦ by
    simp only [ruinDuration_def, hruin_comp]
  have haeS : ∀ x : F, ∀ᵐ ω ∂markovChainLaw (Measure.dirac (ι x)) κS, ruinTime A ω ≠ ⊤ := by
    intro x
    have hm_ne : MeasurableSet {ω : ℕ → S | ruinTime A ω ≠ ⊤} :=
      measurableSet_hittingAfter_coord_ne_top hA 0
    have hpre : (fun ω : ℕ → F ↦ fun n ↦ ι (ω n)) ⁻¹' {ω : ℕ → S | ruinTime A ω ≠ ⊤}ᶜ =
        {ω : ℕ → F | ruinTime (ι ⁻¹' A) ω ≠ ⊤}ᶜ := by
      ext ω; simp [hruin_comp]
    rw [← hpush x, ae_iff]
    change ((markovChainLaw (Measure.dirac x) κF).map (fun ω n ↦ ι (ω n)))
      {ω : ℕ → S | ruinTime A ω ≠ ⊤}ᶜ = 0
    rw [Measure.map_apply hmap_meas hm_ne.compl, hpre]
    exact ae_iff.mp (haeF x)
  have hexpS : ∀ x : F,
      Integrable (fun ω ↦ Real.exp (t * (ruinDuration A ω : ℝ)))
        (markovChainLaw (Measure.dirac (ι x)) κS) := by
    intro x
    rw [← hpush x, integrable_map_measure (by fun_prop) hmap_meas.aemeasurable]
    simpa only [Function.comp_def, hdur_comp] using hexpF x
  have hmemLp : ∀ (x : F) (p : ℕ), MemLp (fun ω ↦ (ruinDuration A ω : ℝ)) p
      (markovChainLaw (Measure.dirac (ι x)) κS) := by
    intro x p
    set P := markovChainLaw (Measure.dirac (ι x)) κS
    have hexp_neg : Integrable (fun ω ↦ Real.exp (-t * (ruinDuration A ω : ℝ))) P := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht_pos.le) (Nat.cast_nonneg _)
    have hpow : Integrable (fun ω ↦ (ruinDuration A ω : ℝ) ^ p) P :=
      integrable_pow_of_integrable_exp_mul ht_pos.ne' (hexpS x) hexp_neg p
    rcases eq_or_ne p 0 with rfl | hp0
    · simp only [Nat.cast_zero, memLp_zero_iff_aestronglyMeasurable]; fun_prop
    · have hm : AEStronglyMeasurable (fun ω ↦ (ruinDuration A ω : ℝ)) P := by fun_prop
      refine (memLp_norm_rpow_iff (p := (p : ℝ≥0∞)) (q := (p : ℝ≥0∞)) hm
        (Nat.cast_ne_zero.mpr hp0) (ENNReal.natCast_ne_top p)).mp ?_
      rw [ENNReal.div_self (Nat.cast_ne_zero.mpr hp0) (ENNReal.natCast_ne_top p),
        memLp_one_iff_integrable]
      refine hpow.congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), ENNReal.toReal_natCast, Real.rpow_natCast]
  have hpgf_law : ∀ x : F,
      pgf (ruinDuration A) (markovChainLaw (Measure.dirac (ι x)) κS) =
        pgf id ((markovChainLaw (Measure.dirac (ι x)) κS).map (ruinDuration A)) := fun x ↦ by
    ext y; exact (pgf_map (measurable_ruinDuration hA).aemeasurable y).symm
  have hexp_law : ∀ x : F,
      Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ)))
        ((markovChainLaw (Measure.dirac (ι x)) κS).map (ruinDuration A)) := fun x ↦ by
    rw [integrable_map_measure (by fun_prop) (measurable_ruinDuration hA).aemeasurable]
    exact hexpS x
  have hseries : ∀ x : F,
      HasFPowerSeriesOnBall
        (pgf (ruinDuration A) (markovChainLaw (Measure.dirac (ι x)) κS))
        (FormalMultilinearSeries.ofScalars ℝ fun k ↦
          ((markovChainLaw (Measure.dirac (ι x)) κS).map (ruinDuration A)).real {k})
        0 (ENNReal.ofReal (Real.exp t)) := fun x ↦ by
    rw [hpgf_law x]; exact hasFPowerSeriesOnBall_pgf_of_integrable_exp_mul_natCast (hexp_law x)
  have hderiv : ∀ (x : F) (i : ℕ),
      iteratedDeriv i (pgf (ruinDuration A) (markovChainLaw (Measure.dirac (ι x)) κS)) 1 =
        (i.factorial : ℝ) * binomMoment κS A (ι x) i := fun x i ↦ by
    rw [hpgf_law x, iteratedDeriv_pgf_one ht_pos (hexp_law x) i,
      integral_map (measurable_ruinDuration hA).aemeasurable (by fun_prop),
      factorial_mul_binomMoment_eq_factorialMoment, factorialMoment_natCast]
  exact ⟨haeS, ⟨t, ht_pos, hexpS⟩, hmemLp, hderiv, ⟨t, ht_pos, hseries⟩⟩

/-- **Taylor series around `y = 1`** from `HasFPowerSeriesOnBall` at `0` with radius `exp t`
(`0 < t`). -/
theorem hasSum_taylor_at_one_of_ball {f : ℝ → ℝ} {c : ℕ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c) 0
      (ENNReal.ofReal (Real.exp t)))
    {y : ℝ} (hy : |y - 1| < Real.exp t - 1) :
    HasSum (fun i : ℕ ↦ (iteratedDeriv i f 1 / (i.factorial : ℝ)) * (y - 1) ^ i) (f y) := by
  have h1_lt : (‖(1 : ℝ)‖₊ : ℝ≥0∞) < ENNReal.ofReal (Real.exp t) := by
    rw [nnNorm_one, ENNReal.coe_one, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos t)]
    exact Real.one_lt_exp_iff.mpr ht
  have hch := hf.changeOrigin h1_lt
  rw [zero_add] at hch
  have hy_ball : y - 1 ∈ Metric.eball (0 : ℝ)
      (ENNReal.ofReal (Real.exp t) - (‖(1 : ℝ)‖₊ : ℝ≥0∞)) := by
    rw [Metric.mem_eball, edist_zero_right, nnNorm_one, ENNReal.coe_one, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ zero_le_one, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht))]
    exact hy
  have hsum := hch.hasSum hy_ball
  rw [add_sub_cancel] at hsum
  refine hsum.congr_fun fun i ↦ ?_
  have hderiv : iteratedDeriv i f 1 =
      (i.factorial : ℝ) * ((FormalMultilinearSeries.ofScalars ℝ c).changeOrigin 1 i fun _ ↦ 1) := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    simpa only [nsmul_eq_mul] using (hch.factorial_smul 1 i).symm
  have hterm : ((FormalMultilinearSeries.ofScalars ℝ c).changeOrigin 1 i) (fun _ ↦ y - 1) =
      ((FormalMultilinearSeries.ofScalars ℝ c).changeOrigin 1 i (fun _ ↦ 1)) * (y - 1) ^ i := by
    have hfun : (fun _ : Fin i ↦ y - 1) = fun _ : Fin i ↦ (y - 1) • (1 : ℝ) := by
      ext; simp only [smul_eq_mul, mul_one]
    rw [hfun, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, Finset.prod_const,
      Finset.card_fin, mul_comm]
  rw [hterm, hderiv]
  have hfac : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  field_simp [hfac]

/-- **Taylor series around `y = 1` on a finite slice**: the PGF of `ruinDuration A` from `ι x₀`
expands as `∑_{i=0}^∞ binomMoment κS A (ι x₀) i * (y - 1)^i` in a positive neighborhood of `1`. -/
theorem finite_slice_pgf_hasSum_at_one {F S : Type*} [Finite F]
    [MeasurableSpace F] [MeasurableSingletonClass F] [MeasurableSpace S]
    (κF : Kernel F F) [IsMarkovKernel κF] (κS : Kernel S S) [IsMarkovKernel κS]
    {ι : F → S} (hι_map : ∀ x : F, (κF x).map ι = κS (ι x))
    {A : Set S} (hA : MeasurableSet A)
    (hreach : ∀ x : F, ∃ n, 0 < (κF ^ n) x (ι ⁻¹' A)) (x₀ : F) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : ℝ, |y - 1| < r →
      HasSum (fun i : ℕ ↦ binomMoment κS A (ι x₀) i * (y - 1) ^ i)
        (pgf (ruinDuration A) (markovChainLaw (Measure.dirac (ι x₀)) κS) y) := by
  have hapi := finite_slice_moments_api κF κS hι_map hA hreach
  obtain ⟨t, ht_pos, hser⟩ := hapi.2.2.2.2
  refine ⟨Real.exp t - 1, sub_pos.mpr (Real.one_lt_exp_iff.mpr ht_pos), fun y hy ↦ ?_⟩
  refine (hasSum_taylor_at_one_of_ball ht_pos (hser x₀) hy).congr_fun fun i ↦ ?_
  have hfac : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  rw [hapi.2.2.2.1 x₀ i, mul_div_cancel_left₀ _ hfac]

/-- Starting inside the boundary `A`, the duration PGF is identically `1`. -/
theorem pgf_ruinDuration_eq_one_of_mem {S : Type*} [MeasurableSpace S] (κ : Kernel S S)
    [IsMarkovKernel κ] {A : Set S} (hA : MeasurableSet A) {s : S} (hs : s ∈ A) (y : ℝ) :
    pgf (ruinDuration A) (markovChainLaw (Measure.dirac s) κ) y = 1 := by
  rw [pgf_def]
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac s) κ, y ^ ruinDuration A ω = 1 := by
    filter_upwards [κ.ae_eval_zero_mem_of_mem hA hs] with ω hω
    rw [ruinDuration_eq_zero_of_mem hω, pow_zero]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- **One-step PGF recursion** on a discrete state space: for `s ∉ A` with almost-sure finite exit
and integrable `y ^ D`, the PGF at `s` equals `y` times the `κ s`-integral of the PGFs at the next
states. -/
private theorem pgf_ruinDuration_step {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {A : Set S} (hA : MeasurableSet A)
    {s : S} (hs : s ∉ A) (y : ℝ)
    (hfin : ∀ᵐ ω ∂markovChainLaw (Measure.dirac s) κ, ruinTime A ω ≠ ⊤)
    (hnext_int : Integrable (fun ω ↦ y ^ ruinDuration A ω) (markovChainLaw (κ s) κ)) :
    pgf (ruinDuration A) (markovChainLaw (Measure.dirac s) κ) y =
      y * ∫ z, pgf (ruinDuration A) (markovChainLaw (Measure.dirac z) κ) y ∂(κ s) := by
  set P := markovChainLaw (Measure.dirac s) κ
  have hshift : P.map (shift S) = markovChainLaw (κ s) κ := by
    have h1 := Measure.markovChainLaw_map_shift_iterate (Measure.dirac s) κ 1
    simpa only [Function.iterate_one, pow_one, Measure.dirac_bind κ.measurable] using h1
  have hae_notMem : ∀ᵐ ω ∂P, ω 0 ∉ A := by
    simpa only [Set.mem_compl_iff] using κ.ae_eval_zero_mem_of_mem hA.compl hs
  have hae_pow : (fun ω : ℕ → S ↦ y ^ ruinDuration A ω) =ᵐ[P]
      fun ω : ℕ → S ↦ y * y ^ ruinDuration A (shift S ω) := by
    filter_upwards [hae_notMem, hfin] with ω h0 hτ
    rw [ruinDuration_eq_one_add_shift_of_notMem h0 hτ, pow_add, pow_one]
  have hLHS : pgf (ruinDuration A) P y =
      y * ∫ ω, y ^ ruinDuration A ω ∂markovChainLaw (κ s) κ := by
    rw [pgf_def, integral_congr_ae hae_pow, integral_const_mul, ← hshift,
      integral_map measurable_shift.aemeasurable
        ((measurable_const.pow (measurable_ruinDuration hA)).aestronglyMeasurable)]
  rw [hLHS, Measure.markovChainLaw_eq_comp]
  rw [Measure.markovChainLaw_eq_comp] at hnext_int
  rw [Measure.integral_bind (K := κ.markovChainKernel) (μ := κ s)
    κ.markovChainKernel.measurable.aemeasurable hnext_int]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [Kernel.markovChainKernel_apply, pgf_def]

/-- **Leibniz derivative at `y = 1`** for `y ↦ y * G y`. -/
private theorem iteratedDeriv_id_mul_at_one {G : ℝ → ℝ} {i : ℕ} (hi : 0 < i)
    (hG : ContDiffAt ℝ i G 1) :
    iteratedDeriv i (fun y : ℝ ↦ y * G y) 1 =
      iteratedDeriv i G 1 + (i : ℝ) * iteratedDeriv (i - 1) G 1 := by
  have hleib := iteratedDeriv_fun_mul (f := (id : ℝ → ℝ)) (g := G) (n := i) (x := 1)
    contDiffAt_id hG
  rw [show (fun y : ℝ ↦ y * G y) = (fun k ↦ id k * G k) from rfl, hleib, Finset.sum_range_succ']
  rcases Nat.exists_eq_succ_of_ne_zero hi.ne' with ⟨m, rfl⟩
  rw [Finset.sum_range_succ']
  have hzero : ∑ k ∈ Finset.range m,
      ((m + 1).choose (k + 2) : ℝ) * iteratedDeriv (k + 2) (id : ℝ → ℝ) 1 *
        iteratedDeriv (m + 1 - (k + 2)) G 1 = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [iteratedDeriv_id]; simp
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_id, ↓reduceIte,
    Nat.sub_zero, Nat.choose_one_right, one_ne_zero, zero_add, mul_one] at hzero ⊢
  rw [hzero, zero_add, add_comm]

/-- **Unified finite-slice PGF equation**: on any accessible finite slice `ι : F → S`, there
exists `t > 0` such that for all `x : F` with `ι x ∉ A` and `|y| < exp t`, the one-step PGF
equation holds. -/
theorem finite_slice_pgf_step {F S : Type*} [Finite F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
    (κF : Kernel F F) [IsMarkovKernel κF] (κS : Kernel S S) [IsMarkovKernel κS]
    {ι : F → S} (hι_map : ∀ x : F, (κF x).map ι = κS (ι x))
    {A : Set S} (hA : MeasurableSet A)
    (hreach : ∀ x : F, ∃ n, 0 < (κF ^ n) x (ι ⁻¹' A)) :
    ∃ t : ℝ, 0 < t ∧ ∀ x : F, ι x ∉ A → ∀ y : ℝ, |y| < Real.exp t →
      pgf (ruinDuration A) (markovChainLaw (Measure.dirac (ι x)) κS) y =
        y * ∫ z, pgf (ruinDuration A) (markovChainLaw (Measure.dirac z) κS) y ∂(κS (ι x)) := by
  classical
  cases nonempty_fintype F
  obtain ⟨hae, ⟨t, ht_pos, hexp⟩, _⟩ := finite_slice_moments_api κF κS hι_map hA hreach
  refine ⟨t, ht_pos, fun x hx y hy ↦ ?_⟩
  have hint_w : ∀ w : F,
      Integrable (fun ω ↦ y ^ ruinDuration A ω) (markovChainLaw (Measure.dirac (ι w)) κS) :=
    fun w ↦ (hexp w).mono' (by fun_prop) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg y) hy.le _).trans_eq
        (by rw [← Real.exp_nat_mul, mul_comm]))
  have hnext : Integrable (fun ω ↦ y ^ ruinDuration A ω) (markovChainLaw (κS (ι x)) κS) := by
    let f : (ℕ → S) → ℝ := fun ω ↦ y ^ ruinDuration A ω
    have hmeas_f : Measurable f := measurable_const.pow (measurable_ruinDuration hA)
    refine ⟨hmeas_f.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, Measure.markovChainLaw_eq_comp,
      Measure.lintegral_bind κS.markovChainKernel.measurable.aemeasurable
        hmeas_f.eNorm.aemeasurable, ← hι_map x]
    rw [lintegral_map (measurable_of_countable
      (fun z : S ↦ ∫⁻ ω, ‖f ω‖ₑ ∂κS.markovChainKernel z)) (measurable_of_countable ι)]
    let C : ℝ≥0∞ := ∑ w : F, ∫⁻ ω, ‖f ω‖ₑ ∂markovChainLaw (Measure.dirac (ι w)) κS
    have hC_lt : C < ⊤ := ENNReal.sum_lt_top.mpr fun w _ ↦ (hint_w w).2
    calc ∫⁻ w : F, ∫⁻ ω, ‖f ω‖ₑ ∂κS.markovChainKernel (ι w) ∂κF x
        ≤ ∫⁻ _ : F, C ∂κF x := lintegral_mono fun w ↦ by
          rw [Kernel.markovChainKernel_apply]
          exact Finset.single_le_sum (f := fun u : F ↦
            ∫⁻ ω, ‖f ω‖ₑ ∂markovChainLaw (Measure.dirac (ι u)) κS)
            (fun _ _ ↦ bot_le) (Finset.mem_univ w)
      _ = C := by rw [lintegral_const, measure_univ, mul_one]
      _ < ⊤ := hC_lt
  exact pgf_ruinDuration_step κS hA hx y (hae x) hnext

/-- **Unified finite-slice binomial-moment recurrence**: on any accessible finite slice `ι : F → S`,
for any `x : F` with `ι x ∉ A` and `0 < i`, `binomMoment κS A (ι x) i` equals the sum of the
`κS (ι x)` expectations of `binomMoment κS A · i` and `binomMoment κS A · (i - 1)`. -/
theorem finite_slice_binomMoment_step {F S : Type*} [Finite F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
    (κF : Kernel F F) [IsMarkovKernel κF] (κS : Kernel S S) [IsMarkovKernel κS]
    {ι : F → S} (hι_map : ∀ x : F, (κF x).map ι = κS (ι x))
    {A : Set S} (hA : MeasurableSet A)
    (hreach : ∀ x : F, ∃ n, 0 < (κF ^ n) x (ι ⁻¹' A))
    {x : F} (hx : ι x ∉ A) {i : ℕ} (hi : 0 < i) :
    binomMoment κS A (ι x) i =
      (∫ z, binomMoment κS A z i ∂κS (ι x)) +
        (∫ z, binomMoment κS A z (i - 1) ∂κS (ι x)) := by
  classical
  cases nonempty_fintype F
  obtain ⟨_, _, _, hderiv, ⟨t, ht_pos, hser⟩⟩ :=
    finite_slice_moments_api κF κS hι_map hA hreach
  obtain ⟨t', ht'_pos, hstep⟩ := finite_slice_pgf_step κF κS hι_map hA hreach
  let ρ : ℝ := min (Real.exp t - 1) (Real.exp t' - 1)
  have hρ_pos : 0 < ρ := lt_min (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht_pos))
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht'_pos))
  have h1_ball : (1 : ℝ) ∈ Metric.eball (0 : ℝ) (ENNReal.ofReal (Real.exp t)) := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_one,
      ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos t)]
    exact Real.one_lt_exp_iff.mpr ht_pos
  have h_an : ∀ w : F, AnalyticAt ℝ
      (pgf (ruinDuration A) (markovChainLaw (Measure.dirac (ι w)) κS)) 1 :=
    fun w ↦ (hser w).analyticAt_of_mem h1_ball
  let G : ℝ → ℝ := fun y ↦ ∑ w : F, (κF x).real {w} *
    pgf (ruinDuration A) (markovChainLaw (Measure.dirac (ι w)) κS) y
  have hG_an : AnalyticAt ℝ G 1 :=
    Finset.analyticAt_fun_sum Finset.univ fun w _ ↦ analyticAt_const.mul (h_an w)
  have hG_eq : ∀ y : ℝ,
      ∫ z, pgf (ruinDuration A) (markovChainLaw (Measure.dirac z) κS) y ∂κS (ι x) = G y := by
    intro y
    rw [← hι_map x, integral_map (measurable_of_countable ι).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable, integral_fintype Integrable.of_finite]
    rfl
  have hev : pgf (ruinDuration A) (markovChainLaw (Measure.dirac (ι x)) κS) =ᶠ[𝓝 (1 : ℝ)]
      fun y ↦ y * G y := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℝ) hρ_pos] with y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have hy' : |y| < Real.exp t' := by
      have h1 : |y - 1| < Real.exp t' - 1 := hy.trans_le (min_le_right _ _)
      have h2 : |y| ≤ |y - 1| + 1 := by simpa [sub_add_cancel] using abs_add_le (y - 1) 1
      linarith
    rw [hstep x hx y hy', hG_eq y]
  have hderiv_eq := (hev.iteratedDeriv_eq i).trans
    (iteratedDeriv_id_mul_at_one hi (hG_an.contDiffAt.of_le le_top))
  have hG_deriv : ∀ k : ℕ,
      iteratedDeriv k G 1 = (k.factorial : ℝ) * ∫ z, binomMoment κS A z k ∂κS (ι x) := by
    intro k
    have hcd : ∀ w ∈ (Finset.univ : Finset F), ContDiffAt ℝ k
        (fun y ↦ (κF x).real {w} *
          pgf (ruinDuration A) (markovChainLaw (Measure.dirac (ι w)) κS) y) 1 :=
      fun w _ ↦ contDiffAt_const.mul ((h_an w).contDiffAt (n := k))
    have hsum_d : iteratedDeriv k G 1 = ∑ w : F, (κF x).real {w} *
        iteratedDeriv k (pgf (ruinDuration A) (markovChainLaw (Measure.dirac (ι w)) κS)) 1 := by
      rw [show G = fun y ↦ ∑ w ∈ (Finset.univ : Finset F), (κF x).real {w} *
        pgf (ruinDuration A) (markovChainLaw (Measure.dirac (ι w)) κS) y from rfl,
        iteratedDeriv_fun_sum hcd]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      exact iteratedDeriv_const_mul ((κF x).real {w}) ((h_an w).contDiffAt (n := k))
    rw [hsum_d, ← hι_map x, integral_map (measurable_of_countable ι).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable, integral_fintype Integrable.of_finite]
    simp_rw [hderiv, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ by ring
  rw [hderiv x i, hG_deriv i, hG_deriv (i - 1)] at hderiv_eq
  have hfac_i : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hfac_sub : (i : ℝ) * ((i - 1).factorial : ℝ) = (i.factorial : ℝ) := by
    rcases Nat.exists_eq_succ_of_ne_zero hi.ne' with ⟨m, rfl⟩
    simp [Nat.factorial_succ, Nat.cast_mul]
  have hmul : (i.factorial : ℝ) * binomMoment κS A (ι x) i = (i.factorial : ℝ) *
      ((∫ z, binomMoment κS A z i ∂κS (ι x)) +
        (∫ z, binomMoment κS A z (i - 1) ∂κS (ι x))) := by
    calc (i.factorial : ℝ) * binomMoment κS A (ι x) i
        = (i.factorial : ℝ) * (∫ z, binomMoment κS A z i ∂κS (ι x)) +
            ((i : ℝ) * ((i - 1).factorial : ℝ)) *
              (∫ z, binomMoment κS A z (i - 1) ∂κS (ι x)) := by rw [hderiv_eq]; ring
      _ = _ := by rw [hfac_sub]; ring
  exact mul_left_cancel₀ hfac_i hmul

/-- **Stirling conversion** from binomial moments to raw moments for any finite-moment duration. -/
theorem rawMoment_eq_sum_stirling_binomMoment {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (A : Set S) (s : S)
    (hmom : ∀ n : ℕ, Integrable (fun ω ↦ (ruinDuration A ω : ℝ) ^ n)
      (markovChainLaw (Measure.dirac s) κ)) (i : ℕ) :
    moment (fun ω ↦ (ruinDuration A ω : ℝ)) i (markovChainLaw (Measure.dirac s) κ) =
      ∑ j ∈ Finset.range (i + 1),
        (Nat.stirlingSecond i j : ℝ) * (j.factorial : ℝ) * binomMoment κ A s j := by
  rw [moment_eq_sum_stirlingSecond_factorialMoment fun k _ ↦ hmom k]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← factorial_mul_binomMoment_eq_factorialMoment κ A s j, mul_assoc]

/-! ### Discrete maximum principle and Poisson comparison bounds -/

/-- **Finite-slice Dirichlet uniqueness**: if `g : F → ℝ` vanishes on `AF` and is `κF`-harmonic
outside `AF` on an accessible finite slice `F`, then `g = 0`. -/
private theorem eq_zero_of_finite_harmonic_vanishing {F : Type*} [Finite F]
    [MeasurableSpace F] [MeasurableSingletonClass F] (κF : Kernel F F) [IsMarkovKernel κF]
    {AF : Set F} (hAF : MeasurableSet AF) (hreach : ∀ x : F, ∃ n, 0 < (κF ^ n) x AF)
    {g : F → ℝ} (hzero : ∀ x ∈ AF, g x = 0)
    (hharm : ∀ x ∉ AF, g x = ∫ y, g y ∂(κF x)) (x : F) : g x = 0 := by
  cases nonempty_fintype F
  have hhit : ∀ z : F, markovChainLaw (Measure.dirac z) κF
      {ω | hittingAfter (fun k ω ↦ ω k) (∅ ∪ AF) 0 ω ≠ ⊤} = 1 := fun z ↦ by
    rw [Set.empty_union, ← prob_compl_eq_zero_iff (measurableSet_hittingAfter_coord_ne_top hAF 0)]
    exact ae_iff.mp (κF.ae_hittingAfter_ne_top_of_finite hAF hreach (Measure.dirac z))
  have hbdd : ∃ M : ℝ, ∀ z : F, |g z| ≤ M :=
    ⟨∑ z : F, |g z|, fun z ↦ Finset.single_le_sum (fun w _ ↦ abs_nonneg (g w)) (Finset.mem_univ z)⟩
  have heq := κF.eq_hitBeforeProb_of_bounded MeasurableSet.empty hAF (Set.empty_disjoint AF) hhit
    (measurable_of_countable _) hbdd (fun _ hx ↦ absurd hx (Set.notMem_empty _)) hzero
    (fun z hz ↦ hharm z (fun h ↦ hz (Or.inr h))) x
  simpa only [Kernel.hitBeforeProb_empty_left] using heq

/-- **Finite-slice difference uniqueness** (maximum principle): any two solutions `g₁, g₂ : F → ℝ`
that agree on `AF` and have equal `κF`-Poisson increments outside `AF` are equal everywhere on the
accessible finite slice `F`. -/
theorem eq_of_finite_poisson_eq {F : Type*} [Finite F]
    [MeasurableSpace F] [MeasurableSingletonClass F] (κF : Kernel F F) [IsMarkovKernel κF]
    {AF : Set F} (hAF : MeasurableSet AF) (hreach : ∀ x : F, ∃ n, 0 < (κF ^ n) x AF)
    {g₁ g₂ : F → ℝ} (hbdry : ∀ x ∈ AF, g₁ x = g₂ x)
    (hstep : ∀ x ∉ AF, g₁ x - ∫ y, g₁ y ∂(κF x) = g₂ x - ∫ y, g₂ y ∂(κF x)) (x : F) :
    g₁ x = g₂ x := by
  have hdiff : ∀ z : F, g₁ z - g₂ z = 0 := fun z ↦
    eq_zero_of_finite_harmonic_vanishing κF hAF hreach (fun w hw ↦ sub_eq_zero.mpr (hbdry w hw))
      (fun w hw ↦ by
        rw [integral_sub Integrable.of_finite Integrable.of_finite]; linarith [hstep w hw])
      z
  exact sub_eq_zero.mp (hdiff x)

/-- **Injected finite-slice Poisson uniqueness**: if `ι : F → S` intertwines `κF` with `κS` and
`ι ⁻¹' A` is accessible on `F`, any two functions `g₁, g₂ : S → ℝ` agreeing on `A` and having
equal `κS`-Poisson increments on `ι '' Aᶜ` agree at every `ι x`. -/
theorem eq_of_finite_slice_poisson_eq {F S : Type*} [Finite F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
    (κF : Kernel F F) [IsMarkovKernel κF] (κS : Kernel S S)
    {ι : F → S} (hι_map : ∀ x : F, (κF x).map ι = κS (ι x))
    {A : Set S} (hreach : ∀ x : F, ∃ n, 0 < (κF ^ n) x (ι ⁻¹' A))
    {g₁ g₂ : S → ℝ} (hbdry : ∀ s ∈ A, g₁ s = g₂ s)
    (hstep : ∀ x : F, ι x ∉ A →
      g₁ (ι x) - ∫ z, g₁ z ∂(κS (ι x)) = g₂ (ι x) - ∫ z, g₂ z ∂(κS (ι x)))
    (x : F) : g₁ (ι x) = g₂ (ι x) := by
  refine eq_of_finite_poisson_eq κF MeasurableSet.of_discrete hreach
    (g₁ := fun w ↦ g₁ (ι w)) (g₂ := fun w ↦ g₂ (ι w))
    (fun w hw ↦ hbdry (ι w) hw) (fun w hw ↦ ?_) x
  have hι_meas : Measurable ι := measurable_of_countable ι
  have hint : ∀ g : S → ℝ, ∫ y, g (ι y) ∂κF w = ∫ z, g z ∂κS (ι w) := fun g ↦ by
    rw [← hι_map w, integral_map hι_meas.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  rw [hint g₁, hint g₂]; exact hstep w hw

/-- **Discrete minimum principle for finite superharmonic functions**: if `u : F → ℝ` is
nonnegative on an accessible boundary `AF` and `κF`-superharmonic outside `AF`, then `0 ≤ u x`
for every `x : F`. -/
theorem nonneg_of_finite_superharmonic {F : Type*} [Finite F]
    [MeasurableSpace F] [MeasurableSingletonClass F] (κF : Kernel F F) [IsMarkovKernel κF]
    {AF : Set F} (hreach : ∀ x : F, ∃ n, 0 < (κF ^ n) x AF)
    {u : F → ℝ} (hbdry : ∀ x ∈ AF, 0 ≤ u x)
    (hsuper : ∀ x ∉ AF, ∫ y, u y ∂(κF x) ≤ u x) (x₀ : F) : 0 ≤ u x₀ := by
  classical
  cases nonempty_fintype F
  by_contra hneg
  push Not at hneg
  obtain ⟨xMin, _, hmin⟩ := Finset.exists_min_image Finset.univ u ⟨x₀, Finset.mem_univ x₀⟩
  set m : ℝ := u xMin
  have hm_neg : m < 0 := lt_of_le_of_lt (hmin x₀ (Finset.mem_univ x₀)) hneg
  let S : Set F := {z | u z = m}
  have hS_disj : AF ⊆ Sᶜ := fun z hz hmem ↦ by
    have hzm : u z = m := hmem
    linarith [hbdry z hz]
  have hstep_zero : ∀ z ∈ S, κF z Sᶜ = 0 := by
    intro z hz
    have hz_not : z ∉ AF := fun h ↦ hS_disj h hz
    have hle : ∫ y, u y ∂(κF z) ≤ m := by rw [← hz]; exact hsuper z hz_not
    have hint : ∫ y, u y ∂(κF z) = ∑ y : F, (κF z).real {y} * u y := by
      rw [integral_fintype Integrable.of_finite]; rfl
    have hsum1 : ∑ y : F, (κF z).real {y} = 1 := by
      have h1 : (∑ y : F, (κF z).real {y}) = (κF z).real (⋃ y ∈ (Finset.univ : Finset F), {y}) := by
        rw [measureReal_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
          (fun _ _ ↦ MeasurableSet.of_discrete)]
      have huniv : (⋃ y ∈ (Finset.univ : Finset F), ({y} : Set F)) = Set.univ := by
        ext y; simp
      rw [h1, huniv, probReal_univ]
    have hdiff_le : ∑ y : F, (κF z).real {y} * (u y - m) ≤ 0 := by
      have heq : ∑ y : F, (κF z).real {y} * (u y - m) =
          (∑ y : F, (κF z).real {y} * u y) - (∑ y : F, (κF z).real {y}) * m := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [heq, hsum1, one_mul, ← hint]
      linarith
    have hnn : ∀ y ∈ (Finset.univ : Finset F), 0 ≤ (κF z).real {y} * (u y - m) := fun y _ ↦
      mul_nonneg measureReal_nonneg (sub_nonneg.mpr (hmin y (Finset.mem_univ y)))
    have hdiff_eq : ∑ y : F, (κF z).real {y} * (u y - m) = 0 :=
      le_antisymm hdiff_le (Finset.sum_nonneg hnn)
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff_eq
    have hSc_eq : Sᶜ = ⋃ y ∈ (Finset.univ.filter fun y : F ↦ y ∉ S), ({y} : Set F) := by
      ext y; simp [Set.mem_iUnion]
    rw [hSc_eq, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ MeasurableSet.of_discrete)]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hy_not : y ∉ S := (Finset.mem_filter.mp hy).2
    have hsub_ne : u y - m ≠ 0 := sub_ne_zero.mpr hy_not
    have hreal0 : (κF z).real {y} = 0 := by
      rcases mul_eq_zero.mp (hterm_zero y (Finset.mem_univ y)) with h | h
      · exact h
      · exact absurd h hsub_ne
    exact (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right (measure_ne_top _ _)
  have hpow_zero : ∀ n : ℕ, ∀ z ∈ S, (κF ^ n) z Sᶜ = 0 := by
    intro n
    induction n with
    | zero =>
      intro z hz
      rw [pow_zero, Kernel.one_def, Kernel.id_apply,
        Measure.dirac_apply' _ MeasurableSet.of_discrete]
      simp [hz]
    | succ n ih =>
      intro z hz
      rw [pow_succ]
      change ((κF ^ n) ∘ₖ κF) z Sᶜ = 0
      rw [Kernel.comp_apply' _ _ _ MeasurableSet.of_discrete]
      have hae : ∀ᵐ y ∂(κF z), (κF ^ n) y Sᶜ = 0 := by
        rw [ae_iff]
        have hsub : {y : F | ¬((κF ^ n) y) Sᶜ = 0} ⊆ Sᶜ := fun y hy hmem ↦ hy (ih y hmem)
        exact measure_mono_null hsub (hstep_zero z hz)
      exact lintegral_eq_zero_iff (Kernel.measurable_coe (κF ^ n) MeasurableSet.of_discrete) |>.mpr
        hae
  obtain ⟨n, hn⟩ := hreach xMin
  have hle0 : (κF ^ n) xMin AF ≤ (κF ^ n) xMin Sᶜ := measure_mono hS_disj
  rw [hpow_zero n xMin rfl] at hle0
  exact not_lt_of_ge hle0 hn

/-- **Injected finite-slice Poisson comparison bound**: if `e : S → ℝ` vanishes on `A` and its
one-step discrete Poisson defect on the slice `ι : F → S` is bounded in absolute value by `C ≥ 0`,
then `|e (ι x)| ≤ C * binomMoment κS A (ι x) 1` for every `x : F`. -/
theorem abs_le_of_finite_slice_poisson_le {F S : Type*} [Finite F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
    (κF : Kernel F F) [IsMarkovKernel κF] (κS : Kernel S S) [IsMarkovKernel κS]
    {ι : F → S} (hι_map : ∀ x : F, (κF x).map ι = κS (ι x))
    {A : Set S} (hA : MeasurableSet A)
    (hreach : ∀ x : F, ∃ n, 0 < (κF ^ n) x (ι ⁻¹' A))
    {e : S → ℝ} {C : ℝ}
    (hbdry : ∀ s ∈ A, e s = 0)
    (hstep : ∀ x : F, ι x ∉ A → |e (ι x) - ∫ z, e z ∂(κS (ι x))| ≤ C)
    (x : F) : |e (ι x)| ≤ C * binomMoment κS A (ι x) 1 := by
  have hι_meas : Measurable ι := measurable_of_countable ι
  have hint : ∀ (g : S → ℝ) (w : F), ∫ y, g (ι y) ∂κF w = ∫ z, g z ∂κS (ι w) := fun g w ↦ by
    rw [← hι_map w, integral_map hι_meas.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  have hE_step : ∀ w : F, ι w ∉ A →
      binomMoment κS A (ι w) 1 - ∫ z, binomMoment κS A z 1 ∂κS (ι w) = 1 := fun w hw ↦ by
    have h1 := finite_slice_binomMoment_step κF κS hι_map hA hreach hw Nat.zero_lt_one
    simp only [Nat.sub_self, binomMoment_zero, integral_const, probReal_univ, one_smul] at h1
    linarith
  have hE_bdry : ∀ w : F, ι w ∈ A → binomMoment κS A (ι w) 1 = 0 := fun w hw ↦
    binomMoment_eq_zero_of_mem κS hA hw Nat.zero_lt_one
  have hpos_bound : ∀ sgn : ℝ, |sgn| ≤ 1 →
      0 ≤ C * binomMoment κS A (ι x) 1 - sgn * e (ι x) := fun sgn hsgn ↦ by
    refine nonneg_of_finite_superharmonic κF hreach
      (u := fun w ↦ C * binomMoment κS A (ι w) 1 - sgn * e (ι w))
      (fun w hw ↦ by rw [hE_bdry w hw, hbdry (ι w) hw]; ring_nf; exact le_rfl)
      (fun w hw ↦ ?_) x
    have hE_int : ∫ y, C * binomMoment κS A (ι y) 1 ∂κF w =
        C * ∫ z, binomMoment κS A z 1 ∂κS (ι w) := by
      rw [integral_const_mul, hint (fun z ↦ binomMoment κS A z 1) w]
    have he_int : ∫ y, sgn * e (ι y) ∂κF w = sgn * ∫ z, e z ∂κS (ι w) := by
      rw [integral_const_mul, hint e w]
    rw [integral_sub Integrable.of_finite Integrable.of_finite, hE_int, he_int]
    have hdef := hstep w hw
    have hleC : sgn * e (ι w) - sgn * ∫ z, e z ∂κS (ι w) ≤ C := by
      have h1 : sgn * (e (ι w) - ∫ z, e z ∂κS (ι w)) ≤
          |sgn| * |e (ι w) - ∫ z, e z ∂κS (ι w)| := by
        rw [← abs_mul]; exact le_abs_self _
      have h2 : |sgn| * |e (ι w) - ∫ z, e z ∂κS (ι w)| ≤ 1 * |e (ι w) - ∫ z, e z ∂κS (ι w)| :=
        mul_le_mul_of_nonneg_right hsgn (abs_nonneg _)
      linarith [mul_sub sgn (e (ι w)) (∫ z, e z ∂κS (ι w))]
    have hCeq : C * binomMoment κS A (ι w) 1 - C * ∫ z, binomMoment κS A z 1 ∂κS (ι w) = C := by
      rw [← mul_sub, hE_step w hw, mul_one]
    linarith
  rw [abs_le]
  have h1 := hpos_bound 1 (by norm_num)
  have h2 := hpos_bound (-1) (by norm_num)
  constructor <;> linarith

end GeneralDuration

end Papers.arxiv_2309_08762

end
