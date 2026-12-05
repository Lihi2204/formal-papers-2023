module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tianwei Hou and Anna Li,
"Performance Analysis of NOMA-RIS aided Integrated Navigation and Communication (INAC) Networks",
arXiv:2305.09328 (v1), https://arxiv.org/abs/2305.09328.
Original paper copyright (c) 2023 Tianwei Hou and Anna Li, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2305_09328.ChannelStatistics
public import Papers.arxiv_2305_09328.SystemModel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.Independence.Integration

/-!
# Channel Hardening and Channel Capacity of NOMA-RIS Aided INAC Networks

Formalizes RIS channel hardening, large-RIS SINR and achievable rate limits for CO-INAC and
NO-INAC networks (using the unified `sinrCoNav`, `sinrCoComm`, `sinrNoComm`, and `sinrNoNav`
definitions from `SystemModel.lean`), and the hybrid CO/NO-INAC capacity crossover under standard
Lean axioms.

## Main declarations

- Channel hardening: `risSampleAvgAmplitude`, `risHardenedGainSq`,
  `measureReal_abs_risSampleAvg_sub_ge`, `tendstoInMeasure_risSampleAvgAmplitude`,
  `tendstoInMeasure_risSampleAvgAmplitude_sq`, `tendstoInMeasure_risGainSq_div_sq`.
- CO-INAC & NO-INAC capacity & hybrid crossover: `coInacMulticastRate`, `coInacUnicastRate`,
  `noInacUnicastRate`, `noInacMulticastRate`, `hybridUnicastCrossoverGainSq`,
  `hybridUnicastRate`, large-`L` deterministic and `TendstoInMeasure` limits (including
  `tendstoInMeasure_coInacUnicastRate_sub_hardened` and
  `tendstoInMeasure_noInacMulticastRate_sub_hardened`), and hybrid crossover theorems.

## Source correspondence

Formalizes `arXiv:2305.09328v1` (`NOMA_RIS_INAC_Arxiv.tex`):
- Sections III-B & III-D (Prop. `\label{Expected rate CO_INAC}`, Eqs.
  `\label{Channel Hardening_CO_INAC}`–`\label{rate CO_INAC_communication}`, Remarks
  `\label{remark5:channel capacity of CO-INAC}`–`\label{remark6:channel capacity}`).
- Sections IV-A & IV-C (Prop. `\label{Expected rate NO_INAC}`, Eqs.
  `\label{High SNR NO_INAC_Communication}`–`\label{Rate_NO_INAC_NAvigation}`, Remark
  `\label{remark7:NO-INAC}`).
- Section V-6, Fig.: hybrid CO/NO-INAC crossover.

## Formalization Notes

None. (For diverging rates `R_{CO,C}` and `R_{NO,N}` where `m₃ = L * β * m₁ * m₂` depends on `L`,
we formalize `L ^ 2`-normalized SINR limits, deterministic and in-probability SINR ratio `→ 1` and
rate-difference `→ 0` asymptotics, and divergence `→ atTop`.)
-/

public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators Topology
namespace Papers.arxiv_2305_09328

private lemma tendsto_natCast_sq_atTop : Tendsto (fun L : ℕ => (L : ℝ) ^ 2) atTop atTop :=
  (tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))

/-! ### Channel Hardening -/

/-- Sample-averaged co-phased cascaded RIS amplitude across `L` RIS elements. -/
def risSampleAvgAmplitude {Ω : Type*} (L : ℕ) (β : ℝ) (X Y : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  (1 / (L : ℝ)) * ∑ l ∈ Finset.range L, β * X l ω * Y l ω
/-- Defining formula for `risSampleAvgAmplitude`. -/
theorem risSampleAvgAmplitude_def {Ω : Type*} (L : ℕ) (β : ℝ) (X Y : ℕ → Ω → ℝ) (ω : Ω) :
    risSampleAvgAmplitude L β X Y ω =
      (1 / (L : ℝ)) * ∑ l ∈ Finset.range L, β * X l ω * Y l ω := by rfl

/-- Sample-averaged co-phased complex RIS gain equals `risSampleAvgAmplitude` for `β ≥ 0`. -/
theorem risSampleAvgAmplitude_cophased {Ω : Type*} (L : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (gr hr : ℕ → Ω → ℂ) (θd : ℝ) (ω : Ω) :
    (1 / (L : ℝ)) * ‖risEffectiveComplexGain (fun l : Fin L => gr l.1 ω)
        (fun l : Fin L => hr l.1 ω) (fun _ => β)
        (cophasedPhaseShift (fun l : Fin L => gr l.1 ω) (fun l : Fin L => hr l.1 ω) θd)‖ =
      risSampleAvgAmplitude L β (fun l ω => ‖hr l ω‖) (fun l ω => ‖gr l ω‖) ω := by
  rw [norm_risEffectiveComplexGain_cophased _ _ (fun _ => hβ) θd, risSampleAvgAmplitude_def,
    Finset.sum_range]

/-- Deterministic channel-hardened squared RIS gain `(L * β * m₁ * m₂) ^ 2`. -/
def risHardenedGainSq (L : ℕ) (β m₁ m₂ : ℝ) : ℝ := (L : ℝ) ^ 2 * β ^ 2 * m₁ ^ 2 * m₂ ^ 2
/-- Defining formula for `risHardenedGainSq`. -/
theorem risHardenedGainSq_def (L : ℕ) (β m₁ m₂ : ℝ) :
    risHardenedGainSq L β m₁ m₂ = (L : ℝ) ^ 2 * β ^ 2 * m₁ ^ 2 * m₂ ^ 2 := by rfl
/-- Equivalence between `risHardenedGainSq` and `risEffectiveMean ^ 2`. -/
theorem risHardenedGainSq_eq_risEffectiveMean_sq (L : ℕ) (β m₁ m₂ : ℝ) :
    risHardenedGainSq L β m₁ m₂ = risEffectiveMean (fun _ : Fin L => β) m₁ m₂ ^ 2 := by
  rw [risHardenedGainSq_def, risEffectiveMean_const]; ring
/-- Normalization of `risHardenedGainSq` by `L ^ 2` for `L ≠ 0`. -/
theorem risHardenedGainSq_div_sq {L : ℕ} (hL : L ≠ 0) (β m₁ m₂ : ℝ) :
    risHardenedGainSq L β m₁ m₂ / (L : ℝ) ^ 2 = (β * m₁ * m₂) ^ 2 := by
  have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL; rw [risHardenedGainSq_def]; field_simp
/-- Asymptotic `L ^ 2`-normalized limit of `risHardenedGainSq` as `L → ∞`. -/
theorem tendsto_risHardenedGainSq_div_sq (β m₁ m₂ : ℝ) :
    Tendsto (fun L : ℕ => risHardenedGainSq L β m₁ m₂ / (L : ℝ) ^ 2) atTop
      (𝓝 ((β * m₁ * m₂) ^ 2)) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_ne_atTop 0] with L hL
    exact (risHardenedGainSq_div_sq hL β m₁ m₂).symm

private lemma risSampleAvgAmplitude_eq_fin {Ω : Type*} (L : ℕ) (β : ℝ) (X Y : ℕ → Ω → ℝ) :
    risSampleAvgAmplitude L β X Y = fun ω =>
      (1 / (L : ℝ)) * ∑ l : Fin L, (fun _ : Fin L => β) l * X l.1 ω * Y l.1 ω :=
  funext fun ω => by rw [risSampleAvgAmplitude_def, Finset.sum_range]

private lemma sum_sq_eq_sq_mul_sampleAvg {Ω : Type*} {L : ℕ} (hL : 1 ≤ L) (β : ℝ)
    (X Y : ℕ → Ω → ℝ) (ω : Ω) : (∑ l ∈ Finset.range L, β * X l ω * Y l ω) ^ 2 =
      (L : ℝ) ^ 2 * risSampleAvgAmplitude L β X Y ω ^ 2 := by
  have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [risSampleAvgAmplitude_def]; field_simp

private lemma memLp_risSampleAvgAmplitude {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (L : ℕ) (β : ℝ) {X Y : ℕ → Ω → ℝ} (hXLp : ∀ l, MemLp (X l) 2 P)
    (hYLp : ∀ l, MemLp (Y l) 2 P) (hindepXY : ∀ l, IndepFun (X l) (Y l) P) :
    MemLp (risSampleAvgAmplitude L β X Y) 2 P := by
  have hterm : ∀ l : ℕ, MemLp (fun ω => β * X l ω * Y l ω) 2 P := fun l =>
    (memLp_two_iff_integrable_sq ((aestronglyMeasurable_const.mul
      (hXLp l).aestronglyMeasurable).mul (hYLp l).aestronglyMeasurable)).2 <| by
      have h2 := (hindepXY l).comp (by fun_prop : Measurable fun x : ℝ => x ^ 2)
        (by fun_prop : Measurable fun y : ℝ => y ^ 2)
      convert (h2.integrable_mul (hXLp l).integrable_sq
        (hYLp l).integrable_sq).const_mul (β ^ 2) using 1
      ext ω; simp only [Pi.mul_apply, Function.comp_apply]; ring
  rw [funext (risSampleAvgAmplitude_def L β X Y)]
  exact (memLp_finsetSum (Finset.range L) fun l _ => hterm l).const_mul (1 / (L : ℝ))

private lemma tendstoInMeasure_real_comp {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ι → Ω → ℝ} {l : Filter ι} {c : ℝ} (φ : ℝ → ℝ)
    (hf : TendstoInMeasure μ f l (fun _ => c)) (hφ : ContinuousAt φ c) :
    TendstoInMeasure μ (fun i ω => φ (f i ω)) l (fun _ => φ c) := by
  rw [tendstoInMeasure_iff_norm] at hf ⊢; intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hφ ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hf δ hδ)
    (fun _ => bot_le) fun i => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢; by_contra! hlt
  linarith [show |φ (f i ω) - φ c| < ε by
    simpa only [Real.dist_eq] using hcont (by simpa only [Real.dist_eq] using hlt)]

section StochasticRIS
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : ℕ → Ω → ℝ} {m₁ m₂ v₁ v₂ : ℝ} (hXLp : ∀ l, MemLp (X l) 2 P)
  (hYLp : ∀ l, MemLp (Y l) 2 P) (hindepXY : ∀ l, IndepFun (X l) (Y l) P)
  (hpair : Pairwise fun l₁ l₂ : ℕ =>
    IndepFun (fun ω => X l₁ ω * Y l₁ ω) (fun ω => X l₂ ω * Y l₂ ω) P)
  (hXmean : ∀ l, ∫ ω, X l ω ∂P = m₁) (hYmean : ∀ l, ∫ ω, Y l ω ∂P = m₂)
  (hXvar : ∀ l, variance (X l) P = v₁) (hYvar : ∀ l, variance (Y l) P = v₂)

include hXLp hYLp hindepXY hXmean hYmean in
/-- Expectation of `risSampleAvgAmplitude L β X Y` for `L ≠ 0`. -/
theorem integral_risSampleAvgAmplitude {L : ℕ} (hL : L ≠ 0) (β : ℝ) :
    ∫ ω, risSampleAvgAmplitude L β X Y ω ∂P = β * m₁ * m₂ := by
  rw [risSampleAvgAmplitude_eq_fin, integral_const_mul, integral_risEffectiveAmplitude
    (fun _ : Fin L => β) (fun l => (hXLp l.1).integrable one_le_two)
    (fun l => (hYLp l.1).integrable one_le_two) (fun l => hindepXY l.1)
    (fun l => hXmean l.1) (fun l => hYmean l.1), risEffectiveMean_const]
  have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL; field_simp

include hXLp hYLp hindepXY hpair hXmean hYmean hXvar hYvar

/-- Variance of `risSampleAvgAmplitude L β X Y` for `L ≠ 0`. -/
theorem variance_risSampleAvgAmplitude {L : ℕ} (hL : L ≠ 0) (β : ℝ) :
    variance (risSampleAvgAmplitude L β X Y) P =
      β ^ 2 * (m₁ ^ 2 * v₂ + m₂ ^ 2 * v₁ + v₁ * v₂) / (L : ℝ) := by
  rw [risSampleAvgAmplitude_eq_fin, variance_const_mul, variance_risEffectiveAmplitude
    (fun _ : Fin L => β) (fun l => hXLp l.1) (fun l => hYLp l.1) (fun l => hindepXY l.1)
    (fun _ _ hne => hpair (Fin.val_ne_of_ne hne)) (fun l => hXmean l.1) (fun l => hYmean l.1)
    (fun l => hXvar l.1) (fun l => hYvar l.1), risEffectiveVar_const]
  have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL; field_simp

/-- Chebyshev variance bound for `risSampleAvgAmplitude` for `L ≠ 0` and `ε > 0`. -/
theorem measureReal_abs_risSampleAvg_sub_ge {L : ℕ} (hL : L ≠ 0) (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |risSampleAvgAmplitude L β X Y ω - β * m₁ * m₂|} ≤
      β ^ 2 * (m₁ ^ 2 * v₂ + m₂ ^ 2 * v₁ + v₁ * v₂) / ((L : ℝ) * ε ^ 2) := by
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq
    (memLp_risSampleAvgAmplitude L β hXLp hYLp hindepXY) hε
  rw [integral_risSampleAvgAmplitude hXLp hYLp hindepXY hXmean hYmean hL β,
    variance_risSampleAvgAmplitude hXLp hYLp hindepXY hpair hXmean hYmean hXvar hYvar hL β,
    div_div] at hcheb
  have := hXvar 0 ▸ variance_nonneg (X 0) P; have := hYvar 0 ▸ variance_nonneg (Y 0) P
  rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hcheb

/-- Channel hardening in probability for `risSampleAvgAmplitude L β X Y`. -/
theorem tendstoInMeasure_risSampleAvgAmplitude (β : ℝ) :
    TendstoInMeasure P (fun L : ℕ => risSampleAvgAmplitude L β X Y) atTop
      (fun _ => β * m₁ * m₂) := by
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
  set C : ℝ := β ^ 2 * (m₁ ^ 2 * v₂ + m₂ ^ 2 * v₁ + v₁ * v₂) / ε ^ 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun L : ℕ => C / (L : ℝ)) atTop (𝓝 0))
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  simpa only [Real.norm_eq_abs, C, div_div, mul_comm (ε ^ 2) (L : ℝ)] using
    measureReal_abs_risSampleAvg_sub_ge
      hXLp hYLp hindepXY hpair hXmean hYmean hXvar hYvar (by omega : L ≠ 0) β hε

/-- Channel hardening in probability for `risSampleAvgAmplitude L β X Y ω ^ 2`. -/
theorem tendstoInMeasure_risSampleAvgAmplitude_sq (β : ℝ) :
    TendstoInMeasure P (fun L : ℕ => fun ω => risSampleAvgAmplitude L β X Y ω ^ 2) atTop
      (fun _ => (β * m₁ * m₂) ^ 2) :=
  tendstoInMeasure_real_comp (fun x : ℝ => x ^ 2)
    (tendstoInMeasure_risSampleAvgAmplitude hXLp hYLp hindepXY hpair hXmean hYmean hXvar hYvar β)
    (by fun_prop)

/-- Channel hardening in probability for the squared RIS sum divided by `L ^ 2`. -/
theorem tendstoInMeasure_risGainSq_div_sq (β : ℝ) :
    TendstoInMeasure P
      (fun L : ℕ => fun ω => (∑ l ∈ Finset.range L, β * X l ω * Y l ω) ^ 2 / (L : ℝ) ^ 2)
      atTop (fun _ => (β * m₁ * m₂) ^ 2) :=
  (tendstoInMeasure_risSampleAvgAmplitude_sq
    hXLp hYLp hindepXY hpair hXmean hYmean hXvar hYvar β).congr_left fun L =>
    Eventually.of_forall fun ω => by dsimp only; rw [risSampleAvgAmplitude_def]; ring
end StochasticRIS

/-! ### CO-INAC and NO-INAC Achievable Rates and Asymptotic Limits -/

/-- Achievable multi-cast (navigation) rate `logb 2 (1 + sinrCoNav αM αU hSq γ ρSq)` in bits/s/Hz
in the CO-INAC scenario. -/
def coInacMulticastRate (αM αU hSq γ ρSq : ℝ) : ℝ :=
  Real.logb 2 (1 + sinrCoNav αM αU hSq γ ρSq)
/-- Defining formula for `coInacMulticastRate`. -/
theorem coInacMulticastRate_def (αM αU hSq γ ρSq : ℝ) : coInacMulticastRate αM αU hSq γ ρSq =
    Real.logb 2 (1 + sinrCoNav αM αU hSq γ ρSq) := by rfl

/-- Achievable uni-cast (communication) rate `logb 2 (1 + sinrCoComm αU hSq γ ρSq)` in bits/s/Hz
in the CO-INAC scenario. -/
def coInacUnicastRate (αU hSq γ ρSq : ℝ) : ℝ :=
  Real.logb 2 (1 + sinrCoComm αU hSq γ ρSq)
/-- Defining formula for `coInacUnicastRate`. -/
theorem coInacUnicastRate_def (αU hSq γ ρSq : ℝ) :
    coInacUnicastRate αU hSq γ ρSq = Real.logb 2 (1 + sinrCoComm αU hSq γ ρSq) := by rfl

/-- Achievable uni-cast (communication) rate `logb 2 (1 + sinrNoComm αM αU hSq γ ρSq)` in bits/s/Hz
in the NO-INAC scenario. -/
def noInacUnicastRate (αM αU hSq γ ρSq : ℝ) : ℝ :=
  Real.logb 2 (1 + sinrNoComm αM αU hSq γ ρSq)
/-- Defining formula for `noInacUnicastRate`. -/
theorem noInacUnicastRate_def (αM αU hSq γ ρSq : ℝ) : noInacUnicastRate αM αU hSq γ ρSq =
    Real.logb 2 (1 + sinrNoComm αM αU hSq γ ρSq) := by rfl

/-- Achievable multi-cast (navigation) rate `logb 2 (1 + sinrNoNav αM hSq γ ρSq)` in bits/s/Hz
in the NO-INAC scenario. -/
def noInacMulticastRate (αM hSq γ ρSq : ℝ) : ℝ :=
  Real.logb 2 (1 + sinrNoNav αM hSq γ ρSq)
/-- Defining formula for `noInacMulticastRate`. -/
theorem noInacMulticastRate_def (αM hSq γ ρSq : ℝ) :
    noInacMulticastRate αM hSq γ ρSq = Real.logb 2 (1 + sinrNoNav αM hSq γ ρSq) := by rfl

/-- Ceiling bound `coInacMulticastRate αM αU hSq γ ρSq ≤ logb 2 (1 + αM ^ 2 / αU ^ 2)`. -/
theorem coInacMulticastRate_le (αM : ℝ) {αU hSq γ ρSq : ℝ}
    (hαU : αU ≠ 0) (hhSq : 0 ≤ hSq) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρSq) :
    coInacMulticastRate αM αU hSq γ ρSq ≤ Real.logb 2 (1 + αM ^ 2 / αU ^ 2) := by
  rw [coInacMulticastRate_def, sinrCoNav_def]
  have hle : (αM ^ 2 * hSq * γ) / (αU ^ 2 * hSq * γ + ρSq) ≤ αM ^ 2 / αU ^ 2 := by
    rcases eq_or_lt_of_le (mul_nonneg hhSq hγ) with h0 | hpos
    · rw [show αM ^ 2 * hSq * γ = 0 by rw [mul_assoc, ← h0, mul_zero], zero_div]; positivity
    · have := left_ne_zero_of_mul hpos.ne'; have := right_ne_zero_of_mul hpos.ne'
      exact (div_le_div_of_nonneg_left (by positivity) (by rw [mul_assoc]; positivity)
        (le_add_of_nonneg_right hρ)).trans_eq (by field_simp)
  exact Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)

/-- Strict ceiling bound `coInacMulticastRate αM αU hSq γ ρSq < logb 2 (1 + αM ^ 2 / αU ^ 2)`. -/
theorem coInacMulticastRate_lt {αM αU hSq γ ρSq : ℝ} (hαM : αM ≠ 0) (hαU : αU ≠ 0)
    (hhSq : 0 < hSq) (hγ : 0 < γ) (hρ : 0 < ρSq) :
    coInacMulticastRate αM αU hSq γ ρSq < Real.logb 2 (1 + αM ^ 2 / αU ^ 2) := by
  rw [coInacMulticastRate_def, sinrCoNav_def]
  have hlt : (αM ^ 2 * hSq * γ) / (αU ^ 2 * hSq * γ + ρSq) < αM ^ 2 / αU ^ 2 :=
    (div_lt_div_of_pos_left (by positivity) (by positivity) (lt_add_of_pos_right _ hρ)).trans_eq
      (by have := hhSq.ne'; have := hγ.ne'; field_simp)
  exact Real.logb_lt_logb one_lt_two (by positivity) (by linarith)

/-- Ceiling bound `noInacUnicastRate αM αU hSq γ ρSq ≤ logb 2 (1 + αU ^ 2 / αM ^ 2)`. -/
theorem noInacUnicastRate_le {αM : ℝ} (αU : ℝ) {hSq γ ρSq : ℝ}
    (hαM : αM ≠ 0) (hhSq : 0 ≤ hSq) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρSq) :
    noInacUnicastRate αM αU hSq γ ρSq ≤ Real.logb 2 (1 + αU ^ 2 / αM ^ 2) := by
  rw [noInacUnicastRate_def, sinrNoComm_eq_sinrCoNav, ← coInacMulticastRate_def]
  exact coInacMulticastRate_le αU hαM hhSq hγ hρ

/-- High-SNR CO-INAC dominance: once `αM ^ 2 * ρSq ≤ αU ^ 4 * hSq * γ`, uni-cast exceeds
multi-cast rate. -/
theorem coInacMulticastRate_lt_unicastRate_of_le {αM αU hSq γ ρSq : ℝ}
    (hαM : αM ≠ 0) (hαU : αU ≠ 0) (hhSq : 0 < hSq) (hγ : 0 < γ) (hρ : 0 < ρSq)
    (hsnr : αM ^ 2 * ρSq ≤ αU ^ 4 * hSq * γ) :
    coInacMulticastRate αM αU hSq γ ρSq < coInacUnicastRate αU hSq γ ρSq := by
  have hle : αM ^ 2 / αU ^ 2 ≤ sinrCoComm αU hSq γ ρSq := by
    rw [sinrCoComm_def, div_le_div_iff₀ (sq_pos_of_ne_zero hαU) hρ]; linarith
  rw [coInacUnicastRate_def]; exact lt_of_lt_of_le (coInacMulticastRate_lt hαM hαU hhSq hγ hρ)
    (Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith))

/-- Quadratic scaling of the hardened CO-INAC uni-cast SINR divided by `L ^ 2`. -/
theorem tendsto_sinrCoComm_hardened_div_sq (αU β m₁ m₂ γ ρSq : ℝ) :
    Tendsto (fun L : ℕ => sinrCoComm αU (risHardenedGainSq L β m₁ m₂) γ ρSq /
      (L : ℝ) ^ 2) atTop (𝓝 (αU ^ 2 * (β * m₁ * m₂) ^ 2 * γ / ρSq)) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_ne_atTop 0] with L hL
    have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL
    rw [sinrCoComm_def, risHardenedGainSq_def]; field_simp

/-- Quadratic scaling of the hardened NO-INAC multi-cast SINR divided by `L ^ 2`. -/
theorem tendsto_sinrNoNav_hardened_div_sq (αM β m₁ m₂ γ ρSq : ℝ) :
    Tendsto (fun L : ℕ => sinrNoNav αM (risHardenedGainSq L β m₁ m₂) γ ρSq /
      (L : ℝ) ^ 2) atTop (𝓝 (αM ^ 2 * (β * m₁ * m₂) ^ 2 * γ / ρSq)) := by
  simp_rw [sinrNoNav_eq_sinrCoComm]
  exact tendsto_sinrCoComm_hardened_div_sq αM β m₁ m₂ γ ρSq

private lemma eventually_gain_pos {hSq : ℕ → ℝ} {β m₁ m₂ : ℝ}
    (hhSq : Tendsto (fun L : ℕ => hSq L / (L : ℝ) ^ 2) atTop (𝓝 ((β * m₁ * m₂) ^ 2)))
    (hβ : β ≠ 0) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) : ∀ᶠ L : ℕ in atTop, 0 < hSq L := by
  have hc : 0 < (β * m₁ * m₂) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hβ hm₁) hm₂)
  filter_upwards [eventually_ge_atTop 1, hhSq.eventually (Ioi_mem_nhds hc)] with L hL1 hLh
  exact (div_pos_iff_of_pos_right (sq_pos_of_pos (Nat.cast_pos.mpr hL1))).mp hLh

section HardeningAsymptotics
variable {hSq : ℕ → ℝ} {β m₁ m₂ : ℝ}
  (hhSq : Tendsto (fun L : ℕ => hSq L / (L : ℝ) ^ 2) atTop (𝓝 ((β * m₁ * m₂) ^ 2)))
  (hβ : β ≠ 0) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
include hhSq hβ hm₁ hm₂

/-- Asymptotic limit of `sinrCoNav αM αU (hSq L) γ ρSq` as `L → ∞`. -/
theorem tendsto_sinrCoNav (αM : ℝ) {αU γ : ℝ} (hαU : αU ≠ 0) (hγ : γ ≠ 0) (ρSq : ℝ) :
    Tendsto (fun L : ℕ => sinrCoNav αM αU (hSq L) γ ρSq) atTop
      (𝓝 (αM ^ 2 / αU ^ 2)) := by
  set c : ℝ := (β * m₁ * m₂) ^ 2
  have hc : c ≠ 0 := pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hβ hm₁) hm₂)
  have hdiv := (((tendsto_const_nhds (x := αM ^ 2)).mul hhSq).mul_const γ).div
    ((((tendsto_const_nhds (x := αU ^ 2)).mul hhSq).mul_const γ).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_sq_atTop :
        Tendsto (fun L : ℕ => ρSq / (L : ℝ) ^ 2) atTop (𝓝 0)))
    (by rw [add_zero]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hαU) hc) hγ)
  rw [show (αM ^ 2 * c * γ) / (αU ^ 2 * c * γ + 0) = αM ^ 2 / αU ^ 2 by
    rw [add_zero]; field_simp] at hdiv
  refine hdiv.congr' <| by
    filter_upwards [eventually_ne_atTop 0] with L hL
    have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL
    simp only [Pi.div_apply, sinrCoNav_def]; field_simp

/-- Asymptotic limit of `coInacMulticastRate αM αU (hSq L) γ ρSq` as `L → ∞`. -/
theorem tendsto_coInacMulticastRate (αM : ℝ) {αU γ : ℝ} (hαU : αU ≠ 0) (hγ : γ ≠ 0) (ρSq : ℝ) :
    Tendsto (fun L : ℕ => coInacMulticastRate αM αU (hSq L) γ ρSq) atTop
      (𝓝 (Real.logb 2 (1 + αM ^ 2 / αU ^ 2))) := by
  simpa only [coInacMulticastRate_def] using (tendsto_const_nhds.add
    (tendsto_sinrCoNav hhSq hβ hm₁ hm₂ αM hαU hγ ρSq)).logb (by positivity)

/-- Asymptotic ratio equivalence of `sinrCoComm` to its channel-hardened expression. -/
theorem tendsto_sinrCoComm_div_hardened {αU γ ρSq : ℝ}
    (hαU : αU ≠ 0) (hγ : γ ≠ 0) (hρ : ρSq ≠ 0) :
    Tendsto (fun L : ℕ => sinrCoComm αU (hSq L) γ ρSq /
      sinrCoComm αU (risHardenedGainSq L β m₁ m₂) γ ρSq) atTop (𝓝 1) := by
  set c : ℝ := (β * m₁ * m₂) ^ 2
  have hc : c ≠ 0 := pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hβ hm₁) hm₂)
  have hdiv := hhSq.div_const c; rw [div_self hc] at hdiv
  refine hdiv.congr' <| by
    filter_upwards [eventually_ne_atTop 0] with L hL
    have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL
    simp only [sinrCoComm_def, risHardenedGainSq_def, c]; field_simp

/-- Asymptotic rate-difference equivalence of `coInacUnicastRate` to its hardened expression. -/
theorem tendsto_coInacUnicastRate_sub_hardened {αU γ ρSq : ℝ}
    (hαU : αU ≠ 0) (hγ : 0 < γ) (hρ : 0 < ρSq) :
    Tendsto (fun L : ℕ => coInacUnicastRate αU (hSq L) γ ρSq -
      coInacUnicastRate αU (risHardenedGainSq L β m₁ m₂) γ ρSq) atTop (𝓝 0) := by
  set c : ℝ := (β * m₁ * m₂) ^ 2
  have hc : 0 < c := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hβ hm₁) hm₂)
  have ha : Tendsto (fun L : ℕ => ρSq / (αU ^ 2 * γ) / (L : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_sq_atTop
  have hratio := (ha.add hhSq).div (ha.add (tendsto_const_nhds (x := c))) (by linarith)
  rw [div_self (by linarith)] at hratio
  have hlog := hratio.logb (b := 2) one_ne_zero; rw [Real.logb_one] at hlog
  refine hlog.congr' <| by
    filter_upwards [eventually_ge_atTop 1, eventually_gain_pos hhSq hβ hm₁ hm₂] with L hL1 hh
    have hs1 : 0 < 1 + sinrCoComm αU (hSq L) γ ρSq := by
      rw [sinrCoComm_def]; positivity
    have hs2 : 0 < 1 + sinrCoComm αU (risHardenedGainSq L β m₁ m₂) γ ρSq := by
      rw [sinrCoComm_def, risHardenedGainSq_def]; positivity
    simp only [Pi.div_apply]
    rw [coInacUnicastRate_def, coInacUnicastRate_def, ← Real.logb_div hs1.ne' hs2.ne']
    congr 1; rw [sinrCoComm_def, sinrCoComm_def, risHardenedGainSq_def]
    have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have := hγ.ne'; have := hρ.ne'; dsimp only [c]; field_simp

/-- Unbounded growth of `coInacUnicastRate αU (hSq L) γ ρSq` as `L → ∞`. -/
theorem tendsto_coInacUnicastRate_atTop {αU γ ρSq : ℝ}
    (hαU : αU ≠ 0) (hγ : 0 < γ) (hρ : 0 < ρSq) :
    Tendsto (fun L : ℕ => coInacUnicastRate αU (hSq L) γ ρSq) atTop atTop := by
  have hc : 0 < (β * m₁ * m₂) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hβ hm₁) hm₂)
  have hh_atTop : Tendsto hSq atTop atTop :=
    (hhSq.pos_mul_atTop hc tendsto_natCast_sq_atTop).congr' <| by
      filter_upwards [eventually_ne_atTop 0] with L hL
      exact div_mul_cancel₀ (hSq L) (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hL))
  simp_rw [coInacUnicastRate_def]
  exact (Real.tendsto_logb_atTop one_lt_two).comp <|
    ((hh_atTop.const_mul_atTop (by positivity : 0 < αU ^ 2 * γ / ρSq)).atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))).congr fun L => by rw [sinrCoComm_def]; ring

/-- Within CO-INAC, for large `L`, the uni-cast rate exceeds the multi-cast rate. -/
theorem eventually_coInacMulticastRate_lt_unicastRate (αM : ℝ) {αU γ ρSq : ℝ}
    (hαU : αU ≠ 0) (hγ : 0 < γ) (hρ : 0 < ρSq) : ∀ᶠ L : ℕ in atTop,
      coInacMulticastRate αM αU (hSq L) γ ρSq < coInacUnicastRate αU (hSq L) γ ρSq := by
  have hgt := (tendsto_coInacUnicastRate_atTop hhSq hβ hm₁ hm₂ hαU hγ hρ).eventually_gt_atTop
    (Real.logb 2 (1 + αM ^ 2 / αU ^ 2))
  filter_upwards [eventually_gain_pos hhSq hβ hm₁ hm₂, hgt] with L hh hgt
  exact lt_of_le_of_lt (coInacMulticastRate_le αM hαU hh.le hγ.le hρ.le) hgt

/-- Asymptotic limit of `sinrNoComm αM αU (hSq L) γ ρSq` as `L → ∞`. -/
theorem tendsto_sinrNoComm {αM : ℝ} (αU : ℝ) {γ : ℝ} (hαM : αM ≠ 0) (hγ : γ ≠ 0) (ρSq : ℝ) :
    Tendsto (fun L : ℕ => sinrNoComm αM αU (hSq L) γ ρSq) atTop (𝓝 (αU ^ 2 / αM ^ 2)) := by
  simp_rw [sinrNoComm_eq_sinrCoNav]
  exact tendsto_sinrCoNav hhSq hβ hm₁ hm₂ αU hαM hγ ρSq

/-- Asymptotic limit of `noInacUnicastRate αM αU (hSq L) γ ρSq` as `L → ∞`. -/
theorem tendsto_noInacUnicastRate {αM : ℝ} (αU : ℝ) {γ : ℝ} (hαM : αM ≠ 0) (hγ : γ ≠ 0)
    (ρSq : ℝ) :
    Tendsto (fun L : ℕ => noInacUnicastRate αM αU (hSq L) γ ρSq) atTop
      (𝓝 (Real.logb 2 (1 + αU ^ 2 / αM ^ 2))) := by
  simp_rw [noInacUnicastRate_def, sinrNoComm_eq_sinrCoNav, ← coInacMulticastRate_def]
  exact tendsto_coInacMulticastRate hhSq hβ hm₁ hm₂ αU hαM hγ ρSq

/-- Asymptotic ratio equivalence of `sinrNoNav` to its channel-hardened expression. -/
theorem tendsto_sinrNoNav_div_hardened {αM γ ρSq : ℝ}
    (hαM : αM ≠ 0) (hγ : γ ≠ 0) (hρ : ρSq ≠ 0) :
    Tendsto (fun L : ℕ => sinrNoNav αM (hSq L) γ ρSq /
      sinrNoNav αM (risHardenedGainSq L β m₁ m₂) γ ρSq) atTop (𝓝 1) := by
  simp_rw [sinrNoNav_eq_sinrCoComm]
  exact tendsto_sinrCoComm_div_hardened hhSq hβ hm₁ hm₂ hαM hγ hρ

/-- Asymptotic rate-difference equivalence of `noInacMulticastRate` to its hardened expression. -/
theorem tendsto_noInacMulticastRate_sub_hardened {αM γ ρSq : ℝ}
    (hαM : αM ≠ 0) (hγ : 0 < γ) (hρ : 0 < ρSq) :
    Tendsto (fun L : ℕ => noInacMulticastRate αM (hSq L) γ ρSq -
      noInacMulticastRate αM (risHardenedGainSq L β m₁ m₂) γ ρSq) atTop (𝓝 0) := by
  simp_rw [noInacMulticastRate_def, sinrNoNav_eq_sinrCoComm, ← coInacUnicastRate_def]
  exact tendsto_coInacUnicastRate_sub_hardened hhSq hβ hm₁ hm₂ hαM hγ hρ

/-- Unbounded growth of `noInacMulticastRate αM (hSq L) γ ρSq` as `L → ∞`. -/
theorem tendsto_noInacMulticastRate_atTop {αM γ ρSq : ℝ}
    (hαM : αM ≠ 0) (hγ : 0 < γ) (hρ : 0 < ρSq) :
    Tendsto (fun L : ℕ => noInacMulticastRate αM (hSq L) γ ρSq) atTop atTop := by
  simp_rw [noInacMulticastRate_def, sinrNoNav_eq_sinrCoComm, ← coInacUnicastRate_def]
  exact tendsto_coInacUnicastRate_atTop hhSq hβ hm₁ hm₂ hαM hγ hρ

/-- Within NO-INAC, for large `L`, the multi-cast rate exceeds the uni-cast rate. -/
theorem eventually_noInacUnicastRate_lt_multicastRate {αM : ℝ} (αU : ℝ) {γ ρSq : ℝ}
    (hαM : αM ≠ 0) (hγ : 0 < γ) (hρ : 0 < ρSq) : ∀ᶠ L : ℕ in atTop,
      noInacUnicastRate αM αU (hSq L) γ ρSq < noInacMulticastRate αM (hSq L) γ ρSq := by
  simp_rw [noInacUnicastRate_def, noInacMulticastRate_def, sinrNoComm_eq_sinrCoNav,
    sinrNoNav_eq_sinrCoComm, ← coInacMulticastRate_def, ← coInacUnicastRate_def]
  exact eventually_coInacMulticastRate_lt_unicastRate hhSq hβ hm₁ hm₂ αU hαM hγ hρ
end HardeningAsymptotics

section HardenedSpec
variable {β m₁ m₂ : ℝ} (hβ : β ≠ 0) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
include hβ hm₁ hm₂

/-- Specialization of `tendsto_sinrCoNav` to `risHardenedGainSq L β m₁ m₂`. -/
theorem tendsto_sinrCoNav_hardened (αM : ℝ) {αU γ : ℝ} (hαU : αU ≠ 0) (hγ : γ ≠ 0)
    (ρSq : ℝ) : Tendsto (fun L : ℕ => sinrCoNav αM αU
      (risHardenedGainSq L β m₁ m₂) γ ρSq) atTop (𝓝 (αM ^ 2 / αU ^ 2)) :=
  tendsto_sinrCoNav (tendsto_risHardenedGainSq_div_sq β m₁ m₂) hβ hm₁ hm₂ αM hαU hγ ρSq
/-- Specialization of `tendsto_coInacMulticastRate` to `risHardenedGainSq L β m₁ m₂`. -/
theorem tendsto_coInacMulticastRate_hardened (αM : ℝ) {αU γ : ℝ} (hαU : αU ≠ 0) (hγ : γ ≠ 0)
    (ρSq : ℝ) : Tendsto (fun L : ℕ => coInacMulticastRate αM αU
      (risHardenedGainSq L β m₁ m₂) γ ρSq) atTop (𝓝 (Real.logb 2 (1 + αM ^ 2 / αU ^ 2))) :=
  tendsto_coInacMulticastRate (tendsto_risHardenedGainSq_div_sq β m₁ m₂) hβ hm₁ hm₂ αM hαU hγ ρSq
/-- Specialization of `tendsto_coInacUnicastRate_atTop` to `risHardenedGainSq L β m₁ m₂`. -/
theorem tendsto_coInacUnicastRate_hardened_atTop {αU γ ρSq : ℝ} (hαU : αU ≠ 0)
    (hγ : 0 < γ) (hρ : 0 < ρSq) :
    Tendsto (fun L : ℕ => coInacUnicastRate αU (risHardenedGainSq L β m₁ m₂) γ ρSq) atTop atTop :=
  tendsto_coInacUnicastRate_atTop (tendsto_risHardenedGainSq_div_sq β m₁ m₂)
    hβ hm₁ hm₂ hαU hγ hρ
/-- Specialization of `tendsto_sinrNoComm` to `risHardenedGainSq L β m₁ m₂`. -/
theorem tendsto_sinrNoComm_hardened {αM : ℝ} (αU : ℝ) {γ : ℝ} (hαM : αM ≠ 0) (hγ : γ ≠ 0)
    (ρSq : ℝ) : Tendsto (fun L : ℕ => sinrNoComm αM αU
      (risHardenedGainSq L β m₁ m₂) γ ρSq) atTop (𝓝 (αU ^ 2 / αM ^ 2)) :=
  tendsto_sinrNoComm (tendsto_risHardenedGainSq_div_sq β m₁ m₂) hβ hm₁ hm₂ αU hαM hγ ρSq
/-- Specialization of `tendsto_noInacUnicastRate` to `risHardenedGainSq L β m₁ m₂`. -/
theorem tendsto_noInacUnicastRate_hardened {αM : ℝ} (αU : ℝ) {γ : ℝ} (hαM : αM ≠ 0) (hγ : γ ≠ 0)
    (ρSq : ℝ) : Tendsto (fun L : ℕ => noInacUnicastRate αM αU
      (risHardenedGainSq L β m₁ m₂) γ ρSq) atTop (𝓝 (Real.logb 2 (1 + αU ^ 2 / αM ^ 2))) :=
  tendsto_noInacUnicastRate (tendsto_risHardenedGainSq_div_sq β m₁ m₂) hβ hm₁ hm₂ αU hαM hγ ρSq
/-- Specialization of `tendsto_noInacMulticastRate_atTop` to `risHardenedGainSq L β m₁ m₂`. -/
theorem tendsto_noInacMulticastRate_hardened_atTop {αM γ ρSq : ℝ} (hαM : αM ≠ 0)
    (hγ : 0 < γ) (hρ : 0 < ρSq) : Tendsto (fun L : ℕ =>
      noInacMulticastRate αM (risHardenedGainSq L β m₁ m₂) γ ρSq) atTop atTop :=
  tendsto_noInacMulticastRate_atTop (tendsto_risHardenedGainSq_div_sq β m₁ m₂)
    hβ hm₁ hm₂ hαM hγ hρ
end HardenedSpec

private lemma abs_sinrCoNav_sub_le {L : ℕ} (hL : 1 ≤ L) (U u₀ αM : ℝ)
    {αU γ ρSq : ℝ} (hu₀ : 0 < u₀) (hU : u₀ / 2 ≤ U) (hαU : αU ≠ 0) (hγ : 0 < γ) (hρ : 0 ≤ ρSq) :
    |sinrCoNav αM αU ((L : ℝ) ^ 2 * U) γ ρSq - αM ^ 2 / αU ^ 2| ≤
      ((2 * αM ^ 2 * ρSq) / (αU ^ 4 * u₀ * γ)) / (L : ℝ) ^ 2 := by
  have : 0 < U := by linarith
  have : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hden : (1 / 2 : ℝ) * αU ^ 4 * u₀ * γ * (L : ℝ) ^ 2 ≤
      αU ^ 2 * (αU ^ 2 * ((L : ℝ) ^ 2 * U) * γ + ρSq) := by
    nlinarith [mul_nonneg (by positivity : 0 ≤ αU ^ 4 * (L : ℝ) ^ 2 * γ) (sub_nonneg.mpr hU),
      mul_nonneg (sq_nonneg αU) hρ]
  have hfrac : sinrCoNav αM αU ((L : ℝ) ^ 2 * U) γ ρSq - αM ^ 2 / αU ^ 2 =
      -(αM ^ 2 * ρSq) / (αU ^ 2 * (αU ^ 2 * ((L : ℝ) ^ 2 * U) * γ + ρSq)) := by
    rw [sinrCoNav_def, div_sub_div _ _ (by positivity) (pow_ne_zero 2 hαU)]
    congr 1 <;> ring
  rw [hfrac, neg_div, abs_neg, abs_of_nonneg (by positivity)]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq (by ring)

section StochasticINAC
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {β : ℝ} (hβ : β ≠ 0) {X Y : ℕ → Ω → ℝ} {m₁ m₂ v₁ v₂ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
  (hXLp : ∀ l, MemLp (X l) 2 P) (hYLp : ∀ l, MemLp (Y l) 2 P)
  (hindepXY : ∀ l, IndepFun (X l) (Y l) P) (hpair : Pairwise fun l₁ l₂ : ℕ =>
    IndepFun (fun ω => X l₁ ω * Y l₁ ω) (fun ω => X l₂ ω * Y l₂ ω) P)
  (hXmean : ∀ l, ∫ ω, X l ω ∂P = m₁) (hYmean : ∀ l, ∫ ω, Y l ω ∂P = m₂)
  (hXvar : ∀ l, variance (X l) P = v₁) (hYvar : ∀ l, variance (Y l) P = v₂)
include hβ hm₁ hm₂ hXLp hYLp hindepXY hpair hXmean hYmean hXvar hYvar

/-- Stochastic convergence in probability of the random CO-INAC multi-cast SINR. -/
theorem tendstoInMeasure_sinrCoNav (αM : ℝ) {αU γ ρSq : ℝ}
    (hαU : αU ≠ 0) (hγ : 0 < γ) (hρ : 0 ≤ ρSq) :
    TendstoInMeasure P (fun L : ℕ => fun ω =>
      sinrCoNav αM αU ((∑ l ∈ Finset.range L, β * X l ω * Y l ω) ^ 2) γ ρSq)
      atTop (fun _ => αM ^ 2 / αU ^ 2) := by
  have hsq := tendstoInMeasure_risSampleAvgAmplitude_sq
    hXLp hYLp hindepXY hpair hXmean hYmean hXvar hYvar β
  rw [tendstoInMeasure_iff_measureReal_norm] at hsq ⊢; intro ε hε
  set u₀ : ℝ := (β * m₁ * m₂) ^ 2
  have hu₀ : 0 < u₀ := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hβ hm₁) hm₂)
  have hC_ev : ∀ᶠ L : ℕ in atTop, ((2 * αM ^ 2 * ρSq) / (αU ^ 4 * u₀ * γ)) / (L : ℝ) ^ 2 < ε :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_sq_atTop).eventually (Iio_mem_nhds hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hsq (u₀ / 2) (by positivity)) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1, hC_ev] with L hL1 hCL
  refine measureReal_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢; by_contra! hlt
  have hle := abs_sinrCoNav_sub_le hL1 (risSampleAvgAmplitude L β X Y ω ^ 2) u₀ αM hu₀
    (by linarith [(abs_lt.mp hlt).1]) hαU hγ hρ
  rw [← sum_sq_eq_sq_mul_sampleAvg hL1] at hle; linarith

/-- Stochastic convergence in probability of the random CO-INAC multi-cast achievable rate. -/
theorem tendstoInMeasure_coInacMulticastRate (αM : ℝ) {αU γ ρSq : ℝ}
    (hαU : αU ≠ 0) (hγ : 0 < γ) (hρ : 0 ≤ ρSq) :
    TendstoInMeasure P (fun L : ℕ => fun ω =>
      coInacMulticastRate αM αU ((∑ l ∈ Finset.range L, β * X l ω * Y l ω) ^ 2) γ ρSq)
      atTop (fun _ => Real.logb 2 (1 + αM ^ 2 / αU ^ 2)) := by
  simp_rw [coInacMulticastRate_def]
  exact tendstoInMeasure_real_comp (fun x : ℝ => Real.logb 2 (1 + x))
    (tendstoInMeasure_sinrCoNav hβ hm₁ hm₂
      hXLp hYLp hindepXY hpair hXmean hYmean hXvar hYvar αM hαU hγ hρ)
    (ContinuousAt.logb (by fun_prop) (by positivity))

/-- Stochastic convergence in probability of the random CO-INAC uni-cast SINR ratio to `1`. -/
theorem tendstoInMeasure_sinrCoComm_div_hardened {αU γ ρSq : ℝ}
    (hαU : αU ≠ 0) (hγ : γ ≠ 0) (hρ : ρSq ≠ 0) :
    TendstoInMeasure P (fun L : ℕ => fun ω =>
      sinrCoComm αU ((∑ l ∈ Finset.range L, β * X l ω * Y l ω) ^ 2) γ ρSq /
        sinrCoComm αU (risHardenedGainSq L β m₁ m₂) γ ρSq) atTop (fun _ => 1) := by
  have hu₀ : (β * m₁ * m₂) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hβ hm₁) hm₂)
  have hdiv := tendstoInMeasure_real_comp (· / (β * m₁ * m₂) ^ 2)
    (tendstoInMeasure_risSampleAvgAmplitude_sq
      hXLp hYLp hindepXY hpair hXmean hYmean hXvar hYvar β) (continuousAt_id.div_const _)
  rw [div_self hu₀] at hdiv; refine hdiv.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ne_atTop 0] with L hL
  refine Eventually.of_forall fun ω => ?_
  have : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL
  dsimp only; rw [risSampleAvgAmplitude_def, sinrCoComm_def, sinrCoComm_def,
    risHardenedGainSq_def]; field_simp

/-- Stochastic convergence in probability of the random CO-INAC uni-cast rate minus its
channel-hardened rate `coInacUnicastRate αU (risHardenedGainSq L β m₁ m₂) γ ρSq` to `0`. -/
theorem tendstoInMeasure_coInacUnicastRate_sub_hardened {αU γ ρSq : ℝ}
    (hαU : αU ≠ 0) (hγ : 0 < γ) (hρ : 0 < ρSq) :
    TendstoInMeasure P (fun L : ℕ => fun ω =>
      coInacUnicastRate αU ((∑ l ∈ Finset.range L, β * X l ω * Y l ω) ^ 2) γ ρSq -
        coInacUnicastRate αU (risHardenedGainSq L β m₁ m₂) γ ρSq) atTop (fun _ => 0) := by
  have hsq := tendstoInMeasure_risSampleAvgAmplitude_sq
    hXLp hYLp hindepXY hpair hXmean hYmean hXvar hYvar β
  rw [tendstoInMeasure_iff_measureReal_norm] at hsq ⊢
  intro ε hε
  set u₀ : ℝ := (β * m₁ * m₂) ^ 2
  have hu₀ : 0 < u₀ := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hβ hm₁) hm₂)
  have hcont_log : ContinuousAt (fun r : ℝ => Real.logb 2 r) 1 :=
    ContinuousAt.logb continuousAt_id one_ne_zero
  obtain ⟨η, hη, hlog_ball⟩ := Metric.continuousAt_iff.mp hcont_log ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hsq (η * u₀) (mul_pos hη hu₀)) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with L hL1
  refine measureReal_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, sub_zero] at hω ⊢
  by_contra! hlt
  set S : ℝ := (∑ l ∈ Finset.range L, β * X l ω * Y l ω) ^ 2
  have hS_eq : S = (L : ℝ) ^ 2 * risSampleAvgAmplitude L β X Y ω ^ 2 :=
    sum_sq_eq_sq_mul_sampleAvg hL1 β X Y ω
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL1
  have h1_pos : 0 < 1 + sinrCoComm αU S γ ρSq := by
    rw [sinrCoComm_def]; have : 0 ≤ S := sq_nonneg _; positivity
  have h2_pos : 0 < 1 + sinrCoComm αU (risHardenedGainSq L β m₁ m₂) γ ρSq := by
    rw [sinrCoComm_def, risHardenedGainSq_def]; positivity
  set r : ℝ := (1 + sinrCoComm αU S γ ρSq) /
    (1 + sinrCoComm αU (risHardenedGainSq L β m₁ m₂) γ ρSq)
  have hr_diff : |r - 1| < η := by
    have hrew : r - 1 = (risSampleAvgAmplitude L β X Y ω ^ 2 - u₀) /
        (ρSq / (αU ^ 2 * γ * (L : ℝ) ^ 2) + u₀) := by
      dsimp only [r, u₀]
      rw [sinrCoComm_def, sinrCoComm_def, hS_eq, risHardenedGainSq_def]
      have hαU2 : αU ^ 2 ≠ 0 := pow_ne_zero 2 hαU
      have hL2 : (L : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hL_pos.ne'
      have := hγ.ne'; have := hρ.ne'
      field_simp
      ring
    have hden_ge : u₀ ≤ ρSq / (αU ^ 2 * γ * (L : ℝ) ^ 2) + u₀ :=
      le_add_of_nonneg_left (by positivity)
    rw [hrew, abs_div, abs_of_pos (lt_of_lt_of_le hu₀ hden_ge)]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_left (abs_nonneg _) hu₀ hden_ge)
      ((div_lt_iff₀ hu₀).mpr hlt)
  have hlog_lt : |Real.logb 2 r - Real.logb 2 1| < ε := by
    simpa only [Real.dist_eq] using hlog_ball (by simpa only [Real.dist_eq] using hr_diff)
  rw [Real.logb_one, sub_zero, Real.logb_div h1_pos.ne' h2_pos.ne',
    ← coInacUnicastRate_def, ← coInacUnicastRate_def] at hlog_lt
  linarith

/-- Stochastic convergence in probability of the random NO-INAC uni-cast SINR. -/
theorem tendstoInMeasure_sinrNoComm {αM : ℝ} (αU : ℝ) {γ ρSq : ℝ}
    (hαM : αM ≠ 0) (hγ : 0 < γ) (hρ : 0 ≤ ρSq) : TendstoInMeasure P (fun L : ℕ => fun ω =>
      sinrNoComm αM αU ((∑ l ∈ Finset.range L, β * X l ω * Y l ω) ^ 2) γ ρSq)
      atTop (fun _ => αU ^ 2 / αM ^ 2) := by
  simp_rw [sinrNoComm_eq_sinrCoNav]
  exact tendstoInMeasure_sinrCoNav
    hβ hm₁ hm₂ hXLp hYLp hindepXY hpair hXmean hYmean hXvar hYvar αU hαM hγ hρ

/-- Stochastic convergence in probability of the random NO-INAC uni-cast achievable rate. -/
theorem tendstoInMeasure_noInacUnicastRate {αM : ℝ} (αU : ℝ) {γ ρSq : ℝ}
    (hαM : αM ≠ 0) (hγ : 0 < γ) (hρ : 0 ≤ ρSq) : TendstoInMeasure P (fun L : ℕ => fun ω =>
      noInacUnicastRate αM αU ((∑ l ∈ Finset.range L, β * X l ω * Y l ω) ^ 2) γ ρSq)
      atTop (fun _ => Real.logb 2 (1 + αU ^ 2 / αM ^ 2)) := by
  simp_rw [noInacUnicastRate_def, sinrNoComm_eq_sinrCoNav, ← coInacMulticastRate_def]
  exact tendstoInMeasure_coInacMulticastRate
    hβ hm₁ hm₂ hXLp hYLp hindepXY hpair hXmean hYmean hXvar hYvar αU hαM hγ hρ

/-- Stochastic convergence in probability of the random NO-INAC multi-cast SINR ratio to `1`. -/
theorem tendstoInMeasure_sinrNoNav_div_hardened {αM γ ρSq : ℝ}
    (hαM : αM ≠ 0) (hγ : γ ≠ 0) (hρ : ρSq ≠ 0) :
    TendstoInMeasure P (fun L : ℕ => fun ω =>
      sinrNoNav αM ((∑ l ∈ Finset.range L, β * X l ω * Y l ω) ^ 2) γ ρSq /
        sinrNoNav αM (risHardenedGainSq L β m₁ m₂) γ ρSq) atTop (fun _ => 1) := by
  simp_rw [sinrNoNav_eq_sinrCoComm]
  exact tendstoInMeasure_sinrCoComm_div_hardened hβ hm₁ hm₂
    hXLp hYLp hindepXY hpair hXmean hYmean hXvar hYvar hαM hγ hρ

/-- Stochastic convergence in probability of the random NO-INAC multi-cast rate minus its
channel-hardened rate `noInacMulticastRate αM (risHardenedGainSq L β m₁ m₂) γ ρSq` to `0`. -/
theorem tendstoInMeasure_noInacMulticastRate_sub_hardened {αM γ ρSq : ℝ}
    (hαM : αM ≠ 0) (hγ : 0 < γ) (hρ : 0 < ρSq) :
    TendstoInMeasure P (fun L : ℕ => fun ω =>
      noInacMulticastRate αM ((∑ l ∈ Finset.range L, β * X l ω * Y l ω) ^ 2) γ ρSq -
        noInacMulticastRate αM (risHardenedGainSq L β m₁ m₂) γ ρSq) atTop (fun _ => 0) := by
  simp_rw [noInacMulticastRate_def, sinrNoNav_eq_sinrCoComm, ← coInacUnicastRate_def]
  exact tendstoInMeasure_coInacUnicastRate_sub_hardened hβ hm₁ hm₂
    hXLp hYLp hindepXY hpair hXmean hYmean hXvar hYvar hαM hγ hρ
end StochasticINAC

/-! ### Hybrid CO/NO-INAC Comparison -/

/-- Pointwise multi-cast capacity advantage of NO-INAC over CO-INAC once the squared channel gain
exceeds `αM_co ^ 2 * ρSq / (αU_co ^ 2 * αM_no ^ 2 * γ)`. -/
theorem coInacMulticastRate_lt_noInacMulticastRate_of_le (αM_co αU_co αM_no hSq γ ρSq : ℝ)
    (hαM_co : αM_co ≠ 0) (hαU_co : αU_co ≠ 0) (hhSq : 0 < hSq) (hγ : 0 < γ) (hρ : 0 < ρSq)
    (hthresh : αM_co ^ 2 * ρSq ≤ αU_co ^ 2 * αM_no ^ 2 * hSq * γ) :
    coInacMulticastRate αM_co αU_co hSq γ ρSq < noInacMulticastRate αM_no hSq γ ρSq := by
  have hceil_le : αM_co ^ 2 / αU_co ^ 2 ≤ sinrNoNav αM_no hSq γ ρSq := by
    rw [sinrNoNav_def, div_le_div_iff₀ (sq_pos_of_ne_zero hαU_co) hρ]; linarith
  rw [noInacMulticastRate_def]; exact lt_of_lt_of_le (coInacMulticastRate_lt hαM_co hαU_co hhSq hγ
    hρ) (Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith))

/-- Asymptotic multi-cast capacity comparison: for large `L`, NO-INAC outperforms CO-INAC. -/
theorem eventually_coInacMulticastRate_lt_noInacMulticastRate {hSq : ℕ → ℝ} {β m₁ m₂ : ℝ}
    (hhSq : Tendsto (fun L : ℕ => hSq L / (L : ℝ) ^ 2) atTop (𝓝 ((β * m₁ * m₂) ^ 2)))
    (hβ : β ≠ 0) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (αM_co : ℝ) {αU_co αM_no γ ρSq : ℝ}
    (hαU_co : αU_co ≠ 0) (hαM_no : αM_no ≠ 0) (hγ : 0 < γ) (hρ : 0 < ρSq) : ∀ᶠ L : ℕ in atTop,
      coInacMulticastRate αM_co αU_co (hSq L) γ ρSq <
        noInacMulticastRate αM_no (hSq L) γ ρSq := by
  have hgt := (tendsto_noInacMulticastRate_atTop hhSq hβ hm₁ hm₂ hαM_no hγ hρ).eventually_gt_atTop
    (Real.logb 2 (1 + αM_co ^ 2 / αU_co ^ 2))
  filter_upwards [eventually_gain_pos hhSq hβ hm₁ hm₂, hgt] with L hh hgt
  exact lt_of_le_of_lt (coInacMulticastRate_le αM_co hαU_co hh.le hγ.le hρ.le) hgt

/-- Specialization of `eventually_coInacMulticastRate_lt_noInacMulticastRate` to hardened gain. -/
theorem eventually_coInacMulticastRate_lt_noInacMulticastRate_hardened {β m₁ m₂ : ℝ}
    (hβ : β ≠ 0) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (αM_co : ℝ) {αU_co αM_no γ ρSq : ℝ}
    (hαU_co : αU_co ≠ 0) (hαM_no : αM_no ≠ 0) (hγ : 0 < γ) (hρ : 0 < ρSq) :
    ∀ᶠ L : ℕ in atTop, coInacMulticastRate αM_co αU_co (risHardenedGainSq L β m₁ m₂) γ ρSq <
      noInacMulticastRate αM_no (risHardenedGainSq L β m₁ m₂) γ ρSq :=
  eventually_coInacMulticastRate_lt_noInacMulticastRate
    (tendsto_risHardenedGainSq_div_sq β m₁ m₂) hβ hm₁ hm₂ αM_co hαU_co hαM_no hγ hρ

/-- Crossover squared RIS channel gain threshold between NO-INAC and CO-INAC uni-cast capacity. -/
def hybridUnicastCrossoverGainSq (αU_co αM_no αU_no γ ρSq : ℝ) : ℝ :=
  ((αU_no ^ 2 - αU_co ^ 2) * ρSq) / (αU_co ^ 2 * αM_no ^ 2 * γ)
/-- Defining formula for `hybridUnicastCrossoverGainSq`. -/
theorem hybridUnicastCrossoverGainSq_def (αU_co αM_no αU_no γ ρSq : ℝ) :
    hybridUnicastCrossoverGainSq αU_co αM_no αU_no γ ρSq =
      ((αU_no ^ 2 - αU_co ^ 2) * ρSq) / (αU_co ^ 2 * αM_no ^ 2 * γ) := by rfl

/-- Positivity of `hybridUnicastCrossoverGainSq` when `αU_co ^ 2 < αU_no ^ 2`. -/
theorem hybridUnicastCrossoverGainSq_pos {αU_co αM_no αU_no γ ρSq : ℝ}
    (hpow : αU_co ^ 2 < αU_no ^ 2) (hαU_co : αU_co ≠ 0) (hαM_no : αM_no ≠ 0)
    (hγ : 0 < γ) (hρ : 0 < ρSq) : 0 < hybridUnicastCrossoverGainSq αU_co αM_no αU_no γ ρSq := by
  rw [hybridUnicastCrossoverGainSq_def]; have := sub_pos.mpr hpow; positivity

/-- Small-gain uni-cast regime: below threshold, NO-INAC strictly outperforms CO-INAC. -/
theorem coInacUnicastRate_lt_noInacUnicastRate_of_lt (αU_co αM_no αU_no hSq γ ρSq : ℝ)
    (hαU_co : αU_co ≠ 0) (hαM_no : αM_no ≠ 0) (hhSq : 0 < hSq) (hγ : 0 < γ) (hρ : 0 < ρSq)
    (hlt : hSq < hybridUnicastCrossoverGainSq αU_co αM_no αU_no γ ρSq) :
    coInacUnicastRate αU_co hSq γ ρSq < noInacUnicastRate αM_no αU_no hSq γ ρSq := by
  rw [coInacUnicastRate_def, noInacUnicastRate_def]
  refine Real.logb_lt_logb one_lt_two (by rw [sinrCoComm_def]; positivity) ?_
  rw [sinrCoComm_def, sinrNoComm_def, add_lt_add_iff_left,
    div_lt_div_iff₀ hρ (by positivity)]
  nlinarith [mul_pos hhSq hγ, (lt_div_iff₀ (by positivity : 0 < αU_co ^ 2 * αM_no ^ 2 * γ)).mp
    (hybridUnicastCrossoverGainSq_def _ _ _ _ _ ▸ hlt)]

/-- Exact crossover equality between CO-INAC and NO-INAC uni-cast capacity. -/
theorem coInacUnicastRate_eq_noInacUnicastRate_at_crossover (αU_co αM_no αU_no γ ρSq : ℝ)
    (hpow : αU_co ^ 2 ≤ αU_no ^ 2) (hαU_co : αU_co ≠ 0) (hαM_no : αM_no ≠ 0)
    (hγ : 0 < γ) (hρ : 0 < ρSq) :
    coInacUnicastRate αU_co (hybridUnicastCrossoverGainSq αU_co αM_no αU_no γ ρSq) γ ρSq =
      noInacUnicastRate αM_no αU_no
        (hybridUnicastCrossoverGainSq αU_co αM_no αU_no γ ρSq) γ ρSq := by
  have : 0 ≤ (αU_no ^ 2 - αU_co ^ 2) * ρSq / (αU_co ^ 2 * αM_no ^ 2 * γ) := by
    have := sub_nonneg.mpr hpow; positivity
  rw [coInacUnicastRate_def, noInacUnicastRate_def, sinrCoComm_def, sinrNoComm_def,
    hybridUnicastCrossoverGainSq_def]
  have : αM_no ^ 2 * ((αU_no ^ 2 - αU_co ^ 2) * ρSq /
      (αU_co ^ 2 * αM_no ^ 2 * γ)) * γ + ρSq ≠ 0 := by positivity
  have := hρ.ne'; have := pow_ne_zero 2 hαU_co; have := pow_ne_zero 2 hαM_no; have := hγ.ne'
  congr 2; field_simp; ring

/-- Large-gain uni-cast regime: above threshold, CO-INAC strictly outperforms NO-INAC. -/
theorem noInacUnicastRate_lt_coInacUnicastRate_of_gt (αU_co αM_no αU_no hSq γ ρSq : ℝ)
    (hαU_co : αU_co ≠ 0) (hαM_no : αM_no ≠ 0) (hhSq : 0 < hSq) (hγ : 0 < γ) (hρ : 0 < ρSq)
    (hgt : hybridUnicastCrossoverGainSq αU_co αM_no αU_no γ ρSq < hSq) :
    noInacUnicastRate αM_no αU_no hSq γ ρSq < coInacUnicastRate αU_co hSq γ ρSq := by
  rw [noInacUnicastRate_def, coInacUnicastRate_def]
  refine Real.logb_lt_logb one_lt_two (by rw [sinrNoComm_def]; positivity) ?_
  rw [sinrNoComm_def, sinrCoComm_def, add_lt_add_iff_left,
    div_lt_div_iff₀ (by positivity) hρ]
  nlinarith [mul_pos hhSq hγ, (div_lt_iff₀ (by positivity : 0 < αU_co ^ 2 * αM_no ^ 2 * γ)).mp
    (hybridUnicastCrossoverGainSq_def _ _ _ _ _ ▸ hgt)]

/-- Small-`L` hardened uni-cast comparison: NO-INAC outperforms CO-INAC below crossover. -/
theorem coInacUnicastRate_lt_noInacUnicastRate_hardened {L : ℕ} (hL : 1 ≤ L)
    {β m₁ m₂ : ℝ} (hβ : β ≠ 0) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (αU_co αM_no αU_no γ ρSq : ℝ) (hαU_co : αU_co ≠ 0) (hαM_no : αM_no ≠ 0)
    (hγ : 0 < γ) (hρ : 0 < ρSq) (hlt : risHardenedGainSq L β m₁ m₂ <
      hybridUnicastCrossoverGainSq αU_co αM_no αU_no γ ρSq) :
    coInacUnicastRate αU_co (risHardenedGainSq L β m₁ m₂) γ ρSq <
      noInacUnicastRate αM_no αU_no (risHardenedGainSq L β m₁ m₂) γ ρSq :=
  coInacUnicastRate_lt_noInacUnicastRate_of_lt αU_co αM_no αU_no _ γ ρSq hαU_co hαM_no
    (by have : (0 : ℝ) < L := Nat.cast_pos.mpr hL; rw [risHardenedGainSq_def]; positivity)
    hγ hρ hlt

/-- Large-`L` uni-cast capacity comparison: for large `L`, CO-INAC outperforms NO-INAC. -/
theorem eventually_noInacUnicastRate_lt_coInacUnicastRate {hSq : ℕ → ℝ} {β m₁ m₂ : ℝ}
    (hhSq : Tendsto (fun L : ℕ => hSq L / (L : ℝ) ^ 2) atTop (𝓝 ((β * m₁ * m₂) ^ 2)))
    (hβ : β ≠ 0) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (αU_co : ℝ) {αM_no : ℝ} (αU_no : ℝ)
    {γ ρSq : ℝ} (hαU_co : αU_co ≠ 0) (hαM_no : αM_no ≠ 0) (hγ : 0 < γ) (hρ : 0 < ρSq) :
    ∀ᶠ L : ℕ in atTop,
      noInacUnicastRate αM_no αU_no (hSq L) γ ρSq < coInacUnicastRate αU_co (hSq L) γ ρSq := by
  have hgt := (tendsto_coInacUnicastRate_atTop hhSq hβ hm₁ hm₂ hαU_co hγ hρ).eventually_gt_atTop
    (Real.logb 2 (1 + αU_no ^ 2 / αM_no ^ 2))
  filter_upwards [eventually_gain_pos hhSq hβ hm₁ hm₂, hgt] with L hh hgt
  exact lt_of_le_of_lt (noInacUnicastRate_le αU_no hαM_no hh.le hγ.le hρ.le) hgt

/-- Specialization of `eventually_noInacUnicastRate_lt_coInacUnicastRate` to hardened gain. -/
theorem eventually_noInacUnicastRate_lt_coInacUnicastRate_hardened {β m₁ m₂ : ℝ}
    (hβ : β ≠ 0) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (αU_co : ℝ) {αM_no : ℝ} (αU_no : ℝ)
    {γ ρSq : ℝ} (hαU_co : αU_co ≠ 0) (hαM_no : αM_no ≠ 0) (hγ : 0 < γ) (hρ : 0 < ρSq) :
    ∀ᶠ L : ℕ in atTop, noInacUnicastRate αM_no αU_no (risHardenedGainSq L β m₁ m₂) γ ρSq <
      coInacUnicastRate αU_co (risHardenedGainSq L β m₁ m₂) γ ρSq :=
  eventually_noInacUnicastRate_lt_coInacUnicastRate
    (tendsto_risHardenedGainSq_div_sq β m₁ m₂) hβ hm₁ hm₂ αU_co αU_no hαU_co hαM_no hγ hρ

/-- Hybrid CO/NO-INAC uni-cast rate selecting the higher-rate mode for a given channel gain. -/
def hybridUnicastRate (αU_co αM_no αU_no hSq γ ρSq : ℝ) : ℝ :=
  max (coInacUnicastRate αU_co hSq γ ρSq) (noInacUnicastRate αM_no αU_no hSq γ ρSq)
/-- Defining formula for `hybridUnicastRate`. -/
theorem hybridUnicastRate_def (αU_co αM_no αU_no hSq γ ρSq : ℝ) :
    hybridUnicastRate αU_co αM_no αU_no hSq γ ρSq =
      max (coInacUnicastRate αU_co hSq γ ρSq) (noInacUnicastRate αM_no αU_no hSq γ ρSq) := by rfl

private lemma sq_le_sq_of_crossover_pos {αU_co αM_no αU_no γ ρSq : ℝ} (hαU_co : αU_co ≠ 0)
    (hαM_no : αM_no ≠ 0) (hγ : 0 < γ) (hρ : 0 < ρSq)
    (hpos : 0 < hybridUnicastCrossoverGainSq αU_co αM_no αU_no γ ρSq) : αU_co ^ 2 ≤ αU_no ^ 2 :=
  by
  rw [hybridUnicastCrossoverGainSq_def] at hpos
  linarith [pos_of_mul_pos_left ((div_pos_iff_of_pos_right
    (by positivity : 0 < αU_co ^ 2 * αM_no ^ 2 * γ)).mp hpos) hρ.le]

/-- In the small-gain regime `0 ≤ hSq ≤ hybridUnicastCrossoverGainSq`, hybrid selects NO-INAC. -/
theorem hybridUnicastRate_eq_noInac_of_le (αU_co αM_no αU_no hSq γ ρSq : ℝ)
    (hαU_co : αU_co ≠ 0) (hαM_no : αM_no ≠ 0) (hhSq : 0 ≤ hSq) (hγ : 0 < γ) (hρ : 0 < ρSq)
    (hle : hSq ≤ hybridUnicastCrossoverGainSq αU_co αM_no αU_no γ ρSq) :
    hybridUnicastRate αU_co αM_no αU_no hSq γ ρSq = noInacUnicastRate αM_no αU_no hSq γ ρSq := by
  rw [hybridUnicastRate_def, max_eq_right_iff]
  rcases eq_or_lt_of_le hhSq with rfl | hh_pos
  · simp [coInacUnicastRate_def, noInacUnicastRate_def, sinrCoComm_def, sinrNoComm_def]
  · rcases lt_or_eq_of_le hle with hlt | rfl
    · exact (coInacUnicastRate_lt_noInacUnicastRate_of_lt _ _ _ _ _ _
        hαU_co hαM_no hh_pos hγ hρ hlt).le
    · exact (coInacUnicastRate_eq_noInacUnicastRate_at_crossover _ _ _ _ _
        (sq_le_sq_of_crossover_pos hαU_co hαM_no hγ hρ hh_pos) hαU_co hαM_no hγ hρ).le

/-- In the large-gain regime `hybridUnicastCrossoverGainSq ≤ hSq`, hybrid selects CO-INAC. -/
theorem hybridUnicastRate_eq_coInac_of_ge (αU_co αM_no αU_no hSq γ ρSq : ℝ)
    (hαU_co : αU_co ≠ 0) (hαM_no : αM_no ≠ 0) (hhSq : 0 ≤ hSq) (hγ : 0 < γ) (hρ : 0 < ρSq)
    (hge : hybridUnicastCrossoverGainSq αU_co αM_no αU_no γ ρSq ≤ hSq) :
    hybridUnicastRate αU_co αM_no αU_no hSq γ ρSq = coInacUnicastRate αU_co hSq γ ρSq := by
  rw [hybridUnicastRate_def, max_eq_left_iff]
  rcases eq_or_lt_of_le hhSq with rfl | hh_pos
  · simp [coInacUnicastRate_def, noInacUnicastRate_def, sinrCoComm_def, sinrNoComm_def]
  · rcases lt_or_eq_of_le hge with hgt | hsq_eq
    · exact (noInacUnicastRate_lt_coInacUnicastRate_of_gt _ _ _ _ _ _
        hαU_co hαM_no hh_pos hγ hρ hgt).le
    · rw [← hsq_eq] at hh_pos ⊢
      exact (coInacUnicastRate_eq_noInacUnicastRate_at_crossover _ _ _ _ _
        (sq_le_sq_of_crossover_pos hαU_co hαM_no hγ hρ hh_pos) hαU_co hαM_no hγ hρ).symm.le

/-- Unbounded growth of `hybridUnicastRate αU_co αM_no αU_no (hSq L) γ ρSq` as `L → ∞`. -/
theorem tendsto_hybridUnicastRate_atTop {hSq : ℕ → ℝ} {β m₁ m₂ : ℝ}
    (hhSq : Tendsto (fun L : ℕ => hSq L / (L : ℝ) ^ 2) atTop (𝓝 ((β * m₁ * m₂) ^ 2)))
    (hβ : β ≠ 0) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (αU_co αM_no αU_no : ℝ)
    {γ ρSq : ℝ} (hαU_co : αU_co ≠ 0) (hγ : 0 < γ) (hρ : 0 < ρSq) :
    Tendsto (fun L : ℕ => hybridUnicastRate αU_co αM_no αU_no (hSq L) γ ρSq) atTop atTop := by
  simp_rw [hybridUnicastRate_def]
  exact tendsto_atTop_mono (fun _ => le_max_left _ _)
    (tendsto_coInacUnicastRate_atTop hhSq hβ hm₁ hm₂ hαU_co hγ hρ)

/-- Explicit crossover verification for nominal power allocations `(3 / 5, 2 / 5)` and
`(9 / 10, 1 / 10)`, yielding uni-cast crossover `25 * ρSq / (2 * γ) > 0` and multi-cast
dominance of NO-INAC above `15 * ρSq / γ`. -/
theorem hybridUnicastCrossover_nominal {αM_co αU_co αM_no αU_no γ ρSq : ℝ}
    (hM_co : αM_co ^ 2 = 3 / 5) (hU_co : αU_co ^ 2 = 2 / 5)
    (hM_no : αM_no ^ 2 = 1 / 10) (hU_no : αU_no ^ 2 = 9 / 10) (hγ : 0 < γ) (hρ : 0 < ρSq) :
    hybridUnicastCrossoverGainSq αU_co αM_no αU_no γ ρSq = 25 * ρSq / (2 * γ) ∧
      0 < hybridUnicastCrossoverGainSq αU_co αM_no αU_no γ ρSq ∧
      (∀ hSq : ℝ, 0 < hSq → hSq < 25 * ρSq / (2 * γ) →
        coInacUnicastRate αU_co hSq γ ρSq < noInacUnicastRate αM_no αU_no hSq γ ρSq) ∧
      (∀ hSq : ℝ, 25 * ρSq / (2 * γ) < hSq →
        noInacUnicastRate αM_no αU_no hSq γ ρSq < coInacUnicastRate αU_co hSq γ ρSq) ∧
      (∀ hSq : ℝ, 15 * ρSq / γ ≤ hSq →
        coInacMulticastRate αM_co αU_co hSq γ ρSq < noInacMulticastRate αM_no hSq γ ρSq) := by
  have hαM_co : αM_co ≠ 0 := fun h => by rw [h] at hM_co; norm_num at hM_co
  have hαU_co : αU_co ≠ 0 := fun h => by rw [h] at hU_co; norm_num at hU_co
  have hαM_no : αM_no ≠ 0 := fun h => by rw [h] at hM_no; norm_num at hM_no
  have hcross : hybridUnicastCrossoverGainSq αU_co αM_no αU_no γ ρSq = 25 * ρSq / (2 * γ) := by
    rw [hybridUnicastCrossoverGainSq_def, hU_co, hU_no, hM_no]; ring
  refine ⟨hcross, hcross ▸ by positivity, fun hSq hh0 hhlt =>
    coInacUnicastRate_lt_noInacUnicastRate_of_lt _ _ _ _ _ _ hαU_co hαM_no hh0 hγ hρ
      (hcross ▸ hhlt), fun hSq hhgt => noInacUnicastRate_lt_coInacUnicastRate_of_gt _ _ _ _ _ _
    hαU_co hαM_no (lt_trans (by positivity) hhgt) hγ hρ (hcross ▸ hhgt), fun hSq hge =>
    coInacMulticastRate_lt_noInacMulticastRate_of_le _ _ _ _ _ _ hαM_co hαU_co
      (lt_of_lt_of_le (by positivity) hge) hγ hρ ?_⟩
  have hle : 15 * ρSq ≤ hSq * γ := (div_le_iff₀ hγ).mp hge; rw [hM_co, hU_co, hM_no]; linarith
end Papers.arxiv_2305_09328
