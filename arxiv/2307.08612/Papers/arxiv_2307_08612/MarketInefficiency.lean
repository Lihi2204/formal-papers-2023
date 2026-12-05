module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jessica Morales Herrera, Raúl
   Salgado-García, "Trend patterns statistics for assessing irreversibility in cryptocurrencies:
   time-asymmetry versus inefficiency", arXiv:2307.08612 (v1), https://arxiv.org/abs/2307.08612.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08612.TrendPatterns
public import PaperLib.InformationTheory.Entropy.Conditional

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Logarithmic Returns, Binary Sign Discretization, and Market Inefficiency Index

Formalization of logarithmic returns, binary sign discretization, joint block entropy $H^L$, the
Brouty–Garcin inefficiency index $I_*^{L+1} = \log 2 + H^L - H^{L+1}$, its conditional-entropy
identity, nonnegativity, exact vanishing criterion for weak-form market efficiency, vanishing on
fair independent identically distributed surrogate/imputed return sequences, and the separation
between time-reversibility and market efficiency via a stationary symmetric two-state Markov
chain from Sections 4–6 of Morales Herrera and Salgado-García (`arXiv:2307.08612v1`).

## Main declarations
- `logReturn`, `logReturn_eq_log_sub_log`, `sum_logReturn_eq_log_div`: logarithmic returns of a
  positive price series and their additive telescoping over finite horizons.
- `returnSign`, `signProcess`, `measurable_returnSign`, `measurable_signProcess`: binary sign
  discretization of log returns (`true` for $\ell_t > 0$, `false` for $\ell_t \le 0$).
- `jointEntropy`, `inefficiencyIndex`, `inefficiencyIndex_eq_log_two_sub_condEntropy`,
  `inefficiencyIndex_nonneg`, `inefficiencyIndex_le_log_two`: block Shannon entropy $H^L$ and the
  Brouty–Garcin inefficiency index $I_*^{L+1} = \log 2 - H(X_L \mid X_0, \dots, X_{L-1}) \ge 0$.
- `inefficiencyIndex_eq_zero_iff`: weak-form efficiency characterization showing $I_*^{L+1} = 0$
  if and only if $X_L$ is conditionally a fair $\mathrm{Bernoulli}(1/2)$ variable given every
  reachable history $(X_0, \dots, X_{L-1}) = \mathbf{a}$.
- `inefficiencyIndex_eq_zero_of_iIndep_fair`,
  `inefficiencyIndex_signProcess_eq_zero_of_iIndep_symmetric`: vanishing of $I_*^{L+1}$ for fair
  i.i.d. binary sequences and symmetric i.i.d. real-valued return sequences.
- `exists_reversible_inefficient`: explicit construction of a stationary time-reversible binary
  Markov process (`IsReversibleProcess X P`) with $I_*^2 = \log 2 - h_{\mathrm{bin}}(1/4) > 0$,
  demonstrating that time-reversibility does not imply market efficiency.

## Source correspondence
In `CryptoIrreversibility.tex` (`arXiv:2307.08612v1`):
- Definition 4.1 (Section 4): `logReturn`, `logReturn_eq_log_sub_log`,
  `sum_logReturn_eq_log_div`.
- Sections 4.1 and 4.2 (data imputation and surrogate shuffling):
  `inefficiencyIndex_eq_zero_of_iIndep_fair`,
  `inefficiencyIndex_signProcess_eq_zero_of_iIndep_symmetric`.
- Section 4.3, Eqs. (27)–(32): `returnSign`, `signProcess`, `jointEntropy`,
  `inefficiencyIndex`, `inefficiencyIndex_eq_log_two_sub_condEntropy`,
  `inefficiencyIndex_nonneg`, `inefficiencyIndex_le_log_two`.
- Section 4.3, citing Brouty–Garcin Theorem 1: `inefficiencyIndex_eq_zero_iff`.
- Sections 5 and 6: `exists_reversible_inefficient`.
-/

public section

open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2307_08612

section LogReturnsAndSigns

/-- Logarithmic return $\ell_t = \log(P_{t+1} / P_t)$ of a price series $P$. -/
@[expose] noncomputable def logReturn (price : ℕ → ℝ) (t : ℕ) : ℝ :=
  Real.log (price (t + 1) / price t)

/-- Definitional unfolding of `logReturn`. -/
lemma logReturn_def (price : ℕ → ℝ) (t : ℕ) :
    logReturn price t = Real.log (price (t + 1) / price t) := rfl

/-- For strictly positive prices at times $t$ and $t + 1$, the logarithmic return equals the
difference of log prices $\log P_{t+1} - \log P_t$. -/
lemma logReturn_eq_log_sub_log {price : ℕ → ℝ} {t : ℕ}
    (ht : 0 < price t) (ht1 : 0 < price (t + 1)) :
    logReturn price t = Real.log (price (t + 1)) - Real.log (price t) := by
  rw [logReturn_def, Real.log_div ht1.ne' ht.ne']

/-- Telescoping sum of logarithmic returns over the first $n$ steps for a strictly positive price
series: $\sum_{t=0}^{n-1} \ell_t = \log(P_n / P_0)$. -/
theorem sum_logReturn_eq_log_div {price : ℕ → ℝ} {n : ℕ}
    (hpos : ∀ k ≤ n, 0 < price k) :
    ∑ t ∈ Finset.range n, logReturn price t = Real.log (price n / price 0) := by
  induction n with
  | zero =>
    simp [div_self (hpos 0 le_rfl).ne']
  | succ m ih =>
    rw [Finset.sum_range_succ, ih fun k hk ↦ hpos k (Nat.le_succ_of_le hk), logReturn_def]
    have h0 : price 0 ≠ 0 := (hpos 0 (Nat.zero_le _)).ne'
    have hm : price m ≠ 0 := (hpos m (Nat.le_succ m)).ne'
    have hm1 : price (m + 1) ≠ 0 := (hpos (m + 1) le_rfl).ne'
    rw [← Real.log_mul (div_ne_zero hm h0) (div_ne_zero hm1 hm)]
    congr 1
    field_simp

/-- Binary sign discretization of a logarithmic return $\ell \in \mathbb{R}$, returning `true`
(encoding $1$) when $\ell > 0$ and `false` (encoding $0$) when $\ell \le 0$. -/
@[expose] noncomputable def returnSign (ℓ : ℝ) : Bool :=
  decide (0 < ℓ)

/-- Definitional unfolding of `returnSign`. -/
lemma returnSign_def (ℓ : ℝ) : returnSign ℓ = decide (0 < ℓ) := rfl

/-- `returnSign ℓ` is `true` if and only if $0 < \ell$. -/
@[simp]
lemma returnSign_eq_true (ℓ : ℝ) : returnSign ℓ = true ↔ 0 < ℓ :=
  decide_eq_true_iff

/-- `returnSign ℓ` is `false` if and only if $\ell \le 0$. -/
@[simp]
lemma returnSign_eq_false (ℓ : ℝ) : returnSign ℓ = false ↔ ℓ ≤ 0 := by
  simp [returnSign_def]

/-- Measurability of `returnSign : ℝ → Bool`. -/
lemma measurable_returnSign : Measurable returnSign := by
  refine measurable_to_countable' fun b ↦ ?_
  cases b with
  | false =>
    have hpre : returnSign ⁻¹' ({false} : Set Bool) = Set.Iic (0 : ℝ) := by
      ext x; simp
    rw [hpre]
    exact measurableSet_Iic
  | true =>
    have hpre : returnSign ⁻¹' ({true} : Set Bool) = Set.Ioi (0 : ℝ) := by
      ext x; simp
    rw [hpre]
    exact measurableSet_Ioi

/-- Binary sign process $X_t(\omega) = \mathbf{1}_{\{\ell_t(\omega) > 0\}}$ induced by a
real-valued return process $\{\ell_t : t \in \mathbb{N}_0\}$. -/
@[expose] noncomputable def signProcess {Ω : Type*} (ℓ : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : Bool :=
  returnSign (ℓ t ω)

/-- Definitional unfolding of `signProcess`. -/
lemma signProcess_def {Ω : Type*} (ℓ : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    signProcess ℓ t ω = returnSign (ℓ t ω) := rfl

/-- Pointwise evaluation of `signProcess`. -/
@[simp]
lemma signProcess_apply {Ω : Type*} (ℓ : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    signProcess ℓ t ω = returnSign (ℓ t ω) := rfl

/-- Measurability of `signProcess ℓ t` when each return $\ell_t$ is measurable. -/
lemma measurable_signProcess {Ω : Type*} [MeasurableSpace Ω] {ℓ : ℕ → Ω → ℝ}
    (hℓ : ∀ t, Measurable (ℓ t)) (t : ℕ) :
    Measurable (signProcess ℓ t) :=
  measurable_returnSign.comp (hℓ t)

end LogReturnsAndSigns

section InefficiencyIndex

/-- Joint Shannon entropy $H^L = H(X_0, \dots, X_{L-1})$ of a length-$L$ binary sign trajectory. -/
@[expose] noncomputable def jointEntropy {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → Bool) (P : Measure Ω) (L : ℕ) : ℝ :=
  InformationTheory.shannonEntropyRVReal (fun ω (k : Fin L) ↦ X k.val ω) P

/-- Definitional unfolding of `jointEntropy`. -/
lemma jointEntropy_def {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → Bool) (P : Measure Ω) (L : ℕ) :
    jointEntropy X P L =
      InformationTheory.shannonEntropyRVReal (fun ω (k : Fin L) ↦ X k.val ω) P := rfl

/-- The joint Shannon entropy of an empty trajectory ($L = 0$) vanishes under any probability
measure. -/
@[simp]
theorem jointEntropy_zero {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → Bool) (P : Measure Ω) [IsProbabilityMeasure P] :
    jointEntropy X P 0 = 0 := by
  rw [jointEntropy_def, InformationTheory.shannonEntropyRVReal_pi_fin fun k : Fin 0 ↦ Fin.elim0 k]
  simp

/-- Brouty–Garcin market inefficiency index $I_*^{L+1} = \log 2 + H^L - H^{L+1}$ measuring the
conditional entropy deficit of $X_L$ relative to a fair $\mathrm{Bernoulli}(1/2)$ variable
given the past $L$ signs $(X_0, \dots, X_{L-1})$. -/
@[expose] noncomputable def inefficiencyIndex {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → Bool) (P : Measure Ω) (L : ℕ) : ℝ :=
  Real.log 2 + jointEntropy X P L - jointEntropy X P (L + 1)

/-- Definitional unfolding of `inefficiencyIndex`. -/
lemma inefficiencyIndex_def {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → Bool) (P : Measure Ω) (L : ℕ) :
    inefficiencyIndex X P L = Real.log 2 + jointEntropy X P L - jointEntropy X P (L + 1) := rfl

/-- Chain-rule identity expressing the inefficiency index as $\log 2$ minus the conditional
Shannon entropy $H(X_L \mid X_0, \dots, X_{L-1})$. -/
theorem inefficiencyIndex_eq_log_two_sub_condEntropy {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → Bool} (hX : ∀ k, Measurable (X k)) {P : Measure Ω} [IsProbabilityMeasure P]
    (L : ℕ) :
    inefficiencyIndex X P L =
      Real.log 2 -
        InformationTheory.condEntropyRVReal (X L) (fun ω (k : Fin L) ↦ X k.val ω) P := by
  have hchain : jointEntropy X P (L + 1) =
      jointEntropy X P L +
        InformationTheory.condEntropyRVReal (X L) (fun ω (k : Fin L) ↦ X k.val ω) P := by
    rw [jointEntropy_def, jointEntropy_def,
      InformationTheory.shannonEntropyRVReal_pi_fin fun k : Fin (L + 1) ↦ (hX k.val).aemeasurable,
      InformationTheory.shannonEntropyRVReal_pi_fin fun k : Fin L ↦ (hX k.val).aemeasurable,
      Fin.sum_univ_castSucc]
    rfl
  rw [inefficiencyIndex_def, hchain]
  ring

/-- Nonnegativity of the Brouty–Garcin inefficiency index: $0 \le I_*^{L+1}$. -/
theorem inefficiencyIndex_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → Bool} (hX : ∀ k, Measurable (X k)) {P : Measure Ω} [IsProbabilityMeasure P]
    (L : ℕ) :
    0 ≤ inefficiencyIndex X P L := by
  have hcond : InformationTheory.condEntropyRVReal (X L) (fun ω (k : Fin L) ↦ X k.val ω) P ≤
      InformationTheory.shannonEntropyRVReal (X L) P :=
    InformationTheory.condEntropyRVReal_le_shannonEntropyRVReal (hX L).aemeasurable
      (AEMeasurable.of_eval fun k : Fin L ↦ (hX k.val).aemeasurable)
  have hprob : IsProbabilityMeasure (P.map (X L)) :=
    ⟨by rw [Measure.map_apply (hX L) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hcard : InformationTheory.shannonEntropyRVReal (X L) P ≤ Real.log 2 := by
    rw [InformationTheory.shannonEntropyRVReal_def]
    simpa using InformationTheory.shannonEntropyReal_le_log_card (P.map (X L))
  linarith [inefficiencyIndex_eq_log_two_sub_condEntropy (P := P) hX L]

/-- Upper bound on the Brouty–Garcin inefficiency index: $I_*^{L+1} \le \log 2$. -/
theorem inefficiencyIndex_le_log_two {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → Bool} (hX : ∀ k, Measurable (X k)) {P : Measure Ω} [IsProbabilityMeasure P]
    (L : ℕ) :
    inefficiencyIndex X P L ≤ Real.log 2 := by
  have hnonneg :
      0 ≤ InformationTheory.condEntropyRVReal (X L) (fun ω (k : Fin L) ↦ X k.val ω) P :=
    InformationTheory.condEntropyRVReal_nonneg (X := Bool) (Y := Fin L → Bool)
      (X L) (fun ω (k : Fin L) ↦ X k.val ω) P
  linarith [inefficiencyIndex_eq_log_two_sub_condEntropy (P := P) hX L]

private lemma snd_singleton_eq_sum_bool {Y : Type*} [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ρ : Measure (Bool × Y)) (a : Y) :
    ρ.snd {a} = ∑ b : Bool, ρ {(b, a)} := by
  have hunion : ({(true, a)} : Set (Bool × Y)) ∪ {(false, a)} = Prod.snd ⁻¹' {a} := by
    ext ⟨b, a'⟩
    cases b <;> simp [eq_comm]
  rw [Measure.snd_apply (measurableSet_singleton a), ← hunion,
    measure_union (Set.disjoint_singleton.mpr (by simp)) (measurableSet_singleton _),
    Fintype.sum_bool]

private noncomputable def condBoolPMF {Y : Type*} [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ρ : Measure (Bool × Y)) [IsProbabilityMeasure ρ]
    (a : Y) (ha : ρ.snd {a} ≠ 0) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ρ {(b, a)} * (ρ.snd {a})⁻¹) (by
    rw [← Finset.sum_mul, ← snd_singleton_eq_sum_bool ρ a,
      ENNReal.mul_inv_cancel ha (measure_ne_top _ _)])

private lemma condBoolFiber_eq_pmfShannonEntropyReal {Y : Type*} [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ρ : Measure (Bool × Y)) [IsProbabilityMeasure ρ]
    (a : Y) (ha : ρ.snd {a} ≠ 0) :
    (∑ b : Bool, ρ.real {(b, a)} * Real.log (ρ.snd.real {a} / ρ.real {(b, a)})) =
      ρ.snd.real {a} * InformationTheory.pmfShannonEntropyReal (condBoolPMF ρ a ha) := by
  rw [InformationTheory.pmfShannonEntropyReal_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hq : (condBoolPMF ρ a ha b).toReal = ρ.real {(b, a)} / ρ.snd.real {a} := by
    rw [condBoolPMF, PMF.ofFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
      Measure.real, Measure.real, div_eq_mul_inv]
  rw [hq]
  have ha_pos : 0 < ρ.snd.real {a} := ENNReal.toReal_pos ha (measure_ne_top _ _)
  by_cases hb : ρ.real {(b, a)} = 0
  · simp [hb]
  · rw [Real.negMulLog, Real.log_div ha_pos.ne' hb, Real.log_div hb ha_pos.ne']
    have ha_ne : ρ.snd.real {a} ≠ 0 := ha_pos.ne'
    field_simp
    ring

/-- Characterization of weak-form market efficiency: $I_*^{L+1} = 0$ if and only if for every
reachable history $\mathbf{a} \in \{\mathrm{false}, \mathrm{true}\}^L$, the next sign $X_L$
is conditionally a fair $\mathrm{Bernoulli}(1/2)$ trial. -/
theorem inefficiencyIndex_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → Bool} (hX : ∀ k, Measurable (X k)) {P : Measure Ω} [IsProbabilityMeasure P]
    (L : ℕ) :
    inefficiencyIndex X P L = 0 ↔
      ∀ a : Fin L → Bool,
        P.map (fun ω (k : Fin L) ↦ X k.val ω) {a} ≠ 0 →
          ∀ b : Bool,
            P.map (fun ω ↦ (X L ω, fun k : Fin L ↦ X k.val ω)) {(b, a)} =
              (2 : ℝ≥0∞)⁻¹ * P.map (fun ω (k : Fin L) ↦ X k.val ω) {a} := by
  let U : Ω → Bool := X L
  let V : Ω → (Fin L → Bool) := fun ω (k : Fin L) ↦ X k.val ω
  have hU : Measurable U := hX L
  have hV : Measurable V := Measurable.of_eval fun k ↦ hX k.val
  let ρ : Measure (Bool × (Fin L → Bool)) := P.map (fun ω ↦ (U ω, V ω))
  have hρ_prob : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply (hU.prodMk hV) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hρ_snd : ρ.snd = P.map V :=
    Measure.snd_map_prodMk₀ hU.aemeasurable hV.aemeasurable
  have htarget :
      (∀ a : Fin L → Bool,
        P.map (fun ω (k : Fin L) ↦ X k.val ω) {a} ≠ 0 →
          ∀ b : Bool,
            P.map (fun ω ↦ (X L ω, fun k : Fin L ↦ X k.val ω)) {(b, a)} =
              (2 : ℝ≥0∞)⁻¹ * P.map (fun ω (k : Fin L) ↦ X k.val ω) {a}) ↔
      ∀ a : Fin L → Bool, ρ.snd {a} ≠ 0 → ∀ b : Bool, ρ {(b, a)} = (2 : ℝ≥0∞)⁻¹ * ρ.snd {a} := by
    simp only [hρ_snd, ρ, U, V]
  let term : (Fin L → Bool) → ℝ := fun a ↦
    ∑ b : Bool, ρ.real {(b, a)} * Real.log (ρ.snd.real {a} / ρ.real {(b, a)})
  have hterm_le : ∀ a : Fin L → Bool, term a ≤ ρ.snd.real {a} * Real.log 2 := fun a ↦ by
    by_cases ha : ρ.snd {a} = 0
    · have ha_real : ρ.snd.real {a} = 0 := by simp [Measure.real, ha]
      have hb_real : ∀ b : Bool, ρ.real {(b, a)} = 0 := fun b ↦ by
        have hle : ρ {(b, a)} ≤ ρ.snd {a} := by
          rw [Measure.snd_apply (measurableSet_singleton a)]
          exact measure_mono fun z hz ↦ by simp at hz; simp [hz]
        rw [Measure.real, nonpos_iff_eq_zero.mp (hle.trans_eq ha), ENNReal.toReal_zero]
      simp [term, ha_real, hb_real]
    · rw [show term a = ρ.snd.real {a} *
            InformationTheory.pmfShannonEntropyReal (condBoolPMF ρ a ha) from
          condBoolFiber_eq_pmfShannonEntropyReal ρ a ha]
      refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      simpa using InformationTheory.pmfShannonEntropyReal_le_log_card (condBoolPMF ρ a ha)
  have hsum_snd : ∑ a : Fin L → Bool, ρ.snd.real {a} = 1 := by
    have h1 : (∑ a : Fin L → Bool, ρ.snd {a}) = 1 := by
      rw [sum_measure_singleton]
      simp
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_sum fun a _ ↦ measure_ne_top ρ.snd {a}, ENNReal.toReal_one] at h2
  have hsum_rhs : (∑ a : Fin L → Bool, ρ.snd.real {a} * Real.log 2) = Real.log 2 := by
    rw [← Finset.sum_mul, hsum_snd, one_mul]
  rw [inefficiencyIndex_eq_log_two_sub_condEntropy hX L, sub_eq_zero, eq_comm,
    InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyReal_def, htarget]
  change (∑ a : Fin L → Bool, term a) = Real.log 2 ↔ _
  rw [← hsum_rhs, Finset.sum_eq_sum_iff_of_le fun a _ ↦ hterm_le a]
  simp only [Finset.mem_univ, forall_true_left]
  refine forall_congr' fun a ↦ ?_
  by_cases ha : ρ.snd {a} = 0
  · have ha_real : ρ.snd.real {a} = 0 := by simp [Measure.real, ha]
    have hb0 : ∀ b : Bool, ρ.real {(b, a)} = 0 := fun b ↦ by
      have hle : ρ {(b, a)} ≤ ρ.snd {a} := by
        rw [Measure.snd_apply (measurableSet_singleton a)]
        exact measure_mono fun z hz ↦ by simp at hz; simp [hz]
      rw [Measure.real, nonpos_iff_eq_zero.mp (hle.trans_eq ha), ENNReal.toReal_zero]
    have h0 : term a = ρ.snd.real {a} * Real.log 2 := by
      simp [term, ha_real, hb0]
    simp [ha, h0]
  · have ha_pos : 0 < ρ.snd.real {a} := ENNReal.toReal_pos ha (measure_ne_top _ _)
    rw [show term a = ρ.snd.real {a} *
          InformationTheory.pmfShannonEntropyReal (condBoolPMF ρ a ha) from
        condBoolFiber_eq_pmfShannonEntropyReal ρ a ha,
      mul_right_inj' ha_pos.ne',
      show Real.log 2 = Real.log (Fintype.card Bool) by simp,
      InformationTheory.pmfShannonEntropyReal_eq_log_card_iff, PMF.ext_iff]
    simp only [ha, ne_eq, not_false_eq_true, forall_true_left]
    refine forall_congr' fun b ↦ ?_
    rw [condBoolPMF, PMF.ofFintype_apply, PMF.uniformFintype_apply, Fintype.card_bool,
      Nat.cast_ofNat]
    constructor
    · intro h
      calc
        ρ {(b, a)} = ρ {(b, a)} * ((ρ.snd {a})⁻¹ * ρ.snd {a}) := by
          rw [ENNReal.inv_mul_cancel ha (measure_ne_top _ _), mul_one]
        _ = (ρ {(b, a)} * (ρ.snd {a})⁻¹) * ρ.snd {a} := by ring
        _ = (2 : ℝ≥0∞)⁻¹ * ρ.snd {a} := by rw [h]
    · intro h
      rw [h, mul_assoc, ENNReal.mul_inv_cancel ha (measure_ne_top _ _), mul_one]

/-- For an independent and identically distributed fair binary sequence ($p = 1/2$), the
Brouty–Garcin inefficiency index vanishes at every horizon $L$. -/
theorem inefficiencyIndex_eq_zero_of_iIndep_fair {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → Bool} (hX : ∀ k, Measurable (X k)) {P : Measure Ω} [IsProbabilityMeasure P]
    (hind : iIndepFun X P) (hident : ∀ i j, IdentDistrib (X i) (X j) P P)
    (htrue : P (X 0 ⁻¹' {true}) = 2⁻¹) (hfalse : P (X 0 ⁻¹' {false}) = 2⁻¹) (L : ℕ) :
    inefficiencyIndex X P L = 0 := by
  have hb0 : ∀ b : Bool, P (X 0 ⁻¹' {b}) = 2⁻¹ := fun b ↦ by
    cases b
    · exact hfalse
    · exact htrue
  have hprod : ∀ (m : ℕ) (c : Fin m → Bool),
      P.map (fun ω (k : Fin m) ↦ X k.val ω) {c} = (2 : ℝ≥0∞)⁻¹ ^ m := by
    intro m c
    have hmeas_c : Measurable (fun ω (k : Fin m) ↦ X k.val ω) :=
      Measurable.of_eval fun k ↦ hX k.val
    have hpre : (fun ω (k : Fin m) ↦ X k.val ω) ⁻¹' ({c} : Set (Fin m → Bool)) =
        ⋂ k : Fin m, X k.val ⁻¹' {c k} := by
      ext ω
      simp [funext_iff]
    have hind_m : iIndepFun (fun k : Fin m ↦ X k.val) P :=
      hind.precomp Fin.val_injective
    rw [Measure.map_apply hmeas_c (measurableSet_singleton c), hpre,
      hind_m.meas_iInter fun k ↦ ⟨{c k}, measurableSet_singleton (c k), rfl⟩]
    calc
      (∏ k : Fin m, P (X k.val ⁻¹' {c k})) = ∏ k : Fin m, P (X 0 ⁻¹' {c k}) :=
        Finset.prod_congr rfl fun k _ ↦
          (hident k.val 0).measure_mem_eq (measurableSet_singleton (c k))
      _ = ∏ _k : Fin m, (2 : ℝ≥0∞)⁻¹ :=
        Finset.prod_congr rfl fun k _ ↦ hb0 (c k)
      _ = (2 : ℝ≥0∞)⁻¹ ^ m := by simp
  refine (inefficiencyIndex_eq_zero_iff hX L).mpr fun a _ b ↦ ?_
  have hmeas_pair : Measurable (fun ω ↦ (X L ω, fun k : Fin L ↦ X k.val ω)) :=
    (hX L).prodMk (Measurable.of_eval fun k ↦ hX k.val)
  have hmeas_snoc : Measurable (fun ω (k : Fin (L + 1)) ↦ X k.val ω) :=
    Measurable.of_eval fun k ↦ hX k.val
  have hpre_eq : (fun ω ↦ (X L ω, fun k : Fin L ↦ X k.val ω)) ⁻¹'
      ({(b, a)} : Set (Bool × (Fin L → Bool))) =
      (fun ω (k : Fin (L + 1)) ↦ X k.val ω) ⁻¹' ({Fin.snoc a b} : Set (Fin (L + 1) → Bool)) := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq, funext_iff]
    constructor
    · rintro ⟨hL, ha⟩ k
      refine Fin.lastCases ?_ ?_ k
      · simpa using hL
      · intro j
        simpa using ha j
    · intro hall
      refine ⟨?_, fun j ↦ ?_⟩
      · simpa using hall (Fin.last L)
      · simpa using hall j.castSucc
  rw [Measure.map_apply hmeas_pair (measurableSet_singleton (b, a)), hpre_eq,
    ← Measure.map_apply hmeas_snoc (measurableSet_singleton (Fin.snoc a b)),
    hprod (L + 1) (Fin.snoc a b), hprod L a, pow_succ']

/-- If a real-valued return sequence $\{\ell_t : t \in \mathbb{N}_0\}$ is i.i.d. with balanced
positive and non-positive probabilities $\mathbb{P}(\ell_0 > 0) = \mathbb{P}(\ell_0 \le 0) = 1/2$
(such as centered Gaussian imputations or shuffled surrogates), its binary sign process has
zero inefficiency index $I_*^{L+1} = 0$ at every horizon $L$. -/
theorem inefficiencyIndex_signProcess_eq_zero_of_iIndep_symmetric {Ω : Type*} [MeasurableSpace Ω]
    {ℓ : ℕ → Ω → ℝ} (hℓ : ∀ k, Measurable (ℓ k)) {P : Measure Ω} [IsProbabilityMeasure P]
    (hind : iIndepFun ℓ P) (hident : ∀ i j, IdentDistrib (ℓ i) (ℓ j) P P)
    (hpos : P {ω | 0 < ℓ 0 ω} = 2⁻¹) (hnonpos : P {ω | ℓ 0 ω ≤ 0} = 2⁻¹) (L : ℕ) :
    inefficiencyIndex (signProcess ℓ) P L = 0 := by
  have hind_sign : iIndepFun (signProcess ℓ) P :=
    hind.comp (fun _ ↦ returnSign) fun _ ↦ measurable_returnSign
  have hident_sign : ∀ i j, IdentDistrib (signProcess ℓ i) (signProcess ℓ j) P P :=
    fun i j ↦ (hident i j).comp measurable_returnSign
  have htrue : P (signProcess ℓ 0 ⁻¹' {true}) = 2⁻¹ := by
    have hpre : signProcess ℓ 0 ⁻¹' ({true} : Set Bool) = {ω | 0 < ℓ 0 ω} := by
      ext ω; simp [signProcess_apply]
    rwa [hpre]
  have hfalse : P (signProcess ℓ 0 ⁻¹' {false}) = 2⁻¹ := by
    have hpre : signProcess ℓ 0 ⁻¹' ({false} : Set Bool) = {ω | ℓ 0 ω ≤ 0} := by
      ext ω; simp [signProcess_apply]
    rwa [hpre]
  exact inefficiencyIndex_eq_zero_of_iIndep_fair (measurable_signProcess hℓ)
    hind_sign hident_sign htrue hfalse L

end InefficiencyIndex

section ReversibilityVsEfficiency

private def revProcess (t : ℕ) (ω : Fin 8) : Bool :=
  match ω.val with
  | 0 | 1 | 2 => true
  | 3 | 4 | 5 => false
  | 6 => decide (Even t)
  | _ => decide (Odd t)

private noncomputable def revMeasure : Measure (Fin 8) :=
  (PMF.uniformFintype (Fin 8)).toMeasure

private instance instIsProbabilityMeasureRevMeasure : IsProbabilityMeasure revMeasure :=
  PMF.toMeasure.isProbabilityMeasure _

private lemma revMeasure_apply_sum (S : Set (Fin 8)) :
    revMeasure S = ∑ ω : Fin 8, S.indicator (fun _ ↦ (8 : ℝ≥0∞)⁻¹) ω := by
  classical
  have hS : S = ((Finset.univ.filter (· ∈ S) : Finset (Fin 8)) : Set (Fin 8)) := by
    ext x; simp
  conv_lhs => rw [hS]
  rw [revMeasure, PMF.toMeasure_apply_finset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ S <;> simp [hx, PMF.uniformFintype_apply, Fintype.card_fin]

private lemma revMeasure_filter (p : Fin 8 → Bool) :
    revMeasure {ω : Fin 8 | p ω = true} =
      ((Finset.univ.filter fun ω : Fin 8 ↦ p ω = true).card : ℝ≥0∞) * (8 : ℝ≥0∞)⁻¹ := by
  have hS : ({ω : Fin 8 | p ω = true} : Set (Fin 8)) =
      ((Finset.univ.filter fun ω : Fin 8 ↦ p ω = true : Finset (Fin 8)) : Set (Fin 8)) := by
    ext x; simp
  rw [hS, revMeasure, PMF.toMeasure_apply_finset, Finset.sum_congr rfl fun x _ ↦
    by rw [PMF.uniformFintype_apply, Fintype.card_fin]]
  simp [Finset.sum_const, nsmul_eq_mul]

private lemma revProcess_six (s : ℕ) : revProcess s 6 = decide (Even s) := rfl

private lemma revProcess_seven (s : ℕ) : revProcess s 7 = decide (Odd s) := rfl

private lemma decide_even_rev (t n : ℕ) (k : Fin (n + 1)) (hn : Even n) :
    decide (Even (t + k.rev.val)) = decide (Even (t + k.val)) := by
  rw [decide_eq_decide, Fin.val_rev, Nat.even_iff, Nat.even_iff]
  obtain ⟨m, hm⟩ := hn
  omega

private lemma decide_odd_rev (t n : ℕ) (k : Fin (n + 1)) (hn : Even n) :
    decide (Odd (t + k.rev.val)) = decide (Odd (t + k.val)) := by
  rw [decide_eq_decide, Fin.val_rev, Nat.odd_iff, Nat.odd_iff]
  obtain ⟨m, hm⟩ := hn
  omega

private lemma decide_even_rev_of_not_even (t n : ℕ) (k : Fin (n + 1)) (hn : ¬ Even n) :
    decide (Even (t + k.rev.val)) = decide (Odd (t + k.val)) := by
  rw [decide_eq_decide, Fin.val_rev, Nat.even_iff, Nat.odd_iff]
  rw [Nat.even_iff] at hn
  omega

private lemma decide_odd_rev_of_not_even (t n : ℕ) (k : Fin (n + 1)) (hn : ¬ Even n) :
    decide (Odd (t + k.rev.val)) = decide (Even (t + k.val)) := by
  rw [decide_eq_decide, Fin.val_rev, Nat.odd_iff, Nat.even_iff]
  rw [Nat.even_iff] at hn
  omega

private lemma revProcess_isReversible : IsReversibleProcess revProcess revMeasure := by
  intro t n a
  rw [revMeasure_apply_sum, revMeasure_apply_sum]
  classical
  have hconst_true :
      (∀ k : Fin (n + 1), revProcess (t + k.val) 0 = a k) ↔
        ∀ k : Fin (n + 1), revProcess (t + k.val) 0 = revTraj a k := by
    simp only [revProcess, revTraj_apply]
    exact ⟨fun h k ↦ h k.rev, fun h k ↦ by simpa using h k.rev⟩
  have hconst_false :
      (∀ k : Fin (n + 1), revProcess (t + k.val) 3 = a k) ↔
        ∀ k : Fin (n + 1), revProcess (t + k.val) 3 = revTraj a k := by
    simp only [revProcess, revTraj_apply]
    exact ⟨fun h k ↦ h k.rev, fun h k ↦ by simpa using h k.rev⟩
  have hsum8 : ∀ b : Fin (n + 1) → Bool,
      (∑ x : Fin 8, ({ω | traj revProcess t n ω = b} : Set (Fin 8)).indicator
        (fun _ ↦ (8 : ℝ≥0∞)⁻¹) x) =
      3 * (if ∀ k : Fin (n + 1), revProcess (t + k.val) 0 = b k then (8 : ℝ≥0∞)⁻¹ else 0) +
      3 * (if ∀ k : Fin (n + 1), revProcess (t + k.val) 3 = b k then (8 : ℝ≥0∞)⁻¹ else 0) +
      ((if ∀ k : Fin (n + 1), revProcess (t + k.val) 6 = b k then (8 : ℝ≥0∞)⁻¹ else 0) +
       (if ∀ k : Fin (n + 1), revProcess (t + k.val) 7 = b k then (8 : ℝ≥0∞)⁻¹ else 0)) := by
    intro b
    simp only [Set.indicator_apply, mem_ofPred_eq, funext_iff, traj_apply]
    rw [Fin.sum_univ_eight]
    have e1 : (∀ k : Fin (n + 1), revProcess (t + k.val) 1 = b k) ↔
        ∀ k : Fin (n + 1), revProcess (t + k.val) 0 = b k := by simp [revProcess]
    have e2 : (∀ k : Fin (n + 1), revProcess (t + k.val) 2 = b k) ↔
        ∀ k : Fin (n + 1), revProcess (t + k.val) 0 = b k := by simp [revProcess]
    have e4 : (∀ k : Fin (n + 1), revProcess (t + k.val) 4 = b k) ↔
        ∀ k : Fin (n + 1), revProcess (t + k.val) 3 = b k := by simp [revProcess]
    have e5 : (∀ k : Fin (n + 1), revProcess (t + k.val) 5 = b k) ↔
        ∀ k : Fin (n + 1), revProcess (t + k.val) 3 = b k := by simp [revProcess]
    simp only [e1, e2, e4, e5]
    ring
  rw [hsum8 a, hsum8 (revTraj a), if_congr hconst_true rfl rfl, if_congr hconst_false rfl rfl]
  congr 1
  by_cases hn : Even n
  · have h6 : (∀ k : Fin (n + 1), revProcess (t + k.val) 6 = revTraj a k) ↔
        ∀ k : Fin (n + 1), revProcess (t + k.val) 6 = a k := by
      simp only [revProcess_six, revTraj_apply]
      refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
      · have hk := h k.rev
        rw [Fin.rev_rev, decide_even_rev t n k hn] at hk
        exact hk
      · rw [← decide_even_rev t n k hn]
        exact h k.rev
    have h7 : (∀ k : Fin (n + 1), revProcess (t + k.val) 7 = revTraj a k) ↔
        ∀ k : Fin (n + 1), revProcess (t + k.val) 7 = a k := by
      simp only [revProcess_seven, revTraj_apply]
      refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
      · have hk := h k.rev
        rw [Fin.rev_rev, decide_odd_rev t n k hn] at hk
        exact hk
      · rw [← decide_odd_rev t n k hn]
        exact h k.rev
    rw [if_congr h6 rfl rfl, if_congr h7 rfl rfl]
  · have h67 : (∀ k : Fin (n + 1), revProcess (t + k.val) 6 = revTraj a k) ↔
        ∀ k : Fin (n + 1), revProcess (t + k.val) 7 = a k := by
      simp only [revProcess_six, revProcess_seven, revTraj_apply]
      refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
      · have hk := h k.rev
        rw [Fin.rev_rev, decide_even_rev_of_not_even t n k hn] at hk
        exact hk
      · rw [← decide_odd_rev_of_not_even t n k hn]
        exact h k.rev
    have h76 : (∀ k : Fin (n + 1), revProcess (t + k.val) 7 = revTraj a k) ↔
        ∀ k : Fin (n + 1), revProcess (t + k.val) 6 = a k := by
      simp only [revProcess_six, revProcess_seven, revTraj_apply]
      refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
      · have hk := h k.rev
        rw [Fin.rev_rev, decide_odd_rev_of_not_even t n k hn] at hk
        exact hk
      · rw [← decide_even_rev_of_not_even t n k hn]
        exact h k.rev
    rw [if_congr h67 rfl rfl, if_congr h76 rfl rfl, add_comm]

private lemma revProcess_inefficiencyIndex_one :
    inefficiencyIndex revProcess revMeasure 1 = Real.log 2 - Real.binEntropy (1 / 4) := by
  let U : Fin 8 → Bool := revProcess 1
  let V : Fin 8 → (Fin 1 → Bool) := fun ω (k : Fin 1) ↦ revProcess k.val ω
  let ρ : Measure (Bool × (Fin 1 → Bool)) := revMeasure.map (fun ω ↦ (U ω, V ω))
  have hreal_tt : ρ.real {(true, fun _ : Fin 1 ↦ true)} = 3 / 8 := by
    rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      show (fun ω : Fin 8 ↦ (U ω, V ω)) ⁻¹' ({(true, fun _ : Fin 1 ↦ true)} :
        Set (Bool × (Fin 1 → Bool))) = {ω : Fin 8 | (U ω && V ω 0) = true} by
        ext ω; simp [funext_iff, Fin.forall_fin_one],
      revMeasure_filter]
    have hcard : (Finset.univ.filter fun ω : Fin 8 ↦ (U ω && V ω 0) = true).card = 3 := by decide
    rw [hcard]
    norm_num
  have hreal_ft : ρ.real {(false, fun _ : Fin 1 ↦ true)} = 1 / 8 := by
    rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      show (fun ω : Fin 8 ↦ (U ω, V ω)) ⁻¹' ({(false, fun _ : Fin 1 ↦ true)} :
        Set (Bool × (Fin 1 → Bool))) = {ω : Fin 8 | (!(U ω) && V ω 0) = true} by
        ext ω; simp [funext_iff, Fin.forall_fin_one],
      revMeasure_filter]
    have hcard : (Finset.univ.filter fun ω : Fin 8 ↦ (!(U ω) && V ω 0) = true).card = 1 := by
      decide
    rw [hcard]
    norm_num
  have hreal_tf : ρ.real {(true, fun _ : Fin 1 ↦ false)} = 1 / 8 := by
    rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      show (fun ω : Fin 8 ↦ (U ω, V ω)) ⁻¹' ({(true, fun _ : Fin 1 ↦ false)} :
        Set (Bool × (Fin 1 → Bool))) = {ω : Fin 8 | (U ω && !(V ω 0)) = true} by
        ext ω; simp [funext_iff, Fin.forall_fin_one],
      revMeasure_filter]
    have hcard : (Finset.univ.filter fun ω : Fin 8 ↦ (U ω && !(V ω 0)) = true).card = 1 := by
      decide
    rw [hcard]
    norm_num
  have hreal_ff : ρ.real {(false, fun _ : Fin 1 ↦ false)} = 3 / 8 := by
    rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      show (fun ω : Fin 8 ↦ (U ω, V ω)) ⁻¹' ({(false, fun _ : Fin 1 ↦ false)} :
        Set (Bool × (Fin 1 → Bool))) = {ω : Fin 8 | (!(U ω) && !(V ω 0)) = true} by
        ext ω; simp [funext_iff, Fin.forall_fin_one],
      revMeasure_filter]
    have hcard : (Finset.univ.filter fun ω : Fin 8 ↦ (!(U ω) && !(V ω 0)) = true).card = 3 := by
      decide
    rw [hcard]
    norm_num
  have hsnd_real : ∀ c : Bool, ρ.snd.real {fun _ : Fin 1 ↦ c} = 1 / 2 := fun c ↦ by
    rw [Measure.real, snd_singleton_eq_sum_bool, Fintype.sum_bool,
      ENNReal.toReal_add (measure_ne_top ρ _) (measure_ne_top ρ _)]
    cases c
    · change ρ.real {(true, fun _ : Fin 1 ↦ false)} +
        ρ.real {(false, fun _ : Fin 1 ↦ false)} = 1 / 2
      rw [hreal_tf, hreal_ff]
      norm_num
    · change ρ.real {(true, fun _ : Fin 1 ↦ true)} +
        ρ.real {(false, fun _ : Fin 1 ↦ true)} = 1 / 2
      rw [hreal_tt, hreal_ft]
      norm_num
  have hcond : InformationTheory.condEntropyRVReal U V revMeasure = Real.binEntropy (1 / 4) := by
    rw [InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyReal_def]
    let eBool : Bool ≃ (Fin 1 → Bool) :=
      { toFun := fun c _ ↦ c
        invFun := fun a ↦ a 0
        left_inv := fun _ ↦ rfl
        right_inv := fun a ↦ by ext i; rw [Fin.eq_zero i] }
    rw [← eBool.sum_comp, Fintype.sum_bool]
    dsimp only [eBool, Equiv.coe_fn_mk]
    rw [Fintype.sum_bool, Fintype.sum_bool, hreal_tt, hreal_ft, hreal_tf, hreal_ff,
      hsnd_real true, hsnd_real false, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      Real.negMulLog, Real.negMulLog]
    rw [show ((1 / 2 : ℝ) / (1 / 8 : ℝ)) = (1 / 4 : ℝ)⁻¹ by norm_num,
      show ((1 / 2 : ℝ) / (3 / 8 : ℝ)) = (1 - 1 / 4 : ℝ)⁻¹ by norm_num,
      Real.log_inv, Real.log_inv]
    ring
  rw [inefficiencyIndex_eq_log_two_sub_condEntropy (fun _ ↦ Measurable.of_discrete) 1]
  exact congrArg (Real.log 2 - ·) hcond

/-- There exists a stationary time-reversible binary stochastic process
$\{X_t : t \in \mathbb{N}_0\}$ with $\mathbb{P}(X_0 = X_1) = 3/4$ and
$\mathbb{P}(X_0 \ne X_1) = 1/4$ that is time-reversible yet strictly market-inefficient at
horizon $L = 1$, satisfying $I_*^2 = \log 2 - h_{\mathrm{bin}}(1/4) > 0$. -/
theorem exists_reversible_inefficient :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → Bool),
      IsProbabilityMeasure P ∧ (∀ t, Measurable (X t)) ∧
        IsReversibleProcess X P ∧
        inefficiencyIndex X P 1 = Real.log 2 - Real.binEntropy (1 / 4) ∧
        0 < inefficiencyIndex X P 1 := by
  refine ⟨Fin 8, inferInstance, revMeasure, revProcess,
    instIsProbabilityMeasureRevMeasure, fun _ ↦ Measurable.of_discrete,
    revProcess_isReversible, revProcess_inefficiencyIndex_one, ?_⟩
  rw [revProcess_inefficiencyIndex_one]
  exact sub_pos.mpr (Real.binEntropy_lt_log_two.mpr (by norm_num))

end ReversibilityVsEfficiency

end Papers.arxiv_2307_08612
