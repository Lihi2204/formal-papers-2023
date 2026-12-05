module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshu Shekhar, Aaditya Ramdas, "On the
   near-optimality of betting confidence sets for bounded means", arXiv:2310.01547,
   https://arxiv.org/abs/2310.01547. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.ConfidenceSequence
public import PaperLib.Statistics.Sequential.InformationBound
public import PaperLib.Statistics.Sequential.WaldIdentity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2310_01547.InfoProjectionLocal
public import Papers.arxiv_2310_01547.MixtureStrategy
public import Papers.arxiv_2310_01547.NonasympCILower

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Process.StoppedValue

/-!
# Non-Asymptotic Confidence Sequence Width Bounds (arXiv:2310.01547, §5, §6.2, App. D, App. E.2)

Formalizes the non-asymptotic confidence sequence width definitions and lower bounds from Shekhar
and Ramdas (2023) (the betting CS effective-width upper bound `prop:betting-cs-width` lives in
`Papers.arxiv_2310_01547.NonasympCSUpper`):
- Effective width via expected width-hitting stopping times, determinism reduction for
  antitone widths, and the concrete Hoeffding CI effective width
  (`def:effective-width`, `newMain.tex:425–449`).
- Univariate CS effective-width lower bound (`lemma:lower-bound-2-1`, `lemma:lower-bound-2-2`,
  `prop:lower-bound-2`, `newMain.tex:452–460, 1348–1455`), stated both at the sharp rate
  `binaryKLDiv (1 - α) α / n` for all `α ∈ (0, 1 / 2)` and at `lowerBoundRate n α` whenever
  `0 < lowerBoundRate n α`, plus a `Measure.infinitePi` specialization.
- Multivariate effective width and CS lower bound on `EuclideanSpace ℝ (Fin d)`
  (`prop:multivariate-lower-bound-2`, `newMain.tex:551–570, 1623–1655`).

## Source correspondence

* `def:effective-width` (`newMain.tex:425–449`): `stoppingTimeWidth`, `effectiveWidth`,
  `effectiveWidth_eq_of_antitone`, `effectiveWidth_hoeffdingCI`.
* `lemma:lower-bound-2-1`, `lemma:lower-bound-2-2` (`newMain.tex:1355–1455`):
  `seqTestStoppingTime`, `seqTestRejectEvent`, `lemma_lower_bound_2_1`,
  `lemma_lower_bound_2_2_binaryKL`, `lemma_lower_bound_2_2`.
* `prop:lower-bound-2` (`newMain.tex:452–460, 1348–1409`): `prop_lower_bound_2_binaryKL`,
  `prop_lower_bound_2`, `prop_lower_bound_2_infinitePi`.
* `prop:multivariate-lower-bound-2` (`newMain.tex:551–570, 1623–1655`):
  `stoppingTimeWidthMulti`, `effectiveWidthMulti`, `seqTestStoppingTimeMulti`,
  `prop_multivariate_lower_bound_2_binaryKL`, `prop_multivariate_lower_bound_2`,
  `prop_multivariate_lower_bound_2_infinitePi`.

## Formalization notes

* `prop:lower-bound-2` (`newMain.tex:456`): writes `klInf(P, ·, 𝒫₀)^{-1}(a(n, α) - μ)` with
  `- μ` inside the parentheses; formalized with `- μ` outside as
  `klInfPlusInv P 𝒫₀ (a n α) - μ`.
* `lemma:lower-bound-2-2` and App. D/E.2 (`newMain.tex:1375, 1401, 1646, 1653`): mixes factor
  `2` (radius vs width) in `μ_Q > μ_P + 2 w_e` and `2 w₀`, and writes `klInf^-` for `klInfMulti`
  in `newMain.tex:1653`; formalized consistently with diameter/width separation `w₀`.
-/

public section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Set Finset

namespace Papers.arxiv_2310_01547

/-! ### 1. Effective Width via Width-Hitting Stopping Times -/

section EffectiveWidth

/-- Stopping time `T_w(ω) = inf { n ≥ 1 : |C n ω| ≤ w }`, guarding boundedness so unbounded sets
such as `Set.univ` (for which `ciWidth Set.univ = 0`) never trigger prematurely. -/
noncomputable def stoppingTimeWidth {Ω : Type*} (C : ℕ → Ω → Set ℝ) (w : ℝ) (ω : Ω) :
    WithTop ℕ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n)
    (_ : BddBelow (C n ω) ∧ BddAbove (C n ω) ∧ ciWidth (C n ω) ≤ w), (n : WithTop ℕ)

lemma stoppingTimeWidth_def {Ω : Type*} (C : ℕ → Ω → Set ℝ) (w : ℝ) (ω : Ω) :
    stoppingTimeWidth C w ω =
      ⨅ (n : ℕ) (_ : 1 ≤ n)
        (_ : BddBelow (C n ω) ∧ BddAbove (C n ω) ∧ ciWidth (C n ω) ≤ w),
        (n : WithTop ℕ) := by
  rfl

lemma one_le_stoppingTimeWidth {Ω : Type*} (C : ℕ → Ω → Set ℝ) (w : ℝ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ stoppingTimeWidth C w ω := by
  rw [stoppingTimeWidth_def]
  refine le_iInf fun n ↦ le_iInf fun hn ↦ le_iInf fun _ ↦ ?_
  exact_mod_cast hn

lemma stoppingTimeWidth_le {Ω : Type*} {C : ℕ → Ω → Set ℝ} {w : ℝ} {ω : Ω} {n : ℕ}
    (hn : 1 ≤ n) (hlo : BddBelow (C n ω)) (hhi : BddAbove (C n ω))
    (hw : ciWidth (C n ω) ≤ w) :
    stoppingTimeWidth C w ω ≤ (n : WithTop ℕ) := by
  rw [stoppingTimeWidth_def]
  exact iInf_le_of_le n (iInf_le_of_le hn (iInf_le_of_le ⟨hlo, hhi, hw⟩ le_rfl))

lemma stoppingTimeWidth_le_iff {Ω : Type*} {C : ℕ → Ω → Set ℝ} {w : ℝ} {ω : Ω} {k : ℕ} :
    stoppingTimeWidth C w ω ≤ (k : WithTop ℕ) ↔
      ∃ n ≤ k, 1 ≤ n ∧ BddBelow (C n ω) ∧ BddAbove (C n ω) ∧ ciWidth (C n ω) ≤ w := by
  refine ⟨fun hle ↦ ?_, fun ⟨n, hnk, hn1, hlo, hhi, hw⟩ ↦
    (stoppingTimeWidth_le hn1 hlo hhi hw).trans (Nat.cast_le.mpr hnk)⟩
  by_contra hnot
  push Not at hnot
  have hk1 : ((k + 1 : ℕ) : WithTop ℕ) ≤ stoppingTimeWidth C w ω := by
    rw [stoppingTimeWidth_def]
    refine le_iInf fun n ↦ le_iInf fun hn1 ↦ le_iInf fun hcond ↦ ?_
    have hn_gt : k + 1 ≤ n := by
      by_contra hlt
      exact (hnot n (by omega) hn1 hcond.1 hcond.2.1).not_ge hcond.2.2
    exact_mod_cast hn_gt
  have hcontr : k + 1 ≤ k := by exact_mod_cast hk1.trans hle
  omega

lemma stoppingTimeWidth_antitone_width {Ω : Type*} (C : ℕ → Ω → Set ℝ) (ω : Ω) :
    Antitone (fun w ↦ stoppingTimeWidth C w ω) := by
  intro w₁ w₂ hw
  dsimp only
  rw [stoppingTimeWidth_def]
  refine le_iInf fun n ↦ le_iInf fun hn ↦ le_iInf fun hcond ↦ ?_
  exact stoppingTimeWidth_le hn hcond.1 hcond.2.1 (hcond.2.2.trans hw)

lemma stoppingTimeWidth_mono_set {Ω : Type*} {C₁ C₂ : ℕ → Ω → Set ℝ} (w : ℝ) (ω : Ω)
    (hSub : ∀ n ≥ 1, C₁ n ω ⊆ C₂ n ω)
    (hBdd : ∀ n ≥ 1, BddBelow (C₂ n ω) ∧ BddAbove (C₂ n ω)) :
    stoppingTimeWidth C₁ w ω ≤ stoppingTimeWidth C₂ w ω := by
  rw [stoppingTimeWidth_def]
  refine le_iInf fun n ↦ le_iInf fun hn ↦ le_iInf fun hcond ↦ ?_
  have hb := hBdd n hn
  have hs := hSub n hn
  exact stoppingTimeWidth_le hn (hb.1.mono hs) (hb.2.mono hs)
    ((ciWidth_mono_of_bdd hs hb.1 hb.2).trans hcond.2.2)

/-- `stoppingTimeWidth C w` is an `ℱ`-stopping time whenever the bounded-width sublevel events
are `ℱ n`-measurable at each horizon `n`. -/
theorem isStoppingTime_stoppingTimeWidth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {C : ℕ → Ω → Set ℝ} {w : ℝ}
    (hC_meas : ∀ n, MeasurableSet[ℱ n]
      {ω | BddBelow (C n ω) ∧ BddAbove (C n ω) ∧ ciWidth (C n ω) ≤ w}) :
    IsStoppingTime ℱ (stoppingTimeWidth C w) := by
  intro k
  have heq : {ω | stoppingTimeWidth C w ω ≤ (k : WithTop ℕ)} =
      ⋃ n ∈ Set.Icc 1 k,
        {ω | BddBelow (C n ω) ∧ BddAbove (C n ω) ∧ ciWidth (C n ω) ≤ w} := by
    ext ω
    simp only [Set.mem_ofPred_eq, stoppingTimeWidth_le_iff, Set.mem_iUnion, Set.mem_Icc,
      exists_prop]
    exact ⟨fun ⟨n, hnk, hn1, hcond⟩ ↦ ⟨n, ⟨hn1, hnk⟩, hcond⟩,
      fun ⟨n, ⟨hn1, hnk⟩, hcond⟩ ↦ ⟨n, hnk, hn1, hcond⟩⟩
  have hmeas : MeasurableSet[ℱ k] (⋃ n ∈ Set.Icc 1 k,
      {ω | BddBelow (C n ω) ∧ BddAbove (C n ω) ∧ ciWidth (C n ω) ≤ w}) :=
    MeasurableSet.biUnion (Set.to_countable _) fun n hn ↦ ℱ.mono hn.2 _ (hC_meas n)
  convert hmeas using 1

/-- Effective width `w_e(n, P, C) = inf { w > 0 : E[T_w] ≤ n }`, expressed with the `ℝ≥0∞`
Lebesgue integral `∫⁻ ω, ENat.toENNReal (stoppingTimeWidth C w ω) ∂P` so `T_w = ⊤` events are
never truncated by `ENNReal.toReal ⊤ = 0`. -/
noncomputable def effectiveWidth {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (C : ℕ → Ω → Set ℝ) (n : ℕ) : ℝ :=
  sInf {w : ℝ | 0 < w ∧ ∫⁻ ω, ENat.toENNReal (stoppingTimeWidth C w ω) ∂P ≤ (n : ℝ≥0∞)}

lemma effectiveWidth_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (C : ℕ → Ω → Set ℝ) (n : ℕ) :
    effectiveWidth P C n =
      sInf {w : ℝ | 0 < w ∧ ∫⁻ ω, ENat.toENNReal (stoppingTimeWidth C w ω) ∂P ≤ (n : ℝ≥0∞)} := by
  rfl

lemma effectiveWidth_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (C : ℕ → Ω → Set ℝ) (n : ℕ) :
    0 ≤ effectiveWidth P C n := by
  rw [effectiveWidth_def]
  exact Real.sInf_nonneg fun _ hw ↦ hw.1.le

lemma effectiveWidth_le_of_lintegral_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {C : ℕ → Ω → Set ℝ} {n : ℕ} {w : ℝ} (hw : 0 < w)
    (hE : ∫⁻ ω, ENat.toENNReal (stoppingTimeWidth C w ω) ∂P ≤ (n : ℝ≥0∞)) :
    effectiveWidth P C n ≤ w := by
  rw [effectiveWidth_def]
  exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hw, hE⟩

lemma effectiveWidth_mono_set {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {C₁ C₂ : ℕ → Ω → Set ℝ} {n : ℕ}
    (hSub : ∀ k ≥ 1, ∀ᵐ ω ∂P, C₁ k ω ⊆ C₂ k ω)
    (hBdd : ∀ k ≥ 1, ∀ᵐ ω ∂P, BddBelow (C₂ k ω) ∧ BddAbove (C₂ k ω))
    (hne : {w : ℝ | 0 < w ∧
      ∫⁻ ω, ENat.toENNReal (stoppingTimeWidth C₂ w ω) ∂P ≤ (n : ℝ≥0∞)}.Nonempty) :
    effectiveWidth P C₁ n ≤ effectiveWidth P C₂ n := by
  rw [effectiveWidth_def, effectiveWidth_def]
  refine csInf_le_csInf ⟨0, fun _ h ↦ h.1.le⟩ hne fun w ⟨hw0, hwE⟩ ↦ ⟨hw0, ?_⟩
  have hae_sub : ∀ᵐ ω ∂P, ∀ k ≥ 1, C₁ k ω ⊆ C₂ k ω := ae_all_iff.mpr fun k ↦ by
    by_cases hk : 1 ≤ k
    · filter_upwards [hSub k hk] with ω hω _ using hω
    · exact Eventually.of_forall fun _ hk' ↦ absurd hk' hk
  have hae_bdd : ∀ᵐ ω ∂P, ∀ k ≥ 1, BddBelow (C₂ k ω) ∧ BddAbove (C₂ k ω) :=
    ae_all_iff.mpr fun k ↦ by
      by_cases hk : 1 ≤ k
      · filter_upwards [hBdd k hk] with ω hω _ using hω
      · exact Eventually.of_forall fun _ hk' ↦ absurd hk' hk
  have hle : ∫⁻ ω, ENat.toENNReal (stoppingTimeWidth C₁ w ω) ∂P ≤
      ∫⁻ ω, ENat.toENNReal (stoppingTimeWidth C₂ w ω) ∂P := by
    refine lintegral_mono_ae ?_
    filter_upwards [hae_sub, hae_bdd] with ω hs hb
    exact ENat.toENNReal_mono (stoppingTimeWidth_mono_set w ω hs hb)
  exact hle.trans hwE

/-- For deterministic non-increasing widths `w k` (`1 ≤ k`), effective width after `n ≥ 1`
observations coincides with `w n`. -/
theorem effectiveWidth_eq_of_antitone {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {C : ℕ → Ω → Set ℝ} {w : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hwn : 0 ≤ w n) (hanti : ∀ k, 1 ≤ k → k ≤ n → w n ≤ w k)
    (hC : ∀ k ≥ 1, ∀ᵐ ω ∂P, BddBelow (C k ω) ∧ BddAbove (C k ω) ∧ ciWidth (C k ω) = w k) :
    effectiveWidth P C n = w n := by
  have hae : ∀ᵐ ω ∂P, ∀ k ≥ 1,
      BddBelow (C k ω) ∧ BddAbove (C k ω) ∧ ciWidth (C k ω) = w k := by
    rw [ae_all_iff]
    intro k
    by_cases hk : 1 ≤ k
    · filter_upwards [hC k hk] with ω hω _ using hω
    · exact Eventually.of_forall fun _ hk' ↦ absurd hk' hk
  have hmem : ∀ w₀ : ℝ, 0 < w₀ → w n ≤ w₀ →
      ∫⁻ ω, ENat.toENNReal (stoppingTimeWidth C w₀ ω) ∂P ≤ (n : ℝ≥0∞) := by
    intro w₀ _ hww₀
    have hle_ae : (fun ω ↦ ENat.toENNReal (stoppingTimeWidth C w₀ ω)) ≤ᵐ[P]
        fun _ ↦ (n : ℝ≥0∞) := by
      filter_upwards [hae] with ω hω
      obtain ⟨hlo, hhi, heq⟩ := hω n hn
      have hstop := stoppingTimeWidth_le hn hlo hhi (heq.symm ▸ hww₀)
      exact (ENat.toENNReal_mono hstop).trans_eq (ENat.toENNReal_coe n)
    calc ∫⁻ ω, ENat.toENNReal (stoppingTimeWidth C w₀ ω) ∂P
        ≤ ∫⁻ _ω, (n : ℝ≥0∞) ∂P := lintegral_mono_ae hle_ae
      _ = (n : ℝ≥0∞) := by simp
  have hle_wn : effectiveWidth P C n ≤ w n := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact effectiveWidth_le_of_lintegral_le (by linarith)
      (hmem (w n + ε) (by linarith) (by linarith))
  have hge_wn : w n ≤ effectiveWidth P C n := by
    have hne : {w₀ : ℝ | 0 < w₀ ∧
        ∫⁻ ω, ENat.toENNReal (stoppingTimeWidth C w₀ ω) ∂P ≤ (n : ℝ≥0∞)}.Nonempty :=
      ⟨w n + 1, by linarith, hmem (w n + 1) (by linarith) (by linarith)⟩
    rw [effectiveWidth_def]
    refine le_csInf hne fun w₀ ⟨hw₀_pos, hw₀_E⟩ ↦ ?_
    by_contra hlt
    push Not at hlt
    have hgt_ae : (fun _ : Ω ↦ ((n + 1 : ℕ) : ℝ≥0∞)) ≤ᵐ[P]
        fun ω ↦ ENat.toENNReal (stoppingTimeWidth C w₀ ω) := by
      filter_upwards [hae] with ω hω
      have hstop : ((n + 1 : ℕ) : WithTop ℕ) ≤ stoppingTimeWidth C w₀ ω := by
        rw [stoppingTimeWidth_def]
        refine le_iInf fun k ↦ le_iInf fun hk1 ↦ le_iInf fun hcond ↦ ?_
        have hk_ge : n + 1 ≤ k := by
          by_contra hk_le
          push Not at hk_le
          have hwk := (hω k hk1).2.2
          have hle_wk := hanti k hk1 (by omega)
          linarith [hcond.2.2]
        exact_mod_cast hk_ge
      exact (ENat.toENNReal_coe (n + 1)).symm.trans_le (ENat.toENNReal_mono hstop)
    have hlow : ((n + 1 : ℕ) : ℝ≥0∞) ≤
        ∫⁻ ω, ENat.toENNReal (stoppingTimeWidth C w₀ ω) ∂P := by
      calc ((n + 1 : ℕ) : ℝ≥0∞) = ∫⁻ _ω, ((n + 1 : ℕ) : ℝ≥0∞) ∂P := by simp
        _ ≤ _ := lintegral_mono_ae hgt_ae
    have hcontr : ((n + 1 : ℕ) : ℝ≥0∞) ≤ (n : ℝ≥0∞) := hlow.trans hw₀_E
    have hcontr' : n + 1 ≤ n := by exact_mod_cast hcontr
    omega
  exact le_antisymm hle_wn hge_wn

/-- Effective width of Hoeffding CIs equals `hoeffdingWidth α n` for all `n ≥ 1` and `α ∈ (0, 1)`.
-/
theorem effectiveWidth_hoeffdingCI {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    effectiveWidth P (fun k ω ↦ hoeffdingCI X α k ω) n = hoeffdingWidth α n := by
  refine effectiveWidth_eq_of_antitone P hn (hoeffdingWidth_nonneg α n) ?_ ?_
  · intro k hk1 hkn
    rw [hoeffdingWidth_def, hoeffdingWidth_def]
    have hlog : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by rw [one_le_div hα0]; linarith)
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two
    exact div_le_div_of_nonneg_left hlog (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkn) zero_le_two)
  · intro k _
    refine Eventually.of_forall fun ω ↦ ⟨?_, ?_, ciWidth_hoeffdingCI X α k ω⟩
    · rw [hoeffdingCI_def]; exact bddBelow_Icc
    · rw [hoeffdingCI_def]; exact bddAbove_Icc

end EffectiveWidth

/-! ### 2. Univariate CS Effective-Width Lower Bound (`prop:lower-bound-2`) -/

section UnivariateCSLowerBound

/-- Sequential test stopping time `τ = inf { n ≥ 1 : C_n bounded ∧ |C_n| < w₀ }` (`eq:T-psi-def`).
-/
noncomputable def seqTestStoppingTime {Ω : Type*} (C : ℕ → Ω → Set ℝ) (w₀ : ℝ) (ω : Ω) :
    WithTop ℕ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n)
    (_ : BddBelow (C n ω) ∧ BddAbove (C n ω) ∧ ciWidth (C n ω) < w₀), (n : WithTop ℕ)

lemma seqTestStoppingTime_def {Ω : Type*} (C : ℕ → Ω → Set ℝ) (w₀ : ℝ) (ω : Ω) :
    seqTestStoppingTime C w₀ ω =
      ⨅ (n : ℕ) (_ : 1 ≤ n)
        (_ : BddBelow (C n ω) ∧ BddAbove (C n ω) ∧ ciWidth (C n ω) < w₀),
        (n : WithTop ℕ) := by
  rfl

lemma one_le_seqTestStoppingTime {Ω : Type*} (C : ℕ → Ω → Set ℝ) (w₀ : ℝ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ seqTestStoppingTime C w₀ ω := by
  rw [seqTestStoppingTime_def]
  refine le_iInf fun n ↦ le_iInf fun hn ↦ le_iInf fun _ ↦ ?_
  exact_mod_cast hn

lemma seqTestStoppingTime_le {Ω : Type*} {C : ℕ → Ω → Set ℝ} {w₀ : ℝ} {ω : Ω} {n : ℕ}
    (hn : 1 ≤ n) (hlo : BddBelow (C n ω)) (hhi : BddAbove (C n ω))
    (hw : ciWidth (C n ω) < w₀) :
    seqTestStoppingTime C w₀ ω ≤ (n : WithTop ℕ) := by
  rw [seqTestStoppingTime_def]
  exact iInf_le_of_le n (iInf_le_of_le hn (iInf_le_of_le ⟨hlo, hhi, hw⟩ le_rfl))

lemma seqTestStoppingTime_le_iff {Ω : Type*} {C : ℕ → Ω → Set ℝ} {w₀ : ℝ} {ω : Ω} {k : ℕ} :
    seqTestStoppingTime C w₀ ω ≤ (k : WithTop ℕ) ↔
      ∃ n ≤ k, 1 ≤ n ∧ BddBelow (C n ω) ∧ BddAbove (C n ω) ∧ ciWidth (C n ω) < w₀ := by
  refine ⟨fun hle ↦ ?_, fun ⟨n, hnk, hn1, hlo, hhi, hw⟩ ↦
    (seqTestStoppingTime_le hn1 hlo hhi hw).trans (Nat.cast_le.mpr hnk)⟩
  by_contra hnot
  push Not at hnot
  have hk1 : ((k + 1 : ℕ) : WithTop ℕ) ≤ seqTestStoppingTime C w₀ ω := by
    rw [seqTestStoppingTime_def]
    refine le_iInf fun n ↦ le_iInf fun hn1 ↦ le_iInf fun hcond ↦ ?_
    have hn_gt : k + 1 ≤ n := by
      by_contra hlt
      exact (hnot n (by omega) hn1 hcond.1 hcond.2.1).not_gt hcond.2.2
    exact_mod_cast hn_gt
  have hcontr : k + 1 ≤ k := by exact_mod_cast hk1.trans hle
  omega

lemma seqTestStoppingTime_le_stoppingTimeWidth_of_lt {Ω : Type*} (C : ℕ → Ω → Set ℝ)
    {w w₀ : ℝ} (hw : w < w₀) (ω : Ω) :
    seqTestStoppingTime C w₀ ω ≤ stoppingTimeWidth C w ω := by
  rw [stoppingTimeWidth_def]
  refine le_iInf fun n ↦ le_iInf fun hn ↦ le_iInf fun hcond ↦ ?_
  exact seqTestStoppingTime_le hn hcond.1 hcond.2.1 (hcond.2.2.trans_lt hw)

theorem isStoppingTime_seqTestStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {C : ℕ → Ω → Set ℝ} {w₀ : ℝ}
    (hC_meas : ∀ n (w : ℝ), MeasurableSet[ℱ n]
      {ω | BddBelow (C n ω) ∧ BddAbove (C n ω) ∧ ciWidth (C n ω) ≤ w}) :
    IsStoppingTime ℱ (seqTestStoppingTime C w₀) := by
  have hlt_meas : ∀ n, MeasurableSet[ℱ n]
      {ω | BddBelow (C n ω) ∧ BddAbove (C n ω) ∧ ciWidth (C n ω) < w₀} := by
    intro n
    have heq : {ω | BddBelow (C n ω) ∧ BddAbove (C n ω) ∧ ciWidth (C n ω) < w₀} =
        ⋃ j : ℕ, {ω | BddBelow (C n ω) ∧ BddAbove (C n ω) ∧
          ciWidth (C n ω) ≤ w₀ - 1 / ((j : ℝ) + 1)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun ⟨hlo, hhi, hlt⟩ ↦ ?_, fun ⟨j, hlo, hhi, hle⟩ ↦ ⟨hlo, hhi, ?_⟩⟩
      · obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        refine ⟨j, hlo, hhi, ?_⟩
        linarith
      · have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
        linarith
    rw [heq]
    exact MeasurableSet.iUnion fun j ↦ hC_meas n (w₀ - 1 / ((j : ℝ) + 1))
  intro k
  have heq : {ω | seqTestStoppingTime C w₀ ω ≤ (k : WithTop ℕ)} =
      ⋃ n ∈ Set.Icc 1 k,
        {ω | BddBelow (C n ω) ∧ BddAbove (C n ω) ∧ ciWidth (C n ω) < w₀} := by
    ext ω
    simp only [Set.mem_ofPred_eq, seqTestStoppingTime_le_iff, Set.mem_iUnion, Set.mem_Icc,
      exists_prop]
    exact ⟨fun ⟨n, hnk, hn1, hcond⟩ ↦ ⟨n, ⟨hn1, hnk⟩, hcond⟩,
      fun ⟨n, ⟨hn1, hnk⟩, hcond⟩ ↦ ⟨n, hnk, hn1, hcond⟩⟩
  have hmeas : MeasurableSet[ℱ k] (⋃ n ∈ Set.Icc 1 k,
      {ω | BddBelow (C n ω) ∧ BddAbove (C n ω) ∧ ciWidth (C n ω) < w₀}) :=
    MeasurableSet.biUnion (Set.to_countable _) fun n hn ↦ ℱ.mono hn.2 _ (hlt_meas n)
  convert hmeas using 1

/-- Rejection event `D = {ω | τ ω ≠ ⊤ ∧ m ∉ stoppedValue C τ ω}` for the sequential test
(`eq:T-psi-def`). -/
def seqTestRejectEvent {Ω Θ : Type*} (C : ℕ → Ω → Set Θ) (τ : Ω → WithTop ℕ) (m : Θ) :
    Set Ω :=
  {ω | τ ω ≠ ⊤ ∧ m ∉ MeasureTheory.stoppedValue C τ ω}

lemma seqTestRejectEvent_def {Ω Θ : Type*} (C : ℕ → Ω → Set Θ) (τ : Ω → WithTop ℕ) (m : Θ) :
    seqTestRejectEvent C τ m = {ω | τ ω ≠ ⊤ ∧ m ∉ MeasureTheory.stoppedValue C τ ω} := by
  rfl

@[simp]
lemma mem_seqTestRejectEvent_iff {Ω Θ : Type*} {C : ℕ → Ω → Set Θ} {τ : Ω → WithTop ℕ}
    {m : Θ} {ω : Ω} :
    ω ∈ seqTestRejectEvent C τ m ↔ τ ω ≠ ⊤ ∧ m ∉ MeasureTheory.stoppedValue C τ ω := by
  exact Iff.rfl

theorem measurableSet_seqTestRejectEvent {Ω Θ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {C : ℕ → Ω → Set Θ}
    (hC_meas : ∀ n (m : Θ), MeasurableSet[ℱ n] {ω | m ∈ C n ω})
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (m : Θ) :
    MeasurableSet[hτ.measurableSpace] (seqTestRejectEvent C τ m) := by
  have heq : seqTestRejectEvent C τ m = ⋃ k : ℕ, ({ω | m ∉ C k ω} ∩ {ω | τ ω = k}) := by
    ext ω
    simp only [mem_seqTestRejectEvent_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨htop, hnot⟩ ↦ ?_, fun ⟨k, hnot, hτk⟩ ↦ ?_⟩
    · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
      exact ⟨k, by rwa [MeasureTheory.stoppedValue_of_eq hk.symm] at hnot, hk.symm⟩
    · exact ⟨by simp [hτk], by rwa [MeasureTheory.stoppedValue_of_eq hτk]⟩
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦
    (hτ.measurableSet_inter_eq_iff {ω | m ∉ C k ω} k).mpr
      (((hC_meas k m).compl).inter (hτ.measurableSet_eq k))

/-- **Sequential test error control** (`lemma:lower-bound-2-1`, `newMain.tex:1361–1368`):
under `H₀ = P_Q` the type-I error is at most `α`, and under `H₁ = P_P` (where `τ < ⊤` a.s.)
the true detection probability is at least `1 - α`. -/
theorem lemma_lower_bound_2_1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P_P P_Q : Measure Ω} [IsProbabilityMeasure P_P] [IsProbabilityMeasure P_Q]
    {C : ℕ → Ω → Set ℝ} {μ_P μ_Q w₀ α : ℝ} (hsep : w₀ ≤ |μ_Q - μ_P|)
    (hcovP : P_P.real {ω | ∃ n ≥ 1, μ_P ∉ C n ω} ≤ α)
    (hcovQ : P_Q.real {ω | ∃ n ≥ 1, μ_Q ∉ C n ω} ≤ α)
    (hτ_fin : ∀ᵐ ω ∂P_P, seqTestStoppingTime C w₀ ω ≠ ⊤)
    (hD_meas : MeasurableSet (seqTestRejectEvent C (seqTestStoppingTime C w₀) μ_Q)) :
    let τ := seqTestStoppingTime C w₀
    let D := seqTestRejectEvent C τ μ_Q
    P_Q.real D ≤ α ∧ 1 - α ≤ P_P.real D := by
  intro τ D
  have hQ_sub : D ⊆ {ω | ∃ n ≥ 1, μ_Q ∉ C n ω} := by
    intro ω ⟨htop, hnot⟩
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
    have hk1 : 1 ≤ k := by
      have h1 : (1 : WithTop ℕ) ≤ τ ω := one_le_seqTestStoppingTime C w₀ ω
      rw [← hk] at h1
      simpa using h1
    rw [MeasureTheory.stoppedValue_of_eq hk.symm] at hnot
    exact ⟨k, hk1, hnot⟩
  have htype1 : P_Q.real D ≤ α := (measureReal_mono hQ_sub (measure_ne_top P_Q _)).trans hcovQ
  have hP_sub : Dᶜ ⊆ {ω | τ ω = ⊤} ∪ {ω | ∃ n ≥ 1, μ_P ∉ C n ω} := by
    intro ω hnotD
    by_cases htop : τ ω = ⊤
    · exact Or.inl htop
    · refine Or.inr ?_
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
      have hle_k : τ ω ≤ (k : WithTop ℕ) := le_of_eq hk.symm
      obtain ⟨n, hnk, hn1, hlo, hhi, hw⟩ := seqTestStoppingTime_le_iff.mp hle_k
      have hk1 : 1 ≤ k := hn1.trans hnk
      have hstop_eq : τ ω = (k : WithTop ℕ) := hk.symm
      have hcond_k : BddBelow (C k ω) ∧ BddAbove (C k ω) ∧ ciWidth (C k ω) < w₀ := by
        rcases eq_or_lt_of_le hnk with rfl | hlt
        · exact ⟨hlo, hhi, hw⟩
        · exfalso
          have hle_n : τ ω ≤ (n : WithTop ℕ) := seqTestStoppingTime_le hn1 hlo hhi hw
          rw [hstop_eq] at hle_n
          have hle_n' : k ≤ n := by exact_mod_cast hle_n
          omega
      have hQ_in : μ_Q ∈ C k ω := by
        by_contra hQ_out
        apply hnotD
        refine ⟨htop, ?_⟩
        rwa [MeasureTheory.stoppedValue_of_eq hstop_eq]
      refine ⟨k, hk1, fun hP_in ↦ ?_⟩
      have hdist := abs_sub_le_ciWidth hcond_k.1 hcond_k.2.1 hQ_in hP_in
      linarith
  have hnull : P_P {ω | τ ω = ⊤} = 0 := by
    convert ae_iff.mp hτ_fin using 2
    ext ω; simp [τ]
  have hDc_le : P_P.real Dᶜ ≤ α := by
    calc P_P.real Dᶜ
        ≤ P_P.real ({ω | τ ω = ⊤} ∪ {ω | ∃ n ≥ 1, μ_P ∉ C n ω}) :=
          measureReal_mono hP_sub (measure_ne_top P_P _)
      _ ≤ P_P.real {ω | τ ω = ⊤} + P_P.real {ω | ∃ n ≥ 1, μ_P ∉ C n ω} :=
          measureReal_union_le _ _
      _ = P_P.real {ω | ∃ n ≥ 1, μ_P ∉ C n ω} := by
          simp [measureReal_def, hnull]
      _ ≤ α := hcovP
  have hprob_add : P_P.real D + P_P.real Dᶜ = 1 := by
    rw [measureReal_add_measureReal_compl (μ := P_P) hD_meas, probReal_univ]
  exact ⟨htype1, by linarith⟩

private lemma binaryKLDiv_le_lintegral_mul_klDiv_of_seq_event {Ω 𝓧 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    {P₀ Q : Measure 𝓧} [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q]
    {P_P₀ P_Q : Measure Ω} [IsProbabilityMeasure P_P₀] [IsProbabilityMeasure P_Q]
    {X : ℕ → Ω → 𝓧} (hX : ∀ k, Measurable (X k))
    (hindep₀ : iIndepFun X P_P₀) (hmap₀ : ∀ k, P_P₀.map (X k) = P₀)
    (hindep₁ : iIndepFun X P_Q) (hmap₁ : ∀ k, P_Q.map (X k) = Q)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime (prefixFiltration X hX) τ)
    (hτ_ge : ∀ ω, (1 : WithTop ℕ) ≤ τ ω)
    (hτ_ne_top : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P_P₀ ≠ ⊤)
    {D : Set Ω} (hD : MeasurableSet[hτ.measurableSpace] D)
    (hDP : 1 - α ≤ P_P₀.real D) (hDQ : P_Q.real D ≤ α) :
    ENNReal.ofReal (InformationTheory.binaryKLDiv (1 - α) α) ≤
      (∫⁻ ω, ENat.toENNReal (τ ω) ∂P_P₀) * InformationTheory.klDiv P₀ Q := by
  by_cases hQ0 : P_Q.real D = 0
  · by_cases h_ac : P₀ ≪ Q
    · exfalso
      have hτ_fin : ∀ᵐ ω ∂P_P₀, τ ω ≠ ⊤ := hτ.ae_ne_top_of_lintegral_toENNReal_ne_top hτ_ne_top
      have hnull : P_P₀ {ω | τ ω = ⊤} = 0 := by
        convert ae_iff.mp hτ_fin using 2
        ext ω; simp
      have hP_pos : P_P₀ D ≠ 0 := fun h0 ↦ by
        rw [measureReal_def, h0, ENNReal.toReal_zero] at hDP
        linarith
      have hD_fin_ne : P_P₀ (D ∩ {ω | τ ω ≠ ⊤}) ≠ 0 := fun h0 ↦ by
        have hsub : D ⊆ (D ∩ {ω | τ ω ≠ ⊤}) ∪ {ω | τ ω = ⊤} := fun ω hω ↦ by
          by_cases ht : τ ω = ⊤ <;> [exact Or.inr ht; exact Or.inl ⟨hω, ht⟩]
        have hle := (measure_mono (μ := P_P₀) hsub).trans (measure_union_le _ _)
        rw [h0, hnull, zero_add] at hle
        exact hP_pos (le_bot_iff.mp hle)
      have hunion : D ∩ {ω | τ ω ≠ ⊤} = ⋃ k : ℕ, D ∩ {ω | τ ω = (k : WithTop ℕ)} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
        refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨k, h1, h2⟩ ↦ ⟨h1, by simp [h2]⟩⟩
        obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp h2
        exact ⟨k, h1, hk.symm⟩
      rw [hunion] at hD_fin_ne
      obtain ⟨k, hk_pos⟩ : ∃ k : ℕ, P_P₀ (D ∩ {ω | τ ω = (k : WithTop ℕ)}) ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hD_fin_ne (measure_iUnion_null hall)
      let E : Set Ω := D ∩ {ω | τ ω = (k : WithTop ℕ)}
      have hE_Fk : MeasurableSet[prefixFiltration X hX k] E :=
        (hτ.measurableSet_inter_eq_iff D k).mp (hD.inter (hτ.measurableSet_eq' k))
      let φ : Ω → Fin k → 𝓧 := fun ω i ↦ X i.1 ω
      have hφ_meas : Measurable φ := measurable_pi_iff.mpr fun i ↦ hX i.1
      have hFk_le : prefixFiltration X hX k ≤ MeasurableSpace.comap φ inferInstance := by
        refine iSup₂_le fun j hj ↦ ?_
        have hXj : X j = (fun v : Fin k → 𝓧 ↦ v ⟨j, hj⟩) ∘ φ := rfl
        rw [hXj, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
      obtain ⟨S, hS_meas, hS_eq⟩ := hFk_le E hE_Fk
      have hP_map : P_P₀.map φ = Measure.pi (fun _ : Fin k ↦ P₀) := by
        have h := (hindep₀.precomp Fin.val_injective).map_fun_eq_pi_map
          (fun i : Fin k ↦ (hX i.1).aemeasurable)
        refine h.trans ?_
        congr 1; funext i; exact hmap₀ i.1
      have hQ_map : P_Q.map φ = Measure.pi (fun _ : Fin k ↦ Q) := by
        have h := (hindep₁.precomp Fin.val_injective).map_fun_eq_pi_map
          (fun i : Fin k ↦ (hX i.1).aemeasurable)
        refine h.trans ?_
        congr 1; funext i; exact hmap₁ i.1
      have hQD0 : P_Q D = 0 :=
        ((ENNReal.toReal_eq_zero_iff (P_Q D)).mp hQ0).resolve_right (measure_ne_top P_Q D)
      have hQE0 : P_Q E = 0 := le_antisymm ((measure_mono Set.inter_subset_left).trans_eq hQD0)
        zero_le
      have hpiQ0 : (Measure.pi fun _ : Fin k ↦ Q) S = 0 := by
        rw [← hQ_map, Measure.map_apply hφ_meas hS_meas, hS_eq]
        exact hQE0
      have hpiP0 : (Measure.pi fun _ : Fin k ↦ P₀) S = 0 :=
        MeasureTheory.Measure.AbsolutelyContinuous.pi (fun _ : Fin k ↦ h_ac) hpiQ0
      have hPE0 : P_P₀ E = 0 := by
        rwa [← hS_eq, ← Measure.map_apply hφ_meas hS_meas, hP_map]
      exact hk_pos hPE0
    · have hkl_top : InformationTheory.klDiv P₀ Q = ⊤ := InformationTheory.klDiv_of_not_ac h_ac
      have hge1 : (1 : ℝ≥0∞) ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P_P₀ := by
        calc (1 : ℝ≥0∞) = ∫⁻ _ω, (1 : ℝ≥0∞) ∂P_P₀ := by simp
          _ ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂P_P₀ := lintegral_mono fun ω ↦
              ENat.toENNReal_one.symm.trans_le (ENat.toENNReal_mono (hτ_ge ω))
      have hne0 : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P_P₀ ≠ 0 := (one_pos.trans_le hge1).ne'
      rw [hkl_top, ENNReal.mul_top hne0]
      exact le_top
  · have hQpos : 0 < P_Q.real D := lt_of_le_of_ne measureReal_nonneg (Ne.symm hQ0)
    have hQ1 : P_Q.real D < 1 := lt_of_le_of_lt hDQ (by linarith)
    have hdp := ProbabilityTheory.ofReal_binaryKLDiv_le_lintegral_mul_klDiv
      hX hindep₀ hmap₀ hindep₁ hmap₁ hτ hD ⟨hQpos, hQ1⟩
    have hbin := binaryKLDiv_one_sub_le_of_Icc_Ioc hα0 hα1
      ⟨hDP, measureReal_le_one⟩ ⟨hQpos, hDQ⟩
    exact (ENNReal.ofReal_le_ofReal hbin).trans hdp

private lemma ofReal_rate_le_klDiv_of_seq_event {Ω 𝓧 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    {P₀ Q : Measure 𝓧} [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q]
    {P_P₀ P_Q : Measure Ω} [IsProbabilityMeasure P_P₀] [IsProbabilityMeasure P_Q]
    {X : ℕ → Ω → 𝓧} (hX : ∀ k, Measurable (X k))
    (hindep₀ : iIndepFun X P_P₀) (hmap₀ : ∀ k, P_P₀.map (X k) = P₀)
    (hindep₁ : iIndepFun X P_Q) (hmap₁ : ∀ k, P_Q.map (X k) = Q)
    {n : ℕ} (hn : 0 < n) {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hr : r ≤ InformationTheory.binaryKLDiv (1 - α) α / n)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime (prefixFiltration X hX) τ)
    (hτ_ge : ∀ ω, (1 : WithTop ℕ) ≤ τ ω)
    (hτ_le : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P_P₀ ≤ (n : ℝ≥0∞))
    {D : Set Ω} (hD : MeasurableSet[hτ.measurableSpace] D)
    (hDP : 1 - α ≤ P_P₀.real D) (hDQ : P_Q.real D ≤ α) :
    ENNReal.ofReal r ≤ InformationTheory.klDiv P₀ Q := by
  have hτ_ne_top : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P_P₀ ≠ ⊤ :=
    (hτ_le.trans_lt (ENNReal.natCast_lt_top n)).ne
  have hkl_base := binaryKLDiv_le_lintegral_mul_klDiv_of_seq_event hX hindep₀ hmap₀ hindep₁ hmap₁
    hα0 hα1 hτ hτ_ge hτ_ne_top hD hDP hDQ
  have hprod : ENNReal.ofReal (InformationTheory.binaryKLDiv (1 - α) α) ≤
      (n : ℝ≥0∞) * InformationTheory.klDiv P₀ Q :=
    hkl_base.trans (by gcongr)
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  have hdiv_le : ENNReal.ofReal r ≤ ENNReal.ofReal (InformationTheory.binaryKLDiv (1 - α) α / n) :=
    ENNReal.ofReal_le_ofReal hr
  refine hdiv_le.trans ?_
  have hmul : (n : ℝ≥0∞) * ENNReal.ofReal (InformationTheory.binaryKLDiv (1 - α) α / n) =
      ENNReal.ofReal (InformationTheory.binaryKLDiv (1 - α) α) := by
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    congr 1
    have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn_real]
  rw [← hmul] at hprod
  exact (ENNReal.mul_le_mul_iff_right hn0 hntop).mp hprod

/-- **KL lower bound for sequential tests (binary-KL form)** (`lemma:lower-bound-2-2`,
`newMain.tex:1373–1380`): `klDiv P₀ Q ≥ binaryKLDiv (1 - α) α / E_{P₀}[τ]`. -/
theorem lemma_lower_bound_2_2_binaryKL {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P₀ Q : Measure ℝ} [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q]
    {P_P₀ P_Q : Measure Ω} [IsProbabilityMeasure P_P₀] [IsProbabilityMeasure P_Q]
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep₀ : iIndepFun X P_P₀) (hmap₀ : ∀ k, P_P₀.map (X k) = P₀)
    (hindep₁ : iIndepFun X P_Q) (hmap₁ : ∀ k, P_Q.map (X k) = Q)
    {C : ℕ → Ω → Set ℝ} {w₀ α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hsep : w₀ ≤ |(∫ y, y ∂Q) - ∫ y, y ∂P₀|)
    (hC_meas : ∀ k (m : ℝ), MeasurableSet[prefixFiltration X hX k] {ω | m ∈ C k ω})
    (hC_width_meas : ∀ k (w : ℝ), MeasurableSet[prefixFiltration X hX k]
      {ω | BddBelow (C k ω) ∧ BddAbove (C k ω) ∧ ciWidth (C k ω) ≤ w})
    (hcovP : P_P₀.real {ω | ∃ k ≥ 1, (∫ y, y ∂P₀) ∉ C k ω} ≤ α)
    (hcovQ : P_Q.real {ω | ∃ k ≥ 1, (∫ y, y ∂Q) ∉ C k ω} ≤ α)
    (hτ_ne_top : ∫⁻ ω, ENat.toENNReal (seqTestStoppingTime C w₀ ω) ∂P_P₀ ≠ ⊤) :
    let τ := seqTestStoppingTime C w₀
    ENNReal.ofReal
      (InformationTheory.binaryKLDiv (1 - α) α / (∫⁻ ω, ENat.toENNReal (τ ω) ∂P_P₀).toReal) ≤
      InformationTheory.klDiv P₀ Q := by
  intro τ
  have hτ : IsStoppingTime (prefixFiltration X hX) τ :=
    isStoppingTime_seqTestStoppingTime hC_width_meas
  let D := seqTestRejectEvent C τ (∫ y, y ∂Q)
  have hD_stop : MeasurableSet[hτ.measurableSpace] D :=
    measurableSet_seqTestRejectEvent hC_meas hτ (∫ y, y ∂Q)
  have hD_meas : MeasurableSet D := hτ.measurableSpace_le _ hD_stop
  have hτ_fin : ∀ᵐ ω ∂P_P₀, τ ω ≠ ⊤ := hτ.ae_ne_top_of_lintegral_toENNReal_ne_top hτ_ne_top
  obtain ⟨hDQ, hDP⟩ := lemma_lower_bound_2_1 hsep hcovP hcovQ hτ_fin hD_meas
  have hbound := binaryKLDiv_le_lintegral_mul_klDiv_of_seq_event hX hindep₀ hmap₀ hindep₁ hmap₁
    hα0 hα1 hτ (one_le_seqTestStoppingTime C w₀) hτ_ne_top hD_stop hDP hDQ
  set Eτ : ℝ≥0∞ := ∫⁻ ω, ENat.toENNReal (τ ω) ∂P_P₀
  have hEτ_ge1 : (1 : ℝ≥0∞) ≤ Eτ := by
    calc (1 : ℝ≥0∞) = ∫⁻ _ω, (1 : ℝ≥0∞) ∂P_P₀ := by simp
      _ ≤ Eτ := lintegral_mono fun ω ↦
          ENat.toENNReal_one.symm.trans_le
            (ENat.toENNReal_mono (one_le_seqTestStoppingTime C w₀ ω))
  have hEτ0 : Eτ ≠ 0 := (one_pos.trans_le hEτ_ge1).ne'
  have hEτ_real : (0 : ℝ) < Eτ.toReal := ENNReal.toReal_pos hEτ0 hτ_ne_top
  have hmul : Eτ * ENNReal.ofReal (InformationTheory.binaryKLDiv (1 - α) α / Eτ.toReal) =
      ENNReal.ofReal (InformationTheory.binaryKLDiv (1 - α) α) := by
    nth_rw 1 [← ENNReal.ofReal_toReal hτ_ne_top]
    rw [← ENNReal.ofReal_mul hEτ_real.le]
    congr 1
    field_simp [hEτ_real.ne']
  rw [← hmul] at hbound
  exact (ENNReal.mul_le_mul_iff_right hEτ0 hτ_ne_top).mp hbound

/-- **KL lower bound for sequential tests** (`lemma:lower-bound-2-2`, `newMain.tex:1373–1380`):
`klDiv P₀ Q ≥ log ((1 - α)^(1 - α) * α^(2α - 1)) / E_{P₀}[τ]`. -/
theorem lemma_lower_bound_2_2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P₀ Q : Measure ℝ} [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q]
    {P_P₀ P_Q : Measure Ω} [IsProbabilityMeasure P_P₀] [IsProbabilityMeasure P_Q]
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep₀ : iIndepFun X P_P₀) (hmap₀ : ∀ k, P_P₀.map (X k) = P₀)
    (hindep₁ : iIndepFun X P_Q) (hmap₁ : ∀ k, P_Q.map (X k) = Q)
    {C : ℕ → Ω → Set ℝ} {w₀ α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hsep : w₀ ≤ |(∫ y, y ∂Q) - ∫ y, y ∂P₀|)
    (hC_meas : ∀ k (m : ℝ), MeasurableSet[prefixFiltration X hX k] {ω | m ∈ C k ω})
    (hC_width_meas : ∀ k (w : ℝ), MeasurableSet[prefixFiltration X hX k]
      {ω | BddBelow (C k ω) ∧ BddAbove (C k ω) ∧ ciWidth (C k ω) ≤ w})
    (hcovP : P_P₀.real {ω | ∃ k ≥ 1, (∫ y, y ∂P₀) ∉ C k ω} ≤ α)
    (hcovQ : P_Q.real {ω | ∃ k ≥ 1, (∫ y, y ∂Q) ∉ C k ω} ≤ α)
    (hτ_ne_top : ∫⁻ ω, ENat.toENNReal (seqTestStoppingTime C w₀ ω) ∂P_P₀ ≠ ⊤) :
    let τ := seqTestStoppingTime C w₀
    ENNReal.ofReal (Real.log ((1 - α) ^ (1 - α) * α ^ (2 * α - 1)) /
      (∫⁻ ω, ENat.toENNReal (τ ω) ∂P_P₀).toReal) ≤ InformationTheory.klDiv P₀ Q := by
  intro τ
  have hlog := log_lowerBound_le_binaryKLDiv_one_sub hα0 (by linarith)
  have hdiv : Real.log ((1 - α) ^ (1 - α) * α ^ (2 * α - 1)) /
        (∫⁻ ω, ENat.toENNReal (τ ω) ∂P_P₀).toReal ≤
      InformationTheory.binaryKLDiv (1 - α) α / (∫⁻ ω, ENat.toENNReal (τ ω) ∂P_P₀).toReal :=
    div_le_div_of_nonneg_right hlog ENNReal.toReal_nonneg
  exact (ENNReal.ofReal_le_ofReal hdiv).trans (lemma_lower_bound_2_2_binaryKL hX hindep₀ hmap₀
    hindep₁ hmap₁ hα0 hα1 hsep hC_meas hC_width_meas hcovP hcovQ hτ_ne_top)

private lemma lower_bound_2_of_rate {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒫₀ : Set (Measure ℝ)} {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (hP₀ : P₀ ∈ 𝒫₀) (hP₀_int : Integrable id P₀)
    (P : Measure ℝ → Measure Ω) (X : ℕ → Ω → ℝ) (hX : ∀ k, Measurable (X k))
    (hP_iid : ∀ Q ∈ 𝒫₀, IsProbabilityMeasure Q → Integrable id Q →
      IsProbabilityMeasure (P Q) ∧ iIndepFun X (P Q) ∧ ∀ k, (P Q).map (X k) = Q)
    {n : ℕ} (hn : 0 < n) {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hr0 : 0 < r) (hr : r ≤ InformationTheory.binaryKLDiv (1 - α) α / n)
    {C : ℕ → Ω → Set ℝ}
    (hC_meas : ∀ k (m : ℝ), MeasurableSet[prefixFiltration X hX k] {ω | m ∈ C k ω})
    (hC_width_meas : ∀ k (w : ℝ), MeasurableSet[prefixFiltration X hX k]
      {ω | BddBelow (C k ω) ∧ BddAbove (C k ω) ∧ ciWidth (C k ω) ≤ w})
    (hC_cov : ∀ Q ∈ 𝒫₀, IsProbabilityMeasure Q → Integrable id Q →
      (P Q).real {ω | ∃ k ≥ 1, (∫ y, y ∂Q) ∉ C k ω} ≤ α)
    (hne : {w : ℝ | 0 < w ∧
      ∫⁻ ω, ENat.toENNReal (stoppingTimeWidth C w ω) ∂(P P₀) ≤ (n : ℝ≥0∞)}.Nonempty) :
    let x := ENNReal.ofReal r
    max (klInfPlusInv P₀ 𝒫₀ x - ∫ y, y ∂P₀) ((∫ y, y ∂P₀) - klInfMinusInv P₀ 𝒫₀ x) ≤
      effectiveWidth (P P₀) C n := by
  intro x
  have hxpos : 0 < x := ENNReal.ofReal_pos.mpr hr0
  obtain ⟨_, hindep₀, hmap₀⟩ := hP_iid P₀ hP₀ ‹_› hP₀_int
  have hbdd_w : BddBelow {w : ℝ | 0 < w ∧
      ∫⁻ ω, ENat.toENNReal (stoppingTimeWidth C w ω) ∂(P P₀) ≤ (n : ℝ≥0∞)} :=
    ⟨0, fun _ h ↦ h.1.le⟩
  have hsep : ∀ Q ∈ 𝒫₀, IsProbabilityMeasure Q → Integrable id Q →
      effectiveWidth (P P₀) C n < |∫ y, y ∂Q - ∫ y, y ∂P₀| → x ≤ InformationTheory.klDiv P₀ Q := by
    intro Q hQ hQp hQint hdist
    let w₀ := |(∫ y, y ∂Q) - ∫ y, y ∂P₀|
    have hlt_sInf : sInf {w : ℝ | 0 < w ∧
        ∫⁻ ω, ENat.toENNReal (stoppingTimeWidth C w ω) ∂(P P₀) ≤ (n : ℝ≥0∞)} < w₀ := hdist
    obtain ⟨w, ⟨_, hwE⟩, hww₀⟩ := (csInf_lt_iff hbdd_w hne).mp hlt_sInf
    let τ := seqTestStoppingTime C w₀
    have hτ : IsStoppingTime (prefixFiltration X hX) τ :=
      isStoppingTime_seqTestStoppingTime hC_width_meas
    have hτ_le : ∫⁻ ω, ENat.toENNReal (τ ω) ∂(P P₀) ≤ (n : ℝ≥0∞) := by
      have hmono : ∫⁻ ω, ENat.toENNReal (τ ω) ∂(P P₀) ≤
          ∫⁻ ω, ENat.toENNReal (stoppingTimeWidth C w ω) ∂(P P₀) :=
        lintegral_mono fun ω ↦
          ENat.toENNReal_mono (seqTestStoppingTime_le_stoppingTimeWidth_of_lt C hww₀ ω)
      exact hmono.trans hwE
    have hτ_ne_top : ∫⁻ ω, ENat.toENNReal (τ ω) ∂(P P₀) ≠ ⊤ :=
      (hτ_le.trans_lt (ENNReal.natCast_lt_top n)).ne
    have hτ_fin : ∀ᵐ ω ∂(P P₀), τ ω ≠ ⊤ := hτ.ae_ne_top_of_lintegral_toENNReal_ne_top hτ_ne_top
    let D := seqTestRejectEvent C τ (∫ y, y ∂Q)
    have hD_stop : MeasurableSet[hτ.measurableSpace] D :=
      measurableSet_seqTestRejectEvent hC_meas hτ (∫ y, y ∂Q)
    have hD_meas : MeasurableSet D := hτ.measurableSpace_le _ hD_stop
    obtain ⟨_, hindep₁, hmap₁⟩ := hP_iid Q hQ hQp hQint
    obtain ⟨hDQ, hDP⟩ := lemma_lower_bound_2_1 (P_P := P P₀) (P_Q := P Q) le_rfl
      (hC_cov P₀ hP₀ ‹_› hP₀_int) (hC_cov Q hQ hQp hQint) hτ_fin hD_meas
    exact ofReal_rate_le_klDiv_of_seq_event hX hindep₀ hmap₀ hindep₁ hmap₁ hn hα0 hα1 hr hτ
      (one_le_seqTestStoppingTime C w₀) hτ_le hD_stop hDP hDQ
  have hplus : klInfPlusInv P₀ 𝒫₀ x - ∫ y, y ∂P₀ ≤ effectiveWidth (P P₀) C n := by
    suffices h : klInfPlusInv P₀ 𝒫₀ x ≤ (∫ y, y ∂P₀) + effectiveWidth (P P₀) C n by linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hm : x ≤ klInfPlus P₀ ((∫ y, y ∂P₀) + effectiveWidth (P P₀) C n + ε) 𝒫₀ := by
      rw [klInfPlus_def]
      refine le_iInf₂ fun Q hQ ↦ le_iInf fun hQp ↦ le_iInf fun hQint ↦ le_iInf fun hQm ↦ ?_
      refine hsep Q hQ hQp hQint ?_
      have hpos_diff : effectiveWidth (P P₀) C n < (∫ y, y ∂Q) - ∫ y, y ∂P₀ := by linarith
      exact lt_of_lt_of_le hpos_diff (le_abs_self _)
    exact klInfPlusInv_le_of_le_of_mem hP₀ hP₀_int hxpos hm
  have hminus : (∫ y, y ∂P₀) - klInfMinusInv P₀ 𝒫₀ x ≤ effectiveWidth (P P₀) C n := by
    suffices h : (∫ y, y ∂P₀) - effectiveWidth (P P₀) C n ≤ klInfMinusInv P₀ 𝒫₀ x by linarith
    refine sub_le_iff_le_add.mpr (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    suffices hle : (∫ y, y ∂P₀) - effectiveWidth (P P₀) C n - ε ≤ klInfMinusInv P₀ 𝒫₀ x by
      linarith
    have hm : x ≤ klInfMinus P₀ ((∫ y, y ∂P₀) - effectiveWidth (P P₀) C n - ε) 𝒫₀ := by
      rw [klInfMinus_def]
      refine le_iInf₂ fun Q hQ ↦ le_iInf fun hQp ↦ le_iInf fun hQint ↦ le_iInf fun hQm ↦ ?_
      refine hsep Q hQ hQp hQint ?_
      have hpos_diff : effectiveWidth (P P₀) C n < (∫ y, y ∂P₀) - ∫ y, y ∂Q := by linarith
      rw [← neg_sub (∫ y, y ∂Q) (∫ y, y ∂P₀)] at hpos_diff
      exact lt_of_lt_of_le hpos_diff (neg_le_abs _)
    exact le_klInfMinusInv_of_le_of_mem hP₀ hP₀_int hxpos hm
  exact max_le hplus hminus

/-- **Univariate CS effective-width lower bound (sharp binary-KL rate)** (`prop:lower-bound-2`,
`newMain.tex:452–460`): valid for every `α ∈ (0, 1 / 2)` and `n ≥ 1`. -/
theorem prop_lower_bound_2_binaryKL {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒫₀ : Set (Measure ℝ)} {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (hP₀ : P₀ ∈ 𝒫₀) (hP₀_int : Integrable id P₀)
    (P : Measure ℝ → Measure Ω) (X : ℕ → Ω → ℝ) (hX : ∀ k, Measurable (X k))
    (hP_iid : ∀ Q ∈ 𝒫₀, IsProbabilityMeasure Q → Integrable id Q →
      IsProbabilityMeasure (P Q) ∧ iIndepFun X (P Q) ∧ ∀ k, (P Q).map (X k) = Q)
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {C : ℕ → Ω → Set ℝ}
    (hC_meas : ∀ k (m : ℝ), MeasurableSet[prefixFiltration X hX k] {ω | m ∈ C k ω})
    (hC_width_meas : ∀ k (w : ℝ), MeasurableSet[prefixFiltration X hX k]
      {ω | BddBelow (C k ω) ∧ BddAbove (C k ω) ∧ ciWidth (C k ω) ≤ w})
    (hC_cov : ∀ Q ∈ 𝒫₀, IsProbabilityMeasure Q → Integrable id Q →
      (P Q).real {ω | ∃ k ≥ 1, (∫ y, y ∂Q) ∉ C k ω} ≤ α)
    (hne : {w : ℝ | 0 < w ∧
      ∫⁻ ω, ENat.toENNReal (stoppingTimeWidth C w ω) ∂(P P₀) ≤ (n : ℝ≥0∞)}.Nonempty) :
    let x := ENNReal.ofReal (InformationTheory.binaryKLDiv (1 - α) α / n)
    max (klInfPlusInv P₀ 𝒫₀ x - ∫ y, y ∂P₀) ((∫ y, y ∂P₀) - klInfMinusInv P₀ 𝒫₀ x) ≤
      effectiveWidth (P P₀) C n :=
  lower_bound_2_of_rate hP₀ hP₀_int P X hX hP_iid hn hα0 hα1
    (div_pos (binaryKLDiv_one_sub_pos hα0 hα1) (Nat.cast_pos.mpr hn)) le_rfl
    hC_meas hC_width_meas hC_cov hne

/-- **Univariate CS effective-width lower bound** (`prop:lower-bound-2`, `newMain.tex:452–460`):
whenever `0 < lowerBoundRate n α`,
`max (klInfPlusInv P₀ 𝒫₀ (a n α) - μ_P₀) (μ_P₀ - klInfMinusInv P₀ 𝒫₀ (a n α)) ≤ w_e`. -/
theorem prop_lower_bound_2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒫₀ : Set (Measure ℝ)} {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (hP₀ : P₀ ∈ 𝒫₀) (hP₀_int : Integrable id P₀)
    (P : Measure ℝ → Measure Ω) (X : ℕ → Ω → ℝ) (hX : ∀ k, Measurable (X k))
    (hP_iid : ∀ Q ∈ 𝒫₀, IsProbabilityMeasure Q → Integrable id Q →
      IsProbabilityMeasure (P Q) ∧ iIndepFun X (P Q) ∧ ∀ k, (P Q).map (X k) = Q)
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (ha : 0 < lowerBoundRate n α)
    {C : ℕ → Ω → Set ℝ}
    (hC_meas : ∀ k (m : ℝ), MeasurableSet[prefixFiltration X hX k] {ω | m ∈ C k ω})
    (hC_width_meas : ∀ k (w : ℝ), MeasurableSet[prefixFiltration X hX k]
      {ω | BddBelow (C k ω) ∧ BddAbove (C k ω) ∧ ciWidth (C k ω) ≤ w})
    (hC_cov : ∀ Q ∈ 𝒫₀, IsProbabilityMeasure Q → Integrable id Q →
      (P Q).real {ω | ∃ k ≥ 1, (∫ y, y ∂Q) ∉ C k ω} ≤ α)
    (hne : {w : ℝ | 0 < w ∧
      ∫⁻ ω, ENat.toENNReal (stoppingTimeWidth C w ω) ∂(P P₀) ≤ (n : ℝ≥0∞)}.Nonempty) :
    let x := ENNReal.ofReal (lowerBoundRate n α)
    max (klInfPlusInv P₀ 𝒫₀ x - ∫ y, y ∂P₀) ((∫ y, y ∂P₀) - klInfMinusInv P₀ 𝒫₀ x) ≤
      effectiveWidth (P P₀) C n :=
  lower_bound_2_of_rate hP₀ hP₀_int P X hX hP_iid hn hα0 hα1 ha
    (lowerBoundRate_le_binaryKLDiv_div n hα0 (by linarith))
    hC_meas hC_width_meas hC_cov hne

/-- Concrete specialization of `prop_lower_bound_2` to the canonical coordinate process on
`Ω = ℕ → ℝ` under `Measure.infinitePi`. -/
theorem prop_lower_bound_2_infinitePi {𝒫₀ : Set (Measure ℝ)} {P₀ : Measure ℝ}
    [IsProbabilityMeasure P₀] (hP₀ : P₀ ∈ 𝒫₀) (hP₀_int : Integrable id P₀)
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (ha : 0 < lowerBoundRate n α)
    {C : ℕ → (ℕ → ℝ) → Set ℝ}
    (hC_meas : ∀ k (m : ℝ),
      MeasurableSet[prefixFiltration (fun j (ω : ℕ → ℝ) ↦ ω j) measurable_pi_apply k]
        {ω | m ∈ C k ω})
    (hC_width_meas : ∀ k (w : ℝ),
      MeasurableSet[prefixFiltration (fun j (ω : ℕ → ℝ) ↦ ω j) measurable_pi_apply k]
        {ω | BddBelow (C k ω) ∧ BddAbove (C k ω) ∧ ciWidth (C k ω) ≤ w})
    (hC_cov : ∀ Q ∈ 𝒫₀, IsProbabilityMeasure Q → Integrable id Q →
      (Measure.infinitePi (fun _ : ℕ ↦ Q)).real {ω | ∃ k ≥ 1, (∫ y, y ∂Q) ∉ C k ω} ≤ α)
    (hne : {w : ℝ | 0 < w ∧
      ∫⁻ ω, ENat.toENNReal (stoppingTimeWidth C w ω)
        ∂(Measure.infinitePi (fun _ : ℕ ↦ P₀)) ≤ (n : ℝ≥0∞)}.Nonempty) :
    let x := ENNReal.ofReal (lowerBoundRate n α)
    max (klInfPlusInv P₀ 𝒫₀ x - ∫ y, y ∂P₀) ((∫ y, y ∂P₀) - klInfMinusInv P₀ 𝒫₀ x) ≤
      effectiveWidth (Measure.infinitePi (fun _ : ℕ ↦ P₀)) C n := by
  refine prop_lower_bound_2 hP₀ hP₀_int (fun Q ↦ Measure.infinitePi (fun _ : ℕ ↦ Q))
    (fun j ω ↦ ω j) measurable_pi_apply ?_ hn hα0 hα1 ha hC_meas hC_width_meas hC_cov hne
  intro Q _ hQp _
  refine ⟨inferInstance, ?_, Measure.infinitePi_map_eval (fun _ : ℕ ↦ Q)⟩
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ Q) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)

end UnivariateCSLowerBound

/-! ### 3. Multivariate CS Effective-Width Lower Bound (`prop:multivariate-lower-bound-2`) -/

section MultivariateCSLowerBound

/-- Multivariate width-hitting stopping time `T_w(ω) = inf { n ≥ 1 : diam (C n ω) ≤ w }`
(`newMain.tex:554`). -/
noncomputable def stoppingTimeWidthMulti {d : ℕ} {Ω : Type*}
    (C : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d))) (w : ℝ) (ω : Ω) : WithTop ℕ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n)
    (_ : Bornology.IsBounded (C n ω) ∧ Metric.diam (C n ω) ≤ w), (n : WithTop ℕ)

lemma stoppingTimeWidthMulti_def {d : ℕ} {Ω : Type*}
    (C : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d))) (w : ℝ) (ω : Ω) :
    stoppingTimeWidthMulti C w ω =
      ⨅ (n : ℕ) (_ : 1 ≤ n)
        (_ : Bornology.IsBounded (C n ω) ∧ Metric.diam (C n ω) ≤ w), (n : WithTop ℕ) := by
  rfl

lemma one_le_stoppingTimeWidthMulti {d : ℕ} {Ω : Type*}
    (C : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d))) (w : ℝ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ stoppingTimeWidthMulti C w ω := by
  rw [stoppingTimeWidthMulti_def]
  refine le_iInf fun n ↦ le_iInf fun hn ↦ le_iInf fun _ ↦ ?_
  exact_mod_cast hn

lemma stoppingTimeWidthMulti_le {d : ℕ} {Ω : Type*}
    {C : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d))} {w : ℝ} {ω : Ω} {n : ℕ}
    (hn : 1 ≤ n) (hbdd : Bornology.IsBounded (C n ω)) (hw : Metric.diam (C n ω) ≤ w) :
    stoppingTimeWidthMulti C w ω ≤ (n : WithTop ℕ) := by
  rw [stoppingTimeWidthMulti_def]
  exact iInf_le_of_le n (iInf_le_of_le hn (iInf_le_of_le ⟨hbdd, hw⟩ le_rfl))

lemma stoppingTimeWidthMulti_le_iff {d : ℕ} {Ω : Type*}
    {C : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d))} {w : ℝ} {ω : Ω} {k : ℕ} :
    stoppingTimeWidthMulti C w ω ≤ (k : WithTop ℕ) ↔
      ∃ n ≤ k, 1 ≤ n ∧ Bornology.IsBounded (C n ω) ∧ Metric.diam (C n ω) ≤ w := by
  refine ⟨fun hle ↦ ?_, fun ⟨n, hnk, hn1, hbdd, hw⟩ ↦
    (stoppingTimeWidthMulti_le hn1 hbdd hw).trans (Nat.cast_le.mpr hnk)⟩
  by_contra hnot
  push Not at hnot
  have hk1 : ((k + 1 : ℕ) : WithTop ℕ) ≤ stoppingTimeWidthMulti C w ω := by
    rw [stoppingTimeWidthMulti_def]
    refine le_iInf fun n ↦ le_iInf fun hn1 ↦ le_iInf fun hcond ↦ ?_
    have hn_gt : k + 1 ≤ n := by
      by_contra hlt
      exact (hnot n (by omega) hn1 hcond.1).not_ge hcond.2
    exact_mod_cast hn_gt
  have hcontr : k + 1 ≤ k := by exact_mod_cast hk1.trans hle
  omega

/-- Multivariate effective width `w_e(n, P, C) = inf { w > 0 : E[T_w] ≤ n }`
(`newMain.tex:558`). -/
noncomputable def effectiveWidthMulti {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (C : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) : ℝ :=
  sInf {w : ℝ | 0 < w ∧ ∫⁻ ω, ENat.toENNReal (stoppingTimeWidthMulti C w ω) ∂P ≤ (n : ℝ≥0∞)}

lemma effectiveWidthMulti_def {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (C : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    effectiveWidthMulti P C n =
      sInf {w : ℝ | 0 < w ∧
        ∫⁻ ω, ENat.toENNReal (stoppingTimeWidthMulti C w ω) ∂P ≤ (n : ℝ≥0∞)} := by
  rfl

lemma effectiveWidthMulti_nonneg {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (C : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    0 ≤ effectiveWidthMulti P C n := by
  rw [effectiveWidthMulti_def]
  exact Real.sInf_nonneg fun _ hw ↦ hw.1.le

lemma effectiveWidthMulti_le_of_lintegral_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {C : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d))} {n : ℕ} {w : ℝ} (hw : 0 < w)
    (hE : ∫⁻ ω, ENat.toENNReal (stoppingTimeWidthMulti C w ω) ∂P ≤ (n : ℝ≥0∞)) :
    effectiveWidthMulti P C n ≤ w := by
  rw [effectiveWidthMulti_def]
  exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hw, hE⟩

/-- Multivariate sequential test stopping time
`τ = inf { n ≥ 1 : C_n bounded ∧ diam (C_n) < w₀ }` (`newMain.tex:1636`). -/
noncomputable def seqTestStoppingTimeMulti {d : ℕ} {Ω : Type*}
    (C : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d))) (w₀ : ℝ) (ω : Ω) : WithTop ℕ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n)
    (_ : Bornology.IsBounded (C n ω) ∧ Metric.diam (C n ω) < w₀), (n : WithTop ℕ)

lemma seqTestStoppingTimeMulti_def {d : ℕ} {Ω : Type*}
    (C : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d))) (w₀ : ℝ) (ω : Ω) :
    seqTestStoppingTimeMulti C w₀ ω =
      ⨅ (n : ℕ) (_ : 1 ≤ n)
        (_ : Bornology.IsBounded (C n ω) ∧ Metric.diam (C n ω) < w₀), (n : WithTop ℕ) := by
  rfl

lemma one_le_seqTestStoppingTimeMulti {d : ℕ} {Ω : Type*}
    (C : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d))) (w₀ : ℝ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ seqTestStoppingTimeMulti C w₀ ω := by
  rw [seqTestStoppingTimeMulti_def]
  refine le_iInf fun n ↦ le_iInf fun hn ↦ le_iInf fun _ ↦ ?_
  exact_mod_cast hn

lemma seqTestStoppingTimeMulti_le {d : ℕ} {Ω : Type*}
    {C : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d))} {w₀ : ℝ} {ω : Ω} {n : ℕ}
    (hn : 1 ≤ n) (hbdd : Bornology.IsBounded (C n ω)) (hw : Metric.diam (C n ω) < w₀) :
    seqTestStoppingTimeMulti C w₀ ω ≤ (n : WithTop ℕ) := by
  rw [seqTestStoppingTimeMulti_def]
  exact iInf_le_of_le n (iInf_le_of_le hn (iInf_le_of_le ⟨hbdd, hw⟩ le_rfl))

lemma seqTestStoppingTimeMulti_le_iff {d : ℕ} {Ω : Type*}
    {C : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d))} {w₀ : ℝ} {ω : Ω} {k : ℕ} :
    seqTestStoppingTimeMulti C w₀ ω ≤ (k : WithTop ℕ) ↔
      ∃ n ≤ k, 1 ≤ n ∧ Bornology.IsBounded (C n ω) ∧ Metric.diam (C n ω) < w₀ := by
  refine ⟨fun hle ↦ ?_, fun ⟨n, hnk, hn1, hbdd, hw⟩ ↦
    (seqTestStoppingTimeMulti_le hn1 hbdd hw).trans (Nat.cast_le.mpr hnk)⟩
  by_contra hnot
  push Not at hnot
  have hk1 : ((k + 1 : ℕ) : WithTop ℕ) ≤ seqTestStoppingTimeMulti C w₀ ω := by
    rw [seqTestStoppingTimeMulti_def]
    refine le_iInf fun n ↦ le_iInf fun hn1 ↦ le_iInf fun hcond ↦ ?_
    have hn_gt : k + 1 ≤ n := by
      by_contra hlt
      exact (hnot n (by omega) hn1 hcond.1).not_gt hcond.2
    exact_mod_cast hn_gt
  have hcontr : k + 1 ≤ k := by exact_mod_cast hk1.trans hle
  omega

lemma seqTestStoppingTimeMulti_le_stoppingTimeWidthMulti_of_lt {d : ℕ} {Ω : Type*}
    (C : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d))) {w w₀ : ℝ} (hw : w < w₀) (ω : Ω) :
    seqTestStoppingTimeMulti C w₀ ω ≤ stoppingTimeWidthMulti C w ω := by
  rw [stoppingTimeWidthMulti_def]
  refine le_iInf fun n ↦ le_iInf fun hn ↦ le_iInf fun hcond ↦ ?_
  exact seqTestStoppingTimeMulti_le hn hcond.1 (hcond.2.trans_lt hw)

theorem isStoppingTime_seqTestStoppingTimeMulti {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {C : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d))} {w₀ : ℝ}
    (hC_meas : ∀ n (w : ℝ), MeasurableSet[ℱ n]
      {ω | Bornology.IsBounded (C n ω) ∧ Metric.diam (C n ω) ≤ w}) :
    IsStoppingTime ℱ (seqTestStoppingTimeMulti C w₀) := by
  have hlt_meas : ∀ n, MeasurableSet[ℱ n]
      {ω | Bornology.IsBounded (C n ω) ∧ Metric.diam (C n ω) < w₀} := by
    intro n
    have heq : {ω | Bornology.IsBounded (C n ω) ∧ Metric.diam (C n ω) < w₀} =
        ⋃ j : ℕ, {ω | Bornology.IsBounded (C n ω) ∧
          Metric.diam (C n ω) ≤ w₀ - 1 / ((j : ℝ) + 1)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun ⟨hbdd, hlt⟩ ↦ ?_, fun ⟨j, hbdd, hle⟩ ↦ ⟨hbdd, ?_⟩⟩
      · obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        refine ⟨j, hbdd, ?_⟩
        linarith
      · have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
        linarith
    rw [heq]
    exact MeasurableSet.iUnion fun j ↦ hC_meas n (w₀ - 1 / ((j : ℝ) + 1))
  intro k
  have heq : {ω | seqTestStoppingTimeMulti C w₀ ω ≤ (k : WithTop ℕ)} =
      ⋃ n ∈ Set.Icc 1 k, {ω | Bornology.IsBounded (C n ω) ∧ Metric.diam (C n ω) < w₀} := by
    ext ω
    simp only [Set.mem_ofPred_eq, seqTestStoppingTimeMulti_le_iff, Set.mem_iUnion, Set.mem_Icc,
      exists_prop]
    exact ⟨fun ⟨n, hnk, hn1, hcond⟩ ↦ ⟨n, ⟨hn1, hnk⟩, hcond⟩,
      fun ⟨n, ⟨hn1, hnk⟩, hcond⟩ ↦ ⟨n, hnk, hn1, hcond⟩⟩
  have hmeas : MeasurableSet[ℱ k] (⋃ n ∈ Set.Icc 1 k,
      {ω | Bornology.IsBounded (C n ω) ∧ Metric.diam (C n ω) < w₀}) :=
    MeasurableSet.biUnion (Set.to_countable _) fun n hn ↦ ℱ.mono hn.2 _ (hlt_meas n)
  convert hmeas using 1

theorem lemma_multivariate_lower_bound_2_1 {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P_P P_Q : Measure Ω} [IsProbabilityMeasure P_P] [IsProbabilityMeasure P_Q]
    {C : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d))} {μ_P μ_Q : EuclideanSpace ℝ (Fin d)}
    {w₀ α : ℝ} (hsep : w₀ ≤ ‖μ_Q - μ_P‖)
    (hcovP : P_P.real {ω | ∃ n ≥ 1, μ_P ∉ C n ω} ≤ α)
    (hcovQ : P_Q.real {ω | ∃ n ≥ 1, μ_Q ∉ C n ω} ≤ α)
    (hτ_fin : ∀ᵐ ω ∂P_P, seqTestStoppingTimeMulti C w₀ ω ≠ ⊤)
    (hD_meas : MeasurableSet (seqTestRejectEvent C (seqTestStoppingTimeMulti C w₀) μ_Q)) :
    let τ := seqTestStoppingTimeMulti C w₀
    let D := seqTestRejectEvent C τ μ_Q
    P_Q.real D ≤ α ∧ 1 - α ≤ P_P.real D := by
  intro τ D
  have hQ_sub : D ⊆ {ω | ∃ n ≥ 1, μ_Q ∉ C n ω} := by
    intro ω ⟨htop, hnot⟩
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
    have hk1 : 1 ≤ k := by
      have h1 : (1 : WithTop ℕ) ≤ τ ω := one_le_seqTestStoppingTimeMulti C w₀ ω
      rw [← hk] at h1
      simpa using h1
    rw [MeasureTheory.stoppedValue_of_eq hk.symm] at hnot
    exact ⟨k, hk1, hnot⟩
  have htype1 : P_Q.real D ≤ α := (measureReal_mono hQ_sub (measure_ne_top P_Q _)).trans hcovQ
  have hP_sub : Dᶜ ⊆ {ω | τ ω = ⊤} ∪ {ω | ∃ n ≥ 1, μ_P ∉ C n ω} := by
    intro ω hnotD
    by_cases htop : τ ω = ⊤
    · exact Or.inl htop
    · refine Or.inr ?_
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
      have hle_k : τ ω ≤ (k : WithTop ℕ) := le_of_eq hk.symm
      obtain ⟨n, hnk, hn1, hbdd, hw⟩ := seqTestStoppingTimeMulti_le_iff.mp hle_k
      have hk1 : 1 ≤ k := hn1.trans hnk
      have hstop_eq : τ ω = (k : WithTop ℕ) := hk.symm
      have hcond_k : Bornology.IsBounded (C k ω) ∧ Metric.diam (C k ω) < w₀ := by
        rcases eq_or_lt_of_le hnk with rfl | hlt
        · exact ⟨hbdd, hw⟩
        · exfalso
          have hle_n : τ ω ≤ (n : WithTop ℕ) := seqTestStoppingTimeMulti_le hn1 hbdd hw
          rw [hstop_eq] at hle_n
          have hle_n' : k ≤ n := by exact_mod_cast hle_n
          omega
      have hQ_in : μ_Q ∈ C k ω := by
        by_contra hQ_out
        apply hnotD
        refine ⟨htop, ?_⟩
        rwa [MeasureTheory.stoppedValue_of_eq hstop_eq]
      refine ⟨k, hk1, fun hP_in ↦ ?_⟩
      have hdist : ‖μ_Q - μ_P‖ ≤ Metric.diam (C k ω) := by
        simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hcond_k.1 hQ_in hP_in
      linarith [hcond_k.2]
  have hnull : P_P {ω | τ ω = ⊤} = 0 := by
    convert ae_iff.mp hτ_fin using 2
    ext ω; simp [τ]
  have hDc_le : P_P.real Dᶜ ≤ α := by
    calc P_P.real Dᶜ
        ≤ P_P.real ({ω | τ ω = ⊤} ∪ {ω | ∃ n ≥ 1, μ_P ∉ C n ω}) :=
          measureReal_mono hP_sub (measure_ne_top P_P _)
      _ ≤ P_P.real {ω | τ ω = ⊤} + P_P.real {ω | ∃ n ≥ 1, μ_P ∉ C n ω} :=
          measureReal_union_le _ _
      _ = P_P.real {ω | ∃ n ≥ 1, μ_P ∉ C n ω} := by
          simp [measureReal_def, hnull]
      _ ≤ α := hcovP
  have hprob_add : P_P.real D + P_P.real Dᶜ = 1 := by
    rw [measureReal_add_measureReal_compl (μ := P_P) hD_meas, probReal_univ]
  exact ⟨htype1, by linarith⟩

private lemma multivariate_lower_bound_2_of_rate {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒫₀ : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P₀]
    (hP₀ : P₀ ∈ 𝒫₀) (hP₀_int : Integrable id P₀)
    (P : Measure (EuclideanSpace ℝ (Fin d)) → Measure Ω)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hX : ∀ k, Measurable (X k))
    (hP_iid : ∀ Q ∈ 𝒫₀, IsProbabilityMeasure Q → Integrable id Q →
      IsProbabilityMeasure (P Q) ∧ iIndepFun X (P Q) ∧ ∀ k, (P Q).map (X k) = Q)
    {n : ℕ} (hn : 0 < n) {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hr : r ≤ InformationTheory.binaryKLDiv (1 - α) α / n)
    {C : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d))}
    (hC_meas : ∀ k (m : EuclideanSpace ℝ (Fin d)),
      MeasurableSet[prefixFiltration X hX k] {ω | m ∈ C k ω})
    (hC_width_meas : ∀ k (w : ℝ), MeasurableSet[prefixFiltration X hX k]
      {ω | Bornology.IsBounded (C k ω) ∧ Metric.diam (C k ω) ≤ w})
    (hC_cov : ∀ Q ∈ 𝒫₀, IsProbabilityMeasure Q → Integrable id Q →
      (P Q).real {ω | ∃ k ≥ 1, (∫ y, y ∂Q) ∉ C k ω} ≤ α)
    (hne : {w : ℝ | 0 < w ∧
      ∫⁻ ω, ENat.toENNReal (stoppingTimeWidthMulti C w ω) ∂(P P₀) ≤ (n : ℝ≥0∞)}.Nonempty) :
    klInfMultiInv P₀ 𝒫₀ (ENNReal.ofReal r) ≤ effectiveWidthMulti (P P₀) C n := by
  obtain ⟨_, hindep₀, hmap₀⟩ := hP_iid P₀ hP₀ ‹_› hP₀_int
  have hbdd_w : BddBelow {w : ℝ | 0 < w ∧
      ∫⁻ ω, ENat.toENNReal (stoppingTimeWidthMulti C w ω) ∂(P P₀) ≤ (n : ℝ≥0∞)} :=
    ⟨0, fun _ h ↦ h.1.le⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let w₀ := effectiveWidthMulti (P P₀) C n + ε
  have hw₀_pos : 0 ≤ w₀ := add_nonneg (effectiveWidthMulti_nonneg (P P₀) C n) hε.le
  refine klInfMultiInv_le_of_le hw₀_pos ?_
  rw [klInfMulti_def]
  refine le_iInf₂ fun Q hQ ↦ le_iInf fun hQp ↦ le_iInf fun hQint ↦ le_iInf fun hQr ↦ ?_
  have hlt_sInf : sInf {w : ℝ | 0 < w ∧
      ∫⁻ ω, ENat.toENNReal (stoppingTimeWidthMulti C w ω) ∂(P P₀) ≤ (n : ℝ≥0∞)} < w₀ := by
    dsimp [w₀, effectiveWidthMulti]
    linarith
  obtain ⟨w, ⟨_, hwE⟩, hww₀⟩ := (csInf_lt_iff hbdd_w hne).mp hlt_sInf
  let τ := seqTestStoppingTimeMulti C w₀
  have hτ : IsStoppingTime (prefixFiltration X hX) τ :=
    isStoppingTime_seqTestStoppingTimeMulti hC_width_meas
  have hτ_le : ∫⁻ ω, ENat.toENNReal (τ ω) ∂(P P₀) ≤ (n : ℝ≥0∞) := by
    have hmono : ∫⁻ ω, ENat.toENNReal (τ ω) ∂(P P₀) ≤
        ∫⁻ ω, ENat.toENNReal (stoppingTimeWidthMulti C w ω) ∂(P P₀) :=
      lintegral_mono fun ω ↦
        ENat.toENNReal_mono (seqTestStoppingTimeMulti_le_stoppingTimeWidthMulti_of_lt C hww₀ ω)
    exact hmono.trans hwE
  have hτ_ne_top : ∫⁻ ω, ENat.toENNReal (τ ω) ∂(P P₀) ≠ ⊤ :=
    (hτ_le.trans_lt (ENNReal.natCast_lt_top n)).ne
  have hτ_fin : ∀ᵐ ω ∂(P P₀), τ ω ≠ ⊤ := hτ.ae_ne_top_of_lintegral_toENNReal_ne_top hτ_ne_top
  let D := seqTestRejectEvent C τ (∫ y, y ∂Q)
  have hD_stop : MeasurableSet[hτ.measurableSpace] D :=
    measurableSet_seqTestRejectEvent hC_meas hτ (∫ y, y ∂Q)
  have hD_meas : MeasurableSet D := hτ.measurableSpace_le _ hD_stop
  obtain ⟨_, hindep₁, hmap₁⟩ := hP_iid Q hQ hQp hQint
  obtain ⟨hDQ, hDP⟩ := lemma_multivariate_lower_bound_2_1 (P_P := P P₀) (P_Q := P Q) hQr
    (hC_cov P₀ hP₀ ‹_› hP₀_int) (hC_cov Q hQ hQp hQint) hτ_fin hD_meas
  exact ofReal_rate_le_klDiv_of_seq_event hX hindep₀ hmap₀ hindep₁ hmap₁ hn hα0 hα1 hr hτ
    (one_le_seqTestStoppingTimeMulti C w₀) hτ_le hD_stop hDP hDQ

/-- **Multivariate CS effective-width lower bound (sharp binary-KL rate)**
(`prop:multivariate-lower-bound-2`, `newMain.tex:561–568`): valid for every `α ∈ (0, 1 / 2)` and
`n ≥ 1`. -/
theorem prop_multivariate_lower_bound_2_binaryKL {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒫₀ : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P₀]
    (hP₀ : P₀ ∈ 𝒫₀) (hP₀_int : Integrable id P₀)
    (P : Measure (EuclideanSpace ℝ (Fin d)) → Measure Ω)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hX : ∀ k, Measurable (X k))
    (hP_iid : ∀ Q ∈ 𝒫₀, IsProbabilityMeasure Q → Integrable id Q →
      IsProbabilityMeasure (P Q) ∧ iIndepFun X (P Q) ∧ ∀ k, (P Q).map (X k) = Q)
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {C : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d))}
    (hC_meas : ∀ k (m : EuclideanSpace ℝ (Fin d)),
      MeasurableSet[prefixFiltration X hX k] {ω | m ∈ C k ω})
    (hC_width_meas : ∀ k (w : ℝ), MeasurableSet[prefixFiltration X hX k]
      {ω | Bornology.IsBounded (C k ω) ∧ Metric.diam (C k ω) ≤ w})
    (hC_cov : ∀ Q ∈ 𝒫₀, IsProbabilityMeasure Q → Integrable id Q →
      (P Q).real {ω | ∃ k ≥ 1, (∫ y, y ∂Q) ∉ C k ω} ≤ α)
    (hne : {w : ℝ | 0 < w ∧
      ∫⁻ ω, ENat.toENNReal (stoppingTimeWidthMulti C w ω) ∂(P P₀) ≤ (n : ℝ≥0∞)}.Nonempty) :
    klInfMultiInv P₀ 𝒫₀ (ENNReal.ofReal (InformationTheory.binaryKLDiv (1 - α) α / n)) ≤
      effectiveWidthMulti (P P₀) C n :=
  multivariate_lower_bound_2_of_rate hP₀ hP₀_int P X hX hP_iid hn hα0 hα1 le_rfl
    hC_meas hC_width_meas hC_cov hne

/-- **Multivariate CS effective-width lower bound** (`prop:multivariate-lower-bound-2`,
`newMain.tex:561–568`, App. E.2 `1623–1655`). -/
theorem prop_multivariate_lower_bound_2 {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒫₀ : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P₀]
    (hP₀ : P₀ ∈ 𝒫₀) (hP₀_int : Integrable id P₀)
    (P : Measure (EuclideanSpace ℝ (Fin d)) → Measure Ω)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hX : ∀ k, Measurable (X k))
    (hP_iid : ∀ Q ∈ 𝒫₀, IsProbabilityMeasure Q → Integrable id Q →
      IsProbabilityMeasure (P Q) ∧ iIndepFun X (P Q) ∧ ∀ k, (P Q).map (X k) = Q)
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {C : ℕ → Ω → Set (EuclideanSpace ℝ (Fin d))}
    (hC_meas : ∀ k (m : EuclideanSpace ℝ (Fin d)),
      MeasurableSet[prefixFiltration X hX k] {ω | m ∈ C k ω})
    (hC_width_meas : ∀ k (w : ℝ), MeasurableSet[prefixFiltration X hX k]
      {ω | Bornology.IsBounded (C k ω) ∧ Metric.diam (C k ω) ≤ w})
    (hC_cov : ∀ Q ∈ 𝒫₀, IsProbabilityMeasure Q → Integrable id Q →
      (P Q).real {ω | ∃ k ≥ 1, (∫ y, y ∂Q) ∉ C k ω} ≤ α)
    (hne : {w : ℝ | 0 < w ∧
      ∫⁻ ω, ENat.toENNReal (stoppingTimeWidthMulti C w ω) ∂(P P₀) ≤ (n : ℝ≥0∞)}.Nonempty) :
    klInfMultiInv P₀ 𝒫₀ (ENNReal.ofReal (lowerBoundRate n α)) ≤
      effectiveWidthMulti (P P₀) C n :=
  multivariate_lower_bound_2_of_rate hP₀ hP₀_int P X hX hP_iid hn hα0 hα1
    (lowerBoundRate_le_binaryKLDiv_div n hα0 (by linarith)) hC_meas hC_width_meas hC_cov hne

/-- Concrete specialization of `prop_multivariate-lower-bound-2` to the canonical coordinate
process on `ℕ → EuclideanSpace ℝ (Fin d)` under `Measure.infinitePi`. -/
theorem prop_multivariate_lower_bound_2_infinitePi {d : ℕ}
    {𝒫₀ : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P₀]
    (hP₀ : P₀ ∈ 𝒫₀) (hP₀_int : Integrable id P₀)
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {C : ℕ → (ℕ → EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    (hC_meas : ∀ k (m : EuclideanSpace ℝ (Fin d)),
      MeasurableSet[prefixFiltration (fun j (ω : ℕ → EuclideanSpace ℝ (Fin d)) ↦ ω j)
        measurable_pi_apply k] {ω | m ∈ C k ω})
    (hC_width_meas : ∀ k (w : ℝ),
      MeasurableSet[prefixFiltration (fun j (ω : ℕ → EuclideanSpace ℝ (Fin d)) ↦ ω j)
        measurable_pi_apply k] {ω | Bornology.IsBounded (C k ω) ∧ Metric.diam (C k ω) ≤ w})
    (hC_cov : ∀ Q ∈ 𝒫₀, IsProbabilityMeasure Q → Integrable id Q →
      (Measure.infinitePi (fun _ : ℕ ↦ Q)).real {ω | ∃ k ≥ 1, (∫ y, y ∂Q) ∉ C k ω} ≤ α)
    (hne : {w : ℝ | 0 < w ∧
      ∫⁻ ω, ENat.toENNReal (stoppingTimeWidthMulti C w ω)
        ∂(Measure.infinitePi (fun _ : ℕ ↦ P₀)) ≤ (n : ℝ≥0∞)}.Nonempty) :
    klInfMultiInv P₀ 𝒫₀ (ENNReal.ofReal (lowerBoundRate n α)) ≤
      effectiveWidthMulti (Measure.infinitePi (fun _ : ℕ ↦ P₀)) C n := by
  refine prop_multivariate_lower_bound_2 hP₀ hP₀_int
    (fun Q ↦ Measure.infinitePi (fun _ : ℕ ↦ Q)) (fun j ω ↦ ω j) measurable_pi_apply ?_
    hn hα0 hα1 hC_meas hC_width_meas hC_cov hne
  intro Q _ hQp _
  refine ⟨inferInstance, ?_, Measure.infinitePi_map_eval (fun _ : ℕ ↦ Q)⟩
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ Q) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)

end MultivariateCSLowerBound

end Papers.arxiv_2310_01547
