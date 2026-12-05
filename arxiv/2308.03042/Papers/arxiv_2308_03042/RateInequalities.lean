module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fardad Vakilipoor, Luca Barletta, Stefano
   Bregni, Maurizio Magarini, "Achievable Information Rate Analysis in Diffusive Channels with
   Memory and Markov Source", arXiv:2308.03042 (v1), https://arxiv.org/abs/2308.03042. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03042.JointWindowLaws

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Mutual Information Identities, Dominance Inequalities, and Errata Counterexamples

Proves the rigorous information-theoretic identities connecting the closed-form expressions of
Section 3 to canonical conditional mutual information on joint Markov/Bernoulli channel laws,
derives the scenario dominance and special-case theorems, and provides the compiling
counterexamples for the printed Eqs. (53) and (58) errata in Vakilipoor, Barletta, Bregni,
and Magarini, *Achievable Information Rate Analysis in Diffusive Channels with Memory and Markov
Source* (`arXiv:2308.03042v1`).

## Main declarations
- `miISIACorr_eq_condMutualInfo`, `miISIUCorr_eq_sub_condEntropy`,
  `miISIAInd_eq_condMutualInfo`, `miISIUInd_eq_mutualInfo`: exact equivalence between
  `miISIACorr`/`miISIUCorr`/`miISIAInd`/`miISIUInd` and conditional/unconditional mutual
  information on the joint single-letter window measure (`M ≥ 2` for correlated sources).
- `miISIU_le_miISIA_corr`, `miISIU_le_miISIA_ind`: ISI-aware dominance
  $I_{\mathrm{ISIU}} \le I_{\mathrm{ISIA}}$ (Eq. 46).
- `miISIACorr_eq_miISIAInd`, `miISIUCorr_eq_miISIUInd`: specialization of the correlated
  Markov source ($p = 1 - \lambda_0$, $q = \lambda_0$) to the independent source.
- `capISIUCorr_le_capISIACorr`, `capISIAInd_le_capISIACorr`, `capISIUInd_le_capISIUCorr`,
  `capISIUInd_le_capISIAInd`: capacity dominance inequalities across the four scenarios.
- `miISIAInd_eq_miISIUInd_of_no_isi`, `miISIACorr_eq_miISIUCorr_of_no_isi_ind`: zero-ISI
  collapse $I_{\mathrm{ISIA}} = I_{\mathrm{ISIU}}$ (large-$T_{\mathrm{sym}}$ regime).
- `miISIACorr_le_one`, `miISIUCorr_le_one`, `miISIAInd_le_one`, `miISIUInd_le_one`,
  `miISIACorr_nonneg`, `miISIUCorr_nonneg`, `miISIAInd_nonneg`, `miISIUInd_nonneg`:
  unit-interval bounds $0 \le I \le 1$ bit.
- `rawPrintedMiISIUInd_lt_miISIUInd`, `rawPrintedMiISIUCorr_lt_miISIUCorr`:
  compiling counterexamples showing that literal printed Eqs. (53) and (58) strictly under-report
  the true mutual information (vanishing to `0` while true MI is `1 - H₂(1/4) > 0`).

## Source correspondence
In `MAIN_double.tex` (`arXiv:2308.03042v1`):
- Section 3.1.1 (`\label{eq:I_ISIA_CRR}`, Eq. 45): `miISIACorr_eq_condMutualInfo`.
- Section 3.1.2 (`\label{eq:ISIA<ISIU}`, Eq. 46; `\label{eq:I_ISIU_CRR}`, Eq. 53):
  `miISIUCorr_eq_sub_condEntropy`, `miISIU_le_miISIA_corr`.
- Section 3.2 (`\label{eq:I_ISIA_IND}`, Eq. 57; `\label{eq:I_ISIU_IND}`, Eq. 58):
  `miISIAInd_eq_condMutualInfo`, `miISIUInd_eq_mutualInfo`, `miISIU_le_miISIA_ind`,
  `miISIACorr_eq_miISIAInd`, `miISIUCorr_eq_miISIUInd`.
- Section 4 (`\label{sec:simulation_results}`): `capISIUCorr_le_capISIACorr`,
  `capISIAInd_le_capISIACorr`, `capISIUInd_le_capISIUCorr`, `capISIUInd_le_capISIAInd`,
  `miISIAInd_eq_miISIUInd_of_no_isi`, `miISIACorr_eq_miISIUCorr_of_no_isi_ind`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2308_03042

/-! ### Exact Mutual Information Equivalences and ISI-Aware Dominance -/

private lemma condMutualInfoBits_eq_sub {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    condMutualInfoBits U V W P =
      condEntropyBits U W P - condEntropyBits U (fun z ↦ (W z, V z)) P := by
  rw [condMutualInfoBits_def, condEntropyBits_def, condEntropyBits_def,
    InformationTheory.condMutualInfoRVReal_eq_cond_sub
      (U := U) (V := V) (W := W) hU.aemeasurable hV.aemeasurable hW.aemeasurable]
  have hcomp : (fun ω : Ω ↦ (V ω, W ω)) =
      (MeasurableEquiv.prodComm : Z × Y ≃ᵐ Y × Z) ∘ (fun ω ↦ (W ω, V ω)) := by
    ext ω <;> rfl
  rw [hcomp, InformationTheory.condEntropyRVReal_comp_equiv_right
    (MeasurableEquiv.prodComm : Z × Y ≃ᵐ Y × Z)
    hU.aemeasurable (hW.prodMk hV).aemeasurable, sub_div]

private lemma condMutualInfoBits_nonneg {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    0 ≤ condMutualInfoBits U V W P := by
  rw [condMutualInfoBits_def]
  exact div_nonneg (InformationTheory.condMutualInfoRVReal_nonneg
    hU.aemeasurable hV.aemeasurable hW.aemeasurable) (Real.log_nonneg one_le_two)

private lemma mutualInfoBits_eq_sub {Ω X Y : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {U : Ω → X} {V : Ω → Y}
    (hU : Measurable U) (hV : Measurable V) :
    mutualInfoBits U V P = shannonEntropyBits U P - condEntropyBits U V P := by
  rw [mutualInfoBits_def, shannonEntropyBits_def, condEntropyBits_def,
    InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      (U := U) (V := V) hU.aemeasurable hV.aemeasurable, sub_div]

/-- Equivalence of `miISIACorr` with conditional mutual information
$I_2(S_i; \hat{S}_i \mid S_{i-M+1}^{i-1})$ on the stationary Markov-channel joint law (`M ≥ 2`). -/
theorem miISIACorr_eq_condMutualInfo {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {M : ℕ} (hM : 2 ≤ M)
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ)
    (hW : ∀ s b b', 0 ≤ W s b b')
    (hW1 : ∀ s b, ∑ b' : Bool, W s b b' = 1) :
    let P := jointWindowMeasure (markovSeqProb p q) (markovNextProb p q) W
      (markovSeqProb_nonneg hp0 hp1 hq0 hq1) (markovNextProb_nonneg hp0 hp1 hq0 hq1)
      hW (markovSeqProb_sum_one (M - 1)) (markovNextProb_sum_one p q) hW1
    miISIACorr p q W =
      condMutualInfoBits (fun z ↦ z.2.1) (fun z ↦ z.2.2) (fun z ↦ z.1) P := by
  intro P
  have h1 : condEntropyBits (fun z ↦ z.2.1) (fun z ↦ z.1) P = markovEntropyRate p q :=
    condEntropyBits_curr_given_past_corr hp0 hp1 hq0 hq1 hM W hW hW1
  have h2 := condEntropyBits_jointWindowMeasure_past_hat
    (markovSeqProb p q) (markovNextProb p q) W
    (markovSeqProb_nonneg hp0 hp1 hq0 hq1) (markovNextProb_nonneg hp0 hp1 hq0 hq1)
    hW (markovSeqProb_sum_one (M - 1)) (markovNextProb_sum_one p q) hW1
  have h3 := condMutualInfoBits_eq_sub P
    (U := fun z ↦ z.2.1) (V := fun z ↦ z.2.2) (W := fun z ↦ z.1)
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd) measurable_fst
  have hnn := condMutualInfoBits_nonneg P
    (U := fun z ↦ z.2.1) (V := fun z ↦ z.2.2) (W := fun z ↦ z.1)
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd) measurable_fst
  rw [h3, h1, h2] at hnn
  rw [miISIACorr_def, posPart_eq_self_of_nonneg hnn, h3, h1, h2]

/-- Exact characterization of `miISIUCorr` in terms of the stationary Markov entropy rate
$H_2(S_i \mid S_{i-1})$ and the ISI-unaware conditional entropy $H_2(S_i \mid \hat{S}_i)$
on `jointWindowMeasure` (Sec. 3.1.2, Eq. 53). -/
theorem miISIUCorr_eq_sub_condEntropy {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ)
    (hW : ∀ s b b', 0 ≤ W s b b')
    (hW1 : ∀ s b, ∑ b' : Bool, W s b b' = 1) :
    let P := jointWindowMeasure (markovSeqProb p q) (markovNextProb p q) W
      (markovSeqProb_nonneg hp0 hp1 hq0 hq1) (markovNextProb_nonneg hp0 hp1 hq0 hq1)
      hW (markovSeqProb_sum_one (M - 1)) (markovNextProb_sum_one p q) hW1
    miISIUCorr p q W =
      posPart (markovEntropyRate p q - condEntropyBits (fun z ↦ z.2.1) (fun z ↦ z.2.2) P) := by
  intro P
  have hhat := condEntropyBits_jointWindowMeasure_hat
    (markovSeqProb p q) (markovNextProb p q) W
    (markovSeqProb_nonneg hp0 hp1 hq0 hq1) (markovNextProb_nonneg hp0 hp1 hq0 hq1)
    hW (markovSeqProb_sum_one (M - 1)) (markovNextProb_sum_one p q) hW1
  change condEntropyBits (fun z ↦ z.2.1) (fun z ↦ z.2.2) P = _ at hhat
  rw [miISIUCorr_def, hhat]

/-- ISI-aware dominance for correlated Markov sources:
$I_{\mathrm{ISIU}}^{\mathrm{CRR}} \le I_{\mathrm{ISIA}}^{\mathrm{CRR}}$ (Eq. 46). -/
theorem miISIU_le_miISIA_corr {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {M : ℕ} (_hM : 2 ≤ M)
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ)
    (hW : ∀ s b b', 0 ≤ W s b b')
    (hW1 : ∀ s b, ∑ b' : Bool, W s b b' = 1) :
    miISIUCorr p q W ≤ miISIACorr p q W := by
  let P := jointWindowMeasure (markovSeqProb p q) (markovNextProb p q) W
    (markovSeqProb_nonneg hp0 hp1 hq0 hq1) (markovNextProb_nonneg hp0 hp1 hq0 hq1)
    hW (markovSeqProb_sum_one (M - 1)) (markovNextProb_sum_one p q) hW1
  have hpast := condEntropyBits_jointWindowMeasure_past_hat
    (markovSeqProb p q) (markovNextProb p q) W
    (markovSeqProb_nonneg hp0 hp1 hq0 hq1) (markovNextProb_nonneg hp0 hp1 hq0 hq1)
    hW (markovSeqProb_sum_one (M - 1)) (markovNextProb_sum_one p q) hW1
  have hhat := condEntropyBits_jointWindowMeasure_hat
    (markovSeqProb p q) (markovNextProb p q) W
    (markovSeqProb_nonneg hp0 hp1 hq0 hq1) (markovNextProb_nonneg hp0 hp1 hq0 hq1)
    hW (markovSeqProb_sum_one (M - 1)) (markovNextProb_sum_one p q) hW1
  have hle : condEntropyBits (fun z ↦ z.2.1) (fun z ↦ (z.1, z.2.2)) P ≤
      condEntropyBits (fun z ↦ z.2.1) (fun z ↦ z.2.2) P :=
    condEntropyBits_le_of_factor
      (measurable_fst.comp measurable_snd)
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      measurable_snd rfl
  rw [hpast, hhat] at hle
  rw [miISIUCorr_def, miISIACorr_def]
  exact posPart_mono (sub_le_sub_left hle _)

private def indWindowMeasure {lam0 : ℝ} (h0 : 0 ≤ lam0) (h1 : lam0 ≤ 1) {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ)
    (hW : ∀ s b b', 0 ≤ W s b b') (hW1 : ∀ s b, ∑ b' : Bool, W s b b' = 1) :
    Measure ((Fin (M - 1) → Bool) × Bool × Bool) :=
  jointWindowMeasure (indSeqProb lam0) (fun _ b ↦ if b then 1 - lam0 else lam0) W
    (indSeqProb_nonneg h0 h1)
    (fun _ b ↦ by cases b <;> dsimp <;> linarith)
    hW (indSeqProb_sum_one lam0 (M - 1))
    (fun _ ↦ by simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; ring) hW1

private instance instIsProbabilityMeasure_indWindowMeasure {lam0 : ℝ}
    (h0 : 0 ≤ lam0) (h1 : lam0 ≤ 1) {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ)
    (hW : ∀ s b b', 0 ≤ W s b b') (hW1 : ∀ s b, ∑ b' : Bool, W s b b' = 1) :
    IsProbabilityMeasure (indWindowMeasure h0 h1 W hW hW1) := by
  unfold indWindowMeasure
  infer_instance

private lemma ind_past_hat_condEntropy {lam0 : ℝ}
    (h0 : 0 ≤ lam0) (h1 : lam0 ≤ 1) {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ)
    (hW : ∀ s b b', 0 ≤ W s b b')
    (hW1 : ∀ s b, ∑ b' : Bool, W s b b' = 1) :
    condEntropyBits (fun z ↦ z.2.1) (fun z ↦ (z.1, z.2.2))
      (indWindowMeasure h0 h1 W hW hW1) =
      ∑ sPast : Fin (M - 1) → Bool, ∑ sHat : Bool,
        let pCurr : Bool → ℝ := fun b ↦ if b then 1 - lam0 else lam0
        let denom := ∑ x : Bool, pCurr x * W sPast x sHat
        (indSeqProb lam0 sPast * denom) *
          ∑ sCurr : Bool, negMulLog2 ((pCurr sCurr * W sPast sCurr sHat) / denom) := by
  have h2 := condEntropyBits_jointWindowMeasure_past_hat
    (indSeqProb lam0) (fun _ b ↦ if b then 1 - lam0 else lam0) W
    (indSeqProb_nonneg h0 h1)
    (fun _ b ↦ by cases b <;> dsimp <;> linarith)
    hW (indSeqProb_sum_one lam0 (M - 1))
    (fun _ ↦ by simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; ring) hW1
  rw [indWindowMeasure, h2]
  refine Finset.sum_congr rfl fun sPast _ ↦ Finset.sum_congr rfl fun sHat _ ↦ ?_
  simp [mul_comm, mul_assoc]

private lemma ind_hat_condEntropy {lam0 : ℝ}
    (h0 : 0 ≤ lam0) (h1 : lam0 ≤ 1) {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ)
    (hW : ∀ s b b', 0 ≤ W s b b')
    (hW1 : ∀ s b, ∑ b' : Bool, W s b b' = 1) :
    condEntropyBits (fun z ↦ z.2.1) (fun z ↦ z.2.2)
      (indWindowMeasure h0 h1 W hW hW1) =
      ∑ sCurr : Bool, ∑ sHat : Bool,
        let pCurr : Bool → ℝ := fun b ↦ if b then 1 - lam0 else lam0
        let num := ∑ sPast : Fin (M - 1) → Bool,
          indSeqProb lam0 sPast * pCurr sCurr * W sPast sCurr sHat
        let den := ∑ x : Bool, ∑ sPast : Fin (M - 1) → Bool,
          indSeqProb lam0 sPast * pCurr x * W sPast x sHat
        num * (-Real.log (num / den) / Real.log 2) := by
  have hhat := condEntropyBits_jointWindowMeasure_hat
    (indSeqProb lam0) (fun _ b ↦ if b then 1 - lam0 else lam0) W
    (indSeqProb_nonneg h0 h1)
    (fun _ b ↦ by cases b <;> dsimp <;> linarith)
    hW (indSeqProb_sum_one lam0 (M - 1))
    (fun _ ↦ by simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; ring) hW1
  rw [indWindowMeasure, hhat]
  refine Finset.sum_congr rfl fun sCurr _ ↦ Finset.sum_congr rfl fun sHat _ ↦ ?_
  simp [mul_comm, mul_left_comm]

/-- Equivalence of `miISIAInd` with conditional mutual information
$I_2(S_i; \hat{S}_i \mid S_{i-M+1}^{i-1})$ on the independent Bernoulli-channel joint law. -/
theorem miISIAInd_eq_condMutualInfo {lam0 : ℝ}
    (h0 : 0 ≤ lam0) (h1 : lam0 ≤ 1)
    {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ)
    (hW : ∀ s b b', 0 ≤ W s b b')
    (hW1 : ∀ s b, ∑ b' : Bool, W s b b' = 1) :
    let piNext : (Fin (M - 1) → Bool) → Bool → ℝ := fun _ b ↦ if b then 1 - lam0 else lam0
    let P := jointWindowMeasure (indSeqProb lam0) piNext W
      (indSeqProb_nonneg h0 h1)
      (fun _ b ↦ by cases b <;> simp [piNext] <;> linarith)
      hW (indSeqProb_sum_one lam0 (M - 1))
      (fun _ ↦ by simp [piNext]) hW1
    miISIAInd lam0 W =
      condMutualInfoBits (fun z ↦ z.2.1) (fun z ↦ z.2.2) (fun z ↦ z.1) P := by
  intro piNext P
  obtain ⟨hCond, _⟩ := condEntropyBits_curr_given_past_ind h0 h1 W hW hW1
  have h2' : condEntropyBits (fun z ↦ z.2.1) (fun z ↦ (z.1, z.2.2)) P =
      ∑ sPast : Fin (M - 1) → Bool, ∑ sHat : Bool,
        let denom := ∑ x : Bool, piNext sPast x * W sPast x sHat
        (indSeqProb lam0 sPast * denom) *
          ∑ sCurr : Bool, negMulLog2 ((piNext sPast sCurr * W sPast sCurr sHat) / denom) :=
    ind_past_hat_condEntropy h0 h1 W hW hW1
  have h3 := condMutualInfoBits_eq_sub P
    (U := fun z ↦ z.2.1) (V := fun z ↦ z.2.2) (W := fun z ↦ z.1)
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd) measurable_fst
  have hnn := condMutualInfoBits_nonneg P
    (U := fun z ↦ z.2.1) (V := fun z ↦ z.2.2) (W := fun z ↦ z.1)
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd) measurable_fst
  rw [h3, hCond, h2'] at hnn
  rw [miISIAInd_def, posPart_eq_self_of_nonneg hnn, h3, hCond, h2']

/-- Equivalence of `miISIUInd` with mutual information $I_2(S_i; \hat{S}_i)$
on the independent Bernoulli-channel joint law. -/
theorem miISIUInd_eq_mutualInfo {lam0 : ℝ}
    (h0 : 0 ≤ lam0) (h1 : lam0 ≤ 1)
    {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ)
    (hW : ∀ s b b', 0 ≤ W s b b')
    (hW1 : ∀ s b, ∑ b' : Bool, W s b b' = 1) :
    let piNext : (Fin (M - 1) → Bool) → Bool → ℝ := fun _ b ↦ if b then 1 - lam0 else lam0
    let P := jointWindowMeasure (indSeqProb lam0) piNext W
      (indSeqProb_nonneg h0 h1)
      (fun _ b ↦ by cases b <;> simp [piNext] <;> linarith)
      hW (indSeqProb_sum_one lam0 (M - 1))
      (fun _ ↦ by simp [piNext]) hW1
    miISIUInd lam0 W = mutualInfoBits (fun z ↦ z.2.1) (fun z ↦ z.2.2) P := by
  intro piNext P
  obtain ⟨_, hShan⟩ := condEntropyBits_curr_given_past_ind h0 h1 W hW hW1
  have hhat' : condEntropyBits (fun z ↦ z.2.1) (fun z ↦ z.2.2) P =
      ∑ sCurr : Bool, ∑ sHat : Bool,
        let num := ∑ sPast : Fin (M - 1) → Bool,
          indSeqProb lam0 sPast * piNext sPast sCurr * W sPast sCurr sHat
        let den := ∑ x : Bool, ∑ sPast : Fin (M - 1) → Bool,
          indSeqProb lam0 sPast * piNext sPast x * W sPast x sHat
        num * (-Real.log (num / den) / Real.log 2) :=
    ind_hat_condEntropy h0 h1 W hW hW1
  have hmi := mutualInfoBits_eq_sub P
    (U := fun z ↦ z.2.1) (V := fun z ↦ z.2.2)
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  have hnn : 0 ≤ mutualInfoBits (fun z ↦ z.2.1) (fun z ↦ z.2.2) P := by
    rw [mutualInfoBits_def]
    exact div_nonneg ENNReal.toReal_nonneg (Real.log_nonneg one_le_two)
  rw [hmi, hShan, hhat'] at hnn
  rw [miISIUInd_def, posPart_eq_self_of_nonneg hnn, hmi, hShan, hhat']

/-- ISI-aware dominance for independent sources: $I_{\mathrm{ISIU}}^{\mathrm{IND}} \le
I_{\mathrm{ISIA}}^{\mathrm{IND}}$ (Eq. 46). -/
theorem miISIU_le_miISIA_ind {lam0 : ℝ}
    (h0 : 0 ≤ lam0) (h1 : lam0 ≤ 1)
    {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ)
    (hW : ∀ s b b', 0 ≤ W s b b')
    (hW1 : ∀ s b, ∑ b' : Bool, W s b b' = 1) :
    miISIUInd lam0 W ≤ miISIAInd lam0 W := by
  have hpast := ind_past_hat_condEntropy h0 h1 W hW hW1
  have hhat := ind_hat_condEntropy h0 h1 W hW hW1
  have hle : condEntropyBits (fun z ↦ z.2.1) (fun z ↦ (z.1, z.2.2))
      (indWindowMeasure h0 h1 W hW hW1) ≤
      condEntropyBits (fun z ↦ z.2.1) (fun z ↦ z.2.2)
        (indWindowMeasure h0 h1 W hW hW1) :=
    condEntropyBits_le_of_factor
      (measurable_fst.comp measurable_snd)
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      measurable_snd rfl
  rw [hpast, hhat] at hle
  rw [miISIUInd_def, miISIAInd_def]
  exact posPart_mono (sub_le_sub_left hle _)

/-! ### Specialization of Markov Source to Independent Source and Boundedness -/

private lemma markovStatProb_ind (lam0 : ℝ) (s : Bool) :
    markovStatProb (1 - lam0) lam0 s = if s then 1 - lam0 else lam0 := by
  have hsum : (1 - lam0) + lam0 = 1 := by ring
  cases s <;> simp [markovStatProb_def, markovStatProbZero_def, markovStatProbOne_def, hsum]

private lemma markovTransProb_ind (lam0 : ℝ) (sPrev sCurr : Bool) :
    markovTransProb (1 - lam0) lam0 sPrev sCurr = if sCurr then 1 - lam0 else lam0 := by
  cases sPrev <;> cases sCurr <;> simp [markovTransProb_def]

private lemma markovNextProb_ind (lam0 : ℝ) {M : ℕ}
    (sPast : Fin (M - 1) → Bool) (sCurr : Bool) :
    markovNextProb (1 - lam0) lam0 sPast sCurr = if sCurr then 1 - lam0 else lam0 := by
  by_cases hM : 2 ≤ M <;>
    simp [markovNextProb_def, hM, markovTransProb_ind, markovStatProb_ind]

private lemma markovSeqProb_ind (lam0 : ℝ) {k : ℕ} (s : Fin k → Bool) :
    markovSeqProb (1 - lam0) lam0 s = indSeqProb lam0 s := by
  induction k with
  | zero =>
    simp [markovSeqProb_zero, indSeqProb_def, hammingWeight_def]
  | succ m ih =>
    cases m with
    | zero =>
      rw [markovSeqProb_succ, indSeqProb_def]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, markovStatProb_ind]
      rw [hammingWeight_def, Finset.card_filter, Fin.sum_univ_one]
      cases h0 : s 0 <;> simp
    | succ r =>
      let s0 : Fin (r + 1) → Bool := fun i ↦ s i.castSucc
      have hs' : s = Fin.snoc s0 (s (Fin.last (r + 1))) := by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ by simp [s0]) i
        simp
      have hstep_mkv :
          markovSeqProb (1 - lam0) lam0 (Fin.snoc s0 (s (Fin.last (r + 1)))) =
            markovSeqProb (1 - lam0) lam0 s0 *
              markovTransProb (1 - lam0) lam0 (s0 (Fin.last r)) (s (Fin.last (r + 1))) := by
        rw [markovSeqProb_succ, markovSeqProb_succ, Fin.prod_univ_castSucc]
        have h0 : (0 : Fin (r + 2)) = (0 : Fin (r + 1)).castSucc := rfl
        simp only [h0, Fin.succ_castSucc, Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]
        ring
      have hstep_ind :
          indSeqProb lam0 (Fin.snoc s0 (s (Fin.last (r + 1)))) =
            indSeqProb lam0 s0 * (if s (Fin.last (r + 1)) then 1 - lam0 else lam0) := by
        rw [indSeqProb_def, indSeqProb_def, hammingWeight_snoc]
        have hw : hammingWeight s0 ≤ r + 1 := hammingWeight_le s0
        cases s (Fin.last (r + 1))
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          have hexp : r + 1 + 1 - hammingWeight s0 = (r + 1 - hammingWeight s0) + 1 := by omega
          rw [hexp, pow_succ]
          ring
        · simp only [↓reduceIte]
          have hexp : r + 1 + 1 - (hammingWeight s0 + 1) = r + 1 - hammingWeight s0 := by omega
          rw [hexp, pow_succ]
          ring
      conv_lhs => rw [hs']
      conv_rhs => rw [hs']
      rw [hstep_mkv, hstep_ind, ih s0, markovTransProb_ind]

private lemma markovEntropyRate_ind (lam0 : ℝ) :
    markovEntropyRate (1 - lam0) lam0 = binEntropy2 lam0 := by
  rw [markovEntropyRate_def, markovStatProbZero_def, markovStatProbOne_def]
  have hsum : (1 - lam0) + lam0 = 1 := by ring
  simp only [hsum, one_ne_zero, ↓reduceIte, div_one]
  rw [binEntropy2_one_sub]
  ring

/-- Exact reduction of `miISIACorr` at $(p, q) = (1 - \lambda_0, \lambda_0)$ to `miISIAInd`. -/
theorem miISIACorr_eq_miISIAInd (lam0 : ℝ) {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ) :
    miISIACorr (1 - lam0) lam0 W = miISIAInd lam0 W := by
  rw [miISIACorr_def, miISIAInd_def, markovEntropyRate_ind]
  simp_rw [markovSeqProb_ind, markovNextProb_ind, mul_comm (W _ _ _)]
  simp_rw [mul_comm _ (indSeqProb lam0 _)]

/-- Exact reduction of `miISIUCorr` at $(p, q) = (1 - \lambda_0, \lambda_0)$ to `miISIUInd`. -/
theorem miISIUCorr_eq_miISIUInd (lam0 : ℝ) {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ) :
    miISIUCorr (1 - lam0) lam0 W = miISIUInd lam0 W := by
  rw [miISIUCorr_def, miISIUInd_def, markovEntropyRate_ind]
  simp_rw [markovSeqProb_ind, markovNextProb_ind]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun sCurr _ ↦ Finset.sum_congr rfl fun sHat _ ↦ ?_
  have hnum :
      (∑ sPast : Fin (M - 1) → Bool,
        W sPast sCurr sHat * indSeqProb lam0 sPast * (if sCurr then 1 - lam0 else lam0)) =
      ∑ sPast : Fin (M - 1) → Bool,
        indSeqProb lam0 sPast * (if sCurr then 1 - lam0 else lam0) * W sPast sCurr sHat := by
    refine Finset.sum_congr rfl fun sPast _ ↦ by ring
  have hden :
      (∑ x : Bool, ∑ sPast : Fin (M - 1) → Bool,
        W sPast x sHat * indSeqProb lam0 sPast * (if x then 1 - lam0 else lam0)) =
      ∑ x : Bool, ∑ sPast : Fin (M - 1) → Bool,
        indSeqProb lam0 sPast * (if x then 1 - lam0 else lam0) * W sPast x sHat := by
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun sPast _ ↦ by ring
  rw [hnum, hden]

/-- Non-negativity of `miISIACorr`. -/
theorem miISIACorr_nonneg (p q : ℝ) {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ) : 0 ≤ miISIACorr p q W := by
  rw [miISIACorr_def]; exact posPart_nonneg _

/-- Non-negativity of `miISIUCorr`. -/
theorem miISIUCorr_nonneg (p q : ℝ) {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ) : 0 ≤ miISIUCorr p q W := by
  rw [miISIUCorr_def]; exact posPart_nonneg _

/-- Non-negativity of `miISIAInd`. -/
theorem miISIAInd_nonneg (lam0 : ℝ) {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ) : 0 ≤ miISIAInd lam0 W := by
  rw [miISIAInd_def]; exact posPart_nonneg _

/-- Non-negativity of `miISIUInd`. -/
theorem miISIUInd_nonneg (lam0 : ℝ) {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ) : 0 ≤ miISIUInd lam0 W := by
  rw [miISIUInd_def]; exact posPart_nonneg _

private lemma condMutualInfoBits_le_condEntropyBits {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    condMutualInfoBits U V W P ≤ condEntropyBits U W P := by
  rw [condMutualInfoBits_eq_sub P hU hV hW, condEntropyBits_def]
  have hnn : 0 ≤ condEntropyBits U (fun z ↦ (W z, V z)) P := by
    rw [condEntropyBits_def]
    exact div_nonneg (InformationTheory.condEntropyRVReal_nonneg U (fun z ↦ (W z, V z)) P)
      (Real.log_nonneg one_le_two)
  linarith

/-- Upper bound $I_{\mathrm{ISIA}}^{\mathrm{CRR}} \le 1$ bit for $p, q \in [0, 1]$ and
stochastic $W$. -/
theorem miISIACorr_le_one {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {M : ℕ} (hM : 2 ≤ M)
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ)
    (hW : ∀ s b b', 0 ≤ W s b b')
    (hW1 : ∀ s b, ∑ b' : Bool, W s b b' = 1) :
    miISIACorr p q W ≤ 1 := by
  rw [miISIACorr_eq_condMutualInfo hp0 hp1 hq0 hq1 hM W hW hW1]
  refine (condMutualInfoBits_le_condEntropyBits _
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
    measurable_fst).trans ?_
  have h1 := condEntropyBits_curr_given_past_corr hp0 hp1 hq0 hq1 hM W hW hW1
  exact h1.le.trans (markovEntropyRate_le_one hp0 hq0)

/-- Upper bound $I_{\mathrm{ISIU}}^{\mathrm{CRR}} \le 1$ bit for $p, q \in [0, 1]$ and
stochastic $W$. -/
theorem miISIUCorr_le_one {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {M : ℕ} (hM : 2 ≤ M)
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ)
    (hW : ∀ s b b', 0 ≤ W s b b')
    (hW1 : ∀ s b, ∑ b' : Bool, W s b b' = 1) :
    miISIUCorr p q W ≤ 1 :=
  (miISIU_le_miISIA_corr hp0 hp1 hq0 hq1 hM W hW hW1).trans
    (miISIACorr_le_one hp0 hp1 hq0 hq1 hM W hW hW1)

/-- Upper bound $I_{\mathrm{ISIA}}^{\mathrm{IND}} \le 1$ bit for $\lambda_0 \in [0, 1]$ and
stochastic $W$. -/
theorem miISIAInd_le_one {lam0 : ℝ} (h0 : 0 ≤ lam0) (h1 : lam0 ≤ 1)
    {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ)
    (hW : ∀ s b b', 0 ≤ W s b b')
    (hW1 : ∀ s b, ∑ b' : Bool, W s b b' = 1) :
    miISIAInd lam0 W ≤ 1 := by
  rw [miISIAInd_eq_condMutualInfo h0 h1 W hW hW1]
  refine (condMutualInfoBits_le_condEntropyBits _
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
    measurable_fst).trans ?_
  obtain ⟨hCond, _⟩ := condEntropyBits_curr_given_past_ind h0 h1 W hW hW1
  exact hCond.le.trans (binEntropy2_le_one lam0)

/-- Upper bound $I_{\mathrm{ISIU}}^{\mathrm{IND}} \le 1$ bit for $\lambda_0 \in [0, 1]$ and
stochastic $W$. -/
theorem miISIUInd_le_one {lam0 : ℝ} (h0 : 0 ≤ lam0) (h1 : lam0 ≤ 1)
    {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ)
    (hW : ∀ s b b', 0 ≤ W s b b')
    (hW1 : ∀ s b, ∑ b' : Bool, W s b b' = 1) :
    miISIUInd lam0 W ≤ 1 :=
  (miISIU_le_miISIA_ind h0 h1 W hW hW1).trans (miISIAInd_le_one h0 h1 W hW hW1)

/-! ### Capacity Dominance, Zero-ISI Collapse, and Errata Counterexamples -/

/-- Capacity dominance: $C_{\mathrm{ISIU}}^{\mathrm{CRR}} \le C_{\mathrm{ISIA}}^{\mathrm{CRR}}$
for $M \ge 2$ and $T_{\mathrm{sym}} > 0$. -/
theorem capISIUCorr_le_capISIACorr {N_T μ_E σ_E_sq T_sym : ℝ} (hT : 0 < T_sym)
    (h : ℕ → ℝ) {M : ℕ} (hM : 2 ≤ M) :
    capISIUCorr N_T μ_E σ_E_sq T_sym h M ≤ capISIACorr N_T μ_E σ_E_sq T_sym h M := by
  rw [capISIUCorr_def, capISIACorr_def]
  have hne : { r : ℝ | ∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ Set.Icc (0 : ℝ) 1, ∃ τ : ℝ,
      r = achievableInfoRate
        (miISIUCorr p q (channelTransProb τ N_T μ_E σ_E_sq h (M := M))) T_sym }.Nonempty :=
    ⟨_, 0, left_mem_Icc.mpr zero_le_one, 0, left_mem_Icc.mpr zero_le_one, 0, rfl⟩
  have hbdd : BddAbove { r : ℝ | ∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ Set.Icc (0 : ℝ) 1, ∃ τ : ℝ,
      r = achievableInfoRate
        (miISIACorr p q (channelTransProb τ N_T μ_E σ_E_sq h (M := M))) T_sym } := by
    refine ⟨1 / T_sym, ?_⟩
    rintro r ⟨p, ⟨hp0, hp1⟩, q, ⟨hq0, hq1⟩, τ, rfl⟩
    rw [achievableInfoRate_def]
    refine div_le_div_of_nonneg_right ?_ hT.le
    exact miISIACorr_le_one hp0 hp1 hq0 hq1 hM _
      (fun s b b' ↦ (channelTransProb_pos τ N_T μ_E σ_E_sq h s b b').le)
      (fun s b ↦ channelTransProb_sum_one τ N_T μ_E σ_E_sq h s b)
  refine csSup_le hne ?_
  rintro r ⟨p, ⟨hp0, hp1⟩, q, ⟨hq0, hq1⟩, τ, rfl⟩
  have hle :
      achievableInfoRate (miISIUCorr p q (channelTransProb τ N_T μ_E σ_E_sq h (M := M))) T_sym ≤
      achievableInfoRate (miISIACorr p q (channelTransProb τ N_T μ_E σ_E_sq h (M := M))) T_sym := by
    rw [achievableInfoRate_def, achievableInfoRate_def]
    refine div_le_div_of_nonneg_right ?_ hT.le
    exact miISIU_le_miISIA_corr hp0 hp1 hq0 hq1 hM _
      (fun s b b' ↦ (channelTransProb_pos τ N_T μ_E σ_E_sq h s b b').le)
      (fun s b ↦ channelTransProb_sum_one τ N_T μ_E σ_E_sq h s b)
  exact hle.trans (le_csSup hbdd ⟨p, ⟨hp0, hp1⟩, q, ⟨hq0, hq1⟩, τ, rfl⟩)

/-- Capacity dominance: $C_{\mathrm{ISIA}}^{\mathrm{IND}} \le C_{\mathrm{ISIA}}^{\mathrm{CRR}}$
for $M \ge 2$ and $T_{\mathrm{sym}} > 0$. -/
theorem capISIAInd_le_capISIACorr {N_T μ_E σ_E_sq T_sym : ℝ} (hT : 0 < T_sym)
    (h : ℕ → ℝ) {M : ℕ} (hM : 2 ≤ M) :
    capISIAInd N_T μ_E σ_E_sq T_sym h M ≤ capISIACorr N_T μ_E σ_E_sq T_sym h M := by
  rw [capISIAInd_def, capISIACorr_def]
  have hne : { r : ℝ | ∃ lam0 ∈ Set.Icc (0 : ℝ) 1, ∃ τ : ℝ,
      r = achievableInfoRate
        (miISIAInd lam0 (channelTransProb τ N_T μ_E σ_E_sq h (M := M))) T_sym }.Nonempty :=
    ⟨_, 0, left_mem_Icc.mpr zero_le_one, 0, rfl⟩
  have hbdd : BddAbove { r : ℝ | ∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ Set.Icc (0 : ℝ) 1, ∃ τ : ℝ,
      r = achievableInfoRate
        (miISIACorr p q (channelTransProb τ N_T μ_E σ_E_sq h (M := M))) T_sym } := by
    refine ⟨1 / T_sym, ?_⟩
    rintro r ⟨p, ⟨hp0, hp1⟩, q, ⟨hq0, hq1⟩, τ, rfl⟩
    rw [achievableInfoRate_def]
    refine div_le_div_of_nonneg_right ?_ hT.le
    exact miISIACorr_le_one hp0 hp1 hq0 hq1 hM _
      (fun s b b' ↦ (channelTransProb_pos τ N_T μ_E σ_E_sq h s b b').le)
      (fun s b ↦ channelTransProb_sum_one τ N_T μ_E σ_E_sq h s b)
  refine csSup_le hne ?_
  rintro r ⟨lam0, ⟨h0, h1⟩, τ, rfl⟩
  refine le_csSup hbdd ⟨1 - lam0, ⟨sub_nonneg.mpr h1, sub_le_self _ h0⟩,
    lam0, ⟨h0, h1⟩, τ, ?_⟩
  rw [miISIACorr_eq_miISIAInd]

/-- Capacity dominance: $C_{\mathrm{ISIU}}^{\mathrm{IND}} \le C_{\mathrm{ISIU}}^{\mathrm{CRR}}$
for $M \ge 2$ and $T_{\mathrm{sym}} > 0$. -/
theorem capISIUInd_le_capISIUCorr {N_T μ_E σ_E_sq T_sym : ℝ} (hT : 0 < T_sym)
    (h : ℕ → ℝ) {M : ℕ} (hM : 2 ≤ M) :
    capISIUInd N_T μ_E σ_E_sq T_sym h M ≤ capISIUCorr N_T μ_E σ_E_sq T_sym h M := by
  rw [capISIUInd_def, capISIUCorr_def]
  have hne : { r : ℝ | ∃ lam0 ∈ Set.Icc (0 : ℝ) 1, ∃ τ : ℝ,
      r = achievableInfoRate
        (miISIUInd lam0 (channelTransProb τ N_T μ_E σ_E_sq h (M := M))) T_sym }.Nonempty :=
    ⟨_, 0, left_mem_Icc.mpr zero_le_one, 0, rfl⟩
  have hbdd : BddAbove { r : ℝ | ∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ Set.Icc (0 : ℝ) 1, ∃ τ : ℝ,
      r = achievableInfoRate
        (miISIUCorr p q (channelTransProb τ N_T μ_E σ_E_sq h (M := M))) T_sym } := by
    refine ⟨1 / T_sym, ?_⟩
    rintro r ⟨p, ⟨hp0, hp1⟩, q, ⟨hq0, hq1⟩, τ, rfl⟩
    rw [achievableInfoRate_def]
    refine div_le_div_of_nonneg_right ?_ hT.le
    exact miISIUCorr_le_one hp0 hp1 hq0 hq1 hM _
      (fun s b b' ↦ (channelTransProb_pos τ N_T μ_E σ_E_sq h s b b').le)
      (fun s b ↦ channelTransProb_sum_one τ N_T μ_E σ_E_sq h s b)
  refine csSup_le hne ?_
  rintro r ⟨lam0, ⟨h0, h1⟩, τ, rfl⟩
  refine le_csSup hbdd ⟨1 - lam0, ⟨sub_nonneg.mpr h1, sub_le_self _ h0⟩,
    lam0, ⟨h0, h1⟩, τ, ?_⟩
  rw [miISIUCorr_eq_miISIUInd]

/-- Capacity dominance: $C_{\mathrm{ISIU}}^{\mathrm{IND}} \le C_{\mathrm{ISIA}}^{\mathrm{IND}}$
for $T_{\mathrm{sym}} > 0$. -/
theorem capISIUInd_le_capISIAInd {N_T μ_E σ_E_sq T_sym : ℝ} (hT : 0 < T_sym)
    (h : ℕ → ℝ) (M : ℕ) :
    capISIUInd N_T μ_E σ_E_sq T_sym h M ≤ capISIAInd N_T μ_E σ_E_sq T_sym h M := by
  rw [capISIUInd_def, capISIAInd_def]
  have hne : { r : ℝ | ∃ lam0 ∈ Set.Icc (0 : ℝ) 1, ∃ τ : ℝ,
      r = achievableInfoRate
        (miISIUInd lam0 (channelTransProb τ N_T μ_E σ_E_sq h (M := M))) T_sym }.Nonempty :=
    ⟨_, 0, left_mem_Icc.mpr zero_le_one, 0, rfl⟩
  have hbdd : BddAbove { r : ℝ | ∃ lam0 ∈ Set.Icc (0 : ℝ) 1, ∃ τ : ℝ,
      r = achievableInfoRate
        (miISIAInd lam0 (channelTransProb τ N_T μ_E σ_E_sq h (M := M))) T_sym } := by
    refine ⟨1 / T_sym, ?_⟩
    rintro r ⟨lam0, ⟨h0, h1⟩, τ, rfl⟩
    rw [achievableInfoRate_def]
    refine div_le_div_of_nonneg_right ?_ hT.le
    exact miISIAInd_le_one h0 h1 _
      (fun s b b' ↦ (channelTransProb_pos τ N_T μ_E σ_E_sq h s b b').le)
      (fun s b ↦ channelTransProb_sum_one τ N_T μ_E σ_E_sq h s b)
  refine csSup_le hne ?_
  rintro r ⟨lam0, ⟨h0, h1⟩, τ, rfl⟩
  have hle :
      achievableInfoRate (miISIUInd lam0 (channelTransProb τ N_T μ_E σ_E_sq h (M := M))) T_sym ≤
      achievableInfoRate (miISIAInd lam0 (channelTransProb τ N_T μ_E σ_E_sq h (M := M))) T_sym := by
    rw [achievableInfoRate_def, achievableInfoRate_def]
    refine div_le_div_of_nonneg_right ?_ hT.le
    exact miISIU_le_miISIA_ind h0 h1 _
      (fun s b b' ↦ (channelTransProb_pos τ N_T μ_E σ_E_sq h s b b').le)
      (fun s b ↦ channelTransProb_sum_one τ N_T μ_E σ_E_sq h s b)
  exact hle.trans (le_csSup hbdd ⟨lam0, ⟨h0, h1⟩, τ, rfl⟩)

/-- Zero-ISI collapse for independent sources: when the channel kernel
$W(s_{\mathrm{past}}, s, \hat{s}) = W_0(s, \hat{s})$ has no ISI dependence on past symbols
(large-$T_{\mathrm{sym}}$ regime),
$I_{\mathrm{ISIA}}^{\mathrm{IND}} = I_{\mathrm{ISIU}}^{\mathrm{IND}}$. -/
theorem miISIAInd_eq_miISIUInd_of_no_isi (lam0 : ℝ) {M : ℕ}
    (W0 : Bool → Bool → ℝ) (h0 : 0 ≤ lam0) (h1 : lam0 ≤ 1)
    (hW : ∀ b b', 0 ≤ W0 b b') :
    let W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ := fun _ ↦ W0
    miISIAInd lam0 W = miISIUInd lam0 W := by
  intro W
  rw [miISIAInd_def, miISIUInd_def]
  congr 1
  congr 1
  let pCurr : Bool → ℝ := fun b ↦ if b then 1 - lam0 else lam0
  have hpCurr_nn : ∀ b, 0 ≤ pCurr b := fun b ↦ by cases b <;> simp [pCurr] <;> linarith
  have hL :
      (∑ sPast : Fin (M - 1) → Bool, ∑ sHat : Bool,
        (indSeqProb lam0 sPast * ∑ x : Bool, pCurr x * W0 x sHat) *
          ∑ sCurr : Bool, negMulLog2 ((pCurr sCurr * W0 sCurr sHat) /
            ∑ x : Bool, pCurr x * W0 x sHat)) =
      ∑ sHat : Bool,
        (∑ x : Bool, pCurr x * W0 x sHat) *
          ∑ sCurr : Bool, negMulLog2 ((pCurr sCurr * W0 sCurr sHat) /
            ∑ x : Bool, pCurr x * W0 x sHat) := by
    have hfac : ∀ sPast : Fin (M - 1) → Bool,
        (∑ sHat : Bool,
          (indSeqProb lam0 sPast * ∑ x : Bool, pCurr x * W0 x sHat) *
            ∑ sCurr : Bool, negMulLog2 ((pCurr sCurr * W0 sCurr sHat) /
              ∑ x : Bool, pCurr x * W0 x sHat)) =
        indSeqProb lam0 sPast *
          ∑ sHat : Bool, (∑ x : Bool, pCurr x * W0 x sHat) *
            ∑ sCurr : Bool, negMulLog2 ((pCurr sCurr * W0 sCurr sHat) /
              ∑ x : Bool, pCurr x * W0 x sHat) := by
      intro sPast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun sHat _ ↦ by ring
    simp_rw [hfac, ← Finset.sum_mul, indSeqProb_sum_one, one_mul]
  have hR :
      (∑ sCurr : Bool, ∑ sHat : Bool,
        (∑ sPast : Fin (M - 1) → Bool, indSeqProb lam0 sPast * pCurr sCurr * W0 sCurr sHat) *
          (-Real.log ((∑ sPast : Fin (M - 1) → Bool,
              indSeqProb lam0 sPast * pCurr sCurr * W0 sCurr sHat) /
            (∑ x : Bool, ∑ sPast : Fin (M - 1) → Bool,
              indSeqProb lam0 sPast * pCurr x * W0 x sHat)) / Real.log 2)) =
      ∑ sHat : Bool,
        (∑ x : Bool, pCurr x * W0 x sHat) *
          ∑ sCurr : Bool, negMulLog2 ((pCurr sCurr * W0 sCurr sHat) /
            ∑ x : Bool, pCurr x * W0 x sHat) := by
    have hsum_num : ∀ sCurr sHat : Bool,
        (∑ sPast : Fin (M - 1) → Bool, indSeqProb lam0 sPast * pCurr sCurr * W0 sCurr sHat) =
          pCurr sCurr * W0 sCurr sHat := by
      intro sCurr sHat
      have hfac : ∀ sPast : Fin (M - 1) → Bool,
          indSeqProb lam0 sPast * pCurr sCurr * W0 sCurr sHat =
            indSeqProb lam0 sPast * (pCurr sCurr * W0 sCurr sHat) := fun _ ↦ by ring
      simp_rw [hfac, ← Finset.sum_mul, indSeqProb_sum_one, one_mul]
    simp_rw [hsum_num]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun sHat _ ↦ ?_
    set den := ∑ x : Bool, pCurr x * W0 x sHat
    have hden_nn : 0 ≤ den :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (hpCurr_nn x) (hW x sHat)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun sCurr _ ↦ ?_
    set num := pCurr sCurr * W0 sCurr sHat
    have hnum_nn : 0 ≤ num := mul_nonneg (hpCurr_nn sCurr) (hW sCurr sHat)
    have hle : num ≤ den := by
      simp only [den, Fintype.sum_bool]
      cases sCurr
      · linarith [mul_nonneg (hpCurr_nn true) (hW true sHat)]
      · linarith [mul_nonneg (hpCurr_nn false) (hW false sHat)]
    rw [negMulLog2_def]
    by_cases hnum0 : num = 0
    · simp [hnum0]
    · have hnum_pos : 0 < num := lt_of_le_of_ne hnum_nn (Ne.symm hnum0)
      have hden_pos : 0 < den := lt_of_lt_of_le hnum_pos hle
      rw [Real.negMulLog_def]
      dsimp only
      field_simp [hden_pos.ne']
  rw [hL, hR]

/-- Zero-ISI collapse for stationary correlated Markov sources in the independent-source limit
$p = 1 - \lambda_0$, $q = \lambda_0$ (equivalently $p + q = 1$, where past symbols carry no
temporal dependence beyond the current symbol marginal): when
$W(s_{\mathrm{past}}, s, \hat{s}) = W_0(s, \hat{s})$,
$I_{\mathrm{ISIA}}^{\mathrm{CRR}} = I_{\mathrm{ISIU}}^{\mathrm{CRR}}$. (For general Markov chains
with $p + q \ne 1$, conditioning on $S_{i-1}$ still reduces conditional entropy even when $W$
is ISI-free.) -/
theorem miISIACorr_eq_miISIUCorr_of_no_isi_ind (lam0 : ℝ) {M : ℕ}
    (W0 : Bool → Bool → ℝ) (h0 : 0 ≤ lam0) (h1 : lam0 ≤ 1)
    (hW : ∀ b b', 0 ≤ W0 b b') :
    let W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ := fun _ ↦ W0
    miISIACorr (1 - lam0) lam0 W = miISIUCorr (1 - lam0) lam0 W := by
  intro W
  rw [miISIACorr_eq_miISIAInd, miISIUCorr_eq_miISIUInd]
  exact miISIAInd_eq_miISIUInd_of_no_isi lam0 W0 h0 h1 hW

/-- Counterexample witnessing that the literal printed Eq. (58) (`rawPrintedMiISIUInd`) is
strictly smaller than the true mutual information `miISIUInd` for a binary symmetric channel
with crossover probability `1/4` and uniform input ($\lambda_0 = 1/2$), collapsing to `0`
while `miISIUInd = 1 - H₂(1/4) > 0`. -/
theorem rawPrintedMiISIUInd_lt_miISIUInd :
    let W : (Fin 1 → Bool) → Bool → Bool → ℝ :=
      fun _ sCurr sHat ↦ if sCurr = sHat then 3 / 4 else 1 / 4
    rawPrintedMiISIUInd (2⁻¹ : ℝ) (M := 2) W < miISIUInd (2⁻¹ : ℝ) (M := 2) W := by
  intro W
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h4log2 : 4 = (2 : ℝ) ^ 2 := by norm_num
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [h4log2, Real.log_pow]; norm_num
  have hlog34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), hlog4]
  have hlog14 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [one_div, Real.log_inv, hlog4]; ring
  have hind_sum : ∑ sPast : Fin 1 → Bool, indSeqProb (2⁻¹ : ℝ) sPast = 1 :=
    indSeqProb_sum_one (2⁻¹ : ℝ) 1
  have h_raw_eval :
      rawPrintedMiISIUInd (2⁻¹ : ℝ) (M := 2) W =
        posPart (1 + (3 / 2 * Real.log 3 / Real.log 2 - 4)) := by
    rw [rawPrintedMiISIUInd_def, binEntropy2_half]
    dsimp only
    have hp : ∀ b : Bool, (if b then (1 : ℝ) - 2⁻¹ else 2⁻¹) = 2⁻¹ := by
      intro b; cases b <;> norm_num
    simp_rw [hp]
    have houter : ∀ sCurr sHat : Bool,
        (∑ sPast : Fin 1 → Bool, indSeqProb (2⁻¹ : ℝ) sPast * W sPast sCurr sHat) =
        W (fun _ ↦ false) sCurr sHat := by
      intro sCurr sHat
      have hconst : ∀ sPast : Fin 1 → Bool,
          W sPast sCurr sHat = W (fun _ ↦ false) sCurr sHat := fun _ ↦ rfl
      simp_rw [hconst, ← Finset.sum_mul, hind_sum, one_mul]
    have hnum : ∀ sCurr sHat : Bool,
        (∑ sPast : Fin 1 → Bool, indSeqProb (2⁻¹ : ℝ) sPast * 2⁻¹ * W sPast sCurr sHat) =
        2⁻¹ * W (fun _ ↦ false) sCurr sHat := by
      intro sCurr sHat
      have hconst : ∀ sPast : Fin 1 → Bool,
          indSeqProb (2⁻¹ : ℝ) sPast * 2⁻¹ * W sPast sCurr sHat =
            indSeqProb (2⁻¹ : ℝ) sPast * (2⁻¹ * W (fun _ ↦ false) sCurr sHat) :=
        fun _ ↦ by simp only [W]; ring
      simp_rw [hconst, ← Finset.sum_mul, hind_sum, one_mul]
    simp only [Nat.reduceSub]
    simp_rw [houter, hnum]
    dsimp only [W]
    simp only [Fintype.sum_bool, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
    norm_num
    rw [hlog34, hlog14]
    congr 1
    field_simp [hlog2.ne']
    ring
  have h_true_eval :
      miISIUInd (2⁻¹ : ℝ) (M := 2) W =
        posPart (1 - (2 - 3 / 4 * Real.log 3 / Real.log 2)) := by
    rw [miISIUInd_def, binEntropy2_half]
    dsimp only
    have hp : ∀ b : Bool, (if b then (1 : ℝ) - 2⁻¹ else 2⁻¹) = 2⁻¹ := by
      intro b; cases b <;> norm_num
    simp_rw [hp]
    have hnum : ∀ sCurr sHat : Bool,
        (∑ sPast : Fin 1 → Bool, indSeqProb (2⁻¹ : ℝ) sPast * 2⁻¹ * W sPast sCurr sHat) =
        2⁻¹ * W (fun _ ↦ false) sCurr sHat := by
      intro sCurr sHat
      have hconst : ∀ sPast : Fin 1 → Bool,
          indSeqProb (2⁻¹ : ℝ) sPast * 2⁻¹ * W sPast sCurr sHat =
            indSeqProb (2⁻¹ : ℝ) sPast * (2⁻¹ * W (fun _ ↦ false) sCurr sHat) :=
        fun _ ↦ by simp only [W]; ring
      simp_rw [hconst, ← Finset.sum_mul, hind_sum, one_mul]
    simp only [Nat.reduceSub]
    simp_rw [hnum]
    dsimp only [W]
    simp only [Fintype.sum_bool, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
    norm_num
    rw [hlog34, hlog14]
    congr 1
    field_simp [hlog2.ne']
    ring
  have hlog3_lt : Real.log 3 < 2 * Real.log 2 := by
    have : (3 : ℝ) < 2 ^ 2 := by norm_num
    have hlt := Real.log_lt_log (by norm_num) this
    rwa [Real.log_pow] at hlt
  have hlog3_gt : 3 / 2 * Real.log 2 < Real.log 3 := by
    have hpow : (2 : ℝ) ^ 3 < 3 ^ 2 := by norm_num
    have hlt := Real.log_lt_log (by norm_num) hpow
    rw [Real.log_pow, Real.log_pow] at hlt
    norm_num at hlt
    linarith
  have hraw_zero : rawPrintedMiISIUInd (2⁻¹ : ℝ) (M := 2) W = 0 := by
    rw [h_raw_eval]
    apply posPart_eq_zero_of_nonpos
    have hdiv : Real.log 3 / Real.log 2 < 2 := (div_lt_iff₀ hlog2).mpr (by linarith)
    have hmul : 3 / 2 * Real.log 3 / Real.log 2 = 3 / 2 * (Real.log 3 / Real.log 2) := by ring
    linarith
  have htrue_pos : 0 < miISIUInd (2⁻¹ : ℝ) (M := 2) W := by
    rw [h_true_eval]
    have hgt : 3 / 2 < Real.log 3 / Real.log 2 := (lt_div_iff₀ hlog2).mpr (by linarith)
    have hpos : 0 < 1 - (2 - 3 / 4 * (Real.log 3 / Real.log 2)) := by linarith
    have hpos' : 0 < 1 - (2 - 3 / 4 * Real.log 3 / Real.log 2) := by
      simpa [mul_div_assoc] using hpos
    rw [posPart_eq_self_of_nonneg hpos'.le]
    exact hpos'
  linarith

/-- Counterexample witnessing that the literal printed Eq. (53) (`rawPrintedMiISIUCorr`)
strictly differs from the true mutual information `miISIUCorr` for a symmetric Markov source
at `p = q = 1/2` and a binary symmetric channel with crossover probability `1/4`. -/
theorem rawPrintedMiISIUCorr_lt_miISIUCorr :
    let W : (Fin 1 → Bool) → Bool → Bool → ℝ :=
      fun _ sCurr sHat ↦ if sCurr = sHat then 3 / 4 else 1 / 4
    rawPrintedMiISIUCorr (2⁻¹ : ℝ) (2⁻¹ : ℝ) (M := 2) W <
      miISIUCorr (2⁻¹ : ℝ) (2⁻¹ : ℝ) (M := 2) W := by
  intro W
  have hp_eq : (1 - (2⁻¹ : ℝ)) = 2⁻¹ := by norm_num
  have hcorr_true : miISIUCorr (2⁻¹ : ℝ) (2⁻¹ : ℝ) (M := 2) W = miISIUInd (2⁻¹ : ℝ) (M := 2) W := by
    calc
      miISIUCorr (2⁻¹ : ℝ) (2⁻¹ : ℝ) (M := 2) W
        = miISIUCorr (1 - 2⁻¹) 2⁻¹ (M := 2) W := by rw [hp_eq]
      _ = miISIUInd (2⁻¹ : ℝ) (M := 2) W := miISIUCorr_eq_miISIUInd (2⁻¹ : ℝ) (M := 2) W
  have hcorr_raw :
      rawPrintedMiISIUCorr (2⁻¹ : ℝ) (2⁻¹ : ℝ) (M := 2) W =
        rawPrintedMiISIUInd (2⁻¹ : ℝ) (M := 2) W := by
    rw [rawPrintedMiISIUCorr_def, rawPrintedMiISIUInd_def]
    have hent : markovEntropyRate (2⁻¹ : ℝ) (2⁻¹ : ℝ) = binEntropy2 (2⁻¹ : ℝ) := by
      simpa [hp_eq] using markovEntropyRate_ind (2⁻¹ : ℝ)
    have hseq : ∀ s : Fin 1 → Bool,
        markovSeqProb (2⁻¹ : ℝ) (2⁻¹ : ℝ) s = indSeqProb (2⁻¹ : ℝ) s := by
      intro s
      simpa [hp_eq] using markovSeqProb_ind (2⁻¹ : ℝ) s
    have hnext : ∀ (s : Fin 1 → Bool) (b : Bool),
        markovNextProb (2⁻¹ : ℝ) (2⁻¹ : ℝ) (M := 2) s b = (if b then 1 - (2⁻¹ : ℝ) else 2⁻¹) := by
      intro s b
      simpa [hp_eq] using markovNextProb_ind (2⁻¹ : ℝ) (M := 2) s b
    rw [hent]
    simp_rw [hseq, hnext]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun sCurr _ ↦ Finset.sum_congr rfl fun sHat _ ↦ ?_
    have ho :
        (∑ sPast : Fin 1 → Bool, W sPast sCurr sHat * indSeqProb (2⁻¹ : ℝ) sPast) =
        ∑ sPast : Fin 1 → Bool, indSeqProb (2⁻¹ : ℝ) sPast * W sPast sCurr sHat := by
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hn :
        (∑ sPast : Fin 1 → Bool, W sPast sCurr sHat * indSeqProb (2⁻¹ : ℝ) sPast *
          (if sCurr then 1 - (2⁻¹ : ℝ) else 2⁻¹)) =
        ∑ sPast : Fin 1 → Bool, indSeqProb (2⁻¹ : ℝ) sPast *
          (if sCurr then 1 - (2⁻¹ : ℝ) else 2⁻¹) * W sPast sCurr sHat := by
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hd :
        (∑ x : Bool, ∑ sPast : Fin 1 → Bool, W sPast x sHat * indSeqProb (2⁻¹ : ℝ) sPast *
          (if x then 1 - (2⁻¹ : ℝ) else 2⁻¹)) =
        ∑ x : Bool, ∑ sPast : Fin 1 → Bool, indSeqProb (2⁻¹ : ℝ) sPast *
          (if x then 1 - (2⁻¹ : ℝ) else 2⁻¹) * W sPast x sHat := by
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [ho, hn, hd]
  rw [hcorr_raw, hcorr_true]
  exact rawPrintedMiISIUInd_lt_miISIUInd

end Papers.arxiv_2308_03042
