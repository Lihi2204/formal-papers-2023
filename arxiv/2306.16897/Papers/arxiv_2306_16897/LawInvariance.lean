module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, "On the exact survival
   probability by setting discrete random variables in E. Sparre Andersen's model",
   arXiv:2306.16897, https://arxiv.org/abs/2306.16897, DOI:
   https://doi.org/10.3934/puqr.2023020. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16897.Model

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Law Invariance and Shift Identities for Discrete-Time Risk Models

Product-measure representations and law invariance across probability realizations for finite-time
and ultimate-time survival probabilities, plus head/tail independence and shift invariance for
i.i.d. sequences.

## Main declarations

- `map_pair_eq_infinitePi_prod`, `iIndepFun_comp_of_indepFun`, `identDistrib_pair_of_indepFun`:
  joint laws of mutually independent sequences.
- `finSurvProb_eq_of_identDistrib`, `ultSurvProb_eq_of_identDistrib`,
  `intFinSurvProb_eq_of_identDistrib`, `intSurvProb_eq_of_identDistrib`: law invariance across
  realizations.
- `indepFun_head_tail_of_iIndepFun`, `map_tail_eq_of_iid`, `stepZ_iid`: shift and head/tail
  lemmas for i.i.d. step sequences.

## Source correspondence

Supports the realization-independent formulation of `\eqref{eq:ult_time}`, `\eqref{eq:fin_time}`,
and `\eqref{syst:adjustment}` in `sn-article.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16897

open Filter MeasureTheory Topology ProbabilityTheory
open scoped ENNReal MeasureTheory


section LawInvariance

variable {Ω : Type*} [MeasurableSpace Ω]


private lemma map_prod_infinitePi_eq_infinitePi_prod {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ : ℕ → Measure α) (ν : ℕ → Measure β)
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)] :
    ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map (fun p n ↦ (p.1 n, p.2 n)) =
      Measure.infinitePi (fun n ↦ (μ n).prod (ν n)) := by
  let Φ : (ℕ → α) × (ℕ → β) → ℕ → α × β := fun p n ↦ (p.1 n, p.2 n)
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun n ↦
    ((measurable_pi_apply n).comp measurable_fst).prodMk
      ((measurable_pi_apply n).comp measurable_snd)
  apply Measure.eq_infinitePi
  intro s t ht
  have hm_pre : MeasurableSet (Φ ⁻¹' (s : Set ℕ).pi t) :=
    (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i).preimage hΦ
  rw [Measure.map_apply hΦ (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i),
    Measure.prod_apply hm_pre]
  have hslice (x : ℕ → α) :
      Prod.mk x ⁻¹' (Φ ⁻¹' (s : Set ℕ).pi t) = (s : Set ℕ).pi fun i ↦ {b | (x i, b) ∈ t i} := by
    ext y; simp [Φ]
  have hm_slice (x : ℕ → α) (i : ℕ) : MeasurableSet {b | (x i, b) ∈ t i} :=
    measurable_prodMk_left (ht i)
  simp_rw [hslice, Measure.infinitePi_pi _ fun i _ ↦ hm_slice _ i]
  let f : ℕ → (ℕ → α) → ℝ≥0∞ := fun i x ↦ ν i {b | (x i, b) ∈ t i}
  have hf_meas (i : ℕ) : Measurable (f i) :=
    (measurable_measure_prodMk_left (ht i)).comp (measurable_pi_apply i)
  have hind : iIndepFun f (Measure.infinitePi μ) :=
    iIndepFun_infinitePi (X := fun i (a : α) ↦ ν i {b | (a, b) ∈ t i})
      fun i ↦ measurable_measure_prodMk_left (ht i)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s f hind hf_meas]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hev : MeasurePreserving (fun x : ℕ → α ↦ x i) (Measure.infinitePi μ) (μ i) :=
    measurePreserving_eval_infinitePi μ i
  have hm_slice' : Measurable (fun a : α ↦ ν i {b | (a, b) ∈ t i}) :=
    measurable_measure_prodMk_left (ht i)
  change ∫⁻ x, (fun a : α ↦ ν i {b | (a, b) ∈ t i}) (x i) ∂(Measure.infinitePi μ) = _
  rw [← lintegral_map hm_slice' (measurable_pi_apply i), hev.map_eq, Measure.prod_apply (ht i)]
  rfl

/-- Joint law of two mutually independent sequences as an infinite product of pair laws. -/
theorem map_pair_eq_infinitePi_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {X : ℕ → Ω → α} {Y : ℕ → Ω → β}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hmX : ∀ n, AEMeasurable (X n) P) (hmY : ∀ n, AEMeasurable (Y n) P) :
    P.map (fun ω n ↦ (X n ω, Y n ω)) =
      Measure.infinitePi (fun n ↦ (P.map (X n)).prod (P.map (Y n))) := by
  have := hX.isProbabilityMeasure
  have hseqX : AEMeasurable (fun ω n ↦ X n ω) P := aemeasurable_pi_iff.2 hmX
  have hseqY : AEMeasurable (fun ω n ↦ Y n ω) P := aemeasurable_pi_iff.2 hmY
  have hprod : P.map (fun ω ↦ (fun n ↦ X n ω, fun n ↦ Y n ω)) =
      (Measure.infinitePi fun n ↦ P.map (X n)).prod (Measure.infinitePi fun n ↦ P.map (Y n)) := by
    rw [hXY.map_prod_eq_prod_map_map hseqX hseqY, hX.map_fun_eq_infinitePi_map₀' hmX,
      hY.map_fun_eq_infinitePi_map₀' hmY]
  let Φ : (ℕ → α) × (ℕ → β) → ℕ → α × β := fun p n ↦ (p.1 n, p.2 n)
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun n ↦
    ((measurable_pi_apply n).comp measurable_fst).prodMk
      ((measurable_pi_apply n).comp measurable_snd)
  have hmP : ∀ n, IsProbabilityMeasure (P.map (X n)) := fun n ↦
    ⟨by rw [Measure.map_apply_of_aemeasurable (hmX n) .univ]; simp⟩
  have hmQ : ∀ n, IsProbabilityMeasure (P.map (Y n)) := fun n ↦
    ⟨by rw [Measure.map_apply_of_aemeasurable (hmY n) .univ]; simp⟩
  change P.map (Φ ∘ fun ω ↦ (fun n ↦ X n ω, fun n ↦ Y n ω)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable (hseqX.prodMk hseqY), hprod]
  exact map_prod_infinitePi_eq_infinitePi_prod _ _

/-- Two mutually independent families of independent sequences yield an independent sequence of
measurable combinations `fun n ω ↦ f (X n ω) (Y n ω)`. -/
theorem iIndepFun_comp_of_indepFun {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {P : Measure Ω} {X : ℕ → Ω → α} {Y : ℕ → Ω → β}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hmX : ∀ n, AEMeasurable (X n) P) (hmY : ∀ n, AEMeasurable (Y n) P)
    {f : α → β → γ} (hf : Measurable (Function.uncurry f)) :
    iIndepFun (fun n ω ↦ f (X n ω) (Y n ω)) P := by
  have := hX.isProbabilityMeasure
  have hmXY (n : ℕ) : AEMeasurable (fun ω ↦ (X n ω, Y n ω)) P := (hmX n).prodMk (hmY n)
  have hpair_indep : iIndepFun (fun n ω ↦ (X n ω, Y n ω)) P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' hmXY,
      map_pair_eq_infinitePi_prod hX hY hXY hmX hmY]
    congr 1; funext n
    exact ((hXY.comp (measurable_pi_apply n) (measurable_pi_apply n)).map_prod_eq_prod_map_map
      (hmX n) (hmY n)).symm
  exact hpair_indep.comp₀ (fun _ ↦ Function.uncurry f) hmXY fun n ↦ hf.aemeasurable

/-- Identical distribution of pairs `(X n, Y n)` when `X` and `Y` are mutually independent and
marginally identically distributed. -/
theorem identDistrib_pair_of_indepFun {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℕ → Ω → α} {Y : ℕ → Ω → β} {X' : ℕ → Ω' → α} {Y' : ℕ → Ω' → β}
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hXY' : IndepFun (fun ω' n ↦ X' n ω') (fun ω' n ↦ Y' n ω') P')
    (hmX : ∀ n, AEMeasurable (X n) P) (hmY : ∀ n, AEMeasurable (Y n) P)
    (hmX' : ∀ n, AEMeasurable (X' n) P') (hmY' : ∀ n, AEMeasurable (Y' n) P')
    (h0X : IdentDistrib (X 0) (X' 0) P P') (h0Y : IdentDistrib (Y 0) (Y' 0) P P')
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hidX' : ∀ n, IdentDistrib (X' n) (X' 0) P' P')
    (hidY' : ∀ n, IdentDistrib (Y' n) (Y' 0) P' P') (n : ℕ) :
    IdentDistrib (fun ω ↦ (X n ω, Y n ω)) (fun ω' ↦ (X' n ω', Y' n ω')) P P' := by
  refine ⟨(hmX n).prodMk (hmY n), (hmX' n).prodMk (hmY' n), ?_⟩
  rw [(hXY.comp (measurable_pi_apply n) (measurable_pi_apply n)).map_prod_eq_prod_map_map
      (hmX n) (hmY n),
    (hXY'.comp (measurable_pi_apply n) (measurable_pi_apply n)).map_prod_eq_prod_map_map
      (hmX' n) (hmY' n),
    (hidX n).map_eq, (hidY n).map_eq, (hidX' n).map_eq, (hidY' n).map_eq, h0X.map_eq, h0Y.map_eq]

/-- Identical law of i.i.d. sequence maps. -/
theorem map_seq_eq_of_iid {α : Type*} [MeasurableSpace α] {P : Measure Ω} {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} {Z : ℕ → Ω → α} {Z' : ℕ → Ω' → α}
    (hZ : iIndepFun Z P) (hZ' : iIndepFun Z' P')
    (hidZ : ∀ n, IdentDistrib (Z n) (Z 0) P P) (hidZ' : ∀ n, IdentDistrib (Z' n) (Z' 0) P' P')
    (h0 : IdentDistrib (Z 0) (Z' 0) P P') :
    P.map (fun ω n ↦ Z n ω) = P'.map (fun ω' n ↦ Z' n ω') := by
  have := hZ.isProbabilityMeasure
  have := hZ'.isProbabilityMeasure
  rw [hZ.map_fun_eq_infinitePi_map₀' fun n ↦ (hidZ n).aemeasurable_fst,
    hZ'.map_fun_eq_infinitePi_map₀' fun n ↦ (hidZ' n).aemeasurable_fst]
  congr 1; funext n
  rw [(hidZ n).map_eq, (hidZ' n).map_eq, h0.map_eq]

/-- Measurability of the finite-horizon survival sequence event. -/
theorem measurableSet_finSurvSeq (u : ℝ) (T : ℕ) :
    MeasurableSet {w : ℕ → ℝ | ∀ n ∈ Finset.Icc 1 T, ∑ i ∈ Finset.range n, w i < u} := by
  have heq : {w : ℕ → ℝ | ∀ n ∈ Finset.Icc 1 T, ∑ i ∈ Finset.range n, w i < u} =
      ⋂ n ∈ Finset.Icc 1 T, {w : ℕ → ℝ | ∑ i ∈ Finset.range n, w i < u} := by ext; simp
  rw [heq]
  exact Finset.measurableSet_biInter _ fun n _ ↦
    measurableSet_lt (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const

/-- Law invariance of `finSurvProb` at the increment level. -/
theorem finSurvProb_eq_of_identDistrib_step {Ω' : Type*} [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {X θ : ℕ → Ω → ℝ} {X' θ' : ℕ → Ω' → ℝ}
    (c : ℝ) (hZ : iIndepFun (fun n ω ↦ X n ω - c * θ n ω) P)
    (hZ' : iIndepFun (fun n ω' ↦ X' n ω' - c * θ' n ω') P')
    (hidZ : ∀ n, IdentDistrib (fun ω ↦ X n ω - c * θ n ω) (fun ω ↦ X 0 ω - c * θ 0 ω) P P)
    (hidZ' : ∀ n, IdentDistrib (fun ω' ↦ X' n ω' - c * θ' n ω')
      (fun ω' ↦ X' 0 ω' - c * θ' 0 ω') P' P')
    (h0 : IdentDistrib (fun ω ↦ X 0 ω - c * θ 0 ω) (fun ω' ↦ X' 0 ω' - c * θ' 0 ω') P P')
    (u : ℝ) (T : ℕ) :
    finSurvProb P X θ c u T = finSurvProb P' X' θ' c u T := by
  let S := {w : ℕ → ℝ | ∀ n ∈ Finset.Icc 1 T, ∑ i ∈ Finset.range n, w i < u}
  have hm := aemeasurable_pi_iff.2 fun n ↦ (hidZ n).aemeasurable_fst
  have hm' := aemeasurable_pi_iff.2 fun n ↦ (hidZ' n).aemeasurable_fst
  rw [finSurvProb_def, finSurvProb_def, measureReal_def, measureReal_def]
  change (P ((fun ω n ↦ X n ω - c * θ n ω) ⁻¹' S)).toReal =
    (P' ((fun ω' n ↦ X' n ω' - c * θ' n ω') ⁻¹' S)).toReal
  rw [← Measure.map_apply_of_aemeasurable hm (measurableSet_finSurvSeq u T),
    ← Measure.map_apply_of_aemeasurable hm' (measurableSet_finSurvSeq u T),
    map_seq_eq_of_iid hZ hZ' hidZ hidZ' h0]

/-- Law invariance of `ultSurvProb` at the increment level. -/
theorem ultSurvProb_eq_of_identDistrib_step {Ω' : Type*} [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {X θ : ℕ → Ω → ℝ} {X' θ' : ℕ → Ω' → ℝ}
    (c : ℝ) (hZ : iIndepFun (fun n ω ↦ X n ω - c * θ n ω) P)
    (hZ' : iIndepFun (fun n ω' ↦ X' n ω' - c * θ' n ω') P')
    (hidZ : ∀ n, IdentDistrib (fun ω ↦ X n ω - c * θ n ω) (fun ω ↦ X 0 ω - c * θ 0 ω) P P)
    (hidZ' : ∀ n, IdentDistrib (fun ω' ↦ X' n ω' - c * θ' n ω')
      (fun ω' ↦ X' 0 ω' - c * θ' 0 ω') P' P')
    (h0 : IdentDistrib (fun ω ↦ X 0 ω - c * θ 0 ω) (fun ω' ↦ X' 0 ω' - c * θ' 0 ω') P P')
    (u : ℝ) :
    ultSurvProb P X θ c u = ultSurvProb P' X' θ' c u := by
  let S : Set (ℕ → ℝ) := {w | ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), w i < u}
  have hS : MeasurableSet S := by
    have heq : S = ⋂ n : ℕ, {w : ℕ → ℝ | ∑ i ∈ Finset.range (n + 1), w i < u} := by ext; simp [S]
    rw [heq]
    exact MeasurableSet.iInter fun n ↦
      measurableSet_lt (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const
  have hm := aemeasurable_pi_iff.2 fun n ↦ (hidZ n).aemeasurable_fst
  have hm' := aemeasurable_pi_iff.2 fun n ↦ (hidZ' n).aemeasurable_fst
  rw [ultSurvProb_def, ultSurvProb_def, measureReal_def, measureReal_def]
  change (P ((fun ω n ↦ X n ω - c * θ n ω) ⁻¹' S)).toReal =
    (P' ((fun ω' n ↦ X' n ω' - c * θ' n ω') ⁻¹' S)).toReal
  rw [← Measure.map_apply_of_aemeasurable hm hS, ← Measure.map_apply_of_aemeasurable hm' hS,
    map_seq_eq_of_iid hZ hZ' hidZ hidZ' h0]

/-- Increments `X_n - c θ_n` form an i.i.d. sequence. -/
theorem step_iid_of_indep {P : Measure Ω} {X θ : ℕ → Ω → ℝ} (c : ℝ)
    (hX : iIndepFun X P) (hθ : iIndepFun θ P)
    (hXθ : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ θ n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidθ : ∀ n, IdentDistrib (θ n) (θ 0) P P) :
    iIndepFun (fun n ω ↦ X n ω - c * θ n ω) P ∧
      ∀ n, IdentDistrib (fun ω ↦ X n ω - c * θ n ω) (fun ω ↦ X 0 ω - c * θ 0 ω) P P := by
  have := hX.isProbabilityMeasure
  have hmX : ∀ n, AEMeasurable (X n) P := fun n ↦ (hidX n).aemeasurable_fst
  have hmθ : ∀ n, AEMeasurable (θ n) P := fun n ↦ (hidθ n).aemeasurable_fst
  have hf : Measurable (Function.uncurry fun x y : ℝ ↦ x - c * y) :=
    measurable_fst.sub (measurable_const.mul measurable_snd)
  refine ⟨iIndepFun_comp_of_indepFun hX hθ hXθ hmX hmθ hf, fun n ↦ ?_⟩
  have hp : IdentDistrib (fun ω ↦ (X n ω, θ n ω)) (fun ω ↦ (X 0 ω, θ 0 ω)) P P := by
    refine ⟨(hmX n).prodMk (hmθ n), (hmX 0).prodMk (hmθ 0), ?_⟩
    rw [(hXθ.comp (measurable_pi_apply n) (measurable_pi_apply n)).map_prod_eq_prod_map_map
        (hmX n) (hmθ n),
      (hXθ.comp (measurable_pi_apply 0) (measurable_pi_apply 0)).map_prod_eq_prod_map_map
        (hmX 0) (hmθ 0),
      (hidX n).map_eq, (hidθ n).map_eq]
  simpa [Function.comp_def] using hp.comp hf

private lemma identDistrib_step0 {Ω' : Type*} [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X θ : ℕ → Ω → ℝ} {X' θ' : ℕ → Ω' → ℝ} (c : ℝ)
    (hXθ : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ θ n ω) P)
    (hXθ' : IndepFun (fun ω' n ↦ X' n ω') (fun ω' n ↦ θ' n ω') P')
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidθ : ∀ n, IdentDistrib (θ n) (θ 0) P P)
    (hidX' : ∀ n, IdentDistrib (X' n) (X' 0) P' P')
    (hidθ' : ∀ n, IdentDistrib (θ' n) (θ' 0) P' P')
    (h0X : IdentDistrib (X 0) (X' 0) P P') (h0θ : IdentDistrib (θ 0) (θ' 0) P P') :
    IdentDistrib (fun ω ↦ X 0 ω - c * θ 0 ω) (fun ω' ↦ X' 0 ω' - c * θ' 0 ω') P P' :=
  (identDistrib_pair_of_indepFun hXθ hXθ' (fun n ↦ (hidX n).aemeasurable_fst)
    (fun n ↦ (hidθ n).aemeasurable_fst) (fun n ↦ (hidX' n).aemeasurable_fst)
    (fun n ↦ (hidθ' n).aemeasurable_fst) h0X h0θ hidX hidθ hidX' hidθ' 0).comp
    (measurable_fst.sub (measurable_const.mul measurable_snd))

/-- Law invariance of `finSurvProb` for mutually independent i.i.d. sequences `(X, θ)` and
`(X', θ')` sharing marginal step laws. -/
theorem finSurvProb_eq_of_identDistrib {Ω' : Type*} [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {X θ : ℕ → Ω → ℝ} {X' θ' : ℕ → Ω' → ℝ} (c : ℝ)
    (hX : iIndepFun X P) (hθ : iIndepFun θ P)
    (hXθ : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ θ n ω) P)
    (hX' : iIndepFun X' P') (hθ' : iIndepFun θ' P')
    (hXθ' : IndepFun (fun ω' n ↦ X' n ω') (fun ω' n ↦ θ' n ω') P')
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidθ : ∀ n, IdentDistrib (θ n) (θ 0) P P)
    (hidX' : ∀ n, IdentDistrib (X' n) (X' 0) P' P')
    (hidθ' : ∀ n, IdentDistrib (θ' n) (θ' 0) P' P')
    (h0X : IdentDistrib (X 0) (X' 0) P P') (h0θ : IdentDistrib (θ 0) (θ' 0) P P')
    (u : ℝ) (T : ℕ) :
    finSurvProb P X θ c u T = finSurvProb P' X' θ' c u T := by
  have := hX.isProbabilityMeasure; have := hX'.isProbabilityMeasure
  obtain ⟨hZ, hidZ⟩ := step_iid_of_indep c hX hθ hXθ hidX hidθ
  obtain ⟨hZ', hidZ'⟩ := step_iid_of_indep c hX' hθ' hXθ' hidX' hidθ'
  exact finSurvProb_eq_of_identDistrib_step c hZ hZ' hidZ hidZ'
    (identDistrib_step0 c hXθ hXθ' hidX hidθ hidX' hidθ' h0X h0θ) u T

/-- Law invariance of `ultSurvProb` for mutually independent i.i.d. sequences `(X, θ)` and
`(X', θ')` sharing marginal step laws. -/
theorem ultSurvProb_eq_of_identDistrib {Ω' : Type*} [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {X θ : ℕ → Ω → ℝ} {X' θ' : ℕ → Ω' → ℝ} (c : ℝ)
    (hX : iIndepFun X P) (hθ : iIndepFun θ P)
    (hXθ : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ θ n ω) P)
    (hX' : iIndepFun X' P') (hθ' : iIndepFun θ' P')
    (hXθ' : IndepFun (fun ω' n ↦ X' n ω') (fun ω' n ↦ θ' n ω') P')
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidθ : ∀ n, IdentDistrib (θ n) (θ 0) P P)
    (hidX' : ∀ n, IdentDistrib (X' n) (X' 0) P' P')
    (hidθ' : ∀ n, IdentDistrib (θ' n) (θ' 0) P' P')
    (h0X : IdentDistrib (X 0) (X' 0) P P') (h0θ : IdentDistrib (θ 0) (θ' 0) P P')
    (u : ℝ) :
    ultSurvProb P X θ c u = ultSurvProb P' X' θ' c u := by
  have := hX.isProbabilityMeasure; have := hX'.isProbabilityMeasure
  obtain ⟨hZ, hidZ⟩ := step_iid_of_indep c hX hθ hXθ hidX hidθ
  obtain ⟨hZ', hidZ'⟩ := step_iid_of_indep c hX' hθ' hXθ' hidX' hidθ'
  exact ultSurvProb_eq_of_identDistrib_step c hZ hZ' hidZ hidZ'
    (identDistrib_step0 c hXθ hXθ' hidX hidθ hidX' hidθ' h0X h0θ) u

/-- Law invariance of `intFinSurvProb` across realizations sharing marginal laws. -/
theorem intFinSurvProb_eq_of_identDistrib {Ω' : Type*} [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {X Y : ℕ → Ω → ℕ} {X' Y' : ℕ → Ω' → ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hX' : iIndepFun X' P') (hY' : iIndepFun Y' P')
    (hXY' : IndepFun (fun ω' n ↦ X' n ω') (fun ω' n ↦ Y' n ω') P')
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hidX' : ∀ n, IdentDistrib (X' n) (X' 0) P' P')
    (hidY' : ∀ n, IdentDistrib (Y' n) (Y' 0) P' P')
    (h0X : IdentDistrib (X 0) (X' 0) P P') (h0Y : IdentDistrib (Y 0) (Y' 0) P P')
    (u T : ℕ) :
    intFinSurvProb P X Y u T = intFinSurvProb P' X' Y' u T := by
  have hm_cast : Measurable (fun n : ℕ ↦ (n : ℝ)) := measurable_of_countable _
  have hm_seq : Measurable (fun (w : ℕ → ℕ) n ↦ (w n : ℝ)) :=
    measurable_pi_iff.2 fun n ↦ hm_cast.comp (measurable_pi_apply n)
  rw [intFinSurvProb_eq_finSurvProb, intFinSurvProb_eq_finSurvProb]
  exact finSurvProb_eq_of_identDistrib 1 (hX.comp _ fun _ ↦ hm_cast) (hY.comp _ fun _ ↦ hm_cast)
    (hXY.comp hm_seq hm_seq) (hX'.comp _ fun _ ↦ hm_cast) (hY'.comp _ fun _ ↦ hm_cast)
    (hXY'.comp hm_seq hm_seq) (fun n ↦ (hidX n).comp hm_cast) (fun n ↦ (hidY n).comp hm_cast)
    (fun n ↦ (hidX' n).comp hm_cast) (fun n ↦ (hidY' n).comp hm_cast)
    (h0X.comp hm_cast) (h0Y.comp hm_cast) (u : ℝ) T

/-- Law invariance of `intSurvProb` across realizations sharing marginal laws. -/
theorem intSurvProb_eq_of_identDistrib {Ω' : Type*} [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {X Y : ℕ → Ω → ℕ} {X' Y' : ℕ → Ω' → ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hX' : iIndepFun X' P') (hY' : iIndepFun Y' P')
    (hXY' : IndepFun (fun ω' n ↦ X' n ω') (fun ω' n ↦ Y' n ω') P')
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hidX' : ∀ n, IdentDistrib (X' n) (X' 0) P' P')
    (hidY' : ∀ n, IdentDistrib (Y' n) (Y' 0) P' P')
    (h0X : IdentDistrib (X 0) (X' 0) P P') (h0Y : IdentDistrib (Y 0) (Y' 0) P P')
    (u : ℕ) :
    intSurvProb P X Y u = intSurvProb P' X' Y' u := by
  have hm_cast : Measurable (fun n : ℕ ↦ (n : ℝ)) := measurable_of_countable _
  have hm_seq : Measurable (fun (w : ℕ → ℕ) n ↦ (w n : ℝ)) :=
    measurable_pi_iff.2 fun n ↦ hm_cast.comp (measurable_pi_apply n)
  rw [intSurvProb_eq_ultSurvProb, intSurvProb_eq_ultSurvProb]
  exact ultSurvProb_eq_of_identDistrib 1 (hX.comp _ fun _ ↦ hm_cast) (hY.comp _ fun _ ↦ hm_cast)
    (hXY.comp hm_seq hm_seq) (hX'.comp _ fun _ ↦ hm_cast) (hY'.comp _ fun _ ↦ hm_cast)
    (hXY'.comp hm_seq hm_seq) (fun n ↦ (hidX n).comp hm_cast) (fun n ↦ (hidY n).comp hm_cast)
    (fun n ↦ (hidX' n).comp hm_cast) (fun n ↦ (hidY' n).comp hm_cast)
    (h0X.comp hm_cast) (h0Y.comp hm_cast) (u : ℝ)

/-- Independence of the head coordinate `Z 0` and tail sequence `fun ω n ↦ Z (n + 1) ω`. -/
theorem indepFun_head_tail_of_iIndepFun {α : Type*} [MeasurableSpace α]
    {P : Measure Ω} {Z : ℕ → Ω → α} (hZ : iIndepFun Z P) (hm : ∀ n, AEMeasurable (Z n) P) :
    IndepFun (Z 0) (fun ω n ↦ Z (n + 1) ω) P := by
  let Z' : ℕ → Ω → α := fun n ↦ (hm n).mk (Z n)
  have hZ' : iIndepFun Z' P := hZ.congr fun n ↦ (hm n).ae_eq_mk
  have hmZ' : ∀ n, Measurable (Z' n) := fun n ↦ (hm n).measurable_mk
  have hind := (hZ'.indepFun_set {0} (Set.Ici 1) (by simp) hmZ').comp
    (measurable_pi_apply (⟨0, Set.mem_singleton 0⟩ : ({0} : Set ℕ)))
    (measurable_pi_iff.2 fun n ↦ measurable_pi_apply (⟨n + 1, by simp⟩ : Set.Ici (1 : ℕ)))
  have hae : (fun ω n ↦ Z' (n + 1) ω) =ᵐ[P] fun ω n ↦ Z (n + 1) ω := by
    filter_upwards [ae_all_iff.2 fun n ↦ (hm (n + 1)).ae_eq_mk] with ω hω
    ext n; exact (hω n).symm
  exact hind.congr (hm 0).ae_eq_mk.symm hae

/-- Shift invariance of the law of an i.i.d. sequence. -/
theorem map_tail_eq_of_iid {α : Type*} [MeasurableSpace α] {P : Measure Ω}
    {Z : ℕ → Ω → α} (hZ : iIndepFun Z P) (hidZ : ∀ n, IdentDistrib (Z n) (Z 0) P P) :
    P.map (fun ω n ↦ Z (n + 1) ω) = P.map (fun ω n ↦ Z n ω) := by
  have hmZ : ∀ n, AEMeasurable (Z n) P := fun n ↦ (hidZ n).aemeasurable_fst
  have hW_ind : iIndepFun (fun n ω ↦ Z (n + 1) ω) P := hZ.precomp (fun _ _ h ↦ by omega)
  rw [hW_ind.map_fun_eq_infinitePi_map₀' (fun n ↦ hmZ (n + 1)),
    hZ.map_fun_eq_infinitePi_map₀' hmZ]
  congr 1; funext n; rw [(hidZ (n + 1)).map_eq, (hidZ n).map_eq]

/-- Integer differences `X_n - Y_n` form an i.i.d. sequence. -/
theorem stepZ_iid {P : Measure Ω} {X Y : ℕ → Ω → ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P) :
    iIndepFun (fun n ω ↦ (X n ω : ℤ) - (Y n ω : ℤ)) P ∧
      ∀ n, IdentDistrib (fun ω ↦ (X n ω : ℤ) - (Y n ω : ℤ))
        (fun ω ↦ (X 0 ω : ℤ) - (Y 0 ω : ℤ)) P P := by
  have := hX.isProbabilityMeasure
  have hmX : ∀ n, AEMeasurable (X n) P := fun n ↦ (hidX n).aemeasurable_fst
  have hmY : ∀ n, AEMeasurable (Y n) P := fun n ↦ (hidY n).aemeasurable_fst
  have hf : Measurable (Function.uncurry fun x y : ℕ ↦ (x : ℤ) - (y : ℤ)) :=
    measurable_of_countable _
  refine ⟨iIndepFun_comp_of_indepFun hX hY hXY hmX hmY hf, fun n ↦ ?_⟩
  have hp : IdentDistrib (fun ω ↦ (X n ω, Y n ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P := by
    refine ⟨(hmX n).prodMk (hmY n), (hmX 0).prodMk (hmY 0), ?_⟩
    rw [(hXY.comp (measurable_pi_apply n) (measurable_pi_apply n)).map_prod_eq_prod_map_map
        (hmX n) (hmY n),
      (hXY.comp (measurable_pi_apply 0) (measurable_pi_apply 0)).map_prod_eq_prod_map_map
        (hmX 0) (hmY 0),
      (hidX n).map_eq, (hidY n).map_eq]
  simpa [Function.comp_def] using hp.comp hf


end LawInvariance

end Papers.arxiv_2306_16897
