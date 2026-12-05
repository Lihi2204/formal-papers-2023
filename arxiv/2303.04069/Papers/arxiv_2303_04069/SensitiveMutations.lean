module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Céline Bonnet, Hélène Leman, "Site
   frequency spectrum of a rescued population under rare resistant mutations", arXiv:2303.04069,
   https://arxiv.org/abs/2303.04069. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04069.AncestralResistant
public import Papers.arxiv_2303_04069.SFSAnalyticLimits

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Sensitive-Origin Site Frequency Spectrum: Exact Decomposition and Lemmas 4.3–4.4

Formalizes Section 4.2 of `arXiv:2303.04069v1` (`2023-03-07`) under standard Lean axioms: joint
measurability and fourth-coordinate neutral-mutation independence on `RescueConfig`, exact
`𝔼[S̲_i^N(t_N)] = Q(N, i) + R̃(N, i)`,
`O(N^{1 - 2α})` multi-ancestral bounds,
Lemma 4.3 (`lemma_Sui`), and Lemma 4.4 (`lemma_expSuiNapp`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_04069

open Real MeasureTheory Filter Set ProbabilityTheory Asymptotics
open scoped ENNReal MeasureTheory Topology Asymptotics

/-! ### 1. Measurability and fourth-coordinate neutral-mutation independence -/

private lemma measurableSet_finite_of_measurablePred {Ω : Type*} [MeasurableSpace Ω]
    {Q : Ω → List ℕ → Prop} (hQ : ∀ u, MeasurableSet {ω | Q ω u}) :
    MeasurableSet {ω | {u : List ℕ | Q ω u}.Finite} := by
  rw [show {ω | {u : List ℕ | Q ω u}.Finite} =
      ⋃ s : Finset (List ℕ), ⋂ u : List ℕ, if u ∈ s then {ω | Q ω u} else {ω | Q ω u}ᶜ by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    refine ⟨fun h ↦ ⟨h.toFinset, fun u ↦ ?_⟩, fun ⟨s, hs⟩ ↦ s.finite_toSet.subset fun u hu ↦ ?_⟩
    · split_ifs with hu; exacts [h.mem_toFinset.mp hu, fun h' ↦ hu (h.mem_toFinset.mpr h')]
    · have h := hs u; split_ifs at h with hus; exacts [hus, absurd hu h]]
  exact .iUnion fun _ ↦ .iInter fun u ↦ by split_ifs; exacts [hQ u, (hQ u).compl]

private lemma measurable_of_eq_indicator_tsum {Ω : Type*} [MeasurableSpace Ω]
    {E : Set Ω} (hE : MeasurableSet E) {g : Ω → ℕ}
    (term : List ℕ → Ω → ℝ≥0∞) (hterm : ∀ u, Measurable (term u))
    (h0 : ∀ ω ∉ E, g ω = 0) (h1 : ∀ ω ∈ E, (g ω : ℝ≥0∞) = ∑' u : List ℕ, term u ω) :
    Measurable g :=
  (show g = E.indicator fun ω ↦ ⌊(∑' u : List ℕ, term u ω).toReal⌋₊ by
    ext ω; by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, ← h1 ω hω, ENNReal.toReal_natCast, Nat.floor_natCast]
    · rw [Set.indicator_of_notMem hω, h0 ω hω]) ▸
    (Nat.measurable_floor.comp
      (ENNReal.measurable_toReal.comp (Measurable.tsum hterm))).indicator hE

private lemma measurable_ncard_of_measurablePred {Ω : Type*} [MeasurableSpace Ω]
    {Q : Ω → List ℕ → Prop} (hQ : ∀ u, MeasurableSet {ω | Q ω u}) :
    Measurable fun ω ↦ {u : List ℕ | Q ω u}.ncard := by
  refine measurable_of_eq_indicator_tsum (measurableSet_finite_of_measurablePred hQ)
    (fun u ↦ {ω | Q ω u}.indicator fun _ ↦ 1) (fun u ↦ measurable_const.indicator (hQ u))
    (fun _ ↦ Set.Infinite.ncard) fun ω hfin ↦ ?_
  rw [tsum_eq_sum (s := hfin.toFinset) fun u hu ↦
      Set.indicator_of_notMem (by simpa [hfin.mem_toFinset] using hu) _,
    Finset.sum_congr rfl fun u hu ↦
      Set.indicator_of_mem (s := {ω' | Q ω' u}) (hfin.mem_toFinset.mp hu) _,
    Finset.sum_const, nsmul_one, Set.ncard_eq_toFinset_card _ hfin]

/-- Joint measurability of `ProbabilityTheory.ctPopSize` in `(ω, t)`. -/
@[fun_prop]
theorem measurable_ctPopSize_uncurry :
    Measurable fun p : (List ℕ → ℝ × Bool × ℕ) × ℝ ↦ ctPopSize p.1 p.2 := by
  rw [show (fun p : (List ℕ → ℝ × Bool × ℕ) × ℝ ↦ ctPopSize p.1 p.2) =
    fun p ↦ {u : List ℕ | ctAliveAt p.1 p.2 u}.ncard from
    funext fun p ↦ by rw [ctPopSize_def, ctAliveSet_def]]
  refine measurable_ncard_of_measurablePred fun u ↦ ?_
  simp only [ctAliveAt_iff, Set.ofPred_and]
  exact (((measurable_ctBinaryAlive u).comp measurable_fst) (.singleton true)).inter
    ((measurableSet_le ((measurable_ctBirthTime u).comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd
        (((measurable_ctBirthTime u).add (measurable_ctHoldingTime u)).comp measurable_fst)))

private lemma measurableSet_mem_sensBranchSet (w : List ℕ) :
    MeasurableSet {η : SensTreeConfig | w ∈ sensBranchSet η} := by
  rw [show {η : SensTreeConfig | w ∈ sensBranchSet η} =
    {η | sensAlive η w = true} ∪ {η | ancestralResistant η w = true} by
    ext η; simp [mem_sensBranchSet_iff, sensOrAncAlive_iff]]
  exact (measurable_sensAlive w (.singleton true)).union
    (measurable_ancestralResistant w (.singleton true))

private lemma measurableSet_mem_ancestralResistantSet (u : List ℕ) :
    MeasurableSet {η : SensTreeConfig | u ∈ ancestralResistantSet η} := by
  rw [show {η : SensTreeConfig | u ∈ ancestralResistantSet η} =
    (fun η ↦ ancestralResistant η u) ⁻¹' {true} by ext η; simp]
  exact measurable_ancestralResistant u (.singleton true)

private noncomputable def resDescCountOfSensFin (ω : RescueConfig) (w : List ℕ) (t : ℝ) : ℕ := by
  classical exact if (ancestralResistantSet ω.1).Finite then resDescCountOfSens ω w t else 0

private lemma resDescCountOfSensFin_of_finite {ω : RescueConfig}
    (h : (ancestralResistantSet ω.1).Finite) (w : List ℕ) (t : ℝ) :
    resDescCountOfSensFin ω w t = resDescCountOfSens ω w t := by
  classical simp [resDescCountOfSensFin, h]

private lemma measurable_resDescCountOfSensFin (w : List ℕ) (t : ℝ) :
    Measurable fun ω : RescueConfig ↦ resDescCountOfSensFin ω w t := by
  classical
  let term (u : List ℕ) (ω : RescueConfig) : ℝ≥0∞ :=
    if w <+: u then {ω' : RescueConfig | u ∈ ancestralResistantSet ω'.1}.indicator
      (fun ω' ↦ (ctPopSize (ctBinaryShift u ω'.2) (t - sensBirthTime ω'.1 u) : ℝ≥0∞)) ω else 0
  refine measurable_of_eq_indicator_tsum
    ((measurableSet_finite_of_measurablePred measurableSet_mem_ancestralResistantSet).preimage
      measurable_fst) term (fun u ↦ ?_) (fun ω hn ↦ by
        rw [resDescCountOfSensFin, ite_eq_right_iff]; exact fun hfin ↦ absurd hfin hn)
    fun ω hfin ↦ ?_
  · by_cases hwu : w <+: u
    · simp only [term, hwu, ↓reduceIte]
      exact ((measurable_from_nat (α := ℝ≥0∞)).comp (measurable_ctPopSize_uncurry.comp
        (((measurable_ctBinaryShift u).comp measurable_snd).prodMk
          (measurable_const.sub ((measurable_sensBirthTime u).comp measurable_fst))))).indicator
        ((measurableSet_mem_ancestralResistantSet u).preimage measurable_fst)
    · simp only [term, hwu, ↓reduceIte]; exact measurable_const
  · rw [resDescCountOfSensFin_of_finite hfin, resDescCountOfSens_of_finite hfin,
      tsum_eq_sum (s := hfin.toFinset.filter (w <+: ·)), Nat.cast_sum]
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hu
      simp only [term, hu.2, ↓reduceIte,
        Set.indicator_of_mem (s := {ω' : RescueConfig | u ∈ ancestralResistantSet ω'.1}) hu.1]
    · intro u hu; rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hu; by_cases hwu : w <+: u
      · simp only [term, hwu, ↓reduceIte, Set.indicator_of_notMem (s := {ω' : RescueConfig |
          u ∈ ancestralResistantSet ω'.1}) (fun h ↦ hu ⟨h, hwu⟩)]
      · simp only [term, hwu, ↓reduceIte]

private lemma ae_finite_sensBranchSet_rescueCell {b₀ d₀ : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (b₁ d₁ : ℝ) {γ_N : ℝ} (hγN : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] :
    ∀ᵐ ω ∂rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν, (sensBranchSet ω.1).Finite := by
  rw [ae_iff, rescueCellMeasure_def, show {ω : RescueConfig | ¬ (sensBranchSet ω.1).Finite} =
      {η | ¬ (sensBranchSet η).Finite} ×ˢ univ by ext ⟨_, _⟩; simp,
    Measure.prod_prod, measure_univ, mul_one]
  exact ae_iff.mp (ae_finite_sensBranchSet hb₀ hd₀ hγN ν)

/-- Almost-everywhere measurability of `resDescCountOfSens` under `rescueCellMeasure`. -/
theorem aemeasurable_resDescCountOfSens {b₀ d₀ : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (b₁ d₁ : ℝ) {γ_N : ℝ} (hγN : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (w : List ℕ) (t : ℝ) :
    AEMeasurable (fun ω : RescueConfig ↦ resDescCountOfSens ω w t)
      (rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν) :=
  (measurable_resDescCountOfSensFin w t).aemeasurable.congr
    ((ae_finite_sensBranchSet_rescueCell hb₀ hd₀ b₁ d₁ hγN ν).mono fun _ hfin ↦
      resDescCountOfSensFin_of_finite (hfin.subset (ancestralResistantSet_subset_sensBranchSet _))
        w t)

private def sensCellPred (C : SensTreeConfig → Prop) (i : ℕ) (T : ℝ) (w : List ℕ)
    (ω : RescueConfig) : Prop :=
  C ω.1 ∧ (sensBranchSet ω.1).Finite ∧ w ≠ [] ∧ w ∈ sensBranchSet ω.1 ∧
    sensBirthTime ω.1 w ≤ T ∧ resDescCountOfSensFin ω w T = i

private lemma measurableSet_sensCellPred {C : SensTreeConfig → Prop} (hCm : MeasurableSet {η | C η})
    (i : ℕ) (T : ℝ) (w : List ℕ) : MeasurableSet {ω : RescueConfig | sensCellPred C i T w ω} := by
  by_cases hne : w ≠ []
  · simp only [sensCellPred, hne, ne_eq, not_false_eq_true, true_and, Set.ofPred_and]
    exact (hCm.preimage measurable_fst).inter
      (((measurableSet_finite_of_measurablePred measurableSet_mem_sensBranchSet).preimage
        measurable_fst).inter (((measurableSet_mem_sensBranchSet w).preimage measurable_fst).inter
        ((measurableSet_le ((measurable_sensBirthTime w).comp measurable_fst)
          measurable_const).inter
          (measurableSet_eq_fun (measurable_resDescCountOfSensFin w T) measurable_const))))
  · simp [sensCellPred, hne]

private noncomputable def sfsSensWeighted (weight : RescueConfig → List ℕ → ℝ≥0∞)
    (ω : RescueConfig) (i : ℕ) (T : ℝ) : ℝ≥0∞ :=
  ∑' w : List ℕ, {ω' | sensCellPred (fun _ ↦ True) i T w ω'}.indicator (fun ω' ↦ weight ω' w) ω

private abbrev sfsSensCard (ω : RescueConfig) (i : ℕ) (T : ℝ) : ℝ≥0∞ :=
  sfsSensWeighted (fun _ _ ↦ 1) ω i T

private lemma measurable_sfsSensWeighted {weight : RescueConfig → List ℕ → ℝ≥0∞}
    (hw : ∀ w, Measurable fun ω ↦ weight ω w) (i : ℕ) (T : ℝ) :
    Measurable fun ω ↦ sfsSensWeighted weight ω i T :=
  Measurable.tsum fun w ↦ (hw w).indicator (measurableSet_sensCellPred .univ i T w)

private lemma sfsSensWeighted_of_finite (weight : RescueConfig → List ℕ → ℝ≥0∞)
    {ω : RescueConfig} (hfin : (sensBranchSet ω.1).Finite) (i : ℕ) (T : ℝ) :
    sfsSensWeighted weight ω i T =
      ∑ w ∈ hfin.toFinset with w ≠ [] ∧ sensBirthTime ω.1 w ≤ T ∧
          resDescCountOfSens ω w T = i, weight ω w := by
  classical
  have hanc := hfin.subset (ancestralResistantSet_subset_sensBranchSet ω.1)
  rw [sfsSensWeighted, tsum_eq_sum (s := hfin.toFinset.filter fun w ↦ w ≠ [] ∧
      sensBirthTime ω.1 w ≤ T ∧ resDescCountOfSens ω w T = i)]
  · refine Finset.sum_congr rfl fun w hw ↦ ?_; rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hw
    exact Set.indicator_of_mem (s := {ω' | sensCellPred (fun _ ↦ True) i T w ω'}) ⟨trivial, hfin,
      hw.2.1, hw.1, hw.2.2.1, (resDescCountOfSensFin_of_finite hanc w T).trans hw.2.2.2⟩ _
  · intro w hw; rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hw
    exact Set.indicator_of_notMem (s := {ω' | sensCellPred (fun _ ↦ True) i T w ω'}) (fun hc ↦
      hw ⟨hc.2.2.2.1, hc.2.2.1, hc.2.2.2.2.1,
        (resDescCountOfSensFin_of_finite hanc w T).symm.trans hc.2.2.2.2.2⟩) _

private lemma sfsSensitiveCell_eq_sfsSensWeighted (ω : RescueConfig) (i : ℕ) (t : ℝ) :
    (sfsSensitiveCell ω i t : ℝ≥0∞) =
      sfsSensWeighted (fun ω' w ↦ ((ω'.1 w).2.2.2 : ℝ≥0∞)) ω i t := by
  by_cases hfin : (sensBranchSet ω.1).Finite
  · rw [sfsSensitiveCell_of_finite hfin, sfsSensWeighted_of_finite _ hfin, Nat.cast_sum]
  · rw [sfsSensitiveCell_of_infinite hfin, Nat.cast_zero, sfsSensWeighted]; symm
    exact tsum_eq_zero_iff.mpr fun w ↦ Set.indicator_of_notMem
      (s := {ω' | sensCellPred (fun _ ↦ True) i t w ω'}) (fun hc ↦ hfin hc.2.1) _

private lemma sfsSensCard_of_finite {ω : RescueConfig} (hfin : (sensBranchSet ω.1).Finite)
    (i : ℕ) (T : ℝ) :
    sfsSensCard ω i T = ((hfin.toFinset.filter fun w ↦ w ≠ [] ∧ sensBirthTime ω.1 w ≤ T ∧
        resDescCountOfSens ω w T = i).card : ℝ≥0∞) := by
  rw [sfsSensCard, sfsSensWeighted_of_finite _ hfin]; simp

/-- Measurability of `sfsSensitiveCell` for every frequency `i` and time `t`. -/
@[fun_prop]
theorem measurable_sfsSensitiveCell (i : ℕ) (t : ℝ) :
    Measurable fun ω : RescueConfig ↦ sfsSensitiveCell ω i t :=
  (show (fun ω : RescueConfig ↦ sfsSensitiveCell ω i t) = fun ω ↦
      ⌊(sfsSensWeighted (fun ω' w ↦ ((ω'.1 w).2.2.2 : ℝ≥0∞)) ω i t).toReal⌋₊ by
    ext ω; rw [← sfsSensitiveCell_eq_sfsSensWeighted, ENNReal.toReal_natCast, Nat.floor_natCast]) ▸
    Nat.measurable_floor.comp (ENNReal.measurable_toReal.comp
      (measurable_sfsSensWeighted (fun w ↦ (measurable_from_nat (α := ℝ≥0∞)).comp (by fun_prop))
        i t))

/-- Measurability of `popSFSSensitive` for every `N`, frequency `i`, and time `t`. -/
@[fun_prop]
theorem measurable_popSFSSensitive {N : ℕ} (i : ℕ) (t : ℝ) :
    Measurable fun ωs : Fin N → RescueConfig ↦ popSFSSensitive ωs i t := by
  simp_rw [popSFSSensitive_apply]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_sfsSensitiveCell i t).comp (measurable_pi_apply j)

private lemma exists_upper_popSFSSensitive {N : ℕ} (ωs : Fin N → RescueConfig) (T : ℝ) :
    ∃ M : ℕ, ∀ i, M < i → popSFSSensitive ωs i T = 0 := by
  classical
  have hcell (ω : RescueConfig) : ∃ M : ℕ, ∀ i, M < i → sfsSensitiveCell ω i T = 0 := by
    by_cases hfin : (sensBranchSet ω.1).Finite
    · refine ⟨(hfin.toFinset.image (resDescCountOfSens ω · T)).sup id, fun i hi ↦ ?_⟩
      rw [sfsSensitiveCell_of_finite hfin i T]; refine Finset.sum_eq_zero fun w hw ↦ ?_
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hw
      have : resDescCountOfSens ω w T ≤ (hfin.toFinset.image (resDescCountOfSens ω · T)).sup id :=
        Finset.le_sup (f := id)
          (Finset.mem_image_of_mem (resDescCountOfSens ω · T) (hfin.mem_toFinset.mpr hw.1))
      omega
    · exact ⟨0, fun i _ ↦ sfsSensitiveCell_of_infinite hfin i T⟩
  choose M_fn hM_fn using fun j : Fin N ↦ hcell (ωs j)
  refine ⟨Finset.univ.sup M_fn, fun i hi ↦ ?_⟩; rw [popSFSSensitive_apply]
  exact Finset.sum_eq_zero fun j _ ↦
    hM_fn j i (lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ j)) hi)

private lemma popSFSSensitiveInterval_cast_eq_tsum {N : ℕ} (ωs : Fin N → RescueConfig)
    (lam1 t : ℝ) (x₁ x₂ : ℝ≥0∞) : by
    classical
    exact (popSFSSensitiveInterval ωs lam1 t x₁ x₂ : ℝ≥0∞) =
      ∑' i : ℕ, if inLargeFamilyRange lam1 t x₁ x₂ i then
        (popSFSSensitive ωs i t : ℝ≥0∞) else 0 := by
  classical
  obtain ⟨M, hM⟩ := exists_upper_popSFSSensitive ωs t
  rw [popSFSSensitiveInterval_apply, tsum_eq_sum (s := Finset.range (M + 1)) fun i hi ↦ by
      simp only [Finset.mem_range, not_lt] at hi; rw [hM i hi]; split_ifs <;> rfl,
    tsum_eq_sum (s := Finset.range (M + 1)) fun i hi ↦ by
      simp only [Finset.mem_range, not_lt] at hi; rw [hM i hi]; split_ifs <;> simp, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- Measurability of `popSFSSensitiveInterval`. -/
@[fun_prop]
theorem measurable_popSFSSensitiveInterval {N : ℕ} (lam1 t : ℝ) (x₁ x₂ : ℝ≥0∞) :
    Measurable fun ωs : Fin N → RescueConfig ↦ popSFSSensitiveInterval ωs lam1 t x₁ x₂ := by
  classical
  rw [show (fun ωs : Fin N → RescueConfig ↦ popSFSSensitiveInterval ωs lam1 t x₁ x₂) =
      fun ωs ↦ ⌊(∑' i : ℕ, if inLargeFamilyRange lam1 t x₁ x₂ i then
        (popSFSSensitive ωs i t : ℝ≥0∞) else 0).toReal⌋₊ from funext fun ωs ↦ by
    rw [← popSFSSensitiveInterval_cast_eq_tsum, ENNReal.toReal_natCast, Nat.floor_natCast]]
  refine Nat.measurable_floor.comp (ENNReal.measurable_toReal.comp (Measurable.tsum fun i ↦ ?_))
  by_cases hi : inLargeFamilyRange lam1 t x₁ x₂ i
  · simp only [hi, ↓reduceIte]
    exact (measurable_from_nat (α := ℝ≥0∞)).comp (measurable_popSFSSensitive i t)
  · simp [hi]

private def SensFirstThreeEq (η₁ η₂ : SensTreeConfig) : Prop :=
  ∀ v, (η₁ v).1 = (η₂ v).1 ∧ (η₁ v).2.1 = (η₂ v).2.1 ∧ (η₁ v).2.2.1 = (η₂ v).2.2.1

private lemma sensFirstThreeEq_shift {η₁ η₂ : SensTreeConfig} (h : SensFirstThreeEq η₁ η₂)
    (v : List ℕ) : SensFirstThreeEq (sensShift v η₁) (sensShift v η₂) :=
  fun u ↦ by simp only [sensShift_apply]; exact h (v ++ u)

private lemma sensAlive_of_sensFirstThreeEq {η₁ η₂ : SensTreeConfig}
    (h : SensFirstThreeEq η₁ η₂) (u : List ℕ) : sensAlive η₁ u = sensAlive η₂ u := by
  induction u generalizing η₁ η₂ with
  | nil => simp
  | cons i w ih =>
    rw [sensAlive_cons, sensAlive_cons, (h []).2.1, (h []).2.2, ih (sensFirstThreeEq_shift h [i])]

private lemma ancestralResistant_of_sensFirstThreeEq {η₁ η₂ : SensTreeConfig}
    (h : SensFirstThreeEq η₁ η₂) (u : List ℕ) :
    ancestralResistant η₁ u = ancestralResistant η₂ u := by
  cases u with
  | nil => simp
  | cons i w =>
    rw [← List.dropLast_append_getLast (List.cons_ne_nil i w), ancestralResistant_append_singleton,
      ancestralResistant_append_singleton, sensAlive_of_sensFirstThreeEq h, (h _).2.1, (h _).2.2]

private lemma sensBirthTime_of_sensFirstThreeEq {η₁ η₂ : SensTreeConfig}
    (h : SensFirstThreeEq η₁ η₂) (u : List ℕ) : sensBirthTime η₁ u = sensBirthTime η₂ u := by
  induction u generalizing η₁ η₂ with
  | nil => simp
  | cons i w ih =>
    rw [sensBirthTime_cons, sensBirthTime_cons, sensHoldingTime_def, sensHoldingTime_def,
      (h []).1, ih (sensFirstThreeEq_shift h [i])]

private lemma sensFirstThreeEq_invariants {η₁ η₂ : SensTreeConfig} (h : SensFirstThreeEq η₁ η₂) :
    sensBranchSet η₁ = sensBranchSet η₂ ∧ ancestralResistantSet η₁ = ancestralResistantSet η₂ ∧
      ancestralResistantCount η₁ = ancestralResistantCount η₂ := by
  have ha : ancestralResistantSet η₁ = ancestralResistantSet η₂ := by
    ext u; simp [mem_ancestralResistantSet_iff, ancestralResistant_of_sensFirstThreeEq h]
  exact ⟨by ext u; simp [mem_sensBranchSet_iff, sensOrAncAlive_iff,
    sensAlive_of_sensFirstThreeEq h, ancestralResistant_of_sensFirstThreeEq h],
    ha, by simp [ancestralResistantCount_apply, ha]⟩

private lemma resDescCountOfSensFin_of_sensFirstThreeEq {η₁ η₂ : SensTreeConfig}
    (h : SensFirstThreeEq η₁ η₂) (ω₂ : List ℕ → ℝ × Bool × ℕ) (u : List ℕ) (t : ℝ) :
    resDescCountOfSensFin (η₁, ω₂) u t = resDescCountOfSensFin (η₂, ω₂) u t := by
  classical
  have heq := (sensFirstThreeEq_invariants h).2.1
  by_cases hfin : (ancestralResistantSet η₁).Finite
  · have hfin2 : (ancestralResistantSet η₂).Finite := heq ▸ hfin
    rw [resDescCountOfSensFin_of_finite hfin, resDescCountOfSensFin_of_finite hfin2,
      resDescCountOfSens_of_finite hfin, resDescCountOfSens_of_finite hfin2,
      show hfin.toFinset = hfin2.toFinset by ext v; simp [Set.Finite.mem_toFinset, heq]]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [sensBirthTime_of_sensFirstThreeEq h]
  · have hfin2 : ¬ (ancestralResistantSet η₂).Finite := by simpa [heq] using hfin
    simp [resDescCountOfSensFin, hfin, hfin2]

private abbrev SensHead := ℝ × Bool × (ℕ → Bool)

private noncomputable def sensHeadMeasure (b₀ d₀ γ_N : ℝ) : Measure SensHead :=
  (if 0 < b₀ + d₀ then expMeasure (b₀ + d₀) else Measure.dirac 1).prod
    ((bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (b₀ / (b₀ + d₀)))).prod
      (Measure.infinitePi fun _ : ℕ ↦
        bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one γ_N)))

private lemma isProbabilityMeasure_sensHeadMeasure (b₀ d₀ γ_N : ℝ) :
    IsProbabilityMeasure (sensHeadMeasure b₀ d₀ γ_N) := by
  dsimp [sensHeadMeasure]; split_ifs with h <;>
    [have := isProbabilityMeasure_expMeasure h; skip] <;> infer_instance

private def vertexSplitEquiv : SensVertex ≃ᵐ SensHead × ℕ where
  toFun x := ((x.1, x.2.1, x.2.2.1), x.2.2.2)
  invFun p := (p.1.1, p.1.2.1, p.1.2.2, p.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := show Measurable fun x : SensVertex ↦ ((x.1, x.2.1, x.2.2.1), x.2.2.2) by
    fun_prop
  measurable_invFun := show Measurable fun p : SensHead × ℕ ↦ (p.1.1, p.1.2.1, p.1.2.2, p.2) by
    fun_prop

private lemma sensVertexMeasure_map_vertexSplitEquiv (b₀ d₀ γ_N : ℝ) (ν : Measure ℕ) :
    (sensVertexMeasure b₀ d₀ γ_N ν).map vertexSplitEquiv = (sensHeadMeasure b₀ d₀ γ_N).prod ν := by
  have := isProbabilityMeasure_sensHeadMeasure b₀ d₀ γ_N
  have h1 : IsProbabilityMeasure (if 0 < b₀ + d₀ then expMeasure (b₀ + d₀) else Measure.dirac 1) :=
    by split_ifs with h <;> [exact isProbabilityMeasure_expMeasure h; infer_instance]
  have hsymm : ((sensHeadMeasure b₀ d₀ γ_N).prod ν).map vertexSplitEquiv.symm =
      sensVertexMeasure b₀ d₀ γ_N ν := by
    rw [show (vertexSplitEquiv.symm : SensHead × ℕ → SensVertex) =
        Prod.map id MeasurableEquiv.prodAssoc ∘ MeasurableEquiv.prodAssoc from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), sensHeadMeasure, Measure.prodAssoc_prod,
      ← Measure.map_prod_map _ _ measurable_id MeasurableEquiv.prodAssoc.measurable,
      Measure.map_id, Measure.prodAssoc_prod, sensVertexMeasure_def]
  rw [← hsymm, Measure.map_map vertexSplitEquiv.measurable vertexSplitEquiv.symm.measurable,
    show (vertexSplitEquiv ∘ vertexSplitEquiv.symm : SensHead × ℕ → SensHead × ℕ) = id from
      funext vertexSplitEquiv.apply_symm_apply, Measure.map_id]

private lemma infinitePi_prod_map_fst_snd {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ι → Measure α) (ν : ι → Measure β) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.infinitePi fun i ↦ (μ i).prod (ν i)).map
        (MeasurableEquiv.arrowProdEquivProdArrow α β ι) =
      (Measure.infinitePi μ).prod (Measure.infinitePi ν) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow α β ι
  have hsymm : ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map e.symm =
      Measure.infinitePi fun i ↦ (μ i).prod (ν i) := by
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    let Φ (p : (ι → α) × (ι → β)) (i : s) : α × β := (p.1 i, p.2 i)
    have hmap : ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map Φ =
        Measure.pi fun i : s ↦ (μ i).prod (ν i) := by
      rw [show Φ = (MeasurableEquiv.arrowProdEquivProdArrow α β s).symm ∘
          Prod.map (Finset.restrict s) (Finset.restrict s) by ext p i <;> rfl,
        ← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
        Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
      exact (measurePreserving_arrowProdEquivProdArrow α β s _ _).symm.map_eq
    rw [Measure.map_apply e.symm.measurable (.pi s.countable_toSet fun i _ ↦ ht i),
      show e.symm ⁻¹' ((s : Set ι).pi t) = Φ ⁻¹' (Set.univ.pi fun i : s ↦ t i) by
        ext p; simp [e, Φ, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow],
      ← Measure.map_apply (by fun_prop) (.univ_pi fun i : s ↦ ht i), hmap, Measure.pi_pi]
    exact s.prod_coe_sort fun i ↦ ((μ i).prod (ν i)) (t i)
  rw [← hsymm, Measure.map_map e.measurable e.symm.measurable]; simp

private lemma lintegral_sensTree_neutralMut_mul {b₀ d₀ γ_N : ℝ} (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (w : List ℕ) {f : ℕ → ℝ≥0∞} (hf : Measurable f)
    {g : SensTreeConfig → ℝ≥0∞} (hg : Measurable g)
    (hg_inv : ∀ η₁ η₂, SensFirstThreeEq η₁ η₂ → g η₁ = g η₂) :
    ∫⁻ η, f (η w).2.2.2 * g η ∂sensTreeMeasure b₀ d₀ γ_N ν =
      (∫⁻ k : ℕ, f k ∂ν) * ∫⁻ η, g η ∂sensTreeMeasure b₀ d₀ γ_N ν := by
  let μH := sensHeadMeasure b₀ d₀ γ_N
  have := isProbabilityMeasure_sensHeadMeasure b₀ d₀ γ_N
  let ePi := MeasurableEquiv.piCongrRight fun _ : List ℕ ↦ vertexSplitEquiv
  let eArr := MeasurableEquiv.arrowProdEquivProdArrow SensHead ℕ (List ℕ)
  let eTree : SensTreeConfig ≃ᵐ (List ℕ → SensHead) × (List ℕ → ℕ) := ePi.trans eArr
  have hm_ePi : (sensTreeMeasure b₀ d₀ γ_N ν).map ePi =
      Measure.infinitePi fun _ : List ℕ ↦ μH.prod ν := by
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    rw [Measure.map_apply ePi.measurable (.pi s.countable_toSet fun i _ ↦ ht i),
      show ePi ⁻¹' ((s : Set (List ℕ)).pi t) = (s : Set (List ℕ)).pi fun i ↦
        vertexSplitEquiv ⁻¹' t i by ext; exact forall₂_congr fun _ _ ↦ Iff.rfl,
      sensTreeMeasure_def, Measure.infinitePi_pi _ (fun i _ ↦ vertexSplitEquiv.measurable (ht i))]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [← Measure.map_apply vertexSplitEquiv.measurable (ht i),
        sensVertexMeasure_map_vertexSplitEquiv]
  have hmap_tree : (sensTreeMeasure b₀ d₀ γ_N ν).map eTree =
      (Measure.infinitePi fun _ : List ℕ ↦ μH).prod (Measure.infinitePi fun _ : List ℕ ↦ ν) := by
    rw [show (eTree : SensTreeConfig → _) = eArr ∘ ePi from rfl,
      ← Measure.map_map eArr.measurable ePi.measurable, hm_ePi,
      infinitePi_prod_map_fst_snd (fun _ : List ℕ ↦ μH) (fun _ : List ℕ ↦ ν)]
  let g₀ (h : List ℕ → SensHead) : ℝ≥0∞ := g fun v ↦ ((h v).1, (h v).2.1, (h v).2.2, 0)
  have hm_g₀ : Measurable g₀ := hg.comp (measurable_pi_iff.mpr fun _ ↦ by fun_prop)
  have hg_eq (η : SensTreeConfig) : g η = g₀ (eTree η).1 := hg_inv η _ (fun _ ↦ ⟨rfl, rfl, rfl⟩)
  have hm_prod : Measurable fun p : (List ℕ → SensHead) × (List ℕ → ℕ) ↦ f (p.2 w) * g₀ p.1 :=
    (hf.comp (by fun_prop)).mul (hm_g₀.comp measurable_fst)
  have hm1 : Measurable fun p : (List ℕ → SensHead) × (List ℕ → ℕ) ↦ g₀ p.1 :=
    hm_g₀.comp measurable_fst
  have hR : ∫⁻ η, g η ∂sensTreeMeasure b₀ d₀ γ_N ν =
      ∫⁻ h : List ℕ → SensHead, g₀ h ∂Measure.infinitePi fun _ ↦ μH := by
    rw [show g = fun η ↦ g₀ (eTree η).1 from funext hg_eq,
      ← lintegral_map hm1 eTree.measurable, hmap_tree, lintegral_prod _ hm1.aemeasurable]; simp
  rw [hR, show (fun η ↦ f (η w).2.2.2 * g η) = fun η ↦ f ((eTree η).2 w) * g₀ (eTree η).1 from
      funext fun η ↦ by rw [← hg_eq η]; rfl,
    ← lintegral_map hm_prod eTree.measurable, hmap_tree, lintegral_prod _ hm_prod.aemeasurable]
  have hm_fw : Measurable fun m : List ℕ → ℕ ↦ f (m w) := hf.comp (measurable_pi_apply w)
  have h_in (h : List ℕ → SensHead) :
      (∫⁻ m : List ℕ → ℕ, f (m w) * g₀ h ∂Measure.infinitePi fun _ ↦ ν) =
        (∫⁻ k : ℕ, f k ∂ν) * g₀ h := by
    rw [lintegral_mul_const (g₀ h) hm_fw,
      show (∫⁻ m : List ℕ → ℕ, f (m w) ∂Measure.infinitePi fun _ ↦ ν) =
        ∫⁻ k : ℕ, f k ∂(Measure.infinitePi fun _ : List ℕ ↦ ν).map (Function.eval w) from
        (lintegral_map hf (measurable_pi_apply w)).symm, Measure.infinitePi_map_eval]
  simp_rw [h_in]; exact lintegral_const_mul _ hm_g₀

private lemma lintegral_rescueCell_neutralMut_mul {b₀ d₀ b₁ d₁ γ_N : ℝ} (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (w : List ℕ) {f : ℕ → ℝ≥0∞} (hf : Measurable f)
    {F : RescueConfig → ℝ≥0∞} (hF : Measurable F)
    (hF_inv : ∀ η₁ η₂ ω₂, SensFirstThreeEq η₁ η₂ → F (η₁, ω₂) = F (η₂, ω₂)) :
    ∫⁻ ω : RescueConfig, f (ω.1 w).2.2.2 * F ω ∂rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν =
      (∫⁻ k : ℕ, f k ∂ν) * ∫⁻ ω : RescueConfig, F ω ∂rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν := by
  have hm_fF : Measurable fun ω : RescueConfig ↦ f (ω.1 w).2.2.2 * F ω :=
    (hf.comp (by fun_prop)).mul hF
  have h_in (η : SensTreeConfig) :
      (∫⁻ ω₂ : List ℕ → ℝ × Bool × ℕ, f (η w).2.2.2 * F (η, ω₂) ∂ctBinaryTreeMeasure b₁ d₁ ν) =
        f (η w).2.2.2 * ∫⁻ ω₂ : List ℕ → ℝ × Bool × ℕ, F (η, ω₂) ∂ctBinaryTreeMeasure b₁ d₁ ν :=
    lintegral_const_mul (f (η w).2.2.2) (hF.comp (measurable_const.prodMk measurable_id))
  rw [rescueCellMeasure_def, lintegral_prod _ hm_fF.aemeasurable, lintegral_prod _ hF.aemeasurable]
  simp_rw [h_in]
  exact lintegral_sensTree_neutralMut_mul ν w hf hF.lintegral_prod_right' fun η₁ η₂ h ↦
    lintegral_congr fun ω₂ ↦ hF_inv η₁ η₂ ω₂ h

private lemma indicator_sfsSensWeighted_eq_tsum (weight : RescueConfig → List ℕ → ℝ≥0∞)
    {C : SensTreeConfig → Prop} (i : ℕ) (T : ℝ) (ω : RescueConfig) :
    ({ω' : RescueConfig | C ω'.1}.indicator (fun ω' ↦ sfsSensWeighted weight ω' i T) ω) =
      ∑' w : List ℕ, weight ω w *
        ({ω' : RescueConfig | sensCellPred C i T w ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) := by
  by_cases hC : C ω.1
  · rw [Set.indicator_of_mem (s := {ω' : RescueConfig | C ω'.1}) hC, sfsSensWeighted]
    refine tsum_congr fun w ↦ ?_; by_cases hp : sensCellPred (fun _ ↦ True) i T w ω
    · rw [Set.indicator_of_mem (s := {ω' | sensCellPred (fun _ ↦ True) i T w ω'}) hp,
        Set.indicator_of_mem (s := {ω' | sensCellPred C i T w ω'}) ⟨hC, hp.2⟩, mul_one]
    · rw [Set.indicator_of_notMem (s := {ω' | sensCellPred (fun _ ↦ True) i T w ω'}) hp,
        Set.indicator_of_notMem (s := {ω' | sensCellPred C i T w ω'})
          (fun hc ↦ hp ⟨trivial, hc.2⟩), mul_zero]
  · rw [Set.indicator_of_notMem (s := {ω' : RescueConfig | C ω'.1}) hC]; symm
    exact tsum_eq_zero_iff.mpr fun w ↦ by
      rw [Set.indicator_of_notMem (s := {ω' | sensCellPred C i T w ω'}) (fun hc ↦ hC hc.1),
        mul_zero]

private lemma lintegral_sfsSensitiveCell_set {b₀ d₀ : ℝ} (_hb₀ : 0 < b₀) (_hd₀ : b₀ < d₀)
    (b₁ d₁ : ℝ) {γ_N : ℝ} (_hγN : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {C : SensTreeConfig → Prop} (hCm : MeasurableSet {η | C η})
    (hCinv : ∀ η₁ η₂, SensFirstThreeEq η₁ η₂ → (C η₁ ↔ C η₂)) (i : ℕ) (T : ℝ) :
    ∫⁻ ω_c in {ω_c : RescueConfig | C ω_c.1}, (sfsSensitiveCell ω_c i T : ℝ≥0∞)
        ∂rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν =
      (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν) *
        ∫⁻ ω_c in {ω_c : RescueConfig | C ω_c.1}, sfsSensCard ω_c i T
          ∂rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν := by
  let EC : Set RescueConfig := {ω_c | C ω_c.1}
  have hEC : MeasurableSet EC := hCm.preimage measurable_fst
  let term (w : List ℕ) (ω_c : RescueConfig) : ℝ≥0∞ :=
    {ω' | sensCellPred C i T w ω'}.indicator (fun _ ↦ 1) ω_c
  have hm_term (w : List ℕ) : Measurable (term w) :=
    measurable_const.indicator (measurableSet_sensCellPred hCm i T w)
  have hterm_inv (w : List ℕ) (η₁ η₂ : SensTreeConfig) (ω₂ : List ℕ → ℝ × Bool × ℕ)
      (h : SensFirstThreeEq η₁ η₂) : term w (η₁, ω₂) = term w (η₂, ω₂) := by
    have hiff : sensCellPred C i T w (η₁, ω₂) ↔ sensCellPred C i T w (η₂, ω₂) := by
      simp only [sensCellPred, hCinv η₁ η₂ h, (sensFirstThreeEq_invariants h).1,
        sensBirthTime_of_sensFirstThreeEq h, resDescCountOfSensFin_of_sensFirstThreeEq h]
    dsimp only [term]; by_cases hm : sensCellPred C i T w (η₂, ω₂)
    · rw [Set.indicator_of_mem (s := {ω' | sensCellPred C i T w ω'}) (hiff.mpr hm),
        Set.indicator_of_mem (s := {ω' | sensCellPred C i T w ω'}) hm]
    · rw [Set.indicator_of_notMem (s := {ω' | sensCellPred C i T w ω'}) (mt hiff.mp hm),
        Set.indicator_of_notMem (s := {ω' | sensCellPred C i T w ω'}) hm]
  have hm_mul (w : List ℕ) :
      Measurable fun ω_c : RescueConfig ↦ ((ω_c.1 w).2.2.2 : ℝ≥0∞) * term w ω_c :=
    ((measurable_from_nat (α := ℝ≥0∞)).comp (by fun_prop)).mul (hm_term w)
  rw [← lintegral_indicator hEC, show EC.indicator (fun ω' ↦ (sfsSensitiveCell ω' i T : ℝ≥0∞)) =
      fun ω_c ↦ ∑' w : List ℕ, ((ω_c.1 w).2.2.2 : ℝ≥0∞) * term w ω_c from funext fun ω_c ↦ by
        simp_rw [sfsSensitiveCell_eq_sfsSensWeighted]
        exact indicator_sfsSensWeighted_eq_tsum (fun ω' w ↦ ((ω'.1 w).2.2.2 : ℝ≥0∞)) i T ω_c,
    lintegral_tsum fun w ↦ (hm_mul w).aemeasurable,
    tsum_congr fun w ↦ lintegral_rescueCell_neutralMut_mul ν w (measurable_from_nat (α := ℝ≥0∞))
      (hm_term w) (hterm_inv w),
    ENNReal.tsum_mul_left, ← lintegral_tsum fun w ↦ (hm_term w).aemeasurable,
    ← show EC.indicator (fun ω' ↦ sfsSensCard ω' i T) = fun ω_c ↦ ∑' w : List ℕ, term w ω_c from
      funext fun ω_c ↦ by
        dsimp only [term]; simpa only [one_mul] using
          indicator_sfsSensWeighted_eq_tsum (fun _ _ ↦ 1) i T ω_c,
    lintegral_indicator hEC]

/-! ### 2. Multi-ancestral remainder, integrability, and exact decomposition (Eqs. (21)–(22)) -/

/-- Multi-ancestral sensitive-origin remainder `R̃(N, i)` (`\label{def:QNRtN}`,
`main.tex:708`) accounting for trees with at least two ancestral resistant cells. -/
def sensitiveMultiRemainder (b₀ d₀ b₁ d₁ γ α t : ℝ) (ν : Measure ℕ) (N i : ℕ) : ℝ :=
  (N : ℝ) * ∫ ω_c in {ω_c : RescueConfig | 2 ≤ ancestralResistantCount ω_c.1},
    (sfsSensitiveCell ω_c i (timeScale t N) : ℝ)
    ∂rescueCellMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν

theorem sensitiveMultiRemainder_def :
    sensitiveMultiRemainder = fun (b₀ d₀ b₁ d₁ γ α t : ℝ) (ν : Measure ℕ) (N i : ℕ) ↦
      (N : ℝ) * ∫ ω_c in {ω_c : RescueConfig | 2 ≤ ancestralResistantCount ω_c.1},
        (sfsSensitiveCell ω_c i (timeScale t N) : ℝ)
        ∂rescueCellMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν := by rfl

@[simp, grind =]
theorem sensitiveMultiRemainder_apply (b₀ d₀ b₁ d₁ γ α t : ℝ) (ν : Measure ℕ) (N i : ℕ) :
    sensitiveMultiRemainder b₀ d₀ b₁ d₁ γ α t ν N i =
      (N : ℝ) * ∫ ω_c in {ω_c : RescueConfig | 2 ≤ ancestralResistantCount ω_c.1},
        (sfsSensitiveCell ω_c i (timeScale t N) : ℝ)
        ∂rescueCellMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν := by rfl

/-- Nonnegativity of `sensitiveMultiRemainder`. -/
theorem sensitiveMultiRemainder_nonneg (b₀ d₀ b₁ d₁ γ α t : ℝ) (ν : Measure ℕ) (N i : ℕ) :
    0 ≤ sensitiveMultiRemainder b₀ d₀ b₁ d₁ γ α t ν N i :=
  mul_nonneg (Nat.cast_nonneg N) (setIntegral_nonneg (measurableSet_le measurable_const
    (measurable_ancestralResistantCount.comp measurable_fst)) fun _ _ ↦ Nat.cast_nonneg _)

/-- On trees with zero ancestral resistant cells, `sfsSensitiveCell ω i T = 0` for all `i ≥ 1`. -/
theorem sfsSensitiveCell_eq_zero_of_ancestralResistantCount_zero {ω : RescueConfig}
    (hfin : (sensBranchSet ω.1).Finite) (h0 : ancestralResistantCount ω.1 = 0)
    {i : ℕ} (hi : 1 ≤ i) (T : ℝ) : sfsSensitiveCell ω i T = 0 := by
  have hanc_fin := hfin.subset (ancestralResistantSet_subset_sensBranchSet ω.1)
  have hanc_empty : ancestralResistantSet ω.1 = ∅ := by
    rw [← Set.ncard_eq_zero hanc_fin, ← ancestralResistantCount_apply]; exact h0
  rw [sfsSensitiveCell_of_finite hfin i T]; refine Finset.sum_eq_zero fun w hw ↦ ?_
  rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hw; exfalso
  have hto : hanc_fin.toFinset = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
    rw [Set.Finite.mem_toFinset, hanc_empty] at hu; exact hu
  have : resDescCountOfSens ω w T = 0 := by rw [resDescCountOfSens_of_finite hanc_fin]; simp [hto]
  omega

private lemma prefix_mem_sensBranchSet_of_ancestralResistant {η : SensTreeConfig}
    {w u₀ : List ℕ} (hu₀ : u₀ ∈ ancestralResistantSet η) (hwu : w <+: u₀) :
    w ∈ sensBranchSet η := by
  by_cases hweq : w = u₀
  · subst hweq; exact ancestralResistantSet_subset_sensBranchSet η hu₀
  · rcases hwu with ⟨v, rfl⟩; cases v with
    | nil => exact absurd (by simp) hweq
    | cons k v' =>
      have ha := sensAlive_dropLast_of_sensOrAncAlive
        (mem_sensBranchSet_iff.mp (ancestralResistantSet_subset_sensBranchSet η hu₀)) (by simp)
      rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil k v'), sensAlive_append,
        Bool.and_eq_true] at ha
      exact mem_sensBranchSet_iff.mpr (sensOrAncAlive_iff.mpr (Or.inl ha.1))

private lemma card_filter_nonempty_prefix {η : SensTreeConfig}
    (hfin : (sensBranchSet η).Finite) {u₀ : List ℕ} (hu₀ : u₀ ∈ ancestralResistantSet η) :
    (hfin.toFinset.filter fun w ↦ w ≠ [] ∧ w <+: u₀).card = u₀.length := by
  refine (Finset.card_bij (t := Finset.Icc 1 u₀.length) (fun w _ ↦ w.length)
      (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ hlen ↦ ?_) (fun k hk ↦ ?_)).trans
      (by simp [Nat.card_Icc])
  · rw [Finset.mem_filter] at hw
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (mt List.length_eq_zero_iff.mp hw.2.1),
      hw.2.2.length_le⟩
  · rw [Finset.mem_filter] at hw₁ hw₂; rcases hw₁.2.2 with ⟨_, ht₁⟩; rcases hw₂.2.2 with ⟨_, ht₂⟩
    simpa [List.take_left, hlen] using congrArg (List.take w₁.length) (ht₁.trans ht₂.symm)
  · rw [Finset.mem_Icc] at hk; have hlen : (u₀.take k).length = k := List.length_take_of_le hk.2
    exact ⟨u₀.take k, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr
      (prefix_mem_sensBranchSet_of_ancestralResistant hu₀ (List.take_prefix k u₀)),
      fun h0 ↦ by have := congrArg List.length h0; rw [hlen, List.length_nil] at this; omega,
      List.take_prefix k u₀⟩, hlen⟩

private lemma sfsSensCard_eq_of_ancestralResistantCount_one {ω : RescueConfig}
    (hfin : (sensBranchSet ω.1).Finite) (h1 : ancestralResistantCount ω.1 = 1)
    {i : ℕ} (hi : 1 ≤ i) (T : ℝ) :
    sfsSensCard ω i T = ∑' u : List ℕ, (ancestralResistantSet ω.1).indicator (fun u ↦
      if sensBirthTime ω.1 u ≤ T ∧ ctPopSize (ctBinaryShift u ω.2) (T - sensBirthTime ω.1 u) = i
      then (u.length : ℝ≥0∞) else 0) u := by
  have hanc_fin := hfin.subset (ancestralResistantSet_subset_sensBranchSet ω.1)
  obtain ⟨u₀, hu₀⟩ := Set.ncard_eq_one.mp (by rw [← ancestralResistantCount_apply]; exact h1)
  have hu₀_mem : u₀ ∈ ancestralResistantSet ω.1 := by simp [hu₀]
  have hto : hanc_fin.toFinset = {u₀} := by
    ext u; rw [Set.Finite.mem_toFinset, hu₀, Set.mem_singleton_iff, Finset.mem_singleton]
  have hres (w : List ℕ) : resDescCountOfSens ω w T =
      if w <+: u₀ then ctPopSize (ctBinaryShift u₀ ω.2) (T - sensBirthTime ω.1 u₀) else 0 := by
    rw [resDescCountOfSens_of_finite hanc_fin, hto]; by_cases hwu : w <+: u₀ <;>
      simp [Finset.sum_filter, hwu]
  have hle_of_pop (hpop : ctPopSize (ctBinaryShift u₀ ω.2) (T - sensBirthTime ω.1 u₀) = i) :
      sensBirthTime ω.1 u₀ ≤ T := by
    by_contra hlt; push Not at hlt
    have hem : ctAliveSet (ctBinaryShift u₀ ω.2) (T - sensBirthTime ω.1 u₀) = ∅ := by
      ext v; simp only [mem_ctAliveSet_iff, ctAliveAt_iff, mem_empty_iff_false, iff_false]
      intro ⟨_, hle, _⟩; linarith [ctBirthTime_nonneg (ctBinaryShift u₀ ω.2) v]
    have : ctPopSize (ctBinaryShift u₀ ω.2) (T - sensBirthTime ω.1 u₀) = 0 := by
      rw [ctPopSize_def, hem, Set.ncard_empty]
    omega
  rw [sfsSensCard_of_finite hfin, tsum_eq_single u₀
    (fun _ hu ↦ Set.indicator_of_notMem (by simp [hu₀, hu]) _), Set.indicator_of_mem hu₀_mem]
  split_ifs with hcond
  · rw [show (hfin.toFinset.filter fun w ↦ w ≠ [] ∧ sensBirthTime ω.1 w ≤ T ∧
        resDescCountOfSens ω w T = i) = hfin.toFinset.filter fun w ↦ w ≠ [] ∧ w <+: u₀ by
      ext w; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, hres]
      refine ⟨fun ⟨hw1, hw2, _, hw4⟩ ↦ ?_, fun ⟨hw1, hw2, hw3⟩ ↦
        ⟨hw1, hw2, (sensBirthTime_le_of_prefix hw3).trans hcond.1, by simp [hw3, hcond.2]⟩⟩
      by_cases hwu : w <+: u₀; exacts [⟨hw1, hw2, hwu⟩, by simp [hwu] at hw4; omega],
      card_filter_nonempty_prefix hfin hu₀_mem]
  · rw [show (hfin.toFinset.filter fun w ↦ w ≠ [] ∧ sensBirthTime ω.1 w ≤ T ∧
        resDescCountOfSens ω w T = i) = ∅ from Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
      rw [Finset.mem_filter, hres] at hw; by_cases hwu : w <+: u₀
      · simp only [hwu, ↓reduceIte] at hw; exact hcond ⟨hle_of_pop hw.2.2.2, hw.2.2.2⟩
      · simp only [hwu, ↓reduceIte] at hw; omega]; simp

private lemma card_filter_of_finite_le_ancestralDepthSum {ω : RescueConfig}
    (hfin : (sensBranchSet ω.1).Finite) (T : ℝ) {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ i, P i → 1 ≤ i) :
    (∑' i : ℕ, if P i then sfsSensCard ω i T else 0) ≤ (ancestralDepthSum ω.1 : ℝ≥0∞) := by
  classical
  have hanc_fin := hfin.subset (ancestralResistantSet_subset_sensBranchSet ω.1)
  let F_i := hfin.toFinset.image (resDescCountOfSens ω · T)
  rw [tsum_eq_sum (s := F_i) fun i hi ↦ by
    split_ifs
    · rw [sfsSensCard_of_finite hfin, show (hfin.toFinset.filter fun w ↦ w ≠ [] ∧
        sensBirthTime ω.1 w ≤ T ∧ resDescCountOfSens ω w T = i) = ∅ from
        Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
          rw [Finset.mem_filter] at hw; exact hi (Finset.mem_image.mpr ⟨w, hw.1, hw.2.2.2⟩)]; simp
    · rfl]
  refine (show (∑ i ∈ F_i, if P i then sfsSensCard ω i T else 0) ≤
      ((∑ i ∈ F_i.filter P, (hfin.toFinset.filter fun w ↦ w ≠ [] ∧
        sensBirthTime ω.1 w ≤ T ∧ resDescCountOfSens ω w T = i).card : ℕ) : ℝ≥0∞) by
    rw [Nat.cast_sum, ← Finset.sum_filter]
    exact Finset.sum_le_sum fun i _ ↦ (sfsSensCard_of_finite hfin i T).le).trans ?_
  rw [Nat.cast_le, ← Finset.card_biUnion]
  · have hsub : (F_i.filter P).biUnion (fun i ↦ hfin.toFinset.filter fun w ↦ w ≠ [] ∧
          sensBirthTime ω.1 w ≤ T ∧ resDescCountOfSens ω w T = i) ⊆
        hanc_fin.toFinset.biUnion fun u ↦ hfin.toFinset.filter fun w ↦ w ≠ [] ∧ w <+: u := by
      intro w hw; rcases Finset.mem_biUnion.mp hw with ⟨i, hi, hw_i⟩
      rw [Finset.mem_filter] at hi hw_i
      have hne0 : resDescCountOfSens ω w T ≠ 0 := by have := hP i hi.2; omega
      rw [resDescCountOfSens_of_finite hanc_fin] at hne0
      obtain ⟨u, hu, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0; rw [Finset.mem_filter] at hu
      exact Finset.mem_biUnion.mpr ⟨u, hu.1, Finset.mem_filter.mpr ⟨hw_i.1, hw_i.2.1, hu.2⟩⟩
    calc _ ≤ (hanc_fin.toFinset.biUnion fun u ↦
            hfin.toFinset.filter fun w ↦ w ≠ [] ∧ w <+: u).card := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ hanc_fin.toFinset, (hfin.toFinset.filter fun w ↦ w ≠ [] ∧ w <+: u).card :=
          Finset.card_biUnion_le
      _ = ∑ u ∈ hanc_fin.toFinset, u.length := Finset.sum_congr rfl fun u hu ↦
          card_filter_nonempty_prefix hfin (hanc_fin.mem_toFinset.mp hu)
      _ = ancestralDepthSum ω.1 := (ancestralDepthSum_of_finite hanc_fin).symm
  · intro i _ j _ hij; exact Finset.disjoint_left.mpr fun w hwi hwj ↦ by
      rw [Finset.mem_filter] at hwi hwj; exact hij (hwi.2.2.2.symm.trans hwj.2.2.2)

private lemma sfsSensCard_le_ancestralDepthSum {ω : RescueConfig}
    (hfin : (sensBranchSet ω.1).Finite) {i : ℕ} (hi : 1 ≤ i) (T : ℝ) :
    sfsSensCard ω i T ≤ (ancestralDepthSum ω.1 : ℝ≥0∞) := by
  have h1 := card_filter_of_finite_le_ancestralDepthSum hfin T (P := (· = i)) fun _ hk ↦ hk ▸ hi
  rwa [tsum_eq_single i (fun _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h1

private lemma lintegral_natCast_eq_ofReal_integral (ν : Measure ℕ)
    (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) :
    (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν) = ENNReal.ofReal (∫ k : ℕ, (k : ℝ) ∂ν) := by
  rw [show (fun k : ℕ ↦ (k : ℝ≥0∞)) = fun k : ℕ ↦ ENNReal.ofReal (k : ℝ) from
      funext fun k ↦ (ENNReal.ofReal_natCast k).symm,
    ofReal_integral_eq_lintegral_ofReal hν_int (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]

/-- Integrability of `sfsSensitiveCell` under `rescueCellMeasure` for every `i ≥ 1` and `T`. -/
theorem integrable_sfsSensitiveCell {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (b₁ d₁ : ℝ) (hγN : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) {i : ℕ} (hi : 1 ≤ i) (T : ℝ) :
    Integrable (fun ω : RescueConfig ↦ (sfsSensitiveCell ω i T : ℝ))
      (rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν) := by
  refine ⟨(measurable_from_nat.comp (measurable_sfsSensitiveCell i T)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
  simp_rw [ENNReal.ofReal_natCast]
  rw [← Measure.restrict_univ (μ := rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν),
    show (univ : Set RescueConfig) = {ω : RescueConfig | (fun _ : SensTreeConfig ↦ True) ω.1} by
      simp, lintegral_sfsSensitiveCell_set hb₀ hd₀ b₁ d₁ hγN ν .univ (fun _ _ _ ↦ Iff.rfl) i T]
  have hcard_le : (∫⁻ ω in {ω : RescueConfig | (fun _ : SensTreeConfig ↦ True) ω.1},
      sfsSensCard ω i T ∂rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν) ≤
      ∫⁻ η : SensTreeConfig, (ancestralDepthSum η : ℝ≥0∞) ∂sensTreeMeasure b₀ d₀ γ_N ν := by
    simp only [ofPred_true, Measure.restrict_univ]
    calc _ ≤ ∫⁻ ω : RescueConfig, (ancestralDepthSum ω.1 : ℝ≥0∞)
            ∂rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν :=
          lintegral_mono_ae ((ae_finite_sensBranchSet_rescueCell hb₀ hd₀ b₁ d₁ hγN ν).mono
            fun _ hfin ↦ sfsSensCard_le_ancestralDepthSum hfin hi T)
      _ = _ := by
          rw [rescueCellMeasure_def, lintegral_prod (fun ω : RescueConfig ↦
            (ancestralDepthSum ω.1 : ℝ≥0∞)) ((measurable_from_nat (α := ℝ≥0∞)).comp
              (measurable_ancestralDepthSum.comp measurable_fst)).aemeasurable]; simp
  refine (mul_le_mul_right hcard_le _).trans_lt (ENNReal.mul_lt_top
    (by rw [lintegral_natCast_eq_ofReal_integral ν hν_int]; exact ENNReal.ofReal_lt_top) ?_)
  rw [show (fun η : SensTreeConfig ↦ (ancestralDepthSum η : ℝ≥0∞)) =
      fun η ↦ ENNReal.ofReal (ancestralDepthSum η : ℝ) from
      funext fun _ ↦ (ENNReal.ofReal_natCast _).symm,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_ancestralDepthSum hb₀ hd₀ hγN ν)
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
  exact ENNReal.ofReal_lt_top

/-- Integrability of `popSFSSensitive` under `rescuePopMeasure` for every `i ≥ 1`, `N`, and `T`. -/
theorem integrable_popSFSSensitive {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (b₁ d₁ : ℝ) (hγN : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) (N : ℕ) {i : ℕ} (hi : 1 ≤ i) (T : ℝ) :
    Integrable (fun ωs : Fin N → RescueConfig ↦ (popSFSSensitive ωs i T : ℝ))
      (rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N) := by
  rw [show (fun ωs : Fin N → RescueConfig ↦ (popSFSSensitive ωs i T : ℝ)) =
    fun ωs ↦ ∑ j : Fin N, (sfsSensitiveCell (ωs j) i T : ℝ) from
    funext fun ωs ↦ by simp [popSFSSensitive_apply]]
  refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
  have hcell := integrable_sfsSensitiveCell hb₀ hd₀ b₁ d₁ hγN ν hν_int hi T
  have hmp : MeasurePreserving (fun ωs : Fin N → RescueConfig ↦ ωs j)
      (rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N) (rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν) := by
    rw [rescuePopMeasure_def]; exact measurePreserving_eval _ j
  exact (hmp.integrable_comp hcell.aestronglyMeasurable).mpr hcell

private lemma ctBinaryTreeMeasure_eq_ofReal_bdTransitionKernel {b₁ d₁ : ℝ}
    (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {r : ℝ} (hr : 0 ≤ r) {i : ℕ} (hi : 1 ≤ i) :
    ctBinaryTreeMeasure b₁ d₁ ν {ω₂ | ctPopSize ω₂ r = i} =
      ENNReal.ofReal (bdTransitionKernel b₁ d₁ i (Real.exp (-lambda1 b₁ d₁ * r))) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real,
    ctBinaryTreeMeasure_real_ctPopSize_eq hd₁ hb₁ ν hr hi, bdTransitionKernel_apply, lambda1_apply]
  have hb₁pos := lt_of_le_of_lt hd₁ hb₁
  have hden : 1 - d₁ / b₁ * Real.exp (-((b₁ - d₁) * r)) ≠ 0 := by
    have hdb : d₁ / b₁ < 1 := (div_lt_one hb₁pos).mpr hb₁
    have := Real.exp_le_one_iff.mpr (by nlinarith [sub_pos.mpr hb₁] : -((b₁ - d₁) * r) ≤ 0)
    nlinarith [div_nonneg hd₁ hb₁pos.le]
  congr 1; simp_rw [show -(b₁ - d₁) * r = -((b₁ - d₁) * r) by ring]; field_simp [hb₁pos.ne', hden]

private lemma tsum_gammaPDF_geom_mul_gen_eq {δ x s : ℝ} (hδ : 0 < δ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    (∑' g : ℕ, if 1 ≤ g then
        ENNReal.ofReal (x * (1 - x) ^ (g - 1) * (g : ℝ)) * gammaPDF (g : ℝ) δ s else 0) =
      if 0 ≤ s then
        ENNReal.ofReal (x * δ * (1 + s * δ * (1 - x)) * Real.exp (-s * δ * x))
      else 0 := by
  by_cases hs : 0 ≤ s
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h]
    have hx0 := hx.1.le; have hx1 := (sub_pos.mpr hx.2).le; let z := (1 - x) * δ * s
    have hsum : HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) * (z ^ k / k.factorial))
        ((1 + z) * Real.exp z) := by
      have hexp := NormedSpace.expSeries_div_hasSum_exp z; rw [← Real.exp_eq_exp_ℝ] at hexp
      have hk_sum : HasSum (fun k : ℕ ↦ (k : ℝ) * (z ^ k / k.factorial)) (z * Real.exp z) := by
        rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
        refine (hexp.mul_left z).congr_fun fun m ↦ ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ']
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hm1]
      convert hk_sum.add hexp using 1 <;> [ext k; skip] <;> ring
    have heq (k : ℕ) : (if 1 ≤ k + 1 then ENNReal.ofReal (x * (1 - x) ^ (k + 1 - 1) *
          ((k + 1 : ℕ) : ℝ)) * gammaPDF ((k + 1 : ℕ) : ℝ) δ s else 0) =
        ENNReal.ofReal (x * δ * Real.exp (-(δ * s)) * (((k : ℝ) + 1) * (z ^ k / k.factorial))) := by
      simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      rw [gammaPDF, TauCeti.Probability.gammaPDFReal_nat_eq (by omega) hs, Nat.add_sub_cancel,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp only [z]; push_cast; rw [pow_succ', mul_pow, mul_pow]; ring
    have hsum' := hsum.mul_left (x * δ * Real.exp (-(δ * s)))
    rw [tsum_eq_zero_add' CompleteLattice.summable, ite_eq_right_iff.mpr (by omega), zero_add,
      tsum_congr heq, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum'.summable,
      hsum'.tsum_eq]
    congr 1; dsimp only [z]; rw [show x * δ * Real.exp (-(δ * s)) * ((1 + (1 - x) * δ * s) *
      Real.exp ((1 - x) * δ * s)) = x * δ * (1 + s * δ * (1 - x)) *
        (Real.exp (-(δ * s)) * Real.exp ((1 - x) * δ * s)) by ring, ← Real.exp_add]; congr 2; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs]
    exact tsum_eq_zero_iff.mpr fun _ ↦ by
      split_ifs <;> [rw [gammaPDF_of_neg (not_le.mp hs), mul_zero]; rfl]

private lemma lintegral_sfsSensitiveCell_ancestralEvent_one {b₀ d₀ b₁ d₁ ω γ α t : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) (ht : 0 ≤ t) {N : ℕ}
    (hγN : gammaSeq γ α N ∈ Ico (0 : ℝ) 1) {i : ℕ} (hi : 1 ≤ i) :
    (N : ℝ≥0∞) * ∫⁻ ω_c in {ω_c : RescueConfig | ω_c.1 ∈ ancestralEvent 1},
        (sfsSensitiveCell ω_c i (timeScale t N) : ℝ≥0∞)
        ∂rescueCellMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν =
      ENNReal.ofReal (sensitiveSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i) := by
  have hω_nn : 0 ≤ ω := by
    linarith [integral_nonneg (μ := ν) fun k : ℕ ↦ Nat.cast_nonneg (α := ℝ) k]
  have hsp := lintegral_sfsSensitiveCell_set hb₀ hd₀ b₁ d₁ hγN ν
    (C := (· ∈ ancestralEvent 1)) (measurableSet_ancestralEvent 1)
    (fun _ _ h ↦ by simp only [mem_ancestralEvent_iff, (sensFirstThreeEq_invariants h).2.2])
    i (timeScale t N)
  by_cases hN0 : N = 0
  · subst hN0; simp [sensitiveSingleTerm_apply]
  rcases eq_or_lt_of_le hω_nn with hω0 | hω_pos
  · have hk0 : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν) = 0 := by
      rw [lintegral_natCast_eq_ofReal_integral ν hν_int, hν_mean, ← hω0, zero_div,
        ENNReal.ofReal_zero]
    rw [hsp, hk0, zero_mul, mul_zero, ← hω0, sensitiveSingleTerm_apply]; simp
  have hN : 1 ≤ N := Nat.pos_of_ne_zero hN0
  let T := timeScale t N; have hT : 0 ≤ T := timeScale_nonneg ht hN
  let γ_N := gammaSeq γ α N; let S := sensTreeMeasure b₀ d₀ γ_N ν
  let R := ctBinaryTreeMeasure b₁ d₁ ν
  change (N : ℝ≥0∞) * ∫⁻ ω_c in {ω_c : RescueConfig | (· ∈ ancestralEvent 1) ω_c.1},
      (sfsSensitiveCell ω_c i T : ℝ≥0∞) ∂rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν = _
  rw [hsp, lintegral_natCast_eq_ofReal_integral ν hν_int, hν_mean]
  let κ (s : ℝ) : ℝ≥0∞ := if s ≤ T then
    ENNReal.ofReal (bdTransitionKernel b₁ d₁ i (Real.exp (-lambda1 b₁ d₁ * (T - s)))) else 0
  have hm_κ : Measurable κ := Measurable.ite (measurableSet_le measurable_id measurable_const)
    (ENNReal.measurable_ofReal.comp (by
      simp only [bdTransitionKernel_def]
      exact measurable_const.mul ((Continuous.measurable (by fun_prop)).div
        (Continuous.measurable (by fun_prop))))) measurable_const
  let F (u : List ℕ) (s : ℝ) : ℝ≥0∞ := (u.length : ℝ≥0∞) * κ s
  have hm_card : Measurable (sfsSensCard · i T) :=
    measurable_sfsSensWeighted (fun _ ↦ measurable_const) i T
  have hinner_eq : ∫⁻ ω_c in {ω_c : RescueConfig | (· ∈ ancestralEvent 1) ω_c.1},
        sfsSensCard ω_c i T ∂rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν =
      ∫⁻ η in ancestralEvent 1,
        ∑' u : List ℕ, (ancestralResistantSet η).indicator (fun u ↦ F u (sensBirthTime η u)) u
        ∂S := by
    rw [show {ω_c : RescueConfig | (· ∈ ancestralEvent 1) ω_c.1} = ancestralEvent 1 ×ˢ univ by
        ext ⟨_, _⟩; simp,
      ← lintegral_indicator ((measurableSet_ancestralEvent 1).prod .univ), rescueCellMeasure_def,
      lintegral_prod _ (hm_card.indicator
        ((measurableSet_ancestralEvent 1).prod .univ)).aemeasurable,
      ← lintegral_indicator (measurableSet_ancestralEvent 1)]
    refine lintegral_congr_ae ((ae_finite_sensBranchSet hb₀ hd₀ hγN ν).mono fun η hfin ↦ ?_)
    dsimp only; by_cases hη : η ∈ ancestralEvent 1
    · obtain ⟨u₀, hu₀⟩ := Set.ncard_eq_one.mp
        (by rw [← ancestralResistantCount_apply]; exact mem_ancestralEvent_iff.mp hη)
      have hu₀_mem : u₀ ∈ ancestralResistantSet η := by simp [hu₀]
      rw [Set.indicator_of_mem hη, lintegral_congr fun ω₂ ↦ by
          rw [Set.indicator_of_mem (s := ancestralEvent 1 ×ˢ univ) ⟨hη, mem_univ _⟩,
            sfsSensCard_eq_of_ancestralResistantCount_one hfin (mem_ancestralEvent_iff.mp hη) hi T,
            tsum_eq_single u₀ (fun _ hu ↦ Set.indicator_of_notMem (by simp [hu₀, hu]) _),
            Set.indicator_of_mem hu₀_mem],
        tsum_eq_single u₀ (fun _ hu ↦ Set.indicator_of_notMem (by simp [hu₀, hu]) _),
        Set.indicator_of_mem hu₀_mem]
      by_cases hs : sensBirthTime η u₀ ≤ T
      · let E_pop : Set (List ℕ → ℝ × Bool × ℕ) :=
          {ω₂ | ctPopSize (ctBinaryShift u₀ ω₂) (T - sensBirthTime η u₀) = i}
        have hm_set : MeasurableSet E_pop :=
          measurableSet_eq_fun ((measurable_ctPopSize _).comp (measurable_ctBinaryShift u₀))
            measurable_const
        have hshift_eq : R E_pop = R {ω₂ | ctPopSize ω₂ (T - sensBirthTime η u₀) = i} := by
          rw [show E_pop = ctBinaryShift u₀ ⁻¹' {ω₂ | ctPopSize ω₂ (T - sensBirthTime η u₀) = i}
              from rfl, ← Measure.map_apply (measurable_ctBinaryShift u₀)
              (measurableSet_eq_fun (measurable_ctPopSize _) measurable_const),
            ctBinaryTreeMeasure_map_ctBinaryShift]
        rw [show (fun ω₂ ↦ if sensBirthTime η u₀ ≤ T ∧
              ctPopSize (ctBinaryShift u₀ ω₂) (T - sensBirthTime η u₀) = i then
              (u₀.length : ℝ≥0∞) else 0) = E_pop.indicator fun _ ↦ (u₀.length : ℝ≥0∞) from
            funext fun ω₂ ↦ by
              by_cases hpop : ctPopSize (ctBinaryShift u₀ ω₂) (T - sensBirthTime η u₀) = i <;>
                simp [E_pop, hs, hpop],
          lintegral_indicator_const hm_set, hshift_eq,
          ctBinaryTreeMeasure_eq_ofReal_bdTransitionKernel hd₁ hb₁ ν (sub_nonneg.mpr hs) hi]
        dsimp only [F, κ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h]
      · simp [F, κ, hs]
    · simp [hη]
  rw [hinner_eq, setLIntegral_ancestralResistant_single_tsum hb₀ hd₀ hγN ν (f := F)
    fun _ ↦ measurable_const.mul hm_κ]
  let G (g : ℕ) (s : ℝ) : ℝ≥0∞ := (g : ℝ≥0∞) * κ s
  have hm_G (g : ℕ) : Measurable (G g) := measurable_const.mul hm_κ
  rw [show (fun p : SensTreeConfig × List ℕ ↦ F p.2 (ancestralTime p)) =
      fun p ↦ G (ancestralGen p) (ancestralTime p) from
      funext fun p ↦ by rw [ancestralGen_apply, ancestralTime_apply],
    setLIntegral_ancestralEvent_one_gen_time hb₀ hd₀ hγN ν hm_G]
  rcases eq_or_lt_of_le hγN.1 with hγ0 | hγpos
  · have hγ_zero : γ = 0 := (div_eq_zero_iff.mp (by rw [← gammaSeq_apply, ← hγ0])).resolve_right
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) α).ne'
    have h_ev0 : S.real (ancestralEvent 1) = 0 := by
      dsimp only [S]; rw [sensTreeMeasure_real_ancestralEvent_one hb₀ hd₀ hγN ν, ← hγ0]; simp
    rw [h_ev0, ENNReal.ofReal_zero, zero_mul, mul_zero, mul_zero, sensitiveSingleTerm_apply,
      hγ_zero]; simp
  have hδ := delta0_pos hb₀ hd₀; have hx := genParam_bounds hb₀ hd₀ ⟨hγpos, hγN.2⟩
  let x_N := genParam b₀ d₀ γ_N; let δ₀ := delta0 b₀ d₀
  have hterm (g : ℕ) : (if 1 ≤ g then
      ENNReal.ofReal (x_N * (1 - x_N) ^ (g - 1)) * ∫⁻ s : ℝ, G g s ∂gammaMeasure (g : ℝ) δ₀
      else 0) = ∫⁻ s : ℝ, (if 1 ≤ g then
        ENNReal.ofReal (x_N * (1 - x_N) ^ (g - 1) * (g : ℝ)) * gammaPDF (g : ℝ) δ₀ s else 0) *
        κ s ∂volume := by
    split_ifs with hg
    · rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul volume
        (TauCeti.Probability.measurable_gammaPDF _ _) (hm_G g),
        ← lintegral_const_mul _ ((TauCeti.Probability.measurable_gammaPDF _ _).mul (hm_G g))]
      refine lintegral_congr fun s ↦ ?_; dsimp only [G, Pi.mul_apply]
      rw [← ENNReal.ofReal_natCast g, show ENNReal.ofReal (x_N * (1 - x_N) ^ (g - 1)) *
            (gammaPDF (g : ℝ) δ₀ s * (ENNReal.ofReal (g : ℝ) * κ s)) =
          (ENNReal.ofReal (x_N * (1 - x_N) ^ (g - 1)) * ENNReal.ofReal (g : ℝ)) *
            gammaPDF (g : ℝ) δ₀ s * κ s by ring,
        ← ENNReal.ofReal_mul (mul_nonneg hx.1.le (pow_nonneg (sub_nonneg.mpr hx.2.le) _))]
    · simp
  have hm_term (g : ℕ) : Measurable fun s : ℝ ↦ (if 1 ≤ g then
      ENNReal.ofReal (x_N * (1 - x_N) ^ (g - 1) * (g : ℝ)) * gammaPDF (g : ℝ) δ₀ s else 0) *
      κ s := by
    split_ifs <;> [exact (measurable_const.mul (TauCeti.Probability.measurable_gammaPDF _ _)).mul
      hm_κ; simp]
  rw [tsum_congr hterm, ← lintegral_tsum fun g ↦ (hm_term g).aemeasurable]
  let φ (s : ℝ) : ℝ := bdTransitionKernel b₁ d₁ i (Real.exp (-lambda1 b₁ d₁ * (T - s))) *
    (1 + s * δ₀ * (1 - x_N)) * Real.exp (-s * δ₀ * x_N)
  have h_sum_s (s : ℝ) : (∑' g : ℕ, (if 1 ≤ g then
      ENNReal.ofReal (x_N * (1 - x_N) ^ (g - 1) * (g : ℝ)) * gammaPDF (g : ℝ) δ₀ s else 0) *
      κ s) = (Icc (0 : ℝ) T).indicator (fun s ↦ ENNReal.ofReal (x_N * δ₀ * φ s)) s := by
    rw [ENNReal.tsum_mul_right, tsum_gammaPDF_geom_mul_gen_eq hδ hx]
    by_cases hs : s ∈ Icc (0 : ℝ) T
    · dsimp only [κ]
      rw [Set.indicator_of_mem hs, ite_eq_left_iff.mpr fun h ↦ absurd hs.1 h,
        ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg
          (mul_nonneg hx.1.le hδ.le) (add_nonneg zero_le_one
            (mul_nonneg (mul_nonneg hs.1 hδ.le) (sub_nonneg.mpr hx.2.le)))) (Real.exp_pos _).le)]
      congr 1; dsimp only [φ]; ring
    · rw [Set.indicator_of_notMem hs]; rcases not_and_or.mp hs with hs0 | hsT
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs0, zero_mul]
      · simp [κ, hsT]
  simp_rw [h_sum_s]
  have hφ_cont : ContinuousOn (fun s ↦ x_N * δ₀ * φ s) (Icc (0 : ℝ) T) :=
    ContinuousOn.mul continuousOn_const (((continuousOn_bdTransitionKernel_exp hd₁ hb₁ i).mul
      (Continuous.continuousOn (by fun_prop))).mul (Continuous.continuousOn (by fun_prop)))
  have hφ_nn : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ x_N * δ₀ * φ s := fun s hs ↦ mul_nonneg
    (mul_nonneg hx.1.le hδ.le) (mul_nonneg (mul_nonneg (bdTransitionKernel_bounds hd₁ hb₁ hi
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (lambda1_pos hb₁).le) (sub_nonneg.mpr hs.2))⟩).1
      (add_nonneg zero_le_one (mul_nonneg (mul_nonneg hs.1 hδ.le) (sub_nonneg.mpr hx.2.le))))
      (Real.exp_pos _).le)
  rw [lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hφ_cont.integrableOn_Icc
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hφ_nn)),
    setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_const_mul, sensTreeMeasure_real_ancestralEvent_one hb₀ hd₀ hγN ν,
    ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg
      (sub_nonneg.mpr hx.2.le) (mul_nonneg hx.1.le (sub_nonneg.mpr hγN.2.le))) hγpos.le),
    ← ENNReal.ofReal_mul (div_nonneg hω_nn (by norm_num)),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg N), sensitiveSingleTerm_apply]
  congr 1; set I := ∫ s in (0 : ℝ)..T, φ s
  have hxne : x_N ≠ 0 := hx.1.ne'; have h1γ : 1 - γ_N ≠ 0 := by linarith [hγN.2]
  dsimp only [x_N, δ₀, γ_N] at hxne h1γ ⊢; field_simp [hxne, h1γ]

/-- Exact Eqs. (21)–(22) decomposition (`\label{eq:expSu}`, `main.tex:662-671`):
`𝔼[S̲_i^N(t_N)] = Q(N, i) + R̃(N, i)` for `1 ≤ i`, `0 ≤ t`, and `γ_N ∈ [0, 1)`. -/
theorem integral_popSFSSensitive_eq_add {b₀ d₀ b₁ d₁ ω γ α t : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) (ht : 0 ≤ t) {N : ℕ}
    (hγN : gammaSeq γ α N ∈ Ico (0 : ℝ) 1) {i : ℕ} (hi : 1 ≤ i) :
    ∫ ωs : Fin N → RescueConfig, (popSFSSensitive ωs i (timeScale t N) : ℝ)
        ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N =
      sensitiveSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i +
        sensitiveMultiRemainder b₀ d₀ b₁ d₁ γ α t ν N i := by
  let γ_N := gammaSeq γ α N; let T := timeScale t N
  let μ := rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν
  have hcell_int := integrable_sfsSensitiveCell hb₀ hd₀ b₁ d₁ hγN ν hν_int hi T
  have hpop_eq : ∫ ωs : Fin N → RescueConfig, (popSFSSensitive ωs i T : ℝ)
        ∂rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N =
      (N : ℝ) * ∫ ω_c : RescueConfig, (sfsSensitiveCell ω_c i T : ℝ) ∂μ := by
    simp_rw [popSFSSensitive_apply, Nat.cast_sum]
    have hmp (j : Fin N) : MeasurePreserving (fun ωs : Fin N → RescueConfig ↦ ωs j)
        (rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N) μ := by
      rw [rescuePopMeasure_def]; exact measurePreserving_eval _ j
    rw [integral_finsetSum Finset.univ (f := fun (j : Fin N) (ωs : Fin N → RescueConfig) ↦
        (sfsSensitiveCell (ωs j) i T : ℝ))
      fun j _ ↦ ((hmp j).integrable_comp hcell_int.1).mpr hcell_int,
      Finset.sum_congr rfl fun j _ ↦ show
          ∫ ωs : Fin N → RescueConfig, (sfsSensitiveCell (ωs j) i T : ℝ)
            ∂rescuePopMeasure b₀ d₀ b₁ d₁ γ_N ν N =
          ∫ ω_c : RescueConfig, (sfsSensitiveCell ω_c i T : ℝ) ∂μ by
        have hg : AEStronglyMeasurable (fun ω_c ↦ (sfsSensitiveCell ω_c i T : ℝ)) μ :=
          hcell_int.aestronglyMeasurable
        rw [← (hmp j).map_eq] at hg ⊢
        exact (integral_map (hmp j).measurable.aemeasurable hg).symm,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  let S0 : Set RescueConfig := {ω_c | ancestralResistantCount ω_c.1 = 0}
  let S1 : Set RescueConfig := {ω_c | ω_c.1 ∈ ancestralEvent 1}
  let S2 : Set RescueConfig := {ω_c | 2 ≤ ancestralResistantCount ω_c.1}
  have hm0 : MeasurableSet S0 :=
    (measurable_ancestralResistantCount.comp measurable_fst) (.singleton 0)
  have hm1 : MeasurableSet S1 := (measurableSet_ancestralEvent 1).preimage measurable_fst
  have hm2 : MeasurableSet S2 :=
    measurableSet_le measurable_const (measurable_ancestralResistantCount.comp measurable_fst)
  have hzero0 : ∫ ω_c in S0, (sfsSensitiveCell ω_c i T : ℝ) ∂μ = 0 := by
    have hae0 : (fun ω_c : RescueConfig ↦ (sfsSensitiveCell ω_c i T : ℝ)) =ᵐ[μ.restrict S0] 0 := by
      filter_upwards [ae_restrict_of_ae (ae_finite_sensBranchSet_rescueCell hb₀ hd₀ b₁ d₁ hγN ν),
        ae_restrict_mem hm0] with ω_c hfin h0
      simp [sfsSensitiveCell_eq_zero_of_ancestralResistantCount_zero hfin h0 hi T]
    simp only [integral_congr_ae hae0, Pi.zero_apply, integral_zero]
  have hsplit_int : ∫ ω_c : RescueConfig, (sfsSensitiveCell ω_c i T : ℝ) ∂μ =
      (∫ ω_c in S1, (sfsSensitiveCell ω_c i T : ℝ) ∂μ) +
        ∫ ω_c in S2, (sfsSensitiveCell ω_c i T : ℝ) ∂μ := by
    rw [← setIntegral_univ, ← show S0 ∪ (S1 ∪ S2) = univ by
        ext ω_c; simp only [mem_union, mem_univ, iff_true, S0, S1, S2, mem_ofPred_eq,
          mem_ancestralEvent_iff]; omega,
      setIntegral_union (Set.disjoint_left.mpr fun ω_c h0 h12 ↦ by
        simp only [S0, S1, S2, mem_union, mem_ofPred_eq, mem_ancestralEvent_iff] at h0 h12; omega)
        (hm1.union hm2) hcell_int.integrableOn hcell_int.integrableOn, hzero0, zero_add,
      setIntegral_union (Set.disjoint_left.mpr fun ω_c h1 h2 ↦ by
        simp only [S1, S2, mem_ofPred_eq, mem_ancestralEvent_iff] at h1 h2; omega)
        hm2 hcell_int.integrableOn hcell_int.integrableOn]
  have hQ_eq : (N : ℝ) * ∫ ω_c in S1, (sfsSensitiveCell ω_c i T : ℝ) ∂μ =
      sensitiveSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i := by
    have hω_nn : 0 ≤ ω := by
      linarith [integral_nonneg (μ := ν) fun k : ℕ ↦ Nat.cast_nonneg (α := ℝ) k]
    have hQ_nn : 0 ≤ sensitiveSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp [sensitiveSingleTerm_apply]
      · have hγ_nn : 0 ≤ γ := by
          have h0 := hγN.1; rw [gammaSeq_apply] at h0
          exact (div_nonneg_iff.mp h0).elim (fun h ↦ h.1)
            fun h ↦ by linarith [Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) α]
        exact sensitiveSingleTerm_nonneg hb₀ hd₀ hd₁ hb₁ hω_nn hγ_nn ht hγN.2.le i
    rw [← ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (Nat.cast_nonneg N)
        (setIntegral_nonneg hm1 fun _ _ ↦ Nat.cast_nonneg _)) hQ_nn,
      ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast,
      ofReal_integral_eq_lintegral_ofReal hcell_int.integrableOn
        (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
    simpa only [ENNReal.ofReal_natCast] using
      lintegral_sfsSensitiveCell_ancestralEvent_one hb₀ hd₀ hd₁ hb₁ ν hν_int hν_mean ht hγN hi
  rw [hpop_eq, hsplit_int, mul_add, hQ_eq, sensitiveMultiRemainder_apply]

/-! ### 3. Multi-ancestral hitchhiking bounds and Lemmas 4.3–4.4 -/

private lemma pos_of_inLargeFamilyRange {lam1 t : ℝ} {x₁ x₂ : ℝ≥0∞} {i : ℕ}
    (h : inLargeFamilyRange lam1 t x₁ x₂ i) : 1 ≤ i :=
  Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simpa using ((inLargeFamilyRange_iff _ _ _ _ _).mp h).1

private lemma tsum_sensitiveMultiRemainder_enn_le {b₀ d₀ : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (b₁ d₁ γ α t : ℝ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) {N : ℕ}
    (hγN : gammaSeq γ α N ∈ Ico (0 : ℝ) 1) {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ i, P i → 1 ≤ i) :
    (∑' i : ℕ, if P i then
        ENNReal.ofReal (sensitiveMultiRemainder b₀ d₀ b₁ d₁ γ α t ν N i) else 0) ≤
      ENNReal.ofReal ((N : ℝ) * (∫ k : ℕ, (k : ℝ) ∂ν) *
        ∫ η in {η | 2 ≤ ancestralResistantCount η}, (ancestralDepthSum η : ℝ)
          ∂sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν) := by
  let γ_N := gammaSeq γ α N; let T := timeScale t N
  let μ := rescueCellMeasure b₀ d₀ b₁ d₁ γ_N ν; let S := sensTreeMeasure b₀ d₀ γ_N ν
  let S2 : Set SensTreeConfig := {η | 2 ≤ ancestralResistantCount η}
  let E2 : Set RescueConfig := {ω_c | 2 ≤ ancestralResistantCount ω_c.1}
  have hS2m : MeasurableSet S2 :=
    measurableSet_le measurable_const measurable_ancestralResistantCount
  have hterm (i : ℕ) : (if P i then
      ENNReal.ofReal (sensitiveMultiRemainder b₀ d₀ b₁ d₁ γ α t ν N i) else 0) =
      (N : ℝ≥0∞) * (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν) *
        ∫⁻ ω_c in E2, (if P i then sfsSensCard ω_c i T else 0) ∂μ := by
    by_cases hPi : P i
    · have hint := integrable_sfsSensitiveCell hb₀ hd₀ b₁ d₁ hγN ν hν_int (hP i hPi) T
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hPi h, sensitiveMultiRemainder_apply,
        ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast,
        ofReal_integral_eq_lintegral_ofReal hint.integrableOn
          (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
      simp_rw [ENNReal.ofReal_natCast]
      have hsp := lintegral_sfsSensitiveCell_set hb₀ hd₀ b₁ d₁ hγN ν hS2m
        (fun _ _ h ↦ by rw [(sensFirstThreeEq_invariants h).2.2]) i T
      rw [show (fun ω_c : RescueConfig ↦ if P i then sfsSensCard ω_c i T else 0) =
          (sfsSensCard · i T) from funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hPi h]
      change (N : ℝ≥0∞) * ∫⁻ ω_c in E2, (sfsSensitiveCell ω_c i T : ℝ≥0∞) ∂μ = _
      rw [hsp, mul_assoc]
    · simp [hPi]
  have hdepth_eq : (∫⁻ ω_c in E2, (ancestralDepthSum ω_c.1 : ℝ≥0∞) ∂μ) =
      ENNReal.ofReal (∫ η in S2, (ancestralDepthSum η : ℝ) ∂S) := by
    dsimp only [μ, S]
    have hm_ind : Measurable ((S2 ×ˢ (univ : Set (List ℕ → ℝ × Bool × ℕ))).indicator
        fun ω_c : RescueConfig ↦ (ancestralDepthSum ω_c.1 : ℝ≥0∞)) :=
      ((measurable_from_nat (α := ℝ≥0∞)).comp
        (measurable_ancestralDepthSum.comp measurable_fst)).indicator (hS2m.prod .univ)
    rw [show E2 = S2 ×ˢ univ by ext ⟨_, _⟩; simp [E2, S2], ← lintegral_indicator (hS2m.prod .univ),
      rescueCellMeasure_def, lintegral_prod _ hm_ind.aemeasurable]
    simp_rw [fun η : SensTreeConfig ↦ show (∫⁻ ω₂, (S2 ×ˢ univ).indicator
        (fun ω_c : RescueConfig ↦ (ancestralDepthSum ω_c.1 : ℝ≥0∞)) (η, ω₂)
        ∂ctBinaryTreeMeasure b₁ d₁ ν) = S2.indicator (fun η ↦ (ancestralDepthSum η : ℝ≥0∞)) η by
        by_cases hη : η ∈ S2 <;> simp [hη], lintegral_indicator hS2m]
    rw [show (fun η ↦ (ancestralDepthSum η : ℝ≥0∞)) =
        fun η ↦ ENNReal.ofReal (ancestralDepthSum η : ℝ) from
      funext fun _ ↦ (ENNReal.ofReal_natCast _).symm]
    exact (ofReal_integral_eq_lintegral_ofReal
      (integrable_ancestralDepthSum hb₀ hd₀ hγN ν).integrableOn
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)).symm
  calc _ = (N : ℝ≥0∞) * (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν) *
          ∑' i : ℕ, ∫⁻ ω_c in E2, (if P i then sfsSensCard ω_c i T else 0) ∂μ := by
        simp_rw [hterm, ENNReal.tsum_mul_left]
    _ = (N : ℝ≥0∞) * (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν) *
          ∫⁻ ω_c in E2, (∑' i : ℕ, if P i then sfsSensCard ω_c i T else 0) ∂μ := by
        rw [lintegral_tsum fun i ↦ (by
          by_cases hPi : P i
          · simpa [hPi] using measurable_sfsSensWeighted (fun _ ↦ measurable_const) i T
          · simp [hPi] : Measurable fun ω_c : RescueConfig ↦
            if P i then sfsSensCard ω_c i T else 0).aemeasurable.restrict]
    _ ≤ (N : ℝ≥0∞) * (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν) *
          ∫⁻ ω_c in E2, (ancestralDepthSum ω_c.1 : ℝ≥0∞) ∂μ :=
        mul_le_mul_right (lintegral_mono_ae ((ae_restrict_of_ae
          (ae_finite_sensBranchSet_rescueCell hb₀ hd₀ b₁ d₁ hγN ν)).mono fun _ hfin ↦
            card_filter_of_finite_le_ancestralDepthSum hfin T hP)) _
    _ = _ := by
        rw [hdepth_eq, lintegral_natCast_eq_ofReal_integral ν hν_int, ← ENNReal.ofReal_natCast N,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg N), ← ENNReal.ofReal_mul (mul_nonneg
            (Nat.cast_nonneg N) (integral_nonneg fun _ ↦ Nat.cast_nonneg _))]

private lemma summable_and_tsum_sensitiveMultiRemainder_le {b₀ d₀ : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (b₁ d₁ γ α t : ℝ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) {N : ℕ}
    (hγN : gammaSeq γ α N ∈ Ico (0 : ℝ) 1) {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ i, P i → 1 ≤ i) :
    Summable (fun i : ℕ ↦ if P i then sensitiveMultiRemainder b₀ d₀ b₁ d₁ γ α t ν N i else 0) ∧
      (∑' i : ℕ, if P i then sensitiveMultiRemainder b₀ d₀ b₁ d₁ γ α t ν N i else 0) ≤
        (N : ℝ) * (∫ k : ℕ, (k : ℝ) ∂ν) *
          ∫ η in {η | 2 ≤ ancestralResistantCount η}, (ancestralDepthSum η : ℝ)
            ∂sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν := by
  let f : ℕ → ℝ := fun i ↦ if P i then sensitiveMultiRemainder b₀ d₀ b₁ d₁ γ α t ν N i else 0
  let C : ℝ := (N : ℝ) * (∫ k : ℕ, (k : ℝ) ∂ν) *
    ∫ η in {η | 2 ≤ ancestralResistantCount η}, (ancestralDepthSum η : ℝ)
      ∂sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν
  have hf_nn (i : ℕ) : 0 ≤ f i := by
    dsimp [f]; split_ifs <;> [exact sensitiveMultiRemainder_nonneg _ _ _ _ _ _ _ _ _ _; rfl]
  have hC : 0 ≤ C :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (integral_nonneg fun _ ↦ Nat.cast_nonneg _))
      (setIntegral_nonneg (measurableSet_le measurable_const measurable_ancestralResistantCount)
        fun _ _ ↦ Nat.cast_nonneg _)
  have hle : (∑' i : ℕ, ENNReal.ofReal (f i)) ≤ ENNReal.ofReal C := by
    have h1 := tsum_sensitiveMultiRemainder_enn_le hb₀ hd₀ b₁ d₁ γ α t ν hν_int hγN hP
    rwa [show (fun i ↦ ENNReal.ofReal (f i)) = fun i ↦
        if P i then ENNReal.ofReal (sensitiveMultiRemainder b₀ d₀ b₁ d₁ γ α t ν N i) else 0 from
      funext fun i ↦ by dsimp [f]; split_ifs <;> simp]
  have hsum : Summable f := (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp
    (by simpa [ENNReal.ofReal] using ne_top_of_le_ne_top ENNReal.ofReal_lt_top.ne hle))).congr
    fun i ↦ Real.coe_toNNReal (f i) (hf_nn i)
  refine ⟨hsum, ?_⟩; change (∑' i : ℕ, f i) ≤ C
  rw [← ENNReal.toReal_ofReal (tsum_nonneg hf_nn), ← ENNReal.toReal_ofReal hC,
    ENNReal.toReal_le_toReal ENNReal.ofReal_lt_top.ne ENNReal.ofReal_lt_top.ne]
  exact (ENNReal.ofReal_tsum_of_nonneg hf_nn hsum).trans_le hle

/-- Uniform upper bound on `sensitiveMultiRemainder` for all `i ≥ 1`. -/
theorem sensitiveMultiRemainder_le {b₀ d₀ : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (b₁ d₁ γ α t : ℝ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) {N : ℕ}
    (hγN : gammaSeq γ α N ∈ Ico (0 : ℝ) 1) {i : ℕ} (hi : 1 ≤ i) :
    sensitiveMultiRemainder b₀ d₀ b₁ d₁ γ α t ν N i ≤
      (N : ℝ) * (∫ k : ℕ, (k : ℝ) ∂ν) *
        ∫ η in {η | 2 ≤ ancestralResistantCount η}, (ancestralDepthSum η : ℝ)
          ∂sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν := by
  have h := (summable_and_tsum_sensitiveMultiRemainder_le hb₀ hd₀ b₁ d₁ γ α t ν hν_int hγN
    (P := fun k ↦ k = i) fun k hk ↦ hk ▸ hi).2
  rwa [tsum_eq_single i (fun k hk ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h' hk),
    ite_eq_left_iff.mpr fun h' ↦ absurd rfl h'] at h

/-- Summability of `sensitiveMultiRemainder` over any large-family range. -/
theorem summable_sensitiveMultiRemainder_of_range {b₀ d₀ : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (b₁ d₁ γ α t : ℝ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) {N : ℕ}
    (hγN : gammaSeq γ α N ∈ Ico (0 : ℝ) 1) (x₁ x₂ : ℝ≥0∞) : by
    classical
    exact Summable fun i : ℕ ↦
      if inLargeFamilyRange (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ i then
        sensitiveMultiRemainder b₀ d₀ b₁ d₁ γ α t ν N i else 0 := by
  classical
  exact (summable_and_tsum_sensitiveMultiRemainder_le hb₀ hd₀ b₁ d₁ γ α t ν hν_int hγN
    (P := inLargeFamilyRange (lambda1 b₁ d₁) (timeScale t N) x₁ x₂)
    fun _ ↦ pos_of_inLargeFamilyRange).1

/-- Multi-ancestral depth-sum upper bound for large-family interval sums of
`sensitiveMultiRemainder`. -/
theorem tsum_sensitiveMultiRemainder_range_le {b₀ d₀ : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (b₁ d₁ γ α t : ℝ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) {N : ℕ}
    (hγN : gammaSeq γ α N ∈ Ico (0 : ℝ) 1) (x₁ x₂ : ℝ≥0∞) : by
    classical
    exact (∑' i : ℕ,
        if inLargeFamilyRange (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ i then
          sensitiveMultiRemainder b₀ d₀ b₁ d₁ γ α t ν N i else 0) ≤
      (N : ℝ) * (∫ k : ℕ, (k : ℝ) ∂ν) *
        ∫ η in {η | 2 ≤ ancestralResistantCount η}, (ancestralDepthSum η : ℝ)
          ∂sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν := by
  classical
  exact (summable_and_tsum_sensitiveMultiRemainder_le hb₀ hd₀ b₁ d₁ γ α t ν hν_int hγN
    (P := inLargeFamilyRange (lambda1 b₁ d₁) (timeScale t N) x₁ x₂)
    fun _ ↦ pos_of_inLargeFamilyRange).2

private lemma isBigO_of_le_multiAncestralDepthFactor {b₀ d₀ γ α : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (hγ : 0 < γ) (hα : 0 < α) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {g : ℕ → ℝ} (hg : ∀ᶠ N in atTop, 0 ≤ g N ∧ g N ≤ (N : ℝ) * (∫ k : ℕ, (k : ℝ) ∂ν) *
      ∫ η in {η | 2 ≤ ancestralResistantCount η}, (ancestralDepthSum η : ℝ)
        ∂sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν) :
    g =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 - 2 * α) := by
  let Mν := ∫ k : ℕ, (k : ℝ) ∂ν
  have hle : g =O[atTop] fun N : ℕ ↦ (N : ℝ) * Mν *
      ∫ η in {η | 2 ≤ ancestralResistantCount η}, (ancestralDepthSum η : ℝ)
        ∂sensTreeMeasure b₀ d₀ (gammaSeq γ α N) ν :=
    IsBigO.of_bound 1 (hg.mono fun _ ⟨hnn, hb⟩ ↦ by
      rw [one_mul, Real.norm_of_nonneg hnn, Real.norm_of_nonneg (hnn.trans hb)]; exact hb)
  have h1 : (fun N : ℕ ↦ (N : ℝ) * gammaSeq γ α N) =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 - α) :=
    IsBigO.of_bound |γ| ((eventually_ge_atTop 1).mono fun N hN ↦ by
      rw [natCast_mul_gammaSeq γ α hN, norm_mul, Real.norm_eq_abs])
  have h2 : (fun N : ℕ ↦ Mν / (1 - gammaSeq γ α N)) =O[atTop] (1 : ℕ → ℝ) :=
    (tendsto_const_nhds.div (tendsto_const_nhds.sub (tendsto_gammaSeq_zero γ hα))
      (by norm_num)).isBigO_one ℝ
  have h3 : (fun N : ℕ ↦ let g := gammaSeq γ α N
      2 * divProb b₀ d₀ g / (1 - 2 * divProb b₀ d₀ g) ^ 2 -
        (1 - genParam b₀ d₀ g) / genParam b₀ d₀ g ^ 2) =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (-α) :=
    (hitchhikingMultiFactor_isBigO hb₀ hd₀ hα hγ).trans
      (IsBigO.of_bound |γ| ((eventually_ge_atTop 1).mono fun N _ ↦ by
        rw [gammaSeq_apply, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg N), norm_mul,
          Real.norm_eq_abs]))
  refine hle.trans (((h1.mul h2).mul h3).congr' (by
    filter_upwards [eventually_ge_atTop 1, eventually_gammaSeq_mem_Ioo hα hγ] with N _ hγN
    rw [setIntegral_ancestralDepthSum_two_le hb₀ hd₀ ⟨hγN.1.le, hγN.2⟩ ν]; dsimp only; ring)
    ((eventually_ge_atTop 1).mono fun N hN ↦ by
      dsimp only; rw [Pi.one_apply, mul_one, ← Real.rpow_add (Nat.cast_pos.mpr hN)]; congr 1; ring))

/-- Fixed-frequency `O(N^{1 - 2α})` bound on `R̃(N, i)` (`\label{ineq:tildeRNi}`,
`main.tex:750-755`). -/
theorem isBigO_sensitiveMultiRemainder {b₀ d₀ : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (b₁ d₁ : ℝ) {γ α : ℝ} (hγ : 0 < γ) (hα : 0 < α) (t : ℝ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    {i : ℕ} (hi : 1 ≤ i) :
    (fun N : ℕ ↦ sensitiveMultiRemainder b₀ d₀ b₁ d₁ γ α t ν N i) =O[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (1 - 2 * α) :=
  isBigO_of_le_multiAncestralDepthFactor hb₀ hd₀ hγ hα ν
    ((eventually_gammaSeq_mem_Ioo hα hγ).mono fun _ hγN ↦
      ⟨sensitiveMultiRemainder_nonneg _ _ _ _ _ _ _ _ _ _,
        sensitiveMultiRemainder_le hb₀ hd₀ b₁ d₁ γ α t ν hν_int ⟨hγN.1.le, hγN.2⟩ hi⟩)

/-- Large-family interval `O(N^{1 - 2α})` bound on
`∑' i, 1_{x₁ e^{λ₁ t_N} < i < x₂ e^{λ₁ t_N}} R̃(N, i)` (`\label{ineq:sumtRNi}`,
`main.tex:773`). -/
theorem isBigO_tsum_sensitiveMultiRemainder_range {b₀ d₀ : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (b₁ d₁ : ℝ) {γ α : ℝ} (hγ : 0 < γ) (hα : 0 < α) (t : ℝ) (x₁ x₂ : ℝ≥0∞)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) : by
    classical
    exact (fun N : ℕ ↦ ∑' i : ℕ,
        if inLargeFamilyRange (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ i then
          sensitiveMultiRemainder b₀ d₀ b₁ d₁ γ α t ν N i else 0) =O[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (1 - 2 * α) := by
  classical
  exact isBigO_of_le_multiAncestralDepthFactor hb₀ hd₀ hγ hα ν
    ((eventually_gammaSeq_mem_Ioo hα hγ).mono fun _ hγN ↦
      ⟨tsum_nonneg fun _ ↦ by
          split_ifs <;> [exact sensitiveMultiRemainder_nonneg _ _ _ _ _ _ _ _ _ _; rfl],
        tsum_sensitiveMultiRemainder_range_le hb₀ hd₀ b₁ d₁ γ α t ν hν_int
          ⟨hγN.1.le, hγN.2⟩ x₁ x₂⟩)

/-- Lemma 4.3 (`\label{lem:Sui}`, `main.tex:674-681`):
for all `i ≥ 1` and `t > 0`, `𝔼[S̲_i^N(t_N)] = O(N^{1 - α})` as `N → ∞`. -/
theorem lemma_Sui {b₀ d₀ b₁ d₁ ω γ α : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    (hγ : 0 < γ) (hα : 0 < α) {t : ℝ} (ht : 0 < t)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν)
    (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) {i : ℕ} (hi : 1 ≤ i) :
    (fun N : ℕ ↦ ∫ ωs : Fin N → RescueConfig,
        (popSFSSensitive ωs i (timeScale t N) : ℝ)
        ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) =O[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (1 - α) := by
  have hω_nn : 0 ≤ ω := by
    linarith [integral_nonneg (μ := ν) fun k : ℕ ↦ Nat.cast_nonneg (α := ℝ) k]
  have hQ : (fun N : ℕ ↦ sensitiveSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i) =O[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (1 - α) := by
    rcases eq_or_lt_of_le hω_nn with hω0 | hω_pos
    · rw [show (fun N : ℕ ↦ sensitiveSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i) = 0 from
        funext fun N ↦ by rw [← hω0]; simp [sensitiveSingleTerm_apply]]
      exact isBigO_zero _ _
    · exact isBigO_sensitiveSingleTerm_fixed hb₀ hd₀ hd₁ hb₁ hω_pos hγ hα ht hi
  have hpow : (fun N : ℕ ↦ (N : ℝ) ^ (1 - 2 * α)) =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 - α) :=
    IsBigO.of_bound 1 ((eventually_ge_atTop 1).mono fun N hN ↦ by
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hN1) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hN1) _)]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  refine (hQ.add ((isBigO_sensitiveMultiRemainder hb₀ hd₀ b₁ d₁ hγ hα t ν hν_int hi).trans
    hpow)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gammaSeq_mem_Ioo hα hγ] with N hγN
  exact (integral_popSFSSensitive_eq_add hb₀ hd₀ hd₁ hb₁ ν hν_int hν_mean ht.le
    ⟨hγN.1.le, hγN.2⟩ hi).symm

private lemma integrable_popSFSSensitiveInterval_and_integral_eq {b₀ d₀ b₁ d₁ ω γ α : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2)
    {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hγN : gammaSeq γ α N ∈ Ico (0 : ℝ) 1)
    (x₁ x₂ : ℝ≥0∞) : by
    classical
    exact Integrable (fun ωs : Fin N → RescueConfig ↦
        (popSFSSensitiveInterval ωs (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ : ℝ))
        (rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) ∧
      ∫ ωs : Fin N → RescueConfig,
          (popSFSSensitiveInterval ωs (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ : ℝ)
          ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N =
        ∑' i : ℕ, if inLargeFamilyRange (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ i then
          ∫ ωs : Fin N → RescueConfig, (popSFSSensitive ωs i (timeScale t N) : ℝ)
            ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N else 0 := by
  classical
  let tN := timeScale t N; let P_pop := rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N
  let term_enn (i : ℕ) (ωs : Fin N → RescueConfig) : ℝ≥0∞ :=
    if inLargeFamilyRange (lambda1 b₁ d₁) tN x₁ x₂ i then (popSFSSensitive ωs i tN : ℝ≥0∞) else 0
  have hterm_meas (i : ℕ) : Measurable (term_enn i) := by
    by_cases hi : inLargeFamilyRange (lambda1 b₁ d₁) tN x₁ x₂ i
    · simp only [term_enn, hi, ↓reduceIte]
      exact (measurable_from_nat (α := ℝ≥0∞)).comp (measurable_popSFSSensitive i tN)
    · simp only [term_enn, hi, ↓reduceIte]; exact measurable_const
  let g_enn (ωs : Fin N → RescueConfig) : ℝ≥0∞ := ∑' i : ℕ, term_enn i ωs
  have h_ofReal : (fun ωs : Fin N → RescueConfig ↦
      ENNReal.ofReal (popSFSSensitiveInterval ωs (lambda1 b₁ d₁) tN x₁ x₂ : ℝ)) = g_enn :=
    funext fun ωs ↦ (ENNReal.ofReal_natCast _).trans
      (popSFSSensitiveInterval_cast_eq_tsum ωs (lambda1 b₁ d₁) tN x₁ x₂)
  let term_int (i : ℕ) : ℝ := if inLargeFamilyRange (lambda1 b₁ d₁) tN x₁ x₂ i then
    ∫ ωs : Fin N → RescueConfig, (popSFSSensitive ωs i tN : ℝ) ∂P_pop else 0
  have hterm_nn (i : ℕ) : 0 ≤ term_int i := by
    dsimp [term_int]; split_ifs; exacts [integral_nonneg fun _ ↦ Nat.cast_nonneg _, le_rfl]
  have hterm_summ : Summable term_int :=
    Summable.of_nonneg_of_le hterm_nn (fun i ↦ by
      dsimp [term_int]; split_ifs with hrange
      · rw [integral_popSFSSensitive_eq_add hb₀ hd₀ hd₁ hb₁ ν hν_int hν_mean ht hγN
          (pos_of_inLargeFamilyRange hrange)]
      · simp) ((summable_sensitiveSingleTerm_of_range (b₀ := b₀) (d₀ := d₀) (ω := ω) (γ := γ)
        (α := α) hd₁ hb₁ ht N x₁ x₂).add
        (summable_sensitiveMultiRemainder_of_range hb₀ hd₀ b₁ d₁ γ α t ν hν_int hγN x₁ x₂))
  have hlint_eq : (∫⁻ ωs, g_enn ωs ∂P_pop) = ENNReal.ofReal (∑' i : ℕ, term_int i) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hterm_nn hterm_summ, lintegral_tsum fun i ↦
      (hterm_meas i).aemeasurable]
    refine tsum_congr fun i ↦ ?_; dsimp [term_enn, term_int]; split_ifs with hrange
    · rw [show (fun ωs ↦ (popSFSSensitive ωs i tN : ℝ≥0∞)) =
          fun ωs ↦ ENNReal.ofReal (popSFSSensitive ωs i tN : ℝ) from
          funext fun _ ↦ (ENNReal.ofReal_natCast _).symm,
        ofReal_integral_eq_lintegral_ofReal (integrable_popSFSSensitive hb₀ hd₀ b₁ d₁ hγN ν
          hν_int N (pos_of_inLargeFamilyRange hrange) tN)
          (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
    · simp
  have hint_int : Integrable (fun ωs : Fin N → RescueConfig ↦
      (popSFSSensitiveInterval ωs (lambda1 b₁ d₁) tN x₁ x₂ : ℝ)) P_pop :=
    ⟨(measurable_from_nat.comp
      (measurable_popSFSSensitiveInterval (lambda1 b₁ d₁) tN x₁ x₂)).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _),
        h_ofReal, hlint_eq]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨hint_int, ?_⟩
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
      (tsum_nonneg hterm_nn),
    ofReal_integral_eq_lintegral_ofReal hint_int (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _),
    h_ofReal, hlint_eq]

/-- Integrability of `popSFSSensitiveInterval` under `rescuePopMeasure`. -/
theorem integrable_popSFSSensitiveInterval {b₀ d₀ b₁ d₁ ω γ α : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2)
    {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hγN : gammaSeq γ α N ∈ Ico (0 : ℝ) 1)
    (x₁ x₂ : ℝ≥0∞) :
    Integrable (fun ωs : Fin N → RescueConfig ↦
      (popSFSSensitiveInterval ωs (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ : ℝ))
      (rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) :=
  (integrable_popSFSSensitiveInterval_and_integral_eq hb₀ hd₀ hd₁ hb₁ ν hν_int hν_mean ht hγN
    x₁ x₂).1

/-- Exact series expansion for `𝔼[S̲_{x₁, x₂}^N(t_N)]` (`\label{eq:decSu}`, `main.tex:768`). -/
theorem integral_popSFSSensitiveInterval_eq_tsum {b₀ d₀ b₁ d₁ ω γ α : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2)
    {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hγN : gammaSeq γ α N ∈ Ico (0 : ℝ) 1)
    (x₁ x₂ : ℝ≥0∞) : by
    classical
    exact ∫ ωs : Fin N → RescueConfig,
        (popSFSSensitiveInterval ωs (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ : ℝ)
        ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N =
      ∑' i : ℕ, if inLargeFamilyRange (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ i then
        ∫ ωs : Fin N → RescueConfig, (popSFSSensitive ωs i (timeScale t N) : ℝ)
          ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N else 0 :=
  (integrable_popSFSSensitiveInterval_and_integral_eq hb₀ hd₀ hd₁ hb₁ ν hν_int hν_mean ht hγN
    x₁ x₂).2

/-- Lemma 4.4 (`\label{lem:expSuiNapp}`, `main.tex:689-697`):
for `0 < t` and `0 < x₁ < x₂` in `(0, ∞]`,
`𝔼[S̲_{x₁, x₂}^N(t_N)] ~_{N → ∞} b₀ γ ω λ₁ (L(x₁) - L(x₂)) N^{1 - α}`. -/
theorem lemma_expSuiNapp {b₀ d₀ b₁ d₁ ω γ α : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hd₁ : 0 ≤ d₁) (hb₁ : d₁ < b₁)
    (hω : 0 < ω) (hγ : 0 < γ) (hα : 0 < α) {t : ℝ} (ht : 0 < t)
    {x₁ x₂ : ℝ≥0∞} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂)
    (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν_int : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) (hν_mean : ∫ k : ℕ, (k : ℝ) ∂ν = ω / 2) :
    (fun N : ℕ ↦ ∫ ωs : Fin N → RescueConfig,
        (popSFSSensitiveInterval ωs (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ : ℝ)
        ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N) ~[atTop]
      fun N : ℕ ↦ b₀ * γ * ω * lambda1 b₁ d₁ *
        (sensitiveLargeKernelENN b₀ d₀ b₁ d₁ x₁ -
          sensitiveLargeKernelENN b₀ d₀ b₁ d₁ x₂) *
        (N : ℝ) ^ (1 - α) := by
  classical
  have hlam1 := lambda1_pos hb₁
  have hLdiff := sensitiveLargeKernelENN_sub_pos hb₀ hd₀ hd₁ hb₁ hx₁ hx₁₂
  let L := b₀ * γ * ω * lambda1 b₁ d₁ *
    (sensitiveLargeKernelENN b₀ d₀ b₁ d₁ x₁ - sensitiveLargeKernelENN b₀ d₀ b₁ d₁ x₂)
  have hL : 0 < L := by positivity
  let Qsum (N : ℕ) := ∑' i : ℕ, if inLargeFamilyRange (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ i then
    sensitiveSingleTerm b₀ d₀ b₁ d₁ ω γ α t N i else 0
  let Rsum (N : ℕ) := ∑' i : ℕ, if inLargeFamilyRange (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ i then
    sensitiveMultiRemainder b₀ d₀ b₁ d₁ γ α t ν N i else 0
  have hQ := tendsto_sensitiveSingleTerm_largeInterval (ω := ω) (α := α) (t := t)
    hb₀ hd₀ hd₁ hb₁ hω hγ hα ht hx₁ hx₁₂
  have hR_lo : Rsum =o[atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 - α) :=
    (isBigO_tsum_sensitiveMultiRemainder_range hb₀ hd₀ b₁ d₁ hγ hα t x₁ x₂ ν hν_int).trans_isLittleO
      (Asymptotics.isLittleO_iff_tendsto'
        ((eventually_ge_atTop 1).mono fun _ hN h0 ↦
          absurd h0 (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _).ne') |>.mpr
        ((tendsto_rpow_neg_atTop hα).congr' ((eventually_ge_atTop 1).mono fun N hN ↦ by
          dsimp only; rw [← Real.rpow_sub (Nat.cast_pos.mpr hN)]; congr 1; ring)))
  have hsum : Tendsto (fun N : ℕ ↦ (Qsum N + Rsum N) / (N : ℝ) ^ (1 - α)) atTop (𝓝 L) := by
    simpa only [Qsum, add_div, add_zero] using hQ.add hR_lo.tendsto_div_nhds_zero
  have hratio : Tendsto (fun N : ℕ ↦ ((Qsum N + Rsum N) / (N : ℝ) ^ (1 - α)) / L) atTop (𝓝 1) := by
    simpa only [div_self hL.ne'] using hsum.div_const L
  refine Asymptotics.isEquivalent_of_tendsto_one (hratio.congr' ?_)
  filter_upwards [eventually_ge_atTop 1, eventually_gammaSeq_mem_Ioo hα hγ] with N _ hγN
  rw [Pi.div_apply, integral_popSFSSensitiveInterval_eq_tsum hb₀ hd₀ hd₁ hb₁ ν hν_int hν_mean
    ht.le ⟨hγN.1.le, hγN.2⟩ x₁ x₂]
  have hadd : (∑' i : ℕ, if inLargeFamilyRange (lambda1 b₁ d₁) (timeScale t N) x₁ x₂ i then
        ∫ ωs : Fin N → RescueConfig, (popSFSSensitive ωs i (timeScale t N) : ℝ)
          ∂rescuePopMeasure b₀ d₀ b₁ d₁ (gammaSeq γ α N) ν N else 0) = Qsum N + Rsum N := by
    rw [← (summable_sensitiveSingleTerm_of_range (b₀ := b₀) (d₀ := d₀) (ω := ω) (γ := γ) (α := α)
      hd₁ hb₁ ht.le N x₁ x₂).tsum_add (summable_sensitiveMultiRemainder_of_range hb₀ hd₀ b₁ d₁
        γ α t ν hν_int ⟨hγN.1.le, hγN.2⟩ x₁ x₂)]
    refine tsum_congr fun i ↦ ?_; split_ifs with hrange
    · exact integral_popSFSSensitive_eq_add hb₀ hd₀ hd₁ hb₁ ν hν_int hν_mean ht.le
        ⟨hγN.1.le, hγN.2⟩ (pos_of_inLargeFamilyRange hrange)
    · simp
  rw [hadd, div_div, mul_comm ((N : ℝ) ^ (1 - α)) L]

end Papers.arxiv_2303_04069
