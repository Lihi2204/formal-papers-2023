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

public import PaperLib.Probability.BranchingProcess.MarkedDepthSum
public import Papers.arxiv_2303_04069.RescueCoupling

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.CompProd
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Ancestral Resistant Cell Kernel, Couplings, and Lemma 3.3

Formalizes the ancestral resistant cell kernel, generation/time laws, and sensitive-phase
ancestral count expectations of `arXiv:2303.04069v1` (`2023-03-07`) under standard Lean axioms.
Main sections:
* Section 1: `ancestralCellKernel`, `sensAncestralCellMeasure`, `ancestralGen`,
  `ancestralTime`, `ancestralDepthSum`, finiteness, and coupling maps.
* Section 2: `lemma_GWgen` and `lemma_GWgen_edgeDepth_disproof` (Lemma 3.3, `main.tex:298-306`).
* Section 3: `prop_ancestralResistant_gen`, `prop_ancestralResistant_time*` (Prop. 3.1,
  `main.tex:215-234`), and disintegration bridges.
* Section 4: `sensTreeMeasure_real_ancestralEvent_one*`,
  `tsum_two_le_mul_sensTreeMeasure_real_ancestralEvent*`,
  and `setIntegral_ancestralDepthSum_two_le` (Lemma 3.2, `main.tex:240-254,426-431`).
* Section 5: `integral_popAncestralResistantCount`, `integral_singleResistantSFS`, and
  equivalences (Appendix Lemmas A.1–A.2, `main.tex:962-1017`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_04069

open Real MeasureTheory Filter Set ProbabilityTheory Asymptotics
open scoped ENNReal MeasureTheory Topology Asymptotics

/-! ### Private measurability and measure helpers -/

lemma measurableSet_rootDiv : MeasurableSet {η : SensTreeConfig | (η []).2.1 = true} :=
  (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply []))) (.singleton true)

lemma measurableSet_gwRoot (k : ℕ) :
    MeasurableSet {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | ωm.1 [] = k} :=
  ((measurable_pi_apply [] : Measurable fun ω : List ℕ → ℕ ↦ ω []).comp measurable_fst)
    (.singleton k)

private lemma measurableSet_mem_ancestralResistantSet (u : List ℕ) :
    MeasurableSet {η : SensTreeConfig | u ∈ ancestralResistantSet η} := by
  rw [show {η : SensTreeConfig | u ∈ ancestralResistantSet η} =
    (fun η ↦ ancestralResistant η u) ⁻¹' {true} by ext η; simp]
  exact measurable_ancestralResistant u (.singleton true)

private lemma measurableSet_finite_ancestralResistantSet :
    MeasurableSet {η : SensTreeConfig | (ancestralResistantSet η).Finite} := by
  rw [show {η : SensTreeConfig | (ancestralResistantSet η).Finite} = ⋃ s : Finset (List ℕ),
      ⋂ u : List ℕ, if u ∈ s then {η | u ∈ ancestralResistantSet η} else
        {η | u ∈ ancestralResistantSet η}ᶜ by
    ext η; simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    refine ⟨fun h ↦ ⟨h.toFinset, fun u ↦ ?_⟩, fun ⟨s, hs⟩ ↦ s.finite_toSet.subset fun u hu ↦ ?_⟩
    · split_ifs with hu
      · exact h.mem_toFinset.mp hu
      · exact fun h' ↦ hu (h.mem_toFinset.mpr h')
    · have h := hs u; split_ifs at h with hus <;> [exact hus; exact absurd hu h]]
  exact .iUnion fun s ↦ .iInter fun u ↦ by split_ifs <;>
    [exact measurableSet_mem_ancestralResistantSet u;
      exact (measurableSet_mem_ancestralResistantSet u).compl]

private lemma mp_integral_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : Integrable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq] at hg ⊢; exact (integral_map hmp.measurable.aemeasurable hg.1).symm

lemma measurable_countable_comp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [Countable β] [MeasurableSingletonClass β] {k : α → β} {t : α → γ}
    (hk : Measurable k) (ht : Measurable t) {f : β → γ → ℝ≥0∞} (hf : ∀ b, Measurable (f b)) :
    Measurable fun a ↦ f (k a) (t a) := by
  rw [show (fun a ↦ f (k a) (t a)) = fun a ↦ ∑' b, {a' | k a' = b}.indicator
      (fun a' ↦ f b (t a')) a by ext a; rw [tsum_eq_single (k a) fun b hb ↦
        Set.indicator_of_notMem (by simpa using hb.symm) _]; simp]
  exact Measurable.tsum fun b ↦ ((hf b).comp ht).indicator (hk (.singleton b))

lemma integrable_cond_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs0 : μ s ≠ 0) (hsTop : μ s ≠ ⊤) {f : α → ℝ} :
    Integrable f (μ[|s]) ↔ IntegrableOn f s μ := by
  rw [ProbabilityTheory.cond, integrable_smul_measure (ENNReal.inv_ne_zero.mpr hsTop)
    (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hs0)).ne]; rfl

private lemma ulamHarrisAliveSet_cellToMarkedTree (η : SensTreeConfig) (a : List ℕ → Bool) :
    ulamHarrisAliveSet (cellToMarkedTree η a).1 = sensBranchSet η := by
  ext u; rw [ulamHarrisAlive_cellToMarkedTree_iff, mem_sensBranchSet_iff]

/-- Pairing of coupled marked tree with selected ancestral leaf. -/
abbrev cellToMarkedPair (z : (SensTreeConfig × List ℕ) × (List ℕ → Bool)) :
    ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ := (cellToMarkedTree z.1.1 z.2, z.1.2)

private lemma measurable_cellToMarkedPair : Measurable cellToMarkedPair :=
  (measurable_cellToMarkedTree.comp ((measurable_fst.comp measurable_fst).prodMk
    measurable_snd)).prodMk (measurable_snd.comp measurable_fst)

lemma isProb_binaryOffspring {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) :
    IsProbabilityMeasure (binaryOffspringMeasure (1 - p) 0 p) :=
  isProbabilityMeasure_binaryOffspringMeasure (by linarith [hp.2]) le_rfl hp.1.le (by ring)

lemma markedBinaryGWMeasure_map_nil {p β : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) :
    (markedBinaryGWMeasure p β).map (fun ωm : (List ℕ → ℕ) × (List ℕ → Bool) ↦ ωm.1 []) =
      binaryOffspringMeasure (1 - p) 0 p := by
  have := isProb_binaryOffspring hp
  rw [show (fun ωm : (List ℕ → ℕ) × (List ℕ → Bool) ↦ ωm.1 []) = (· []) ∘ Prod.fst from rfl,
    ← Measure.map_map (measurable_pi_apply []) measurable_fst, markedBinaryGWMeasure_def,
    min_eq_right (by linarith [hp.2]), max_eq_right hp.1.le, Measure.map_fst_prod, measure_univ,
    one_smul, gwTreeMeasure_map_eval]

/-! ### 1. Canonical ancestral-cell kernel, random variables, and coupling transfers -/

/-- Measurability of `ancestralResistantCount`. -/
@[fun_prop]
theorem measurable_ancestralResistantCount : Measurable ancestralResistantCount := by
  rw [show ancestralResistantCount = fun η ↦ markedLeafCount (cellToMarkedTree η fun _ ↦ false)
      from funext fun η ↦ (markedLeafCount_cellToMarkedTree η _).symm]
  exact measurable_markedLeafCount.comp
    (measurable_cellToMarkedTree.comp (measurable_id.prodMk measurable_const))

/-- Measurability of `ancestralEvent k`. -/
theorem measurableSet_ancestralEvent (k : ℕ) : MeasurableSet (ancestralEvent k) :=
  ancestralEvent_def k ▸ measurable_ancestralResistantCount (.singleton k)

/-- Uniform ancestral-resistant-cell Markov kernel on `SensTreeConfig`, assigning
`uniformOn (ancestralResistantSet η)` when `(sensBranchSet η).Finite` and
`(ancestralResistantSet η).Nonempty`, and `Measure.dirac []` otherwise. -/
def ancestralCellKernel : Kernel SensTreeConfig (List ℕ) where
  toFun η := markedLeafKernel (cellToMarkedTree η fun _ ↦ false)
  measurable' := markedLeafKernel.measurable.comp
    (measurable_cellToMarkedTree.comp (measurable_id.prodMk measurable_const))

/-- Under `cellToMarkedTree`, `markedLeafKernel` matches `ancestralCellKernel` pointwise. -/
theorem markedLeafKernel_cellToMarkedTree (η : SensTreeConfig) (a : List ℕ → Bool) :
    markedLeafKernel (cellToMarkedTree η a) = ancestralCellKernel η := by
  change markedLeafKernel (cellToMarkedTree η a) =
    markedLeafKernel (cellToMarkedTree η fun _ ↦ false)
  rw [markedLeafKernel_apply, markedLeafKernel_apply]
  by_cases h : (sensBranchSet η).Finite ∧ (ancestralResistantSet η).Nonempty <;>
    simp [h, ulamHarrisAliveSet_cellToMarkedTree, markedLeafSet_cellToMarkedTree]

theorem ancestralCellKernel_apply (η : SensTreeConfig) :
    ancestralCellKernel η =
      {η' : SensTreeConfig | (sensBranchSet η').Finite ∧
          (ancestralResistantSet η').Nonempty}.indicator
          (fun η' ↦ uniformOn (ancestralResistantSet η')) η +
        {η' : SensTreeConfig | (sensBranchSet η').Finite ∧
          (ancestralResistantSet η').Nonempty}ᶜ.indicator (fun _ ↦ Measure.dirac []) η := by
  change markedLeafKernel (cellToMarkedTree η fun _ ↦ false) = _
  rw [markedLeafKernel_apply]
  by_cases h : (sensBranchSet η).Finite ∧ (ancestralResistantSet η).Nonempty <;>
    simp [h, ulamHarrisAliveSet_cellToMarkedTree, markedLeafSet_cellToMarkedTree]

/-- `ancestralCellKernel` is a Markov kernel. -/
instance instIsMarkovKernelAncestralCellKernel : IsMarkovKernel ancestralCellKernel where
  isProbabilityMeasure _ := inferInstanceAs (IsProbabilityMeasure (markedLeafKernel _))

/-- Joint probability measure on sensitive trees `η` and a uniformly chosen ancestral resistant
cell `u ∈ ancestralResistantSet η` (defaulting to `[]` when empty or infinite). -/
def sensAncestralCellMeasure (b₀ d₀ γ_N : ℝ) (ν : Measure ℕ) :
    Measure (SensTreeConfig × List ℕ) :=
  (sensTreeMeasure b₀ d₀ γ_N ν).compProd ancestralCellKernel

theorem sensAncestralCellMeasure_def (b₀ d₀ γ_N : ℝ) (ν : Measure ℕ) :
    sensAncestralCellMeasure b₀ d₀ γ_N ν =
      (sensTreeMeasure b₀ d₀ γ_N ν).compProd ancestralCellKernel := by rfl

instance instIsProbabilityMeasureSensAncestralCellMeasure (b₀ d₀ γ_N : ℝ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (sensAncestralCellMeasure b₀ d₀ γ_N ν) := by
  rw [sensAncestralCellMeasure_def]; infer_instance

/-- First-coordinate projection preserves `sensAncestralCellMeasure`. -/
theorem measurePreserving_fst_sensAncestralCellMeasure (b₀ d₀ γ_N : ℝ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] : MeasurePreserving Prod.fst
      (sensAncestralCellMeasure b₀ d₀ γ_N ν) (sensTreeMeasure b₀ d₀ γ_N ν) :=
  ⟨measurable_fst, by rw [sensAncestralCellMeasure_def]; exact Measure.fst_compProd _ _⟩

/-- Generation `G_N = u.length` of the selected ancestral resistant cell `u`. -/
def ancestralGen (p : SensTreeConfig × List ℕ) : ℕ := p.2.length

theorem ancestralGen_def : ancestralGen = fun p : SensTreeConfig × List ℕ ↦ p.2.length := by rfl

@[simp, grind =]
theorem ancestralGen_apply (p : SensTreeConfig × List ℕ) : ancestralGen p = p.2.length := by rfl

@[fun_prop]
theorem measurable_ancestralGen : Measurable ancestralGen :=
  (measurable_of_countable List.length).comp measurable_snd

/-- Appearance time `T_N = sensBirthTime η u` of the selected ancestral resistant cell `u`. -/
def ancestralTime (p : SensTreeConfig × List ℕ) : ℝ := sensBirthTime p.1 p.2

theorem ancestralTime_def :
    ancestralTime = fun p : SensTreeConfig × List ℕ ↦ sensBirthTime p.1 p.2 := by rfl

@[simp, grind =]
theorem ancestralTime_apply (p : SensTreeConfig × List ℕ) :
    ancestralTime p = sensBirthTime p.1 p.2 := by rfl

theorem ancestralTime_nonneg (p : SensTreeConfig × List ℕ) : 0 ≤ ancestralTime p :=
  sensBirthTime_nonneg p.1 p.2

@[fun_prop]
theorem measurable_ancestralTime : Measurable ancestralTime := by
  intro S hS; rw [show ancestralTime ⁻¹' S = ⋃ u : List ℕ,
    ((fun η : SensTreeConfig ↦ sensBirthTime η u) ⁻¹' S) ×ˢ {u} by ext ⟨η, u⟩; simp]
  exact MeasurableSet.iUnion fun u ↦ ((measurable_sensBirthTime u) hS).prod (.singleton u)

/-- Total ancestral-cell generation sum `∑_{u ∈ ancestralResistantSet η} |u|` when
`(ancestralResistantSet η).Finite`, and `0` otherwise. -/
def ancestralDepthSum (η : SensTreeConfig) : ℕ := by
  classical exact if h : (ancestralResistantSet η).Finite then ∑ u ∈ h.toFinset, u.length else 0

theorem ancestralDepthSum_of_finite {η : SensTreeConfig} (h : (ancestralResistantSet η).Finite) :
    ancestralDepthSum η = ∑ u ∈ h.toFinset, u.length := by
  classical simp [ancestralDepthSum, h]

theorem ancestralDepthSum_of_infinite {η : SensTreeConfig}
    (h : (ancestralResistantSet η).Infinite) : ancestralDepthSum η = 0 := by
  classical have hn : ¬ (ancestralResistantSet η).Finite := h; simp [ancestralDepthSum, hn]

@[fun_prop]
theorem measurable_ancestralDepthSum : Measurable ancestralDepthSum := by
  let E : Set SensTreeConfig := {η | (ancestralResistantSet η).Finite}
  let H (η : SensTreeConfig) : ℝ≥0∞ := ∑' u : List ℕ,
    {η' | u ∈ ancestralResistantSet η'}.indicator (fun _ ↦ (u.length : ℝ≥0∞)) η
  have hG : Measurable (E.indicator H) := (Measurable.tsum fun u ↦
    measurable_const.indicator (measurableSet_mem_ancestralResistantSet u)).indicator
    measurableSet_finite_ancestralResistantSet
  have hG_eq (η) : (ancestralDepthSum η : ℝ≥0∞) = E.indicator H η := by
    by_cases h : (ancestralResistantSet η).Finite
    · have hmem : η ∈ E := h
      rw [Set.indicator_of_mem hmem, ancestralDepthSum_of_finite h, Nat.cast_sum]
      dsimp [H]; rw [tsum_eq_sum (s := h.toFinset) fun u hu ↦
        Set.indicator_of_notMem (by simpa [h.mem_toFinset] using hu) _]
      exact Finset.sum_congr rfl fun u hu ↦ (Set.indicator_of_mem
        (s := {η' | u ∈ ancestralResistantSet η'}) (h.mem_toFinset.mp hu)
        (fun _ ↦ (u.length : ℝ≥0∞))).symm
    · have hnot : η ∉ E := h
      rw [Set.indicator_of_notMem hnot, ancestralDepthSum_of_infinite h, Nat.cast_zero]
  refine measurable_to_countable' fun k ↦ ?_
  rw [show ancestralDepthSum ⁻¹' {k} = (E.indicator H) ⁻¹' {(k : ℝ≥0∞)} by
    ext η; simp only [mem_preimage, mem_singleton_iff, ← hG_eq η, Nat.cast_inj]]
  exact hG (.singleton _)

theorem markedLeafDepthSum_cellToMarkedTree {η : SensTreeConfig}
    (hfin : (sensBranchSet η).Finite) (a : List ℕ → Bool) :
    markedLeafDepthSum (cellToMarkedTree η a) = ancestralDepthSum η := by
  have h1 : (ulamHarrisAliveSet (cellToMarkedTree η a).1).Finite := by
    rwa [ulamHarrisAliveSet_cellToMarkedTree]
  rw [markedLeafDepthSum_eq_sum h1,
    ancestralDepthSum_of_finite (hfin.subset (ancestralResistantSet_subset_sensBranchSet η))]
  congr 1; ext u; rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset,
    mem_markedLeafSet_cellToMarkedTree_iff, mem_ancestralResistantSet_iff]

lemma ancestralResistantSet_eq_empty_of_root_false {η : SensTreeConfig}
    (h : (η []).2.1 = false) : ancestralResistantSet η = ∅ := by
  ext u; simp only [mem_ancestralResistantSet_iff, mem_empty_iff_false, iff_false]
  cases u with | nil => simp | cons _ w => cases w <;> simp [h]

/-- If `η` has at least one ancestral resistant cell, its root must divide. -/
theorem root_divides_of_one_le_ancestralResistantCount {η : SensTreeConfig}
    (h : 1 ≤ ancestralResistantCount η) : (η []).2.1 = true := by
  by_contra hfalse; rw [ancestralResistantCount_apply,
    ancestralResistantSet_eq_empty_of_root_false (Bool.eq_false_iff.mpr hfalse),
    Set.ncard_empty] at h; omega

lemma divProb_mem_Ioo {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ico (0 : ℝ) 1) : divProb b₀ d₀ γ_N ∈ Ioo (0 : ℝ) (1 / 2) := by
  have hsum : 0 < b₀ + d₀ := by linarith
  rw [divProb_apply]; exact ⟨div_pos (mul_pos (sub_pos.mpr hγ.2) hb₀) hsum,
    (div_lt_div_iff₀ hsum two_pos).mpr (by nlinarith [hγ.1])⟩

lemma leafMarkProb_mem_Icc {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ico (0 : ℝ) 1) : leafMarkProb b₀ d₀ γ_N ∈ Icc (0 : ℝ) 1 := by
  have hden : 0 < d₀ + b₀ * γ_N := by nlinarith [hγ.1]
  simp only [leafMarkProb_apply, mem_Icc]
  exact ⟨div_nonneg (mul_nonneg (by linarith) hγ.1) hden.le,
    (div_le_one hden).mpr (by nlinarith [hγ.2])⟩

lemma leafMarkProb_mul_one_sub_divProb_Ico {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ico (0 : ℝ) 1) : leafMarkProb b₀ d₀ γ_N * (1 - divProb b₀ d₀ γ_N) = γ_N := by
  have : b₀ + d₀ ≠ 0 := by linarith
  have : d₀ + b₀ * γ_N ≠ 0 := by nlinarith [hγ.1]
  simp only [leafMarkProb_apply, divProb_apply]; field_simp; ring

lemma sensTreeMeasure_root_divides {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    (sensTreeMeasure b₀ d₀ γ_N ν) {η | (η []).2.1 = true} = ENNReal.ofReal (b₀ / (b₀ + d₀)) := by
  have hden : 0 < b₀ + d₀ := by linarith
  have hp₀ : b₀ / (b₀ + d₀) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hb₀.le hden.le, (div_le_one hden).mpr (by linarith)⟩
  have : IsProbabilityMeasure
      (if 0 < b₀ + d₀ then expMeasure (b₀ + d₀) else Measure.dirac 1) := by
    simp only [hden, ↓reduceIte]; exact isProbabilityMeasure_expMeasure hden
  have hm : Measurable fun η : SensTreeConfig ↦ (η []).2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_pi_apply []))
  rw [show {η : SensTreeConfig | (η []).2.1 = true} = (fun η ↦ (η []).2.1) ⁻¹' {true} from rfl,
    ← Measure.map_apply hm (.singleton true),
    show (fun η : SensTreeConfig ↦ (η []).2.1) = (Prod.fst ∘ Prod.snd) ∘ (· []) from rfl,
    ← Measure.map_map (measurable_fst.comp measurable_snd) (measurable_pi_apply []),
    sensTreeMeasure_def, Measure.infinitePi_map_eval _ [], sensVertexMeasure_def,
    ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
    Measure.map_fst_prod, measure_univ, one_smul, Set.projIcc_of_mem zero_le_one hp₀,
    bernoulliMeasure_apply_of_mem_of_notMem _ (.singleton true) rfl (by decide),
    ENNReal.ofReal_eq_coe_nnreal hp₀.1]; rfl

lemma sensTreeMeasure_root_divides_ne_zero {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    (sensTreeMeasure b₀ d₀ γ_N ν) {η | (η []).2.1 = true} ≠ 0 := by
  rw [sensTreeMeasure_root_divides hb₀ hd₀ ν, ENNReal.ofReal_ne_zero_iff]
  exact div_pos hb₀ (by linarith)

private lemma gwTree_root_two {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ico (0 : ℝ) 1) :
    markedBinaryGWMeasure (divProb b₀ d₀ γ_N) (leafMarkProb b₀ d₀ γ_N) {ωm | ωm.1 [] = 2} =
      ENNReal.ofReal (divProb b₀ d₀ γ_N) := by
  have hm : Measurable fun ωm : (List ℕ → ℕ) × (List ℕ → Bool) ↦ ωm.1 [] :=
    (measurable_pi_apply []).comp measurable_fst
  rw [show {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | ωm.1 [] = 2} = (fun ωm ↦ ωm.1 []) ⁻¹' {2}
      from rfl, ← Measure.map_apply hm (.singleton 2),
    markedBinaryGWMeasure_map_nil (divProb_mem_Ioo hb₀ hd₀ hγ), binaryOffspringMeasure_apply]
  simp

lemma gwTree_root_two_ne_zero {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ico (0 : ℝ) 1) :
    markedBinaryGWMeasure (divProb b₀ d₀ γ_N)
      (leafMarkProb b₀ d₀ γ_N) {ωm | ωm.1 [] = 2} ≠ 0 := by
  rw [gwTree_root_two hb₀ hd₀ hγ]
  exact ENNReal.ofReal_ne_zero_iff.mpr (divProb_mem_Ioo hb₀ hd₀ hγ).1

lemma gwTree_real_root_two {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ico (0 : ℝ) 1) :
    (markedBinaryGWMeasure (divProb b₀ d₀ γ_N) (leafMarkProb b₀ d₀ γ_N)).real
      {ωm | ωm.1 [] = 2} = divProb b₀ d₀ γ_N := by
  rw [Measure.real, gwTree_root_two hb₀ hd₀ hγ,
    ENNReal.toReal_ofReal (divProb_mem_Ioo hb₀ hd₀ hγ).1.le]

/-- Almost sure finiteness of `sensBranchSet η` under `sensTreeMeasure` for `0 < b₀ < d₀` and
`γ_N ∈ [0, 1)`. -/
theorem ae_finite_sensBranchSet {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ∀ᵐ η ∂sensTreeMeasure b₀ d₀ γ_N ν, (sensBranchSet η).Finite := by
  let S := sensTreeMeasure b₀ d₀ γ_N ν; let E : Set SensTreeConfig := {η | (η []).2.1 = true}
  let S_inf : Set ((List ℕ → ℕ) × (List ℕ → Bool)) := {ωm | ¬ (ulamHarrisAliveSet ωm.1).Finite}
  have hS_inf : MeasurableSet S_inf :=
    (measurableSet_finite_ulamHarrisAliveSet.preimage measurable_fst).compl
  have hpN := divProb_mem_Ioo hb₀ hd₀ hγ
  have hcond0 : ((markedBinaryGWMeasure (divProb b₀ d₀ γ_N)
      (leafMarkProb b₀ d₀ γ_N))[|{ωm | ωm.1 [] = 2}]) S_inf = 0 := by
    rw [ProbabilityTheory.cond_apply (measurableSet_gwRoot 2), measure_mono_null
      Set.inter_subset_right (ae_iff.mp (ae_finite_ulamHarrisAliveSet_markedBinaryGWMeasure _
        ⟨hpN.1.le, hpN.2⟩)), mul_zero]
  rw [← sensTreeMeasure_cond_divides_map_cellToMarkedTree hb₀ hd₀ hγ.1 hγ.2 ν,
    Measure.map_apply measurable_cellToMarkedTree hS_inf,
    show (fun p : SensTreeConfig × (List ℕ → Bool) ↦ cellToMarkedTree p.1 p.2) ⁻¹' S_inf =
      {η | ¬ (sensBranchSet η).Finite} ×ˢ univ by
        ext ⟨η, a⟩; simp [S_inf, ulamHarrisAliveSet_cellToMarkedTree],
    Measure.prod_prod, measure_univ, mul_one, ProbabilityTheory.cond_apply measurableSet_rootDiv,
    mul_eq_zero] at hcond0
  have hnull : S (E ∩ {η | ¬ (sensBranchSet η).Finite}) = 0 :=
    hcond0.resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top S E))
  refine ae_iff.mpr (measure_mono_null (t := E ∩ {η | ¬ (sensBranchSet η).Finite})
    (fun η hη ↦ ⟨?_, hη⟩) hnull)
  by_contra hf; apply hη; convert Set.finite_singleton ([] : List ℕ)
  ext u; rw [mem_sensBranchSet_iff, mem_singleton_iff, sensOrAncAlive_iff]
  cases u with | nil => simp | cons _ w => cases w <;> simp [Bool.eq_false_iff.mpr hf]

/-- Almost sure finiteness of `ancestralResistantSet η` under `sensTreeMeasure` for `0 < b₀ < d₀`
and `γ_N ∈ [0, 1)`. -/
theorem ae_finite_ancestralResistantSet {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ∀ᵐ η ∂sensTreeMeasure b₀ d₀ γ_N ν, (ancestralResistantSet η).Finite := by
  filter_upwards [ae_finite_sensBranchSet hb₀ hd₀ hγ ν] with η hfin
  exact hfin.subset (ancestralResistantSet_subset_sensBranchSet η)

private lemma cond_compProd_fst_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (κ : Kernel α β) [IsProbabilityMeasure μ] [IsMarkovKernel κ] {E : Set α}
    (hE : MeasurableSet E) : (μ.compProd κ)[|Prod.fst ⁻¹' E] = (μ[|E]).compProd κ := by
  have : IsFiniteMeasure (μ[|E]) := by
    by_cases hμE : μ E = 0
    · rw [cond_eq_zero.mpr (Or.inr hμE)]; infer_instance
    · have := cond_isProbabilityMeasure hμE; infer_instance
  ext s hs
  have hpre (x : α) : κ x (Prod.mk x ⁻¹' (Prod.fst ⁻¹' E ∩ s)) =
      E.indicator (fun x ↦ κ x (Prod.mk x ⁻¹' s)) x := by
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]; congr 1; ext y; simp [hx]
    · rw [Set.indicator_of_notMem hx, show Prod.mk x ⁻¹' (Prod.fst ⁻¹' E ∩ s) = ∅ by
        ext; simp [hx], measure_empty]
  rw [ProbabilityTheory.cond_apply (measurable_fst hE), show (μ.compProd κ) (Prod.fst ⁻¹' E) = μ E
      by rw [← Measure.fst_apply hE, Measure.fst_compProd],
    Measure.compProd_apply ((measurable_fst hE).inter hs)]
  simp_rw [hpre]; rw [lintegral_indicator hE, ← smul_eq_mul]
  change (μ E)⁻¹ • ∫⁻ x, κ x (Prod.mk x ⁻¹' s) ∂(μ.restrict E) = ((μ[|E]).compProd κ) s
  rw [← lintegral_smul_measure, Measure.compProd_apply hs]; rfl

private lemma cond_inter_subset_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hBA : B ⊆ A) : (μ[|A])[|B] = μ[|B] := by
  ext T _
  by_cases hμB : μ B = 0
  · have hμAB : (μ[|A]) B = 0 := by
      rw [ProbabilityTheory.cond_apply hA, measure_mono_null Set.inter_subset_right hμB, mul_zero]
    rw [ProbabilityTheory.cond_apply hB, ProbabilityTheory.cond_apply hB, measure_mono_null
      Set.inter_subset_left hμAB, measure_mono_null Set.inter_subset_left hμB, mul_zero, mul_zero]
  · have hμA : μ A ≠ 0 := fun h0 ↦ hμB (measure_mono_null hBA h0)
    rw [ProbabilityTheory.cond_apply hB, ProbabilityTheory.cond_apply hA,
      ProbabilityTheory.cond_apply hA, ProbabilityTheory.cond_apply hB,
      Set.inter_eq_right.mpr hBA, ← Set.inter_assoc, Set.inter_eq_right.mpr hBA,
      ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr (measure_ne_top μ A))) (Or.inr hμB),
      inv_inv, mul_assoc (μ A) (μ B)⁻¹ _, mul_left_comm (μ B)⁻¹ (μ A)⁻¹ _, ← mul_assoc (μ A) _ _,
      ENNReal.mul_inv_cancel hμA (measure_ne_top μ A), one_mul]

lemma rootDiv_div_divProb {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ico (0 : ℝ) 1) : (b₀ / (b₀ + d₀)) / divProb b₀ d₀ γ_N = 1 / (1 - γ_N) := by
  rw [divProb_apply]; field_simp [(by linarith : b₀ + d₀ ≠ 0), sub_ne_zero.mpr hγ.2.ne', hb₀.ne']

/-- Exact coupling bridge between `sensTreeMeasure (ancestralEvent k)` and
`markedBinaryGWMeasure p_N β_N` for `k ≥ 1`. -/
theorem sensTreeMeasure_real_ancestralEvent_eq {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] {k : ℕ} (hk : 1 ≤ k) :
    (sensTreeMeasure b₀ d₀ γ_N ν).real (ancestralEvent k) =
      (1 / (1 - γ_N)) * (markedBinaryGWMeasure (divProb b₀ d₀ γ_N)
        (leafMarkProb b₀ d₀ γ_N)).real {ωm | markedLeafCount ωm = k ∧ ωm.1 [] = 2} := by
  let S := sensTreeMeasure b₀ d₀ γ_N ν; let A := auxMarkMeasure (leafMarkProb b₀ d₀ γ_N)
  let M := markedBinaryGWMeasure (divProb b₀ d₀ γ_N) (leafMarkProb b₀ d₀ γ_N)
  have hsub : ancestralEvent k ⊆ {η | (η []).2.1 = true} := fun _ hη ↦
    root_divides_of_one_le_ancestralResistantCount ((mem_ancestralEvent_iff.mp hη).symm ▸ hk)
  have hm_k : MeasurableSet {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | markedLeafCount ωm = k} :=
    measurable_markedLeafCount (.singleton k)
  have hpre_val : ((S[|{η | (η []).2.1 = true}]).prod A) (ancestralEvent k ×ˢ univ) =
      (M[|{ωm | ωm.1 [] = 2}]) {ωm | markedLeafCount ωm = k} := by
    rw [show ancestralEvent k ×ˢ (univ : Set (List ℕ → Bool)) =
        (fun p : SensTreeConfig × (List ℕ → Bool) ↦ cellToMarkedTree p.1 p.2) ⁻¹'
          {ωm | markedLeafCount ωm = k} by ext ⟨_, _⟩; simp [ancestralEvent_def],
      ← Measure.map_apply measurable_cellToMarkedTree hm_k,
      sensTreeMeasure_cond_divides_map_cellToMarkedTree hb₀ hd₀ hγ.1 hγ.2 ν]
  rw [Measure.prod_prod, measure_univ, mul_one,
    ProbabilityTheory.cond_apply measurableSet_rootDiv, Set.inter_eq_right.mpr hsub,
    ProbabilityTheory.cond_apply (measurableSet_gwRoot 2)] at hpre_val
  have hreal_eq := congrArg ENNReal.toReal hpre_val
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ← Measure.real, ← Measure.real, Measure.real,
    sensTreeMeasure_root_divides hb₀ hd₀ ν, ENNReal.toReal_ofReal (div_nonneg hb₀.le (by linarith)),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← Measure.real, ← Measure.real,
    show {ωm : (List ℕ → ℕ) × (List ℕ → Bool) | ωm.1 [] = 2} ∩ {ωm | markedLeafCount ωm = k} =
      {ωm | markedLeafCount ωm = k ∧ ωm.1 [] = 2} by ext; exact and_comm,
    gwTree_real_root_two hb₀ hd₀ hγ,
    inv_mul_eq_iff_eq_mul₀ (div_pos hb₀ (by linarith)).ne'] at hreal_eq
  rw [hreal_eq, ← mul_assoc, ← div_eq_mul_inv, rootDiv_div_divProb hb₀ hd₀ hγ]

/-- Root-dividing coupling on the ancestral-cell space: pairing
`(sensAncestralCellMeasure b₀ d₀ γ_N ν)[|{p | (p.1 []).2.1 = true}]` with
`auxMarkMeasure (leafMarkProb b₀ d₀ γ_N)` and applying `(z ↦ (cellToMarkedTree z.1.1 z.2, z.1.2))`
preserves measure onto `(markedBinaryGWMarkedLeafMeasure p_N β_N)[|{x | x.1.1 [] = 2}]`. -/
theorem sensAncestralCellMeasure_cond_divides_map {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    MeasurePreserving
      (fun z : (SensTreeConfig × List ℕ) × (List ℕ → Bool) ↦ (cellToMarkedTree z.1.1 z.2, z.1.2))
      (((sensAncestralCellMeasure b₀ d₀ γ_N ν)[|{p | (p.1 []).2.1 = true}]).prod
        (auxMarkMeasure (leafMarkProb b₀ d₀ γ_N)))
      ((markedBinaryGWMarkedLeafMeasure (divProb b₀ d₀ γ_N)
        (leafMarkProb b₀ d₀ γ_N))[|{x | x.1.1 [] = 2}]) := by
  let S := sensTreeMeasure b₀ d₀ γ_N ν; let E : Set SensTreeConfig := {η | (η []).2.1 = true}
  let p_N := divProb b₀ d₀ γ_N; let β_N := leafMarkProb b₀ d₀ γ_N
  have := cond_isProbabilityMeasure (sensTreeMeasure_root_divides_ne_zero (γ_N := γ_N) hb₀ hd₀ ν)
  have := cond_isProbabilityMeasure (gwTree_root_two_ne_zero hb₀ hd₀ hγ)
  refine ⟨measurable_cellToMarkedPair, ?_⟩
  rw [sensAncestralCellMeasure_def, markedBinaryGWMarkedLeafMeasure_def,
    show {p : SensTreeConfig × List ℕ | (p.1 []).2.1 = true} = Prod.fst ⁻¹' E from rfl,
    show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ | x.1.1 [] = 2} =
      Prod.fst ⁻¹' {ωm | ωm.1 [] = 2} from rfl,
    cond_compProd_fst_preimage S ancestralCellKernel measurableSet_rootDiv,
    cond_compProd_fst_preimage (markedBinaryGWMeasure p_N β_N) markedLeafKernel
      (measurableSet_gwRoot 2)]
  ext T hT; rw [Measure.map_apply measurable_cellToMarkedPair hT, ← lintegral_indicator_one hT,
    ← lintegral_indicator_one (measurable_cellToMarkedPair hT)]
  let f : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ → ℝ≥0∞ := T.indicator 1
  have hf : Measurable f := measurable_const.indicator hT
  rw [show (cellToMarkedPair ⁻¹' T).indicator 1 = fun z ↦ f (cellToMarkedPair z) by
      ext z; by_cases hz : cellToMarkedPair z ∈ T <;> simp [f, hz],
    lintegral_prod_symm' (fun z ↦ f (cellToMarkedPair z)) (hf.comp measurable_cellToMarkedPair)]
  let G (ωm : (List ℕ → ℕ) × (List ℕ → Bool)) : ℝ≥0∞ :=
    ∫⁻ u : List ℕ, f (ωm, u) ∂(markedLeafKernel ωm)
  have hG : Measurable G := Measurable.lintegral_kernel_prod_right (κ := markedLeafKernel) hf
  rw [lintegral_congr fun a ↦ (by
      have hinner : Measurable fun p : SensTreeConfig × List ℕ ↦
          f (cellToMarkedTree p.1 a, p.2) :=
        hf.comp ((measurable_cellToMarkedTree.comp
          (measurable_fst.prodMk measurable_const)).prodMk measurable_snd)
      rw [Measure.lintegral_compProd hinner]
      exact lintegral_congr fun η ↦ by simp only [G, markedLeafKernel_cellToMarkedTree η a] :
      (∫⁻ p, f (cellToMarkedTree p.1 a, p.2) ∂((S[|E]).compProd ancestralCellKernel)) =
        ∫⁻ η, G (cellToMarkedTree η a) ∂(S[|E])),
    ← lintegral_prod_symm' (fun q : SensTreeConfig × (List ℕ → Bool) ↦
      G (cellToMarkedTree q.1 q.2)) (hG.comp measurable_cellToMarkedTree),
    ← lintegral_map hG measurable_cellToMarkedTree,
    sensTreeMeasure_cond_divides_map_cellToMarkedTree hb₀ hd₀ hγ.1 hγ.2 ν]
  exact (Measure.lintegral_compProd hf).symm

private lemma sensAncestralCellMeasure_cond_sub_map {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀)
    (hγ : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {C : SensTreeConfig → Prop} {CGW : (List ℕ → ℕ) × (List ℕ → Bool) → Prop}
    (hC : MeasurableSet {η | C η}) (hCGW : MeasurableSet {ωm | CGW ωm})
    (hsub : ∀ η, C η → (η []).2.1 = true) (hiff : ∀ η a, C η ↔ CGW (cellToMarkedTree η a)) :
    MeasurePreserving
      (fun z : (SensTreeConfig × List ℕ) × (List ℕ → Bool) ↦ (cellToMarkedTree z.1.1 z.2, z.1.2))
      (((sensAncestralCellMeasure b₀ d₀ γ_N ν)[|{p | C p.1}]).prod
        (auxMarkMeasure (leafMarkProb b₀ d₀ γ_N)))
      ((markedBinaryGWMarkedLeafMeasure (divProb b₀ d₀ γ_N)
        (leafMarkProb b₀ d₀ γ_N))[|{x | CGW x.1 ∧ x.1.1 [] = 2}]) := by
  let P_anc := sensAncestralCellMeasure b₀ d₀ γ_N ν
  let A := auxMarkMeasure (leafMarkProb b₀ d₀ γ_N)
  let Q_gw := markedBinaryGWMarkedLeafMeasure (divProb b₀ d₀ γ_N) (leafMarkProb b₀ d₀ γ_N)
  let E_anc : Set (SensTreeConfig × List ℕ) := {p | (p.1 []).2.1 = true}
  let E_gw : Set (((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ) := {x | x.1.1 [] = 2}
  have hE_anc : MeasurableSet E_anc := measurableSet_rootDiv.preimage measurable_fst
  have hC_anc : MeasurableSet {p : SensTreeConfig × List ℕ | C p.1} := hC.preimage measurable_fst
  have hE_gw : MeasurableSet E_gw := (measurableSet_gwRoot 2).preimage measurable_fst
  have hCGW_x : MeasurableSet {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ | CGW x.1} :=
    hCGW.preimage measurable_fst
  refine ⟨measurable_cellToMarkedPair, ?_⟩
  rw [← cond_inter_subset_eq P_anc hE_anc hC_anc (fun p hp ↦ hsub p.1 hp),
    show {x : ((List ℕ → ℕ) × (List ℕ → Bool)) × List ℕ | CGW x.1 ∧ x.1.1 [] = 2} =
      E_gw ∩ {x | CGW x.1} by ext x; simp [E_gw, and_comm],
    ← cond_inter_subset_eq Q_gw hE_gw (hE_gw.inter hCGW_x) Set.inter_subset_left]
  have hP_pos : P_anc E_anc ≠ 0 := by
    dsimp only [P_anc]
    rw [show E_anc = Prod.fst ⁻¹' {η | (η []).2.1 = true} from rfl,
      sensAncestralCellMeasure_def, ← Measure.fst_apply measurableSet_rootDiv,
      Measure.fst_compProd]
    exact sensTreeMeasure_root_divides_ne_zero hb₀ hd₀ ν
  have : IsProbabilityMeasure (P_anc[|E_anc]) := cond_isProbabilityMeasure hP_pos
  have hcond_eq : (Q_gw[|E_gw])[|E_gw ∩ {x | CGW x.1}] = (Q_gw[|E_gw])[|{x | CGW x.1}] := by
    ext s _; rw [ProbabilityTheory.cond_apply (hE_gw.inter hCGW_x),
      ProbabilityTheory.cond_apply hCGW_x]
    simp_rw [ProbabilityTheory.cond_apply hE_gw, ← Set.inter_assoc, Set.inter_self]
  have hmap_cond : (((P_anc[|E_anc]).prod A)[|cellToMarkedPair ⁻¹' {x | CGW x.1}]).map
      cellToMarkedPair = ((((P_anc[|E_anc]).prod A)).map cellToMarkedPair)[|{x | CGW x.1}] := by
    ext T hT; rw [Measure.map_apply measurable_cellToMarkedPair hT,
      ProbabilityTheory.cond_apply (measurable_cellToMarkedPair hCGW_x),
      ProbabilityTheory.cond_apply hCGW_x, Measure.map_apply measurable_cellToMarkedPair hCGW_x,
      Measure.map_apply measurable_cellToMarkedPair (hCGW_x.inter hT), Set.preimage_inter]
  have hprod_cond : (((P_anc[|E_anc])[|{p : SensTreeConfig × List ℕ | C p.1}]).prod A) =
      (((P_anc[|E_anc]).prod A)[|{p : SensTreeConfig × List ℕ | C p.1} ×ˢ Set.univ]) := by
    by_cases hμE : (P_anc[|E_anc]) {p | C p.1} = 0
    · rw [cond_eq_zero.mpr (Or.inr hμE), Measure.zero_prod,
        cond_eq_zero.mpr (Or.inr (by rw [Measure.prod_prod, hμE, zero_mul]))]
    · have := cond_isProbabilityMeasure hμE; refine Measure.prod_eq fun s t _ _ ↦ ?_
      rw [ProbabilityTheory.cond_apply (hC_anc.prod .univ), Measure.prod_prod, measure_univ,
        mul_one, Set.prod_inter_prod, Set.univ_inter, Measure.prod_prod,
        ProbabilityTheory.cond_apply hC_anc, mul_assoc]
  rw [hcond_eq, ← (sensAncestralCellMeasure_cond_divides_map hb₀ hd₀ hγ ν).map_eq, ← hmap_cond,
    show cellToMarkedPair ⁻¹' {x | CGW x.1} = {p : SensTreeConfig × List ℕ | C p.1} ×ˢ univ by
      ext ⟨⟨η, u⟩, a⟩; simp [(hiff η a).symm], ← hprod_cond]

/-- Coupling on `{p | p.1 ∈ ancestralEvent 1}` to `markedBinaryGWMarkedLeafMeasure` conditioned on
`{x | markedLeafCount x.1 = 1 ∧ x.1.1 [] = 2}`. -/
theorem sensAncestralCellMeasure_cond_ancestralEvent_one_map {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    MeasurePreserving
      (fun z : (SensTreeConfig × List ℕ) × (List ℕ → Bool) ↦ (cellToMarkedTree z.1.1 z.2, z.1.2))
      (((sensAncestralCellMeasure b₀ d₀ γ_N ν)[|{p | p.1 ∈ ancestralEvent 1}]).prod
        (auxMarkMeasure (leafMarkProb b₀ d₀ γ_N)))
      ((markedBinaryGWMarkedLeafMeasure (divProb b₀ d₀ γ_N)
        (leafMarkProb b₀ d₀ γ_N))[|{x | markedLeafCount x.1 = 1 ∧ x.1.1 [] = 2}]) :=
  sensAncestralCellMeasure_cond_sub_map hb₀ hd₀ hγ ν (measurableSet_ancestralEvent 1)
    (measurable_markedLeafCount (.singleton 1)) (fun _ hη ↦
      root_divides_of_one_le_ancestralResistantCount (by rw [mem_ancestralEvent_iff.mp hη]))
    (fun η a ↦ by simp [ancestralEvent_def, markedLeafCount_cellToMarkedTree])

/-- Coupling on `{p | 1 ≤ ancestralResistantCount p.1}` to `markedBinaryGWMarkedLeafMeasure`
conditioned on `{x | 1 ≤ markedLeafCount x.1 ∧ x.1.1 [] = 2}`. -/
theorem sensAncestralCellMeasure_cond_one_le_map {b₀ d₀ γ_N : ℝ} (hb₀ : 0 < b₀)
    (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Ico (0 : ℝ) 1) (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    MeasurePreserving
      (fun z : (SensTreeConfig × List ℕ) × (List ℕ → Bool) ↦ (cellToMarkedTree z.1.1 z.2, z.1.2))
      (((sensAncestralCellMeasure b₀ d₀ γ_N ν)[|{p | 1 ≤ ancestralResistantCount p.1}]).prod
        (auxMarkMeasure (leafMarkProb b₀ d₀ γ_N)))
      ((markedBinaryGWMarkedLeafMeasure (divProb b₀ d₀ γ_N)
        (leafMarkProb b₀ d₀ γ_N))[|{x | 1 ≤ markedLeafCount x.1 ∧ x.1.1 [] = 2}]) :=
  sensAncestralCellMeasure_cond_sub_map hb₀ hd₀ hγ ν
    (measurable_ancestralResistantCount measurableSet_Ici)
    (measurable_markedLeafCount measurableSet_Ici)
    (fun _ hη ↦ root_divides_of_one_le_ancestralResistantCount hη)
    (fun η a ↦ by simp [markedLeafCount_cellToMarkedTree])

/-! ### 2. Lemma 3.3 and edge-depth vs. vertex-generation disproof -/

/-- Lemma 3.3 (`\label{lemma:GWgen}`, `main.tex:298-306`): conditional generation law
`g = |L| + 1` of a uniformly chosen leaf given `markedLeafCount = 1`. -/
theorem lemma_GWgen {p β : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Ioc (0 : ℝ) 1)
    {g : ℕ} (hg : 1 ≤ g) :
    ((markedBinaryGWLeafMeasure p β)[|{x | markedLeafCount x.1 = 1}]).real
        {x | x.2.length + 1 = g} = markedGenParam p β * (1 - markedGenParam p β) ^ (g - 1) :=
  markedBinaryGWLeafMeasure_cond_markedLeafCount_eq_one_gen hp hβ hg

/-- Counterexample showing that under literal edge depth `|L|` (rather than vertex generation
`|L| + 1`), the probability at `g = 1` differs from `x * (1 - x)^(1 - 1) = x`. -/
theorem lemma_GWgen_edgeDepth_disproof {p β : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1 / 2))
    (hβ : β ∈ Ioo (0 : ℝ) 1) :
    ((markedBinaryGWLeafMeasure p β)[|{x | markedLeafCount x.1 = 1}]).real {x | x.2.length = 1} ≠
      markedGenParam p β * (1 - markedGenParam p β) ^ (1 - 1) := by
  rw [markedBinaryGWLeafMeasure_cond_markedLeafCount_eq_one_depth hp ⟨hβ.1, hβ.2.le⟩ 1,
    Nat.sub_self, pow_zero, pow_one, mul_one]
  have hx := markedGenParam_mem_Ioo hp hβ
  exact (by nlinarith [hx.1, hx.2] :
    markedGenParam p β * (1 - markedGenParam p β) < markedGenParam p β).ne


end Papers.arxiv_2303_04069
