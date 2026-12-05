module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron J. Gutknecht, Abdullah Makkeh,
   Michael Wibral, "From Babel to Boole: The Logical Organization of Information
   Decompositions", arXiv:2306.00734 (v1), https://arxiv.org/abs/2306.00734v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00734.Parthood
public import Papers.arxiv_2306_00734.Synergy
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Relation to Previous Approaches: Modified Synergistic Disclosure and Gain/Loss Lattices

This module formalizes Section 6 (`sec:babel_to_boole:rel_prev_appr`) of Gutknecht, Makkeh, and
Wibral (`arXiv:2306.00734v1`):

1. **Subset mutual information and chain rule**: `sourceSubsetRV`, `subsetMutualInfoRVReal`,
   `subsetMutualInfoRVReal_empty`, `complCondMutualInfoRVReal`, and
   `subsetMutualInfoRVReal_add_complCondMutualInfoRVReal`.
2. **Modified synergistic disclosure**: `IsAlphaSynergistic`, `IsMarkovChainTarget`,
   `jointChannelMeasure`, `synergisticDisclosure`,
   `mutualInfo_le_synergisticDisclosure_of_coupling`, `modifiedSynergisticDisclosure`,
   `modifiedSynergisticDisclosure_consistent`, `synergisticDisclosure_andGate_eq`, and
   `synergisticDisclosure_not_consistent_fin2`.
3. **Gain and loss lattices**: `gainLatticeOrderIso`, `lossLatticeOrderIso`,
   `atomsOfRedundancy_eq_atomsOfWeakSynergy_of_atom`, compatibility criteria, and conservation.

## Source correspondence

- `main.tex`, Section 6 (lines 457–483), Equations (51)–(52).
- Source discrepancies: None in Section 6.
-/

namespace Papers.arxiv_2306_00734

open Finset MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

public section

private lemma shannonEntropyRVReal_prod_comm {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (U : Ω → α) (V : Ω → β) (P : Measure Ω) (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    shannonEntropyRVReal (fun ω ↦ (U ω, V ω)) P = shannonEntropyRVReal (fun ω ↦ (V ω, U ω)) P :=
  shannonEntropyRVReal_comp_equiv MeasurableEquiv.prodComm (hV.prodMk hU)

/-! ### Subset Mutual Information and Chain Rule -/

section SubsetMutualInfo
variable {Ω ι Y : Type*} {X : ι → Type*}

/-- Projection of a tuple of source random variables `S` onto a subset `a : Finset ι`. -/
@[expose] def sourceSubsetRV (S : ∀ i : ι, Ω → X i) (a : Finset ι) : Ω → (∀ i : a, X i.1) :=
  fun ω i ↦ S i.1 ω
/-- Definitional unfolding of `sourceSubsetRV`. -/
lemma sourceSubsetRV_def (S : ∀ i : ι, Ω → X i) (a : Finset ι) :
    sourceSubsetRV S a = fun ω (i : a) ↦ S i.1 ω := rfl
/-- Pointwise evaluation of `sourceSubsetRV`. -/
@[simp] lemma sourceSubsetRV_apply (S : ∀ i : ι, Ω → X i) (a : Finset ι)
    (ω : Ω) (i : { x : ι // x ∈ a }) : sourceSubsetRV S a ω i = S i.1 ω := rfl
/-- Measurability of `sourceSubsetRV S a` from coordinate measurability of `S`. -/
lemma measurable_sourceSubsetRV [MeasurableSpace Ω] [∀ i, MeasurableSpace (X i)]
    {S : ∀ i : ι, Ω → X i} (hS : ∀ i, Measurable (S i)) (a : Finset ι) :
    Measurable (sourceSubsetRV S a) := Measurable.of_eval fun i ↦ hS i.1

section FinSubsetMI
variable [MeasurableSpace Ω] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
  [Fintype Y] [MeasurableSpace Y]

/-- Mutual information `I(a : T) = H(S_a) + H(T) - H(S_a, T)` under measure `P`. -/
@[expose] noncomputable def subsetMutualInfoRVReal
    (S : ∀ i : ι, Ω → X i) (T : Ω → Y) (P : Measure Ω) (a : Finset ι) : ℝ :=
  shannonEntropyRVReal (sourceSubsetRV S a) P + shannonEntropyRVReal T P -
    shannonEntropyRVReal (fun ω ↦ (sourceSubsetRV S a ω, T ω)) P
/-- Definitional unfolding of `subsetMutualInfoRVReal`. -/
lemma subsetMutualInfoRVReal_def
    (S : ∀ i : ι, Ω → X i) (T : Ω → Y) (P : Measure Ω) (a : Finset ι) :
    subsetMutualInfoRVReal S T P a = shannonEntropyRVReal (sourceSubsetRV S a) P +
      shannonEntropyRVReal T P - shannonEntropyRVReal (fun ω ↦ (sourceSubsetRV S a ω, T ω)) P := rfl
/-- Complementary conditional mutual information `I(aᶜ : T | a)` given `a`. -/
@[expose] noncomputable def complCondMutualInfoRVReal [Fintype ι]
    (S : ∀ i : ι, Ω → X i) (T : Ω → Y) (P : Measure Ω) (a : Finset ι) : ℝ :=
  condMutualInfoRVReal (sourceSubsetRV S aᶜ) T (sourceSubsetRV S a) P
/-- Definitional unfolding of `complCondMutualInfoRVReal`. -/
lemma complCondMutualInfoRVReal_def [Fintype ι]
    (S : ∀ i : ι, Ω → X i) (T : Ω → Y) (P : Measure Ω) (a : Finset ι) :
    complCondMutualInfoRVReal S T P a =
      condMutualInfoRVReal (sourceSubsetRV S aᶜ) T (sourceSubsetRV S a) P := rfl

section FinSubsetMIProps
variable [∀ i, MeasurableSingletonClass (X i)] [MeasurableSingletonClass Y]
  {S : ∀ i : ι, Ω → X i} {T : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Agreement of `subsetMutualInfoRVReal` with `mutualInfoRV.toReal`. -/
theorem subsetMutualInfoRVReal_eq_toReal (hS : ∀ i, Measurable (S i)) (hT : Measurable T)
    (a : Finset ι) :
    subsetMutualInfoRVReal S T P a = (mutualInfoRV (sourceSubsetRV S a) T P).toReal := by
  rw [subsetMutualInfoRVReal_def, toReal_mutualInfoRV_eq_add_sub_joint
    (measurable_sourceSubsetRV hS a).aemeasurable hT.aemeasurable]
/-- Nonnegativity of `subsetMutualInfoRVReal` on probability spaces. -/
theorem subsetMutualInfoRVReal_nonneg (hS : ∀ i, Measurable (S i)) (hT : Measurable T)
    (a : Finset ι) : 0 ≤ subsetMutualInfoRVReal S T P a := by
  rw [subsetMutualInfoRVReal_eq_toReal hS hT a]; exact ENNReal.toReal_nonneg
/-- Mutual information with the empty source subset vanishes: `I(∅ : T) = 0`. -/
theorem subsetMutualInfoRVReal_empty (hT : Measurable T) :
    subsetMutualInfoRVReal S T P ∅ = 0 := by
  let u0 : ∀ i : (∅ : Finset ι), X i.1 := fun i ↦ False.elim (notMem_empty i.1 i.2)
  have hH0 : shannonEntropyRVReal (sourceSubsetRV S ∅) P = 0 :=
    (funext fun _ ↦ funext fun i ↦ False.elim (notMem_empty i.1 i.2) :
      sourceSubsetRV S ∅ = fun _ : Ω ↦ u0) ▸ shannonEntropyRVReal_const (P := P) u0
  let eE : Y ≃ᵐ (∀ i : (∅ : Finset ι), X i.1) × Y :=
    ⟨⟨fun y ↦ (u0, y), Prod.snd, fun _ ↦ rfl, fun ⟨_, _⟩ ↦
      Prod.ext (funext fun i ↦ False.elim (notMem_empty i.1 i.2)) rfl⟩,
      measurable_const.prodMk measurable_id, measurable_snd⟩
  have hHT : shannonEntropyRVReal T P =
      shannonEntropyRVReal (fun ω ↦ (sourceSubsetRV S ∅ ω, T ω)) P :=
    (funext fun _ ↦ Prod.ext (funext fun i ↦ False.elim (notMem_empty i.1 i.2)) rfl :
      eE ∘ T = fun ω ↦ (sourceSubsetRV S ∅ ω, T ω)) ▸
      (shannonEntropyRVReal_comp_equiv (P := P) eE hT.aemeasurable).symm
  rw [subsetMutualInfoRVReal_def, hH0, ← hHT]; ring
/-- Data processing bound `I(a : T) ≤ I([n] : T)` for every subset `a : Finset ι`. -/
theorem subsetMutualInfoRVReal_le_univ [Fintype ι] (hS : ∀ i, Measurable (S i)) (hT : Measurable T)
    (a : Finset ι) : subsetMutualInfoRVReal S T P a ≤ subsetMutualInfoRVReal S T P Finset.univ := by
  rw [subsetMutualInfoRVReal_eq_toReal hS hT a, subsetMutualInfoRVReal_eq_toReal hS hT Finset.univ]
  exact ENNReal.toReal_mono (mutualInfoRV_ne_top_of_fintype _ _ _)
    (mutualInfoRV_comp_le (measurable_sourceSubsetRV hS Finset.univ).aemeasurable hT.aemeasurable
      (Measurable.of_eval (f := fun (x : ∀ i : (Finset.univ : Finset ι), X i.1) (i : a) ↦
        x ⟨i.1, Finset.mem_univ i.1⟩) fun _ ↦ measurable_pi_apply _) measurable_id)
/-- Nonnegativity of `complCondMutualInfoRVReal` on probability spaces. -/
theorem complCondMutualInfoRVReal_nonneg [Fintype ι] (hS : ∀ i, Measurable (S i))
    (hT : Measurable T) (a : Finset ι) : 0 ≤ complCondMutualInfoRVReal S T P a :=
  condMutualInfoRVReal_nonneg (measurable_sourceSubsetRV hS aᶜ).aemeasurable
    hT.aemeasurable (measurable_sourceSubsetRV hS a).aemeasurable
end FinSubsetMIProps
end FinSubsetMI

private def splitComplMeasurableEquiv [Fintype ι] [DecidableEq ι]
    (X : ι → Type*) [∀ i, MeasurableSpace (X i)] (a : Finset ι) :
    (∀ i : (aᶜ : Finset ι), X i.1) × (∀ i : a, X i.1) ≃ᵐ
      (∀ i : (Finset.univ : Finset ι), X i.1) where
  toFun p i := if hi : i.1 ∈ a then p.2 ⟨i.1, hi⟩ else p.1 ⟨i.1, Finset.mem_compl.mpr hi⟩
  invFun q := (fun i ↦ q ⟨i.1, Finset.mem_univ i.1⟩, fun i ↦ q ⟨i.1, Finset.mem_univ i.1⟩)
  left_inv p := by ext i; · simp only [mem_compl.mp i.2, ↓reduceDIte]
                   · simp only [i.2, ↓reduceDIte]
  right_inv q := by ext i; by_cases hi : i.1 ∈ a <;> simp only [hi, ↓reduceDIte]
  measurable_toFun := Measurable.of_eval fun i ↦ by
    by_cases hi : i.1 ∈ a
    · exact (funext fun _ ↦ by simp only [hi, ↓reduceDIte] :
        (fun p : (∀ j : (aᶜ : Finset ι), X j.1) × (∀ j : a, X j.1) ↦
          if h : i.1 ∈ a then p.2 ⟨i.1, h⟩ else p.1 ⟨i.1, Finset.mem_compl.mpr h⟩) =
        fun p ↦ p.2 ⟨i.1, hi⟩) ▸ (measurable_pi_apply _).comp measurable_snd
    · exact (funext fun _ ↦ by simp only [hi, ↓reduceDIte] :
        (fun p : (∀ j : (aᶜ : Finset ι), X j.1) × (∀ j : a, X j.1) ↦
          if h : i.1 ∈ a then p.2 ⟨i.1, h⟩ else p.1 ⟨i.1, Finset.mem_compl.mpr h⟩) =
        fun p ↦ p.1 ⟨i.1, Finset.mem_compl.mpr hi⟩) ▸ (measurable_pi_apply _).comp measurable_fst
  measurable_invFun := (Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _)

private def assocTripleEquiv (A B C : Type*) [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] : ((A × B) × C) ≃ᵐ ((A × C) × B) where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
    (measurable_snd.comp measurable_fst)
  measurable_invFun := ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
    (measurable_snd.comp measurable_fst)

/-- Mutual information chain rule `I(a : T) + I(aᶜ : T | a) = I([n] : T)`. -/
theorem subsetMutualInfoRVReal_add_complCondMutualInfoRVReal [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {S : ∀ i : ι, Ω → X i} {T : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hS : ∀ i, Measurable (S i)) (hT : Measurable T) (a : Finset ι) :
    subsetMutualInfoRVReal S T P a + complCondMutualInfoRVReal S T P a =
      subsetMutualInfoRVReal S T P Finset.univ := by
  rw [subsetMutualInfoRVReal_def, complCondMutualInfoRVReal_def, condMutualInfoRVReal_eq_joint
    (measurable_sourceSubsetRV hS aᶜ).aemeasurable hT.aemeasurable
    (measurable_sourceSubsetRV hS a).aemeasurable, subsetMutualInfoRVReal_def]
  let eT := (assocTripleEquiv (∀ i : (aᶜ : Finset ι), X i.1) Y (∀ i : a, X i.1)).trans
    ((splitComplMeasurableEquiv X a).prodCongr (MeasurableEquiv.refl Y))
  have h1 : splitComplMeasurableEquiv X a ∘
      (fun ω ↦ (sourceSubsetRV S aᶜ ω, sourceSubsetRV S a ω)) = sourceSubsetRV S Finset.univ := by
    ext ω i; change (if hi : i.1 ∈ a then S i.1 ω else S i.1 ω) = S i.1 ω; split_ifs <;> rfl
  have h3 : eT ∘ (fun ω ↦ ((sourceSubsetRV S aᶜ ω, T ω), sourceSubsetRV S a ω)) =
      fun ω ↦ (sourceSubsetRV S Finset.univ ω, T ω) := funext fun ω ↦ Prod.ext (funext fun i ↦ by
    change (if hi : i.1 ∈ a then S i.1 ω else S i.1 ω) = S i.1 ω; split_ifs <;> rfl) rfl
  rw [← h3, shannonEntropyRVReal_comp_equiv eT (((measurable_sourceSubsetRV hS aᶜ).prodMk
      hT).prodMk (measurable_sourceSubsetRV hS a)).aemeasurable, ← h1,
    shannonEntropyRVReal_comp_equiv (splitComplMeasurableEquiv X a)
      ((measurable_sourceSubsetRV hS aᶜ).prodMk (measurable_sourceSubsetRV hS a)).aemeasurable,
    shannonEntropyRVReal_prod_comm (sourceSubsetRV S a) T P
      (measurable_sourceSubsetRV hS a).aemeasurable hT.aemeasurable]; ring
end SubsetMutualInfo

/-! ### Modified Synergistic Disclosure -/

section ModifiedSynergisticDisclosure
variable {Ω ι Y : Type*} [MeasurableSpace Ω] {X : ι → Type*}

/-- An observable `V : Ω → Z` is `α`-synergistic if `I(V : a) = 0` for every `a ∈ α`. -/
@[expose] def IsAlphaSynergistic [DecidableEq ι] [∀ i, Fintype (X i)]
    [∀ i, MeasurableSpace (X i)] (S : ∀ i : ι, Ω → X i) (P : Measure Ω)
    (α : Order.Antichain (Finset ι)) {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    (V : Ω → Z) : Prop :=
  ∀ a ∈ α, shannonEntropyRVReal V P + shannonEntropyRVReal (sourceSubsetRV S a) P -
    shannonEntropyRVReal (fun ω ↦ (V ω, sourceSubsetRV S a ω)) P = 0
/-- Definitional unfolding of `IsAlphaSynergistic`. -/
lemma isAlphaSynergistic_def [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    (S : ∀ i : ι, Ω → X i) (P : Measure Ω) (α : Order.Antichain (Finset ι))
    {Z : Type*} [Fintype Z] [MeasurableSpace Z] (V : Ω → Z) :
    IsAlphaSynergistic S P α V ↔ ∀ a ∈ α, shannonEntropyRVReal V P +
      shannonEntropyRVReal (sourceSubsetRV S a) P -
      shannonEntropyRVReal (fun ω ↦ (V ω, sourceSubsetRV S a ω)) P = 0 := Iff.rfl

private lemma shannonEntropyRVReal_map_comp {Ω₁ Ω₂ β : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [Fintype β] [MeasurableSpace β] {P : Measure Ω₁} {Φ : Ω₁ → Ω₂}
    {g : Ω₂ → β} (hΦ : Measurable Φ) (hg : Measurable g) :
    shannonEntropyRVReal g (P.map Φ) = shannonEntropyRVReal (g ∘ Φ) P := by
  rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def, Measure.map_map hg hΦ]

private lemma indepFun_const_left {Z β : Type*} [MeasurableSpace Z] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] (z₀ : Z) {f : Ω → β} :
    IndepFun (fun _ : Ω ↦ z₀) f P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s _ _ _; by_cases hmem : z₀ ∈ s
  · simp [show ((fun _ : Ω ↦ z₀) ⁻¹' s) = Set.univ by ext; simp [hmem]]
  · simp [show ((fun _ : Ω ↦ z₀) ⁻¹' s) = ∅ by ext; simp [hmem]]

private lemma const_isAlphaSynergistic [DecidableEq ι] [∀ i, Fintype (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    {S : ∀ i : ι, Ω → X i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : ∀ i, Measurable (S i)) (α : Order.Antichain (Finset ι))
    {Z : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z] (z₀ : Z) :
    IsAlphaSynergistic S P α (fun _ : Ω ↦ z₀) := fun a _ ↦ by
  rw [← toReal_mutualInfoRV_eq_add_sub_joint measurable_const.aemeasurable
    (measurable_sourceSubsetRV hS a).aemeasurable, (mutualInfoRV_eq_zero_iff_indepFun
      measurable_const.aemeasurable (measurable_sourceSubsetRV hS a).aemeasurable).2
      (indepFun_const_left z₀), ENNReal.toReal_zero]

section JointChannelMeasure
variable [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y]

/-- Joint law on `(S, T, V)` formed by coupling `(S, T)` with a stochastic Markov channel
`κ : (∀ i : ι, X i) → PMF (Fin (k + 1))` obeying `V - S - T`. -/
noncomputable def jointChannelMeasure (S : ∀ i : ι, Ω → X i) (T : Ω → Y) (P : Measure Ω)
    {k : ℕ} (κ : (∀ i : ι, X i) → PMF (Fin (k + 1))) :
    Measure ((∀ i : ι, X i) × Y × Fin (k + 1)) :=
  Measure.sum fun p : (∀ i : ι, X i) × Y × Fin (k + 1) ↦
    (P.map (fun ω ↦ (fun i ↦ S i ω, T ω)) {(p.1, p.2.1)} * κ p.1 p.2.2) • Measure.dirac p
/-- Definitional unfolding of `jointChannelMeasure`. -/
theorem jointChannelMeasure_def (S : ∀ i : ι, Ω → X i) (T : Ω → Y) (P : Measure Ω)
    {k : ℕ} (κ : (∀ i : ι, X i) → PMF (Fin (k + 1))) :
    jointChannelMeasure S T P κ =
      Measure.sum fun p : (∀ i : ι, X i) × Y × Fin (k + 1) ↦
        (P.map (fun ω ↦ (fun i ↦ S i ω, T ω)) {(p.1, p.2.1)} * κ p.1 p.2.2) • Measure.dirac p := by
  rfl

/-- Singleton mass of `jointChannelMeasure`: factorizes into the `(S, T)` law and channel `κ`. -/
@[simp] theorem jointChannelMeasure_singleton [Finite ι] [∀ i, MeasurableSingletonClass (X i)]
    [MeasurableSingletonClass Y] (S : ∀ i : ι, Ω → X i) (T : Ω → Y) (P : Measure Ω)
    {k : ℕ} (κ : (∀ i : ι, X i) → PMF (Fin (k + 1)))
    (s : ∀ i : ι, X i) (t : Y) (v : Fin (k + 1)) :
    jointChannelMeasure S T P κ {(s, t, v)} =
      P.map (fun ω ↦ (fun i ↦ S i ω, T ω)) {(s, t)} * κ s v := by
  rw [jointChannelMeasure_def, Measure.sum_apply _ (measurableSet_singleton _),
    tsum_eq_single (s, t, v)]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
  · intro p hp; simp [Measure.dirac_apply' _ (measurableSet_singleton _), hp]

private lemma jointChannelMeasure_sum [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    [Fintype Y] (S : ∀ i : ι, Ω → X i) (T : Ω → Y) (P : Measure Ω)
    {k : ℕ} (κ : (∀ i : ι, X i) → PMF (Fin (k + 1)))
    {A : Set ((∀ i : ι, X i) × Y × Fin (k + 1))} (hA : MeasurableSet A) :
    jointChannelMeasure S T P κ A = ∑ s : ∀ i : ι, X i, ∑ t : Y, ∑ v : Fin (k + 1),
      A.indicator (fun p ↦ P.map (fun ω ↦ (fun i ↦ S i ω, T ω)) {(p.1, p.2.1)} * κ p.1 p.2.2)
        (s, t, v) := by
  rw [jointChannelMeasure_def, Measure.sum_apply _ hA, tsum_fintype, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦
    Finset.sum_congr rfl fun v _ ↦ by by_cases hp : (s, t, v) ∈ A <;>
      simp [Measure.dirac_apply' _ hA, hp]

section JointChannelProps
variable [Finite ι] [∀ i, Finite (X i)] [∀ i, MeasurableSingletonClass (X i)]
  [Finite Y] [MeasurableSingletonClass Y]

/-- `jointChannelMeasure S T P κ` is a probability measure whenever `P` is. -/
theorem isProbabilityMeasure_jointChannelMeasure {S : ∀ i : ι, Ω → X i} {T : Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] (hS : ∀ i, Measurable (S i)) (hT : Measurable T)
    {k : ℕ} (κ : (∀ i : ι, X i) → PMF (Fin (k + 1))) :
    IsProbabilityMeasure (jointChannelMeasure S T P κ) := by
  classical
  have := Fintype.ofFinite ι; have := fun i ↦ Fintype.ofFinite (X i); have := Fintype.ofFinite Y
  have hST : Measurable (fun ω ↦ (fun i ↦ S i ω, T ω)) := (Measurable.of_eval hS).prodMk hT
  have : IsProbabilityMeasure (P.map fun ω ↦ (fun i ↦ S i ω, T ω)) :=
    ⟨by rw [Measure.map_apply hST MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hκ : ∀ s : ∀ i : ι, X i, ∑ v : Fin (k + 1), κ s v = 1 :=
    fun s ↦ by simpa [tsum_fintype] using (κ s).tsum_coe
  refine ⟨?_⟩
  rw [jointChannelMeasure_sum S T P κ MeasurableSet.univ]
  simp_rw [Set.indicator_univ, ← Finset.mul_sum, hκ, mul_one]
  rw [← Fintype.sum_prod_type (f := fun q ↦ (P.map fun ω ↦ (fun i ↦ S i ω, T ω)) {q}),
    sum_measure_singleton, Finset.coe_univ, measure_univ]

/-- Marginalizing out the channel output recovers the joint law of `(S, T)`. -/
theorem jointChannelMeasure_map_fst_snd (S : ∀ i : ι, Ω → X i) (T : Ω → Y) (P : Measure Ω)
    {k : ℕ} (κ : (∀ i : ι, X i) → PMF (Fin (k + 1))) :
    (jointChannelMeasure S T P κ).map (fun p ↦ (p.1, p.2.1)) =
      P.map (fun ω ↦ (fun i ↦ S i ω, T ω)) := by
  classical
  have := Fintype.ofFinite ι; have := fun i ↦ Fintype.ofFinite (X i); have := Fintype.ofFinite Y
  refine Measure.ext_of_singleton fun ⟨s, t⟩ ↦ ?_
  have hmeas : Measurable (fun p : (∀ i : ι, X i) × Y × Fin (k + 1) ↦ (p.1, p.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hκ : ∑ v : Fin (k + 1), κ s v = 1 := by simpa [tsum_fintype] using (κ s).tsum_coe
  rw [Measure.map_apply hmeas (measurableSet_singleton _),
    jointChannelMeasure_sum S T P κ ((measurableSet_singleton _).preimage hmeas)]
  simp_rw [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, ite_and]
  simp [← Finset.mul_sum, hκ]

private lemma jointChannelMeasure_entropy_comp {S : ∀ i : ι, Ω → X i} {T : Ω → Y} {P : Measure Ω}
    (hS : ∀ i, Measurable (S i)) (hT : Measurable T) {k : ℕ}
    (κ : (∀ i : ι, X i) → PMF (Fin (k + 1))) {β : Type*} [Fintype β] [MeasurableSpace β]
    (g : ((∀ i : ι, X i) × Y) → β) (hg : Measurable g) :
    shannonEntropyRVReal (fun p : (∀ i : ι, X i) × Y × Fin (k + 1) ↦ g (p.1, p.2.1))
      (jointChannelMeasure S T P κ) = shannonEntropyRVReal (fun ω ↦ g (fun i ↦ S i ω, T ω)) P := by
  have hproj : Measurable (fun p : (∀ i : ι, X i) × Y × Fin (k + 1) ↦ (p.1, p.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hST : Measurable (fun ω ↦ (fun i ↦ S i ω, T ω)) := (Measurable.of_eval hS).prodMk hT
  change shannonEntropyRVReal (g ∘ fun p : (∀ i : ι, X i) × Y × Fin (k + 1) ↦ (p.1, p.2.1)) _ =
    shannonEntropyRVReal (g ∘ fun ω ↦ (fun i ↦ S i ω, T ω)) P
  rw [← shannonEntropyRVReal_map_comp hproj hg, jointChannelMeasure_map_fst_snd,
    shannonEntropyRVReal_map_comp hST hg]
end JointChannelProps
end JointChannelMeasure

section SynergisticDisclosureDefs
variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
  [Fintype Y] [MeasurableSpace Y]

/-- Markov condition `V - S - T`, expressed as `I(V : T | S) = 0`. -/
@[expose] def IsMarkovChainTarget (S : ∀ i : ι, Ω → X i) (T : Ω → Y) (P : Measure Ω)
    {Z : Type*} [Fintype Z] [MeasurableSpace Z] (V : Ω → Z) : Prop :=
  condMutualInfoRVReal V T (sourceSubsetRV S Finset.univ) P = 0
/-- Definitional unfolding of `IsMarkovChainTarget`. -/
lemma isMarkovChainTarget_def (S : ∀ i : ι, Ω → X i) (T : Ω → Y) (P : Measure Ω)
    {Z : Type*} [Fintype Z] [MeasurableSpace Z] (V : Ω → Z) : IsMarkovChainTarget S T P V ↔
      condMutualInfoRVReal V T (sourceSubsetRV S Finset.univ) P = 0 := Iff.rfl

/-- Synergistic disclosure `I_SD(α : T)` (Equation 51): supremum of `I(V : T)` over all
finite-alphabet stochastic Markov channels `κ : (∀ i, X i) → PMF (Fin (k + 1))` whose channel
output `V` is `α`-synergistic (`I(V : a) = 0` for all `a ∈ α`) under `V - S - T`. -/
noncomputable def synergisticDisclosure
    (S : ∀ i : ι, Ω → X i) (T : Ω → Y) (P : Measure Ω) (α : SynergyAntichain ι) : ℝ :=
  sSup { r : ℝ | ∃ (k : ℕ) (κ : (∀ i : ι, X i) → PMF (Fin (k + 1))),
    let μ := jointChannelMeasure S T P κ
    IsAlphaSynergistic (fun i p ↦ p.1 i) μ α.toAntichain (fun p ↦ p.2.2) ∧
    r = shannonEntropyRVReal (fun p ↦ p.2.2) μ + shannonEntropyRVReal (fun p ↦ p.2.1) μ -
        shannonEntropyRVReal (fun p ↦ (p.2.2, p.2.1)) μ }
/-- Definitional unfolding of `synergisticDisclosure`. -/
theorem synergisticDisclosure_def
    (S : ∀ i : ι, Ω → X i) (T : Ω → Y) (P : Measure Ω) (α : SynergyAntichain ι) :
    synergisticDisclosure S T P α =
      sSup { r : ℝ | ∃ (k : ℕ) (κ : (∀ i : ι, X i) → PMF (Fin (k + 1))),
        let μ := jointChannelMeasure S T P κ
        IsAlphaSynergistic (fun i p ↦ p.1 i) μ α.toAntichain (fun p ↦ p.2.2) ∧
        r = shannonEntropyRVReal (fun p ↦ p.2.2) μ + shannonEntropyRVReal (fun p ↦ p.2.1) μ -
            shannonEntropyRVReal (fun p ↦ (p.2.2, p.2.1)) μ } := by rfl

/-- Modified synergistic disclosure `I_MSD(α : T)` (Equation 52): equals `I(aᶜ : T | a)` when
`α = {a}` is a singleton antichain, and `I_SD(α : T)` otherwise. -/
noncomputable def modifiedSynergisticDisclosure
    (S : ∀ i : ι, Ω → X i) (T : Ω → Y) (P : Measure Ω) (α : SynergyAntichain ι) : ℝ :=
  @dite ℝ (∃ a : Finset ι, α.toAntichain = Order.Antichain.singleton a)
    (Classical.propDecidable _) (fun h ↦ complCondMutualInfoRVReal S T P (Classical.choose h))
    (fun _ ↦ synergisticDisclosure S T P α)
/-- Evaluation of `modifiedSynergisticDisclosure` at a singleton antichain `α = {a}`. -/
theorem modifiedSynergisticDisclosure_singleton
    (S : ∀ i : ι, Ω → X i) (T : Ω → Y) (P : Measure Ω) (α : SynergyAntichain ι)
    {a : Finset ι} (ha : α.toAntichain = Order.Antichain.singleton a) :
    modifiedSynergisticDisclosure S T P α = complCondMutualInfoRVReal S T P a := by
  have hex : ∃ b : Finset ι, α.toAntichain = Order.Antichain.singleton b := ⟨a, ha⟩
  rw [modifiedSynergisticDisclosure, dite_eq_left_of_eq_true (eq_true hex),
    Order.Antichain.singleton_injective ((Classical.choose_spec hex).symm.trans ha)]
/-- Evaluation of `modifiedSynergisticDisclosure` at a non-singleton antichain (`|α| ≥ 2`). -/
theorem modifiedSynergisticDisclosure_of_not_singleton
    (S : ∀ i : ι, Ω → X i) (T : Ω → Y) (P : Measure Ω) (α : SynergyAntichain ι)
    (hna : ¬ ∃ a : Finset ι, α.toAntichain = Order.Antichain.singleton a) :
    modifiedSynergisticDisclosure S T P α = synergisticDisclosure S T P α := by
  rw [modifiedSynergisticDisclosure, dite_eq_right_of_eq_false (eq_false hna)]

section SynergisticDisclosureProps
variable [∀ i, MeasurableSingletonClass (X i)] [MeasurableSingletonClass Y]
  {S : ∀ i : ι, Ω → X i} {T : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Data processing inequality under the Markov condition `V - S - T`: `I(V : T) ≤ I(S : T)`. -/
theorem mutualInfo_le_of_markov (hS : ∀ i, Measurable (S i)) (hT : Measurable T)
    {Z : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z] {V : Ω → Z}
    (hV : Measurable V) (hM : IsMarkovChainTarget S T P V) :
    shannonEntropyRVReal V P + shannonEntropyRVReal T P -
      shannonEntropyRVReal (fun ω ↦ (V ω, T ω)) P ≤ subsetMutualInfoRVReal S T P Finset.univ := by
  let Suniv := sourceSubsetRV S Finset.univ
  have hSuniv : Measurable Suniv := measurable_sourceSubsetRV hS Finset.univ
  have hVT := toReal_mutualInfoRV_eq_add_sub_joint (P := P) hV.aemeasurable hT.aemeasurable
  have hdpi : (mutualInfoRV V T P).toReal ≤ (mutualInfoRV (fun ω ↦ (V ω, Suniv ω)) T P).toReal :=
    ENNReal.toReal_mono (mutualInfoRV_ne_top_of_fintype _ _ _) (mutualInfoRV_comp_le
      (hV.prodMk hSuniv).aemeasurable hT.aemeasurable measurable_fst measurable_id)
  have hjoint := toReal_mutualInfoRV_eq_add_sub_joint (P := P)
    (hV.prodMk hSuniv).aemeasurable hT.aemeasurable
  have hcmi := condMutualInfoRVReal_eq_joint (P := P)
    hV.aemeasurable hT.aemeasurable hSuniv.aemeasurable
  have htr : (assocTripleEquiv Z Y (∀ i : (Finset.univ : Finset ι), X i.1)) ∘
      (fun ω ↦ ((V ω, T ω), Suniv ω)) = fun ω ↦ ((V ω, Suniv ω), T ω) := rfl
  rw [isMarkovChainTarget_def] at hM
  rw [← shannonEntropyRVReal_prod_comm Suniv T P hSuniv.aemeasurable hT.aemeasurable,
    ← shannonEntropyRVReal_comp_equiv (assocTripleEquiv Z Y (∀ i : (Finset.univ : Finset ι), X i.1))
      ((hV.prodMk hT).prodMk hSuniv).aemeasurable, htr] at hcmi
  rw [subsetMutualInfoRVReal_def] at *; linarith

/-- Every Markov channel `κ` automatically satisfies the Markov condition `V - S - T`. -/
theorem jointChannelMeasure_isMarkovChainTarget (hS : ∀ i, Measurable (S i)) (hT : Measurable T)
    {k : ℕ} (κ : (∀ i : ι, X i) → PMF (Fin (k + 1))) :
    IsMarkovChainTarget (fun i p ↦ p.1 i) (fun p ↦ p.2.1)
      (jointChannelMeasure S T P κ) (fun p ↦ p.2.2) := by
  have : IsProbabilityMeasure (jointChannelMeasure S T P κ) :=
    isProbabilityMeasure_jointChannelMeasure hS hT κ
  let μ := jointChannelMeasure S T P κ; let μST := P.map fun ω ↦ (fun i ↦ S i ω, T ω)
  have hSm : ∀ i : ι, Measurable (fun p : (∀ j : ι, X j) × Y × Fin (k + 1) ↦ p.1 i) :=
    fun i ↦ (measurable_pi_apply i).comp measurable_fst
  have hVm : Measurable (fun p : (∀ j : ι, X j) × Y × Fin (k + 1) ↦ p.2.2) :=
    measurable_snd.comp measurable_snd
  have hTm : Measurable (fun p : (∀ j : ι, X j) × Y × Fin (k + 1) ↦ p.2.1) :=
    measurable_fst.comp measurable_snd
  rw [isMarkovChainTarget_def, condMutualInfoRVReal_eq_zero_iff hVm.aemeasurable hTm.aemeasurable
    (measurable_sourceSubsetRV hSm Finset.univ).aemeasurable]
  intro v t w
  let s : ∀ i : ι, X i := fun i ↦ w ⟨i, Finset.mem_univ i⟩
  have hw_eq : sourceSubsetRV (fun i (p : (∀ j : ι, X j) × Y × Fin (k + 1)) ↦ p.1 i)
      Finset.univ ⁻¹' {w} = Prod.fst ⁻¹' {s} := by
    ext ⟨s', _, _⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
      sourceSubsetRV_apply]; exact ⟨fun h i ↦ h ⟨i, Finset.mem_univ i⟩, fun h i ↦ h i.1⟩
  have hκ : ∑ v' : Fin (k + 1), κ s v' = 1 := by simpa [tsum_fintype] using (κ s).tsum_coe
  have h1 : μ ((fun p ↦ p.2.2) ⁻¹' {v} ∩ ((fun p ↦ p.2.1) ⁻¹' {t} ∩ Prod.fst ⁻¹' {s})) =
      μST {(s, t)} * κ s v := by
    rw [show (fun p : (∀ j : ι, X j) × Y × Fin (k + 1) ↦ p.2.2) ⁻¹' {v} ∩
        ((fun p ↦ p.2.1) ⁻¹' {t} ∩ Prod.fst ⁻¹' {s}) = {(s, t, v)} by
      ext ⟨_, _, _⟩; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Prod.mk.injEq]; tauto]
    exact jointChannelMeasure_singleton S T P κ s t v
  have h2 : μ (Prod.fst ⁻¹' {s}) = ∑ t' : Y, μST {(s, t')} := by
    classical
    rw [jointChannelMeasure_sum S T P κ ((measurableSet_singleton s).preimage measurable_fst)]
    simp [Set.indicator_apply, ← Finset.mul_sum, hκ]; rfl
  have h3 : μ ((fun p ↦ p.2.2) ⁻¹' {v} ∩ Prod.fst ⁻¹' {s}) =
      (∑ t' : Y, μST {(s, t')}) * κ s v := by
    classical
    rw [jointChannelMeasure_sum S T P κ (((measurableSet_singleton v).preimage hVm).inter
      ((measurableSet_singleton s).preimage measurable_fst))]
    simp [Set.indicator_apply, ite_and, Finset.sum_mul]; rfl
  have h4 : μ ((fun p ↦ p.2.1) ⁻¹' {t} ∩ Prod.fst ⁻¹' {s}) = μST {(s, t)} := by
    classical
    rw [jointChannelMeasure_sum S T P κ (((measurableSet_singleton t).preimage hTm).inter
      ((measurableSet_singleton s).preimage measurable_fst))]
    simp [Set.indicator_apply, ite_and, ← Finset.mul_sum, hκ]; rfl
  rw [hw_eq, Measure.real, Measure.real, Measure.real, Measure.real, h1, h2, h3, h4,
    ENNReal.toReal_mul, ENNReal.toReal_mul]; ring

private lemma jointChannelMeasure_mi_le_univ (hS : ∀ i, Measurable (S i)) (hT : Measurable T)
    {k : ℕ} (κ : (∀ i : ι, X i) → PMF (Fin (k + 1))) :
    let μ := jointChannelMeasure S T P κ
    shannonEntropyRVReal (fun p ↦ p.2.2) μ + shannonEntropyRVReal (fun p ↦ p.2.1) μ -
      shannonEntropyRVReal (fun p ↦ (p.2.2, p.2.1)) μ ≤
        subsetMutualInfoRVReal S T P Finset.univ := by
  intro μ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_jointChannelMeasure hS hT κ
  have hg1 : Measurable (fun q : (∀ i : ι, X i) × Y ↦
      fun i : (Finset.univ : Finset ι) ↦ q.1 i.1) :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply i.1).comp measurable_fst
  rw [show subsetMutualInfoRVReal S T P Finset.univ =
      subsetMutualInfoRVReal (fun i p ↦ p.1 i) (fun p ↦ p.2.1) μ Finset.univ by
    rw [subsetMutualInfoRVReal_def, subsetMutualInfoRVReal_def]
    exact congrArg₂ (· - ·) (congrArg₂ (· + ·)
      (jointChannelMeasure_entropy_comp hS hT κ _ hg1).symm
      (jointChannelMeasure_entropy_comp hS hT κ Prod.snd measurable_snd).symm)
      (jointChannelMeasure_entropy_comp hS hT κ _ (hg1.prodMk measurable_snd)).symm]
  exact mutualInfo_le_of_markov (fun i ↦ (measurable_pi_apply i).comp measurable_fst)
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
    (jointChannelMeasure_isMarkovChainTarget hS hT κ)

private lemma zero_mem_synergisticDisclosure_set (hS : ∀ i, Measurable (S i)) (hT : Measurable T)
    (α : SynergyAntichain ι) :
    (0 : ℝ) ∈ { r : ℝ | ∃ (k : ℕ) (κ : (∀ i : ι, X i) → PMF (Fin (k + 1))),
      let μ := jointChannelMeasure S T P κ
      IsAlphaSynergistic (fun i p ↦ p.1 i) μ α.toAntichain (fun p ↦ p.2.2) ∧
      r = shannonEntropyRVReal (fun p ↦ p.2.2) μ + shannonEntropyRVReal (fun p ↦ p.2.1) μ -
          shannonEntropyRVReal (fun p ↦ (p.2.2, p.2.1)) μ } := by
  let κ₀ : (∀ i : ι, X i) → PMF (Fin 1) := fun _ ↦ PMF.pure 0
  have : IsProbabilityMeasure (jointChannelMeasure S T P κ₀) :=
    isProbabilityMeasure_jointChannelMeasure hS hT κ₀
  have hconst : (fun p : (∀ i : ι, X i) × Y × Fin 1 ↦ p.2.2) = fun _ ↦ (0 : Fin 1) :=
    funext fun _ ↦ Subsingleton.elim _ _
  have hpair : (fun p : (∀ i : ι, X i) × Y × Fin 1 ↦ (p.2.2, p.2.1)) =
      fun p ↦ ((0 : Fin 1), p.2.1) := funext fun _ ↦ Prod.ext (Subsingleton.elim _ _) rfl
  have hTm : Measurable (fun p : (∀ i : ι, X i) × Y × Fin 1 ↦ p.2.1) :=
    measurable_fst.comp measurable_snd
  refine ⟨0, κ₀, hconst ▸ const_isAlphaSynergistic (fun i ↦ (measurable_pi_apply i).comp
      measurable_fst) α.toAntichain (0 : Fin 1), ?_⟩
  rw [hconst, hpair, ← toReal_mutualInfoRV_eq_add_sub_joint measurable_const.aemeasurable
    hTm.aemeasurable, (mutualInfoRV_eq_zero_iff_indepFun measurable_const.aemeasurable
      hTm.aemeasurable).2 (indepFun_const_left (0 : Fin 1)), ENNReal.toReal_zero]

/-- Universality of `synergisticDisclosure`: any finite-alphabet `α`-synergistic random variable
`V' : Ω' → Z` on any probability space `(Ω', P')` coupled to `(S', T')` with the same joint law as
`(S, T)` and satisfying the Markov condition `V' - S' - T'` has `I(V' : T') ≤ I_SD(α : T)`. -/
theorem mutualInfo_le_synergisticDisclosure_of_coupling
    {Ω' Z : Type*} [MeasurableSpace Ω'] [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z]
    (hS : ∀ i, Measurable (S i)) (hT : Measurable T)
    {S' : ∀ i : ι, Ω' → X i} {T' : Ω' → Y} {V' : Ω' → Z} {P' : Measure Ω'}
    [IsProbabilityMeasure P']
    (hS' : ∀ i, Measurable (S' i)) (hT' : Measurable T') (hV' : Measurable V')
    (hlaw : P'.map (fun ω ↦ (fun i ↦ S' i ω, T' ω)) = P.map (fun ω ↦ (fun i ↦ S i ω, T ω)))
    {α : SynergyAntichain ι}
    (hSyn : IsAlphaSynergistic S' P' α.toAntichain V')
    (hM : IsMarkovChainTarget S' T' P' V') :
    shannonEntropyRVReal V' P' + shannonEntropyRVReal T' P' -
      shannonEntropyRVReal (fun ω ↦ (V' ω, T' ω)) P' ≤
    synergisticDisclosure S T P α := by
  obtain ⟨ω₀, _⟩ := MeasureTheory.nonempty_of_measure_ne_zero (by simp : P' Set.univ ≠ 0)
  have : Nonempty Z := ⟨V' ω₀⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := Z))
  let e : Z ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hk
  let em : Z ≃ᵐ Fin (k + 1) :=
    ⟨e, fun s _ ↦ (e ⁻¹' s).toFinite.measurableSet, Measurable.of_discrete⟩
  let S'full : Ω' → (∀ i : ι, X i) := fun ω i ↦ S' i ω
  have hS'full : Measurable S'full := Measurable.of_eval hS'
  have hEV' : Measurable (e ∘ V') := em.measurable.comp hV'
  let κ : (∀ i : ι, X i) → PMF (Fin (k + 1)) := fun s ↦
    @dite _ (P' (S'full ⁻¹' {s}) = 0) (Classical.propDecidable _) (fun _ ↦ PMF.pure 0)
      (fun hs ↦ PMF.ofFintype
        (fun v ↦ P' ((e ∘ V') ⁻¹' {v} ∩ S'full ⁻¹' {s}) / P' (S'full ⁻¹' {s})) (by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, ← measure_biUnion_finset
            (f := fun v : Fin (k + 1) ↦ (e ∘ V') ⁻¹' {v} ∩ S'full ⁻¹' {s})
            (fun _ _ _ _ hne ↦ Set.disjoint_left.2 fun _ ⟨h1, _⟩ ⟨h2, _⟩ ↦ hne (h1.symm.trans h2))
            (fun v _ ↦ ((measurableSet_singleton v).preimage hEV').inter
              ((measurableSet_singleton s).preimage hS'full)),
            show (⋃ v ∈ (Finset.univ : Finset (Fin (k + 1))), (e ∘ V') ⁻¹' {v} ∩ S'full ⁻¹' {s}) =
              S'full ⁻¹' {s} by ext; simp]
          exact ENNReal.mul_inv_cancel hs (measure_ne_top _ _)))
  let Φ : Ω' → (∀ i : ι, X i) × Y × Fin (k + 1) := fun ω ↦ (S'full ω, T' ω, e (V' ω))
  have hΦ : Measurable Φ := hS'full.prodMk (hT'.prodMk hEV')
  have hjoint : P'.map Φ = jointChannelMeasure S T P κ := by
    refine Measure.ext_of_singleton fun ⟨s, t, v⟩ ↦ ?_
    rw [Measure.map_apply hΦ (measurableSet_singleton _), jointChannelMeasure_singleton, ← hlaw,
      Measure.map_apply (hS'full.prodMk hT') (measurableSet_singleton _),
      show Φ ⁻¹' {(s, t, v)} = V' ⁻¹' {e.symm v} ∩ (T' ⁻¹' {t} ∩ S'full ⁻¹' {s}) by
        ext ω; simp only [Φ, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
          Prod.mk.injEq, ← e.eq_symm_apply]; tauto,
      show (fun ω ↦ (S'full ω, T' ω)) ⁻¹' {(s, t)} = T' ⁻¹' {t} ∩ S'full ⁻¹' {s} by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
          Prod.mk.injEq]; tauto]
    by_cases hs : P' (S'full ⁻¹' {s}) = 0
    · rw [measure_mono_null (Set.inter_subset_right.trans Set.inter_subset_right) hs,
        measure_mono_null Set.inter_subset_right hs, zero_mul]
    · have hκv : κ s v = P' (V' ⁻¹' {e.symm v} ∩ S'full ⁻¹' {s}) / P' (S'full ⁻¹' {s}) := by
        simp only [κ, hs, ↓reduceDIte, PMF.ofFintype_apply]; congr 2; ext; simp [← e.eq_symm_apply]
      let w : ∀ i : (Finset.univ : Finset ι), X i.1 := fun i ↦ s i.1
      have hw : sourceSubsetRV S' Finset.univ ⁻¹' {w} = S'full ⁻¹' {s} := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, sourceSubsetRV_apply]
        exact ⟨fun h i ↦ h ⟨i, Finset.mem_univ i⟩, fun h i ↦ h i.1⟩
      rw [isMarkovChainTarget_def, condMutualInfoRVReal_eq_zero_iff hV'.aemeasurable
        hT'.aemeasurable (measurable_sourceSubsetRV hS' Finset.univ).aemeasurable] at hM
      have hM_real := hM (e.symm v) t w
      rw [hw, Measure.real, Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_mul,
        ← ENNReal.toReal_mul] at hM_real
      have hM_enn := (ENNReal.toReal_eq_toReal_iff'
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 hM_real
      rw [hκv, div_eq_mul_inv, ← mul_assoc, mul_comm (P' (T' ⁻¹' {t} ∩ S'full ⁻¹' {s})), ← hM_enn,
        mul_assoc, ENNReal.mul_inv_cancel hs (measure_ne_top _ _), mul_one]
  have hSm : ∀ i : ι, Measurable (fun p : (∀ j : ι, X j) × Y × Fin (k + 1) ↦ p.1 i) :=
    fun i ↦ (measurable_pi_apply i).comp measurable_fst
  have hVm : Measurable (fun p : (∀ i : ι, X i) × Y × Fin (k + 1) ↦ p.2.2) :=
    measurable_snd.comp measurable_snd
  have hTm : Measurable (fun p : (∀ i : ι, X i) × Y × Fin (k + 1) ↦ p.2.1) :=
    measurable_fst.comp measurable_snd
  have hV : shannonEntropyRVReal (fun p ↦ p.2.2) (jointChannelMeasure S T P κ) =
      shannonEntropyRVReal V' P' := by
    rw [← hjoint, shannonEntropyRVReal_map_comp hΦ hVm,
      show (fun p : (∀ i : ι, X i) × Y × Fin (k + 1) ↦ p.2.2) ∘ Φ = em ∘ V' from rfl]
    exact shannonEntropyRVReal_comp_equiv em hV'.aemeasurable
  have hT_ent : shannonEntropyRVReal (fun p ↦ p.2.1) (jointChannelMeasure S T P κ) =
      shannonEntropyRVReal T' P' := by rw [← hjoint, shannonEntropyRVReal_map_comp hΦ hTm]; rfl
  have hVT : shannonEntropyRVReal (fun p ↦ (p.2.2, p.2.1)) (jointChannelMeasure S T P κ) =
      shannonEntropyRVReal (fun ω ↦ (V' ω, T' ω)) P' := by
    rw [← hjoint, shannonEntropyRVReal_map_comp hΦ (hVm.prodMk hTm),
      show (fun p : (∀ i : ι, X i) × Y × Fin (k + 1) ↦ (p.2.2, p.2.1)) ∘ Φ =
        (em.prodCongr (MeasurableEquiv.refl Y)) ∘ (fun ω ↦ (V' ω, T' ω)) from rfl]
    exact shannonEntropyRVReal_comp_equiv (em.prodCongr (MeasurableEquiv.refl Y))
      (hV'.prodMk hT').aemeasurable
  have hSyn_κ : IsAlphaSynergistic (fun i p ↦ p.1 i) (jointChannelMeasure S T P κ)
      α.toAntichain (fun p ↦ p.2.2) := fun a ha ↦ by
    have hSa : shannonEntropyRVReal (sourceSubsetRV (fun i p ↦ p.1 i) a)
        (jointChannelMeasure S T P κ) = shannonEntropyRVReal (sourceSubsetRV S' a) P' := by
      rw [← hjoint, shannonEntropyRVReal_map_comp hΦ (measurable_sourceSubsetRV hSm a)]; rfl
    have hVSa : shannonEntropyRVReal (fun p ↦ (p.2.2, sourceSubsetRV (fun i p ↦ p.1 i) a p))
        (jointChannelMeasure S T P κ) =
        shannonEntropyRVReal (fun ω ↦ (V' ω, sourceSubsetRV S' a ω)) P' := by
      let ea := em.prodCongr (MeasurableEquiv.refl (∀ i : a, X i.1))
      rw [← hjoint, shannonEntropyRVReal_map_comp hΦ (hVm.prodMk (measurable_sourceSubsetRV hSm a)),
        show (fun p : (∀ j : ι, X j) × Y × Fin (k + 1) ↦
            (p.2.2, sourceSubsetRV (fun i p ↦ p.1 i) a p)) ∘ Φ =
          ea ∘ (fun ω ↦ (V' ω, sourceSubsetRV S' a ω)) from rfl]
      exact shannonEntropyRVReal_comp_equiv ea
        (hV'.prodMk (measurable_sourceSubsetRV hS' a)).aemeasurable
    rw [hV, hSa, hVSa]; exact hSyn a ha
  rw [synergisticDisclosure_def]
  exact le_csSup ⟨subsetMutualInfoRVReal S T P Finset.univ, fun r ⟨_, κ', _, hr⟩ ↦
      hr ▸ jointChannelMeasure_mi_le_univ hS hT κ'⟩ ⟨k, κ, hSyn_κ, by rw [hV, hT_ent, hVT]⟩

/-- Nonnegativity of `synergisticDisclosure` on arbitrary probability spaces. -/
theorem synergisticDisclosure_nonneg (hS : ∀ i, Measurable (S i)) (hT : Measurable T)
    (α : SynergyAntichain ι) : 0 ≤ synergisticDisclosure S T P α := by
  rw [synergisticDisclosure_def]
  exact le_csSup ⟨subsetMutualInfoRVReal S T P Finset.univ, fun r ⟨_, κ, _, hr⟩ ↦
      hr ▸ jointChannelMeasure_mi_le_univ hS hT κ⟩ (zero_mem_synergisticDisclosure_set hS hT α)

/-- Upper bound `I_SD(α : T) ≤ B` from a pointwise bound `I(V : T) ≤ B` over Markov channels. -/
theorem synergisticDisclosure_le_of_bound (hS : ∀ i, Measurable (S i)) (hT : Measurable T)
    {α : SynergyAntichain ι} {B : ℝ}
    (hB : ∀ (k : ℕ) (κ : (∀ i : ι, X i) → PMF (Fin (k + 1))),
      let μ := jointChannelMeasure S T P κ
      IsAlphaSynergistic (fun i p ↦ p.1 i) μ α.toAntichain (fun p ↦ p.2.2) →
      shannonEntropyRVReal (fun p ↦ p.2.2) μ + shannonEntropyRVReal (fun p ↦ p.2.1) μ -
        shannonEntropyRVReal (fun p ↦ (p.2.2, p.2.1)) μ ≤ B) :
    synergisticDisclosure S T P α ≤ B := by
  rw [synergisticDisclosure_def]
  exact csSup_le ⟨0, zero_mem_synergisticDisclosure_set hS hT α⟩
    fun r ⟨k, κ, hSyn, hr⟩ ↦ hr ▸ hB k κ hSyn

/-- Data processing upper bound `I_SD(α : T) ≤ I([n] : T)`. -/
theorem synergisticDisclosure_le_univ (hS : ∀ i, Measurable (S i)) (hT : Measurable T)
    (α : SynergyAntichain ι) :
    synergisticDisclosure S T P α ≤ subsetMutualInfoRVReal S T P Finset.univ :=
  synergisticDisclosure_le_of_bound hS hT fun _ κ _ ↦ jointChannelMeasure_mi_le_univ hS hT κ

/-- Consistency of `modifiedSynergisticDisclosure`: the Möbius-inverted atom weights
`atomsOfWeakSynergy (modifiedSynergisticDisclosure S T P)` satisfy `I(a : T) = ∑_{f(a)=1} atom(f)`
for every `a : Finset ι`. -/
theorem modifiedSynergisticDisclosure_consistent [Nonempty ι]
    (hS : ∀ i, Measurable (S i)) (hT : Measurable T) :
    IsConsistentAtoms (subsetMutualInfoRVReal S T P)
      (atomsOfWeakSynergy (modifiedSynergisticDisclosure S T P)) := by
  let atom := atomsOfWeakSynergy (modifiedSynergisticDisclosure S T P)
  refine (weakSynergy_self_iff_consistent
    (subsetMutualInfoRVReal_add_complCondMutualInfoRVReal hS hT)
    (subsetMutualInfoRVReal_empty hT)).2 fun a ↦ ?_
  by_cases ha : a = Finset.univ
  · subst ha
    have hws0 : weakSynergyOfSet atom {Finset.univ} = 0 := by
      rw [weakSynergyOfSet_def]; refine Finset.sum_eq_zero fun f hf ↦ ?_
      simp only [mem_filter, mem_univ, true_and, mem_singleton, forall_eq,
        ParthoodDist.map_univ] at hf; cases hf
    have hcmi0 : complCondMutualInfoRVReal S T P Finset.univ = 0 := by
      rw [complCondMutualInfoRVReal_def, condMutualInfoRVReal_eq_zero_iff
        (measurable_sourceSubsetRV hS (Finset.univ : Finset ι)ᶜ).aemeasurable hT.aemeasurable
        (measurable_sourceSubsetRV hS Finset.univ).aemeasurable]; intro u _ _
      have : Subsingleton (∀ i : ((Finset.univ : Finset ι)ᶜ : Finset ι), X i.1) :=
        ⟨fun _ _ ↦ funext fun i ↦ False.elim (by simpa using i.2)⟩
      simp [show (sourceSubsetRV S (Finset.univ : Finset ι)ᶜ ⁻¹' {u}) = Set.univ by
        ext ω; simp [Subsingleton.elim (sourceSubsetRV S (Finset.univ : Finset ι)ᶜ ω) u],
        mul_comm]
    rw [hws0, hcmi0]
  · let αa : SynergyAntichain ι := ⟨Order.Antichain.singleton a,
      Order.Antichain.singleton_ne_bot a, fun h ↦ ha (Order.Antichain.singleton_injective h)⟩
    have hws_eq : weakSynergyOfSet atom {a} = weakSynergyOfAntichain atom αa := by
      classical
      rw [weakSynergyOfAntichain_eq_sum_mem, weakSynergyOfSet_def]; congr 1; ext f; simp [αa]
    rw [hws_eq, weakSynergyOfAntichain_atomsOfWeakSynergy,
      modifiedSynergisticDisclosure_singleton S T P αa rfl]
end SynergisticDisclosureProps
end SynergisticDisclosureDefs

/-! #### Two-Bit AND-Gate Exact Value and Counterexample to Consistency of Unmodified `I_SD` -/

/-- Uniform probability measure on `Bool × Bool` for the 2-bit AND gate. -/
noncomputable def andGateMeasure : Measure (Bool × Bool) :=
  (PMF.uniformFintype (Bool × Bool)).toMeasure
private instance instIsProbabilityMeasureAndGate : IsProbabilityMeasure andGateMeasure :=
  PMF.toMeasure.isProbabilityMeasure _
/-- The two binary inputs `S₀(x, y) = x` and `S₁(x, y) = y` of the 2-bit AND gate. -/
def andGateSources : ∀ _ : Fin 2, Bool × Bool → Bool | 0 => Prod.fst | 1 => Prod.snd
/-- The binary AND target `T(x, y) = x && y`. -/
def andGateTarget : Bool × Bool → Bool := fun ω ↦ ω.1 && ω.2

private lemma andGateMeasure_eq_prod :
    andGateMeasure =
      (PMF.uniformFintype Bool).toMeasure.prod (PMF.uniformFintype Bool).toMeasure := by
  refine Measure.ext_of_singleton fun ⟨x, y⟩ ↦ ?_
  rw [andGateMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply,
    PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_bool,
    show (2 * 2 : ℕ) = 4 by norm_num, Nat.cast_ofNat,
    show (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ by
      rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num]; norm_num

private lemma andGate_map_real_eq {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    (f : Bool × Bool → β) (b : β) [DecidablePred fun ω ↦ f ω = b] :
    (andGateMeasure.map f).real {b} =
      (((Finset.univ : Finset (Bool × Bool)).filter fun ω ↦ f ω = b).card : ℝ) / 4 := by
  rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton b),
    show (f ⁻¹' ({b} : Set β)) = ((Finset.univ.filter fun ω ↦ f ω = b :
      Finset (Bool × Bool)) : Set (Bool × Bool)) by ext; simp,
    ← sum_measure_singleton, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  have hsing : ∀ ω : Bool × Bool, (andGateMeasure {ω}).toReal = (4 : ℝ)⁻¹ := fun _ ↦ by
    rw [andGateMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_bool]; norm_num
  simp_rw [hsing, Finset.sum_const, nsmul_eq_mul]; ring

private lemma andGate_entropy_bool (f : Bool × Bool → Bool) :
    shannonEntropyRVReal f andGateMeasure =
      Real.negMulLog (((Finset.univ.filter fun ω : Bool × Bool ↦ f ω = false).card : ℝ) / 4) +
      Real.negMulLog (((Finset.univ.filter fun ω : Bool × Bool ↦ f ω = true).card : ℝ) / 4) := by
  rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_bool,
    andGate_map_real_eq, andGate_map_real_eq, add_comm]

private lemma two_mul_log_two_le_binEntropy {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 2⁻¹) :
    2 * p * Real.log 2 ≤ Real.binEntropy p := by
  have hconv := Real.strictConcave_binEntropy.concaveOn.2 (x := (0 : ℝ)) (y := (2⁻¹ : ℝ))
    ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩
    (show 0 ≤ 1 - 2 * p by linarith) (show 0 ≤ 2 * p by linarith) (by ring)
  simp only [smul_eq_mul] at hconv
  rw [show (1 - 2 * p) * (0 : ℝ) + (2 * p) * (2⁻¹ : ℝ) = p by ring, Real.binEntropy_zero,
    Real.binEntropy_two_inv, mul_zero, zero_add] at hconv; linarith

private lemma mul_log_div_self_mul {q x : ℝ} (hq : q ≠ 0) :
    (q * x) * Real.log (q / (q * x)) = q * Real.negMulLog x := by
  by_cases hx : x = 0; · simp [hx]
  · rw [div_mul_eq_div_div, div_self hq, one_div, Real.log_inv, Real.negMulLog]; ring

private lemma andGate_entropy_target : shannonEntropyRVReal andGateTarget andGateMeasure =
    2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 := by
  rw [andGate_entropy_bool,
    show (Finset.univ.filter fun ω : Bool × Bool ↦ andGateTarget ω = false).card = 3 by decide,
    show (Finset.univ.filter fun ω : Bool × Bool ↦ andGateTarget ω = true).card = 1 by decide,
    Real.negMulLog, Real.negMulLog]; norm_num
  rw [show Real.log ((3 : ℝ) / 4) = Real.log 3 - 2 * Real.log 2 by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow]; ring,
    show Real.log ((1 : ℝ) / 4) = -(2 * Real.log 2) by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring]; ring

private lemma andGate_mi_fst :
    shannonEntropyRVReal Prod.fst andGateMeasure +
      shannonEntropyRVReal andGateTarget andGateMeasure -
      shannonEntropyRVReal (fun ω ↦ (ω.1, andGateTarget ω)) andGateMeasure =
        (3 / 2 : ℝ) * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 := by
  rw [shannonEntropyRVReal_prod_eq_right measurable_fst.aemeasurable
    Measurable.of_discrete.aemeasurable]
  have hH0 : shannonEntropyRVReal Prod.fst andGateMeasure = Real.log 2 := by
    rw [andGate_entropy_bool,
      show (Finset.univ.filter fun ω : Bool × Bool ↦ ω.1 = false).card = 2 by decide,
      show (Finset.univ.filter fun ω : Bool × Bool ↦ ω.1 = true).card = 2 by decide]
    norm_num [Real.negMulLog]; rw [one_div, Real.log_inv]; ring
  have hcond : condEntropyRVReal Prod.fst andGateTarget andGateMeasure =
      (3 / 4 : ℝ) * Real.log 3 - (1 / 2 : ℝ) * Real.log 2 := by
    rw [condEntropyRVReal_def, condEntropyReal_def,
      Measure.snd_map_prodMk₀ measurable_fst.aemeasurable Measurable.of_discrete.aemeasurable]
    simp_rw [Fintype.sum_bool, andGate_map_real_eq]
    let U : Finset (Bool × Bool) := Finset.univ
    rw [show (U.filter fun ω ↦ andGateTarget ω = false).card = 3 by decide,
      show (U.filter fun ω ↦ andGateTarget ω = true).card = 1 by decide,
      show (U.filter fun ω ↦ (ω.1, andGateTarget ω) = (false, false)).card = 2 by decide,
      show (U.filter fun ω ↦ (ω.1, andGateTarget ω) = (true, false)).card = 1 by decide,
      show (U.filter fun ω ↦ (ω.1, andGateTarget ω) = (false, true)).card = 0 by decide,
      show (U.filter fun ω ↦ (ω.1, andGateTarget ω) = (true, true)).card = 1 by decide]
    norm_num [Real.log_div]; ring
  rw [hH0, hcond]; ring

private lemma andGate_complCondMutualInfo_zero :
    complCondMutualInfoRVReal andGateSources andGateTarget andGateMeasure ({0} : Finset (Fin 2)) =
      (1 / 2 : ℝ) * Real.log 2 := by
  let a : Finset (Fin 2) := {0}
  have hS : ∀ i : Fin 2, Measurable (andGateSources i) := fun _ ↦ Measurable.of_discrete
  have hT : Measurable andGateTarget := Measurable.of_discrete
  have hchain := subsetMutualInfoRVReal_add_complCondMutualInfoRVReal (P := andGateMeasure) hS hT a
  have huniv : subsetMutualInfoRVReal andGateSources andGateTarget andGateMeasure Finset.univ =
      2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 := by
    let g : (∀ i : (Finset.univ : Finset (Fin 2)), Bool) → Bool :=
      fun f ↦ f ⟨0, Finset.mem_univ 0⟩ && f ⟨1, Finset.mem_univ 1⟩
    have hc0 : condEntropyRVReal andGateTarget (sourceSubsetRV andGateSources Finset.univ)
        andGateMeasure = 0 :=
      (funext fun ⟨_, _⟩ ↦ rfl : andGateTarget = g ∘ sourceSubsetRV andGateSources Finset.univ) ▸
        condEntropyRVReal_comp_self (g := g) Measurable.of_discrete
          (measurable_sourceSubsetRV hS Finset.univ).aemeasurable
    rw [subsetMutualInfoRVReal_def, shannonEntropyRVReal_prod_comm _ _ _
        (measurable_sourceSubsetRV hS Finset.univ).aemeasurable hT.aemeasurable,
      shannonEntropyRVReal_prod_eq_right hT.aemeasurable
        (measurable_sourceSubsetRV hS Finset.univ).aemeasurable, hc0, add_zero,
      andGate_entropy_target]; ring
  have hzero : subsetMutualInfoRVReal andGateSources andGateTarget andGateMeasure a =
      (3 / 2 : ℝ) * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 := by
    let e0 : Bool ≃ᵐ (∀ i : a, Bool) :=
      ⟨⟨fun b _ ↦ b, fun f ↦ f ⟨0, mem_singleton_self 0⟩, fun _ ↦ rfl,
        fun _ ↦ by ext ⟨i, hi⟩; rw [mem_singleton] at hi; subst hi; rfl⟩,
        Measurable.of_discrete, Measurable.of_discrete⟩
    have hcomp0 : e0 ∘ Prod.fst = sourceSubsetRV andGateSources a := by
      ext ⟨_, _⟩ ⟨i, hi⟩; rw [Finset.mem_singleton] at hi; subst hi; rfl
    rw [subsetMutualInfoRVReal_def, ← hcomp0,
      shannonEntropyRVReal_comp_equiv e0 measurable_fst.aemeasurable,
      show (fun ω ↦ ((e0 ∘ Prod.fst) ω, andGateTarget ω)) =
        (e0.prodCongr (MeasurableEquiv.refl Bool)) ∘ (fun ω ↦ (ω.1, andGateTarget ω)) from rfl,
      shannonEntropyRVReal_comp_equiv (e0.prodCongr (MeasurableEquiv.refl Bool))
        (measurable_fst.prodMk hT).aemeasurable]; exact andGate_mi_fst
  rw [hzero, huniv] at hchain; linarith

private lemma andGate_synergistic_bound (k : ℕ) (κ : (Fin 2 → Bool) → PMF (Fin (k + 1)))
    (hSyn : IsAlphaSynergistic (fun i p ↦ p.1 i)
      (jointChannelMeasure andGateSources andGateTarget andGateMeasure κ)
      (Order.Antichain.singleton ({0} : Finset (Fin 2))) (fun p ↦ p.2.2)) :
    let μ := jointChannelMeasure andGateSources andGateTarget andGateMeasure κ
    shannonEntropyRVReal (fun p ↦ p.2.2) μ + shannonEntropyRVReal (fun p ↦ p.2.1) μ -
      shannonEntropyRVReal (fun p ↦ (p.2.2, p.2.1)) μ ≤
        (3 / 2 : ℝ) * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 := by
  intro μ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_jointChannelMeasure
    (fun _ ↦ Measurable.of_discrete) Measurable.of_discrete κ
  let Tμ : (Fin 2 → Bool) × Bool × Fin (k + 1) → Bool := fun p ↦ p.2.1
  let Vμ : (Fin 2 → Bool) × Bool × Fin (k + 1) → Fin (k + 1) := fun p ↦ p.2.2
  let S0μ : (Fin 2 → Bool) × Bool × Fin (k + 1) → Bool := fun p ↦ p.1 0
  have hVae : AEMeasurable Vμ μ := Measurable.of_discrete.aemeasurable
  have hTae : AEMeasurable Tμ μ := Measurable.of_discrete.aemeasurable
  have hS0ae : AEMeasurable (sourceSubsetRV (fun i (p : (Fin 2 → Bool) × Bool × Fin (k + 1)) ↦
      p.1 i) ({0} : Finset (Fin 2))) μ := Measurable.of_discrete.aemeasurable
  have hTmap : μ.map Tμ = andGateMeasure.map andGateTarget := by
    rw [show Tμ = Prod.snd ∘ (fun p : (Fin 2 → Bool) × Bool × Fin (k + 1) ↦ (p.1, p.2.1)) from rfl,
      ← Measure.map_map measurable_snd Measurable.of_discrete, jointChannelMeasure_map_fst_snd,
      Measure.map_map measurable_snd Measurable.of_discrete]; rfl
  have hS0map : μ.map S0μ = andGateMeasure.map Prod.fst := by
    rw [show S0μ = (fun q : (Fin 2 → Bool) × Bool ↦ q.1 0) ∘
        (fun p : (Fin 2 → Bool) × Bool × Fin (k + 1) ↦ (p.1, p.2.1)) from rfl,
      ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      jointChannelMeasure_map_fst_snd,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
  have hindep : IndepFun Vμ S0μ μ := by
    have htoReal := toReal_mutualInfoRV_eq_add_sub_joint hVae hS0ae
    rw [hSyn ({0} : Finset (Fin 2)) ((Order.Antichain.mem_singleton_iff).2 rfl),
      ENNReal.toReal_eq_zero_iff] at htoReal
    exact ((mutualInfoRV_eq_zero_iff_indepFun hVae hS0ae).1
      (htoReal.resolve_right (mutualInfoRV_ne_top_of_fintype _ _ _))).comp measurable_id
      (Measurable.of_discrete :
        Measurable fun f : (∀ i : ({0} : Finset (Fin 2)), Bool) ↦ f ⟨0, by simp⟩)
  have hfst_true : μ.real (S0μ ⁻¹' {true}) = (2 : ℝ)⁻¹ := by
    rw [show μ.real (S0μ ⁻¹' {true}) = (μ.map S0μ).real {true} by
        rw [Measure.real, Measure.real, Measure.map_apply Measurable.of_discrete
          (measurableSet_singleton _)], hS0map, andGate_map_real_eq,
      show (Finset.univ.filter fun ω : Bool × Bool ↦ ω.1 = true).card = 2 by decide]; norm_num
  have hT_false_S0_zero : μ (Tμ ⁻¹' {true} ∩ S0μ ⁻¹' {false}) = 0 := by
    let B : Set ((Fin 2 → Bool) × Bool) := {q | q.2 = true ∧ q.1 0 = false}
    rw [show Tμ ⁻¹' {true} ∩ S0μ ⁻¹' {false} = (fun p ↦ (p.1, p.2.1)) ⁻¹' B by
          ext; simp [Tμ, S0μ, B],
      ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      jointChannelMeasure_map_fst_snd,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      show ((fun ω : Bool × Bool ↦ (fun i ↦ andGateSources i ω, andGateTarget ω)) ⁻¹' B) = ∅ by
        ext ⟨x, y⟩; cases x <;> cases y <;> simp [B, andGateSources, andGateTarget], measure_empty]
  let q : Fin (k + 1) → ℝ := fun z ↦ μ.real (Vμ ⁻¹' {z})
  let p : Fin (k + 1) → ℝ := fun z ↦
    if q z = 0 then 0 else μ.real (Tμ ⁻¹' {true} ∩ Vμ ⁻¹' {z}) / q z
  have hq0 : ∀ z, 0 ≤ q z := fun _ ↦ measureReal_nonneg
  have hp0 : ∀ z, 0 ≤ p z := fun z ↦ by
    dsimp only [p]; split_ifs <;> [exact le_rfl; exact div_nonneg measureReal_nonneg (hq0 z)]
  have hp1 : ∀ z, p z ≤ (2 : ℝ)⁻¹ := fun z ↦ by
    dsimp only [p]; split_ifs with hqz; · norm_num
    · rw [div_le_iff₀ (lt_of_le_of_ne (hq0 z) (Ne.symm hqz))]
      have hi := congrArg ENNReal.toReal (indepFun_iff_measure_inter_preimage_eq_mul.1 hindep
        {z} {true} (measurableSet_singleton z) (measurableSet_singleton true))
      rw [ENNReal.toReal_mul] at hi
      have hmul : μ.real (Vμ ⁻¹' {z} ∩ S0μ ⁻¹' {true}) = q z * (2 : ℝ)⁻¹ := by
        rw [Measure.real, hi]; exact congrArg (q z * ·) hfst_true
      have hle_m : μ (Tμ ⁻¹' {true} ∩ Vμ ⁻¹' {z}) ≤ μ (Vμ ⁻¹' {z} ∩ S0μ ⁻¹' {true}) :=
        calc μ (Tμ ⁻¹' {true} ∩ Vμ ⁻¹' {z})
            ≤ μ ((Vμ ⁻¹' {z} ∩ S0μ ⁻¹' {true}) ∪ (Tμ ⁻¹' {true} ∩ S0μ ⁻¹' {false})) :=
              measure_mono fun ⟨s, _, _⟩ ⟨ht, hv⟩ ↦ by
                cases hs0 : s 0; · exact Or.inr ⟨ht, hs0⟩
                · exact Or.inl ⟨hv, hs0⟩
          _ ≤ μ (Vμ ⁻¹' {z} ∩ S0μ ⁻¹' {true}) + μ (Tμ ⁻¹' {true} ∩ S0μ ⁻¹' {false}) :=
              measure_union_le _ _
          _ = μ (Vμ ⁻¹' {z} ∩ S0μ ⁻¹' {true}) := by rw [hT_false_S0_zero, add_zero]
      have hle_r : μ.real (Tμ ⁻¹' {true} ∩ Vμ ⁻¹' {z}) ≤ μ.real (Vμ ⁻¹' {z} ∩ S0μ ⁻¹' {true}) :=
        ENNReal.toReal_mono (measure_ne_top μ _) hle_m
      linarith
  have hqp1 : ∀ z, q z * p z = μ.real (Tμ ⁻¹' {true} ∩ Vμ ⁻¹' {z}) := fun z ↦ by
    dsimp only [p]; split_ifs with hqz
    · rw [hqz, zero_mul]; exact (le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq
        hqz) measureReal_nonneg).symm
    · exact mul_div_cancel₀ _ hqz
  have hqp0 : ∀ z, q z * (1 - p z) = μ.real (Tμ ⁻¹' {false} ∩ Vμ ⁻¹' {z}) := fun z ↦ by
    have hdisj : Disjoint (Tμ ⁻¹' {false} ∩ Vμ ⁻¹' {z}) (Tμ ⁻¹' {true} ∩ Vμ ⁻¹' {z}) :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ by
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
        rw [h1.1] at h2; cases h2.1
    have hpart : μ.real (Tμ ⁻¹' {false} ∩ Vμ ⁻¹' {z}) + μ.real (Tμ ⁻¹' {true} ∩ Vμ ⁻¹' {z}) =
        q z := by
      rw [Measure.real, Measure.real,
        ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ← measure_union hdisj MeasurableSet.of_discrete, show (Tμ ⁻¹' {false} ∩ Vμ ⁻¹' {z}) ∪
          (Tμ ⁻¹' {true} ∩ Vμ ⁻¹' {z}) = Vμ ⁻¹' {z} by ext ω; cases hTω : Tμ ω <;> simp [hTω]]; rfl
    linarith [hqp1 z]
  have hsum_qp : ∑ z : Fin (k + 1), q z * p z = (4 : ℝ)⁻¹ := by
    simp_rw [hqp1, Measure.real]
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _),
      ← measure_biUnion_finset (f := fun v : Fin (k + 1) ↦ Tμ ⁻¹' {true} ∩ Vμ ⁻¹' {v})
        (fun _ _ _ _ hne ↦ Set.disjoint_left.2 fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2))
        (fun _ _ ↦ MeasurableSet.of_discrete),
      show (⋃ v ∈ (Finset.univ : Finset (Fin (k + 1))), Tμ ⁻¹' {true} ∩ Vμ ⁻¹' {v}) =
        Tμ ⁻¹' {true} by ext; simp [Tμ, Vμ],
      show (μ (Tμ ⁻¹' {true})).toReal = (andGateMeasure.map andGateTarget).real {true} by
        rw [← hTmap, Measure.real, Measure.map_apply Measurable.of_discrete
          (measurableSet_singleton _)], andGate_map_real_eq,
      show (Finset.univ.filter fun ω : Bool × Bool ↦ andGateTarget ω = true).card = 1 by decide]
    norm_num
  have hcond_eq : condEntropyRVReal Tμ Vμ μ = ∑ z : Fin (k + 1), q z * Real.binEntropy (p z) := by
    rw [condEntropyRVReal_def, condEntropyReal_def]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hsnd : (μ.map fun ω ↦ (Tμ ω, Vμ ω)).snd.real {z} = q z := by
      rw [Measure.snd_map_prodMk₀ hTae hVae, Measure.real,
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton z)]; rfl
    have hjoint : ∀ t : Bool, (μ.map fun ω ↦ (Tμ ω, Vμ ω)).real {(t, z)} =
        μ.real (Tμ ⁻¹' {t} ∩ Vμ ⁻¹' {z}) := fun t ↦ by
      rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton (t, z)),
        show ((fun ω ↦ (Tμ ω, Vμ ω)) ⁻¹' {(t, z)}) = Tμ ⁻¹' {t} ∩ Vμ ⁻¹' {z} by ext; simp]; rfl
    simp_rw [hsnd, hjoint, Fintype.sum_bool, ← hqp0 z, ← hqp1 z]
    by_cases hqz : q z = 0; · simp [hqz]
    · rw [mul_log_div_self_mul hqz, mul_log_div_self_mul hqz, ← mul_add,
        ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hsum_le : 2 * Real.log 2 * ∑ z : Fin (k + 1), q z * p z ≤
      ∑ z : Fin (k + 1), q z * Real.binEntropy (p z) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun z _ ↦ (by ring : 2 * Real.log 2 *
      (q z * p z) = q z * (2 * p z * Real.log 2)) ▸ mul_le_mul_of_nonneg_left
      (two_mul_log_two_le_binEntropy (hp0 z) (hp1 z)) (hq0 z)
  have hcomm : shannonEntropyRVReal Vμ μ + shannonEntropyRVReal Tμ μ -
      shannonEntropyRVReal (fun ω ↦ (Vμ ω, Tμ ω)) μ = (mutualInfoRV Tμ Vμ μ).toReal := by
    rw [toReal_mutualInfoRV_eq_add_sub_joint hTae hVae,
      shannonEntropyRVReal_prod_comm Vμ Tμ μ hVae hTae]; ring
  have hHTμ : shannonEntropyRVReal Tμ μ = 2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 := by
    rw [shannonEntropyRVReal_def, hTmap, ← shannonEntropyRVReal_def]; exact andGate_entropy_target
  rw [hcomm, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hTae hVae, hHTμ, hcond_eq]
  rw [hsum_qp] at hsum_le; linarith

/-- Exact value of unmodified synergistic disclosure `I_SD({{0}} : T)` on the 2-bit AND gate:
the supremum over all stochastic Markov channels is attained by `V = S₁` and equals
`(3 / 2) * log 2 - (3 / 4) * log 3`. -/
theorem synergisticDisclosure_andGate_eq :
    let α₀ : SynergyAntichain (Fin 2) := ⟨Order.Antichain.singleton ({0} : Finset (Fin 2)),
      Order.Antichain.singleton_ne_bot ({0} : Finset (Fin 2)),
      by intro h; have hinj := Order.Antichain.singleton_injective h; revert hinj; decide⟩
    synergisticDisclosure andGateSources andGateTarget andGateMeasure α₀ =
      (3 / 2 : ℝ) * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 := by
  intro α₀
  have hS : ∀ i : Fin 2, Measurable (andGateSources i) := fun _ ↦ Measurable.of_discrete
  have hT : Measurable andGateTarget := Measurable.of_discrete
  refine le_antisymm (synergisticDisclosure_le_of_bound hS hT fun k κ hSyn ↦
    andGate_synergistic_bound k κ hSyn) ?_
  have hswap : andGateMeasure.map Prod.swap = andGateMeasure := by
    rw [andGateMeasure_eq_prod, Measure.prod_swap]
  have hval : shannonEntropyRVReal Prod.snd andGateMeasure +
      shannonEntropyRVReal andGateTarget andGateMeasure -
      shannonEntropyRVReal (fun ω : Bool × Bool ↦ (ω.2, andGateTarget ω)) andGateMeasure =
        (3 / 2 : ℝ) * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 := by
    have h1 : shannonEntropyRVReal Prod.snd andGateMeasure =
        shannonEntropyRVReal Prod.fst andGateMeasure := by
      conv_rhs => rw [← hswap]
      rw [shannonEntropyRVReal_map_comp measurable_swap measurable_fst]; rfl
    have h2 : shannonEntropyRVReal (fun ω : Bool × Bool ↦ (ω.2, andGateTarget ω)) andGateMeasure =
        shannonEntropyRVReal (fun ω : Bool × Bool ↦ (ω.1, andGateTarget ω)) andGateMeasure := by
      conv_rhs => rw [← hswap]
      rw [shannonEntropyRVReal_map_comp measurable_swap (measurable_fst.prodMk hT)]
      congr 1; ext ⟨x, y⟩ <;> simp [andGateTarget, Bool.and_comm]
    rw [h1, h2]; exact andGate_mi_fst
  have hSyn_snd : IsAlphaSynergistic andGateSources andGateMeasure α₀.toAntichain Prod.snd := by
    intro a ha; have ha0 : a = {0} := (Order.Antichain.mem_singleton_iff).1 ha; subst ha0
    have hind_bool : IndepFun (Prod.snd : Bool × Bool → Bool) Prod.fst andGateMeasure := by
      rw [andGateMeasure_eq_prod, indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
      rw [show Prod.snd ⁻¹' s ∩ Prod.fst ⁻¹' t = t ×ˢ s by ext ⟨_, _⟩; simp [and_comm],
        show Prod.snd ⁻¹' s = Set.univ ×ˢ s by ext ⟨_, _⟩; simp,
        show Prod.fst ⁻¹' t = t ×ˢ Set.univ by ext ⟨_, _⟩; simp, Measure.prod_prod,
        Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul, mul_one, mul_comm]
    have hcomp : sourceSubsetRV andGateSources ({0} : Finset (Fin 2)) =
        (fun (b : Bool) (_ : ({0} : Finset (Fin 2))) ↦ b) ∘ Prod.fst := by
      ext ⟨_, _⟩ ⟨i, hi⟩; rw [Finset.mem_singleton] at hi; subst hi; rfl
    rw [← toReal_mutualInfoRV_eq_add_sub_joint measurable_snd.aemeasurable
      (measurable_sourceSubsetRV hS _).aemeasurable,
      (mutualInfoRV_eq_zero_iff_indepFun measurable_snd.aemeasurable
        (measurable_sourceSubsetRV hS _).aemeasurable).2
        (hcomp ▸ hind_bool.comp measurable_id Measurable.of_discrete), ENNReal.toReal_zero]
  have hM_snd : IsMarkovChainTarget andGateSources andGateTarget andGateMeasure Prod.snd := by
    rw [isMarkovChainTarget_def, condMutualInfoRVReal_eq_cond_sub measurable_snd.aemeasurable
      hT.aemeasurable (measurable_sourceSubsetRV hS Finset.univ).aemeasurable]
    let g : (∀ i : (Finset.univ : Finset (Fin 2)), Bool) → Bool := fun f ↦ f ⟨1, Finset.mem_univ 1⟩
    have hc1 : condEntropyRVReal Prod.snd (sourceSubsetRV andGateSources Finset.univ)
        andGateMeasure = 0 :=
      (funext fun ⟨_, _⟩ ↦ rfl : (Prod.snd : Bool × Bool → Bool) =
        g ∘ sourceSubsetRV andGateSources Finset.univ) ▸
        condEntropyRVReal_comp_self (g := g) Measurable.of_discrete
          (measurable_sourceSubsetRV hS Finset.univ).aemeasurable
    have hc2 : condEntropyRVReal Prod.snd
        (fun ω ↦ (andGateTarget ω, sourceSubsetRV andGateSources Finset.univ ω))
        andGateMeasure = 0 := le_antisymm
      ((condEntropyRVReal_prod_right_le measurable_snd.aemeasurable hT.aemeasurable
        (measurable_sourceSubsetRV hS Finset.univ).aemeasurable).trans_eq hc1)
      (condEntropyRVReal_nonneg _ _ _)
    rw [hc1, hc2, sub_self]
  rw [← hval]
  exact mutualInfo_le_synergisticDisclosure_of_coupling hS hT hS hT measurable_snd rfl
    hSyn_snd hM_snd

/-- Inconsistency of unmodified synergistic disclosure `I_SD` on the 2-bit AND gate:
`I_SD({{0}} : T) < I(S₁ : T | S₀)`, so the Möbius-inverted atoms violate PID consistency. -/
theorem synergisticDisclosure_not_consistent_fin2 :
    let α₀ : SynergyAntichain (Fin 2) := ⟨Order.Antichain.singleton ({0} : Finset (Fin 2)),
      Order.Antichain.singleton_ne_bot ({0} : Finset (Fin 2)),
      by intro h; have hinj := Order.Antichain.singleton_injective h; revert hinj; decide⟩
    synergisticDisclosure andGateSources andGateTarget andGateMeasure α₀ <
      complCondMutualInfoRVReal andGateSources andGateTarget andGateMeasure
        ({0} : Finset (Fin 2)) ∧
    ¬ IsConsistentAtoms (subsetMutualInfoRVReal andGateSources andGateTarget andGateMeasure)
      (atomsOfWeakSynergy
        (synergisticDisclosure andGateSources andGateTarget andGateMeasure)) := by
  intro α₀
  have hpow : Real.log ((2 : ℝ) ^ 4) < Real.log ((3 : ℝ) ^ 3) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hpow; norm_num at hpow
  refine ⟨by rw [synergisticDisclosure_andGate_eq, andGate_complCondMutualInfo_zero]; linarith,
    fun hcons ↦ ?_⟩
  let atom := atomsOfWeakSynergy (synergisticDisclosure andGateSources andGateTarget andGateMeasure)
  have hself := (weakSynergy_self_iff_consistent
    (subsetMutualInfoRVReal_add_complCondMutualInfoRVReal (P := andGateMeasure)
      (S := andGateSources) (fun _ ↦ Measurable.of_discrete) Measurable.of_discrete)
    (subsetMutualInfoRVReal_empty (P := andGateMeasure) (S := andGateSources)
      Measurable.of_discrete)).1 hcons ({0} : Finset (Fin 2))
  have hmem : weakSynergyOfSet atom {({0} : Finset (Fin 2))} =
      weakSynergyOfAntichain atom α₀ := by
    classical
    rw [weakSynergyOfAntichain_eq_sum_mem, weakSynergyOfSet_def]; congr 1; ext f; simp [α₀]
  rw [hmem, weakSynergyOfAntichain_atomsOfWeakSynergy, synergisticDisclosure_andGate_eq,
    andGate_complCondMutualInfo_zero] at hself; linarith
end ModifiedSynergisticDisclosure

/-! ### Gain and Loss Lattices -/

section GainAndLossLattices
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Structural order isomorphism of the Chicharro–Panzeri gain lattice with `ParthoodDist ι`. -/
noncomputable def gainLatticeOrderIso : RedundancyAntichain ι ≃o ParthoodDist ι :=
  redundancyOrderIso
/-- Order isomorphism of the Chicharro–Panzeri loss lattice with `(ParthoodDist ι)ᵒᵈ`. -/
noncomputable def lossLatticeOrderIso : SynergyAntichain ι ≃o (ParthoodDist ι)ᵒᵈ :=
  weakSynergyOrderIso

section Compatibility
variable [Nonempty ι]

/-- Möbius inversion over the gain and loss lattices yield the same atom weights. -/
theorem atomsOfRedundancy_eq_atomsOfWeakSynergy_of_atom (atom : ParthoodDist ι → ℝ) :
    atomsOfRedundancy (redundancyOfAntichain atom) =
      atomsOfWeakSynergy (weakSynergyOfAntichain atom) :=
  (atomsOfRedundancy_unique (fun _ ↦ rfl)).symm.trans (atomsOfWeakSynergy_unique (fun _ ↦ rfl))

/-- Gain-side compatibility criterion between gain and loss decompositions. -/
theorem atomsOfRedundancy_eq_atomsOfWeakSynergy_iff_gain
    (I_gain : RedundancyAntichain ι → ℝ) (I_loss : SynergyAntichain ι → ℝ) :
    atomsOfRedundancy I_gain = atomsOfWeakSynergy I_loss ↔
      ∀ α : RedundancyAntichain ι,
        I_gain α = redundancyOfAntichain (atomsOfWeakSynergy I_loss) α :=
  ⟨fun h α ↦ by rw [← h, redundancyOfAntichain_atomsOfRedundancy],
   fun h ↦ (atomsOfRedundancy_unique fun α ↦ (h α).symm).symm⟩

/-- Loss-side compatibility criterion between gain and loss decompositions. -/
theorem atomsOfRedundancy_eq_atomsOfWeakSynergy_iff_loss
    (I_gain : RedundancyAntichain ι → ℝ) (I_loss : SynergyAntichain ι → ℝ) :
    atomsOfRedundancy I_gain = atomsOfWeakSynergy I_loss ↔
      ∀ α : SynergyAntichain ι, I_loss α = weakSynergyOfAntichain (atomsOfRedundancy I_gain) α :=
  ⟨fun h α ↦ by rw [h, weakSynergyOfAntichain_atomsOfWeakSynergy],
   fun h ↦ atomsOfWeakSynergy_unique fun α ↦ (h α).symm⟩

/-- Dual interval-sum identity for compatible gain and loss functions. -/
theorem gain_add_loss_eq_of_atoms_eq
    {I_gain : RedundancyAntichain ι → ℝ} {I_loss : SynergyAntichain ι → ℝ}
    (h : atomsOfRedundancy I_gain = atomsOfWeakSynergy I_loss) (f : ParthoodDist ι) :
    I_gain (minimalAntichainOfParthood f) + I_loss (maximalZeroAntichainOfParthood f) =
      (∑ g ∈ Finset.Iic f, atomsOfRedundancy I_gain g) +
        (∑ g ∈ Finset.Ici f, atomsOfRedundancy I_gain g) := by
  have hred : redundancyOfAntichain (atomsOfRedundancy I_gain) (minimalAntichainOfParthood f) =
      ∑ g ∈ Finset.Iic f, atomsOfRedundancy I_gain g := by
    rw [redundancyOfAntichain_eq_sum_antichain]
    refine Finset.sum_bij (fun α _ ↦ parthoodOfRedundancy α) (fun α hα ↦ mem_Iic.mpr (by
        rw [mem_filter] at hα; simpa using redundancyOrderIso.monotone hα.2))
      (fun _ _ _ _ h12 ↦ redundancyOrderIso.injective h12) (fun g hg ↦
        ⟨minimalAntichainOfParthood g, mem_filter.mpr ⟨mem_univ _,
          (redundancyOrderIso.map_rel_iff).mp (by simpa using mem_Iic.mp hg)⟩,
          parthoodOfRedundancy_minimalAntichainOfParthood g⟩) (fun _ _ ↦ rfl)
  have hws : weakSynergyOfAntichain (atomsOfRedundancy I_gain)
      (maximalZeroAntichainOfParthood f) = ∑ g ∈ Finset.Ici f, atomsOfRedundancy I_gain g := by
    rw [weakSynergyOfAntichain_eq_sum_antichain]
    refine Finset.sum_bij (fun α _ ↦ parthoodOfWeakSynergy α) (fun α hα ↦ mem_Ici.mpr (by
        rw [mem_filter] at hα; simpa using synergyAntichain_le_def.mp hα.2))
      (fun _ _ _ _ h12 ↦ OrderDual.toDual.injective (weakSynergyOrderIso.injective h12))
      (fun g hg ↦ ⟨maximalZeroAntichainOfParthood g, mem_filter.mpr ⟨mem_univ _, by
        rw [synergyAntichain_le_def, parthoodOfWeakSynergy_maximalZeroAntichainOfParthood,
          parthoodOfWeakSynergy_maximalZeroAntichainOfParthood]; exact mem_Ici.mp hg⟩,
        parthoodOfWeakSynergy_maximalZeroAntichainOfParthood g⟩) (fun _ _ ↦ rfl)
  rw [(atomsOfRedundancy_eq_atomsOfWeakSynergy_iff_gain I_gain I_loss).1 h _,
    (atomsOfRedundancy_eq_atomsOfWeakSynergy_iff_loss I_gain I_loss).1 h _, ← h, hred, hws]

/-- Total-information gain-plus-loss conservation: for compatible gain and loss functions
satisfying PID consistency, singleton gain plus singleton loss equals `I([n] : T)`. -/
theorem gain_add_loss_total_eq_of_atoms_eq {Ω Y : Type*} [MeasurableSpace Ω]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {S : ∀ i : ι, Ω → X i} {T : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hS : ∀ i, Measurable (S i)) (hT : Measurable T)
    {I_gain : RedundancyAntichain ι → ℝ} {I_loss : SynergyAntichain ι → ℝ}
    (h : atomsOfRedundancy I_gain = atomsOfWeakSynergy I_loss)
    (hcons : IsConsistentAtoms (subsetMutualInfoRVReal S T P) (atomsOfRedundancy I_gain))
    (a : Finset ι) : redundancyOfSet (atomsOfRedundancy I_gain) {a} +
      weakSynergyOfSet (atomsOfWeakSynergy I_loss) {a} =
        subsetMutualInfoRVReal S T P Finset.univ := by
  rw [redundancyOfSet_singleton hcons a, ← h, (weakSynergy_self_iff_consistent
    (subsetMutualInfoRVReal_add_complCondMutualInfoRVReal hS hT)
    (subsetMutualInfoRVReal_empty hT)).1 hcons a]
  exact subsetMutualInfoRVReal_add_complCondMutualInfoRVReal hS hT a
end Compatibility
end GainAndLossLattices

end
end Papers.arxiv_2306_00734
