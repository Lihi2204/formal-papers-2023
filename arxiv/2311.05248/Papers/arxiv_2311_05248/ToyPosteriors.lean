module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianjin Li, "A General Space of Belief
   Updates for Model Misspecification in Bayesian Networks", arXiv:2311.05248 (v1),
   https://arxiv.org/abs/2311.05248. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05248.ToyDecisions
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Running Example: Equations `(6)`–`(7)` and Separating Boolean CPT Witness

This module formalizes Equations `(6)` and `(7)` (`cut_pos_1`, `cut_pos_2`,
`main.tex:294-295`) over general measurable state spaces `(α v)` with reference measures `(μ v)`
and exhibits a concrete Boolean conditional probability table witness on `toyDigraphPanelB`
separating the cut-posteriors `π₁` and `π₂` of Tianjin Li, *A General Space of Belief Updates for
Model Misspecification in Bayesian Networks* (`arXiv:2311.05248v1`).

## Main declarations

- `Papers.arxiv_2311_05248.toyRedThetaPosterior`,
  `Papers.arxiv_2311_05248.toyBluePsiPosterior`,
  `Papers.arxiv_2311_05248.toyGreenPhiPosteriorPi1`,
  `Papers.arxiv_2311_05248.toyGreenThetaPhiPosteriorPi2`: explicit normalized module factors
  for Red, Blue, and Green (`main.tex:290-295`).
- `Papers.arxiv_2311_05248.tildeCutPosteriorDensity_toyPi1_eq`,
  `Papers.arxiv_2311_05248.tildeCutPosteriorDensity_toyPi2_eq`: exact evaluation of Equations `(6)`
  and `(7)` (`cut_pos_1` and `cut_pos_2`, `main.tex:294-295`) over arbitrary measurable spaces.
- `Papers.arxiv_2311_05248.toyBoolCPT`,
  `Papers.arxiv_2311_05248.isCondProbTableFamily_toyBoolCPT`,
  `Papers.arxiv_2311_05248.tildeCutPosteriorDensity_toyPi1_ne_toyPi2`: non-degenerate Boolean
  CPT family giving `π₁ = 3/10` and `π₂ = 1/10`.

## Source correspondence

- `main.tex` (`arXiv:2311.05248v1`):
  - Module factors (`main.tex:290-293`): `toyRedThetaPosterior`, `toyBluePsiPosterior`,
    `toyGreenPhiPosteriorPi1`, `toyGreenThetaPhiPosteriorPi2`
  - Equation `(6)` (`cut_pos_1`, `main.tex:294`):
    `tildeCutPosteriorDensity_toyPi1_eq`
  - Equation `(7)` (`cut_pos_2`, `main.tex:295`):
    `tildeCutPosteriorDensity_toyPi2_eq`

## Formalization notes

See `Papers/arxiv_2311_05248/ToyExample.lean` and `Papers/arxiv_2311_05248/ToyDecisions.lean` for
notes on Figure 1 (`ϕ → X` vs Red module box) and Figure 4 (`example_1.3.png` Panel B edge).
-/

public section

namespace Papers.arxiv_2311_05248

open scoped BigOperators

section ActiveSetSpecializations

private lemma toyPi1_sets :
    moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyDecisionSetPi1
        toyRedPart = {toyTheta} ∧
      moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyDecisionSetPi1
        toyRedPart = ∅ ∧
      moduleCondParams toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyDecisionSetPi1
        toyRedPart = ∅ ∧
      moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyDecisionSetPi1
        toyBluePart = {toyPsi} ∧
      moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyDecisionSetPi1
        toyBluePart = ∅ ∧
      moduleCondParams toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyDecisionSetPi1
        toyBluePart = ∅ ∧
      moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyDecisionSetPi1
        toyGreenPart = {toyPhi} := by
  simpa only [← toyDecisionSetPi1_def] using
    moduleSets_toyDecisionSetOf_keepZero toyParamDecisionPi1 toyParamDecisionPi1_keepIdx

private lemma toyPi2_sets :
    moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyDecisionSetPi2
        toyRedPart = {toyTheta} ∧
      moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyDecisionSetPi2
        toyRedPart = ∅ ∧
      moduleCondParams toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyDecisionSetPi2
        toyRedPart = ∅ ∧
      moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyDecisionSetPi2
        toyBluePart = {toyPsi} ∧
      moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyDecisionSetPi2
        toyBluePart = ∅ ∧
      moduleCondParams toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyDecisionSetPi2
        toyBluePart = ∅ ∧
      moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyDecisionSetPi2
        toyGreenPart = {toyPhi} := by
  simpa only [← toyDecisionSetPi2_def] using
    moduleSets_toyDecisionSetOf_keepZero toyParamDecisionPi2 toyParamDecisionPi2_keepIdx

private lemma condSourceModule_toyPi1_green_theta
    (hθC : toyTheta ∈ moduleCondParams toyDigraphPanelB toyDataNodes toyPartition toyOrdering
      toyDecisionSetPi1 toyGreenPart) :
    condSourceModule toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyDecisionSetPi1
      toyGreenPart hθC = toyRedPart := by
  have hspec := condSourceModule_spec hθC
  rcases toyPart_cases (condSourceModule toyDigraphPanelB toyDataNodes toyPartition toyOrdering
      toyDecisionSetPi1 toyGreenPart hθC) with hR | hG | hB
  · exact hR
  · exfalso
    have hlt := hspec.2.1
    rw [hG] at hlt
    exact lt_irrefl _ hlt
  · exfalso
    have hm := hspec.1
    rw [hB, toyBluePart_val, moduleVertices_toyDigraphPanelB_blue] at hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    exact absurd hm (by decide)

private lemma allTildePairs_toyPi1 :
    allTildePairs toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyDecisionSetPi1 = ∅ := by
  have hsets := toyPi1_sets
  have hG := greenSets_toyPi1
  ext p
  rw [mem_allTildePairs_iff]
  simp only [Finset.notMem_empty, iff_false]
  rcases toyPart_cases p.1 with h | h | h <;> rw [h]
  · rw [hsets.2.1]; simp
  · rw [hG.1]; simp
  · rw [hsets.2.2.2.2.1]; simp

private lemma toyW_mem_data : toyW ∈ toyDataNodes := by simp
private lemma toyX_mem_data : toyX ∈ toyDataNodes := by simp
private lemma toyY_mem_data : toyY ∈ toyDataNodes := by simp
private lemma toyZ_mem_data : toyZ ∈ toyDataNodes := by simp
private lemma toyPsi_notMem_data : toyPsi ∉ toyDataNodes := by rw [mem_toyDataNodes_iff]; decide
private lemma toyTheta_notMem_data : toyTheta ∉ toyDataNodes := by rw [mem_toyDataNodes_iff]; decide
private lemma toyPhi_notMem_data : toyPhi ∉ toyDataNodes := by rw [mem_toyDataNodes_iff]; decide

private lemma allTildePairs_toyPi2 :
    allTildePairs toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyDecisionSetPi2 =
      {(toyGreenPart, toyTheta)} := by
  have hsets := toyPi2_sets
  have hG := greenSets_toyPi2
  ext p
  rw [mem_allTildePairs_iff, Finset.mem_singleton]
  constructor
  · intro hp
    rcases toyPart_cases p.1 with h | h | h
    · rw [h] at hp
      change p.2 ∈ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
        toyDecisionSetPi2 toyRedPart at hp
      rw [hsets.2.1] at hp
      exact False.elim (Finset.notMem_empty _ hp)
    · rw [h] at hp
      change p.2 ∈ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
        toyDecisionSetPi2 toyGreenPart at hp
      rw [hG.1, Finset.mem_singleton] at hp
      exact Prod.ext h hp
    · rw [h] at hp
      change p.2 ∈ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
        toyDecisionSetPi2 toyBluePart at hp
      rw [hsets.2.2.2.2.1] at hp
      exact False.elim (Finset.notMem_empty _ hp)
  · intro h
    rw [h]
    change toyTheta ∈ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
      toyDecisionSetPi2 toyGreenPart
    rw [hG.1]
    exact Finset.mem_singleton_self _

end ActiveSetSpecializations

section EquationsCutPos1AndCutPos2

private lemma integral_pi_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (ν : ∀ i, MeasureTheory.Measure (β i)) (f : (∀ i, β i) → ℝ) (t₀ : ∀ i, β i) :
    (∫ t : ∀ i, β i, f t ∂(MeasureTheory.Measure.pi ν)) = f t₀ := by
  have hcongr : f = fun _ ↦ f t₀ := funext fun t ↦ by rw [show t = t₀ from funext isEmptyElim]
  rw [hcongr, MeasureTheory.integral_const, MeasureTheory.Measure.real_def,
    MeasureTheory.Measure.pi_empty_univ, ENNReal.toReal_one, one_smul]

private lemma integral_pi_singleton {V : Type*} {α : V → Type*} [∀ v, MeasurableSpace (α v)]
    (μ : ∀ v, MeasureTheory.Measure (α v)) {s : Finset V} {a₀ : V} (hs : s = {a₀})
    (f : (∀ v : s, α v.1) → ℝ) (g : α a₀ → ℝ)
    (hfg : ∀ (x : α a₀) (u : ∀ v : s, α v.1),
      u ⟨a₀, hs ▸ Finset.mem_singleton_self a₀⟩ = x → f u = g x) :
    (∫ u : (∀ v : s, α v.1), f u ∂(MeasureTheory.Measure.pi fun v : s ↦ μ v.1)) =
      ∫ x : α a₀, g x ∂(μ a₀) := by
  subst hs
  let _ : Unique ↥({a₀} : Finset V) :=
    ⟨⟨⟨a₀, Finset.mem_singleton_self a₀⟩⟩,
      fun ⟨v, hv⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hv)⟩
  have hmp := MeasureTheory.measurePreserving_piUnique (fun v : ↥({a₀} : Finset V) ↦ μ v.1)
  rw [← hmp.symm.integral_comp']
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact hfg x _ (uniqueElim_default (α := fun v : ↥({a₀} : Finset V) ↦ α v.1) x)

private lemma integral_pi_pair {V : Type*} [DecidableEq V] {α : V → Type*}
    [∀ v, MeasurableSpace (α v)] (μ : ∀ v, MeasureTheory.Measure (α v))
    [∀ v, MeasureTheory.SigmaFinite (μ v)]
    {s : Finset V} {a b : V} (hab : a ≠ b) (hs : s = {a} ∪ {b})
    (f : (∀ v : s, α v.1) → ℝ) (g : α b × α a → ℝ)
    (hfg : ∀ (p : α b × α a) (u : ∀ v : s, α v.1),
      u ⟨b, hs ▸ Finset.mem_union_right _ (Finset.mem_singleton_self b)⟩ = p.1 →
      u ⟨a, hs ▸ Finset.mem_union_left _ (Finset.mem_singleton_self a)⟩ = p.2 →
      f u = g p) :
    (∫ u : (∀ v : s, α v.1), f u ∂(MeasureTheory.Measure.pi fun v : s ↦ μ v.1)) =
      ∫ p : α b × α a, g p ∂((μ b).prod (μ a)) := by
  subst hs
  let _ : Unique ↥({a} : Finset V) :=
    ⟨⟨⟨a, Finset.mem_singleton_self a⟩⟩, fun ⟨v, hv⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hv)⟩
  let _ : Unique ↥({b} : Finset V) :=
    ⟨⟨⟨b, Finset.mem_singleton_self b⟩⟩, fun ⟨v, hv⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hv)⟩
  have hdisj : Disjoint ({a} : Finset V) {b} := Finset.disjoint_singleton.mpr hab
  let e₁ : α a ≃ᵐ (∀ v : ({a} : Finset V), α v.1) :=
    (MeasurableEquiv.piUnique (fun v : ({a} : Finset V) ↦ α v.1)).symm
  let e₂ : α b ≃ᵐ (∀ v : ({b} : Finset V), α v.1) :=
    (MeasurableEquiv.piUnique (fun v : ({b} : Finset V) ↦ α v.1)).symm
  let eProd : α a × α b ≃ᵐ
      ((∀ v : ({a} : Finset V), α v.1) × (∀ v : ({b} : Finset V), α v.1)) :=
    e₁.prodCongr e₂
  let eUnion : ((∀ v : ({a} : Finset V), α v.1) × (∀ v : ({b} : Finset V), α v.1)) ≃ᵐ
      (∀ v : ↥(({a} : Finset V) ∪ {b}), α v.1) :=
    MeasurableEquiv.piFinsetUnion (fun v ↦ α v) hdisj
  let eTotal : α b × α a ≃ᵐ (∀ v : ↥(({a} : Finset V) ∪ {b}), α v.1) :=
    MeasurableEquiv.prodComm.trans (eProd.trans eUnion)
  have hmp₁ : MeasureTheory.MeasurePreserving e₁ (μ a)
      (MeasureTheory.Measure.pi fun v : ({a} : Finset V) ↦ μ v.1) :=
    (MeasureTheory.measurePreserving_piUnique (fun v : ({a} : Finset V) ↦ μ v.1)).symm
  have hmp₂ : MeasureTheory.MeasurePreserving e₂ (μ b)
      (MeasureTheory.Measure.pi fun v : ({b} : Finset V) ↦ μ v.1) :=
    (MeasureTheory.measurePreserving_piUnique (fun v : ({b} : Finset V) ↦ μ v.1)).symm
  have hmpProd : MeasureTheory.MeasurePreserving eProd ((μ a).prod (μ b))
      ((MeasureTheory.Measure.pi fun v : ({a} : Finset V) ↦ μ v.1).prod
        (MeasureTheory.Measure.pi fun v : ({b} : Finset V) ↦ μ v.1)) :=
    hmp₁.prod hmp₂
  have hmpUnion : MeasureTheory.MeasurePreserving eUnion
      ((MeasureTheory.Measure.pi fun v : ({a} : Finset V) ↦ μ v.1).prod
        (MeasureTheory.Measure.pi fun v : ({b} : Finset V) ↦ μ v.1))
      (MeasureTheory.Measure.pi fun v : ↥(({a} : Finset V) ∪ {b}) ↦ μ v.1) :=
    MeasureTheory.measurePreserving_piFinsetUnion hdisj μ
  have hmpTotal : MeasureTheory.MeasurePreserving eTotal ((μ b).prod (μ a))
      (MeasureTheory.Measure.pi fun v : ↥(({a} : Finset V) ∪ {b}) ↦ μ v.1) :=
    (hmpUnion.comp hmpProd).comp MeasureTheory.Measure.measurePreserving_swap
  rw [← hmpTotal.integral_comp']
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  refine hfg p (eTotal p) ?_ ?_
  · change MeasurableEquiv.piCongrLeft (fun i : ↥(({a} : Finset V) ∪ {b}) ↦ α i.1)
        (Equiv.Finset.union {a} {b} hdisj) _
        ((Equiv.Finset.union {a} {b} hdisj) (Sum.inr ⟨b, Finset.mem_singleton_self b⟩)) = p.1
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    exact uniqueElim_default (α := fun v : ↥({b} : Finset V) ↦ α v.1) p.1
  · change MeasurableEquiv.piCongrLeft (fun i : ↥(({a} : Finset V) ∪ {b}) ↦ α i.1)
        (Equiv.Finset.union {a} {b} hdisj) _
        ((Equiv.Finset.union {a} {b} hdisj) (Sum.inl ⟨a, Finset.mem_singleton_self a⟩)) = p.2
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    exact uniqueElim_default (α := fun v : ↥({a} : Finset V) ↦ α v.1) p.2

private lemma integral_prod_count {β γ : Type*} [Fintype β] [Fintype γ]
    [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    (f : β × γ → ℝ) :
    (∫ p : β × γ, f p ∂((MeasureTheory.Measure.count : MeasureTheory.Measure β).prod
        (MeasureTheory.Measure.count : MeasureTheory.Measure γ))) =
      ∑ p : β × γ, f p := by
  rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
  refine Finset.sum_congr rfl fun ⟨b, c⟩ _ ↦ ?_
  have hsing : ((MeasureTheory.Measure.count : MeasureTheory.Measure β).prod
      (MeasureTheory.Measure.count : MeasureTheory.Measure γ)) {(b, c)} = 1 := by
    rw [← Set.singleton_prod_singleton, MeasureTheory.Measure.prod_prod,
      MeasureTheory.Measure.count_singleton, MeasureTheory.Measure.count_singleton, one_mul]
  simp [MeasureTheory.Measure.real_def, hsing]

private lemma moduleConfig_of_empty_cond {α : Fin 7 → Type*}
    (𝒟 : DecisionSet toyDigraphPanelB toyDataNodes toyPartition) (B : toyPartition.parts)
    (x θAlt : ∀ v, α v) (tilde : ∀ (_ : toyPartition.parts) (v : Fin 7), α v)
    (hC : moduleCondParams toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟 B = ∅)
    (v : Fin 7) :
    moduleConfig toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟 B x θAlt tilde v =
      if v ∈ toyDataNodes then x v
      else if v ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟 B
        then θAlt v
      else if v ∈ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟 B
        then tilde B v
      else θAlt v := by
  rw [moduleConfig_def]
  by_cases hvX : v ∈ toyDataNodes
  · simp [hvX]
  · simp only [hvX, ↓reduceIte]
    by_cases hvU : v ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟 B
    · simp [hvU]
    · simp only [hvU, ↓reduceIte]
      by_cases hvT :
          v ∈ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟 B
      · simp [hvT]
      · have hnotC : v ∉ moduleCondParams toyDigraphPanelB toyDataNodes toyPartition
            toyOrdering 𝒟 B := by rw [hC]; simp
        simp [hvT, hnotC]

/-- Explicit normalized Red module factor `p(θ | W, X)` (`main.tex:290, 294-295`). -/
noncomputable def toyRedThetaPosterior {α : Fin 7 → Type*} [∀ v, MeasurableSpace (α v)]
    (μ : ∀ v, MeasureTheory.Measure (α v))
    (K : ∀ v : Fin 7, (∀ w : toyDigraphPanelB.inNeighborSet v, α w.1) → α v → ℝ)
    (x : ∀ v, α v) (a : α toyTheta) : ℝ :=
  let weight : α toyTheta → ℝ := fun t ↦
    let cfg := Function.update x toyTheta t
    K toyTheta (fun w ↦ cfg w.1) (cfg toyTheta) * K toyX (fun w ↦ cfg w.1) (cfg toyX)
  let den := ∫ t : α toyTheta, weight t ∂(μ toyTheta)
  if den = 0 then 0 else weight a / den

/-- Explicit normalized Blue module factor `p(ψ | W)` (`main.tex:292, 294-295`). -/
noncomputable def toyBluePsiPosterior {α : Fin 7 → Type*} [∀ v, MeasurableSpace (α v)]
    (μ : ∀ v, MeasureTheory.Measure (α v))
    (K : ∀ v : Fin 7, (∀ w : toyDigraphPanelB.inNeighborSet v, α w.1) → α v → ℝ)
    (x : ∀ v, α v) (a : α toyPsi) : ℝ :=
  let weight : α toyPsi → ℝ := fun p ↦
    let cfg := Function.update x toyPsi p
    K toyPsi (fun w ↦ cfg w.1) (cfg toyPsi) * K toyW (fun w ↦ cfg w.1) (cfg toyW)
  let den := ∫ p : α toyPsi, weight p ∂(μ toyPsi)
  if den = 0 then 0 else weight a / den

/-- Explicit normalized Green module factor `p(ϕ | θ, W, Y, Z)` for `π₁`
(`main.tex:290, 294`). -/
noncomputable def toyGreenPhiPosteriorPi1 {α : Fin 7 → Type*} [∀ v, MeasurableSpace (α v)]
    (μ : ∀ v, MeasureTheory.Measure (α v))
    (K : ∀ v : Fin 7, (∀ w : toyDigraphPanelB.inNeighborSet v, α w.1) → α v → ℝ)
    (x : ∀ v, α v) (a : α toyTheta) (b : α toyPhi) : ℝ :=
  let weight : α toyPhi → ℝ := fun ph ↦
    let cfg := Function.update (Function.update x toyTheta a) toyPhi ph
    K toyPhi (fun w ↦ cfg w.1) (cfg toyPhi) *
      K toyY (fun w ↦ cfg w.1) (cfg toyY) *
      K toyZ (fun w ↦ cfg w.1) (cfg toyZ)
  let den := ∫ ph : α toyPhi, weight ph ∂(μ toyPhi)
  if den = 0 then 0 else weight b / den

/-- Explicit normalized Green module factor `p(θ̃, ϕ | W, Y, Z)` for `π₂`
(`main.tex:290, 295`). -/
noncomputable def toyGreenThetaPhiPosteriorPi2 {α : Fin 7 → Type*} [∀ v, MeasurableSpace (α v)]
    (μ : ∀ v, MeasureTheory.Measure (α v))
    (K : ∀ v : Fin 7, (∀ w : toyDigraphPanelB.inNeighborSet v, α w.1) → α v → ℝ)
    (x : ∀ v, α v) (a : α toyTheta) (b : α toyPhi) : ℝ :=
  let weight : α toyTheta × α toyPhi → ℝ := fun p ↦
    let cfg := Function.update (Function.update x toyTheta p.1) toyPhi p.2
    K toyTheta (fun w ↦ cfg w.1) (cfg toyTheta) *
      K toyPhi (fun w ↦ cfg w.1) (cfg toyPhi) *
      K toyY (fun w ↦ cfg w.1) (cfg toyY) *
      K toyZ (fun w ↦ cfg w.1) (cfg toyZ)
  let den := ∫ p : α toyTheta × α toyPhi, weight p ∂((μ toyTheta).prod (μ toyPhi))
  if den = 0 then 0 else weight (a, b) / den

private lemma toyPanelB_red_weight_eq {α : Fin 7 → Type*}
    (K : ∀ v : Fin 7, (∀ w : toyDigraphPanelB.inNeighborSet v, α w.1) → α v → ℝ)
    (x θAlt : ∀ v, α v) (tilde : ∀ (_ : toyPartition.parts) (v : Fin 7), α v)
    (𝒟 : DecisionSet toyDigraphPanelB toyDataNodes toyPartition)
    (hU : moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
      toyRedPart = {toyTheta})
    (hT : moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
      toyRedPart = ∅)
    (hC : moduleCondParams toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
      toyRedPart = ∅) :
    moduleJointWeight toyDigraphPanelB K toyDataNodes toyPartition toyOrdering 𝒟 toyRedPart
        x θAlt tilde =
      let cfg := Function.update x toyTheta (θAlt toyTheta)
      K toyTheta (fun w ↦ cfg w.1) (cfg toyTheta) * K toyX (fun w ↦ cfg w.1) (cfg toyX) := by
  rw [moduleJointWeight_def, moduleActiveVars_toyPanelB_red,
    Finset.prod_pair (by decide : toyTheta ≠ toyX)]
  have hcfg : ∀ v ∈ ({toyW, toyTheta, toyX} : Finset (Fin 7)),
      moduleConfig toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟 toyRedPart x θAlt
        tilde v = Function.update x toyTheta (θAlt toyTheta) v := by
    intro v hv
    rw [moduleConfig_of_empty_cond _ _ _ _ _ hC, hU, hT]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · simp only [toyW_mem_data, ↓reduceIte,
        Function.update_of_ne (by decide : toyW ≠ toyTheta)]
    · simp only [toyTheta_notMem_data, Finset.mem_singleton_self, ↓reduceIte,
        Function.update_self]
    · simp only [toyX_mem_data, ↓reduceIte,
        Function.update_of_ne (by decide : toyX ≠ toyTheta)]
  congr 1
  · congr 1
    · funext w
      rcases w with ⟨w, hw⟩
      rw [Digraph.mem_inNeighborSet_iff, toyDigraphPanelB_adj_iff] at hw
      have hw1 : w = toyW := by fin_cases w <;> revert hw <;> decide
      exact hcfg w (by subst hw1; decide)
    · exact hcfg toyTheta (by decide)
  · congr 1
    · funext w
      rcases w with ⟨w, hw⟩
      rw [Digraph.mem_inNeighborSet_iff, toyDigraphPanelB_adj_iff] at hw
      have hw2 : w = toyTheta := by fin_cases w <;> revert hw <;> decide
      exact hcfg w (by subst hw2; decide)
    · exact hcfg toyX (by decide)

private lemma toyPanelB_blue_weight_eq {α : Fin 7 → Type*}
    (K : ∀ v : Fin 7, (∀ w : toyDigraphPanelB.inNeighborSet v, α w.1) → α v → ℝ)
    (x θAlt : ∀ v, α v) (tilde : ∀ (_ : toyPartition.parts) (v : Fin 7), α v)
    (𝒟 : DecisionSet toyDigraphPanelB toyDataNodes toyPartition)
    (hU : moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
      toyBluePart = {toyPsi})
    (hT : moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
      toyBluePart = ∅)
    (hC : moduleCondParams toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
      toyBluePart = ∅) :
    moduleJointWeight toyDigraphPanelB K toyDataNodes toyPartition toyOrdering 𝒟 toyBluePart
        x θAlt tilde =
      let cfg := Function.update x toyPsi (θAlt toyPsi)
      K toyPsi (fun w ↦ cfg w.1) (cfg toyPsi) * K toyW (fun w ↦ cfg w.1) (cfg toyW) := by
  rw [moduleJointWeight_def, moduleActiveVars_toyPanelB_blue,
    Finset.prod_pair (by decide : toyPsi ≠ toyW)]
  have hcfg : ∀ v ∈ ({toyPsi, toyW} : Finset (Fin 7)),
      moduleConfig toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟 toyBluePart x θAlt
        tilde v = Function.update x toyPsi (θAlt toyPsi) v := by
    intro v hv
    rw [moduleConfig_of_empty_cond _ _ _ _ _ hC, hU, hT]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · simp only [toyPsi_notMem_data, Finset.mem_singleton_self, ↓reduceIte, Function.update_self]
    · simp only [toyW_mem_data, ↓reduceIte,
        Function.update_of_ne (by decide : toyW ≠ toyPsi)]
  congr 1
  · congr 1
    · funext w
      rcases w with ⟨w, hw⟩
      rw [Digraph.mem_inNeighborSet_iff, toyDigraphPanelB_adj_iff] at hw
      exfalso; fin_cases w <;> revert hw <;> decide
    · exact hcfg toyPsi (by decide)
  · congr 1
    · funext w
      rcases w with ⟨w, hw⟩
      rw [Digraph.mem_inNeighborSet_iff, toyDigraphPanelB_adj_iff] at hw
      have hw0 : w = toyPsi := by fin_cases w <;> revert hw <;> decide
      exact hcfg w (by subst hw0; decide)
    · exact hcfg toyW (by decide)

private lemma toyPanelB_red_condDensity_eq {α : Fin 7 → Type*} [∀ v, MeasurableSpace (α v)]
    (μ : ∀ v, MeasureTheory.Measure (α v))
    (K : ∀ v : Fin 7, (∀ w : toyDigraphPanelB.inNeighborSet v, α w.1) → α v → ℝ)
    (x θMain : ∀ v, α v) (tilde : ∀ (_ : toyPartition.parts) (v : Fin 7), α v)
    (𝒟 : DecisionSet toyDigraphPanelB toyDataNodes toyPartition)
    (hU : moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
      toyRedPart = {toyTheta})
    (hT : moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
      toyRedPart = ∅)
    (hC : moduleCondParams toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
      toyRedPart = ∅) :
    moduleCondDensity toyDigraphPanelB μ K toyDataNodes toyPartition toyOrdering 𝒟 toyRedPart x
        θMain tilde = toyRedThetaPosterior μ K x (θMain toyTheta) := by
  rw [moduleCondDensity_def]
  have hne : (moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
      toyRedPart).Nonempty := by rw [hU]; exact Finset.singleton_nonempty _
  have hfree : moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟 toyRedPart ∪
      moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟 toyRedPart =
      {toyTheta} := by
    rw [hU, hT, Finset.union_empty]
  simp only [hne, ↓reduceIte]
  rw [toyPanelB_red_weight_eq K x θMain tilde 𝒟 hU hT hC]
  have hden :
      (∫ u : (∀ v : ↥(moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
          toyRedPart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
          toyRedPart), α v.1),
        moduleJointWeight toyDigraphPanelB K toyDataNodes toyPartition toyOrdering 𝒟 toyRedPart x
          (fun v ↦ if h : v ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition
              toyOrdering 𝒟 toyRedPart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition
              toyOrdering 𝒟 toyRedPart then u ⟨v, h⟩ else θMain v)
          (fun B₀ v ↦ if h : B₀ = toyRedPart ∧ v ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes
              toyPartition toyOrdering 𝒟 toyRedPart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes
              toyPartition toyOrdering 𝒟 toyRedPart then u ⟨v, h.2⟩ else tilde B₀ v)
        ∂(MeasureTheory.Measure.pi fun v ↦ μ v.1)) =
      ∫ t : α toyTheta,
        (let cfg := Function.update x toyTheta t
         K toyTheta (fun w ↦ cfg w.1) (cfg toyTheta) * K toyX (fun w ↦ cfg w.1) (cfg toyX))
        ∂(μ toyTheta) := by
    refine integral_pi_singleton μ hfree _ _ fun t u hu ↦ ?_
    rw [toyPanelB_red_weight_eq K x _ _ 𝒟 hU hT hC]
    have hθmem : toyTheta ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
        toyRedPart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
        toyRedPart := by
      rw [hfree]; exact Finset.mem_singleton_self _
    have hu' : u ⟨toyTheta, hθmem⟩ = t := hu
    simp only [hθmem, ↓reduceDIte, hu']
  rw [hden]
  rfl

private lemma toyPanelB_blue_condDensity_eq {α : Fin 7 → Type*} [∀ v, MeasurableSpace (α v)]
    (μ : ∀ v, MeasureTheory.Measure (α v))
    (K : ∀ v : Fin 7, (∀ w : toyDigraphPanelB.inNeighborSet v, α w.1) → α v → ℝ)
    (x θMain : ∀ v, α v) (tilde : ∀ (_ : toyPartition.parts) (v : Fin 7), α v)
    (𝒟 : DecisionSet toyDigraphPanelB toyDataNodes toyPartition)
    (hU : moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
      toyBluePart = {toyPsi})
    (hT : moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
      toyBluePart = ∅)
    (hC : moduleCondParams toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
      toyBluePart = ∅) :
    moduleCondDensity toyDigraphPanelB μ K toyDataNodes toyPartition toyOrdering 𝒟 toyBluePart x
        θMain tilde = toyBluePsiPosterior μ K x (θMain toyPsi) := by
  rw [moduleCondDensity_def]
  have hne : (moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
      toyBluePart).Nonempty := by rw [hU]; exact Finset.singleton_nonempty _
  have hfree : moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
      toyBluePart ∪
      moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟 toyBluePart =
      {toyPsi} := by
    rw [hU, hT, Finset.union_empty]
  simp only [hne, ↓reduceIte]
  rw [toyPanelB_blue_weight_eq K x θMain tilde 𝒟 hU hT hC]
  have hden :
      (∫ u : (∀ v : ↥(moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
          toyBluePart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
          toyBluePart), α v.1),
        moduleJointWeight toyDigraphPanelB K toyDataNodes toyPartition toyOrdering 𝒟 toyBluePart x
          (fun v ↦ if h : v ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition
              toyOrdering 𝒟 toyBluePart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition
              toyOrdering 𝒟 toyBluePart then u ⟨v, h⟩ else θMain v)
          (fun B₀ v ↦ if h : B₀ = toyBluePart ∧ v ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes
              toyPartition toyOrdering 𝒟 toyBluePart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes
              toyPartition toyOrdering 𝒟 toyBluePart then u ⟨v, h.2⟩ else tilde B₀ v)
        ∂(MeasureTheory.Measure.pi fun v ↦ μ v.1)) =
      ∫ p : α toyPsi,
        (let cfg := Function.update x toyPsi p
         K toyPsi (fun w ↦ cfg w.1) (cfg toyPsi) * K toyW (fun w ↦ cfg w.1) (cfg toyW))
        ∂(μ toyPsi) := by
    refine integral_pi_singleton μ hfree _ _ fun p u hu ↦ ?_
    rw [toyPanelB_blue_weight_eq K x _ _ 𝒟 hU hT hC]
    have hψmem : toyPsi ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
        toyBluePart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
        toyBluePart := by
      rw [hfree]; exact Finset.mem_singleton_self _
    have hu' : u ⟨toyPsi, hψmem⟩ = p := hu
    simp only [hψmem, ↓reduceDIte, hu']
  rw [hden]
  rfl

private lemma toyPanelB_green_weight_pi1_eq {α : Fin 7 → Type*}
    (K : ∀ v : Fin 7, (∀ w : toyDigraphPanelB.inNeighborSet v, α w.1) → α v → ℝ)
    (x θAlt : ∀ v, α v) (tilde : ∀ (_ : toyPartition.parts) (v : Fin 7), α v) :
    moduleJointWeight toyDigraphPanelB K toyDataNodes toyPartition toyOrdering toyDecisionSetPi1
        toyGreenPart x θAlt tilde =
      let cfg := Function.update (Function.update x toyTheta (θAlt toyTheta)) toyPhi (θAlt toyPhi)
      K toyTheta (fun w ↦ cfg w.1) (cfg toyTheta) *
        K toyPhi (fun w ↦ cfg w.1) (cfg toyPhi) *
        K toyY (fun w ↦ cfg w.1) (cfg toyY) *
        K toyZ (fun w ↦ cfg w.1) (cfg toyZ) := by
  have hsets := toyPi1_sets
  have hG := greenSets_toyPi1
  rw [moduleJointWeight_def, moduleActiveVars_toyPanelB_green,
    Finset.prod_insert (by decide : toyTheta ∉ ({toyPhi, toyY, toyZ} : Finset (Fin 7))),
    Finset.prod_insert (by decide : toyPhi ∉ ({toyY, toyZ} : Finset (Fin 7))),
    Finset.prod_pair (by decide : toyY ≠ toyZ), ← mul_assoc, ← mul_assoc]
  have hcfg : ∀ v ∈ ({toyW, toyTheta, toyPhi, toyY, toyZ} : Finset (Fin 7)),
      moduleConfig toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyDecisionSetPi1
        toyGreenPart x θAlt tilde v =
      Function.update (Function.update x toyTheta (θAlt toyTheta)) toyPhi (θAlt toyPhi) v := by
    intro v hv
    rw [moduleConfig_def]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · simp only [toyW_mem_data, ↓reduceIte,
        Function.update_of_ne (by decide : toyW ≠ toyPhi),
        Function.update_of_ne (by decide : toyW ≠ toyTheta)]
    · have hθC : toyTheta ∈ moduleCondParams toyDigraphPanelB toyDataNodes toyPartition toyOrdering
          toyDecisionSetPi1 toyGreenPart := by
        rw [hG.2]; exact Finset.mem_singleton_self _
      have hsrc := condSourceModule_toyPi1_green_theta hθC
      have hred_mem : toyTheta ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition
          toyOrdering toyDecisionSetPi1 (condSourceModule toyDigraphPanelB toyDataNodes toyPartition
          toyOrdering toyDecisionSetPi1 toyGreenPart hθC) := by
        rw [hsrc, hsets.1]; exact Finset.mem_singleton_self _
      have hf2 : toyTheta ∉ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
          toyDecisionSetPi1 toyGreenPart := by rw [hsets.2.2.2.2.2.2]; decide
      have hf3 : toyTheta ∉ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
          toyDecisionSetPi1 toyGreenPart := by rw [hG.1]; simp
      simp only [toyTheta_notMem_data, hf2, hf3, hθC, hred_mem, ↓reduceIte, ↓reduceDIte,
        Function.update_of_ne (by decide : toyTheta ≠ toyPhi), Function.update_self]
    · have hφU : toyPhi ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
          toyDecisionSetPi1 toyGreenPart := by rw [hsets.2.2.2.2.2.2]; simp
      simp only [toyPhi_notMem_data, hφU, ↓reduceIte, Function.update_self]
    · simp only [toyY_mem_data, ↓reduceIte,
        Function.update_of_ne (by decide : toyY ≠ toyPhi),
        Function.update_of_ne (by decide : toyY ≠ toyTheta)]
    · simp only [toyZ_mem_data, ↓reduceIte,
        Function.update_of_ne (by decide : toyZ ≠ toyPhi),
        Function.update_of_ne (by decide : toyZ ≠ toyTheta)]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · funext w
          rcases w with ⟨w, hw⟩; rw [Digraph.mem_inNeighborSet_iff, toyDigraphPanelB_adj_iff] at hw
          have hw1 : w = toyW := by fin_cases w <;> revert hw <;> decide
          exact hcfg w (by subst hw1; decide)
        · exact hcfg toyTheta (by decide)
      · congr 1
        · funext w
          rcases w with ⟨w, hw⟩; rw [Digraph.mem_inNeighborSet_iff, toyDigraphPanelB_adj_iff] at hw
          have hw2 : w = toyTheta := by fin_cases w <;> revert hw <;> decide
          exact hcfg w (by subst hw2; decide)
        · exact hcfg toyPhi (by decide)
    · congr 1
      · funext w
        rcases w with ⟨w, hw⟩; rw [Digraph.mem_inNeighborSet_iff, toyDigraphPanelB_adj_iff] at hw
        have hwm : w = toyTheta ∨ w = toyPhi := by fin_cases w <;> revert hw <;> decide
        exact hcfg w (by rcases hwm with rfl | rfl <;> decide)
      · exact hcfg toyY (by decide)
  · congr 1
    · funext w
      rcases w with ⟨w, hw⟩; rw [Digraph.mem_inNeighborSet_iff, toyDigraphPanelB_adj_iff] at hw
      have hw3 : w = toyPhi := by fin_cases w <;> revert hw <;> decide
      exact hcfg w (by subst hw3; decide)
    · exact hcfg toyZ (by decide)

private lemma toyPanelB_green_weight_pi2_eq {α : Fin 7 → Type*}
    (K : ∀ v : Fin 7, (∀ w : toyDigraphPanelB.inNeighborSet v, α w.1) → α v → ℝ)
    (x θAlt : ∀ v, α v) (tilde : ∀ (_ : toyPartition.parts) (v : Fin 7), α v) :
    moduleJointWeight toyDigraphPanelB K toyDataNodes toyPartition toyOrdering toyDecisionSetPi2
        toyGreenPart x θAlt tilde =
      let cfg := Function.update (Function.update x toyTheta (tilde toyGreenPart toyTheta))
        toyPhi (θAlt toyPhi)
      K toyTheta (fun w ↦ cfg w.1) (cfg toyTheta) *
        K toyPhi (fun w ↦ cfg w.1) (cfg toyPhi) *
        K toyY (fun w ↦ cfg w.1) (cfg toyY) *
        K toyZ (fun w ↦ cfg w.1) (cfg toyZ) := by
  have hsets := toyPi2_sets
  have hG := greenSets_toyPi2
  rw [moduleJointWeight_def, moduleActiveVars_toyPanelB_green,
    Finset.prod_insert (by decide : toyTheta ∉ ({toyPhi, toyY, toyZ} : Finset (Fin 7))),
    Finset.prod_insert (by decide : toyPhi ∉ ({toyY, toyZ} : Finset (Fin 7))),
    Finset.prod_pair (by decide : toyY ≠ toyZ), ← mul_assoc, ← mul_assoc]
  have hcfg : ∀ v ∈ ({toyW, toyTheta, toyPhi, toyY, toyZ} : Finset (Fin 7)),
      moduleConfig toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyDecisionSetPi2
        toyGreenPart x θAlt tilde v =
      Function.update (Function.update x toyTheta (tilde toyGreenPart toyTheta)) toyPhi
        (θAlt toyPhi) v := by
    intro v hv
    rw [moduleConfig_of_empty_cond _ _ _ _ _ hG.2, hsets.2.2.2.2.2.2, hG.1]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · simp only [toyW_mem_data, ↓reduceIte,
        Function.update_of_ne (by decide : toyW ≠ toyPhi),
        Function.update_of_ne (by decide : toyW ≠ toyTheta)]
    · simp only [toyTheta_notMem_data, ↓reduceIte, Finset.mem_singleton,
        show (toyTheta : Fin 7) ≠ toyPhi by decide,
        Function.update_of_ne (by decide : toyTheta ≠ toyPhi), Function.update_self]
    · simp only [toyPhi_notMem_data, ↓reduceIte, Finset.mem_singleton, Function.update_self]
    · simp only [toyY_mem_data, ↓reduceIte,
        Function.update_of_ne (by decide : toyY ≠ toyPhi),
        Function.update_of_ne (by decide : toyY ≠ toyTheta)]
    · simp only [toyZ_mem_data, ↓reduceIte,
        Function.update_of_ne (by decide : toyZ ≠ toyPhi),
        Function.update_of_ne (by decide : toyZ ≠ toyTheta)]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · funext w
          rcases w with ⟨w, hw⟩; rw [Digraph.mem_inNeighborSet_iff, toyDigraphPanelB_adj_iff] at hw
          have hw1 : w = toyW := by fin_cases w <;> revert hw <;> decide
          exact hcfg w (by subst hw1; decide)
        · exact hcfg toyTheta (by decide)
      · congr 1
        · funext w
          rcases w with ⟨w, hw⟩; rw [Digraph.mem_inNeighborSet_iff, toyDigraphPanelB_adj_iff] at hw
          have hw2 : w = toyTheta := by fin_cases w <;> revert hw <;> decide
          exact hcfg w (by subst hw2; decide)
        · exact hcfg toyPhi (by decide)
    · congr 1
      · funext w
        rcases w with ⟨w, hw⟩; rw [Digraph.mem_inNeighborSet_iff, toyDigraphPanelB_adj_iff] at hw
        have hwm : w = toyTheta ∨ w = toyPhi := by fin_cases w <;> revert hw <;> decide
        exact hcfg w (by rcases hwm with rfl | rfl <;> decide)
      · exact hcfg toyY (by decide)
  · congr 1
    · funext w
      rcases w with ⟨w, hw⟩; rw [Digraph.mem_inNeighborSet_iff, toyDigraphPanelB_adj_iff] at hw
      have hw3 : w = toyPhi := by fin_cases w <;> revert hw <;> decide
      exact hcfg w (by subst hw3; decide)
    · exact hcfg toyZ (by decide)

/-- **Equation `(6)` (`cut_pos_1`, `main.tex:294`)**: for any measurable state spaces `α v`
and reference measures `μ v`, evaluating `tildeCutPosteriorDensity` at `toyDecisionSetPi1` equals
`p(θ | W, X) * p(ψ | W) * p(ϕ | θ, W, Y, Z)`. -/
theorem tildeCutPosteriorDensity_toyPi1_eq {α : Fin 7 → Type*} [∀ v, MeasurableSpace (α v)]
    (μ : ∀ v, MeasureTheory.Measure (α v))
    (K : ∀ v : Fin 7, (∀ w : toyDigraphPanelB.inNeighborSet v, α w.1) → α v → ℝ)
    (tildePrior : ∀ v : Fin 7, α v → ℝ) (x θMain : ∀ v, α v) :
    tildeCutPosteriorDensity toyDigraphPanelB μ K toyDataNodes toyPartition toyOrdering
        toyDecisionSetPi1 tildePrior x θMain =
      toyRedThetaPosterior μ K x (θMain toyTheta) *
        toyBluePsiPosterior μ K x (θMain toyPsi) *
        toyGreenPhiPosteriorPi1 μ K x (θMain toyTheta) (θMain toyPhi) := by
  classical
  have hsets := toyPi1_sets
  have hG := greenSets_toyPi1
  rw [tildeCutPosteriorDensity_def,
    isolatedParamDensity_eq_one_of_eq_empty _ _ _ _ _ _ isolatedParams_toyDigraphPanelB, one_mul]
  have hnot : ∀ p : toyPartition.parts × Fin 7,
      p ∉ allTildePairs toyDigraphPanelB toyDataNodes toyPartition toyOrdering
        toyDecisionSetPi1 := by
    intro p hp; rw [allTildePairs_toyPi1] at hp; exact Finset.notMem_empty _ hp
  have : IsEmpty ↑(allTildePairs toyDigraphPanelB toyDataNodes toyPartition toyOrdering
      toyDecisionSetPi1) := ⟨fun p ↦ False.elim (hnot p.1 p.2)⟩
  let t₀ : ∀ p : allTildePairs toyDigraphPanelB toyDataNodes toyPartition toyOrdering
      toyDecisionSetPi1, α p.1.2 := isEmptyElim
  rw [integral_pi_isEmpty (ι := allTildePairs toyDigraphPanelB toyDataNodes toyPartition toyOrdering
    toyDecisionSetPi1) (fun p ↦ μ p.1.2) _ t₀]
  have hprod_empty : (∏ p : allTildePairs toyDigraphPanelB toyDataNodes toyPartition toyOrdering
      toyDecisionSetPi1, tildePrior p.1.2 (t₀ p)) = 1 :=
    Finset.prod_eq_one fun p _ ↦ False.elim (hnot p.1 p.2)
  rw [hprod_empty, mul_one]
  let partsSet : Finset toyPartition.parts := {toyRedPart, toyGreenPart, toyBluePart}
  have hparts_univ : (Finset.univ : Finset toyPartition.parts) = partsSet := by
    ext B
    simp only [partsSet, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact toyPart_cases B
  change ((Finset.univ : Finset toyPartition.parts).prod _) = _
  rw [hparts_univ, Finset.prod_insert (by simp [toyRedPart_ne_green, toyRedPart_ne_blue]),
    Finset.prod_pair toyBluePart_ne_green.symm,
    toyPanelB_red_condDensity_eq μ K x θMain _ _ hsets.1 hsets.2.1 hsets.2.2.1,
    toyPanelB_blue_condDensity_eq μ K x θMain _ _ hsets.2.2.2.1 hsets.2.2.2.2.1
      hsets.2.2.2.2.2.1,
    mul_comm _ (toyBluePsiPosterior μ K x (θMain toyPsi)), ← mul_assoc]
  let c₀ := K toyTheta (fun w ↦ Function.update x toyTheta (θMain toyTheta) w.1) (θMain toyTheta)
  by_cases hc₀ : c₀ = 0
  · have hred_zero : toyRedThetaPosterior μ K x (θMain toyTheta) = 0 := by
      dsimp only [toyRedThetaPosterior]
      have hc₀' : K toyTheta (fun w ↦ Function.update x toyTheta (θMain toyTheta) w.1)
          (θMain toyTheta) = 0 := hc₀
      simp [Function.update_self, hc₀']
    simp [hred_zero]
  · have hc₀_ne : c₀ ≠ 0 := hc₀
    congr 1
    rw [moduleCondDensity_def]
    have hne : (moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
        toyDecisionSetPi1 toyGreenPart).Nonempty := by
      rw [hsets.2.2.2.2.2.2]; exact Finset.singleton_nonempty _
    have hfree : moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
        toyDecisionSetPi1 toyGreenPart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition
        toyOrdering toyDecisionSetPi1 toyGreenPart = {toyPhi} := by
      rw [hsets.2.2.2.2.2.2, hG.1, Finset.union_empty]
    simp only [hne, ↓reduceIte]
    let tilde₀ : ∀ (_ : toyPartition.parts) (v : Fin 7), α v := fun B v ↦
      if h : (B, v) ∈ allTildePairs toyDigraphPanelB toyDataNodes toyPartition toyOrdering
        toyDecisionSetPi1 then t₀ ⟨(B, v), h⟩ else θMain v
    have htheta_eq : ∀ ph : α toyPhi,
        let cfg := Function.update (Function.update x toyTheta (θMain toyTheta)) toyPhi ph
        K toyTheta (fun w ↦ cfg w.1) (cfg toyTheta) = c₀ := by
      intro ph
      dsimp only [c₀]
      congr 1
      funext w
      rcases w with ⟨w, hw⟩; rw [Digraph.mem_inNeighborSet_iff, toyDigraphPanelB_adj_iff] at hw
      have hw1 : w = toyW := by fin_cases w <;> revert hw <;> decide
      subst hw1
      simp [Function.update_of_ne (by decide : toyW ≠ toyPhi)]
    have hnum_eq :
        moduleJointWeight toyDigraphPanelB K toyDataNodes toyPartition toyOrdering
            toyDecisionSetPi1 toyGreenPart x θMain tilde₀ =
          c₀ *
            (K toyPhi (fun w ↦ (Function.update (Function.update x toyTheta (θMain toyTheta))
              toyPhi (θMain toyPhi)) w.1) (θMain toyPhi) *
            K toyY (fun w ↦ (Function.update (Function.update x toyTheta (θMain toyTheta)) toyPhi
              (θMain toyPhi)) w.1) (x toyY) *
            K toyZ (fun w ↦ (Function.update (Function.update x toyTheta (θMain toyTheta)) toyPhi
              (θMain toyPhi)) w.1) (x toyZ)) := by
      rw [toyPanelB_green_weight_pi1_eq]
      dsimp only
      rw [htheta_eq (θMain toyPhi), Function.update_self,
        Function.update_of_ne (by decide : toyY ≠ toyPhi),
        Function.update_of_ne (by decide : toyY ≠ toyTheta),
        Function.update_of_ne (by decide : toyZ ≠ toyPhi),
        Function.update_of_ne (by decide : toyZ ≠ toyTheta)]
      ring
    have hden_eq :
        (∫ u : (∀ v : ↥(moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
            toyDecisionSetPi1 toyGreenPart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes
            toyPartition toyOrdering toyDecisionSetPi1 toyGreenPart), α v.1),
          moduleJointWeight toyDigraphPanelB K toyDataNodes toyPartition toyOrdering
            toyDecisionSetPi1 toyGreenPart x
            (fun v ↦ if h : v ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition
                toyOrdering toyDecisionSetPi1 toyGreenPart ∪ moduleTildeSet toyDigraphPanelB
                toyDataNodes toyPartition toyOrdering toyDecisionSetPi1 toyGreenPart then u ⟨v, h⟩
                else θMain v)
            (fun B₀ v ↦ if h : B₀ = toyGreenPart ∧ v ∈ moduleUpdateSet toyDigraphPanelB
                toyDataNodes toyPartition toyOrdering toyDecisionSetPi1 toyGreenPart ∪
                moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
                toyDecisionSetPi1 toyGreenPart then u ⟨v, h.2⟩
                else tilde₀ B₀ v)
          ∂(MeasureTheory.Measure.pi fun v ↦ μ v.1)) =
        c₀ * ∫ ph : α toyPhi,
          (let cfg := Function.update (Function.update x toyTheta (θMain toyTheta)) toyPhi ph
           K toyPhi (fun w ↦ cfg w.1) (cfg toyPhi) * K toyY (fun w ↦ cfg w.1) (cfg toyY) *
             K toyZ (fun w ↦ cfg w.1) (cfg toyZ))
          ∂(μ toyPhi) := by
      rw [← MeasureTheory.integral_const_mul c₀]
      refine integral_pi_singleton μ hfree _ _ fun ph u hu ↦ ?_
      rw [toyPanelB_green_weight_pi1_eq]
      have hφmem : toyPhi ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
          toyDecisionSetPi1 toyGreenPart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition
          toyOrdering toyDecisionSetPi1 toyGreenPart := by
        rw [hfree]; exact Finset.mem_singleton_self _
      have hθnmem : toyTheta ∉ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition
          toyOrdering toyDecisionSetPi1 toyGreenPart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes
          toyPartition toyOrdering toyDecisionSetPi1 toyGreenPart := by
        rw [hfree]; decide
      have hu' : u ⟨toyPhi, hφmem⟩ = ph := hu
      simp only [hφmem, hθnmem, ↓reduceDIte, hu']
      rw [htheta_eq ph]
      ring
    rw [hnum_eq, hden_eq]
    dsimp only [toyGreenPhiPosteriorPi1]
    simp only [Function.update_self,
      Function.update_of_ne (by decide : toyY ≠ toyPhi),
      Function.update_of_ne (by decide : toyY ≠ toyTheta),
      Function.update_of_ne (by decide : toyZ ≠ toyPhi),
      Function.update_of_ne (by decide : toyZ ≠ toyTheta)]
    let S := ∫ ph : α toyPhi,
      K toyPhi (fun w ↦ (Function.update (Function.update x toyTheta (θMain toyTheta)) toyPhi ph)
          w.1) ph *
        K toyY (fun w ↦ (Function.update (Function.update x toyTheta (θMain toyTheta)) toyPhi ph)
          w.1) (x toyY) *
        K toyZ (fun w ↦ (Function.update (Function.update x toyTheta (θMain toyTheta)) toyPhi ph)
          w.1) (x toyZ)
      ∂(μ toyPhi)
    change (if c₀ * S = 0 then 0 else _) = (if S = 0 then 0 else _)
    by_cases hs : S = 0
    · simp [hs]
    · have hmul : c₀ * S ≠ 0 := mul_ne_zero hc₀_ne hs
      simp [hs, hmul, mul_div_mul_left _ _ hc₀_ne]

/-- **Equation `(7)` (`cut_pos_2`, `main.tex:295`)**: for any measurable state spaces `α v`
and `σ`-finite reference measures `μ v`, evaluating `tildeCutPosteriorDensity` at
`toyDecisionSetPi2` equals
`p(θ | W, X) * p(ψ | W) * ∫ t, p(t, ϕ | W, Y, Z) * π(t) dμ(t)`. -/
theorem tildeCutPosteriorDensity_toyPi2_eq {α : Fin 7 → Type*} [∀ v, MeasurableSpace (α v)]
    (μ : ∀ v, MeasureTheory.Measure (α v)) [∀ v, MeasureTheory.SigmaFinite (μ v)]
    (K : ∀ v : Fin 7, (∀ w : toyDigraphPanelB.inNeighborSet v, α w.1) → α v → ℝ)
    (tildePrior : ∀ v : Fin 7, α v → ℝ) (x θMain : ∀ v, α v) :
    tildeCutPosteriorDensity toyDigraphPanelB μ K toyDataNodes toyPartition toyOrdering
        toyDecisionSetPi2 tildePrior x θMain =
      toyRedThetaPosterior μ K x (θMain toyTheta) *
        toyBluePsiPosterior μ K x (θMain toyPsi) *
        ∫ t : α toyTheta, toyGreenThetaPhiPosteriorPi2 μ K x t (θMain toyPhi) *
          tildePrior toyTheta t ∂(μ toyTheta) := by
  classical
  have hsets := toyPi2_sets
  have hG := greenSets_toyPi2
  rw [tildeCutPosteriorDensity_def,
    isolatedParamDensity_eq_one_of_eq_empty _ _ _ _ _ _ isolatedParams_toyDigraphPanelB, one_mul]
  let partsSet : Finset toyPartition.parts := {toyRedPart, toyGreenPart, toyBluePart}
  have hparts_univ : (Finset.univ : Finset toyPartition.parts) = partsSet := by
    ext B
    simp only [partsSet, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact toyPart_cases B
  have hp0 : (toyGreenPart, toyTheta) ∈ allTildePairs toyDigraphPanelB toyDataNodes toyPartition
      toyOrdering toyDecisionSetPi2 := by
    rw [allTildePairs_toyPi2]; exact Finset.mem_singleton_self _
  rw [← MeasureTheory.integral_const_mul]
  refine integral_pi_singleton (V := toyPartition.parts × Fin 7) (α := fun p ↦ α p.2)
    (fun p ↦ μ p.2) allTildePairs_toyPi2 _ _ fun t u hu ↦ ?_
  have hprod_t :
      (∏ p : allTildePairs toyDigraphPanelB toyDataNodes toyPartition toyOrdering
        toyDecisionSetPi2, tildePrior p.1.2 (u p)) = tildePrior toyTheta t := by
    let p₀ : allTildePairs toyDigraphPanelB toyDataNodes toyPartition toyOrdering
        toyDecisionSetPi2 := ⟨(toyGreenPart, toyTheta), hp0⟩
    have huniq : ∀ p : allTildePairs toyDigraphPanelB toyDataNodes toyPartition toyOrdering
        toyDecisionSetPi2, p = p₀ := fun p ↦ Subtype.ext
      (Finset.mem_singleton.mp ((Finset.ext_iff.mp allTildePairs_toyPi2 p.1).mp p.2))
    rw [Fintype.prod_eq_single p₀ (fun p hp ↦ absurd (huniq p) hp)]
    have hu' : u p₀ = t := hu
    rw [hu']
  rw [hprod_t]
  change (Finset.univ : Finset toyPartition.parts).prod _ * tildePrior toyTheta t = _
  rw [hparts_univ, Finset.prod_insert (by simp [toyRedPart_ne_green, toyRedPart_ne_blue]),
    Finset.prod_pair toyBluePart_ne_green.symm]
  rw [toyPanelB_red_condDensity_eq μ K x θMain _ _ hsets.1 hsets.2.1 hsets.2.2.1]
  rw [toyPanelB_blue_condDensity_eq μ K x θMain _ _ hsets.2.2.2.1 hsets.2.2.2.2.1
    hsets.2.2.2.2.2.1]
  have hgreen_eq :
      moduleCondDensity toyDigraphPanelB μ K toyDataNodes toyPartition toyOrdering toyDecisionSetPi2
        toyGreenPart x θMain (fun B v ↦ if h : (B, v) ∈ allTildePairs toyDigraphPanelB
          toyDataNodes toyPartition toyOrdering toyDecisionSetPi2 then u ⟨(B, v), h⟩
          else θMain v) =
        toyGreenThetaPhiPosteriorPi2 μ K x t (θMain toyPhi) := by
    rw [moduleCondDensity_def]
    have hne : (moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
        toyDecisionSetPi2 toyGreenPart).Nonempty := by
      rw [hsets.2.2.2.2.2.2]; exact Finset.singleton_nonempty _
    have hfree : moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
        toyDecisionSetPi2 toyGreenPart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes
        toyPartition toyOrdering toyDecisionSetPi2 toyGreenPart = {toyPhi} ∪ {toyTheta} := by
      rw [hsets.2.2.2.2.2.2, hG.1]
    simp only [hne, ↓reduceIte]
    have hval_t : (if h : (toyGreenPart, toyTheta) ∈ allTildePairs toyDigraphPanelB toyDataNodes
        toyPartition toyOrdering toyDecisionSetPi2 then u ⟨(toyGreenPart, toyTheta), h⟩
        else θMain toyTheta) = t := by
      rw [dite_eq_left hp0]; exact hu
    have hnum_eq :
        moduleJointWeight toyDigraphPanelB K toyDataNodes toyPartition toyOrdering
            toyDecisionSetPi2 toyGreenPart x θMain (fun B v ↦ if h : (B, v) ∈ allTildePairs
              toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyDecisionSetPi2 then
              u ⟨(B, v), h⟩ else θMain v) =
          let cfg := Function.update (Function.update x toyTheta t) toyPhi (θMain toyPhi)
          K toyTheta (fun w ↦ cfg w.1) (cfg toyTheta) *
            K toyPhi (fun w ↦ cfg w.1) (cfg toyPhi) *
            K toyY (fun w ↦ cfg w.1) (cfg toyY) *
            K toyZ (fun w ↦ cfg w.1) (cfg toyZ) := by
      rw [toyPanelB_green_weight_pi2_eq, hval_t]
    have hden_eq :
        (∫ v : (∀ w : ↥(moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
            toyDecisionSetPi2 toyGreenPart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes
            toyPartition toyOrdering toyDecisionSetPi2 toyGreenPart), α w.1),
          moduleJointWeight toyDigraphPanelB K toyDataNodes toyPartition toyOrdering
            toyDecisionSetPi2 toyGreenPart x
            (fun z ↦ if h : z ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition
                toyOrdering toyDecisionSetPi2 toyGreenPart ∪ moduleTildeSet toyDigraphPanelB
                toyDataNodes toyPartition toyOrdering toyDecisionSetPi2 toyGreenPart then v ⟨z, h⟩
                else θMain z)
            (fun B₀ z ↦ if h : B₀ = toyGreenPart ∧ z ∈ moduleUpdateSet toyDigraphPanelB
                toyDataNodes toyPartition toyOrdering toyDecisionSetPi2 toyGreenPart ∪
                moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
                toyDecisionSetPi2 toyGreenPart then v ⟨z, h.2⟩
                else if h2 : (B₀, z) ∈ allTildePairs toyDigraphPanelB toyDataNodes
                  toyPartition toyOrdering toyDecisionSetPi2 then u ⟨(B₀, z), h2⟩
                  else θMain z)
          ∂(MeasureTheory.Measure.pi fun w ↦ μ w.1)) =
        ∫ p : α toyTheta × α toyPhi,
          (let cfg := Function.update (Function.update x toyTheta p.1) toyPhi p.2
           K toyTheta (fun w ↦ cfg w.1) (cfg toyTheta) *
             K toyPhi (fun w ↦ cfg w.1) (cfg toyPhi) *
             K toyY (fun w ↦ cfg w.1) (cfg toyY) *
             K toyZ (fun w ↦ cfg w.1) (cfg toyZ))
          ∂((μ toyTheta).prod (μ toyPhi)) := by
      refine integral_pi_pair μ (by decide : toyPhi ≠ toyTheta) hfree _ _
        fun p v hvθ hvφ ↦ ?_
      rw [toyPanelB_green_weight_pi2_eq]
      have hφmem : toyPhi ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
          toyDecisionSetPi2 toyGreenPart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes
          toyPartition toyOrdering toyDecisionSetPi2 toyGreenPart :=
        hfree ▸ Finset.mem_union_left _ (Finset.mem_singleton_self _)
      have hθmem : toyTheta ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition
          toyOrdering toyDecisionSetPi2 toyGreenPart ∪ moduleTildeSet toyDigraphPanelB
          toyDataNodes toyPartition toyOrdering toyDecisionSetPi2 toyGreenPart :=
        hfree ▸ Finset.mem_union_right _ (Finset.mem_singleton_self _)
      have hvθ' : v ⟨toyTheta, hθmem⟩ = p.1 := hvθ
      have hvφ' : v ⟨toyPhi, hφmem⟩ = p.2 := hvφ
      simp only [true_and, hθmem, hφmem, ↓reduceDIte, hvθ', hvφ']
    rw [hnum_eq, hden_eq]
    rfl
  rw [hgreen_eq]
  ring

end EquationsCutPos1AndCutPos2

section BooleanCPTWitness

/-- A genuine Boolean CPT family on `toyDigraphPanelB` (`0:ψ, 1:W, 2:θ, 3:ϕ, 4:X, 5:Y, 6:Z`),
where `p(ϕ = true | θ = true) = 3/4` vs `p(ϕ = true | θ = false) = 1/4` and
`p(X = true | θ = true) = 4/5`. -/
noncomputable def toyBoolCPT (v : Fin 7)
    (pa : ∀ _ : toyDigraphPanelB.inNeighborSet v, Bool) (val : Bool) : ℝ :=
  if h3 : v = toyPhi then
    if pa ⟨toyTheta, by rw [h3, Digraph.mem_inNeighborSet_iff, toyDigraphPanelB_adj_iff]; decide⟩
    then (if val then 3 / 4 else 1 / 4) else (if val then 1 / 4 else 3 / 4)
  else if h4 : v = toyX then
    if pa ⟨toyTheta, by rw [h4, Digraph.mem_inNeighborSet_iff, toyDigraphPanelB_adj_iff]; decide⟩
    then (if val then 4 / 5 else 1 / 5) else (if val then 1 / 5 else 4 / 5)
  else 1 / 2

/-- `toyBoolCPT` is a valid conditional probability table family on `toyDigraphPanelB`. -/
theorem isCondProbTableFamily_toyBoolCPT :
    ProbabilityTheory.IsCondProbTableFamily (α := fun _ ↦ Bool) toyDigraphPanelB toyBoolCPT := by
  rw [ProbabilityTheory.isCondProbTableFamily_iff]
  intro v pa
  refine ⟨fun b ↦ ?_, ?_⟩
  · by_cases h3 : v = toyPhi
    · subst h3; simp only [toyBoolCPT, ↓reduceDIte]; split_ifs <;> norm_num
    · by_cases h4 : v = toyX
      · subst h4; simp only [toyBoolCPT, h3, ↓reduceDIte]; split_ifs <;> norm_num
      · simp only [toyBoolCPT, h3, h4, ↓reduceDIte]; norm_num
  · rw [Fintype.sum_bool]
    by_cases h3 : v = toyPhi
    · subst h3
      simp only [toyBoolCPT, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
      by_cases hp : pa ⟨toyTheta, by
          rw [Digraph.mem_inNeighborSet_iff, toyDigraphPanelB_adj_iff]; decide⟩ = true
      · simp only [hp]; norm_num
      · simp only [hp]; norm_num
    · by_cases h4 : v = toyX
      · subst h4
        simp only [toyBoolCPT, h3, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
        by_cases hp : pa ⟨toyTheta, by
            rw [Digraph.mem_inNeighborSet_iff, toyDigraphPanelB_adj_iff]; decide⟩ = true
        · simp only [hp]; norm_num
        · simp only [hp]; norm_num
      · simp only [toyBoolCPT, h3, h4, ↓reduceDIte]; norm_num

/-- Uniform Boolean prior `π(θ̃) = 1/2` used to evaluate Equation `(7)` on `toyBoolCPT`. -/
noncomputable def toyUniformPrior (_ : Fin 7) (_ : Bool) : ℝ := 1 / 2

private lemma toyBool_red_eq :
    toyRedThetaPosterior (fun _ ↦ MeasureTheory.Measure.count) toyBoolCPT (fun _ ↦ true) true =
      4 / 5 := by
  dsimp only [toyRedThetaPosterior]
  rw [MeasureTheory.integral_count, Fintype.sum_bool]
  simp only [Function.update_self, Function.update_of_ne (by decide : toyX ≠ toyTheta),
    toyBoolCPT, ↓reduceDIte, show (toyX : Fin 7) ≠ toyPhi by decide,
    show (toyTheta : Fin 7) ≠ toyPhi by decide, show (toyTheta : Fin 7) ≠ toyX by decide,
    Bool.false_eq_true, ↓reduceIte]
  norm_num

private lemma toyBool_blue_eq :
    toyBluePsiPosterior (fun _ ↦ MeasureTheory.Measure.count) toyBoolCPT (fun _ ↦ true) true =
      1 / 2 := by
  dsimp only [toyBluePsiPosterior]
  rw [MeasureTheory.integral_count, Fintype.sum_bool]
  simp only [toyBoolCPT, show (toyPsi : Fin 7) ≠ toyPhi by decide,
    show (toyPsi : Fin 7) ≠ toyX by decide, show (toyW : Fin 7) ≠ toyPhi by decide,
    show (toyW : Fin 7) ≠ toyX by decide, ↓reduceDIte]
  norm_num

private lemma toyBool_green_pi1_eq :
    toyGreenPhiPosteriorPi1 (fun _ ↦ MeasureTheory.Measure.count) toyBoolCPT (fun _ ↦ true)
        true true = 3 / 4 := by
  dsimp only [toyGreenPhiPosteriorPi1]
  rw [MeasureTheory.integral_count, Fintype.sum_bool]
  simp only [Function.update_self,
    Function.update_of_ne (by decide : toyTheta ≠ toyPhi),
    toyBoolCPT, ↓reduceDIte, show (toyY : Fin 7) ≠ toyPhi by decide,
    show (toyY : Fin 7) ≠ toyX by decide, show (toyZ : Fin 7) ≠ toyPhi by decide,
    show (toyZ : Fin 7) ≠ toyX by decide]
  norm_num

private lemma toyBool_green_pi2_sum_eq :
    (∫ t : Bool, toyGreenThetaPhiPosteriorPi2 (fun _ ↦ MeasureTheory.Measure.count) toyBoolCPT
        (fun _ ↦ true) t true * toyUniformPrior toyTheta t ∂MeasureTheory.Measure.count) =
      1 / 4 := by
  rw [MeasureTheory.integral_count]
  dsimp only [toyGreenThetaPhiPosteriorPi2, toyUniformPrior]
  rw [integral_prod_count, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Function.update_self,
    Function.update_of_ne (by decide : toyTheta ≠ toyPhi),
    toyBoolCPT, ↓reduceDIte, show (toyTheta : Fin 7) ≠ toyPhi by decide,
    show (toyTheta : Fin 7) ≠ toyX by decide, show (toyY : Fin 7) ≠ toyPhi by decide,
    show (toyY : Fin 7) ≠ toyX by decide, show (toyZ : Fin 7) ≠ toyPhi by decide,
    show (toyZ : Fin 7) ≠ toyX by decide]
  norm_num

/-- **Strict separation of `π₁` and `π₂`** (`main.tex:294-295`): on `toyBoolCPT` at all-`true`
data/parameters, `π₁` evaluates to `3/10` while `π₂` evaluates to `1/10`. -/
theorem tildeCutPosteriorDensity_toyPi1_ne_toyPi2 :
    tildeCutPosteriorDensity toyDigraphPanelB (fun _ ↦ MeasureTheory.Measure.count) toyBoolCPT
        toyDataNodes toyPartition toyOrdering toyDecisionSetPi1 toyUniformPrior (fun _ ↦ true)
        (fun _ ↦ true) = 3 / 10 ∧
      tildeCutPosteriorDensity toyDigraphPanelB (fun _ ↦ MeasureTheory.Measure.count) toyBoolCPT
        toyDataNodes toyPartition toyOrdering toyDecisionSetPi2 toyUniformPrior (fun _ ↦ true)
        (fun _ ↦ true) = 1 / 10 ∧
      tildeCutPosteriorDensity toyDigraphPanelB (fun _ ↦ MeasureTheory.Measure.count) toyBoolCPT
        toyDataNodes toyPartition toyOrdering toyDecisionSetPi1 toyUniformPrior (fun _ ↦ true)
        (fun _ ↦ true) ≠
      tildeCutPosteriorDensity toyDigraphPanelB (fun _ ↦ MeasureTheory.Measure.count) toyBoolCPT
        toyDataNodes toyPartition toyOrdering toyDecisionSetPi2 toyUniformPrior (fun _ ↦ true)
        (fun _ ↦ true) := by
  have h1 : tildeCutPosteriorDensity toyDigraphPanelB (fun _ ↦ MeasureTheory.Measure.count)
      toyBoolCPT toyDataNodes toyPartition toyOrdering toyDecisionSetPi1 toyUniformPrior
      (fun _ ↦ true) (fun _ ↦ true) = 3 / 10 := by
    rw [tildeCutPosteriorDensity_toyPi1_eq,
      toyBool_red_eq, toyBool_blue_eq, toyBool_green_pi1_eq]
    norm_num
  have h2 : tildeCutPosteriorDensity toyDigraphPanelB (fun _ ↦ MeasureTheory.Measure.count)
      toyBoolCPT toyDataNodes toyPartition toyOrdering toyDecisionSetPi2 toyUniformPrior
      (fun _ ↦ true) (fun _ ↦ true) = 1 / 10 := by
    rw [tildeCutPosteriorDensity_toyPi2_eq, toyBool_red_eq, toyBool_blue_eq,
      toyBool_green_pi2_sum_eq]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

end BooleanCPTWitness

end Papers.arxiv_2311_05248
