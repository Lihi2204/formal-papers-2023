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

/-!
# Running Example: Equations `(3)`–`(4)` and Separating Boolean CPT Witness

This module formalizes equations `(3)` and `(4)` (`\label{cut_pos_1}`, `\label{cut_pos_2}`,
`main.tex:294-295`) and exhibits a concrete Boolean conditional probability table witness on
`toyDigraphPanelB` separating the cut-posteriors `π₁` and `π₂` of Tianjin Li, *A General Space
of Belief Updates for Model Misspecification in Bayesian Networks* (`arXiv:2311.05248v1`).

## Main declarations

- `Papers.«arxiv-2311.05248».toyRedThetaPosterior`,
  `Papers.«arxiv-2311.05248».toyBluePsiPosterior`,
  `Papers.«arxiv-2311.05248».toyGreenPhiPosteriorPi1`,
  `Papers.«arxiv-2311.05248».toyGreenThetaPhiPosteriorPi2`: explicit normalized module factors
  for Red, Blue, and Green (`main.tex:290-295`).
- `Papers.«arxiv-2311.05248».tildeCutPosteriorDensity_toyPi1_eq`,
  `Papers.«arxiv-2311.05248».tildeCutPosteriorDensity_toyPi2_eq`: exact evaluation of equations
  `cut_pos_1` and `cut_pos_2` (`main.tex:294-295`).
- `Papers.«arxiv-2311.05248».toyBoolCPT`,
  `Papers.«arxiv-2311.05248».isCondProbTableFamily_toyBoolCPT`,
  `Papers.«arxiv-2311.05248».tildeCutPosteriorDensity_toyPi1_ne_toyPi2`: non-degenerate Boolean
  CPT family giving `π₁ = 3/10` and `π₂ = 1/10`.

## Source correspondence

- `main.tex` (`arXiv:2311.05248v1`):
  - Module factors (`main.tex:290-293`): `toyRedThetaPosterior`, `toyBluePsiPosterior`,
    `toyGreenPhiPosteriorPi1`, `toyGreenThetaPhiPosteriorPi2`
  - Equation `(3)` (`\label{cut_pos_1}`, `main.tex:294`):
    `tildeCutPosteriorDensity_toyPi1_eq`
  - Equation `(4)` (`\label{cut_pos_2}`, `main.tex:295`):
    `tildeCutPosteriorDensity_toyPi2_eq`

## Formalization notes

See `Papers/arxiv-2311.05248/ToyExample.lean` and `Papers/arxiv-2311.05248/ToyDecisions.lean` for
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

private def piSingletonEquiv {V : Type*} {α : V → Type*}
    (s : Finset V) (a₀ : V) (hs : s = {a₀}) :
    α a₀ ≃ ∀ v : s, α v.1 where
  toFun a v :=
    have hv : v.1 = a₀ := Finset.mem_singleton.mp (hs ▸ v.2)
    hv.symm ▸ a
  invFun f := f ⟨a₀, hs ▸ Finset.mem_singleton_self a₀⟩
  left_inv _ := by subst hs; rfl
  right_inv f := funext fun ⟨v, hv⟩ ↦ by
    subst hs
    rcases Finset.mem_singleton.mp hv with rfl
    rfl

private lemma piSingletonEquiv_apply {V : Type*} {α : V → Type*}
    {s : Finset V} {a₀ : V} (hs : s = {a₀}) (a : α a₀) (ha : a₀ ∈ s) :
    piSingletonEquiv s a₀ hs a ⟨a₀, ha⟩ = a := by
  subst hs; simp [piSingletonEquiv]

private def piPairEquiv {V : Type*} [DecidableEq V] {α : V → Type*}
    {a b : V} (hab : a ≠ b) (s : Finset V) (hs : s = {a, b}) :
    α a × α b ≃ ∀ v : s, α v.1 where
  toFun p v :=
    if h : v.1 = a then h ▸ p.1
    else
      have hb : v.1 = b := by
        have hv : v.1 ∈ ({a, b} : Finset V) := hs ▸ v.2
        exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hv).resolve_left h)
      hb ▸ p.2
  invFun f :=
    (f ⟨a, hs ▸ Finset.mem_insert_self a {b}⟩,
      f ⟨b, hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩)
  left_inv p := by
    subst hs
    exact Prod.ext (by simp) (by simp [hab.symm])
  right_inv f := funext fun ⟨v, hv⟩ ↦ by
    subst hs
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · simp
    · rcases Finset.mem_singleton.mp hv' with rfl
      simp [hab.symm]

private lemma piPairEquiv_apply_left {V : Type*} [DecidableEq V] {α : V → Type*}
    {a b : V} (hab : a ≠ b) {s : Finset V} (hs : s = {a, b}) (p : α a × α b)
    (ha : a ∈ s) :
    piPairEquiv hab s hs p ⟨a, ha⟩ = p.1 := by
  subst hs; simp [piPairEquiv]

private lemma piPairEquiv_apply_right {V : Type*} [DecidableEq V] {α : V → Type*}
    {a b : V} (hab : a ≠ b) {s : Finset V} (hs : s = {a, b}) (p : α a × α b)
    (hb : b ∈ s) :
    piPairEquiv hab s hs p ⟨b, hb⟩ = p.2 := by
  subst hs; simp [piPairEquiv, hab.symm]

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
noncomputable def toyRedThetaPosterior {α : Fin 7 → Type*} [∀ v, Fintype (α v)]
    (K : ∀ v : Fin 7, (∀ w : toyDigraphPanelB.inNeighborSet v, α w.1) → α v → ℝ)
    (x : ∀ v, α v) (a : α toyTheta) : ℝ :=
  let weight : α toyTheta → ℝ := fun t ↦
    let cfg := Function.update x toyTheta t
    K toyTheta (fun w ↦ cfg w.1) (cfg toyTheta) * K toyX (fun w ↦ cfg w.1) (cfg toyX)
  let den := ∑ t : α toyTheta, weight t
  if den = 0 then 0 else weight a / den

/-- Explicit normalized Blue module factor `p(ψ | W)` (`main.tex:292, 294-295`). -/
noncomputable def toyBluePsiPosterior {α : Fin 7 → Type*} [∀ v, Fintype (α v)]
    (K : ∀ v : Fin 7, (∀ w : toyDigraphPanelB.inNeighborSet v, α w.1) → α v → ℝ)
    (x : ∀ v, α v) (a : α toyPsi) : ℝ :=
  let weight : α toyPsi → ℝ := fun p ↦
    let cfg := Function.update x toyPsi p
    K toyPsi (fun w ↦ cfg w.1) (cfg toyPsi) * K toyW (fun w ↦ cfg w.1) (cfg toyW)
  let den := ∑ p : α toyPsi, weight p
  if den = 0 then 0 else weight a / den

/-- Explicit normalized Green module factor `p(ϕ | θ, W, Y, Z)` for `π₁`
(`main.tex:290, 294`). -/
noncomputable def toyGreenPhiPosteriorPi1 {α : Fin 7 → Type*} [∀ v, Fintype (α v)]
    (K : ∀ v : Fin 7, (∀ w : toyDigraphPanelB.inNeighborSet v, α w.1) → α v → ℝ)
    (x : ∀ v, α v) (a : α toyTheta) (b : α toyPhi) : ℝ :=
  let weight : α toyPhi → ℝ := fun ph ↦
    let cfg := Function.update (Function.update x toyTheta a) toyPhi ph
    K toyPhi (fun w ↦ cfg w.1) (cfg toyPhi) *
      K toyY (fun w ↦ cfg w.1) (cfg toyY) *
      K toyZ (fun w ↦ cfg w.1) (cfg toyZ)
  let den := ∑ ph : α toyPhi, weight ph
  if den = 0 then 0 else weight b / den

/-- Explicit normalized Green module factor `p(θ̃, ϕ | W, Y, Z)` for `π₂`
(`main.tex:290, 295`). -/
noncomputable def toyGreenThetaPhiPosteriorPi2 {α : Fin 7 → Type*} [∀ v, Fintype (α v)]
    (K : ∀ v : Fin 7, (∀ w : toyDigraphPanelB.inNeighborSet v, α w.1) → α v → ℝ)
    (x : ∀ v, α v) (a : α toyTheta) (b : α toyPhi) : ℝ :=
  let weight : α toyTheta × α toyPhi → ℝ := fun p ↦
    let cfg := Function.update (Function.update x toyTheta p.1) toyPhi p.2
    K toyTheta (fun w ↦ cfg w.1) (cfg toyTheta) *
      K toyPhi (fun w ↦ cfg w.1) (cfg toyPhi) *
      K toyY (fun w ↦ cfg w.1) (cfg toyY) *
      K toyZ (fun w ↦ cfg w.1) (cfg toyZ)
  let den := ∑ p : α toyTheta × α toyPhi, weight p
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

private lemma toyPanelB_red_condDensity_eq {α : Fin 7 → Type*} [∀ v, Fintype (α v)]
    (K : ∀ v : Fin 7, (∀ w : toyDigraphPanelB.inNeighborSet v, α w.1) → α v → ℝ)
    (x θMain : ∀ v, α v) (tilde : ∀ (_ : toyPartition.parts) (v : Fin 7), α v)
    (𝒟 : DecisionSet toyDigraphPanelB toyDataNodes toyPartition)
    (hU : moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
      toyRedPart = {toyTheta})
    (hT : moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
      toyRedPart = ∅)
    (hC : moduleCondParams toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
      toyRedPart = ∅) :
    moduleCondDensity toyDigraphPanelB K toyDataNodes toyPartition toyOrdering 𝒟 toyRedPart x
        θMain tilde = toyRedThetaPosterior K x (θMain toyTheta) := by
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
      (∑ u : (∀ v : ↥(moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
          toyRedPart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
          toyRedPart), α v.1),
        moduleJointWeight toyDigraphPanelB K toyDataNodes toyPartition toyOrdering 𝒟 toyRedPart x
          (fun v ↦ if h : v ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition
              toyOrdering 𝒟 toyRedPart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition
              toyOrdering 𝒟 toyRedPart then u ⟨v, h⟩ else θMain v)
          (fun B₀ v ↦ if h : B₀ = toyRedPart ∧ v ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes
              toyPartition toyOrdering 𝒟 toyRedPart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes
              toyPartition toyOrdering 𝒟 toyRedPart then u ⟨v, h.2⟩ else tilde B₀ v)) =
      ∑ t : α toyTheta,
        let cfg := Function.update x toyTheta t
        K toyTheta (fun w ↦ cfg w.1) (cfg toyTheta) * K toyX (fun w ↦ cfg w.1) (cfg toyX) := by
    let e := piSingletonEquiv (α := α) (moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition
      toyOrdering 𝒟 toyRedPart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition
      toyOrdering 𝒟 toyRedPart) toyTheta hfree
    refine (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm.trans ?_
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [toyPanelB_red_weight_eq K x _ _ 𝒟 hU hT hC]
    have hθmem : toyTheta ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
        toyRedPart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
        toyRedPart := by
      rw [hfree]; exact Finset.mem_singleton_self _
    have hval : e t ⟨toyTheta, hθmem⟩ = t := piSingletonEquiv_apply hfree t hθmem
    simp only [hθmem, ↓reduceDIte, hval]
  rw [hden]
  rfl

private lemma toyPanelB_blue_condDensity_eq {α : Fin 7 → Type*} [∀ v, Fintype (α v)]
    (K : ∀ v : Fin 7, (∀ w : toyDigraphPanelB.inNeighborSet v, α w.1) → α v → ℝ)
    (x θMain : ∀ v, α v) (tilde : ∀ (_ : toyPartition.parts) (v : Fin 7), α v)
    (𝒟 : DecisionSet toyDigraphPanelB toyDataNodes toyPartition)
    (hU : moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
      toyBluePart = {toyPsi})
    (hT : moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
      toyBluePart = ∅)
    (hC : moduleCondParams toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
      toyBluePart = ∅) :
    moduleCondDensity toyDigraphPanelB K toyDataNodes toyPartition toyOrdering 𝒟 toyBluePart x
        θMain tilde = toyBluePsiPosterior K x (θMain toyPsi) := by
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
      (∑ u : (∀ v : ↥(moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
          toyBluePart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
          toyBluePart), α v.1),
        moduleJointWeight toyDigraphPanelB K toyDataNodes toyPartition toyOrdering 𝒟 toyBluePart x
          (fun v ↦ if h : v ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition
              toyOrdering 𝒟 toyBluePart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition
              toyOrdering 𝒟 toyBluePart then u ⟨v, h⟩ else θMain v)
          (fun B₀ v ↦ if h : B₀ = toyBluePart ∧ v ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes
              toyPartition toyOrdering 𝒟 toyBluePart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes
              toyPartition toyOrdering 𝒟 toyBluePart then u ⟨v, h.2⟩ else tilde B₀ v)) =
      ∑ p : α toyPsi,
        let cfg := Function.update x toyPsi p
        K toyPsi (fun w ↦ cfg w.1) (cfg toyPsi) * K toyW (fun w ↦ cfg w.1) (cfg toyW) := by
    let e := piSingletonEquiv (α := α) (moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition
      toyOrdering 𝒟 toyBluePart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition
      toyOrdering 𝒟 toyBluePart) toyPsi hfree
    refine (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm.trans ?_
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [toyPanelB_blue_weight_eq K x _ _ 𝒟 hU hT hC]
    have hψmem : toyPsi ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
        toyBluePart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering 𝒟
        toyBluePart := by
      rw [hfree]; exact Finset.mem_singleton_self _
    have hval : e p ⟨toyPsi, hψmem⟩ = p := piSingletonEquiv_apply hfree p hψmem
    simp only [hψmem, ↓reduceDIte, hval]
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

/-- **Equation `(3)` (`\label{cut_pos_1}`, `main.tex:294`)**: for any finite-state CPT family `K`
with nonzero conditional weight `K_θ(θ | W) ≠ 0`, evaluating `tildeCutPosteriorDensity` at
`toyDecisionSetPi1` equals `p(θ | W, X) * p(ψ | W) * p(ϕ | θ, W, Y, Z)`. -/
theorem tildeCutPosteriorDensity_toyPi1_eq {α : Fin 7 → Type*} [∀ v, Fintype (α v)]
    (K : ∀ v : Fin 7, (∀ w : toyDigraphPanelB.inNeighborSet v, α w.1) → α v → ℝ)
    (tildePrior : ∀ v : Fin 7, α v → ℝ) (x θMain : ∀ v, α v)
    (hKθ : let cfg := Function.update x toyTheta (θMain toyTheta)
      K toyTheta (fun w ↦ cfg w.1) (cfg toyTheta) ≠ 0) :
    tildeCutPosteriorDensity toyDigraphPanelB K toyDataNodes toyPartition toyOrdering
        toyDecisionSetPi1 tildePrior x θMain =
      toyRedThetaPosterior K x (θMain toyTheta) *
        toyBluePsiPosterior K x (θMain toyPsi) *
        toyGreenPhiPosteriorPi1 K x (θMain toyTheta) (θMain toyPhi) := by
  classical
  have hsets := toyPi1_sets
  have hG := greenSets_toyPi1
  rw [tildeCutPosteriorDensity_def,
    isolatedParamDensity_eq_one_of_eq_empty _ _ _ _ _ _ isolatedParams_toyDigraphPanelB, one_mul]
  have hnot : ∀ p : toyPartition.parts × Fin 7,
      p ∉ allTildePairs toyDigraphPanelB toyDataNodes toyPartition toyOrdering
        toyDecisionSetPi1 := by
    intro p hp; rw [allTildePairs_toyPi1] at hp; exact Finset.notMem_empty _ hp
  let t₀ : ∀ p : allTildePairs toyDigraphPanelB toyDataNodes toyPartition toyOrdering
      toyDecisionSetPi1, α p.1.2 := fun p ↦ False.elim (hnot p.1 p.2)
  have ht_uniq : ∀ t : ∀ p : allTildePairs toyDigraphPanelB toyDataNodes toyPartition toyOrdering
      toyDecisionSetPi1, α p.1.2, t = t₀ := fun t ↦ funext fun p ↦ False.elim (hnot p.1 p.2)
  rw [Fintype.sum_eq_single t₀ (fun t ht ↦ absurd (ht_uniq t) ht)]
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
    toyPanelB_red_condDensity_eq K x θMain _ _ hsets.1 hsets.2.1 hsets.2.2.1,
    toyPanelB_blue_condDensity_eq K x θMain _ _ hsets.2.2.2.1 hsets.2.2.2.2.1 hsets.2.2.2.2.2.1,
    mul_comm _ (toyBluePsiPosterior K x (θMain toyPsi)), ← mul_assoc]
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
  let c₀ := K toyTheta (fun w ↦ Function.update x toyTheta (θMain toyTheta) w.1) (θMain toyTheta)
  have hc₀_ne : c₀ ≠ 0 := by
    dsimp only [c₀]
    simpa [Function.update_self] using hKθ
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
      moduleJointWeight toyDigraphPanelB K toyDataNodes toyPartition toyOrdering toyDecisionSetPi1
          toyGreenPart x θMain tilde₀ =
        c₀ *
          (K toyPhi (fun w ↦ (Function.update (Function.update x toyTheta (θMain toyTheta)) toyPhi
            (θMain toyPhi)) w.1) (θMain toyPhi) *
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
      (∑ u : (∀ v : ↥(moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
          toyDecisionSetPi1 toyGreenPart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition
          toyOrdering toyDecisionSetPi1 toyGreenPart), α v.1),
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
              else tilde₀ B₀ v)) =
      c₀ * ∑ ph : α toyPhi,
        let cfg := Function.update (Function.update x toyTheta (θMain toyTheta)) toyPhi ph
        K toyPhi (fun w ↦ cfg w.1) (cfg toyPhi) * K toyY (fun w ↦ cfg w.1) (cfg toyY) *
          K toyZ (fun w ↦ cfg w.1) (cfg toyZ) := by
    let e := piSingletonEquiv (α := α) (moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition
      toyOrdering toyDecisionSetPi1 toyGreenPart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes
      toyPartition toyOrdering toyDecisionSetPi1 toyGreenPart) toyPhi hfree
    rw [(Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ph _ ↦ ?_
    rw [toyPanelB_green_weight_pi1_eq]
    have hφmem : toyPhi ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
        toyDecisionSetPi1 toyGreenPart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition
        toyOrdering toyDecisionSetPi1 toyGreenPart := by
      rw [hfree]; exact Finset.mem_singleton_self _
    have hθnmem : toyTheta ∉ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
        toyDecisionSetPi1 toyGreenPart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition
        toyOrdering toyDecisionSetPi1 toyGreenPart := by
      rw [hfree]; decide
    have hval : e ph ⟨toyPhi, hφmem⟩ = ph := piSingletonEquiv_apply hfree ph hφmem
    simp only [hφmem, hθnmem, ↓reduceDIte, hval]
    rw [htheta_eq ph]
    ring
  rw [hnum_eq, hden_eq]
  dsimp only [toyGreenPhiPosteriorPi1]
  simp only [Function.update_self,
    Function.update_of_ne (by decide : toyY ≠ toyPhi),
    Function.update_of_ne (by decide : toyY ≠ toyTheta),
    Function.update_of_ne (by decide : toyZ ≠ toyPhi),
    Function.update_of_ne (by decide : toyZ ≠ toyTheta)]
  let S := ∑ ph : α toyPhi,
    K toyPhi (fun w ↦ (Function.update (Function.update x toyTheta (θMain toyTheta)) toyPhi ph)
        w.1) ph *
      K toyY (fun w ↦ (Function.update (Function.update x toyTheta (θMain toyTheta)) toyPhi ph)
        w.1) (x toyY) *
      K toyZ (fun w ↦ (Function.update (Function.update x toyTheta (θMain toyTheta)) toyPhi ph)
        w.1) (x toyZ)
  change (if c₀ * S = 0 then 0 else _) = (if S = 0 then 0 else _)
  by_cases hs : S = 0
  · simp [hs]
  · have hmul : c₀ * S ≠ 0 := mul_ne_zero hc₀_ne hs
    simp [hs, hmul, mul_div_mul_left _ _ hc₀_ne]

/-- **Equation `(4)` (`\label{cut_pos_2}`, `main.tex:295`)**: for any finite-state CPT family `K`,
evaluating `tildeCutPosteriorDensity` at `toyDecisionSetPi2` equals
`p(θ | W, X) * p(ψ | W) * ∑ t, p(t, ϕ | W, Y, Z) * π(t)`. -/
theorem tildeCutPosteriorDensity_toyPi2_eq {α : Fin 7 → Type*} [∀ v, Fintype (α v)]
    (K : ∀ v : Fin 7, (∀ w : toyDigraphPanelB.inNeighborSet v, α w.1) → α v → ℝ)
    (tildePrior : ∀ v : Fin 7, α v → ℝ) (x θMain : ∀ v, α v) :
    tildeCutPosteriorDensity toyDigraphPanelB K toyDataNodes toyPartition toyOrdering
        toyDecisionSetPi2 tildePrior x θMain =
      toyRedThetaPosterior K x (θMain toyTheta) *
        toyBluePsiPosterior K x (θMain toyPsi) *
        ∑ t : α toyTheta, toyGreenThetaPhiPosteriorPi2 K x t (θMain toyPhi) *
          tildePrior toyTheta t := by
  classical
  have hsets := toyPi2_sets
  have hG := greenSets_toyPi2
  rw [tildeCutPosteriorDensity_def,
    isolatedParamDensity_eq_one_of_eq_empty _ _ _ _ _ _ isolatedParams_toyDigraphPanelB, one_mul]
  let eAll := piSingletonEquiv (α := fun p : toyPartition.parts × Fin 7 ↦ α p.2)
    (allTildePairs toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyDecisionSetPi2)
    (toyGreenPart, toyTheta) allTildePairs_toyPi2
  rw [(Fintype.sum_equiv eAll _ _ fun _ ↦ rfl).symm]
  let partsSet : Finset toyPartition.parts := {toyRedPart, toyGreenPart, toyBluePart}
  have hparts_univ : (Finset.univ : Finset toyPartition.parts) = partsSet := by
    ext B
    simp only [partsSet, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact toyPart_cases B
  have hterm : ∀ t : α toyTheta,
      (∏ B : toyPartition.parts,
        moduleCondDensity toyDigraphPanelB K toyDataNodes toyPartition toyOrdering toyDecisionSetPi2
          B x θMain (fun B v ↦ if h : (B, v) ∈ allTildePairs toyDigraphPanelB toyDataNodes
            toyPartition toyOrdering toyDecisionSetPi2 then eAll t ⟨(B, v), h⟩ else θMain v)) *
        (∏ p : allTildePairs toyDigraphPanelB toyDataNodes toyPartition toyOrdering
          toyDecisionSetPi2, tildePrior p.1.2 (eAll t p)) =
      (toyRedThetaPosterior K x (θMain toyTheta) * toyBluePsiPosterior K x (θMain toyPsi)) *
        (toyGreenThetaPhiPosteriorPi2 K x t (θMain toyPhi) * tildePrior toyTheta t) := by
    intro t
    have hprod_t :
        (∏ p : allTildePairs toyDigraphPanelB toyDataNodes toyPartition toyOrdering
          toyDecisionSetPi2, tildePrior p.1.2 (eAll t p)) = tildePrior toyTheta t := by
      have hp0 : (toyGreenPart, toyTheta) ∈ allTildePairs toyDigraphPanelB toyDataNodes toyPartition
          toyOrdering toyDecisionSetPi2 := by
        rw [allTildePairs_toyPi2]; exact Finset.mem_singleton_self _
      let p₀ : allTildePairs toyDigraphPanelB toyDataNodes toyPartition toyOrdering
          toyDecisionSetPi2 := ⟨(toyGreenPart, toyTheta), hp0⟩
      have huniq : ∀ p : allTildePairs toyDigraphPanelB toyDataNodes toyPartition toyOrdering
          toyDecisionSetPi2, p = p₀ := fun p ↦ Subtype.ext
        (Finset.mem_singleton.mp ((Finset.ext_iff.mp allTildePairs_toyPi2 p.1).mp p.2))
      rw [Fintype.prod_eq_single p₀ (fun p hp ↦ absurd (huniq p) hp)]
      have heval : eAll t p₀ = t := by
        dsimp only [eAll, p₀]
        exact piSingletonEquiv_apply (α := fun p : toyPartition.parts × Fin 7 ↦ α p.2)
          allTildePairs_toyPi2 t hp0
      rw [heval]
    rw [hprod_t]
    change (Finset.univ : Finset toyPartition.parts).prod _ * tildePrior toyTheta t = _
    rw [hparts_univ, Finset.prod_insert (by simp [toyRedPart_ne_green, toyRedPart_ne_blue]),
      Finset.prod_pair toyBluePart_ne_green.symm]
    rw [toyPanelB_red_condDensity_eq K x θMain _ _ hsets.1 hsets.2.1 hsets.2.2.1]
    rw [toyPanelB_blue_condDensity_eq K x θMain _ _ hsets.2.2.2.1 hsets.2.2.2.2.1
      hsets.2.2.2.2.2.1]
    have hgreen_eq :
        moduleCondDensity toyDigraphPanelB K toyDataNodes toyPartition toyOrdering toyDecisionSetPi2
          toyGreenPart x θMain (fun B v ↦ if h : (B, v) ∈ allTildePairs toyDigraphPanelB
            toyDataNodes toyPartition toyOrdering toyDecisionSetPi2 then eAll t ⟨(B, v), h⟩
            else θMain v) =
          toyGreenThetaPhiPosteriorPi2 K x t (θMain toyPhi) := by
      rw [moduleCondDensity_def]
      have hne : (moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
          toyDecisionSetPi2 toyGreenPart).Nonempty := by
        rw [hsets.2.2.2.2.2.2]; exact Finset.singleton_nonempty _
      have hfree : moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
          toyDecisionSetPi2 toyGreenPart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes
          toyPartition toyOrdering toyDecisionSetPi2 toyGreenPart = {toyPhi, toyTheta} := by
        rw [hsets.2.2.2.2.2.2, hG.1]
        ext v; simp [Finset.mem_insert, Finset.mem_singleton]
      simp only [hne, ↓reduceIte]
      have hp0 : (toyGreenPart, toyTheta) ∈ allTildePairs toyDigraphPanelB toyDataNodes toyPartition
          toyOrdering toyDecisionSetPi2 := by
        rw [allTildePairs_toyPi2]; exact Finset.mem_singleton_self _
      have hval_t : (if h : (toyGreenPart, toyTheta) ∈ allTildePairs toyDigraphPanelB toyDataNodes
          toyPartition toyOrdering toyDecisionSetPi2 then eAll t ⟨(toyGreenPart, toyTheta), h⟩
          else θMain toyTheta) = t := by
        rw [dite_eq_left hp0]
        dsimp only [eAll]
        exact piSingletonEquiv_apply (α := fun p : toyPartition.parts × Fin 7 ↦ α p.2)
          allTildePairs_toyPi2 t hp0
      have hnum_eq :
          moduleJointWeight toyDigraphPanelB K toyDataNodes toyPartition toyOrdering
              toyDecisionSetPi2 toyGreenPart x θMain (fun B v ↦ if h : (B, v) ∈ allTildePairs
                toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyDecisionSetPi2 then
                eAll t ⟨(B, v), h⟩ else θMain v) =
            let cfg := Function.update (Function.update x toyTheta t) toyPhi (θMain toyPhi)
            K toyTheta (fun w ↦ cfg w.1) (cfg toyTheta) *
              K toyPhi (fun w ↦ cfg w.1) (cfg toyPhi) *
              K toyY (fun w ↦ cfg w.1) (cfg toyY) *
              K toyZ (fun w ↦ cfg w.1) (cfg toyZ) := by
        rw [toyPanelB_green_weight_pi2_eq, hval_t]
      have hden_eq :
          (∑ u : (∀ v : ↥(moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
              toyDecisionSetPi2 toyGreenPart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes
              toyPartition toyOrdering toyDecisionSetPi2 toyGreenPart), α v.1),
            moduleJointWeight toyDigraphPanelB K toyDataNodes toyPartition toyOrdering
              toyDecisionSetPi2 toyGreenPart x
              (fun v ↦ if h : v ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition
                  toyOrdering toyDecisionSetPi2 toyGreenPart ∪ moduleTildeSet toyDigraphPanelB
                  toyDataNodes toyPartition toyOrdering toyDecisionSetPi2 toyGreenPart then u ⟨v, h⟩
                  else θMain v)
              (fun B₀ v ↦ if h : B₀ = toyGreenPart ∧ v ∈ moduleUpdateSet toyDigraphPanelB
                  toyDataNodes toyPartition toyOrdering toyDecisionSetPi2 toyGreenPart ∪
                  moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
                  toyDecisionSetPi2 toyGreenPart then u ⟨v, h.2⟩
                  else if h2 : (B₀, v) ∈ allTildePairs toyDigraphPanelB toyDataNodes
                    toyPartition toyOrdering toyDecisionSetPi2 then eAll t ⟨(B₀, v), h2⟩
                    else θMain v)) =
          ∑ p : α toyTheta × α toyPhi,
            let cfg := Function.update (Function.update x toyTheta p.1) toyPhi p.2
            K toyTheta (fun w ↦ cfg w.1) (cfg toyTheta) *
              K toyPhi (fun w ↦ cfg w.1) (cfg toyPhi) *
              K toyY (fun w ↦ cfg w.1) (cfg toyY) *
              K toyZ (fun w ↦ cfg w.1) (cfg toyZ) := by
        let ePair := piPairEquiv (α := α) (by decide : toyPhi ≠ toyTheta)
          (moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyDecisionSetPi2
            toyGreenPart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
            toyDecisionSetPi2 toyGreenPart) hfree
        let eSwap : α toyTheta × α toyPhi ≃ α toyPhi × α toyTheta := Equiv.prodComm _ _
        rw [(Fintype.sum_equiv (eSwap.trans ePair) _ _ fun _ ↦ rfl).symm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [toyPanelB_green_weight_pi2_eq]
        have hφmem : toyPhi ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
            toyDecisionSetPi2 toyGreenPart ∪ moduleTildeSet toyDigraphPanelB toyDataNodes
            toyPartition toyOrdering toyDecisionSetPi2 toyGreenPart := by
          rw [hfree]; exact Finset.mem_insert_self _ _
        have hθmem : toyTheta ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition
            toyOrdering toyDecisionSetPi2 toyGreenPart ∪ moduleTildeSet toyDigraphPanelB
            toyDataNodes toyPartition toyOrdering toyDecisionSetPi2 toyGreenPart := by
          rw [hfree]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hval1 : (eSwap.trans ePair) p ⟨toyTheta, hθmem⟩ = p.1 :=
          piPairEquiv_apply_right (by decide : toyPhi ≠ toyTheta) hfree (eSwap p) hθmem
        have hval2 : (eSwap.trans ePair) p ⟨toyPhi, hφmem⟩ = p.2 :=
          piPairEquiv_apply_left (by decide : toyPhi ≠ toyTheta) hfree (eSwap p) hφmem
        simp only [true_and, hθmem, hφmem, ↓reduceDIte, hval1, hval2]
      rw [hnum_eq, hden_eq]
      rfl
    rw [hgreen_eq]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]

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

/-- Uniform Boolean prior `π(θ̃) = 1/2` used to evaluate equation `(4)` on `toyBoolCPT`. -/
noncomputable def toyUniformPrior (_ : Fin 7) (_ : Bool) : ℝ := 1 / 2

private lemma toyBool_red_eq :
    toyRedThetaPosterior toyBoolCPT (fun _ ↦ true) true = 4 / 5 := by
  dsimp only [toyRedThetaPosterior]
  rw [Fintype.sum_bool]
  simp only [Function.update_self, Function.update_of_ne (by decide : toyX ≠ toyTheta),
    toyBoolCPT, ↓reduceDIte, show (toyX : Fin 7) ≠ toyPhi by decide,
    show (toyTheta : Fin 7) ≠ toyPhi by decide, show (toyTheta : Fin 7) ≠ toyX by decide,
    Bool.false_eq_true, ↓reduceIte]
  norm_num

private lemma toyBool_blue_eq :
    toyBluePsiPosterior toyBoolCPT (fun _ ↦ true) true = 1 / 2 := by
  dsimp only [toyBluePsiPosterior]
  rw [Fintype.sum_bool]
  simp only [toyBoolCPT, show (toyPsi : Fin 7) ≠ toyPhi by decide,
    show (toyPsi : Fin 7) ≠ toyX by decide, show (toyW : Fin 7) ≠ toyPhi by decide,
    show (toyW : Fin 7) ≠ toyX by decide, ↓reduceDIte]
  norm_num

private lemma toyBool_green_pi1_eq :
    toyGreenPhiPosteriorPi1 toyBoolCPT (fun _ ↦ true) true true = 3 / 4 := by
  dsimp only [toyGreenPhiPosteriorPi1]
  rw [Fintype.sum_bool]
  simp only [Function.update_self,
    Function.update_of_ne (by decide : toyTheta ≠ toyPhi),
    toyBoolCPT, ↓reduceDIte, show (toyY : Fin 7) ≠ toyPhi by decide,
    show (toyY : Fin 7) ≠ toyX by decide, show (toyZ : Fin 7) ≠ toyPhi by decide,
    show (toyZ : Fin 7) ≠ toyX by decide]
  norm_num

private lemma toyBool_green_pi2_sum_eq :
    (∑ t : Bool, toyGreenThetaPhiPosteriorPi2 toyBoolCPT (fun _ ↦ true) t true *
      toyUniformPrior toyTheta t) = 1 / 4 := by
  dsimp only [toyGreenThetaPhiPosteriorPi2, toyUniformPrior]
  rw [Fintype.sum_prod_type]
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
    tildeCutPosteriorDensity toyDigraphPanelB toyBoolCPT toyDataNodes toyPartition toyOrdering
        toyDecisionSetPi1 toyUniformPrior (fun _ ↦ true) (fun _ ↦ true) = 3 / 10 ∧
      tildeCutPosteriorDensity toyDigraphPanelB toyBoolCPT toyDataNodes toyPartition toyOrdering
        toyDecisionSetPi2 toyUniformPrior (fun _ ↦ true) (fun _ ↦ true) = 1 / 10 ∧
      tildeCutPosteriorDensity toyDigraphPanelB toyBoolCPT toyDataNodes toyPartition toyOrdering
        toyDecisionSetPi1 toyUniformPrior (fun _ ↦ true) (fun _ ↦ true) ≠
      tildeCutPosteriorDensity toyDigraphPanelB toyBoolCPT toyDataNodes toyPartition toyOrdering
        toyDecisionSetPi2 toyUniformPrior (fun _ ↦ true) (fun _ ↦ true) := by
  have hKθ : let cfg := Function.update (fun _ : Fin 7 ↦ true) toyTheta true
      toyBoolCPT toyTheta (fun w ↦ cfg w.1) (cfg toyTheta) ≠ 0 := by
    dsimp only [toyBoolCPT]
    simp only [show (toyTheta : Fin 7) ≠ toyPhi by decide,
      show (toyTheta : Fin 7) ≠ toyX by decide, ↓reduceDIte]
    norm_num
  have h1 : tildeCutPosteriorDensity toyDigraphPanelB toyBoolCPT toyDataNodes toyPartition
      toyOrdering toyDecisionSetPi1 toyUniformPrior (fun _ ↦ true) (fun _ ↦ true) = 3 / 10 := by
    rw [tildeCutPosteriorDensity_toyPi1_eq toyBoolCPT toyUniformPrior _ _ hKθ,
      toyBool_red_eq, toyBool_blue_eq, toyBool_green_pi1_eq]
    norm_num
  have h2 : tildeCutPosteriorDensity toyDigraphPanelB toyBoolCPT toyDataNodes toyPartition
      toyOrdering toyDecisionSetPi2 toyUniformPrior (fun _ ↦ true) (fun _ ↦ true) = 1 / 10 := by
    rw [tildeCutPosteriorDensity_toyPi2_eq, toyBool_red_eq, toyBool_blue_eq,
      toyBool_green_pi2_sum_eq]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

end BooleanCPTWitness

end Papers.arxiv_2311_05248
