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

public import Papers.arxiv_2311_05248.CutPosterior

/-!
# Running Example: Setup, Modules, and Directed Module Graphs

This module formalizes the Section 4 (`\label{section_parameterization_example}`,
`main.tex:251-286`) graphical setup and Parameters 1–2 (`example_1.png`, `example_1.1.png`,
`example_1.2.png`) of Tianjin Li, *A General Space of Belief Updates for Model Misspecification in
Bayesian Networks* (`arXiv:2311.05248v1`). Parameter 3 decisions, equations `(3)`–`(4)`, and a
separating Boolean CPT witness are formalized in `Papers.«arxiv-2311.05248».ToyPosteriors`.

## Main declarations

- `Papers.«arxiv-2311.05248».toyDigraphFig1`, `Papers.«arxiv-2311.05248».toyDigraphPanelB`:
  the 8-edge DAG depicted in Figure 1 / Figure 1.1A and the 7-edge DAG (omitting `ϕ → X`) matching
  the Red module box in Figure 1.1B and equations `(3)`–`(4)` (`main.tex:294-295`).
- `Papers.«arxiv-2311.05248».toyPartition`, `Papers.«arxiv-2311.05248».toyDirectedModuleGraph`,
  `Papers.«arxiv-2311.05248».toyOrdering`: Parameters 1 and 2 (`main.tex:262-285`).
- `Papers.«arxiv-2311.05248».card_decisionSet_toyDigraphFig1`,
  `Papers.«arxiv-2311.05248».card_decisionSet_toyDigraphPanelB`,
  `Papers.«arxiv-2311.05248».toyRed_disjoint_uniqueParams`: decision-set counts (`9` vs `3`) and
  absence of unique-module parameters in the Red module of `toyDigraphPanelB`.

## Source correspondence

- `main.tex` (`arXiv:2311.05248v1`):
  - Figure 1 (`\label{example_1}`, `main.tex:253-258`): `toyDigraphFig1`
  - Section 4.1 & Figure 2 (`\label{example_1.1}`, `main.tex:262-274`): `toyPartition`,
    `moduleVertices_toyDigraphPanelB_red`, `moduleVertices_toyDigraphPanelB_green`,
    `moduleVertices_toyDigraphPanelB_blue`
  - Section 4.2 & Figure 3 (`\label{example_1.2}`, `main.tex:275-286`):
    `toyDirectedModuleGraph`, `toyOrdering`, `isDirectedModuleGraph_toyDirectedModuleGraph`,
    `isTopologicalOrdering_toyOrdering`

## Formalization notes

Figures 1 (`example_1.png`) and 2 (`example_1.1.png`) draw the edge `ϕ → X`, under which Definition
1 puts `ϕ ∈ M_Red` and `ϕ ∈ \underline{\Theta}` (giving `9` decision sets, proved in
`card_decisionSet_toyDigraphFig1`), whereas the Red outline in `example_1.1.png` Panel B
(`{W, θ, X}`) and equations `(3)`–`(4)` omit `ϕ → X` so only `θ` is shared (`toyDigraphPanelB`,
giving `3` decision sets).
-/

public section

namespace Papers.arxiv_2311_05248

open scoped BigOperators

section SharedVertexAndPartitionSetup

/-- Vertex `0` representing `ψ` in Section 4 (`example_1.png`). -/
abbrev toyPsi : Fin 7 := 0
/-- Vertex `1` representing `W` in Section 4 (`example_1.png`). -/
abbrev toyW : Fin 7 := 1
/-- Vertex `2` representing `θ` in Section 4 (`example_1.png`). -/
abbrev toyTheta : Fin 7 := 2
/-- Vertex `3` representing `ϕ` in Section 4 (`example_1.png`). -/
abbrev toyPhi : Fin 7 := 3
/-- Vertex `4` representing `X` in Section 4 (`example_1.png`). -/
abbrev toyX : Fin 7 := 4
/-- Vertex `5` representing `Y` in Section 4 (`example_1.png`). -/
abbrev toyY : Fin 7 := 5
/-- Vertex `6` representing `Z` in Section 4 (`example_1.png`). -/
abbrev toyZ : Fin 7 := 6

/-- Set of observed data nodes `{W, X, Y, Z}` in Section 4 (`main.tex:263`). -/
def toyDataNodes : Finset (Fin 7) := {toyW, toyX, toyY, toyZ}

/-- Hidden parameter nodes `{ψ, θ, ϕ}` in Section 4 (`example_1.png`). -/
theorem paramNodes_toyDataNodes :
    paramNodes toyDataNodes = {toyPsi, toyTheta, toyPhi} := by
  ext v
  rw [mem_paramNodes_iff]
  fin_cases v <;> decide

/-- Red block `{X}` of the Parameter 1 partition (`example_1.1.png` Panel A). -/
def toyRedBlock : Finset (Fin 7) := {toyX}

/-- Green block `{Y, Z}` of the Parameter 1 partition (`example_1.1.png` Panel A). -/
def toyGreenBlock : Finset (Fin 7) := {toyY, toyZ}

/-- Blue block `{W}` of the Parameter 1 partition (`example_1.1.png` Panel A). -/
def toyBlueBlock : Finset (Fin 7) := {toyW}

/-- Parameter 1 partition `{{X}, {Y, Z}, {W}}` of `{W, X, Y, Z}` (`main.tex:263`). -/
def toyPartition : Finpartition toyDataNodes where
  parts := {toyRedBlock, toyGreenBlock, toyBlueBlock}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    · exact absurd rfl hne
    · decide
    · decide
    · decide
    · exact absurd rfl hne
    · decide
    · decide
    · decide
    · exact absurd rfl hne
  sup_parts := by
    ext v
    simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left]
    fin_cases v <;> decide
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_singleton]
    exact not_or.mpr ⟨by decide, not_or.mpr ⟨by decide, by decide⟩⟩

/-- Cardinality of `toyPartition.parts` is `3`. -/
theorem card_toyPartition_parts : Fintype.card toyPartition.parts = 3 := by
  rw [Fintype.card_coe]
  decide

/-- Membership proofs for the three blocks of `toyPartition`. -/
theorem toyRedBlock_mem_parts : toyRedBlock ∈ toyPartition.parts := by decide
theorem toyGreenBlock_mem_parts : toyGreenBlock ∈ toyPartition.parts := by decide
theorem toyBlueBlock_mem_parts : toyBlueBlock ∈ toyPartition.parts := by decide

/-- Red block viewed in `toyPartition.parts`. -/
def toyRedPart : toyPartition.parts := ⟨toyRedBlock, toyRedBlock_mem_parts⟩
/-- Green block viewed in `toyPartition.parts`. -/
def toyGreenPart : toyPartition.parts := ⟨toyGreenBlock, toyGreenBlock_mem_parts⟩
/-- Blue block viewed in `toyPartition.parts`. -/
def toyBluePart : toyPartition.parts := ⟨toyBlueBlock, toyBlueBlock_mem_parts⟩

/-- Exhaustive case split on blocks of `toyPartition`. -/
theorem toyPart_cases (B : toyPartition.parts) :
    B = toyRedPart ∨ B = toyGreenPart ∨ B = toyBluePart := by
  have hB := B.2
  simp only [toyPartition, Finset.mem_insert, Finset.mem_singleton] at hB
  rcases hB with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Subtype.ext h))

private lemma card_filter_attach {α : Type*} (s : Finset α)
    (p : s → Prop) (q : α → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ x : s, p x ↔ q x.1) :
    (s.attach.filter p).card = (s.filter q).card := by
  classical
  rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
  congr 1
  ext y
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk, Subtype.exists]
  constructor
  · rintro ⟨a, ha, hpa, rfl⟩
    exact ⟨ha, (hpq ⟨a, ha⟩).mp hpa⟩
  · rintro ⟨hy, hqy⟩
    exact ⟨y, hy, (hpq ⟨y, hy⟩).mpr hqy, rfl⟩

private lemma moduleVertices_subset_of_closed {V : Type*}
    {D : Digraph V} {X B S : Finset V}
    (hB : B ⊆ S)
    (hstep : ∀ u v : V, D.Adj u v → v ∈ S → (v ∈ X ∧ v ∉ B) ∨ u ∈ S) :
    moduleVertices D X B ⊆ (S : Set V) := by
  classical
  intro x hx
  rcases mem_moduleVertices_iff_mem_or_adj_reachableAvoiding.mp hx with
    hxB | ⟨w, Y, hYB, hxw, hreach⟩
  · exact hB hxB
  · obtain ⟨q, hq⟩ := TauCeti.reachableAvoiding_def.mp hreach
    let _ : Quiver V := ⟨D.AdjHom⟩
    have hwalk : ∀ {a b : V} (p : TauCeti.ArrowWalk D.AdjHom a b),
        b ∈ S → (∀ z ∈ p.vertices, z ∉ (X : Set V) \ (B : Set V)) → a ∈ S := by
      intro a b p hb hp
      induction p with
      | nil => exact hb
      | @cons c d p e ih =>
        have hsub : ∀ z ∈ p.vertices, z ∉ (X : Set V) \ (B : Set V) := fun z hz ↦
          hp z (by
            rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
            exact Or.inl hz)
        have hd_not : d ∉ (X : Set V) \ (B : Set V) :=
          hp d (by
            rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
              List.mem_singleton]
            exact Or.inr rfl)
        rcases hstep c d e.down hb with ⟨hdX, hdB⟩ | hcS
        · exact absurd ⟨hdX, hdB⟩ hd_not
        · exact ih hcS hsub
    have hw_in : w ∈ S := hwalk q (hB hYB) hq
    have hw_not : w ∉ (X : Set V) \ (B : Set V) := by
      have hhead : q.vertices.head? = some w := by
        rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]; rfl
      exact hq w (List.mem_of_mem_head? hhead)
    rcases hstep x w hxw hw_in with ⟨hwX, hwB⟩ | hxS
    · exact absurd ⟨hwX, hwB⟩ hw_not
    · exact hxS

private lemma mem_moduleVertices_of_step {V : Type*} {D : Digraph V} {X B : Finset V}
    {u v : V} (hv : v ∈ moduleVertices D X B) (hv_not : v ∉ (X : Set V) \ (B : Set V))
    (huv : D.Adj u v) : u ∈ moduleVertices D X B :=
  inNeighborSet_subset_moduleVertices hv hv_not (Digraph.mem_inNeighborSet_iff.mpr huv)

private lemma card_paramDecision_of_eq {m n : ℕ} [NeZero m] [NeZero n] (h : m = n) :
    Fintype.card (ParamDecision m) = Fintype.card (ParamDecision n) := by
  subst h
  congr 1

private lemma card_paramDecision_two : Fintype.card (ParamDecision 2) = 3 := by
  rw [card_paramDecision 2]
  let e : {T : Finset (Fin 2) // (0 : Fin 2) ∈ T} ≃ Bool :=
    { toFun := fun T ↦ decide (1 ∈ T.1)
      invFun := fun b ↦ if b then ⟨{0, 1}, by decide⟩ else ⟨{0}, by decide⟩
      left_inv := fun ⟨T, hT⟩ ↦ Subtype.ext (by
        by_cases h1 : (1 : Fin 2) ∈ T
        · simp only [h1, decide_true, ↓reduceIte]
          ext i; fin_cases i <;> simp [hT, h1]
        · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
          ext i; fin_cases i <;> simp [hT, h1])
      right_inv := fun b ↦ by cases b <;> decide }
  rw [Fintype.sum_equiv e _ (fun b ↦ if b then 2 else 1) fun ⟨T, hT⟩ ↦ ?_]
  · simp
  · by_cases h1 : (1 : Fin 2) ∈ T
    · have hTeq : T = {0, 1} := by ext i; fin_cases i <;> simp [hT, h1]
      subst hTeq
      have hfilt : (({0, 1} : Finset (Fin 2))ᶜ).prod (fun i ↦
          (({0, 1} : Finset (Fin 2)).filter (· < i)).card) = 1 := by decide
      have hcard : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
      rw [hfilt, hcard]
      simp [e]
    · have hTeq : T = {0} := by ext i; fin_cases i <;> simp [hT, h1]
      subst hTeq
      have hfilt : (({0} : Finset (Fin 2))ᶜ).prod (fun i ↦
          (({0} : Finset (Fin 2)).filter (· < i)).card) = 1 := by decide
      have hcard : ({0} : Finset (Fin 2)).card = 1 := by decide
      rw [hfilt, hcard]
      simp [e]

end SharedVertexAndPartitionSetup

section LiteralFigure1Graph

/-- The 8-edge Bayesian network DAG depicted literally in `example_1.png` and `example_1.1.png`
(including `ϕ → X`). -/
def toyDigraphFig1 : Digraph (Fin 7) where
  Adj u v := (u, v) ∈ ({(0, 1), (1, 2), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (3, 6)} :
    Finset (Fin 7 × Fin 7))

/-- `toyDigraphFig1` is acyclic. -/
theorem isAcyclic_toyDigraphFig1 : toyDigraphFig1.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_exists_equiv_fin]
  refine ⟨Equiv.refl _, fun u v huv ↦ ?_⟩
  dsimp only [toyDigraphFig1] at huv
  fin_cases u <;> fin_cases v <;> revert huv <;> decide

/-- Red module under literal Figure 1 (`{W, θ, ϕ, X}`, containing `ϕ` via `ϕ → X`). -/
theorem moduleVertices_toyDigraphFig1_red :
    moduleVertices toyDigraphFig1 toyDataNodes toyRedBlock = {toyW, toyTheta, toyPhi, toyX} := by
  ext v
  constructor
  · intro hv
    have hsub := moduleVertices_subset_of_closed (S := {toyW, toyTheta, toyPhi, toyX}) (by decide)
      (fun a b hab hb ↦ by
        dsimp only [toyDigraphFig1] at hab
        fin_cases a <;> fin_cases b <;> revert hab hb <;> decide) hv
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hsub
  · intro hv
    have hX : toyX ∈ moduleVertices toyDigraphFig1 toyDataNodes toyRedBlock :=
      subset_moduleVertices _ _ _ (by decide)
    have hPhi : toyPhi ∈ moduleVertices toyDigraphFig1 toyDataNodes toyRedBlock :=
      mem_moduleVertices_of_step hX (by decide) (by dsimp only [toyDigraphFig1]; decide)
    have hTheta : toyTheta ∈ moduleVertices toyDigraphFig1 toyDataNodes toyRedBlock :=
      mem_moduleVertices_of_step hX (by decide) (by dsimp only [toyDigraphFig1]; decide)
    have hW : toyW ∈ moduleVertices toyDigraphFig1 toyDataNodes toyRedBlock :=
      mem_moduleVertices_of_step hTheta (by decide) (by dsimp only [toyDigraphFig1]; decide)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption

/-- Green module under literal Figure 1 (`{W, θ, ϕ, Y, Z}`). -/
theorem moduleVertices_toyDigraphFig1_green :
    moduleVertices toyDigraphFig1 toyDataNodes toyGreenBlock =
      {toyW, toyTheta, toyPhi, toyY, toyZ} := by
  ext v
  constructor
  · intro hv
    have hsub := moduleVertices_subset_of_closed (S := {toyW, toyTheta, toyPhi, toyY, toyZ})
      (by decide) (fun a b hab hb ↦ by
        dsimp only [toyDigraphFig1] at hab
        fin_cases a <;> fin_cases b <;> revert hab hb <;> decide) hv
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hsub
  · intro hv
    have hY : toyY ∈ moduleVertices toyDigraphFig1 toyDataNodes toyGreenBlock :=
      subset_moduleVertices _ _ _ (by decide)
    have hZ : toyZ ∈ moduleVertices toyDigraphFig1 toyDataNodes toyGreenBlock :=
      subset_moduleVertices _ _ _ (by decide)
    have hPhi : toyPhi ∈ moduleVertices toyDigraphFig1 toyDataNodes toyGreenBlock :=
      mem_moduleVertices_of_step hY (by decide) (by dsimp only [toyDigraphFig1]; decide)
    have hTheta : toyTheta ∈ moduleVertices toyDigraphFig1 toyDataNodes toyGreenBlock :=
      mem_moduleVertices_of_step hY (by decide) (by dsimp only [toyDigraphFig1]; decide)
    have hW : toyW ∈ moduleVertices toyDigraphFig1 toyDataNodes toyGreenBlock :=
      mem_moduleVertices_of_step hTheta (by decide) (by dsimp only [toyDigraphFig1]; decide)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Blue module under literal Figure 1 (`{ψ, W}`). -/
theorem moduleVertices_toyDigraphFig1_blue :
    moduleVertices toyDigraphFig1 toyDataNodes toyBlueBlock = {toyPsi, toyW} := by
  ext v
  constructor
  · intro hv
    have hsub := moduleVertices_subset_of_closed (S := {toyPsi, toyW}) (by decide)
      (fun a b hab hb ↦ by
        dsimp only [toyDigraphFig1] at hab
        fin_cases a <;> fin_cases b <;> revert hab hb <;> decide) hv
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hsub
  · intro hv
    have hW : toyW ∈ moduleVertices toyDigraphFig1 toyDataNodes toyBlueBlock :=
      subset_moduleVertices _ _ _ (by decide)
    have hPsi : toyPsi ∈ moduleVertices toyDigraphFig1 toyDataNodes toyBlueBlock :=
      mem_moduleVertices_of_step hW (by decide) (by dsimp only [toyDigraphFig1]; decide)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl <;> assumption

private lemma card_moduleSetOfParam_toyDigraphFig1 (θ : Fin 7) :
    (moduleSetOfParam toyDigraphFig1 toyDataNodes toyPartition θ).card =
      if θ = toyW then 3 else if θ = toyTheta ∨ θ = toyPhi then 2 else 1 := by
  classical
  have hRG : toyRedBlock ≠ toyGreenBlock := by decide
  have hRB : toyRedBlock ≠ toyBlueBlock := by decide
  have hGB : toyGreenBlock ≠ toyBlueBlock := by decide
  have hmem : ∀ B : toyPartition.parts,
      B ∈ moduleSetOfParam toyDigraphFig1 toyDataNodes toyPartition θ ↔
        (B.1 = toyRedBlock ∧ θ ∈ ({toyW, toyTheta, toyPhi, toyX} : Finset (Fin 7))) ∨
        (B.1 = toyGreenBlock ∧ θ ∈ ({toyW, toyTheta, toyPhi, toyY, toyZ} : Finset (Fin 7))) ∨
        (B.1 = toyBlueBlock ∧ θ ∈ ({toyPsi, toyW} : Finset (Fin 7))) := by
    intro B
    rw [mem_moduleSetOfParam_iff]
    rcases toyPart_cases B with rfl | rfl | rfl
    · change θ ∈ moduleVertices toyDigraphFig1 toyDataNodes toyRedBlock ↔ _
      rw [moduleVertices_toyDigraphFig1_red]
      change _ ↔ (toyRedBlock = toyRedBlock ∧ _) ∨ (toyRedBlock = toyGreenBlock ∧ _) ∨
        (toyRedBlock = toyBlueBlock ∧ _)
      simp [hRG, hRB]
    · change θ ∈ moduleVertices toyDigraphFig1 toyDataNodes toyGreenBlock ↔ _
      rw [moduleVertices_toyDigraphFig1_green]
      change _ ↔ (toyGreenBlock = toyRedBlock ∧ _) ∨ (toyGreenBlock = toyGreenBlock ∧ _) ∨
        (toyGreenBlock = toyBlueBlock ∧ _)
      simp [hRG.symm, hGB]
    · change θ ∈ moduleVertices toyDigraphFig1 toyDataNodes toyBlueBlock ↔ _
      rw [moduleVertices_toyDigraphFig1_blue]
      change _ ↔ (toyBlueBlock = toyRedBlock ∧ _) ∨ (toyBlueBlock = toyGreenBlock ∧ _) ∨
        (toyBlueBlock = toyBlueBlock ∧ _)
      simp [hRB.symm, hGB.symm]
  have heq :
      (moduleSetOfParam toyDigraphFig1 toyDataNodes toyPartition θ).card =
        (toyPartition.parts.filter fun B : Finset (Fin 7) ↦
          (B = toyRedBlock ∧ θ ∈ ({toyW, toyTheta, toyPhi, toyX} : Finset (Fin 7))) ∨
          (B = toyGreenBlock ∧ θ ∈ ({toyW, toyTheta, toyPhi, toyY, toyZ} : Finset (Fin 7))) ∨
          (B = toyBlueBlock ∧ θ ∈ ({toyPsi, toyW} : Finset (Fin 7)))).card := by
    rw [← card_filter_attach toyPartition.parts (p := fun B ↦
      B ∈ moduleSetOfParam toyDigraphFig1 toyDataNodes toyPartition θ) _ hmem]
    congr 1
    ext B
    simp
  rw [heq]
  fin_cases θ <;> decide

/-- Under literal Figure 1, both `θ` and `ϕ` are shared parameters (`ϕ ∈ Red ∩ Green`). -/
theorem sharedParams_toyDigraphFig1 :
    sharedParams toyDigraphFig1 toyDataNodes toyPartition = {toyTheta, toyPhi} := by
  ext θ
  rw [mem_sharedParams_iff, card_moduleSetOfParam_toyDigraphFig1]
  fin_cases θ <;> decide

/-- Under literal Figure 1, there are `9` valid decision sets (`3` for `θ` and `3` for `ϕ`). -/
theorem card_decisionSet_toyDigraphFig1 :
    Fintype.card (DecisionSet toyDigraphFig1 toyDataNodes toyPartition) = 9 := by
  rw [card_decisionSet]
  let S2 : Finset (Fin 7) := {toyTheta, toyPhi}
  have hS : sharedParams toyDigraphFig1 toyDataNodes toyPartition = S2 :=
    sharedParams_toyDigraphFig1
  have hneTP : toyPhi ≠ toyTheta := by decide
  let e : sharedParams toyDigraphFig1 toyDataNodes toyPartition ≃ Bool :=
    { toFun := fun x ↦ decide (x.1 = toyTheta)
      invFun := fun b ↦
        if b then ⟨toyTheta, (Finset.ext_iff.mp hS toyTheta).mpr (by decide)⟩
        else ⟨toyPhi, (Finset.ext_iff.mp hS toyPhi).mpr (by decide)⟩
      left_inv := fun x ↦ Subtype.ext (by
        have hx : x.1 ∈ S2 := (Finset.ext_iff.mp hS x.1).mp x.2
        simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h <;> simp [h, hneTP])
      right_inv := fun b ↦ by cases b <;> simp [hneTP] }
  refine (Fintype.prod_equiv e _ (fun _ ↦ Fintype.card (ParamDecision 2)) fun x ↦ ?_).trans
    (by simp [card_paramDecision_two])
  have hx : x.1 ∈ S2 := (Finset.ext_iff.mp hS x.1).mp x.2
  simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h1 | h2
  · exact (card_paramDecision_of_eq (n := 2) (by
      rw [card_moduleSetOfParam_toyDigraphFig1, h1]; decide))
  · exact (card_paramDecision_of_eq (n := 2) (by
      rw [card_moduleSetOfParam_toyDigraphFig1, h2]; decide))

end LiteralFigure1Graph

section PanelBGraphAndParameters

/-- The 7-edge Bayesian network DAG (omitting `ϕ → X`) matching the module boxes of
`example_1.1.png` Panel B and equations `(3)`–`(4)` (`main.tex:294-295`). -/
def toyDigraphPanelB : Digraph (Fin 7) where
  Adj u v := (u, v) ∈ ({(0, 1), (1, 2), (2, 3), (2, 4), (2, 5), (3, 5), (3, 6)} :
    Finset (Fin 7 × Fin 7))

/-- `toyDigraphPanelB` is acyclic. -/
theorem isAcyclic_toyDigraphPanelB : toyDigraphPanelB.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_exists_equiv_fin]
  refine ⟨Equiv.refl _, fun u v huv ↦ ?_⟩
  dsimp only [toyDigraphPanelB] at huv
  fin_cases u <;> fin_cases v <;> revert huv <;> decide

/-- Red module `{W, θ, X}` matching the Red box in `example_1.1.png` Panel B. -/
theorem moduleVertices_toyDigraphPanelB_red :
    moduleVertices toyDigraphPanelB toyDataNodes toyRedBlock = {toyW, toyTheta, toyX} := by
  ext v
  constructor
  · intro hv
    have hsub := moduleVertices_subset_of_closed (S := {toyW, toyTheta, toyX}) (by decide)
      (fun a b hab hb ↦ by
        dsimp only [toyDigraphPanelB] at hab
        fin_cases a <;> fin_cases b <;> revert hab hb <;> decide) hv
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hsub
  · intro hv
    have hX : toyX ∈ moduleVertices toyDigraphPanelB toyDataNodes toyRedBlock :=
      subset_moduleVertices _ _ _ (by decide)
    have hTheta : toyTheta ∈ moduleVertices toyDigraphPanelB toyDataNodes toyRedBlock :=
      mem_moduleVertices_of_step hX (by decide) (by dsimp only [toyDigraphPanelB]; decide)
    have hW : toyW ∈ moduleVertices toyDigraphPanelB toyDataNodes toyRedBlock :=
      mem_moduleVertices_of_step hTheta (by decide) (by dsimp only [toyDigraphPanelB]; decide)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl <;> assumption

/-- Green module `{W, θ, ϕ, Y, Z}` matching the Green outline in `example_1.1.png` Panel B. -/
theorem moduleVertices_toyDigraphPanelB_green :
    moduleVertices toyDigraphPanelB toyDataNodes toyGreenBlock =
      {toyW, toyTheta, toyPhi, toyY, toyZ} := by
  ext v
  constructor
  · intro hv
    have hsub := moduleVertices_subset_of_closed (S := {toyW, toyTheta, toyPhi, toyY, toyZ})
      (by decide) (fun a b hab hb ↦ by
        dsimp only [toyDigraphPanelB] at hab
        fin_cases a <;> fin_cases b <;> revert hab hb <;> decide) hv
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hsub
  · intro hv
    have hY : toyY ∈ moduleVertices toyDigraphPanelB toyDataNodes toyGreenBlock :=
      subset_moduleVertices _ _ _ (by decide)
    have hZ : toyZ ∈ moduleVertices toyDigraphPanelB toyDataNodes toyGreenBlock :=
      subset_moduleVertices _ _ _ (by decide)
    have hPhi : toyPhi ∈ moduleVertices toyDigraphPanelB toyDataNodes toyGreenBlock :=
      mem_moduleVertices_of_step hY (by decide) (by dsimp only [toyDigraphPanelB]; decide)
    have hTheta : toyTheta ∈ moduleVertices toyDigraphPanelB toyDataNodes toyGreenBlock :=
      mem_moduleVertices_of_step hY (by decide) (by dsimp only [toyDigraphPanelB]; decide)
    have hW : toyW ∈ moduleVertices toyDigraphPanelB toyDataNodes toyGreenBlock :=
      mem_moduleVertices_of_step hTheta (by decide) (by dsimp only [toyDigraphPanelB]; decide)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Blue module `{ψ, W}` matching the Blue box in `example_1.1.png` Panel B. -/
theorem moduleVertices_toyDigraphPanelB_blue :
    moduleVertices toyDigraphPanelB toyDataNodes toyBlueBlock = {toyPsi, toyW} := by
  ext v
  constructor
  · intro hv
    have hsub := moduleVertices_subset_of_closed (S := {toyPsi, toyW}) (by decide)
      (fun a b hab hb ↦ by
        dsimp only [toyDigraphPanelB] at hab
        fin_cases a <;> fin_cases b <;> revert hab hb <;> decide) hv
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hsub
  · intro hv
    have hW : toyW ∈ moduleVertices toyDigraphPanelB toyDataNodes toyBlueBlock :=
      subset_moduleVertices _ _ _ (by decide)
    have hPsi : toyPsi ∈ moduleVertices toyDigraphPanelB toyDataNodes toyBlueBlock :=
      mem_moduleVertices_of_step hW (by decide) (by dsimp only [toyDigraphPanelB]; decide)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl <;> assumption

/-- Number of modules containing each vertex in `toyDigraphPanelB`. -/
theorem card_moduleSetOfParam_toyDigraphPanelB (θ : Fin 7) :
    (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition θ).card =
      if θ = toyW then 3 else if θ = toyTheta then 2 else 1 := by
  classical
  have hRG : toyRedBlock ≠ toyGreenBlock := by decide
  have hRB : toyRedBlock ≠ toyBlueBlock := by decide
  have hGB : toyGreenBlock ≠ toyBlueBlock := by decide
  have hmem : ∀ B : toyPartition.parts,
      B ∈ moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition θ ↔
        (B.1 = toyRedBlock ∧ θ ∈ ({toyW, toyTheta, toyX} : Finset (Fin 7))) ∨
        (B.1 = toyGreenBlock ∧ θ ∈ ({toyW, toyTheta, toyPhi, toyY, toyZ} : Finset (Fin 7))) ∨
        (B.1 = toyBlueBlock ∧ θ ∈ ({toyPsi, toyW} : Finset (Fin 7))) := by
    intro B
    rw [mem_moduleSetOfParam_iff]
    rcases toyPart_cases B with rfl | rfl | rfl
    · change θ ∈ moduleVertices toyDigraphPanelB toyDataNodes toyRedBlock ↔ _
      rw [moduleVertices_toyDigraphPanelB_red]
      change _ ↔ (toyRedBlock = toyRedBlock ∧ _) ∨ (toyRedBlock = toyGreenBlock ∧ _) ∨
        (toyRedBlock = toyBlueBlock ∧ _)
      simp [hRG, hRB]
    · change θ ∈ moduleVertices toyDigraphPanelB toyDataNodes toyGreenBlock ↔ _
      rw [moduleVertices_toyDigraphPanelB_green]
      change _ ↔ (toyGreenBlock = toyRedBlock ∧ _) ∨ (toyGreenBlock = toyGreenBlock ∧ _) ∨
        (toyGreenBlock = toyBlueBlock ∧ _)
      simp [hRG.symm, hGB]
    · change θ ∈ moduleVertices toyDigraphPanelB toyDataNodes toyBlueBlock ↔ _
      rw [moduleVertices_toyDigraphPanelB_blue]
      change _ ↔ (toyBlueBlock = toyRedBlock ∧ _) ∨ (toyBlueBlock = toyGreenBlock ∧ _) ∨
        (toyBlueBlock = toyBlueBlock ∧ _)
      simp [hRB.symm, hGB.symm]
  have heq :
      (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition θ).card =
        (toyPartition.parts.filter fun B : Finset (Fin 7) ↦
          (B = toyRedBlock ∧ θ ∈ ({toyW, toyTheta, toyX} : Finset (Fin 7))) ∨
          (B = toyGreenBlock ∧ θ ∈ ({toyW, toyTheta, toyPhi, toyY, toyZ} : Finset (Fin 7))) ∨
          (B = toyBlueBlock ∧ θ ∈ ({toyPsi, toyW} : Finset (Fin 7)))).card := by
    rw [← card_filter_attach toyPartition.parts (p := fun B ↦
      B ∈ moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition θ) _ hmem]
    congr 1
    ext B
    simp
  rw [heq]
  fin_cases θ <;> decide

/-- Under `toyDigraphPanelB`, `θ` is the unique shared parameter (`main.tex:289`). -/
theorem sharedParams_toyDigraphPanelB :
    sharedParams toyDigraphPanelB toyDataNodes toyPartition = {toyTheta} := by
  ext θ
  rw [mem_sharedParams_iff, card_moduleSetOfParam_toyDigraphPanelB]
  fin_cases θ <;> decide

/-- Under `toyDigraphPanelB`, the unique-module parameters are `{ψ, ϕ}`. -/
theorem uniqueParams_toyDigraphPanelB :
    uniqueParams toyDigraphPanelB toyDataNodes toyPartition = {toyPsi, toyPhi} := by
  ext θ
  rw [mem_uniqueParams_iff, card_moduleSetOfParam_toyDigraphPanelB]
  fin_cases θ <;> decide

/-- Under `toyDigraphPanelB`, there are no isolated parameters (`\Theta_S = ∅`). -/
theorem isolatedParams_toyDigraphPanelB :
    isolatedParams toyDigraphPanelB toyDataNodes toyPartition = ∅ := by
  ext θ
  rw [mem_isolatedParams_iff, card_moduleSetOfParam_toyDigraphPanelB]
  fin_cases θ <;> decide

/-- On `toyDigraphPanelB`, the Red module contains no unique-module parameter
(`M_Red ∩ \doubleunderline{\Theta} = ∅`). -/
theorem toyRed_disjoint_uniqueParams :
    Disjoint (moduleVertices toyDigraphPanelB toyDataNodes toyRedBlock)
      (uniqueParams toyDigraphPanelB toyDataNodes toyPartition : Set (Fin 7)) := by
  rw [Set.disjoint_left, moduleVertices_toyDigraphPanelB_red]
  intro v hvR hvU
  rw [Finset.mem_coe, uniqueParams_toyDigraphPanelB] at hvU
  fin_cases v <;> revert hvR hvU <;> decide

private lemma toyW_mem_moduleVertices_panelB (B : toyPartition.parts) :
    toyW ∈ moduleVertices toyDigraphPanelB toyDataNodes B.1 := by
  rcases toyPart_cases B with rfl | rfl | rfl
  · change toyW ∈ moduleVertices toyDigraphPanelB toyDataNodes toyRedBlock
    rw [moduleVertices_toyDigraphPanelB_red]; decide
  · change toyW ∈ moduleVertices toyDigraphPanelB toyDataNodes toyGreenBlock
    rw [moduleVertices_toyDigraphPanelB_green]; decide
  · change toyW ∈ moduleVertices toyDigraphPanelB toyDataNodes toyBlueBlock
    rw [moduleVertices_toyDigraphPanelB_blue]; decide

/-- The undirected module graph of `toyDigraphPanelB` is complete on `{Red, Green, Blue}`
(every two distinct blocks intersect at `W`). -/
theorem undirectedModuleGraph_toyDigraphPanelB_adj {A B : toyPartition.parts} (hne : A ≠ B) :
    (undirectedModuleGraph toyDigraphPanelB toyDataNodes toyPartition).Adj A B := by
  rw [undirectedModuleGraph_adj]
  exact ⟨hne, Set.not_disjoint_iff.mpr
    ⟨toyW, toyW_mem_moduleVertices_panelB A, toyW_mem_moduleVertices_panelB B⟩⟩

/-- Parameter 2 directed module graph (`example_1.2.png`): `R → B`, `R → G`, `B → G`. -/
def toyDirectedModuleGraph : Digraph toyPartition.parts where
  Adj A B :=
    (A.1 = toyRedBlock ∧ B.1 = toyBlueBlock) ∨
    (A.1 = toyRedBlock ∧ B.1 = toyGreenBlock) ∨
    (A.1 = toyBlueBlock ∧ B.1 = toyGreenBlock)

private def toyOrderingCore : Fin 3 ≃ toyPartition.parts where
  toFun i := if i = 0 then toyRedPart else if i = 1 then toyBluePart else toyGreenPart
  invFun B := if B.1 = toyRedBlock then 0 else if B.1 = toyBlueBlock then 1 else 2
  left_inv i := by fin_cases i <;> decide
  right_inv B := by
    rcases toyPart_cases B with rfl | rfl | rfl
    · dsimp only [toyRedPart]; simp
    · have hGR : toyGreenBlock ≠ toyRedBlock := by decide
      have hGB : toyGreenBlock ≠ toyBlueBlock := by decide
      dsimp only [toyGreenPart]; simp [hGR, hGB]
    · have hBR : toyBlueBlock ≠ toyRedBlock := by decide
      dsimp only [toyBluePart]; simp [hBR]

/-- Topological ordering `(Red, Blue, Green)` compatible with `toyDirectedModuleGraph`. -/
noncomputable def toyOrdering :
    Fin (Fintype.card toyPartition.parts) ≃ toyPartition.parts :=
  (Fin.castOrderIso card_toyPartition_parts).toEquiv.trans toyOrderingCore

/-- Values of `toyOrdering` on indices `0`, `1`, `2`. -/
theorem toyOrdering_apply_zero :
    toyOrdering ⟨0, by rw [card_toyPartition_parts]; omega⟩ = toyRedPart := by
  rfl

theorem toyOrdering_apply_one :
    toyOrdering ⟨1, by rw [card_toyPartition_parts]; omega⟩ = toyBluePart := by
  rfl

theorem toyOrdering_apply_two :
    toyOrdering ⟨2, by rw [card_toyPartition_parts]; omega⟩ = toyGreenPart := by
  rfl

private lemma toyOrdering_symm_red :
    toyOrdering.symm toyRedPart = ⟨0, by rw [card_toyPartition_parts]; omega⟩ := by
  rw [← toyOrdering_apply_zero, Equiv.symm_apply_apply]

private lemma toyOrdering_symm_blue :
    toyOrdering.symm toyBluePart = ⟨1, by rw [card_toyPartition_parts]; omega⟩ := by
  rw [← toyOrdering_apply_one, Equiv.symm_apply_apply]

private lemma toyOrdering_symm_green :
    toyOrdering.symm toyGreenPart = ⟨2, by rw [card_toyPartition_parts]; omega⟩ := by
  rw [← toyOrdering_apply_two, Equiv.symm_apply_apply]

/-- `toyDirectedModuleGraph` is a valid directed module graph for `toyDigraphPanelB`. -/
theorem isDirectedModuleGraph_toyDirectedModuleGraph :
    IsDirectedModuleGraph toyDigraphPanelB toyDataNodes toyPartition toyDirectedModuleGraph := by
  rw [isDirectedModuleGraph_iff]
  refine ⟨?_, ?_⟩
  · rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext A B
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false]
      rintro ⟨hAB, hBA⟩
      rcases toyPart_cases A with rfl | rfl | rfl <;>
        rcases toyPart_cases B with rfl | rfl | rfl <;>
        dsimp only [toyDirectedModuleGraph, toyRedPart, toyBluePart, toyGreenPart] at hAB hBA <;>
        revert hAB hBA <;> decide
    · ext A B
      simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj]
      constructor
      · intro h
        apply undirectedModuleGraph_toyDigraphPanelB_adj
        intro heq; subst heq
        rcases toyPart_cases A with rfl | rfl | rfl <;>
          rcases h with h1 | h2
        · dsimp only [toyDirectedModuleGraph, toyRedPart] at h1; revert h1; decide
        · dsimp only [toyDirectedModuleGraph, toyRedPart] at h2; revert h2; decide
        · dsimp only [toyDirectedModuleGraph, toyGreenPart] at h1; revert h1; decide
        · dsimp only [toyDirectedModuleGraph, toyGreenPart] at h2; revert h2; decide
        · dsimp only [toyDirectedModuleGraph, toyBluePart] at h1; revert h1; decide
        · dsimp only [toyDirectedModuleGraph, toyBluePart] at h2; revert h2; decide
      · intro hAB
        have hne : A ≠ B := hAB.ne
        rcases toyPart_cases A with rfl | rfl | rfl <;>
          rcases toyPart_cases B with rfl | rfl | rfl
        · exact absurd rfl hne
        · left; dsimp only [toyDirectedModuleGraph, toyRedPart, toyBluePart]; decide
        · left; dsimp only [toyDirectedModuleGraph, toyRedPart, toyGreenPart]; decide
        · right; dsimp only [toyDirectedModuleGraph, toyRedPart, toyGreenPart]; decide
        · exact absurd rfl hne
        · right; dsimp only [toyDirectedModuleGraph, toyBluePart, toyGreenPart]; decide
        · right; dsimp only [toyDirectedModuleGraph, toyRedPart, toyBluePart]; decide
        · left; dsimp only [toyDirectedModuleGraph, toyBluePart, toyGreenPart]; decide
        · exact absurd rfl hne
  · rw [Digraph.isAcyclic_iff_exists_equiv_fin]
    refine ⟨toyOrderingCore.symm, fun A B hAB ↦ ?_⟩
    rcases toyPart_cases A with rfl | rfl | rfl <;>
      rcases toyPart_cases B with rfl | rfl | rfl <;>
      dsimp only [toyDirectedModuleGraph, toyOrderingCore, Equiv.coe_fn_symm_mk,
        toyRedPart, toyBluePart, toyGreenPart] at hAB ⊢ <;>
      revert hAB <;> decide

/-- `toyOrdering` is a topological ordering of `toyDirectedModuleGraph`. -/
theorem isTopologicalOrdering_toyOrdering :
    toyDirectedModuleGraph.IsTopologicalOrdering toyOrdering := by
  have hL : toyDirectedModuleGraph.IsLoopless := fun A hA ↦ by
    rcases toyPart_cases A with rfl | rfl | rfl <;>
      dsimp only [toyDirectedModuleGraph, toyRedPart, toyBluePart, toyGreenPart] at hA <;>
      revert hA <;> decide
  rw [hL.isTopologicalOrdering_iff_adj_imp_lt]
  intro A B hAB
  rcases toyPart_cases A with rfl | rfl | rfl <;>
    rcases toyPart_cases B with rfl | rfl | rfl <;>
    simp only [toyOrdering_symm_red, toyOrdering_symm_blue, toyOrdering_symm_green] <;>
    first
    | exact Fin.mk_lt_mk.mpr (by decide)
    | (exfalso
       dsimp only [toyDirectedModuleGraph, toyRedPart, toyBluePart, toyGreenPart] at hAB
       revert hAB
       decide)

/-- Under `toyDigraphPanelB`, there are exactly `3` valid decision sets (`main.tex:294-298`). -/
theorem card_decisionSet_toyDigraphPanelB :
    Fintype.card (DecisionSet toyDigraphPanelB toyDataNodes toyPartition) = 3 := by
  rw [card_decisionSet]
  have hS : sharedParams toyDigraphPanelB toyDataNodes toyPartition = {toyTheta} :=
    sharedParams_toyDigraphPanelB
  let u : sharedParams toyDigraphPanelB toyDataNodes toyPartition :=
    ⟨toyTheta, (Finset.ext_iff.mp hS toyTheta).mpr (by decide)⟩
  have huniq : ∀ x : sharedParams toyDigraphPanelB toyDataNodes toyPartition, x = u := fun x ↦
    Subtype.ext (Finset.mem_singleton.mp ((Finset.ext_iff.mp hS x.1).mp x.2))
  rw [Fintype.prod_eq_single u (fun x hx ↦ absurd (huniq x) hx)]
  have h2 : (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition u.1).card = 2 := by
    dsimp only [u]; rw [card_moduleSetOfParam_toyDigraphPanelB]; decide
  exact (@card_paramDecision_of_eq _ 2 (instNeZeroCardModuleSetOfSharedParam u) _ h2).trans
    card_paramDecision_two

/-- Membership characterization for `toyDataNodes`. -/
@[simp] theorem mem_toyDataNodes_iff (v : Fin 7) :
    v ∈ toyDataNodes ↔ v = toyW ∨ v = toyX ∨ v = toyY ∨ v = toyZ := by
  dsimp only [toyDataNodes]; simp

/-- Membership characterizations for the three Parameter 1 partition blocks. -/
@[simp] theorem mem_toyRedBlock_iff (v : Fin 7) : v ∈ toyRedBlock ↔ v = toyX := by
  dsimp only [toyRedBlock]; simp

@[simp] theorem mem_toyGreenBlock_iff (v : Fin 7) :
    v ∈ toyGreenBlock ↔ v = toyY ∨ v = toyZ := by
  dsimp only [toyGreenBlock]; simp

@[simp] theorem mem_toyBlueBlock_iff (v : Fin 7) : v ∈ toyBlueBlock ↔ v = toyW := by
  dsimp only [toyBlueBlock]; simp

/-- Underlying finsets of `toyRedPart`, `toyGreenPart`, and `toyBluePart`. -/
@[simp] theorem toyRedPart_val : toyRedPart.1 = toyRedBlock := by rfl
@[simp] theorem toyGreenPart_val : toyGreenPart.1 = toyGreenBlock := by rfl
@[simp] theorem toyBluePart_val : toyBluePart.1 = toyBlueBlock := by rfl

/-- Pairwise distinctness of the three blocks in `toyPartition.parts`. -/
@[simp] theorem toyRedPart_ne_green : toyRedPart ≠ toyGreenPart := fun h ↦
  absurd (congrArg Subtype.val h) (by decide)

@[simp] theorem toyRedPart_ne_blue : toyRedPart ≠ toyBluePart := fun h ↦
  absurd (congrArg Subtype.val h) (by decide)

@[simp] theorem toyBluePart_ne_green : toyBluePart ≠ toyGreenPart := fun h ↦
  absurd (congrArg Subtype.val h) (by decide)

/-- Adjacency characterization for `toyDigraphPanelB`. -/
theorem toyDigraphPanelB_adj_iff (u v : Fin 7) :
    toyDigraphPanelB.Adj u v ↔
      (u, v) ∈ ({(0, 1), (1, 2), (2, 3), (2, 4), (2, 5), (3, 5), (3, 6)} :
        Finset (Fin 7 × Fin 7)) := by
  rfl

end PanelBGraphAndParameters

end Papers.arxiv_2311_05248

