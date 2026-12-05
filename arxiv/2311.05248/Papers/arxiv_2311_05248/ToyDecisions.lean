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

public import Papers.arxiv_2311_05248.ToyExample

/-!
# Running Example: Parameter 3 Decisions and Uniqueness Sharpness

This module formalizes the Parameter 3 decision sets of Section 4.3 (`main.tex:287-305`,
Figure 4 `example_1.3.png`) and the sharpness example for Proposition `\label{post_unique}`
(`main.tex:245-248`) of Tianjin Li, *A General Space of Belief Updates for Model Misspecification
in Bayesian Networks* (`arXiv:2311.05248v1`).

## Main declarations

- `Papers.«arxiv-2311.05248».toyParamDecisionPi1`,
  `Papers.«arxiv-2311.05248».toyParamDecisionPi2`,
  `Papers.«arxiv-2311.05248».toyParamDecisionThird`: the three Parameter 3 decisions on `θ`
  (`example_1.3.png`).
- `Papers.«arxiv-2311.05248».no_edge_within_updateVerts_fin2`: verifies that no valid
  `ParamDecision 2` with `updateVerts = {0, 1}` admits an edge between `0` and `1`
  (`example_1.3.png` Panel B visual edge remark).
- `Papers.«arxiv-2311.05248».toyDecisionSetPi1`,
  `Papers.«arxiv-2311.05248».toyDecisionSetPi2`,
  `Papers.«arxiv-2311.05248».toyDecisionSetThird`: full `DecisionSet`s on `toyDigraphPanelB`.
- `Papers.«arxiv-2311.05248».cutPosteriorFactors_injective_toyDigraphPanelB`: proves sharpness of
  `\label{post_unique}`, showing `cutPosteriorFactors` is injective on `toyDigraphPanelB` even
  though `M_Red ∩ \doubleunderline{\Theta} = ∅`.

## Source correspondence

- `main.tex` (`arXiv:2311.05248v1`):
  - Section 4.3 & Figure 4 (`\label{example_1.3}`, `main.tex:287-305`):
    `toyParamDecisionPi1`, `toyParamDecisionPi2`, `toyDecisionSetPi1`, `toyDecisionSetPi2`
  - Remark after `\label{post_unique}` (`main.tex:245-248`):
    `cutPosteriorFactors_injective_toyDigraphPanelB`

## Formalization notes

1. Figure 4 Panel B (`example_1.3.png`) visually connects the two `'Update'` nodes of `θ` in
   `π₂` with a vertical line; `no_edge_within_updateVerts_fin2` proves no valid bipartite
   `ParamDecision 2` admits an edge within `T_θ`.
2. On `toyDigraphPanelB`, `M_Red ∩ \doubleunderline{\Theta} = ∅`
   (`toyRed_disjoint_uniqueParams`), yet `cutPosteriorFactors` remains injective
   (`cutPosteriorFactors_injective_toyDigraphPanelB`).
-/

public section

namespace Papers.arxiv_2311_05248

section Parameter3Decisions

private lemma lt_two_cases {k : ℕ} (hk : k < 2) : k = 0 ∨ k = 1 := by omega

/-- Number of modules containing `θ` in `toyDigraphPanelB` is `2`. -/
theorem card_moduleSetOfParam_toyTheta :
    (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyTheta).card = 2 := by
  rw [card_moduleSetOfParam_toyDigraphPanelB]
  decide

private lemma toyTheta_notMem_dataNodes : toyTheta ∉ toyDataNodes := by
  rw [mem_toyDataNodes_iff]; decide

private lemma toyPhi_notMem_dataNodes : toyPhi ∉ toyDataNodes := by
  rw [mem_toyDataNodes_iff]; decide

private lemma toyPsi_notMem_dataNodes : toyPsi ∉ toyDataNodes := by
  rw [mem_toyDataNodes_iff]; decide

/-- Parameter decision for `θ` in `π₁` (`example_1.3.png` Panel A): update `θ` in Red (`0`)
and condition on Red's `θ` in Green (`1`). -/
def toyParamDecisionPi1 : ParamDecision 2 where
  graph := ⊤
  updateVerts := {0}
  condVerts := {1}
  keepIdx := 0
  isBipartiteWith :=
    { disjoint := by simp
      mem_of_adj := fun {a b} hab ↦ by fin_cases a <;> fin_cases b <;> simp_all }
  disjoint_verts := by decide
  union_eq_univ := by decide
  zero_mem := by decide
  keepIdx_mem := by decide
  unique_neighbor := fun i hi ↦ by
    have hi1 : i = 1 := Finset.mem_singleton.mp hi
    subst hi1
    exact ⟨0, by decide, fun j hj ↦ by fin_cases j <;> simp_all⟩
  neighbor_lt := fun i hi j hj ↦ by
    have hi1 : i = 1 := Finset.mem_singleton.mp hi
    subst hi1
    fin_cases j <;> simp_all

/-- Parameter decision for `θ` in `π₂` (repaired `example_1.3.png` Panel B): update `θ` in Red
(`0`) and introduce a fresh tilde variable `θ̃` in Green (`1`), with empty bipartite graph. -/
def toyParamDecisionPi2 : ParamDecision 2 where
  graph := ⊥
  updateVerts := {0, 1}
  condVerts := ∅
  keepIdx := 0
  isBipartiteWith := ⟨by simp, fun _ _ h ↦ False.elim h⟩
  disjoint_verts := by decide
  union_eq_univ := by decide
  zero_mem := by decide
  keepIdx_mem := by decide
  unique_neighbor := fun i hi ↦ by simp at hi
  neighbor_lt := fun i hi ↦ by simp at hi

/-- Third valid parameter decision for `θ`: introduce `θ̃` in Red (`0`) and keep `θ` in Green
(`1`). -/
def toyParamDecisionThird : ParamDecision 2 where
  graph := ⊥
  updateVerts := {0, 1}
  condVerts := ∅
  keepIdx := 1
  isBipartiteWith := ⟨by simp, fun _ _ h ↦ False.elim h⟩
  disjoint_verts := by decide
  union_eq_univ := by decide
  zero_mem := by decide
  keepIdx_mem := by decide
  unique_neighbor := fun i hi ↦ by simp at hi
  neighbor_lt := fun i hi ↦ by simp at hi

/-- **Figure 4 Panel B visual edge remark**: no valid `ParamDecision 2` with `updateVerts = {0, 1}`
can have an edge between `0` and `1` (its graph must be `⊥`). -/
theorem no_edge_within_updateVerts_fin2 (d : ParamDecision 2) (hd : d.updateVerts = {0, 1}) :
    ¬ d.graph.Adj 0 1 := by
  intro hadj
  have hC : d.condVerts = ∅ := by rw [d.condVerts_eq_compl, hd]; decide
  rcases d.isBipartiteWith.mem_of_adj hadj with ⟨_, h1C⟩ | ⟨h0C, _⟩
  · rw [Finset.mem_coe, hC] at h1C; exact Finset.notMem_empty _ h1C
  · rw [Finset.mem_coe, hC] at h0C; exact Finset.notMem_empty _ h0C

private def castParamDecision {m n : ℕ} [NeZero m] [NeZero n] (h : m = n)
    (d : ParamDecision m) : ParamDecision n := by
  subst h; exact d

private lemma castParamDecision_keepIdx {m n : ℕ} [NeZero m] [NeZero n] (h : m = n)
    (d : ParamDecision m) :
    (castParamDecision h d).keepIdx = Fin.cast h d.keepIdx := by
  subst h; rfl

private lemma castParamDecision_updateVerts {m n : ℕ} [NeZero m] [NeZero n] (h : m = n)
    (d : ParamDecision m) (k : Fin n) :
    k ∈ (castParamDecision h d).updateVerts ↔ Fin.cast h.symm k ∈ d.updateVerts := by
  subst h; rfl

private lemma castParamDecision_condVerts {m n : ℕ} [NeZero m] [NeZero n] (h : m = n)
    (d : ParamDecision m) (k : Fin n) :
    k ∈ (castParamDecision h d).condVerts ↔ Fin.cast h.symm k ∈ d.condVerts := by
  subst h; rfl

/-- Construct a full `DecisionSet` on `toyDigraphPanelB` from a decision `d : ParamDecision 2`
for the unique shared parameter `θ`. -/
noncomputable def toyDecisionSetOf (d : ParamDecision 2) :
    DecisionSet toyDigraphPanelB toyDataNodes toyPartition := fun θ _ _ ↦
  if h : θ = toyTheta then
    castParamDecision (by rw [h]; exact card_moduleSetOfParam_toyTheta.symm) d
  else
    { graph := ⊥
      updateVerts := Finset.univ
      condVerts := ∅
      keepIdx := 0
      isBipartiteWith := ⟨by simp, fun _ _ h ↦ False.elim h⟩
      disjoint_verts := Finset.disjoint_empty_right _
      union_eq_univ := by simp
      zero_mem := Finset.mem_univ _
      keepIdx_mem := Finset.mem_univ _
      unique_neighbor := fun i hi ↦ by simp at hi
      neighbor_lt := fun i hi ↦ by simp at hi }

/-- Decision set `π₁` of Section 4.3 (`cut_pos_1`, `main.tex:294`). -/
noncomputable def toyDecisionSetPi1 : DecisionSet toyDigraphPanelB toyDataNodes toyPartition :=
  toyDecisionSetOf toyParamDecisionPi1

/-- Decision set `π₂` of Section 4.3 (`cut_pos_2`, `main.tex:295`). -/
noncomputable def toyDecisionSetPi2 : DecisionSet toyDigraphPanelB toyDataNodes toyPartition :=
  toyDecisionSetOf toyParamDecisionPi2

/-- Third decision set keeping `θ` in Green and creating `θ̃` in Red. -/
noncomputable def toyDecisionSetThird : DecisionSet toyDigraphPanelB toyDataNodes toyPartition :=
  toyDecisionSetOf toyParamDecisionThird

/-- Kept index of `toyParamDecisionPi1` is `0` (Red module). -/
@[simp] theorem toyParamDecisionPi1_keepIdx : toyParamDecisionPi1.keepIdx = 0 := by rfl

/-- Kept index of `toyParamDecisionPi2` is `0` (Red module). -/
@[simp] theorem toyParamDecisionPi2_keepIdx : toyParamDecisionPi2.keepIdx = 0 := by rfl

/-- Definitional unfolding of `toyDecisionSetPi1`. -/
lemma toyDecisionSetPi1_def : toyDecisionSetPi1 = toyDecisionSetOf toyParamDecisionPi1 := by rfl

/-- Definitional unfolding of `toyDecisionSetPi2`. -/
lemma toyDecisionSetPi2_def : toyDecisionSetPi2 = toyDecisionSetOf toyParamDecisionPi2 := by rfl

/-- Evaluation of `toyDecisionSetOf` `keepIdx` at `θ`. -/
@[simp] theorem toyDecisionSetOf_keepIdx (d : ParamDecision 2) (hθX : toyTheta ∉ toyDataNodes)
    {hne : NeZero (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyTheta).card} :
    (toyDecisionSetOf d toyTheta hθX).keepIdx =
      Fin.cast card_moduleSetOfParam_toyTheta.symm d.keepIdx := by
  dsimp only [toyDecisionSetOf]
  simp only [↓reduceDIte, castParamDecision_keepIdx]

/-- Evaluation of `toyDecisionSetOf` `updateVerts` at `θ`. -/
@[simp] theorem toyDecisionSetOf_updateVerts_iff (d : ParamDecision 2)
    (hθX : toyTheta ∉ toyDataNodes)
    {hne : NeZero (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyTheta).card}
    (k : Fin (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyTheta).card) :
    k ∈ (toyDecisionSetOf d toyTheta hθX).updateVerts ↔
      Fin.cast card_moduleSetOfParam_toyTheta k ∈ d.updateVerts := by
  dsimp only [toyDecisionSetOf]
  simp only [↓reduceDIte, castParamDecision_updateVerts]

/-- Evaluation of `toyDecisionSetOf` `condVerts` at `θ`. -/
theorem toyDecisionSetOf_condVerts_iff (d : ParamDecision 2)
    (hθX : toyTheta ∉ toyDataNodes)
    {hne : NeZero (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyTheta).card}
    (k : Fin (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyTheta).card) :
    k ∈ (toyDecisionSetOf d toyTheta hθX).condVerts ↔
      Fin.cast card_moduleSetOfParam_toyTheta k ∈ d.condVerts := by
  dsimp only [toyDecisionSetOf]
  simp only [↓reduceDIte, castParamDecision_condVerts]

theorem toyTheta_mem_red :
    toyTheta ∈ moduleVertices toyDigraphPanelB toyDataNodes toyRedPart.1 := by
  rw [toyRedPart_val, moduleVertices_toyDigraphPanelB_red]; simp

theorem toyTheta_mem_green :
    toyTheta ∈ moduleVertices toyDigraphPanelB toyDataNodes toyGreenPart.1 := by
  rw [toyGreenPart_val, moduleVertices_toyDigraphPanelB_green]; simp

theorem toyPhi_mem_green :
    toyPhi ∈ moduleVertices toyDigraphPanelB toyDataNodes toyGreenPart.1 := by
  rw [toyGreenPart_val, moduleVertices_toyDigraphPanelB_green]; simp

theorem toyPsi_mem_blue :
    toyPsi ∈ moduleVertices toyDigraphPanelB toyDataNodes toyBluePart.1 := by
  rw [toyBluePart_val, moduleVertices_toyDigraphPanelB_blue]; simp

/-- Canonical rank `0` of the Red module for parameter `θ` under `toyOrdering`. -/
theorem toyTheta_paramModuleRank_red :
    let _ : NeZero (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyTheta).card :=
      ⟨by rw [card_moduleSetOfParam_toyTheta]; omega⟩
    paramModuleRank toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyTheta
      (mem_moduleSetOfParam_iff.mpr toyTheta_mem_red) =
      ⟨0, by rw [card_moduleSetOfParam_toyTheta]; omega⟩ := by
  let _ : NeZero (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyTheta).card :=
    ⟨by rw [card_moduleSetOfParam_toyTheta]; omega⟩
  have hAt0 :
      paramModuleAt toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyTheta
        ⟨0, by rw [card_moduleSetOfParam_toyTheta]; omega⟩ = toyRedPart := by
    have hlt : toyOrdering.symm toyRedPart < toyOrdering.symm toyGreenPart := by
      rw [← toyOrdering_apply_zero, ← toyOrdering_apply_two, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]
      decide
    have hm := paramModuleAt_mem toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyTheta
    have h0 := mem_moduleSetOfParam_iff.mp (hm ⟨0, by rw [card_moduleSetOfParam_toyTheta]; omega⟩)
    have h1 := mem_moduleSetOfParam_iff.mp (hm ⟨1, by rw [card_moduleSetOfParam_toyTheta]; omega⟩)
    have h01 := (paramModuleAt_strictMono toyDigraphPanelB toyDataNodes toyPartition toyOrdering
      toyTheta).mp (Fin.mk_lt_mk.mpr (by decide) :
        (⟨0, by rw [card_moduleSetOfParam_toyTheta]; omega⟩ :
          Fin (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyTheta).card) <
        ⟨1, by rw [card_moduleSetOfParam_toyTheta]; omega⟩)
    have hmem : ∀ B : toyPartition.parts,
        toyTheta ∈ moduleVertices toyDigraphPanelB toyDataNodes B.1 →
          B = toyRedPart ∨ B = toyGreenPart := by
      intro B hB
      rcases toyPart_cases B with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rw [toyBluePart_val, moduleVertices_toyDigraphPanelB_blue] at hB
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB
        exact absurd hB (by decide)
    rcases hmem _ h0 with heq0 | heq0 <;> rcases hmem _ h1 with heq1 | heq1
    · rw [heq0, heq1] at h01; exact absurd h01 (lt_irrefl _)
    · exact heq0
    · rw [heq0, heq1] at h01; exact absurd hlt (lt_asymm h01)
    · rw [heq0, heq1] at h01; exact absurd h01 (lt_irrefl _)
  apply paramModuleAt_injective toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyTheta
  rw [paramModuleAt_paramModuleRank, hAt0]

/-- Canonical rank `1` of the Green module for parameter `θ` under `toyOrdering`. -/
theorem toyTheta_paramModuleRank_green :
    let _ : NeZero (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyTheta).card :=
      ⟨by rw [card_moduleSetOfParam_toyTheta]; omega⟩
    paramModuleRank toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyTheta
      (mem_moduleSetOfParam_iff.mpr toyTheta_mem_green) =
      ⟨1, by rw [card_moduleSetOfParam_toyTheta]; omega⟩ := by
  let _ : NeZero (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyTheta).card :=
    ⟨by rw [card_moduleSetOfParam_toyTheta]; omega⟩
  have hne :
      paramModuleRank toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyTheta
        (mem_moduleSetOfParam_iff.mpr toyTheta_mem_green) ≠
        ⟨0, by rw [card_moduleSetOfParam_toyTheta]; omega⟩ := by
    intro heq
    rw [← toyTheta_paramModuleRank_red] at heq
    have h1 := congrArg (paramModuleAt toyDigraphPanelB toyDataNodes toyPartition toyOrdering
      toyTheta) heq
    rw [paramModuleAt_paramModuleRank, paramModuleAt_paramModuleRank] at h1
    exact absurd h1 toyRedPart_ne_green.symm
  have hne' : (paramModuleRank toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyTheta
      (mem_moduleSetOfParam_iff.mpr toyTheta_mem_green)).1 ≠ 0 :=
    fun h ↦ hne (Fin.ext h)
  have hlt : (paramModuleRank toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyTheta
      (mem_moduleSetOfParam_iff.mpr toyTheta_mem_green)).1 < 2 :=
    card_moduleSetOfParam_toyTheta ▸
      (paramModuleRank toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyTheta
        (mem_moduleSetOfParam_iff.mpr toyTheta_mem_green)).isLt
  refine Fin.ext ?_
  dsimp only
  omega

/-- **Sharpness of `post_unique`** (`main.tex:245-248`): even though the Red module has no
unique-module parameter (`toyRed_disjoint_uniqueParams`), `cutPosteriorFactors` is still injective
on `toyDigraphPanelB` under `toyOrdering`. -/
theorem cutPosteriorFactors_injective_toyDigraphPanelB :
    Function.Injective
      (cutPosteriorFactors toyDigraphPanelB toyDataNodes toyPartition toyOrdering) := by
  let _ : NeZero (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyTheta).card :=
    ⟨by rw [card_moduleSetOfParam_toyTheta]; omega⟩
  have hRedM := toyTheta_mem_red
  have hGreenM := toyTheta_mem_green
  have hRankRed := toyTheta_paramModuleRank_red
  have hRankGreen := toyTheta_paramModuleRank_green
  intro 𝒟₁ 𝒟₂ heq
  funext θ hθX hne
  by_cases hθ : θ = toyTheta
  · subst hθ
    have hPhiU : ∀ 𝒟,
        toyPhi ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
          𝒟 toyGreenPart := fun 𝒟 ↦ by
      refine mem_moduleUpdateSet_iff.mpr ⟨toyPhi_mem_green, toyPhi_notMem_dataNodes, ?_⟩
      let _ : NeZero (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyPhi).card :=
        moduleSetOfParam_neZero_of_mem toyPhi_mem_green
      have h1 : (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyPhi).card = 1 := by
        rw [card_moduleSetOfParam_toyDigraphPanelB]; decide
      have ha := (paramModuleRank toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyPhi
        (mem_moduleSetOfParam_iff.mpr toyPhi_mem_green)).isLt
      have hb := (𝒟 toyPhi toyPhi_notMem_dataNodes).keepIdx.isLt
      exact Fin.ext (by omega)
    have hGne : ∀ 𝒟, (moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
        𝒟 toyGreenPart).Nonempty := fun 𝒟 ↦ ⟨toyPhi, hPhiU 𝒟⟩
    have hG := congrFun heq toyGreenPart
    rw [cutPosteriorFactors_apply, cutPosteriorFactors_apply, moduleUpdateTerm_def,
      moduleUpdateTerm_def] at hG
    simp only [hGne 𝒟₁, hGne 𝒟₂, ↓reduceIte, Option.some.injEq] at hG
    have hU_G := congrArg ActiveUpdateTerm.updateParams hG
    dsimp only at hU_G
    have hT_G := congrArg ActiveUpdateTerm.tildeParams hG
    dsimp only at hT_G
    have hR := congrFun heq toyRedPart
    rw [cutPosteriorFactors_apply, cutPosteriorFactors_apply, moduleUpdateTerm_def,
      moduleUpdateTerm_def] at hR
    have hRed_U : ∀ 𝒟, (toyTheta ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition
        toyOrdering 𝒟 toyRedPart) ↔
        (𝒟 toyTheta hθX).keepIdx = ⟨0, by rw [card_moduleSetOfParam_toyTheta]; omega⟩ := by
      intro 𝒟
      rw [mem_moduleUpdateSet_iff]
      exact ⟨fun ⟨_, _, hk⟩ ↦ hk.symm.trans hRankRed,
        fun hk ↦ ⟨hRedM, hθX, hRankRed.trans hk.symm⟩⟩
    have hGreen_U : ∀ 𝒟, (toyTheta ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition
        toyOrdering 𝒟 toyGreenPart) ↔
        (𝒟 toyTheta hθX).keepIdx = ⟨1, by rw [card_moduleSetOfParam_toyTheta]; omega⟩ := by
      intro 𝒟
      rw [mem_moduleUpdateSet_iff]
      exact ⟨fun ⟨_, _, hk⟩ ↦ hk.symm.trans hRankGreen,
        fun hk ↦ ⟨hGreenM, hθX, hRankGreen.trans hk.symm⟩⟩
    have hkeep : (𝒟₁ toyTheta hθX).keepIdx = (𝒟₂ toyTheta hθX).keepIdx := by
      have hlt1 : (𝒟₁ toyTheta hθX).keepIdx.1 < 2 :=
        card_moduleSetOfParam_toyTheta ▸ (𝒟₁ toyTheta hθX).keepIdx.isLt
      rcases lt_two_cases hlt1 with hk1 | hk1
      · have hk1' : (𝒟₁ toyTheta hθX).keepIdx =
            ⟨0, by rw [card_moduleSetOfParam_toyTheta]; omega⟩ := Fin.ext hk1
        have h1R := (hRed_U 𝒟₁).mpr hk1'
        have h2R : toyTheta ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
            𝒟₂ toyRedPart := by
          by_contra hnot
          have hsub : moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
              𝒟₂ toyRedPart = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro v hv
            rcases mem_moduleUpdateSet_iff.mp hv with ⟨hvM, hvX, _⟩
            rw [toyRedPart_val, moduleVertices_toyDigraphPanelB_red] at hvM
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvM
            rcases hvM with rfl | rfl | rfl
            · exact hvX (by simp)
            · exact hnot hv
            · exact hvX (by simp)
          have hnot2 : ¬ (moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
              𝒟₂ toyRedPart).Nonempty := by rw [hsub]; simp
          have h1R_ne : (moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
              𝒟₁ toyRedPart).Nonempty := ⟨toyTheta, h1R⟩
          simp only [h1R_ne, ↓reduceIte, hnot2] at hR
          cases hR
        exact hk1'.trans ((hRed_U 𝒟₂).mp h2R).symm
      · have hk1' : (𝒟₁ toyTheta hθX).keepIdx =
            ⟨1, by rw [card_moduleSetOfParam_toyTheta]; omega⟩ := Fin.ext hk1
        have h1G := (hGreen_U 𝒟₁).mpr hk1'
        have h2G : toyTheta ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
            𝒟₂ toyGreenPart := hU_G ▸ h1G
        exact hk1'.trans ((hGreen_U 𝒟₂).mp h2G).symm
    have h1memT :
        ∀ 𝒟, ⟨1, by rw [card_moduleSetOfParam_toyTheta]; omega⟩ ∈
            (𝒟 toyTheta hθX).updateVerts ↔
          (toyTheta ∈ moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
              𝒟 toyGreenPart ∨
            toyTheta ∈ moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering
              𝒟 toyGreenPart) := by
      intro 𝒟
      simp only [mem_moduleUpdateSet_iff, mem_moduleTildeSet_iff]
      constructor
      · intro h1T
        by_cases heq1 : (⟨1, by rw [card_moduleSetOfParam_toyTheta]; omega⟩ :
            Fin (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyTheta).card) =
            (𝒟 toyTheta hθX).keepIdx
        · exact Or.inl ⟨hGreenM, hθX, hRankGreen.trans heq1⟩
        · exact Or.inr ⟨hGreenM, hθX, by rw [hRankGreen]; exact heq1,
            by rw [hRankGreen]; exact h1T⟩
      · rintro (⟨_, _, h⟩ | ⟨_, _, _, h⟩)
        · exact (hRankGreen.symm.trans h) ▸ (𝒟 toyTheta hθX).keepIdx_mem
        · rwa [hRankGreen] at h
    have hupd : (𝒟₁ toyTheta hθX).updateVerts = (𝒟₂ toyTheta hθX).updateVerts := by
      ext k
      have hk_lt : k.1 < 2 := card_moduleSetOfParam_toyTheta ▸ k.isLt
      rcases lt_two_cases hk_lt with hk0 | hk1
      · have hk_eq : k = ⟨0, by rw [card_moduleSetOfParam_toyTheta]; omega⟩ := Fin.ext hk0
        rw [hk_eq]
        simp [(𝒟₁ toyTheta hθX).zero_mem, (𝒟₂ toyTheta hθX).zero_mem]
      · have hk_eq : k = ⟨1, by rw [card_moduleSetOfParam_toyTheta]; omega⟩ := Fin.ext hk1
        rw [hk_eq, h1memT 𝒟₁, hU_G, hT_G, ← h1memT 𝒟₂]
    apply ParamDecision.ext
    · ext a b
      have hsub : ∀ d : ParamDecision (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition
            toyTheta).card,
          ∀ i j, d.graph.Adj i j →
            (i = ⟨0, by rw [card_moduleSetOfParam_toyTheta]; omega⟩ ∧
              j = ⟨1, by rw [card_moduleSetOfParam_toyTheta]; omega⟩) ∨
            (i = ⟨1, by rw [card_moduleSetOfParam_toyTheta]; omega⟩ ∧
              j = ⟨0, by rw [card_moduleSetOfParam_toyTheta]; omega⟩) := by
        intro d i j hij
        have hi : i.1 < 2 := card_moduleSetOfParam_toyTheta ▸ i.isLt
        have hj : j.1 < 2 := card_moduleSetOfParam_toyTheta ▸ j.isLt
        have hne_ij : i ≠ j := d.graph.ne_of_adj hij
        rcases lt_two_cases hi with hi0 | hi1 <;>
          rcases lt_two_cases hj with hj0 | hj1
        · exact absurd (Fin.ext (hi0.trans hj0.symm)) hne_ij
        · exact Or.inl ⟨Fin.ext hi0, Fin.ext hj1⟩
        · exact Or.inr ⟨Fin.ext hi1, Fin.ext hj0⟩
        · exact absurd (Fin.ext (hi1.trans hj1.symm)) hne_ij
      have hadj_iff : ∀ (𝒟 : DecisionSet toyDigraphPanelB toyDataNodes toyPartition),
          (𝒟 toyTheta hθX).graph.Adj
            ⟨0, by rw [card_moduleSetOfParam_toyTheta]; omega⟩
            ⟨1, by rw [card_moduleSetOfParam_toyTheta]; omega⟩ ↔
          ⟨1, by rw [card_moduleSetOfParam_toyTheta]; omega⟩ ∉
            (𝒟 toyTheta hθX).updateVerts := by
        intro 𝒟
        constructor
        · intro hadj h1T
          rcases (𝒟 toyTheta hθX).isBipartiteWith.mem_of_adj hadj with
            ⟨_, h1C⟩ | ⟨h0C, _⟩
          · have h1C' : ⟨1, by rw [card_moduleSetOfParam_toyTheta]; omega⟩ ∈
                (𝒟 toyTheta hθX).condVerts := Finset.mem_coe.mp h1C
            rw [ParamDecision.condVerts_eq_compl, Finset.mem_compl] at h1C'
            exact h1C' h1T
          · exact (𝒟 toyTheta hθX).ne_zero_of_mem_condVerts (Finset.mem_coe.mp h0C) rfl
        · intro h1nT
          have h1C : ⟨1, by rw [card_moduleSetOfParam_toyTheta]; omega⟩ ∈
              (𝒟 toyTheta hθX).condVerts := by
            rw [ParamDecision.condVerts_eq_compl, Finset.mem_compl]
            exact h1nT
          let src := (𝒟 toyTheta hθX).condSource h1C
          have hlt1 : src.1.1.1 < 1 := Fin.lt_def.mp src.2
          have h0 : src.1.1 = ⟨0, by rw [card_moduleSetOfParam_toyTheta]; omega⟩ := by
            refine Fin.ext ?_
            dsimp only
            omega
          exact h0 ▸ ((𝒟 toyTheta hθX).adj_condSource h1C).symm
      constructor
      · intro hadj
        rcases hsub _ a b hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hadj_iff 𝒟₂).mpr (hupd ▸ (hadj_iff 𝒟₁).mp hadj)
        · exact ((hadj_iff 𝒟₂).mpr (hupd ▸ (hadj_iff 𝒟₁).mp hadj.symm)).symm
      · intro hadj
        rcases hsub _ a b hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hadj_iff 𝒟₁).mpr (hupd.symm ▸ (hadj_iff 𝒟₂).mp hadj)
        · exact ((hadj_iff 𝒟₁).mpr (hupd.symm ▸ (hadj_iff 𝒟₂).mp hadj.symm)).symm
    · exact hupd
    · exact hkeep
  · have h1 : (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition θ).card = 1 := by
      rw [card_moduleSetOfParam_toyDigraphPanelB]
      have hθW : θ ≠ toyW := fun h ↦ hθX (by rw [h]; simp)
      simp [hθW, hθ]
    have hsubFin : ∀ a b : Fin (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition θ).card,
        a = b := fun a b ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega)
    apply ParamDecision.ext
    · ext a b
      have heqab : a = b := hsubFin a b
      subst heqab; simp
    · ext a
      have ha0 : a = 0 := hsubFin a 0
      subst ha0; simp [(𝒟₁ θ hθX).zero_mem, (𝒟₂ θ hθX).zero_mem]
    · exact hsubFin _ _

end Parameter3Decisions

section ActiveAndDecisionSets

/-- Active variables `{θ, X}` of the Red module on `toyDigraphPanelB`. -/
theorem moduleActiveVars_toyPanelB_red :
    moduleActiveVars toyDigraphPanelB toyDataNodes toyRedPart.1 = {toyTheta, toyX} := by
  ext v
  rw [mem_moduleActiveVars_iff, toyRedPart_val, moduleVertices_toyDigraphPanelB_red,
    mem_toyDataNodes_iff, mem_toyRedBlock_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  fin_cases v <;> decide

/-- Active variables `{ψ, W}` of the Blue module on `toyDigraphPanelB`. -/
theorem moduleActiveVars_toyPanelB_blue :
    moduleActiveVars toyDigraphPanelB toyDataNodes toyBluePart.1 = {toyPsi, toyW} := by
  ext v
  rw [mem_moduleActiveVars_iff, toyBluePart_val, moduleVertices_toyDigraphPanelB_blue,
    mem_toyDataNodes_iff, mem_toyBlueBlock_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  fin_cases v <;> decide

/-- Active variables `{θ, ϕ, Y, Z}` of the Green module on `toyDigraphPanelB`. -/
theorem moduleActiveVars_toyPanelB_green :
    moduleActiveVars toyDigraphPanelB toyDataNodes toyGreenPart.1 =
      {toyTheta, toyPhi, toyY, toyZ} := by
  ext v
  rw [mem_moduleActiveVars_iff, toyGreenPart_val, moduleVertices_toyDigraphPanelB_green,
    mem_toyDataNodes_iff, mem_toyGreenBlock_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  fin_cases v <;> decide

private lemma toyRed_param_eq {θ : Fin 7}
    (hθM : θ ∈ moduleVertices toyDigraphPanelB toyDataNodes toyRedPart.1)
    (hθX : θ ∉ toyDataNodes) : θ = toyTheta := by
  have h := hθM
  rw [toyRedPart_val, moduleVertices_toyDigraphPanelB_red] at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl
  · exact absurd (by simp : toyW ∈ toyDataNodes) hθX
  · rfl
  · exact absurd (by simp : toyX ∈ toyDataNodes) hθX

private lemma toyBlue_param_eq {θ : Fin 7}
    (hθM : θ ∈ moduleVertices toyDigraphPanelB toyDataNodes toyBluePart.1)
    (hθX : θ ∉ toyDataNodes) : θ = toyPsi := by
  have h := hθM
  rw [toyBluePart_val, moduleVertices_toyDigraphPanelB_blue] at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl
  · rfl
  · exact absurd (by simp : toyW ∈ toyDataNodes) hθX

private lemma toyGreen_param_eq {θ : Fin 7}
    (hθM : θ ∈ moduleVertices toyDigraphPanelB toyDataNodes toyGreenPart.1)
    (hθX : θ ∉ toyDataNodes) : θ = toyTheta ∨ θ = toyPhi := by
  have h := hθM
  rw [toyGreenPart_val, moduleVertices_toyDigraphPanelB_green] at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact absurd (by simp : toyW ∈ toyDataNodes) hθX
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd (by simp : toyY ∈ toyDataNodes) hθX
  · exact absurd (by simp : toyZ ∈ toyDataNodes) hθX

private lemma unique_singleton_rank_eq {θ : Fin 7} {B : toyPartition.parts}
    (hθM : θ ∈ moduleVertices toyDigraphPanelB toyDataNodes B.1)
    (hcard : (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition θ).card = 1)
    (k : Fin (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition θ).card) :
    paramModuleRank toyDigraphPanelB toyDataNodes toyPartition toyOrdering θ
      (mem_moduleSetOfParam_iff.mpr hθM) = k := by
  have ha := (paramModuleRank toyDigraphPanelB toyDataNodes toyPartition toyOrdering θ
    (mem_moduleSetOfParam_iff.mpr hθM)).isLt
  have hb := k.isLt
  exact Fin.ext (by omega)

/-- For any `d : ParamDecision 2` with `d.keepIdx = 0`, the Red, Blue, and Green active sets of
`toyDecisionSetOf d` are determined explicitly. -/
theorem moduleSets_toyDecisionSetOf_keepZero (d : ParamDecision 2) (hk0 : d.keepIdx = 0) :
    moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering (toyDecisionSetOf d)
        toyRedPart = {toyTheta} ∧
      moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering (toyDecisionSetOf d)
        toyRedPart = ∅ ∧
      moduleCondParams toyDigraphPanelB toyDataNodes toyPartition toyOrdering (toyDecisionSetOf d)
        toyRedPart = ∅ ∧
      moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering (toyDecisionSetOf d)
        toyBluePart = {toyPsi} ∧
      moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering (toyDecisionSetOf d)
        toyBluePart = ∅ ∧
      moduleCondParams toyDigraphPanelB toyDataNodes toyPartition toyOrdering (toyDecisionSetOf d)
        toyBluePart = ∅ ∧
      moduleUpdateSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering (toyDecisionSetOf d)
        toyGreenPart = {toyPhi} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext θ; rw [mem_moduleUpdateSet_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hθM, hθX, _⟩; exact toyRed_param_eq hθM hθX
    · rintro rfl
      refine ⟨toyTheta_mem_red, toyTheta_notMem_dataNodes, ?_⟩
      let _ : NeZero (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyTheta).card :=
        moduleSetOfParam_neZero_of_mem toyTheta_mem_red
      simp only [toyTheta_paramModuleRank_red, toyDecisionSetOf_keepIdx, hk0]
      exact Fin.ext (by simp)
  · ext θ; simp only [Finset.notMem_empty, iff_false, mem_moduleTildeSet_iff, not_exists, not_and]
    intro hθM hθX hne _
    have hθ := toyRed_param_eq hθM hθX
    subst hθ
    let _ : NeZero (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyTheta).card :=
      moduleSetOfParam_neZero_of_mem hθM
    simp only [toyTheta_paramModuleRank_red, toyDecisionSetOf_keepIdx, hk0] at hne
    exact hne (Fin.ext (by simp))
  · ext θ; simp only [Finset.notMem_empty, iff_false, mem_moduleCondParams_iff, not_exists]
    intro hθM hθX hC
    have hθ := toyRed_param_eq hθM hθX
    subst hθ
    let _ : NeZero (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyTheta).card :=
      moduleSetOfParam_neZero_of_mem hθM
    rw [toyTheta_paramModuleRank_red, toyDecisionSetOf_condVerts_iff,
      ParamDecision.condVerts_eq_compl, Finset.mem_compl] at hC
    exact hC d.zero_mem
  · ext θ; rw [mem_moduleUpdateSet_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hθM, hθX, _⟩; exact toyBlue_param_eq hθM hθX
    · rintro rfl
      refine ⟨toyPsi_mem_blue, toyPsi_notMem_dataNodes, ?_⟩
      let _ : NeZero (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyPsi).card :=
        moduleSetOfParam_neZero_of_mem toyPsi_mem_blue
      exact unique_singleton_rank_eq toyPsi_mem_blue (by
        rw [card_moduleSetOfParam_toyDigraphPanelB]; decide) _
  · ext θ; simp only [Finset.notMem_empty, iff_false, mem_moduleTildeSet_iff, not_exists, not_and]
    intro hθM hθX hne
    have hθ := toyBlue_param_eq hθM hθX
    subst hθ
    let _ : NeZero (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyPsi).card :=
      moduleSetOfParam_neZero_of_mem hθM
    exact absurd (unique_singleton_rank_eq hθM (by
      rw [card_moduleSetOfParam_toyDigraphPanelB]; decide) _) hne
  · ext θ; simp only [Finset.notMem_empty, iff_false, mem_moduleCondParams_iff, not_exists]
    intro hθM hθX hC
    have hθ := toyBlue_param_eq hθM hθX
    subst hθ
    let _ : NeZero (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyPsi).card :=
      moduleSetOfParam_neZero_of_mem hθM
    have hcard1 :
        (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyPsi).card = 1 := by
      rw [card_moduleSetOfParam_toyDigraphPanelB]; decide
    have h0 : paramModuleRank toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyPsi
        (mem_moduleSetOfParam_iff.mpr hθM) = 0 :=
      Fin.ext (by
        have := (paramModuleRank toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyPsi
          (mem_moduleSetOfParam_iff.mpr hθM)).isLt
        omega)
    rw [h0] at hC
    exact (toyDecisionSetOf d toyPsi hθX).ne_zero_of_mem_condVerts hC rfl
  · ext θ; rw [mem_moduleUpdateSet_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hθM, hθX, hrank⟩
      rcases toyGreen_param_eq hθM hθX with rfl | rfl
      · let _ :
            NeZero (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyTheta).card :=
          moduleSetOfParam_neZero_of_mem hθM
        simp only [toyTheta_paramModuleRank_green, toyDecisionSetOf_keepIdx, hk0] at hrank
        exact absurd (congrArg Fin.val hrank) (by simp)
      · rfl
    · rintro rfl
      refine ⟨toyPhi_mem_green, toyPhi_notMem_dataNodes, ?_⟩
      let _ : NeZero (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyPhi).card :=
        moduleSetOfParam_neZero_of_mem toyPhi_mem_green
      exact unique_singleton_rank_eq toyPhi_mem_green (by
        rw [card_moduleSetOfParam_toyDigraphPanelB]; decide) _

/-- Green-module tilde and conditioned parameter sets for `toyDecisionSetPi1`. -/
theorem greenSets_toyPi1 :
    moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyDecisionSetPi1
        toyGreenPart = ∅ ∧
      moduleCondParams toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyDecisionSetPi1
        toyGreenPart = {toyTheta} := by
  refine ⟨?_, ?_⟩
  · ext θ; simp only [Finset.notMem_empty, iff_false, mem_moduleTildeSet_iff, not_exists, not_and]
    intro hθM hθX hne hupd
    rcases toyGreen_param_eq hθM hθX with rfl | rfl
    · let _ : NeZero (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyTheta).card :=
        moduleSetOfParam_neZero_of_mem hθM
      rw [toyTheta_paramModuleRank_green] at hupd
      dsimp only [toyDecisionSetPi1] at hupd
      rw [toyDecisionSetOf_updateVerts_iff] at hupd
      change (1 : Fin 2) ∈ toyParamDecisionPi1.updateVerts at hupd
      dsimp only [toyParamDecisionPi1] at hupd
      exact absurd hupd (by decide)
    · let _ : NeZero (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyPhi).card :=
        moduleSetOfParam_neZero_of_mem hθM
      exact absurd (unique_singleton_rank_eq hθM (by
        rw [card_moduleSetOfParam_toyDigraphPanelB]; decide) _) hne
  · ext θ; rw [mem_moduleCondParams_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hθM, hθX, hC⟩
      rcases toyGreen_param_eq hθM hθX with rfl | rfl
      · rfl
      · let _ : NeZero (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyPhi).card :=
          moduleSetOfParam_neZero_of_mem hθM
        have hcard1 :
            (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyPhi).card = 1 := by
          rw [card_moduleSetOfParam_toyDigraphPanelB]; decide
        have h0 : paramModuleRank toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyPhi
            (mem_moduleSetOfParam_iff.mpr hθM) = 0 :=
          Fin.ext (by
            have := (paramModuleRank toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyPhi
              (mem_moduleSetOfParam_iff.mpr hθM)).isLt
            omega)
        rw [h0] at hC
        exact absurd hC ((toyDecisionSetPi1 toyPhi hθX).ne_zero_of_mem_condVerts · rfl)
    · rintro rfl
      refine ⟨toyTheta_mem_green, toyTheta_notMem_dataNodes, ?_⟩
      let _ : NeZero (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyTheta).card :=
        moduleSetOfParam_neZero_of_mem toyTheta_mem_green
      rw [toyTheta_paramModuleRank_green]
      dsimp only [toyDecisionSetPi1]
      rw [toyDecisionSetOf_condVerts_iff]
      change (1 : Fin 2) ∈ toyParamDecisionPi1.condVerts
      dsimp only [toyParamDecisionPi1]; decide

/-- Green-module tilde and conditioned parameter sets for `toyDecisionSetPi2`. -/
theorem greenSets_toyPi2 :
    moduleTildeSet toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyDecisionSetPi2
        toyGreenPart = {toyTheta} ∧
      moduleCondParams toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyDecisionSetPi2
        toyGreenPart = ∅ := by
  refine ⟨?_, ?_⟩
  · ext θ; rw [mem_moduleTildeSet_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hθM, hθX, hne, _⟩
      rcases toyGreen_param_eq hθM hθX with rfl | rfl
      · rfl
      · let _ : NeZero (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyPhi).card :=
          moduleSetOfParam_neZero_of_mem hθM
        exact absurd (unique_singleton_rank_eq hθM (by
          rw [card_moduleSetOfParam_toyDigraphPanelB]; decide) _) hne
    · rintro rfl
      refine ⟨toyTheta_mem_green, toyTheta_notMem_dataNodes, ?_, ?_⟩
      · let _ :
            NeZero (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyTheta).card :=
          moduleSetOfParam_neZero_of_mem toyTheta_mem_green
        rw [toyTheta_paramModuleRank_green]
        dsimp only [toyDecisionSetPi2]
        rw [toyDecisionSetOf_keepIdx]
        exact Fin.ext_iff.not.mpr (by decide)
      · let _ :
            NeZero (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyTheta).card :=
          moduleSetOfParam_neZero_of_mem toyTheta_mem_green
        rw [toyTheta_paramModuleRank_green]
        dsimp only [toyDecisionSetPi2]
        rw [toyDecisionSetOf_updateVerts_iff]
        change (1 : Fin 2) ∈ toyParamDecisionPi2.updateVerts
        dsimp only [toyParamDecisionPi2]; decide
  · ext θ; simp only [Finset.notMem_empty, iff_false, mem_moduleCondParams_iff, not_exists]
    intro hθM hθX hC
    rcases toyGreen_param_eq hθM hθX with rfl | rfl
    · let _ : NeZero (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyTheta).card :=
        moduleSetOfParam_neZero_of_mem hθM
      rw [toyTheta_paramModuleRank_green] at hC
      dsimp only [toyDecisionSetPi2] at hC
      rw [toyDecisionSetOf_condVerts_iff] at hC
      change (1 : Fin 2) ∈ toyParamDecisionPi2.condVerts at hC
      dsimp only [toyParamDecisionPi2] at hC
      exact absurd hC (by decide)
    · let _ : NeZero (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyPhi).card :=
        moduleSetOfParam_neZero_of_mem hθM
      have hcard1 :
          (moduleSetOfParam toyDigraphPanelB toyDataNodes toyPartition toyPhi).card = 1 := by
        rw [card_moduleSetOfParam_toyDigraphPanelB]; decide
      have h0 : paramModuleRank toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyPhi
          (mem_moduleSetOfParam_iff.mpr hθM) = 0 :=
        Fin.ext (by
          have := (paramModuleRank toyDigraphPanelB toyDataNodes toyPartition toyOrdering toyPhi
            (mem_moduleSetOfParam_iff.mpr hθM)).isLt
          omega)
      rw [h0] at hC
      exact (toyDecisionSetPi2 toyPhi hθX).ne_zero_of_mem_condVerts hC rfl

end ActiveAndDecisionSets

end Papers.arxiv_2311_05248
