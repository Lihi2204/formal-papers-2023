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

public import Papers.arxiv_2311_05248.RandomWalkKernel

/-!
# Formal Disproofs of Proposition 6 (`\label{irreducibility}`)

This module commits 0-`sorry` standard-Lean-axioms disproofs of both parts of Proposition 6
(`\label{irreducibility}`, `main.tex:403-405`, `main.tex:420-430`) of Tianjin Li, *A General
Space of Belief Updates for Model Misspecification in Bayesian Networks* (`arXiv:2311.05248v1`).

## Main declarations

- `Papers.«arxiv-2311.05248».d5Digraph`, `Papers.«arxiv-2311.05248».d5BoolCPT`,
  `Papers.«arxiv-2311.05248».irreducibility_not_irreducible`: 5-vertex weakly connected DAG
  witness refuting both `Kernel.IsIrreducible Measure.count` and reaching `nullWalkPoint`.
- `Papers.«arxiv-2311.05248».d6Digraph`, `Papers.«arxiv-2311.05248».d6BoolCPT`,
  `Papers.«arxiv-2311.05248».d6_standing_hypotheses`,
  `Papers.«arxiv-2311.05248».irreducibility_step_reversibility_false`: 6-vertex weakly connected
  DAG satisfying `isolatedParams = ∅`, `(undirectedModuleGraph D X P).Connected`, and the
  `post_unique` assumption (`uniqueParams`) for **every** partition `P`, refuting both 1-step
  reversibility (`0 < κ s₁ {s₂} ∧ κ s₂ {s₁} = 0`) and `Kernel.IsReversible κ π`.

## Source correspondence

- `main.tex` (`arXiv:2311.05248v1`):
  - Proposition (`\label{irreducibility}`, `main.tex:403-405`, `main.tex:420-430`):
    refuted in `irreducibility_not_irreducible` and `irreducibility_step_reversibility_false`.

## Formalization notes

Proposition 6 (`\label{irreducibility}`, `main.tex:403-405`) is irreparably false on both claims:
(1) Step 2(b) can split a block `K` into sub-modules `K₁, K₂` with disjoint `moduleVertices` and
    no edge in `G_M'` between them, whereas Step 2(a) can only merge modules joined by an edge in
    `G_M`. Even when `D` is weakly connected with `Θ_S = ∅` and connected
    `undirectedModuleGraph` for every partition (`d6Digraph`), this produces `0 < κ s₁ {s₂}` with
    `κ s₂ {s₁} = 0`, refuting step reversibility and `Kernel.IsReversible`.
(2) On a weakly connected DAG with an isolated collider parameter `θ₀ ∈ Θ_S` (`d5Digraph`,
    expressly in scope at `main.tex:223-226, 428`), splitting `{X₁, X₂}` reaches a 2-module
    absorbing state `s_split` with `dirGraph = ⊥` and `randomWalkPMF s_split = PMF.pure s_split`,
    from which `nullWalkPoint` is unreachable (`¬ Kernel.IsIrreducible Measure.count κ`).
-/

public section

namespace Papers.arxiv_2311_05248

private lemma head_mem_of_arrowWalk {V : Type*} {D : Digraph V} {u Y : V}
    (q : TauCeti.ArrowWalk D.AdjHom u Y) : u ∈ q.vertices := by
  have hhead : q.vertices.head? = some u := by
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]; rfl
  cases hqv : q.vertices with
  | nil => simp [hqv] at hhead
  | cons a l =>
    rw [hqv] at hhead
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    exact List.mem_cons_self

section DisproofNotIrreducible

/-- 5-vertex weakly connected DAG (`0:θ₁, 1:θ₂, 2:X₁, 3:X₂, 4:θ₀`) with edges
`0 → 2`, `1 → 3`, `2 → 4`, `3 → 4`. -/
def d5Digraph : Digraph (Fin 5) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 4)

/-- Data node subset `X₅ = {2, 3}` (`{X₁, X₂}`) of `d5Digraph`. -/
def d5DataNodes : Finset (Fin 5) := {2, 3}

theorem d5DataNodes_nonempty : d5DataNodes.Nonempty := ⟨2, by decide⟩

theorem d5Digraph_isAcyclic : d5Digraph.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_exists_equiv_fin]
  refine ⟨Equiv.refl (Fin 5), fun u v huv ↦ ?_⟩
  dsimp only [d5Digraph] at huv
  fin_cases u <;> fin_cases v <;> revert huv <;> decide

theorem d5Digraph_connected : d5Digraph.toSimpleGraphInclusive.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨4, fun v ↦ ?_⟩
  have h24 : d5Digraph.toSimpleGraphInclusive.Adj 4 2 :=
    ⟨by decide, Or.inr (by dsimp only [d5Digraph]; decide)⟩
  have h34 : d5Digraph.toSimpleGraphInclusive.Adj 4 3 :=
    ⟨by decide, Or.inr (by dsimp only [d5Digraph]; decide)⟩
  have h02 : d5Digraph.toSimpleGraphInclusive.Adj 2 0 :=
    ⟨by decide, Or.inr (by dsimp only [d5Digraph]; decide)⟩
  have h13 : d5Digraph.toSimpleGraphInclusive.Adj 3 1 :=
    ⟨by decide, Or.inr (by dsimp only [d5Digraph]; decide)⟩
  fin_cases v
  · exact h24.reachable.trans h02.reachable
  · exact h34.reachable.trans h13.reachable
  · exact h24.reachable
  · exact h34.reachable
  · exact SimpleGraph.Reachable.refl 4

/-- Non-vacuous positive Boolean CPT family on `d5Digraph`. -/
noncomputable def d5BoolCPT (v : Fin 5)
    (_pa : ∀ _ : d5Digraph.inNeighborSet v, Bool) (_val : Bool) : ℝ :=
  1 / 2

theorem isCondProbTableFamily_d5BoolCPT :
    ProbabilityTheory.IsCondProbTableFamily (α := fun _ ↦ Bool) d5Digraph d5BoolCPT := by
  rw [ProbabilityTheory.isCondProbTableFamily_iff]
  intro v pa
  refine ⟨fun _ ↦ by dsimp only [d5BoolCPT]; norm_num, ?_⟩
  rw [Fintype.sum_bool]
  dsimp only [d5BoolCPT]; norm_num

private lemma d5_reach_four {u v : Fin 5} (h : Relation.ReflTransGen d5Digraph.Adj u v) :
    u = 4 → v = 4 := by
  induction h with
  | refl => intro hu; exact hu
  | @tail b c _ hbc ih =>
    intro hu
    have hb : b = 4 := ih hu
    subst hb
    dsimp only [d5Digraph] at hbc
    fin_cases c <;> revert hbc <;> decide

private lemma d5_reach_from_three {v : Fin 5} (h : Relation.ReflTransGen d5Digraph.Adj 3 v) :
    v = 3 ∨ v = 4 := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨w, h3w, hwv⟩
  · exact Or.inl rfl
  · dsimp only [d5Digraph] at h3w
    have hw : w = 4 := by fin_cases w <;> revert h3w <;> decide
    exact Or.inr (d5_reach_four hwv hw)

private lemma d5_reach_from_two {v : Fin 5} (h : Relation.ReflTransGen d5Digraph.Adj 2 v) :
    v = 2 ∨ v = 4 := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨w, h2w, hwv⟩
  · exact Or.inl rfl
  · dsimp only [d5Digraph] at h2w
    have hw : w = 4 := by fin_cases w <;> revert h2w <;> decide
    exact Or.inr (d5_reach_four hwv hw)

private lemma moduleVertices_d5_left :
    moduleVertices d5Digraph d5DataNodes ({2} : Finset (Fin 5)) = {0, 2} := by
  ext v
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hv
    rcases mem_moduleVertices_iff_mem_or_adj_reachableAvoiding.mp hv with
      hvB | ⟨w, Y, hYB, hvw, hreach⟩
    · right; exact Finset.mem_singleton.mp hvB
    · have hY2 : Y = 2 := Finset.mem_singleton.mp hYB
      subst hY2
      obtain ⟨q, -⟩ := TauCeti.reachableAvoiding_def.mp hreach
      have hw2 : Relation.ReflTransGen d5Digraph.Adj w 2 :=
        Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q⟩
      dsimp only [d5Digraph] at hvw
      fin_cases v
      · left; rfl
      · exfalso
        have hw3 : w = 3 := by fin_cases w <;> revert hvw <;> decide
        subst hw3
        rcases d5_reach_from_three hw2 with h | h <;> simp at h
      · right; rfl
      · exfalso
        have hw4 : w = 4 := by fin_cases w <;> revert hvw <;> decide
        subst hw4
        have h42 := d5_reach_four hw2 rfl
        simp at h42
      · exfalso; fin_cases w <;> revert hvw <;> decide
  · rintro (rfl | rfl)
    · exact mem_moduleVertices_iff_mem_or_adj_reachableAvoiding.mpr
        (Or.inr ⟨2, 2, Finset.mem_singleton_self 2, Or.inl ⟨rfl, rfl⟩,
          TauCeti.reachableAvoiding_def.mpr ⟨.nil 2, fun z hz ↦ by
            rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hz; subst hz; simp⟩⟩)
    · exact subset_moduleVertices d5Digraph d5DataNodes {2} (Finset.mem_singleton_self 2)

private lemma moduleVertices_d5_right :
    moduleVertices d5Digraph d5DataNodes ({3} : Finset (Fin 5)) = {1, 3} := by
  ext v
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hv
    rcases mem_moduleVertices_iff_mem_or_adj_reachableAvoiding.mp hv with
      hvB | ⟨w, Y, hYB, hvw, hreach⟩
    · right; exact Finset.mem_singleton.mp hvB
    · have hY3 : Y = 3 := Finset.mem_singleton.mp hYB
      subst hY3
      obtain ⟨q, -⟩ := TauCeti.reachableAvoiding_def.mp hreach
      have hw3 : Relation.ReflTransGen d5Digraph.Adj w 3 :=
        Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q⟩
      dsimp only [d5Digraph] at hvw
      fin_cases v
      · exfalso
        have hw2 : w = 2 := by fin_cases w <;> revert hvw <;> decide
        subst hw2
        rcases d5_reach_from_two hw3 with h | h <;> simp at h
      · left; rfl
      · exfalso
        have hw4 : w = 4 := by fin_cases w <;> revert hvw <;> decide
        subst hw4
        have h43 := d5_reach_four hw3 rfl
        simp at h43
      · right; rfl
      · exfalso; fin_cases w <;> revert hvw <;> decide
  · rintro (rfl | rfl)
    · exact mem_moduleVertices_iff_mem_or_adj_reachableAvoiding.mpr
        (Or.inr ⟨3, 3, Finset.mem_singleton_self 3, Or.inr (Or.inl ⟨rfl, rfl⟩),
          TauCeti.reachableAvoiding_def.mpr ⟨.nil 3, fun z hz ↦ by
            rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hz; subst hz; simp⟩⟩)
    · exact subset_moduleVertices d5Digraph d5DataNodes {3} (Finset.mem_singleton_self 3)

/-- **Formal Disproof of Irreducibility (`\label{irreducibility}`, `main.tex:403-405, 427-430`)**:
on the 5-vertex weakly connected DAG `d5Digraph`, for every transition-probability choice `p`,
splitting `nullWalkPoint d5Digraph d5DataNodes_nonempty` yields a 2-module absorbing state
`s_split` from which `nullWalkPoint` is unreachable (`κ s_split {nullWalkPoint} = 0` and
`¬ κ.Reaches s_split (nullWalkPoint ...)`); hence `randomWalkKernel d5Digraph d5DataNodes p` is
not `IsIrreducible Measure.count`. -/
theorem irreducibility_not_irreducible (p : WalkParams) :
    let κ := randomWalkKernel d5Digraph d5DataNodes p
    ∃ s_split : CutWalkPoint d5Digraph d5DataNodes,
      0 < κ (nullWalkPoint d5Digraph d5DataNodes_nonempty) {s_split} ∧
      κ s_split {nullWalkPoint d5Digraph d5DataNodes_nonempty} = 0 ∧
      ¬ κ.Reaches s_split (nullWalkPoint d5Digraph d5DataNodes_nonempty) ∧
      ¬ ProbabilityTheory.Kernel.IsIrreducible MeasureTheory.Measure.count κ := by
  classical
  let s₀ := nullWalkPoint d5Digraph d5DataNodes_nonempty
  have hs₀_part : s₀.partition = Finpartition.indiscrete d5DataNodes_nonempty.ne_empty :=
    nullWalkPoint_partition _ _
  let K : s₀.partition.parts := ⟨d5DataNodes, by
    rw [hs₀_part, Finpartition.indiscrete_parts]; exact Finset.mem_singleton_self _⟩
  let K₁ : Finset (Fin 5) := {2}
  have hsub : K₁ ⊆ K.1 := by dsimp only [K, K₁]; decide
  have hK₁ : K₁.Nonempty := ⟨2, by dsimp only [K₁]; decide⟩
  have hK₂ : (K.1 \ K₁).Nonempty := ⟨3, by dsimp only [K, K₁]; decide⟩
  have hdisj : Disjoint K₁ (K.1 \ K₁) := disjoint_sdiff_self_right
  have hunion : K₁ ∪ (K.1 \ K₁) = K.1 := Finset.union_sdiff_of_subset hsub
  let P' := splitPartition s₀.partition K hK₁ hK₂ hdisj hunion
  have hparts_P' : P'.parts =
      insert K₁ (insert (K.1 \ K₁) (s₀.partition.parts.erase K.1)) :=
    splitPartition_parts _ _ _ _ _ _
  have hK_val : K.1 = d5DataNodes := rfl
  have hcard : Fintype.card P'.parts = 2 := by
    rw [Fintype.card_coe, hparts_P', hK_val]
    have hK_parts : s₀.partition.parts = {d5DataNodes} := by
      rw [hs₀_part, Finpartition.indiscrete_parts]
    rw [hK_parts]
    dsimp only [K₁]
    decide
  let L := splitBlockLeft s₀.partition K hK₁ hK₂ hdisj hunion
  let R := splitBlockRight s₀.partition K hK₁ hK₂ hdisj hunion
  have hLR : L ≠ R := splitBlockLeft_ne_right _ _ hK₁ hK₂ hdisj hunion
  have hparts_cases : ∀ U : P'.parts, U = L ∨ U = R := by
    intro U
    have hU : U.1 ∈ insert K₁ (insert (K.1 \ K₁) (s₀.partition.parts.erase K.1)) :=
      hparts_P' ▸ U.2
    rw [Finset.mem_insert, Finset.mem_insert] at hU
    rcases hU with h1 | h2 | h3
    · exact Or.inl (Subtype.ext (h1.trans (splitBlockLeft_val _ _ _ _ _ _).symm))
    · exact Or.inr (Subtype.ext (h2.trans (splitBlockRight_val _ _ _ _ _ _).symm))
    · exfalso
      have hK_parts : s₀.partition.parts = {d5DataNodes} := by
        rw [hs₀_part, Finpartition.indiscrete_parts]
      have hU2 := Finset.erase_subset _ _ h3
      change U.1 ∈ s₀.partition.parts at hU2
      rw [hK_parts, Finset.mem_singleton] at hU2
      exact Finset.ne_of_mem_erase h3 hU2
  let S'_raw : Fin 2 ≃ P'.parts :=
    { toFun := fun i ↦ if i = 0 then L else R
      invFun := fun U ↦ if U = L then 0 else 1
      left_inv := fun i ↦ by
        fin_cases i
        · simp
        · simp [hLR.symm]
      right_inv := fun U ↦ by
        rcases hparts_cases U with rfl | rfl
        · simp
        · simp [hLR.symm] }
  let S' : Fin (Fintype.card P'.parts) ≃ P'.parts :=
    (Fin.castOrderIso hcard).toEquiv.trans S'_raw
  let G' := splitDigraph d5Digraph d5DataNodes s₀.partition s₀.dirGraph K hK₁ hK₂ hdisj hunion true
  have hdiff_eq : K.1 \ K₁ = ({3} : Finset (Fin 5)) := by dsimp only [K, K₁]; decide
  have hdisj_LR : Disjoint (moduleVertices d5Digraph d5DataNodes K₁)
      (moduleVertices d5Digraph d5DataNodes (K.1 \ K₁)) := by
    rw [hdiff_eq, moduleVertices_d5_left, moduleVertices_d5_right, Set.disjoint_left]
    rintro v (rfl | rfl) <;> simp
  have hG'_bot : ∀ A B : P'.parts, ¬ G'.Adj A B := by
    intro A B hAB
    rw [splitDigraph_adj] at hAB
    have hH := hAB.1
    rw [undirectedModuleGraph_adj] at hH
    rcases hparts_cases A with rfl | rfl <;> rcases hparts_cases B with rfl | rfl
    · exact hH.1 rfl
    · dsimp only [L, R] at hH
      rw [splitBlockLeft_val, splitBlockRight_val] at hH
      exact hH.2 hdisj_LR
    · dsimp only [L, R] at hH
      rw [splitBlockLeft_val, splitBlockRight_val] at hH
      exact hH.2 hdisj_LR.symm
    · exact hH.1 rfl
  have hS' : G'.IsTopologicalOrdering S' := by
    rw [Digraph.isTopologicalOrdering_iff]
    intro i j _
    exact hG'_bot (S' j) (S' i)
  let s_split := splitCutWalkPoint s₀ K hK₁ hK₂ hdisj hunion true S' hS'
    (fun _ ↦ true) (fun _ _ ↦ false) (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ 0)
    (fun _ ↦ ⟨0, by omega⟩)
  have hs_parts : s_split.partition.parts =
      {({2} : Finset (Fin 5)), ({3} : Finset (Fin 5))} := by
    dsimp only [s_split]
    rw [splitCutWalkPoint_partition, splitPartition_parts, hK_val, hs₀_part,
      Finpartition.indiscrete_parts]
    dsimp only [K₁]
    decide
  have hs_cases : ∀ B : s_split.partition.parts,
      B.1 = ({2} : Finset (Fin 5)) ∨ B.1 = ({3} : Finset (Fin 5)) := by
    intro B
    have hB : B.1 ∈ ({({2} : Finset (Fin 5)), ({3} : Finset (Fin 5))} : Finset (Finset (Fin 5))) :=
      hs_parts ▸ B.2
    simpa using hB
  have hstep1 : step1PMF d5Digraph d5DataNodes p s_split = PMF.pure s_split := by
    apply step1PMF_eq_pure_of_sharedParams_empty
    rw [Finset.eq_empty_iff_forall_notMem]
    intro θ hθ
    rw [mem_sharedParams_iff] at hθ
    have hcard_le : (moduleSetOfParam d5Digraph d5DataNodes s_split.partition θ).card ≤ 1 := by
      fin_cases θ <;> dsimp only
      · rw [Finset.card_le_one]
        intro A hA B hB
        rw [mem_moduleSetOfParam_iff] at hA hB
        rcases hs_cases A with hA' | hA' <;> rcases hs_cases B with hB' | hB'
        · exact Subtype.ext (hA'.trans hB'.symm)
        · rw [hB', moduleVertices_d5_right] at hB; simp at hB
        · rw [hA', moduleVertices_d5_right] at hA; simp at hA
        · exact Subtype.ext (hA'.trans hB'.symm)
      · rw [Finset.card_le_one]
        intro A hA B hB
        rw [mem_moduleSetOfParam_iff] at hA hB
        rcases hs_cases A with hA' | hA' <;> rcases hs_cases B with hB' | hB'
        · exact Subtype.ext (hA'.trans hB'.symm)
        · rw [hA', moduleVertices_d5_left] at hA; simp at hA
        · rw [hB', moduleVertices_d5_left] at hB; simp at hB
        · exact Subtype.ext (hA'.trans hB'.symm)
      · exact absurd (by decide : (2 : Fin 5) ∈ d5DataNodes) hθ.1
      · exact absurd (by decide : (3 : Fin 5) ∈ d5DataNodes) hθ.1
      · change (moduleSetOfParam d5Digraph d5DataNodes s_split.partition 4).card ≤ 1
        have hempty : moduleSetOfParam d5Digraph d5DataNodes s_split.partition 4 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro B hB
          rw [mem_moduleSetOfParam_iff] at hB
          rcases hs_cases B with hB' | hB'
          · rw [hB', moduleVertices_d5_left] at hB; simp at hB
          · rw [hB', moduleVertices_d5_right] at hB; simp at hB
        rw [hempty]; simp
    omega
  have hstep2a : step2aPMF s_split = PMF.pure s_split := by
    apply step2aPMF_eq_pure_of_not_adj
    intro A B hAB
    have hdir := (isDirectedModuleGraph_iff d5Digraph d5DataNodes s_split.partition).mp
      s_split.isDirected
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse] at hdir
    have hsup : (s_split.dirGraph ⊔ s_split.dirGraph.reverse).Adj A B := Or.inl hAB
    rw [hdir.1.2, SimpleGraph.toDigraph_adj, undirectedModuleGraph_adj] at hsup
    rcases hs_cases A with hA' | hA' <;> rcases hs_cases B with hB' | hB'
    · exact hsup.1 (Subtype.ext (hA'.trans hB'.symm))
    · rw [hA', hB', moduleVertices_d5_left, moduleVertices_d5_right] at hsup
      have hdisj_01 : Disjoint ({0, 2} : Set (Fin 5)) {1, 3} := by
        rw [Set.disjoint_left]; rintro v (rfl | rfl) <;> simp
      exact hsup.2 hdisj_01
    · rw [hA', hB', moduleVertices_d5_left, moduleVertices_d5_right] at hsup
      have hdisj_10 : Disjoint ({1, 3} : Set (Fin 5)) {0, 2} := by
        rw [Set.disjoint_left]; rintro v (rfl | rfl) <;> simp
      exact hsup.2 hdisj_10
    · exact hsup.1 (Subtype.ext (hA'.trans hB'.symm))
  have hstep2b : step2bPMF d5Digraph d5DataNodes p s_split = PMF.pure s_split := by
    apply step2bPMF_eq_pure_of_card_le_one
    intro B
    rcases hs_cases B with hB' | hB' <;> rw [hB'] <;> decide
  have hrw_pure : randomWalkPMF d5Digraph d5DataNodes p s_split = PMF.pure s_split :=
    randomWalkPMF_eq_pure_of_substeps hstep1 hstep2a hstep2b
  have hne_s : s₀ ≠ s_split := by
    intro heq
    have hc := congrArg (fun s : CutWalkPoint d5Digraph d5DataNodes ↦ s.partition.parts.card) heq
    have h0 : s₀.partition.parts.card = 1 := by
      rw [hs₀_part, Finpartition.indiscrete_parts]; simp
    have h2 : s_split.partition.parts.card = 2 := by
      rw [hs_parts]; decide
    omega
  have hord : SplitPreservesOrder s₀ K hK₁ hK₂ hdisj hunion S' := by
    rw [splitPreservesOrder_iff]
    exact fun U _ hUL hUR ↦ (hparts_cases U).elim (fun h ↦ absurd h hUL) (fun h ↦ absurd h hUR)
  refine ⟨s_split, pos_randomWalkKernel_of_split p s₀ K hsub hK₁ hK₂ true S' hS' hord _ _ _ _ _ _,
    ?_, ?_, ?_⟩
  · rw [randomWalkKernel_apply_singleton, hrw_pure, PMF.pure_apply,
      ite_eq_right (hne_s : nullWalkPoint d5Digraph d5DataNodes_nonempty ≠ s_split)]
  · intro hreach
    rw [ProbabilityTheory.Kernel.reaches_def] at hreach
    obtain ⟨n, hn⟩ := hreach
    rw [randomWalkKernel_pow_of_pure p s_split hrw_pure n s₀] at hn
    simp [PMF.pure_apply, hne_s] at hn
  · intro hirr
    rw [ProbabilityTheory.Kernel.isIrreducible_count_iff_forall_reaches] at hirr
    have hreach := hirr s_split s₀
    rw [ProbabilityTheory.Kernel.reaches_def] at hreach
    obtain ⟨n, hn⟩ := hreach
    rw [randomWalkKernel_pow_of_pure p s_split hrw_pure n s₀] at hn
    simp [PMF.pure_apply, hne_s] at hn

end DisproofNotIrreducible

section DisproofStepReversibilityFalse

/-- 6-vertex weakly connected DAG (`0:θ₁, 1:θ₂, 2:X₁, 3:X₂, 4:θ₀, 5:X₃`) with edges
`0 → 2`, `1 → 3`, `2 → 4`, `3 → 4`, `4 → 5`. -/
def d6Digraph : Digraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5)

/-- Data node subset `X₆ = {2, 3, 5}` (`{X₁, X₂, X₃}`) of `d6Digraph`. -/
def d6DataNodes : Finset (Fin 6) := {2, 3, 5}

theorem d6DataNodes_nonempty : d6DataNodes.Nonempty := ⟨2, by decide⟩

theorem d6Digraph_isAcyclic : d6Digraph.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_exists_equiv_fin]
  refine ⟨Equiv.refl (Fin 6), fun u v huv ↦ ?_⟩
  dsimp only [d6Digraph] at huv
  fin_cases u <;> fin_cases v <;> revert huv <;> decide

theorem d6Digraph_connected : d6Digraph.toSimpleGraphInclusive.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨4, fun v ↦ ?_⟩
  have h24 : d6Digraph.toSimpleGraphInclusive.Adj 4 2 :=
    ⟨by decide, Or.inr (by dsimp only [d6Digraph]; decide)⟩
  have h34 : d6Digraph.toSimpleGraphInclusive.Adj 4 3 :=
    ⟨by decide, Or.inr (by dsimp only [d6Digraph]; decide)⟩
  have h54 : d6Digraph.toSimpleGraphInclusive.Adj 4 5 :=
    ⟨by decide, Or.inl (by dsimp only [d6Digraph]; decide)⟩
  have h02 : d6Digraph.toSimpleGraphInclusive.Adj 2 0 :=
    ⟨by decide, Or.inr (by dsimp only [d6Digraph]; decide)⟩
  have h13 : d6Digraph.toSimpleGraphInclusive.Adj 3 1 :=
    ⟨by decide, Or.inr (by dsimp only [d6Digraph]; decide)⟩
  fin_cases v
  · exact h24.reachable.trans h02.reachable
  · exact h34.reachable.trans h13.reachable
  · exact h24.reachable
  · exact h34.reachable
  · exact SimpleGraph.Reachable.refl 4
  · exact h54.reachable

/-- Non-vacuous positive Boolean CPT family on `d6Digraph`. -/
noncomputable def d6BoolCPT (v : Fin 6)
    (_pa : ∀ _ : d6Digraph.inNeighborSet v, Bool) (_val : Bool) : ℝ :=
  1 / 2

theorem isCondProbTableFamily_d6BoolCPT :
    ProbabilityTheory.IsCondProbTableFamily (α := fun _ ↦ Bool) d6Digraph d6BoolCPT := by
  rw [ProbabilityTheory.isCondProbTableFamily_iff]
  intro v pa
  refine ⟨fun _ ↦ by dsimp only [d6BoolCPT]; norm_num, ?_⟩
  rw [Fintype.sum_bool]
  dsimp only [d6BoolCPT]; norm_num

private lemma mem_moduleVertices_d6_zero_iff {B : Finset (Fin 6)} (hB : B ⊆ d6DataNodes) :
    (0 : Fin 6) ∈ moduleVertices d6Digraph d6DataNodes B ↔ (2 : Fin 6) ∈ B := by
  constructor
  · intro h0
    rcases mem_moduleVertices_iff_mem_or_adj_reachableAvoiding.mp h0 with
      h0B | ⟨w, Y, _, h0w, hreach⟩
    · exact absurd (hB h0B) (by decide)
    · dsimp only [d6Digraph] at h0w
      have hw2 : w = 2 := by fin_cases w <;> revert h0w <;> decide
      subst hw2
      obtain ⟨q, hq⟩ := TauCeti.reachableAvoiding_def.mp hreach
      have hnot := hq 2 (head_mem_of_arrowWalk q)
      by_contra h2B
      exact hnot ⟨by decide, h2B⟩
  · intro h2B
    exact mem_moduleVertices_iff_mem_or_adj_reachableAvoiding.mpr
      (Or.inr ⟨2, 2, h2B, Or.inl ⟨rfl, rfl⟩,
        TauCeti.reachableAvoiding_def.mpr ⟨.nil 2, fun z hz ↦ by
          rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hz; subst hz; simp [h2B]⟩⟩)

private lemma mem_moduleVertices_d6_one_iff {B : Finset (Fin 6)} (hB : B ⊆ d6DataNodes) :
    (1 : Fin 6) ∈ moduleVertices d6Digraph d6DataNodes B ↔ (3 : Fin 6) ∈ B := by
  constructor
  · intro h1
    rcases mem_moduleVertices_iff_mem_or_adj_reachableAvoiding.mp h1 with
      h1B | ⟨w, Y, _, h1w, hreach⟩
    · exact absurd (hB h1B) (by decide)
    · dsimp only [d6Digraph] at h1w
      have hw3 : w = 3 := by fin_cases w <;> revert h1w <;> decide
      subst hw3
      obtain ⟨q, hq⟩ := TauCeti.reachableAvoiding_def.mp hreach
      have hnot := hq 3 (head_mem_of_arrowWalk q)
      by_contra h3B
      exact hnot ⟨by decide, h3B⟩
  · intro h3B
    exact mem_moduleVertices_iff_mem_or_adj_reachableAvoiding.mpr
      (Or.inr ⟨3, 3, h3B, Or.inr (Or.inl ⟨rfl, rfl⟩),
        TauCeti.reachableAvoiding_def.mpr ⟨.nil 3, fun z hz ↦ by
          rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hz; subst hz; simp [h3B]⟩⟩)

private lemma mem_moduleVertices_d6_four_iff {B : Finset (Fin 6)} (hB : B ⊆ d6DataNodes) :
    (4 : Fin 6) ∈ moduleVertices d6Digraph d6DataNodes B ↔ (5 : Fin 6) ∈ B := by
  constructor
  · intro h4
    rcases mem_moduleVertices_iff_mem_or_adj_reachableAvoiding.mp h4 with
      h4B | ⟨w, Y, _, h4w, hreach⟩
    · exact absurd (hB h4B) (by decide)
    · dsimp only [d6Digraph] at h4w
      have hw5 : w = 5 := by fin_cases w <;> revert h4w <;> decide
      subst hw5
      obtain ⟨q, hq⟩ := TauCeti.reachableAvoiding_def.mp hreach
      have hnot := hq 5 (head_mem_of_arrowWalk q)
      by_contra h5B
      exact hnot ⟨by decide, h5B⟩
  · intro h5B
    exact mem_moduleVertices_iff_mem_or_adj_reachableAvoiding.mpr
      (Or.inr ⟨5, 5, h5B, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))),
        TauCeti.reachableAvoiding_def.mpr ⟨.nil 5, fun z hz ↦ by
          rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hz; subst hz; simp [h5B]⟩⟩)

private lemma d6_reach_five {v : Fin 6} (h : Relation.ReflTransGen d6Digraph.Adj 5 v) : v = 5 := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨w, h5w, -⟩
  · rfl
  · exfalso; dsimp only [d6Digraph] at h5w; fin_cases w <;> revert h5w <;> decide

private lemma d6_reach_four {v : Fin 6} (h : Relation.ReflTransGen d6Digraph.Adj 4 v) :
    v = 4 ∨ v = 5 := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨w, h4w, hwv⟩
  · exact Or.inl rfl
  · dsimp only [d6Digraph] at h4w
    have hw5 : w = 5 := by fin_cases w <;> revert h4w <;> decide
    exact Or.inr (d6_reach_five (hw5 ▸ hwv))

private lemma d6_reach_three {v : Fin 6} (h : Relation.ReflTransGen d6Digraph.Adj 3 v) :
    v = 3 ∨ v = 4 ∨ v = 5 := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨w, h3w, hwv⟩
  · exact Or.inl rfl
  · dsimp only [d6Digraph] at h3w
    have hw4 : w = 4 := by fin_cases w <;> revert h3w <;> decide
    exact Or.inr (d6_reach_four (hw4 ▸ hwv))

private lemma d6_reach_two {v : Fin 6} (h : Relation.ReflTransGen d6Digraph.Adj 2 v) :
    v = 2 ∨ v = 4 ∨ v = 5 := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨w, h2w, hwv⟩
  · exact Or.inl rfl
  · dsimp only [d6Digraph] at h2w
    have hw4 : w = 4 := by fin_cases w <;> revert h2w <;> decide
    exact Or.inr (d6_reach_four (hw4 ▸ hwv))

private lemma moduleVertices_d6_two :
    moduleVertices d6Digraph d6DataNodes ({2} : Finset (Fin 6)) = {0, 2} := by
  ext v
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hv
    rcases mem_moduleVertices_iff_mem_or_adj_reachableAvoiding.mp hv with
      hvB | ⟨w, Y, hYB, hvw, hreach⟩
    · right; exact Finset.mem_singleton.mp hvB
    · have hY2 : Y = 2 := Finset.mem_singleton.mp hYB
      subst hY2
      obtain ⟨q, -⟩ := TauCeti.reachableAvoiding_def.mp hreach
      have hw2 := Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q⟩
      dsimp only [d6Digraph] at hvw
      fin_cases v
      · left; rfl
      · exfalso
        have hw3 : w = 3 := by fin_cases w <;> revert hvw <;> decide
        subst hw3; rcases d6_reach_three hw2 with h | h | h <;> simp at h
      · right; rfl
      · exfalso
        have hw4 : w = 4 := by fin_cases w <;> revert hvw <;> decide
        subst hw4; rcases d6_reach_four hw2 with h | h <;> simp at h
      · exfalso
        have hw5 : w = 5 := by fin_cases w <;> revert hvw <;> decide
        subst hw5; have := d6_reach_five hw2; simp at this
      · exfalso; fin_cases w <;> revert hvw <;> decide
  · rintro (rfl | rfl)
    · exact (mem_moduleVertices_d6_zero_iff (by decide)).mpr (by decide)
    · exact subset_moduleVertices d6Digraph d6DataNodes {2} (Finset.mem_singleton_self 2)

private lemma moduleVertices_d6_three :
    moduleVertices d6Digraph d6DataNodes ({3} : Finset (Fin 6)) = {1, 3} := by
  ext v
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hv
    rcases mem_moduleVertices_iff_mem_or_adj_reachableAvoiding.mp hv with
      hvB | ⟨w, Y, hYB, hvw, hreach⟩
    · right; exact Finset.mem_singleton.mp hvB
    · have hY3 : Y = 3 := Finset.mem_singleton.mp hYB
      subst hY3
      obtain ⟨q, -⟩ := TauCeti.reachableAvoiding_def.mp hreach
      have hw3 := Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q⟩
      dsimp only [d6Digraph] at hvw
      fin_cases v
      · exfalso
        have hw2 : w = 2 := by fin_cases w <;> revert hvw <;> decide
        subst hw2; rcases d6_reach_two hw3 with h | h | h <;> simp at h
      · left; rfl
      · exfalso
        have hw4 : w = 4 := by fin_cases w <;> revert hvw <;> decide
        subst hw4; rcases d6_reach_four hw3 with h | h <;> simp at h
      · right; rfl
      · exfalso
        have hw5 : w = 5 := by fin_cases w <;> revert hvw <;> decide
        subst hw5; have := d6_reach_five hw3; simp at this
      · exfalso; fin_cases w <;> revert hvw <;> decide
  · rintro (rfl | rfl)
    · exact (mem_moduleVertices_d6_one_iff (by decide)).mpr (by decide)
    · exact subset_moduleVertices d6Digraph d6DataNodes {3} (Finset.mem_singleton_self 3)

private lemma moduleVertices_d6_two_three :
    moduleVertices d6Digraph d6DataNodes ({2, 3} : Finset (Fin 6)) = {0, 1, 2, 3} := by
  rw [show ({2, 3} : Finset (Fin 6)) = {2} ∪ {3} by rfl, moduleVertices_union,
    moduleVertices_d6_two, moduleVertices_d6_three]
  ext v; simp; omega

private lemma moduleVertices_d6_five :
    moduleVertices d6Digraph d6DataNodes ({5} : Finset (Fin 6)) = {2, 3, 4, 5} := by
  ext v
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hv
    rcases mem_moduleVertices_iff_mem_or_adj_reachableAvoiding.mp hv with
      hvB | ⟨w, Y, hYB, hvw, hreach⟩
    · right; right; right; exact Finset.mem_singleton.mp hvB
    · have hY5 : Y = 5 := Finset.mem_singleton.mp hYB
      subst hY5
      dsimp only [d6Digraph] at hvw
      fin_cases v
      · exfalso
        have hw2 : w = 2 := by fin_cases w <;> revert hvw <;> decide
        subst hw2
        obtain ⟨q, hq⟩ := TauCeti.reachableAvoiding_def.mp hreach
        exact hq 2 (head_mem_of_arrowWalk q) ⟨by decide, by decide⟩
      · exfalso
        have hw3 : w = 3 := by fin_cases w <;> revert hvw <;> decide
        subst hw3
        obtain ⟨q, hq⟩ := TauCeti.reachableAvoiding_def.mp hreach
        exact hq 3 (head_mem_of_arrowWalk q) ⟨by decide, by decide⟩
      · left; rfl
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; rfl
  · rintro (rfl | rfl | rfl | rfl)
    · exact mem_moduleVertices_iff_mem_or_adj_reachableAvoiding.mpr
        (Or.inr ⟨4, 5, Finset.mem_singleton_self 5, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
          TauCeti.reachableAvoiding_def.mpr
            ⟨(TauCeti.ArrowWalk.nil 4).cons ⟨by dsimp only [d6Digraph]; decide⟩,
              fun z hz ↦ by
                rw [TauCeti.ArrowWalk.vertices_cons] at hz
                simp only [TauCeti.ArrowWalk.vertices_nil, List.concat_cons, List.concat_nil,
                  List.mem_cons, List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl <;> decide⟩⟩)
    · exact mem_moduleVertices_iff_mem_or_adj_reachableAvoiding.mpr
        (Or.inr ⟨4, 5, Finset.mem_singleton_self 5, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
          TauCeti.reachableAvoiding_def.mpr
            ⟨(TauCeti.ArrowWalk.nil 4).cons ⟨by dsimp only [d6Digraph]; decide⟩,
              fun z hz ↦ by
                rw [TauCeti.ArrowWalk.vertices_cons] at hz
                simp only [TauCeti.ArrowWalk.vertices_nil, List.concat_cons, List.concat_nil,
                  List.mem_cons, List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl <;> decide⟩⟩)
    · exact (mem_moduleVertices_d6_four_iff (by decide)).mpr (by decide)
    · exact subset_moduleVertices d6Digraph d6DataNodes {5} (Finset.mem_singleton_self 5)

/-- **Standing hypotheses for `d6Digraph`**: for **every** partition `P : Finpartition d6DataNodes`,
`d6Digraph` has zero isolated parameters (`Θ_S = ∅`), connected `undirectedModuleGraph`, empty
`sharedParams`, and every block contains a unique-module parameter (`post_unique` assumption). -/
theorem d6_standing_hypotheses (P : Finpartition d6DataNodes) :
    isolatedParams d6Digraph d6DataNodes P = ∅ ∧
      (undirectedModuleGraph d6Digraph d6DataNodes P).Connected ∧
      sharedParams d6Digraph d6DataNodes P = ∅ ∧
      (∀ B : P.parts, ∃ θ ∈ uniqueParams d6Digraph d6DataNodes P,
        θ ∈ moduleVertices d6Digraph d6DataNodes B.1) := by
  have huniq_node : ∀ {x θ : Fin 6}, (x = 2 ∧ θ = 0) ∨ (x = 3 ∧ θ = 1) ∨ (x = 5 ∧ θ = 4) →
      θ ∈ uniqueParams d6Digraph d6DataNodes P ∧
        ∀ B : P.parts, θ ∈ moduleVertices d6Digraph d6DataNodes B.1 ↔ x ∈ B.1 := by
    intro x θ hxθ
    have hmem : ∀ B : P.parts, θ ∈ moduleVertices d6Digraph d6DataNodes B.1 ↔ x ∈ B.1 := by
      intro B
      rcases hxθ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mem_moduleVertices_d6_zero_iff (P.le B.2)
      · exact mem_moduleVertices_d6_one_iff (P.le B.2)
      · exact mem_moduleVertices_d6_four_iff (P.le B.2)
    have hx_in : x ∈ d6DataNodes := by rcases hxθ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have hθ_out : θ ∉ d6DataNodes := by rcases hxθ with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    obtain ⟨B₀, hB₀p, hxB₀⟩ := P.exists_mem hx_in
    have hB₀ : (⟨B₀, hB₀p⟩ : P.parts) ∈ moduleSetOfParam d6Digraph d6DataNodes P θ :=
      mem_moduleSetOfParam_iff.mpr ((hmem ⟨B₀, hB₀p⟩).mpr hxB₀)
    have hcard : (moduleSetOfParam d6Digraph d6DataNodes P θ).card = 1 := by
      have hsub : moduleSetOfParam d6Digraph d6DataNodes P θ ⊆ {⟨B₀, hB₀p⟩} := by
        intro B hB
        rw [Finset.mem_singleton]
        rw [mem_moduleSetOfParam_iff] at hB
        have hxB : x ∈ B.1 := (hmem B).mp hB
        exact Subtype.ext (P.eq_of_mem_parts B.2 hB₀p hxB hxB₀)
      have hle := Finset.card_le_card hsub
      have hpos := Finset.card_pos.mpr ⟨_, hB₀⟩
      simp only [Finset.card_singleton] at hle
      omega
    exact ⟨mem_uniqueParams_iff.mpr ⟨hθ_out, hcard⟩, hmem⟩
  obtain ⟨h0U, h0mem⟩ := huniq_node (x := 2) (θ := 0) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨h1U, h1mem⟩ := huniq_node (x := 3) (θ := 1) (Or.inr (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨h4U, h4mem⟩ := huniq_node (x := 5) (θ := 4) (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hfin6 : ∀ θ : Fin 6, θ = 0 ∨ θ = 1 ∨ θ = 2 ∨ θ = 3 ∨ θ = 4 ∨ θ = 5 := by
    intro θ
    rcases θ with ⟨n, hn⟩
    match n with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr (Or.inl rfl)
    | 2 => exact Or.inr (Or.inr (Or.inl rfl))
    | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    | n + 6 => omega
  have hisol : isolatedParams d6Digraph d6DataNodes P = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro θ hθ
    rw [mem_isolatedParams_iff] at hθ
    rcases hfin6 θ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd ((mem_uniqueParams_iff.mp h0U).2) (by omega)
    · exact absurd ((mem_uniqueParams_iff.mp h1U).2) (by omega)
    · exact absurd (by decide : (2 : Fin 6) ∈ d6DataNodes) hθ.1
    · exact absurd (by decide : (3 : Fin 6) ∈ d6DataNodes) hθ.1
    · exact absurd ((mem_uniqueParams_iff.mp h4U).2) (by omega)
    · exact absurd (by decide : (5 : Fin 6) ∈ d6DataNodes) hθ.1
  have hshared : sharedParams d6Digraph d6DataNodes P = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro θ hθ
    rw [mem_sharedParams_iff] at hθ
    rcases hfin6 θ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd ((mem_uniqueParams_iff.mp h0U).2) (by omega)
    · exact absurd ((mem_uniqueParams_iff.mp h1U).2) (by omega)
    · exact absurd (by decide : (2 : Fin 6) ∈ d6DataNodes) hθ.1
    · exact absurd (by decide : (3 : Fin 6) ∈ d6DataNodes) hθ.1
    · exact absurd ((mem_uniqueParams_iff.mp h4U).2) (by omega)
    · exact absurd (by decide : (5 : Fin 6) ∈ d6DataNodes) hθ.1
  refine ⟨hisol, undirectedModuleGraph_connected_of_connected d6DataNodes_nonempty
      d6Digraph_connected hisol, hshared, fun B ↦ ?_⟩
  obtain ⟨x, hxB⟩ := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot B.2)
  have hxD := P.le B.2 hxB
  have hcases : x = 2 ∨ x = 3 ∨ x = 5 := by fin_cases x <;> revert hxD <;> decide
  rcases hcases with rfl | rfl | rfl
  · exact ⟨0, h0U, (h0mem B).mpr hxB⟩
  · exact ⟨1, h1U, (h1mem B).mpr hxB⟩
  · exact ⟨4, h4U, (h4mem B).mpr hxB⟩

/-- **Formal Disproof of Step-Level & Markov Reversibility (`\label{irreducibility}`,
`main.tex:403-405, 420-430`)**: on the 6-vertex weakly connected DAG `d6Digraph` (which satisfies
`d6_standing_hypotheses` for every partition), splitting `{2, 3}` in `P₁ = {{2, 3}, {5}}` moves
from `s₁` to `s₂` with positive probability `0 < κ s₁ {s₂}`, whereas `M({2}) ∩ M({3}) = ∅`
precludes any reverse transition in `step2aMoves`, so `κ s₂ {s₁} = 0`; in particular `κ` cannot be
reversible (`¬ κ.IsReversible π`) with respect to any measure `π` assigning `0 < π {s₁}`. -/
theorem irreducibility_step_reversibility_false (p : WalkParams) :
    let κ := randomWalkKernel d6Digraph d6DataNodes p
    ∃ s₁ s₂ : CutWalkPoint d6Digraph d6DataNodes,
      0 < κ s₁ {s₂} ∧ κ s₂ {s₁} = 0 ∧
      ∀ π : MeasureTheory.Measure (CutWalkPoint d6Digraph d6DataNodes),
        0 < π {s₁} → ¬ κ.IsReversible π := by
  classical
  let P₁ : Finpartition d6DataNodes :=
    { parts := {({2, 3} : Finset (Fin 6)), ({5} : Finset (Fin 6))}
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro A hA B hB hne
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
        rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
        · exact absurd rfl hne
        · decide
        · decide
        · exact absurd rfl hne
      sup_parts := by
        ext v
        simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_singleton,
          exists_eq_or_imp, exists_eq_left]
        fin_cases v <;> decide
      bot_notMem := by
        rw [Finset.bot_eq_empty]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact not_or.mpr ⟨by decide, by decide⟩ }
  have hP₁_parts : P₁.parts = {({2, 3} : Finset (Fin 6)), ({5} : Finset (Fin 6))} := by rfl
  let B₁₂ : P₁.parts := ⟨{2, 3}, by rw [hP₁_parts]; exact Finset.mem_insert_self _ _⟩
  let B₃ : P₁.parts := ⟨{5}, by rw [hP₁_parts]; exact Finset.mem_insert_of_mem (by simp)⟩
  have hne_finset : ({2, 3} : Finset (Fin 6)) ≠ ({5} : Finset (Fin 6)) := by decide
  have hB₁₂_ne : B₁₂ ≠ B₃ := fun h ↦ hne_finset (congrArg Subtype.val h)
  have hP₁_cases : ∀ B : P₁.parts, B = B₁₂ ∨ B = B₃ := by
    intro B
    have h : B.1 ∈ ({({2, 3} : Finset (Fin 6)), ({5} : Finset (Fin 6))} :
        Finset (Finset (Fin 6))) := hP₁_parts ▸ B.2
    rw [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have hP₁_card : Fintype.card P₁.parts = 2 := by
    rw [Fintype.card_coe, hP₁_parts]; decide
  let S₁_raw : Fin 2 ≃ P₁.parts :=
    { toFun := fun i ↦ if i = 0 then B₁₂ else B₃
      invFun := fun B ↦ if B = B₁₂ then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [hB₁₂_ne.symm]
      right_inv := fun B ↦ by
        rcases hP₁_cases B with rfl | rfl
        · simp
        · simp [hB₁₂_ne.symm] }
  let S₁ : Fin (Fintype.card P₁.parts) ≃ P₁.parts :=
    (Fin.castOrderIso hP₁_card).toEquiv.trans S₁_raw
  let G₁ : Digraph P₁.parts :=
    { Adj := fun A B ↦ A = B₁₂ ∧ B = B₃ }
  have hinter_12_3 : ¬ Disjoint (moduleVertices d6Digraph d6DataNodes B₁₂.1)
      (moduleVertices d6Digraph d6DataNodes B₃.1) := by
    change ¬ Disjoint (moduleVertices d6Digraph d6DataNodes {2, 3})
      (moduleVertices d6Digraph d6DataNodes {5})
    rw [moduleVertices_d6_two_three, moduleVertices_d6_five, Set.not_disjoint_iff]
    exact ⟨2, by simp, by simp⟩
  have hGM₁ : IsDirectedModuleGraph d6Digraph d6DataNodes P₁ G₁ := by
    rw [isDirectedModuleGraph_iff]
    refine ⟨?_, ?_⟩
    · rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
      refine ⟨?_, ?_⟩
      · ext A B
        simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, G₁]
        rintro ⟨⟨rfl, h⟩, ⟨rfl, _⟩⟩
        exact hB₁₂_ne h
      · ext A B
        simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj,
          undirectedModuleGraph_adj, G₁]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hB₁₂_ne, hinter_12_3⟩
          · exact ⟨hB₁₂_ne.symm, fun hd ↦ hinter_12_3 hd.symm⟩
        · rintro ⟨hne, _⟩
          rcases hP₁_cases A with rfl | rfl <;> rcases hP₁_cases B with rfl | rfl
          · exact absurd rfl hne
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hne
    · rw [Digraph.isAcyclic_iff_exists_equiv_fin]
      refine ⟨S₁.symm, ?_⟩
      rintro A B ⟨rfl, rfl⟩
      have h0 : (S₁.symm B₁₂).1 = 0 := by dsimp only [S₁, S₁_raw]; simp
      have h1 : (S₁.symm B₃).1 = 1 := by dsimp only [S₁, S₁_raw]; simp [hB₁₂_ne.symm]
      change (S₁.symm B₁₂).1 < (S₁.symm B₃).1
      omega
  have hS₁ : G₁.IsTopologicalOrdering S₁ := by
    rw [Digraph.isTopologicalOrdering_iff]
    intro i j hij ⟨hjB, hiB⟩
    have hj0 : j.1 = 0 := by
      have hj := congrArg (fun x ↦ (S₁.symm x).1) hjB
      rw [Equiv.symm_apply_apply] at hj
      have hB : (S₁.symm B₁₂).1 = 0 := by dsimp only [S₁, S₁_raw]; simp
      exact hj.trans hB
    have hi1 : i.1 = 1 := by
      have hi := congrArg (fun x ↦ (S₁.symm x).1) hiB
      rw [Equiv.symm_apply_apply] at hi
      have hB : (S₁.symm B₃).1 = 1 := by dsimp only [S₁, S₁_raw]; simp [hB₁₂_ne.symm]
      exact hi.trans hB
    have hij_nat : i.1 < j.1 := hij
    omega
  let s₁ : CutWalkPoint d6Digraph d6DataNodes :=
    { partition := P₁
      dirGraph := G₁
      isDirected := hGM₁
      ordering := S₁
      isTopological := hS₁
      decisionSet := fun _ _ _ ↦ allUpdateDecision _ }
  let K₁ : Finset (Fin 6) := {2}
  have hsub : K₁ ⊆ B₁₂.1 := by dsimp only [B₁₂, K₁]; decide
  have hK₁ : K₁.Nonempty := ⟨2, by dsimp only [K₁]; decide⟩
  have hK₂ : (B₁₂.1 \ K₁).Nonempty := ⟨3, by dsimp only [B₁₂, K₁]; decide⟩
  have hdisj : Disjoint K₁ (B₁₂.1 \ K₁) := disjoint_sdiff_self_right
  have hunion : K₁ ∪ (B₁₂.1 \ K₁) = B₁₂.1 := Finset.union_sdiff_of_subset hsub
  let P₂ := splitPartition P₁ B₁₂ hK₁ hK₂ hdisj hunion
  have hdiff : B₁₂.1 \ K₁ = ({3} : Finset (Fin 6)) := by dsimp only [B₁₂, K₁]; decide
  have hB₁₂_val : B₁₂.1 = ({2, 3} : Finset (Fin 6)) := rfl
  have hP₂_parts : P₂.parts = {({2} : Finset (Fin 6)), ({3} : Finset (Fin 6)),
      ({5} : Finset (Fin 6))} := by
    dsimp only [P₂]
    rw [splitPartition_parts, hB₁₂_val, hP₁_parts]
    dsimp only [K₁]
    decide
  let L₂ := splitBlockLeft P₁ B₁₂ hK₁ hK₂ hdisj hunion
  let R₂ := splitBlockRight P₁ B₁₂ hK₁ hK₂ hdisj hunion
  let T₂ : P₂.parts := ⟨{5}, by rw [hP₂_parts]; decide⟩
  have hLR₂ : L₂ ≠ R₂ := splitBlockLeft_ne_right _ _ hK₁ hK₂ hdisj hunion
  have hLT₂ : L₂ ≠ T₂ := fun h ↦ by
    have hv := congrArg Subtype.val h
    dsimp only [L₂, T₂] at hv
    rw [splitBlockLeft_val] at hv
    revert hv; dsimp only [K₁]; decide
  have hRT₂ : R₂ ≠ T₂ := fun h ↦ by
    have hv := congrArg Subtype.val h
    dsimp only [R₂, T₂] at hv
    rw [splitBlockRight_val, hdiff] at hv
    revert hv; decide
  have hP₂_cases : ∀ U : P₂.parts, U = L₂ ∨ U = R₂ ∨ U = T₂ := by
    intro U
    have hU : U.1 ∈ ({({2} : Finset (Fin 6)), ({3} : Finset (Fin 6)),
        ({5} : Finset (Fin 6))} : Finset (Finset (Fin 6))) := hP₂_parts ▸ U.2
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with h | h | h
    · exact Or.inl (Subtype.ext (h.trans (splitBlockLeft_val _ _ _ _ _ _).symm))
    · exact Or.inr (Or.inl (Subtype.ext (h.trans (hdiff ▸ (splitBlockRight_val _ _ _ _ _ _).symm))))
    · exact Or.inr (Or.inr (Subtype.ext h))
  have hP₂_card : Fintype.card P₂.parts = 3 := by
    rw [Fintype.card_coe, hP₂_parts]; decide
  let S₂_raw : Fin 3 ≃ P₂.parts :=
    { toFun := fun i ↦ if i = 0 then L₂ else if i = 1 then R₂ else T₂
      invFun := fun U ↦ if U = L₂ then 0 else if U = R₂ then 1 else 2
      left_inv := fun i ↦ by fin_cases i <;> simp [hLR₂.symm, hLT₂.symm, hRT₂.symm]
      right_inv := fun U ↦ by
        rcases hP₂_cases U with rfl | rfl | rfl
        · simp
        · simp [hLR₂.symm]
        · simp [hLT₂.symm, hRT₂.symm] }
  let S₂ : Fin (Fintype.card P₂.parts) ≃ P₂.parts :=
    (Fin.castOrderIso hP₂_card).toEquiv.trans S₂_raw
  let G₂ := splitDigraph d6Digraph d6DataNodes P₁ G₁ B₁₂ hK₁ hK₂ hdisj hunion true
  have hS₂ : G₂.IsTopologicalOrdering S₂ := by
    rw [Digraph.isTopologicalOrdering_iff]
    intro i j hij hji
    rw [splitDigraph_adj] at hji
    rcases hji with ⟨_, hcond⟩
    rcases hcond with ⟨hjL, hiR, _⟩ | ⟨-, -, hfalse⟩ | ⟨_, hadj1⟩
    · have hj_idx : j.1 = 0 := by
        have hj0 := congrArg (fun x ↦ (S₂.symm x).1) hjL
        rw [Equiv.symm_apply_apply] at hj0
        have hL0 : (S₂.symm L₂).1 = 0 := by dsimp only [S₂, S₂_raw]; simp
        exact hj0.trans hL0
      have hi_idx : i.1 = 1 := by
        have hi1 := congrArg (fun x ↦ (S₂.symm x).1) hiR
        rw [Equiv.symm_apply_apply] at hi1
        have hR1 : (S₂.symm R₂).1 = 1 := by dsimp only [S₂, S₂_raw]; simp [hLR₂.symm]
        exact hi1.trans hR1
      have hij_nat : i.1 < j.1 := hij
      omega
    · simp at hfalse
    · have h2 : S₂ i = T₂ := by
        have hB : splitMap P₁ B₁₂ hK₁ hK₂ hdisj hunion (S₂ i) = B₃ := hadj1.2
        rcases hP₂_cases (S₂ i) with hi | hi | hi
        · rw [hi, splitMap_left] at hB; exact absurd hB hB₁₂_ne
        · rw [hi, splitMap_right] at hB; exact absurd hB hB₁₂_ne
        · exact hi
      have hi2 : i.1 = 2 := by
        have hinv := congrArg (fun x ↦ (S₂.symm x).1) h2
        rw [Equiv.symm_apply_apply] at hinv
        have hT2 : (S₂.symm T₂).1 = 2 := by
          dsimp only [S₂, S₂_raw]
          simp [hLT₂.symm, hRT₂.symm]
        exact hinv.trans hT2
      have hj_lt : j.1 < 3 := by rw [← hP₂_card]; exact j.isLt
      have hij_nat : i.1 < j.1 := hij
      omega
  let s₂ := splitCutWalkPoint s₁ B₁₂ hK₁ hK₂ hdisj hunion true S₂ hS₂
    (fun _ ↦ true) (fun _ _ ↦ false) (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ 0)
    (fun _ ↦ ⟨0, by omega⟩)
  have hs₂_parts : s₂.partition.parts =
      {({2} : Finset (Fin 6)), ({3} : Finset (Fin 6)), ({5} : Finset (Fin 6))} := by
    dsimp only [s₂]
    rw [splitCutWalkPoint_partition]
    exact hP₂_parts
  have hs₂_cases : ∀ B : s₂.partition.parts,
      B.1 = ({2} : Finset (Fin 6)) ∨ B.1 = ({3} : Finset (Fin 6)) ∨
        B.1 = ({5} : Finset (Fin 6)) := by
    intro B
    have hB : B.1 ∈ ({({2} : Finset (Fin 6)), ({3} : Finset (Fin 6)),
        ({5} : Finset (Fin 6))} : Finset (Finset (Fin 6))) := hs₂_parts ▸ B.2
    simpa using hB
  have hs_ne : s₁ ≠ s₂ := by
    intro heq
    have hc := congrArg (fun s : CutWalkPoint d6Digraph d6DataNodes ↦ s.partition.parts.card) heq
    have h1 : s₁.partition.parts.card = 2 := by rw [← Fintype.card_coe]; exact hP₁_card
    have h2 : s₂.partition.parts.card = 3 := by rw [hs₂_parts]; decide
    omega
  have hs2_not_step1 : s₁ ∉ (step1PMF d6Digraph d6DataNodes p s₂).support := by
    rw [step1PMF_eq_pure_of_sharedParams_empty p (d6_standing_hypotheses s₂.partition).2.2.1,
      PMF.mem_support_pure_iff]
    exact hs_ne
  have hs2_not_step2b : s₁ ∉ (step2bPMF d6Digraph d6DataNodes p s₂).support := by
    have hle : ∀ B : s₂.partition.parts, B.1.card ≤ 1 := by
      intro B
      rcases hs₂_cases B with hB | hB | hB <;> rw [hB] <;> decide
    rw [step2bPMF_eq_pure_of_card_le_one p hle, PMF.mem_support_pure_iff]
    exact hs_ne
  have hs2_not_step2a : s₁ ∉ (step2aPMF s₂).support := by
    intro hmem
    rw [step2aPMF_def] at hmem
    rcases mem_support_uniformFinsetPick_imp hmem with ⟨-, hm⟩ | ⟨-, heq⟩
    · obtain ⟨A, B, hne, _, _, _, _, hadj, _, hs1_eq⟩ := mem_step2aMoves_imp hm
      have hdir := (isDirectedModuleGraph_iff d6Digraph d6DataNodes s₂.partition).mp s₂.isDirected
      rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse] at hdir
      have hH : (s₂.dirGraph ⊔ s₂.dirGraph.reverse).Adj A B := Or.inl hadj
      rw [hdir.1.2, SimpleGraph.toDigraph_adj, undirectedModuleGraph_adj] at hH
      have hB₁₂_mem : ({2, 3} : Finset (Fin 6)) ∈ s₁.partition.parts := B₁₂.2
      have hp_eq : s₁.partition = mergePartition s₂.partition hne :=
        (congrArg CutWalkPoint.partition hs1_eq).trans (mergeCutWalkPoint_partition _ _ _ _ _ _)
      rw [hp_eq, mergePartition_parts, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_erase] at hB₁₂_mem
      rcases hB₁₂_mem with hmerge | ⟨_, _, hmem2⟩
      · have hdisj_23 : Disjoint (moduleVertices d6Digraph d6DataNodes ({2} : Finset (Fin 6)))
            (moduleVertices d6Digraph d6DataNodes ({3} : Finset (Fin 6))) := by
          rw [moduleVertices_d6_two, moduleVertices_d6_three, Set.disjoint_left]
          rintro v (rfl | rfl) <;> simp
        rcases hs₂_cases A with hA | hA | hA <;> rcases hs₂_cases B with hB | hB | hB
        · exact hne (Subtype.ext (hA.trans hB.symm))
        · rw [hA, hB] at hH; exact hH.2 hdisj_23
        · have h5in : (5 : Fin 6) ∈ A.1 ∪ B.1 := Finset.mem_union_right A.1 (by rw [hB]; decide)
          rw [← hmerge] at h5in; revert h5in; decide
        · rw [hA, hB] at hH; exact hH.2 hdisj_23.symm
        · exact hne (Subtype.ext (hA.trans hB.symm))
        · have h5in : (5 : Fin 6) ∈ A.1 ∪ B.1 := Finset.mem_union_right A.1 (by rw [hB]; decide)
          rw [← hmerge] at h5in; revert h5in; decide
        · have h5in : (5 : Fin 6) ∈ A.1 ∪ B.1 := Finset.mem_union_left B.1 (by rw [hA]; decide)
          rw [← hmerge] at h5in; revert h5in; decide
        · have h5in : (5 : Fin 6) ∈ A.1 ∪ B.1 := Finset.mem_union_left B.1 (by rw [hA]; decide)
          rw [← hmerge] at h5in; revert h5in; decide
        · exact hne (Subtype.ext (hA.trans hB.symm))
      · change ({2, 3} : Finset (Fin 6)) ∈ s₂.partition.parts at hmem2
        rw [hs₂_parts] at hmem2
        revert hmem2; decide
    · exact hs_ne heq
  have hzero : randomWalkKernel d6Digraph d6DataNodes p s₂ {s₁} = 0 := by
    rw [randomWalkKernel_apply_singleton]
    by_contra hne0
    have hmem : s₁ ∈ (randomWalkPMF d6Digraph d6DataNodes p s₂).support := by
      rw [PMF.mem_support_iff]; exact hne0
    rw [randomWalkPMF_def, PMF.mem_support_bind_iff] at hmem
    obtain ⟨b1, -, hb1⟩ := hmem
    cases b1
    · rw [Bool.cond_false, PMF.mem_support_bind_iff] at hb1
      obtain ⟨b2, -, hb2⟩ := hb1
      cases b2
      · exact hs2_not_step2b hb2
      · exact hs2_not_step2a hb2
    · exact hs2_not_step1 hb1
  have hord₂ : SplitPreservesOrder s₁ B₁₂ hK₁ hK₂ hdisj hunion S₂ := by
    rw [splitPreservesOrder_iff]
    intro U W hUL hUR hWL hWR hlt
    have hUT : U = T₂ := ((hP₂_cases U).resolve_left hUL).resolve_left hUR
    have hWT : W = T₂ := ((hP₂_cases W).resolve_left hWL).resolve_left hWR
    subst hUT; subst hWT
    exact absurd hlt (lt_irrefl _)
  have hpos_s₁_s₂ : 0 < randomWalkKernel d6Digraph d6DataNodes p s₁ {s₂} :=
    pos_randomWalkKernel_of_split p s₁ B₁₂ hsub hK₁ hK₂ true S₂ hS₂ hord₂ _ _ _ _ _ _
  refine ⟨s₁, s₂, hpos_s₁_s₂, hzero, fun π hπ hrev ↦ ?_⟩
  rw [ProbabilityTheory.Kernel.isReversible_iff_singleton] at hrev
  have heq := hrev s₁ s₂
  rw [hzero, mul_zero] at heq
  have hpos : 0 < π {s₁} * randomWalkKernel d6Digraph d6DataNodes p s₁ {s₂} :=
    ENNReal.mul_pos hπ.ne' hpos_s₁_s₂.ne'
  rw [heq] at hpos
  exact lt_irrefl 0 hpos

end DisproofStepReversibilityFalse

end Papers.arxiv_2311_05248
