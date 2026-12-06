module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Ravindra, Sanghita Ghosh, and
   Abraham V. M., "Odd sun-free Triangulated Graphs are $S$-perfect", arXiv:2305.03540 (v1),
   https://arxiv.org/abs/2305.03540v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2305_03540.CyclesAndPaths
public import Papers.arxiv_2305_03540.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Structural Lemmas for Star-Perfection, Simplicial Vertices, Minimal $S$-Imperfect Graphs,
  and Suns

Formalization of structural lemmas from Section 2 of G. Ravindra, Sanghita Ghosh, and
Abraham V. M., *Odd sun-free Triangulated Graphs are $S$-perfect* (`arXiv:2305.03540v1`),
under standard Lean axioms:

1. **Star-perfect forbidden cycles (`sperfect`)**: every star-perfect graph is
   $(C_3, C_{3k+1}, C_{3k+2})$-free ($k \ge 1$).
2. **Simplicial vertices via unique maximal cliques (`unilemma` bridge)**: characterization of
   `IsSimplicial` by uniqueness of the containing maximal clique and existence on nonempty finite
   chordal graphs.
3. **Minimal $S$-imperfect simplicial lemmas (`anyv`, `l1`, `implemma`)**:
   $\gamma(G) = \alpha_S(G) + 1$ in the presence of a simplicial vertex or chordality,
   neighborhood non-inclusion around a simplicial vertex, and induced embedding of any finite
   graph into an extended sun.
4. **Block and Hamiltonicity of $k$-suns**: every $k$-sun is a single block (`IsBlock Set.univ`)
   and is Hamiltonian.

## Main declarations

- `IsStarPerfect.not_hasInducedCycle_three`, `IsStarPerfect.cliqueFree_three`,
  `IsStarPerfect.not_hasInducedCycle_three_mul_add_one`,
  `IsStarPerfect.not_hasInducedCycle_three_mul_add_two`, `IsStarPerfect.forbidden_cycles`.
- `isSimplicial_iff_existsUnique_maximal_isClique`,
  `isSimplicial_iff_existsUnique_mem_maximalCliquesFinset`, `exists_isSimplicial_maximal_clique`.
- `IsMinimalSImperfect.dominationNumber_eq_sIndepNumber_add_one_of_isSimplicial`,
  `IsMinimalSImperfect.dominationNumber_eq_sIndepNumber_add_one_of_isChordal`,
  `not_neighborSet_subset_of_isSimplicial`,
  `IsMinimalSImperfect.not_closedNeighborSet_subset_of_isSimplicial`,
  `exists_isExtendedSun_embedding`.
- `IsSun.isBlock_univ`, `IsSun.isHamiltonian`.

## Source correspondence

`main.tex` (`arXiv:2305.03540v1`):
- `sperfect` (lines 134–136), `unilemma` (lines 84, 159–161), `anyv` (lines 162–170),
  `hamiltonian` (lines 178–185), `implemma` (lines 187–193), and `l1` (lines 246–249).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_03540

open SimpleGraph

/-! ### 1. Star-Perfect Forbidden Cycles -/

section StarPerfectForbiddenCycles

private lemma not_isStarPerfect_cycleGraph_three : ¬ IsStarPerfect (cycleGraph 3) := by
  intro h
  have hs1 : sIndepNumber (cycleGraph 3) = 1 := by
    rw [cycleGraph_three_eq_top, sIndepNumber_top]
  have hiso : (cycleGraph 3).induce (Finset.univ : Finset (Fin 3)) ≃g cycleGraph 3 := by
    rw [Finset.coe_univ]; exact (cycleGraph 3).induceUnivIso
  have hcov1 : inducedStarCoverNumber (cycleGraph 3) = 1 := by
    have heq := h Finset.univ
    rwa [iso_inducedStarCoverNumber_eq hiso, iso_sIndepNumber_eq hiso, hs1] at heq
  obtain ⟨ℱ, hℱ, hcard⟩ :=
    exists_isInducedStarCover_card_eq_inducedStarCoverNumber (cycleGraph 3)
  rw [hcov1] at hcard
  obtain ⟨P, rfl⟩ := Finset.card_eq_one.mp hcard
  have hP_univ : P = Finset.univ := Finset.eq_univ_iff_forall.mpr fun v ↦ by
    obtain ⟨Q, hQ, hvQ⟩ := hℱ.exists_mem v
    rwa [Finset.mem_singleton.mp hQ] at hvQ
  have hP_star : ((cycleGraph 3).induce (P : Set (Fin 3))).IsStar :=
    hℱ.isStar_induce (Finset.mem_singleton_self P)
  subst hP_univ
  have hacyc : (cycleGraph 3).IsAcyclic := (hiso.isAcyclic_iff).mp hP_star.isTree.isAcyclic
  exact (hasInducedCycle_three_iff_not_cliqueFree (cycleGraph 3)).mp
    (.self 3) hacyc.cliqueFree_three

/-- A star-perfect graph contains no induced `3`-cycle. -/
theorem IsStarPerfect.not_hasInducedCycle_three {V : Type*} {G : SimpleGraph V}
    (h : IsStarPerfect G) : ¬ G.HasInducedCycle 3 := by
  rintro ⟨f⟩
  exact not_isStarPerfect_cycleGraph_three (h.of_embedding f)

/-- A star-perfect graph is triangle-free. -/
theorem IsStarPerfect.cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (h : IsStarPerfect G) : G.CliqueFree 3 :=
  (cliqueFree_three_iff_not_hasInducedCycle_three G).mpr h.not_hasInducedCycle_three

/-- A star-perfect graph contains no induced cycle of length `3 * k + 1` (`1 ≤ k`). -/
theorem IsStarPerfect.not_hasInducedCycle_three_mul_add_one {V : Type*} {G : SimpleGraph V}
    (h : IsStarPerfect G) {k : ℕ} (hk : 1 ≤ k) : ¬ G.HasInducedCycle (3 * k + 1) := by
  rintro ⟨f⟩
  exact (isMinimalSImperfect_cycleGraph_three_mul_add_one hk).not_isSPerfect
    (h.isSPerfect.of_embedding f)

/-- A star-perfect graph contains no induced cycle of length `3 * k + 2` (`1 ≤ k`). -/
theorem IsStarPerfect.not_hasInducedCycle_three_mul_add_two {V : Type*} {G : SimpleGraph V}
    (h : IsStarPerfect G) {k : ℕ} (hk : 1 ≤ k) : ¬ G.HasInducedCycle (3 * k + 2) := by
  rintro ⟨f⟩
  exact (isMinimalSImperfect_cycleGraph_three_mul_add_two hk).not_isSPerfect
    (h.isSPerfect.of_embedding f)

/-- Every star-perfect graph forbids induced cycles of length `3`, `3 * k + 1`, and `3 * k + 2`
for all `k ≥ 1`. -/
theorem IsStarPerfect.forbidden_cycles {V : Type*} {G : SimpleGraph V}
    (h : IsStarPerfect G) :
    ¬ G.HasInducedCycle 3 ∧
      ∀ k : ℕ, 1 ≤ k → ¬ G.HasInducedCycle (3 * k + 1) ∧ ¬ G.HasInducedCycle (3 * k + 2) :=
  ⟨h.not_hasInducedCycle_three, fun _ hk ↦
    ⟨h.not_hasInducedCycle_three_mul_add_one hk, h.not_hasInducedCycle_three_mul_add_two hk⟩⟩

end StarPerfectForbiddenCycles

/-! ### 2. Simplicial Vertices via Unique Maximal Cliques -/

section SimplicialUniqueClique

/-- A vertex `v` is simplicial in `G` iff it belongs to a unique inclusion-maximal clique of
`G`. -/
theorem isSimplicial_iff_existsUnique_maximal_isClique {V : Type*} {G : SimpleGraph V}
    (v : V) : G.IsSimplicial v ↔ ∃! C : Set V, Maximal G.IsClique C ∧ v ∈ C := by
  refine ⟨fun hv ↦ ?_, ?_⟩
  · have hcl : G.IsClique (G.closedNeighborSet v) := by
      rw [G.closedNeighborSet_def v]
      exact isClique_insert.mpr ⟨hv, fun _ hw _ ↦ hw⟩
    refine ⟨G.closedNeighborSet v, ⟨⟨hcl, fun T hT hsub w hw ↦ ?_⟩,
        G.self_mem_closedNeighborSet v⟩, fun C ⟨hC_max, hvC⟩ ↦ ?_⟩
    · by_cases hwv : w = v
      · exact hwv ▸ G.self_mem_closedNeighborSet v
      · exact G.neighborSet_subset_closedNeighborSet v
          (hT (hsub (G.self_mem_closedNeighborSet v)) hw (Ne.symm hwv))
    · have hC_sub : C ⊆ G.closedNeighborSet v := fun w hw ↦ by
        by_cases hwv : w = v
        · exact hwv ▸ G.self_mem_closedNeighborSet v
        · exact G.neighborSet_subset_closedNeighborSet v (hC_max.prop hvC hw (Ne.symm hwv))
      exact Set.Subset.antisymm hC_sub (hC_max.le_of_ge hcl hC_sub)
  · rintro ⟨C₀, ⟨hC₀_max, hvC₀⟩, huniq⟩ x hx y hy hxy
    have mem_C₀ : ∀ w ∈ G.neighborSet v, w ∈ C₀ := fun w hw ↦ by
      let S : Set (Set V) := {T : Set V | {v, w} ⊆ T ∧ G.IsClique T}
      have hvw_cl : G.IsClique ({v, w} : Set V) := by
        intro a ha b hb hab
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        exacts [(hab rfl).elim, hw, hw.symm, (hab rfl).elim]
      obtain ⟨M, hvwM, hMmax⟩ := zorn_subset_nonempty S (fun c hcS hc_chain ⟨T₀, hT₀⟩ ↦ by
        refine ⟨⋃₀ c, ⟨(hcS hT₀).1.trans (Set.subset_sUnion_of_mem hT₀), ?_⟩,
          fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
        intro a ⟨T₁, hT₁, ha₁⟩ b ⟨T₂, hT₂, hb₂⟩ hab
        rcases hc_chain.total hT₁ hT₂ with h12 | h21
        · exact (hcS hT₂).2 (h12 ha₁) hb₂ hab
        · exact (hcS hT₁).2 ha₁ (h21 hb₂) hab) {v, w} ⟨Set.Subset.rfl, hvw_cl⟩
      have hM_mem : M ∈ S := hMmax.prop
      have hM_max_cl : Maximal G.IsClique M :=
        ⟨hM_mem.2, fun T hTcl hMT ↦ hMmax.le_of_ge ⟨hM_mem.1.trans hMT, hTcl⟩ hMT⟩
      have hvM : v ∈ M := hM_mem.1 (Set.mem_insert v {w})
      have hwM : w ∈ M := hM_mem.1 (Set.mem_insert_of_mem v rfl)
      rw [← huniq M ⟨hM_max_cl, hvM⟩]
      exact hwM
    exact hC₀_max.prop (mem_C₀ x hx) (mem_C₀ y hy) hxy

/-- On a finite vertex type, `v` is simplicial in `G` iff it lies in a unique member of
`G.maximalCliquesFinset`. -/
theorem isSimplicial_iff_existsUnique_mem_maximalCliquesFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} (v : V) :
    G.IsSimplicial v ↔ ∃! C ∈ G.maximalCliquesFinset, v ∈ C := by
  classical
  rw [isSimplicial_iff_existsUnique_maximal_isClique]
  refine ⟨fun ⟨C, ⟨hCmax, hvC⟩, huniq⟩ ↦ ?_, fun ⟨C, ⟨hCmem, hvC⟩, huniq⟩ ↦ ?_⟩
  · let Cf : Finset V := (Set.toFinite C).toFinset
    have hCf_coe : (Cf : Set V) = C := Set.Finite.coe_toFinset _
    refine ⟨Cf, ⟨mem_maximalCliquesFinset_iff.mpr (hCf_coe.symm ▸ hCmax),
      Finset.mem_coe.mp (hCf_coe.symm ▸ hvC)⟩, fun D ⟨hDmem, hvD⟩ ↦ Finset.coe_injective ?_⟩
    exact hCf_coe ▸ huniq (D : Set V)
      ⟨maximal_isClique_of_mem_maximalCliquesFinset hDmem, hvD⟩
  · refine ⟨(C : Set V), ⟨maximal_isClique_of_mem_maximalCliquesFinset hCmem, hvC⟩,
      fun D ⟨hDmax, hvD⟩ ↦ ?_⟩
    let Df : Finset V := (Set.toFinite D).toFinset
    have hDf_coe : (Df : Set V) = D := Set.Finite.coe_toFinset _
    have hDf_eq : Df = C := huniq Df
      ⟨mem_maximalCliquesFinset_iff.mpr (hDf_coe.symm ▸ hDmax),
        Finset.mem_coe.mp (hDf_coe.symm ▸ hvD)⟩
    exact hDf_coe ▸ congrArg ((↑) : Finset V → Set V) hDf_eq

/-- Every nonempty finite chordal graph has a vertex belonging to a unique inclusion-maximal
clique. -/
theorem exists_isSimplicial_maximal_clique {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsChordal) :
    ∃ v : V, ∃! C : Set V, Maximal G.IsClique C ∧ v ∈ C :=
  let ⟨v, hv⟩ := hG.exists_isSimplicial
  ⟨v, (isSimplicial_iff_existsUnique_maximal_isClique v).mp hv⟩

end SimplicialUniqueClique

/-! ### 3. Minimal $S$-Imperfect Simplicial Lemmas and Extended Sun Embedding -/

section MinimalSImperfectSimplicial

private lemma mem_closedNeighborSet_comm_aux {V : Type*} (G : SimpleGraph V) (u v : V) :
    v ∈ G.closedNeighborSet u ↔ u ∈ G.closedNeighborSet v := by
  simp only [mem_closedNeighborSet, eq_comm, adj_comm]

/-- In a minimal $S$-imperfect graph having a simplicial vertex, the domination number equals the
$S$-independence number plus one. -/
theorem IsMinimalSImperfect.dominationNumber_eq_sIndepNumber_add_one_of_isSimplicial
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : IsMinimalSImperfect G)
    {v : V} (hv : G.IsSimplicial v) :
    G.dominationNumber = sIndepNumber G + 1 := by
  classical
  have hlt := hG.sIndepNumber_lt_dominationNumber
  obtain ⟨D', hD'_dom, hD'_card⟩ :=
    (G.deleteVertex v).exists_isDominatingSet_card_eq_dominationNumber
  let D : Finset V := insert v (D'.image Subtype.val)
  have hD_dom : G.IsDominatingSet (D : Set V) := fun w hw ↦ by
    have hwv : w ≠ v := fun heq ↦ hw (Finset.mem_coe.mpr (heq ▸ Finset.mem_insert_self _ _))
    have hwD' : (⟨w, hwv⟩ : {x : V // x ≠ v}) ∉ (D' : Set {x : V // x ≠ v}) := fun hmem ↦
      hw (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨⟨w, hwv⟩, hmem, rfl⟩)))
    obtain ⟨d', hd', hadj⟩ := hD'_dom ⟨w, hwv⟩ hwD'
    exact ⟨d'.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hd')),
      hadj⟩
  have hdom_le : G.dominationNumber ≤ (G.deleteVertex v).dominationNumber + 1 := by
    calc G.dominationNumber ≤ D.card := G.dominationNumber_le_of_isDominatingSet hD_dom
      _ ≤ (D'.image Subtype.val).card + 1 := Finset.card_insert_le _ _
      _ ≤ D'.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = (G.deleteVertex v).dominationNumber + 1 := by rw [hD'_card]
  have hdel_eq : (G.deleteVertex v).dominationNumber = sIndepNumber (G.deleteVertex v) :=
    (hG.2 v).dominationNumber_eq_sIndepNumber
  obtain ⟨T', hT'_ind, hT'_card⟩ := exists_isSIndepSet_card_eq_sIndepNumber (G.deleteVertex v)
  let T : Finset V := T'.image Subtype.val
  have hT_card : T.card = sIndepNumber (G.deleteVertex v) := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hT'_card]
  have hT_ind : IsSIndepSet G (T : Set V) := by
    intro x hx y hy hxy
    simp only [T, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    have hx'y' : x' ≠ y' := fun heq ↦ hxy (congrArg Subtype.val heq)
    rw [Set.disjoint_left]
    intro z hzx hzy
    by_cases hzv : z = v
    · rw [hzv] at hzx hzy
      have hvx : G.Adj v x'.1 := by
        rcases (G.mem_closedNeighborSet _ _).mp hzx with h | h
        · exact (x'.2 h.symm).elim
        · exact h.symm
      have hvy : G.Adj v y'.1 := by
        rcases (G.mem_closedNeighborSet _ _).mp hzy with h | h
        · exact (y'.2 h.symm).elim
        · exact h.symm
      have hadj : (G.deleteVertex v).Adj x' y' := hv hvx hvy hxy
      exact Set.disjoint_left.mp (hT'_ind hx' hy' hx'y')
        ((G.deleteVertex v).self_mem_closedNeighborSet x')
        (((G.deleteVertex v).mem_closedNeighborSet _ _).mpr (Or.inr hadj.symm))
    · have hzx' : ⟨z, hzv⟩ ∈ (G.deleteVertex v).closedNeighborSet x' := by
        rcases (G.mem_closedNeighborSet _ _).mp hzx with rfl | h
        · exact (G.deleteVertex v).self_mem_closedNeighborSet x'
        · exact ((G.deleteVertex v).mem_closedNeighborSet _ _).mpr (Or.inr h)
      have hzy' : ⟨z, hzv⟩ ∈ (G.deleteVertex v).closedNeighborSet y' := by
        rcases (G.mem_closedNeighborSet _ _).mp hzy with rfl | h
        · exact (G.deleteVertex v).self_mem_closedNeighborSet y'
        · exact ((G.deleteVertex v).mem_closedNeighborSet _ _).mpr (Or.inr h)
      exact Set.disjoint_left.mp (hT'_ind hx' hy' hx'y') hzx' hzy'
  have hind_le : sIndepNumber (G.deleteVertex v) ≤ sIndepNumber G :=
    hT_card ▸ card_le_sIndepNumber_of_isSIndepSet hT_ind
  omega

/-- In a chordal minimal $S$-imperfect graph, the domination number equals the $S$-independence
number plus one. -/
theorem IsMinimalSImperfect.dominationNumber_eq_sIndepNumber_add_one_of_isChordal
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : IsMinimalSImperfect G)
    (hc : G.IsChordal) : G.dominationNumber = sIndepNumber G + 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by have := hG.four_le_card; omega)
  obtain ⟨v, hv⟩ := hc.exists_isSimplicial
  exact hG.dominationNumber_eq_sIndepNumber_add_one_of_isSimplicial hv

/-- For distinct neighbors `u ≠ w` of a simplicial vertex `v`, the open neighborhood of `u` is
not contained in that of `w`. -/
theorem not_neighborSet_subset_of_isSimplicial
    {V : Type*} {G : SimpleGraph V} {v u w : V}
    (hv : G.IsSimplicial v) (hu : u ∈ G.neighborSet v) (hw : w ∈ G.neighborSet v)
    (huw : u ≠ w) : ¬ G.neighborSet u ⊆ G.neighborSet w := fun hsub ↦
  G.loopless.irrefl w (hsub (hv hu hw huw))

/-- In a minimal $S$-imperfect graph, if `u` is adjacent to a simplicial vertex `v` and `u ≠ w`,
then the closed neighborhood of `u` is not contained in that of `w`. -/
theorem IsMinimalSImperfect.not_closedNeighborSet_subset_of_isSimplicial
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : IsMinimalSImperfect G)
    {v u w : V} (hv : G.IsSimplicial v) (hu : u ∈ G.neighborSet v) (huw : u ≠ w) :
    ¬ G.closedNeighborSet u ⊆ G.closedNeighborSet w := by
  classical
  intro hsub
  obtain ⟨D', hD'_dom, hD'_card⟩ :=
    (G.deleteVertex u).exists_isDominatingSet_card_eq_dominationNumber
  let D : Finset V := D'.image Subtype.val
  have hD_dom : G.IsDominatingSet (D : Set V) := fun z hz ↦ by
    by_cases hzu : z = u
    · rw [hzu] at hz ⊢
      let v' : {x : V // x ≠ u} := ⟨v, hu.ne⟩
      by_cases hvD' : v' ∈ D'
      · exact ⟨v, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v', hvD', rfl⟩), hu.symm⟩
      · obtain ⟨d', hd', hadj⟩ := hD'_dom v' hvD'
        exact ⟨d'.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hd'),
          hv hu hadj (Ne.symm d'.2)⟩
    · have hzD' : (⟨z, hzu⟩ : {x : V // x ≠ u}) ∉ (D' : Set {x : V // x ≠ u}) := fun hmem ↦
        hz (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨z, hzu⟩, hmem, rfl⟩))
      obtain ⟨d', hd', hadj⟩ := hD'_dom ⟨z, hzu⟩ hzD'
      exact ⟨d'.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hd'), hadj⟩
  have hdom_le : G.dominationNumber ≤ (G.deleteVertex u).dominationNumber :=
    (G.dominationNumber_le_of_isDominatingSet hD_dom).trans
      (Finset.card_image_le.trans_eq hD'_card)
  have hdel_eq : (G.deleteVertex u).dominationNumber = sIndepNumber (G.deleteVertex u) :=
    (hG.2 u).dominationNumber_eq_sIndepNumber
  obtain ⟨T', hT'_ind, hT'_card⟩ := exists_isSIndepSet_card_eq_sIndepNumber (G.deleteVertex u)
  let T : Finset V := T'.image Subtype.val
  have hT_card : T.card = sIndepNumber (G.deleteVertex u) := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hT'_card]
  have hT_ind : IsSIndepSet G (T : Set V) := by
    intro x hx y hy hxy
    simp only [T, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    have hx'y' : x' ≠ y' := fun heq ↦ hxy (congrArg Subtype.val heq)
    rw [Set.disjoint_left]
    intro z hzx hzy
    by_cases hzu : z = u
    · rw [hzu] at hzx hzy
      have hxw : x'.1 ∈ G.closedNeighborSet w :=
        hsub ((mem_closedNeighborSet_comm_aux G x'.1 u).mp hzx)
      have hyw : y'.1 ∈ G.closedNeighborSet w :=
        hsub ((mem_closedNeighborSet_comm_aux G y'.1 u).mp hzy)
      have hwx' : ⟨w, huw.symm⟩ ∈ (G.deleteVertex u).closedNeighborSet x' := by
        rcases (G.mem_closedNeighborSet w x'.1).mp hxw with h | h
        · exact ((G.deleteVertex u).mem_closedNeighborSet _ _).mpr (Or.inl (Subtype.ext h.symm))
        · exact ((G.deleteVertex u).mem_closedNeighborSet _ _).mpr (Or.inr h.symm)
      have hwy' : ⟨w, huw.symm⟩ ∈ (G.deleteVertex u).closedNeighborSet y' := by
        rcases (G.mem_closedNeighborSet w y'.1).mp hyw with h | h
        · exact ((G.deleteVertex u).mem_closedNeighborSet _ _).mpr (Or.inl (Subtype.ext h.symm))
        · exact ((G.deleteVertex u).mem_closedNeighborSet _ _).mpr (Or.inr h.symm)
      exact Set.disjoint_left.mp (hT'_ind hx' hy' hx'y') hwx' hwy'
    · have hzx' : ⟨z, hzu⟩ ∈ (G.deleteVertex u).closedNeighborSet x' := by
        rcases (G.mem_closedNeighborSet _ _).mp hzx with rfl | h
        · exact (G.deleteVertex u).self_mem_closedNeighborSet x'
        · exact ((G.deleteVertex u).mem_closedNeighborSet _ _).mpr (Or.inr h)
      have hzy' : ⟨z, hzu⟩ ∈ (G.deleteVertex u).closedNeighborSet y' := by
        rcases (G.mem_closedNeighborSet _ _).mp hzy with rfl | h
        · exact (G.deleteVertex u).self_mem_closedNeighborSet y'
        · exact ((G.deleteVertex u).mem_closedNeighborSet _ _).mpr (Or.inr h)
      exact Set.disjoint_left.mp (hT'_ind hx' hy' hx'y') hzx' hzy'
  have hind_le : sIndepNumber (G.deleteVertex u) ≤ sIndepNumber G :=
    hT_card ▸ card_le_sIndepNumber_of_isSIndepSet hT_ind
  have hlt := hG.sIndepNumber_lt_dominationNumber
  omega

/-- Every finite graph embeds as an induced subgraph into a $k$-extended sun. -/
theorem exists_isExtendedSun_embedding {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ (k : ℕ) (Gstar : SimpleGraph (Fin k ⊕ Fin k)),
      IsExtendedSun Gstar k ∧ Nonempty (G ↪g Gstar) := by
  let _ : Fintype V := Fintype.ofFinite V
  let n := Fintype.card V
  let k := 2 * (n + 2)
  have hk3 : 3 ≤ k := by omega
  let _ : NeZero k := ⟨by omega⟩
  let e := Fintype.equivFin V
  let evenToV : Fin k → Option V := fun i ↦
    if h : i.val % 2 = 0 ∧ i.val / 2 < n then some (e.symm ⟨i.val / 2, h.2⟩) else none
  let Gstar : SimpleGraph (Fin k ⊕ Fin k) :=
    { Adj := fun
        | .inl i, .inl j => i ≠ j ∧ ((j = i + 1 ∨ i = j + 1) ∨
            ∃ u v, evenToV i = some u ∧ evenToV j = some v ∧ G.Adj u v)
        | .inr i, .inl w => w = i ∨ w = i + 1
        | .inl w, .inr i => w = i ∨ w = i + 1
        | .inr _, .inr _ => False
      symm := ⟨by
        rintro (i | i) (j | j) h
        · exact ⟨h.1.symm, h.2.imp Or.symm fun ⟨u, v, hu, hv, hadj⟩ ↦
            ⟨v, u, hv, hu, hadj.symm⟩⟩
        · exact h
        · exact h
        · exact h⟩
      loopless := ⟨by rintro (i | i) h; exacts [h.1 rfl, h]⟩ }
  have hne_succ : ∀ i : Fin k, i ≠ i + 1 := fun i h ↦ by
    have h1 : (1 : Fin k) = 0 := by simpa using h.symm
    have hv := congrArg Fin.val h1
    simp [Nat.mod_eq_of_lt (by omega : 1 < k)] at hv
  have hsun : IsSun Gstar k := by
    refine ⟨hk3, Sum.inl, Sum.inr, ?_, fun i ↦ ⟨hne_succ i, Or.inl (Or.inl rfl)⟩,
      fun i w ↦ ?_⟩
    · rw [show Sum.elim (Sum.inl : Fin k → Fin k ⊕ Fin k) Sum.inr = id by ext (i | i) <;> rfl]
      exact Function.bijective_id
    · rcases w with w | w <;> simp [Gstar]
  have heven : ∀ x : V,
      evenToV ⟨2 * (e x).val, by have := (e x).isLt; omega⟩ = some x := fun x ↦ by
    have hxlt := (e x).isLt
    have hcond : (⟨2 * (e x).val, by omega⟩ : Fin k).val % 2 = 0 ∧
        (⟨2 * (e x).val, by omega⟩ : Fin k).val / 2 < n := by dsimp; omega
    simp only [evenToV, hcond, and_self, ↓reduceDIte]
    have hidx : (⟨(⟨2 * (e x).val, by omega⟩ : Fin k).val / 2, hcond.2⟩ : Fin n) = e x :=
      Fin.ext (by dsimp; omega)
    rw [hidx, e.symm_apply_apply]
  let emb : G ↪g Gstar :=
    { toFun := fun x ↦ .inl ⟨2 * (e x).val, by have := (e x).isLt; omega⟩
      inj' := fun x y h ↦ by
        have hv := congrArg Fin.val (Sum.inl.inj h)
        dsimp only at hv
        exact e.injective (Fin.ext (by omega))
      map_rel_iff' := fun {x y} ↦ by
        dsimp only [Gstar]
        let ix : Fin k := ⟨2 * (e x).val, by have := (e x).isLt; omega⟩
        let iy : Fin k := ⟨2 * (e y).val, by have := (e y).isLt; omega⟩
        have h1 : (1 : Fin k).val = 1 := by
          rw [Fin.val_one', Nat.mod_eq_of_lt (by dsimp [k]; omega)]
        have hstep_ne : ∀ a b : V,
            (⟨2 * (e b).val, by have := (e b).isLt; omega⟩ : Fin k) ≠
              ⟨2 * (e a).val, by have := (e a).isLt; omega⟩ + 1 := fun a b heq ↦ by
          have hv := congrArg Fin.val heq
          have ha := (e a).isLt; have hb := (e b).isLt
          rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by dsimp [k]; omega)] at hv
          dsimp at hv; omega
        refine ⟨?_, fun hadj ↦ ?_⟩
        · rintro ⟨_, (hadd | hadd) | ⟨u, v, hu, hv, hadj⟩⟩
          · exact (hstep_ne x y hadd).elim
          · exact (hstep_ne y x hadd).elim
          · rw [heven x] at hu; rw [heven y] at hv
            cases hu; cases hv; exact hadj
        · refine ⟨fun h ↦ hadj.ne (e.injective (Fin.ext ?_)),
            Or.inr ⟨x, y, heven x, heven y, hadj⟩⟩
          have hv := congrArg Fin.val h; dsimp at hv; omega }
  exact ⟨k, Gstar, hsun.isExtendedSun, ⟨emb⟩⟩

end MinimalSImperfectSimplicial

/-! ### 4. Block and Hamiltonicity of $k$-Suns -/

section SunBlockAndHamiltonian

private lemma isSun_inj_aux {V : Type*} {k : ℕ} {v u : Fin k → V}
    (hbij : Function.Bijective (Sum.elim v u)) :
    Function.Injective v ∧ Function.Injective u ∧ ∀ i j : Fin k, v i ≠ u j :=
  ⟨fun _ _ h ↦ Sum.inl.inj (hbij.injective h), fun _ _ h ↦ Sum.inr.inj (hbij.injective h),
    fun i j h ↦ by
      cases hbij.injective (show Sum.elim v u (.inl i) = Sum.elim v u (.inr j) from h)⟩

/-- Every $k$-sun forms a single block (`IsBlock Set.univ`). -/
theorem IsSun.isBlock_univ {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : IsSun G k) : G.IsBlock Set.univ := by
  obtain ⟨hk, v, u, hbij, hvadj, huadj⟩ := (isSun_iff G k).mp h
  let _ : NeZero k := ⟨by omega⟩
  obtain ⟨hvinj, -, hvu_ne⟩ := isSun_inj_aux hbij
  let finOf : ℕ → Fin k := fun t ↦ ⟨t % k, Nat.mod_lt t (by omega)⟩
  have hfinOf_zero : finOf 0 = 0 := Fin.ext (Nat.zero_mod k)
  have hfinOf_succ : ∀ (j : Fin k) (t : ℕ), j + 1 + finOf t = j + finOf (t + 1) := fun j t ↦ by
    apply Fin.ext
    dsimp only [finOf]
    rw [Fin.val_add, Fin.val_add, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k)]
    simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc, Nat.add_comm 1 t]
  have walkV : ∀ (d : ℕ) (j : Fin k) (P : V → Prop),
      (∀ t ≤ d, P (v (j + finOf t))) →
      ∃ p : G.Walk (v j) (v (j + finOf d)), ∀ y ∈ p.support, P y := by
    intro d
    induction d with
    | zero =>
      intro j P hP
      refine ⟨Walk.copy .nil rfl (congrArg v (by rw [hfinOf_zero, add_zero])), fun y hy ↦ ?_⟩
      simp only [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hy
      exact hy ▸ by simpa [hfinOf_zero] using hP 0 le_rfl
    | succ d ih =>
      intro j P hP
      obtain ⟨p, hp⟩ := ih (j + 1) P fun t ht ↦ by
        rw [hfinOf_succ]; exact hP (t + 1) (by omega)
      refine ⟨(Walk.cons (hvadj j) p).copy rfl (congrArg v (hfinOf_succ j d)), fun y hy ↦ ?_⟩
      simp only [Walk.support_copy, Walk.support_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · simpa [hfinOf_zero] using hP 0 (Nat.zero_le _)
      · exact hp y hy
  have walk_v_avoid_u : ∀ (i r : Fin k),
      ∃ p : G.Walk (v i) (v 0), ∀ y ∈ p.support, y ≠ u r := fun i r ↦ by
    obtain ⟨p, hp⟩ := walkV i.val 0 (· ≠ u r) fun t _ ↦ hvu_ne _ r
    have hi : (0 : Fin k) + finOf i.val = i := by
      rw [zero_add]; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    refine ⟨(p.copy rfl (congrArg v hi)).reverse, fun y hy ↦ hp y ?_⟩
    rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hy
    exact hy
  have walk_v_avoid_v : ∀ (i r : Fin k), i ≠ r →
      ∃ p : G.Walk (v i) (v (r + 1)), ∀ y ∈ p.support, y ≠ v r := fun i r hir ↦ by
    let d := (i - (r + 1)).val
    have hd_lt : d < k := (i - (r + 1)).isLt
    have hfinOf_d : finOf d = i - (r + 1) := Fin.ext (Nat.mod_eq_of_lt hd_lt)
    have hd_eq : r + 1 + finOf d = i := by rw [hfinOf_d, add_sub_cancel]
    obtain ⟨p, hp⟩ := walkV d (r + 1) (· ≠ v r) fun t ht heq ↦ by
      have hidx : r + 1 + finOf t = r := hvinj heq
      have hfin_add : finOf (t + 1) = 0 := by
        calc finOf (t + 1) = 0 + finOf (t + 1) := (zero_add _).symm
          _ = 0 + 1 + finOf t := (hfinOf_succ 0 t).symm
          _ = 1 + finOf t := by rw [zero_add]
          _ = r + 1 + finOf t - r := by
            rw [add_comm r 1, add_assoc 1 r (finOf t), add_comm r (finOf t), ← add_assoc 1,
              add_sub_cancel_right]
          _ = r - r := by rw [hidx]
          _ = 0 := sub_self r
      have ht_mod : (t + 1) % k = 0 := by
        simpa [finOf] using congrArg Fin.val hfin_add
      have htk : t + 1 = k := by
        have hpos : 0 < t + 1 := Nat.succ_pos t
        have hle : t + 1 ≤ k := by omega
        rcases eq_or_lt_of_le hle with h | h
        · exact h
        · rw [Nat.mod_eq_of_lt h] at ht_mod; omega
      have hd_eq_k : d = k - 1 := by omega
      have hdk : (1 : Fin k) + finOf d = 0 := by
        rw [hd_eq_k]
        apply Fin.ext
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k)]
        dsimp only [finOf]
        rw [Nat.mod_eq_of_lt (by omega : k - 1 < k), show 1 + (k - 1) = k by omega, Nat.mod_self,
          Fin.val_zero]
      have hir' : i = r := by rw [← hd_eq, add_assoc, hdk, add_zero]
      exact hir hir'
    refine ⟨(p.copy rfl (congrArg v hd_eq)).reverse, fun y hy ↦ hp y ?_⟩
    rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hy
    exact hy
  have hreach0 : ∀ z : V, G.Reachable z (v 0) := fun z ↦ by
    rcases hbij.surjective z with ⟨i | i, rfl⟩
    · obtain ⟨p, _⟩ := walk_v_avoid_u i 0; exact ⟨p⟩
    · obtain ⟨p, _⟩ := walk_v_avoid_u i 0
      exact ⟨Walk.cons ((huadj i (v i)).mpr (Or.inl rfl)) p⟩
  have hconn : (G.induce Set.univ).Connected :=
    (connected_iff _).mpr ⟨fun a b ↦ ((hreach0 a.1).trans (hreach0 b.1).symm).elim fun p ↦
      ⟨p.induce Set.univ fun _ _ ↦ Set.mem_univ _⟩, ⟨⟨v 0, Set.mem_univ _⟩⟩⟩
  have hcut : ∀ x : (Set.univ : Set V), ¬ (G.induce Set.univ).IsCutVertex x := by
    refine not_isCutVertex_induce_of_exists_walk fun x _ a _ b _ hax hbx ↦ ?_
    rcases hbij.surjective x with ⟨r | r, rfl⟩
    · have to_base : ∀ z : V, z ≠ v r →
          ∃ p : G.Walk z (v (r + 1)), ∀ y ∈ p.support, y ≠ v r := fun z hzr ↦ by
        rcases hbij.surjective z with ⟨i | i, rfl⟩
        · exact walk_v_avoid_v i r fun hir ↦ hzr (congrArg v hir)
        · by_cases hir : i = r
          · subst hir
            refine ⟨Walk.cons ((huadj i (v (i + 1))).mpr (Or.inr rfl)) .nil, fun y hy ↦ ?_⟩
            rcases List.mem_cons.mp hy with rfl | hy
            · exact (hvu_ne _ _).symm
            · rcases List.mem_cons.mp hy with rfl | hy
              · exact fun h ↦ absurd (hvinj h) (by
                  intro heq; have h1 : (1 : Fin k) = 0 := by simpa using heq
                  have hv := congrArg Fin.val h1
                  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < k)] at hv
                  omega)
              · exact (List.not_mem_nil hy).elim
          · obtain ⟨p, hp⟩ := walk_v_avoid_v i r hir
            refine ⟨Walk.cons ((huadj i (v i)).mpr (Or.inl rfl)) p, fun y hy ↦ ?_⟩
            rcases List.mem_cons.mp hy with rfl | hy
            · exact (hvu_ne _ _).symm
            · exact hp y hy
      obtain ⟨pa, hpa⟩ := to_base a hax
      obtain ⟨pb, hpb⟩ := to_base b hbx
      refine ⟨pa.append pb.reverse, fun y hy ↦ ⟨Set.mem_univ _, ?_⟩⟩
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hy
      exact hy.elim (hpa y) (hpb y)
    · have to_base : ∀ z : V, z ≠ u r →
          ∃ p : G.Walk z (v 0), ∀ y ∈ p.support, y ≠ u r := fun z hzr ↦ by
        rcases hbij.surjective z with ⟨i | i, rfl⟩
        · exact walk_v_avoid_u i r
        · obtain ⟨p, hp⟩ := walk_v_avoid_u i r
          refine ⟨Walk.cons ((huadj i (v i)).mpr (Or.inl rfl)) p, fun y hy ↦ ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hzr
          · exact hp y hy
      obtain ⟨pa, hpa⟩ := to_base a hax
      obtain ⟨pb, hpb⟩ := to_base b hbx
      refine ⟨pa.append pb.reverse, fun y hy ↦ ⟨Set.mem_univ _, ?_⟩⟩
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hy
      exact hy.elim (hpa y) (hpb y)
  exact isBlock_iff.mpr ⟨hconn, hcut, fun _ _ _ hsub ↦ (Set.univ_subset_iff.mp hsub).symm⟩

/-- Every finite $k$-sun is Hamiltonian. -/
theorem IsSun.isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (h : IsSun G k) : G.IsHamiltonian := by
  obtain ⟨hk, v, u, hbij, -, huadj⟩ := (isSun_iff G k).mp h
  let _ : NeZero k := ⟨by omega⟩
  obtain ⟨hvinj, huinj, hvu_ne⟩ := isSun_inj_aux hbij
  have hcard : Fintype.card V = 2 * k := by
    have hc := Fintype.card_of_bijective hbij
    rw [Fintype.card_sum, Fintype.card_fin] at hc
    omega
  rw [isHamiltonian_iff_cycleGraph_isContained (by omega), hcard]
  let f : Fin (2 * k) → V := fun r ↦
    if r.val % 2 = 0 then v ⟨r.val / 2, by have := r.isLt; omega⟩
    else u ⟨r.val / 2, by have := r.isLt; omega⟩
  have hfinj : Function.Injective f := fun r₁ r₂ heq ↦ by
    have h1 := r₁.isLt; have h2 := r₂.isLt
    dsimp only [f] at heq
    split_ifs at heq with hm1 hm2
    · have hv := congrArg Fin.val (hvinj heq); dsimp at hv; exact Fin.ext (by omega)
    · exact (hvu_ne _ _ heq).elim
    · exact (hvu_ne _ _ heq.symm).elim
    · have hu := congrArg Fin.val (huinj heq); dsimp at hu; exact Fin.ext (by omega)
  have hf_step : ∀ r : Fin (2 * k), G.Adj (f r) (f (r + 1)) := fun r ↦ by
    have hrlt := r.isLt
    have hr1lt := (r + 1).isLt
    have h1 : (1 : Fin (2 * k)).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    dsimp only [f]
    split_ifs with hmod hmod'
    · have hsucc : (r + 1).val = r.val + 1 := by
        rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hsucc : (r + 1).val = r.val + 1 := by
        rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (⟨(r + 1).val / 2, by omega⟩ : Fin k) = ⟨r.val / 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hdiv]
      exact ((huadj _ _).mpr (Or.inl rfl)).symm
    · have hdiv_lt : r.val / 2 < k := by omega
      have hdiv : (⟨(r + 1).val / 2, by omega⟩ : Fin k) = ⟨r.val / 2, hdiv_lt⟩ + 1 := by
        apply Fin.ext
        dsimp only
        have hrhs : (⟨r.val / 2, hdiv_lt⟩ + (1 : Fin k)).val = (r.val / 2 + 1) % k := by
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k)]
        rw [hrhs]
        by_cases hlast : r.val + 1 < 2 * k
        · have hsucc : (r + 1).val = r.val + 1 := by
            rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlast]
          rw [hsucc, Nat.mod_eq_of_lt (by omega : r.val / 2 + 1 < k)]; omega
        · have hr_eq : r.val = 2 * k - 1 := by omega
          have hsucc : (r + 1).val = 0 := by
            rw [Fin.val_add, h1, show r.val + 1 = 2 * k by omega, Nat.mod_self]
          rw [hsucc, show r.val / 2 + 1 = k by omega, Nat.mod_self]
      rw [hdiv]
      exact (huadj _ _).mpr (Or.inr rfl)
    · have h1_mod : (r + 1).val = (r.val + 1) % (2 * k) := by rw [Fin.val_add, h1]
      by_cases hlast : r.val + 1 < 2 * k
      · rw [Nat.mod_eq_of_lt hlast] at h1_mod; omega
      · rw [show r.val + 1 = 2 * k by omega, Nat.mod_self] at h1_mod; omega
  refine ⟨Hom.toCopy ⟨f, fun {a b} hadj ↦ ?_⟩ hfinj⟩
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
  · exact hf_step a
  · exact (hf_step b).symm

end SunBlockAndHamiltonian

end Papers.arxiv_2305_03540
