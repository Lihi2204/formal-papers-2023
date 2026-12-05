module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Hevia, Benjamin Kallus, Summer
   McClintic, Samantha Reisner, Darren Strash, Johnathan Wilson, "Solving Edge Clique Cover
   Exactly via Synergistic Data Reduction", arXiv:2306.17804, https://arxiv.org/abs/2306.17804.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17804.EccReductions
public import Papers.arxiv_2306_17804.VccReductions

/-!
# Joint Non-Vacuity Witnesses (`arXiv:2306.17804`)

This module provides unconditional, non-degenerate, intended-domain joint-hypothesis witnesses for
every headline theorem and reduction rule formalized from Hevia–Kallus–McClintic–Reisner–Strash–
Wilson, *Solving Edge Clique Cover Exactly via Synergistic Data Reduction* (`arXiv:2306.17804`).

## Main results

- `witness_thm1_degeneracy`: concrete 4-vertex diamond graph (`G.degeneracy = 2`, `m = 5`,
  `|E_{VCC}| = 6`) realizing Theorem 1 (`vccGraph_size_of_degeneracy`).
- `witness_thm2_thm3_and_ecc1`: concrete partially-covered diamond graph (`∅ ⊂ E' ⊂ E`)
  realizing Observation 2, Theorem 2, Theorem 3, and ECC Reduction 1.
- `witness_ecc_reduction_2`, `witness_ecc_reduction_3_repaired`, `witness_ecc_reduction_4`:
  non-degenerate witnesses for ECC Reductions 2–4.
- `witness_vcc_reduction_1_simplicial`, `witness_vcc_reduction_2_crown_flared`,
  `witness_vcc_reduction_3_degree2_folding`: non-degenerate witnesses for VCC Reductions 1–3,
  including a flared crown (`|I| = 3 > 2 = |H|`, `V \ N[I] ≠ ∅`) and a non-disjoint minimum VCC
  of the folded graph `P_5^f` illustrating why `unfoldDegTwoCover` strips `v'` from all remaining
  cliques.
-/

public section

namespace Papers.arxiv_2306_17804

open SimpleGraph

/-! ### Helper concrete graphs on `Fin 4`, `Fin 5`, and `Fin 6` -/

/-- The 4-vertex diamond graph (`K_4` minus edge `{2, 3}`): 4 vertices, 5 edges, 2 triangles
`{0, 1, 2}` and `{0, 1, 3}`, degeneracy `2`, and `|E(G_{VCC})| = 6`. -/
private def diamondGraph : SimpleGraph (Fin 4) where
  Adj a b := a ≠ b ∧ ¬ ((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦
    ⟨hne.symm, fun h' ↦ h (by rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private instance : DecidableRel diamondGraph.Adj := fun a b ↦ by
  dsimp [diamondGraph]
  infer_instance

/-- 5-vertex graph for ECC Reduction 3: triangles `{0, 1, 2}` and `{0, 1, 3}` plus leaf edge
`{3, 4}`. Vertex `0` has prisoners `{1, 2}` and exit `3`, with uncovered edge `{1, 3}`. -/
private def red3Graph : SimpleGraph (Fin 5) where
  Adj a b :=
    let e : Sym2 (Fin 5) := s(a, b)
    e = s(0, 1) ∨ e = s(0, 2) ∨ e = s(1, 2) ∨ e = s(0, 3) ∨ e = s(1, 3) ∨ e = s(3, 4)
  symm := ⟨fun a b h ↦ by simpa [Sym2.eq_swap] using h⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> simp at h⟩

private instance : DecidableRel red3Graph.Adj := fun a b ↦ by
  dsimp [red3Graph]
  infer_instance

/-- 5-vertex bowtie graph: two triangles `{0, 1, 2}` and `{0, 3, 4}` sharing vertex `0`, so
`G[N'(0)]` has two disconnected components `{1, 2}` and `{3, 4}` (ECC Reduction 4). -/
private def bowtieGraph : SimpleGraph (Fin 5) where
  Adj a b :=
    let e : Sym2 (Fin 5) := s(a, b)
    e = s(0, 1) ∨ e = s(0, 2) ∨ e = s(1, 2) ∨ e = s(0, 3) ∨ e = s(0, 4) ∨ e = s(3, 4)
  symm := ⟨fun a b h ↦ by simpa [Sym2.eq_swap] using h⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> simp at h⟩

private instance : DecidableRel bowtieGraph.Adj := fun a b ↦ by
  dsimp [bowtieGraph]
  infer_instance

/-- 6-vertex graph with flared crown `I = {0, 1, 2}`, head `H = {3, 4}`, matching
`M = {{0, 3}, {1, 4}}`, and external vertex `5` adjacent to `{3, 4}`. -/
private def crownGraph : SimpleGraph (Fin 6) where
  Adj a b :=
    let e : Sym2 (Fin 6) := s(a, b)
    e = s(0, 3) ∨ e = s(1, 4) ∨ e = s(2, 3) ∨ e = s(2, 4) ∨ e = s(3, 5) ∨ e = s(4, 5)
  symm := ⟨fun a b h ↦ by simpa [Sym2.eq_swap] using h⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> simp at h⟩

private instance : DecidableRel crownGraph.Adj := fun a b ↦ by
  dsimp [crownGraph]
  infer_instance

/-- 5-vertex path graph `P_5`: `0 - 1 - 2 - 3 - 4`. Vertex `2` is a foldable degree-2 vertex with
non-adjacent crossing-independent neighbors `{1, 3}`. -/
private def path5Graph : SimpleGraph (Fin 5) where
  Adj a b :=
    let e : Sym2 (Fin 5) := s(a, b)
    e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(2, 3) ∨ e = s(3, 4)
  symm := ⟨fun a b h ↦ by simpa [Sym2.eq_swap] using h⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> simp at h⟩

private instance : DecidableRel path5Graph.Adj := fun a b ↦ by
  dsimp [path5Graph]
  infer_instance

/-! ### 1. Theorem 1 (`vccGraph_size_of_degeneracy`) witness -/

/-- **Non-vacuity witness for Theorem 1 (`main.tex:296-304`)**: The 4-vertex diamond graph has
exact degeneracy `G.degeneracy = 2`, `m = 5` edges, `|V(G_{VCC})| = 5`, and
`|E(G_{VCC})| = 6 ≤ 3 * C(2, 2) * 5`. -/
theorem witness_thm1_degeneracy :
    ∃ G : SimpleGraph (Fin 4),
      G.degeneracy = 2 ∧
      G.edgeSet.ncard = 5 ∧
      (Set.univ : Set G.edgeSet).ncard = 5 ∧
      (vccGraph G).edgeSet.ncard = 6 ∧
      (vccGraph G).edgeSet.ncard ≤ 3 * G.degeneracy.choose 2 * G.edgeSet.ncard := by
  classical
  have hdeg_le : diamondGraph.degeneracy ≤ 2 := by
    have hord : diamondGraph.IsDegeneracyOrdering 2 (Equiv.refl (Fin 4)) :=
      SimpleGraph.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mpr fun i ↦ by
        fin_cases i <;> decide
    exact hord.isSubgraphDegenerate.degeneracy_le
  have htri : diamondGraph.IsClique (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro a ha b hb hne
    fin_cases a <;> fin_cases b <;> simp_all [diamondGraph]
  have hdeg_ge : 2 ≤ diamondGraph.degeneracy := by
    have hcl := card_clique_le_degeneracy_add_one htri
    have hc3 : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
    omega
  have hdeg : diamondGraph.degeneracy = 2 := le_antisymm hdeg_le hdeg_ge
  have hE : diamondGraph.edgeFinset = {s(0, 1), s(0, 2), s(1, 2), s(0, 3), s(1, 3)} := by
    ext e; induction e with | h a b => fin_cases a <;> fin_cases b <;> decide
  have hcardE : diamondGraph.edgeSet.ncard = 5 := by
    rw [← diamondGraph.coe_edgeFinset, Set.ncard_coe_finset, hE]
    decide
  have hcardV : (Set.univ : Set diamondGraph.edgeSet).ncard = 5 := by
    rw [Set.ncard_univ, Nat.card_coe_set_eq, hcardE]
  have hcardEvcc : (vccGraph diamondGraph).edgeSet.ncard = 6 := by
    let target : Finset (Sym2 (Sym2 (Fin 4))) :=
      {s(s(0, 1), s(0, 2)), s(s(0, 1), s(1, 2)), s(s(0, 2), s(1, 2)),
       s(s(0, 1), s(0, 3)), s(s(0, 1), s(1, 3)), s(s(0, 3), s(1, 3))}
    have hdec : ∀ x y : Sym2 (Fin 4),
        (x ∈ diamondGraph.edgeFinset ∧ y ∈ diamondGraph.edgeFinset ∧
          x ≠ y ∧ ∀ u v : Fin 4, (u ∈ x ∨ u ∈ y) → (v ∈ x ∨ v ∈ y) →
            u ≠ v → diamondGraph.Adj u v) ↔
          s(x, y) ∈ target := by decide
    have himg : Sym2.map Subtype.val '' (vccGraph diamondGraph).edgeSet = (target : Set _) := by
      ext ε
      induction ε with
      | h x y =>
        simp only [Set.mem_image, Finset.mem_coe]
        constructor
        · rintro ⟨e, he, hmap⟩
          induction e with
          | h a b =>
            have hab : a ≠ b ∧ diamondGraph.IsClique {v | v ∈ a.1 ∨ v ∈ b.1} := he
            have hne : a.1 ≠ b.1 := fun h ↦ hab.1 (Subtype.ext h)
            have hmem : s(a.1, b.1) ∈ target := (hdec a.1 b.1).mp
              ⟨SimpleGraph.mem_edgeFinset.mpr a.2, SimpleGraph.mem_edgeFinset.mpr b.2, hne,
                fun u v hu hv hne' ↦ hab.2 hu hv hne'⟩
            exact hmap ▸ hmem
        · intro hmem
          obtain ⟨hx, hy, hne, hcl⟩ := (hdec x y).mpr hmem
          refine ⟨s(⟨x, SimpleGraph.mem_edgeFinset.mp hx⟩,
            ⟨y, SimpleGraph.mem_edgeFinset.mp hy⟩), ?_, rfl⟩
          exact ⟨fun h ↦ hne (congrArg Subtype.val h), fun u hu v hv hne' ↦ hcl u v hu hv hne'⟩
    have hinj : Function.Injective
        (Sym2.map (Subtype.val : diamondGraph.edgeSet → Sym2 (Fin 4))) :=
      Sym2.map.injective Subtype.val_injective
    rw [← Set.ncard_image_of_injective _ hinj, himg, Set.ncard_coe_finset]
    decide
  have hbd : (vccGraph diamondGraph).edgeSet.ncard ≤
      3 * diamondGraph.degeneracy.choose 2 * diamondGraph.edgeSet.ncard := by
    have h1 := (vccGraph_size_of_degeneracy diamondGraph).2.2.1
    have heq1 :
        (vccGraph diamondGraph).edgeSet.ncard = (vccGraph diamondGraph).edgeFinset.card := by
      rw [← (vccGraph diamondGraph).coe_edgeFinset, Set.ncard_coe_finset]
    have heq2 : diamondGraph.edgeSet.ncard = diamondGraph.edgeFinset.card := by
      rw [← diamondGraph.coe_edgeFinset, Set.ncard_coe_finset]
    rw [heq1, heq2]
    exact h1
  exact ⟨diamondGraph, hdeg, hcardE, hcardV, hcardEvcc, hbd⟩

/-! ### 2. Theorem 2, Theorem 3, and ECC Reductions 1–4 witnesses -/

/-- **Non-vacuity witness for Theorem 2, Theorem 3, and ECC Reduction 1**: On the 4-vertex diamond
with `E' = {s(0, 1), s(0, 2), s(1, 2)}` (`∅ ⊂ E' ⊂ E`), vertex `3` has only covered incident edges
(triggering ECC Reduction 1), `partialECCNum G E' = vccNum (partialVccGraph G E') = 1` (Theorem 2),
and the unique simplicial clique in `G'_{VCC}` lifts via Theorem 3 to `{0, 1, 2}`. -/
theorem witness_thm2_thm3_and_ecc1 :
    ∃ (G : SimpleGraph (Fin 4)) (E' : Set (Sym2 (Fin 4))) (_ : E' ⊆ G.edgeSet),
      E'.Nonempty ∧ E' ⊂ G.edgeSet ∧
      (∀ e ∈ E', (3 : Fin 4) ∉ e) ∧
      partialECCNum G E' = 1 ∧
      vccNum (partialVccGraph G E') = 1 ∧
      partialECCNum (G.induce ({(3 : Fin 4)}ᶜ : Set (Fin 4))) (deleteVertUncovered E' 3) = 1 := by
  classical
  let E' : Set (Sym2 (Fin 4)) := {s(0, 1), s(0, 2), s(1, 2)}
  have hE' : E' ⊆ diamondGraph.edgeSet := by
    intro e he
    rcases he with rfl | rfl | rfl <;> decide
  have hne : E'.Nonempty := ⟨s(0, 1), Or.inl rfl⟩
  have hssub : E' ⊂ diamondGraph.edgeSet :=
    ⟨hE', fun hsub ↦ by
      have h03 : s((0 : Fin 4), 3) ∈ E' := hsub (by decide)
      rcases h03 with h | h | h <;> exact absurd h (by decide)⟩
  have h3_cov : ∀ e ∈ E', (3 : Fin 4) ∉ e := by
    intro e he
    rcases he with rfl | rfl | rfl <;> decide
  have htri : diamondGraph.IsClique (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro a ha b hb hne'
    fin_cases a <;> fin_cases b <;> simp_all [diamondGraph]
  have hcov : IsPartialECC diamondGraph E' {{0, 1, 2}} := by
    refine isPartialECC_iff.mpr ⟨fun C hC ↦ by rw [Finset.mem_singleton.mp hC]; exact htri,
      fun e he ↦ ⟨{0, 1, 2}, Finset.mem_singleton_self _, ?_⟩⟩
    rcases he with rfl | rfl | rfl <;> exact coversEdge_mk.mpr ⟨by simp, by simp⟩
  have hle1 : partialECCNum diamondGraph E' ≤ 1 := by
    simpa using hcov.partialECCNum_le
  have hge1 : (1 : ℕ∞) ≤ partialECCNum diamondGraph E' := by
    refine le_partialECCNum_iff.mpr fun 𝒞 h𝒞 ↦ ?_
    obtain ⟨C, hCm, _⟩ := (isPartialECC_iff.mp h𝒞).2 s(0, 1) (Or.inl rfl)
    exact Nat.cast_le (m := 1).mpr (Finset.card_pos.mpr ⟨C, hCm⟩)
  have heq1 : partialECCNum diamondGraph E' = 1 := le_antisymm hle1 hge1
  have hvcc1 : vccNum (partialVccGraph diamondGraph E') = 1 :=
    (partialECCNum_eq_vccNum hE').symm.trans heq1
  have hdel1 : partialECCNum (diamondGraph.induce ({(3 : Fin 4)}ᶜ : Set (Fin 4)))
      (deleteVertUncovered E' 3) = 1 :=
    (ecc_reduction_gramm_1 h3_cov).1.symm.trans heq1
  exact ⟨diamondGraph, E', hE', hne, hssub, h3_cov, heq1, hvcc1, hdel1⟩

/-- **Non-vacuity witness for ECC Reduction 2 (`red:gramm_2`, `main.tex:259-262`)**: On the
4-vertex diamond with all 5 edges uncovered, `{0, 2}` has clique common neighborhood `{1}`
(`commonNeighborEdgeCount = 0 = 1.choose 2`), so covering `{0, 1, 2}` reduces `partialECCNum` from
`2` to `1`. -/
theorem witness_ecc_reduction_2 :
    ∃ (G : SimpleGraph (Fin 4)) (u w : Fin 4),
      s(u, w) ∈ G.edgeSet ∧
      commonNeighborEdgeCount G u w = (G.commonNeighbors u w).ncard.choose 2 ∧
      partialECCNum G G.edgeSet = 2 ∧
      partialECCNum G
        (G.edgeSet \ coveredEdgesByClique (insert u (insert w (G.commonNeighbors u w)))) = 1 := by
  classical
  have h02 : s((0 : Fin 4), 2) ∈ diamondGraph.edgeSet := by decide
  have hN02 : diamondGraph.commonNeighbors 0 2 = {1} := by
    ext x
    simp only [SimpleGraph.mem_commonNeighbors, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hcl02 : diamondGraph.IsClique (diamondGraph.commonNeighbors 0 2) := by
    rw [hN02]; exact Set.pairwise_singleton _ _
  have hc02 : commonNeighborEdgeCount diamondGraph 0 2 =
      (diamondGraph.commonNeighbors 0 2).ncard.choose 2 :=
    commonNeighborEdgeCount_eq_choose_two_iff_isClique.mpr hcl02
  have hC1 : diamondGraph.IsClique (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro a ha b hb hne; fin_cases a <;> fin_cases b <;> simp_all [diamondGraph]
  have hC2 : diamondGraph.IsClique (({0, 1, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro a ha b hb hne; fin_cases a <;> fin_cases b <;> simp_all [diamondGraph]
  have hcov2 : IsPartialECC diamondGraph diamondGraph.edgeSet {{0, 1, 2}, {0, 1, 3}} := by
    refine isPartialECC_iff.mpr ⟨fun C hC ↦ ?_, fun e he ↦ ?_⟩
    · rcases Finset.mem_insert.mp hC with rfl | hC'
      · exact hC1
      · rw [Finset.mem_singleton.mp hC']; exact hC2
    · induction e with
      | h a b =>
        have hab : diamondGraph.Adj a b := he
        by_cases h3 : a = 3 ∨ b = 3
        · refine ⟨{0, 1, 3}, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            coversEdge_mk.mpr ⟨?_, ?_⟩⟩
          · rcases h3 with rfl | rfl
            · simp
            · fin_cases a <;> simp_all [diamondGraph]
          · rcases h3 with rfl | rfl
            · fin_cases b <;> simp_all [diamondGraph]
            · simp
        · push Not at h3
          refine ⟨{0, 1, 2}, Finset.mem_insert_self _ _, coversEdge_mk.mpr ⟨?_, ?_⟩⟩
          · fin_cases a <;> simp_all
          · fin_cases b <;> simp_all
  have hle2 : partialECCNum diamondGraph diamondGraph.edgeSet ≤ 2 :=
    hcov2.partialECCNum_le.trans (Nat.cast_le.mpr (by decide))
  have hge2 : (2 : ℕ∞) ≤ partialECCNum diamondGraph diamondGraph.edgeSet := by
    refine le_partialECCNum_iff.mpr fun 𝒞 h𝒞 ↦ ?_
    have h𝒞' := isPartialECC_iff.mp h𝒞
    obtain ⟨C1, hC1m, hC1c⟩ := h𝒞'.2 s(0, 2) h02
    obtain ⟨C2, hC2m, hC2c⟩ := h𝒞'.2 s(0, 3) (by decide)
    have hne12 : C1 ≠ C2 := fun h ↦ by
      have h2 : (2 : Fin 4) ∈ (C2 : Set (Fin 4)) := h ▸ (coversEdge_mk.mp hC1c).2
      have h3 : (3 : Fin 4) ∈ (C2 : Set (Fin 4)) := (coversEdge_mk.mp hC2c).2
      exact absurd (h𝒞'.1 C2 hC2m h2 h3 (by decide)) (by decide)
    have hpair : ({C1, C2} : Finset (Finset (Fin 4))) ⊆ 𝒞 := by
      intro C hC; simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hpair
    rw [Finset.card_pair hne12] at hc
    exact Nat.cast_le (m := 2).mpr hc
  have heq2 : partialECCNum diamondGraph diamondGraph.edgeSet = 2 := le_antisymm hle2 hge2
  have hred := (ecc_reduction_gramm_2 Set.Subset.rfl h02 hc02).2.2.2.1
  have hcoe : ((insert (0 : Fin 4)
      (insert 2 (Set.toFinite (diamondGraph.commonNeighbors 0 2)).toFinset) : Finset (Fin 4)) :
      Set (Fin 4)) = insert 0 (insert 2 (diamondGraph.commonNeighbors 0 2)) := by
    simp
  rw [hcoe, heq2] at hred
  have hrem1 : partialECCNum diamondGraph
      (diamondGraph.edgeSet \
        coveredEdgesByClique (insert 0 (insert 2 (diamondGraph.commonNeighbors 0 2)))) = 1 := by
    have hfin : partialECCNum diamondGraph
        (diamondGraph.edgeSet \
          coveredEdgesByClique (insert 0 (insert 2 (diamondGraph.commonNeighbors 0 2)))) ≠ ⊤ := by
      intro htop
      rw [htop] at hred
      exact absurd hred (by decide)
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hk' : (k : ℕ∞) = partialECCNum diamondGraph
        (diamondGraph.edgeSet \
          coveredEdgesByClique (insert 0 (insert 2 (diamondGraph.commonNeighbors 0 2)))) := hk
    rw [← hk'] at hred ⊢
    have : k = 1 := by
      have h' : ((2 : ℕ) : ℕ∞) = ((1 + k : ℕ) : ℕ∞) := by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        exact hred
      have hnat : 2 = 1 + k := Nat.cast_injective h'
      omega
    rw [this, Nat.cast_one]
  exact ⟨diamondGraph, 0, 2, h02, hc02, heq2, hrem1⟩

/-- **Non-vacuity witness for Repaired ECC Reduction 3 (`ecc_reduction_gramm_3_repaired`)**: On
`red3Graph` (`Fin 5`, triangles `{0,1,2}` and `{0,1,3}` plus `{3,4}`, `E' = E`), vertex `0` has
prisoners `{1, 2}`, exit `3`, uncovered edge `{1, 3}`, and removing `0` preserves
`partialECCNum`. -/
theorem witness_ecc_reduction_3_repaired :
    ∃ (G : SimpleGraph (Fin 5)) (v : Fin 5),
      (∃ p, IsPrisoner G v p) ∧
      (∃ x, IsExit G v x) ∧
      (∀ p, IsPrisoner G v p → ∃ y, y ≠ v ∧ s(p, y) ∈ G.edgeSet) ∧
      (∀ x, IsExit G v x → s(v, x) ∈ G.edgeSet →
        ∃ p, IsPrisoner G v p ∧ s(p, x) ∈ G.edgeSet) ∧
      partialECCNum G G.edgeSet =
        partialECCNum (G.induce ({v}ᶜ : Set (Fin 5))) (deleteVertUncovered G.edgeSet v) := by
  have hpris1 : IsPrisoner red3Graph 0 1 := isPrisoner_iff.mpr ⟨by decide, fun u hu ↦ by
    rw [mem_closedNeighborSet]; fin_cases u <;> simp_all [red3Graph]⟩
  have hexit3 : IsExit red3Graph 0 3 := isExit_iff.mpr ⟨by decide, ⟨4, by decide, by
    rw [mem_closedNeighborSet]; decide⟩⟩
  have hpris_uncov : ∀ p : Fin 5, IsPrisoner red3Graph 0 p →
      ∃ y : Fin 5, y ≠ 0 ∧ s(p, y) ∈ red3Graph.edgeSet := by
    intro p hp
    have h0p := (isPrisoner_iff.mp hp).1
    fin_cases p
    · exact absurd h0p (by decide)
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact absurd h0p (by decide)
  have hexit_dom : ∀ x : Fin 5, IsExit red3Graph 0 x → s(0, x) ∈ red3Graph.edgeSet →
      ∃ p : Fin 5, IsPrisoner red3Graph 0 p ∧ s(p, x) ∈ red3Graph.edgeSet := by
    intro x hx _
    obtain ⟨h0x, u, hxu, hunot⟩ := isExit_iff.mp hx
    fin_cases x
    · exact absurd h0x (by decide)
    · exfalso; exact hunot (mem_closedNeighborSet.mpr (by fin_cases u <;> simp_all [red3Graph]))
    · exfalso; exact hunot (mem_closedNeighborSet.mpr (by fin_cases u <;> simp_all [red3Graph]))
    · exact ⟨1, hpris1, by decide⟩
    · exact absurd h0x (by decide)
  exact ⟨red3Graph, 0, ⟨1, hpris1⟩, ⟨3, hexit3⟩, hpris_uncov, hexit_dom,
    (ecc_reduction_gramm_3_repaired Set.Subset.rfl hpris_uncov hexit_dom).1⟩

/-- **Non-vacuity witness for ECC Reduction 4 (`ecc_reduction_gramm_4`)**: On the 5-vertex bowtie
graph with all edges uncovered, `G[N'(0)]` has two distinct connected components (`{1, 2}` and
`{3, 4}`), and splitting `0` into two vertices preserves `partialECCNum = 2`. -/
theorem witness_ecc_reduction_4 :
    ∃ (G : SimpleGraph (Fin 5)) (v : Fin 5)
      (c₁ c₂ : (G.induce (uncoveredNeighbors G G.edgeSet v)).ConnectedComponent),
      c₁ ≠ c₂ ∧
      partialECCNum G G.edgeSet =
        partialECCNum (splitGraph G G.edgeSet v) (splitUncovered G G.edgeSet v) := by
  let U := uncoveredNeighbors bowtieGraph bowtieGraph.edgeSet 0
  let H := bowtieGraph.induce U
  have h1U : (1 : Fin 5) ∈ U := mem_uncoveredNeighbors.mpr ⟨by decide, by decide⟩
  have h3U : (3 : Fin 5) ∈ U := mem_uncoveredNeighbors.mpr ⟨by decide, by decide⟩
  let c₁ : H.ConnectedComponent := H.connectedComponentMk ⟨1, h1U⟩
  let c₂ : H.ConnectedComponent := H.connectedComponentMk ⟨3, h3U⟩
  have hne : c₁ ≠ c₂ := by
    intro heq
    have hreach : H.Reachable ⟨1, h1U⟩ ⟨3, h3U⟩ :=
      SimpleGraph.ConnectedComponent.exact heq
    obtain ⟨w⟩ := hreach
    have hinv : ∀ {a b : U} (p : H.Walk a b),
        (a.1 = 1 ∨ a.1 = 2) → (b.1 = 1 ∨ b.1 = 2) := by
      intro a b p ha
      induction p with
      | nil => exact ha
      | @cons x y z hxy _ ih =>
        apply ih
        have hxy' : bowtieGraph.Adj x.1 y.1 := hxy
        have hyne0 : y.1 ≠ 0 := (mem_uncoveredNeighbors.mp y.2).1.ne.symm
        rcases y with ⟨yv, hyU⟩
        dsimp only at hxy' hyne0 ⊢
        rcases ha with hx1 | hx2
        · rw [hx1] at hxy'
          have hyv : yv = 0 ∨ yv = 2 := by fin_cases yv <;> simp_all [bowtieGraph]
          exact Or.inr (hyv.resolve_left hyne0)
        · rw [hx2] at hxy'
          have hyv : yv = 0 ∨ yv = 1 := by fin_cases yv <;> simp_all [bowtieGraph]
          exact Or.inl (hyv.resolve_left hyne0)
    rcases hinv w (Or.inl rfl) with h | h
    · exact absurd (show (3 : Fin 5) = 1 from h) (by decide)
    · exact absurd (show (3 : Fin 5) = 2 from h) (by decide)
  exact ⟨bowtieGraph, 0, c₁, c₂, hne, (ecc_reduction_gramm_4 Set.Subset.rfl 0).2⟩

/-! ### 3. VCC Reductions 1–3 witnesses -/

/-- **Non-vacuity witness for VCC Reduction 1 (`vcc_reduction_simplicial`)**: On the 4-vertex
diamond graph, vertex `2` is simplicial (`N[2] = {0, 1, 2}`), `V \ N[2] = {3}` is nonempty, and
`vccNum G = 2 = 1 + vccNum (G - N[2])`. -/
theorem witness_vcc_reduction_1_simplicial :
    ∃ (G : SimpleGraph (Fin 4)) (v : Fin 4),
      G.IsSimplicial v ∧
      (closedNeighborSet G v)ᶜ.Nonempty ∧
      vccNum G = 1 + vccNum (G.induce (closedNeighborSet G v)ᶜ) ∧
      vccNum G = 2 := by
  classical
  have hsimp : diamondGraph.IsSimplicial 2 := by
    refine SimpleGraph.isSimplicial_iff.mpr fun a ha b hb hne ↦ ?_
    fin_cases a <;> fin_cases b <;> simp_all [diamondGraph]
  have hrem_ne : (closedNeighborSet diamondGraph 2)ᶜ.Nonempty :=
    ⟨3, by rw [Set.mem_compl_iff, mem_closedNeighborSet]; decide⟩
  have hred := (vcc_reduction_simplicial hsimp).2.2
  have hC1 : diamondGraph.IsClique (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro a ha b hb hne; fin_cases a <;> fin_cases b <;> simp_all [diamondGraph]
  have hcov2 : IsVCC diamondGraph {{0, 1, 2}, {3}} := by
    refine isVCC_iff.mpr ⟨fun C hC ↦ ?_, fun x ↦ ?_⟩
    · rcases Finset.mem_insert.mp hC with rfl | hC'
      · exact hC1
      · rw [Finset.mem_singleton.mp hC']; simp
    · fin_cases x
      · exact ⟨{0, 1, 2}, Finset.mem_insert_self _ _, by simp⟩
      · exact ⟨{0, 1, 2}, Finset.mem_insert_self _ _, by simp⟩
      · exact ⟨{0, 1, 2}, Finset.mem_insert_self _ _, by simp⟩
      · exact ⟨{3}, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by simp⟩
  have hle2 : vccNum diamondGraph ≤ 2 :=
    hcov2.vccNum_le.trans (Nat.cast_le.mpr (by decide))
  have hge2 : (2 : ℕ∞) ≤ vccNum diamondGraph := by
    obtain ⟨𝒞, h𝒞min⟩ := exists_isMinVCC diamondGraph
    rw [← h𝒞min.card_eq_vccNum]
    have h𝒞' := isVCC_iff.mp h𝒞min.isVCC
    obtain ⟨C2, hC2m, h2⟩ := h𝒞'.2 2
    obtain ⟨C3, hC3m, h3⟩ := h𝒞'.2 3
    have hne23 : C2 ≠ C3 := fun h ↦
      absurd (h𝒞'.1 C3 hC3m (h ▸ h2) h3 (by decide)) (by decide)
    have hpair : ({C2, C3} : Finset (Finset (Fin 4))) ⊆ 𝒞 := by
      intro C hC; simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hpair
    rw [Finset.card_pair hne23] at hc
    exact Nat.cast_le (m := 2).mpr hc
  exact ⟨diamondGraph, 2, hsimp, hrem_ne, hred, le_antisymm hle2 hge2⟩

/-- **Non-vacuity witness for VCC Reduction 2 (`vcc_reduction_crown`, flared crown)**: On the
6-vertex graph `crownGraph`, `H = {3, 4}` and `I = {0, 1, 2}` form a flared crown (`|I| = 3 > 2 =
|H|`) with matching `M = {{0, 3}, {1, 4}}` and nonempty remainder `V \ N[I] = {5}`, yielding
`θ(G) = 3 + θ(G[{5}]) = 4`. -/
theorem witness_vcc_reduction_2_crown_flared :
    ∃ (G : SimpleGraph (Fin 6)) (H I : Set (Fin 6)),
      IsFlaredCrown G H I ∧
      (setClosedNeighborSet G I)ᶜ.Nonempty ∧
      vccNum G = (I.ncard : ℕ∞) + vccNum (G.induce (setClosedNeighborSet G I)ᶜ) ∧
      I.ncard = 3 ∧ H.ncard = 2 := by
  let H : Set (Fin 6) := {3, 4}
  let I : Set (Fin 6) := {0, 1, 2}
  have hI_indep : crownGraph.IsIndepSet I := by
    intro a ha b hb hne
    fin_cases a <;> fin_cases b <;> simp_all [I, crownGraph]
  have hNH : setOpenNeighborSet crownGraph I = H := by
    ext v
    simp only [mem_setOpenNeighborSet, I, H, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases v <;> decide
  let M : crownGraph.Subgraph :=
    { verts := {0, 1, 3, 4}
      Adj := fun a b ↦ s(a, b) = s(0, 3) ∨ s(a, b) = s(1, 4)
      adj_sub := fun {a b} h ↦ by
        rcases h with h | h <;> (dsimp [crownGraph]; simp [h])
      edge_vert := fun {a b} h ↦ by
        fin_cases a <;> fin_cases b <;> simp_all
      symm := ⟨fun a b h ↦ by simpa [Sym2.eq_swap] using h⟩ }
  have hM : IsMatchingBetween crownGraph H I M := by
    refine isMatchingBetween_iff.mpr ⟨?_, ?_, ?_, ?_⟩
    · intro v hv
      fin_cases v
      · exact ⟨3, Or.inl rfl, fun w hw ↦ by fin_cases w <;> simp_all [M]⟩
      · exact ⟨4, Or.inr rfl, fun w hw ↦ by fin_cases w <;> simp_all [M]⟩
      · simp [M] at hv
      · exact ⟨0, Or.inl Sym2.eq_swap, fun w hw ↦ by fin_cases w <;> simp_all [M]⟩
      · exact ⟨1, Or.inr Sym2.eq_swap, fun w hw ↦ by fin_cases w <;> simp_all [M]⟩
      · simp [M] at hv
    · intro v hv
      rcases hv with rfl | rfl <;> simp [M]
    · intro v hv
      simp only [M, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> simp [H, I]
    · intro u v huv
      rcases huv with h | h <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨by simp [I], by simp [H]⟩
      · exact Or.inl ⟨by simp [H], by simp [I]⟩
      · exact Or.inr ⟨by simp [I], by simp [H]⟩
      · exact Or.inl ⟨by simp [H], by simp [I]⟩
  have hI_card : I.ncard = 3 := by
    have : I = (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6)) := by ext x; simp [I]
    rw [this, Set.ncard_coe_finset]; decide
  have hH_card : H.ncard = 2 := by
    have : H = (({3, 4} : Finset (Fin 6)) : Set (Fin 6)) := by ext x; simp [H]
    rw [this, Set.ncard_coe_finset]; decide
  have hcrown : IsHeadCrown crownGraph H I :=
    isHeadCrown_iff.mpr ⟨hI_indep, hNH, M, hM⟩
  have hflared : IsFlaredCrown crownGraph H I :=
    isFlaredCrown_iff.mpr ⟨hcrown, by omega⟩
  have hrem_ne : (setClosedNeighborSet crownGraph I)ᶜ.Nonempty := by
    refine ⟨5, ?_⟩
    rw [Set.mem_compl_iff, setClosedNeighborSet_eq_union, hNH]
    simp [I, H]
  have hred := (vcc_reduction_crown hI_indep hNH hM).2.2.2.2
  exact ⟨crownGraph, H, I, hflared, hrem_ne, hred, hI_card, hH_card⟩

/-- **Non-vacuity witness for VCC Reduction 3 (`vcc_reduction_degree2_folding`) and non-disjoint
unfolding (`main.tex:479-484`)**: On the 5-vertex path `P_5` (`0 - 1 - 2 - 3 - 4`), vertex `2` is
a foldable degree-2 vertex with neighbors `1, 3`. In `G^f = foldGraph P_5 {2, 1, 3}`, the two
2-cliques `{0, v'}` and `{v', 4}` form a **non-disjoint** minimum VCC in which BOTH cliques cover
`v'`; stripping `v'` from all remaining cliques via `unfoldDegTwoCover` yields a valid minimum VCC
of `P_5` of size `3`. -/
theorem witness_vcc_reduction_3_degree2_folding :
    ∃ (G : SimpleGraph (Fin 5)) (v u w : Fin 5)
      (𝒞f : Finset (Finset (FoldVert ({v, u, w} : Set (Fin 5)))))
      (C₁ C₂ : Finset (FoldVert ({v, u, w} : Set (Fin 5)))),
      IsFoldableDegTwo G v u w ∧
      vccNum G = vccNum (foldGraph G {v, u, w}) + 1 ∧
      IsMinVCC (foldGraph G {v, u, w}) 𝒞f ∧
      C₁ ∈ 𝒞f ∧ C₂ ∈ 𝒞f ∧ C₁ ≠ C₂ ∧ none ∈ C₁ ∧ none ∈ C₂ ∧
      IsMinVCC G (unfoldDegTwoCover G v u w 𝒞f C₁) := by
  classical
  have hNv : path5Graph.neighborSet 2 = {1, 3} := by
    ext x; fin_cases x <;> simp [SimpleGraph.mem_neighborSet, path5Graph]
  have hcross : AreCrossingIndependent path5Graph 1 3 := by
    refine areCrossingIndependent_iff.mpr fun {x y} hxy hx hy ↦ ?_
    fin_cases x <;> fin_cases y <;> simp_all [SimpleGraph.mem_neighborSet, path5Graph]
  have hfold : IsFoldableDegTwo path5Graph 2 1 3 :=
    isFoldableDegTwo_iff.mpr ⟨by decide, by decide, hNv, hcross⟩
  let S : Set (Fin 5) := {2, 1, 3}
  have h0notS : (0 : Fin 5) ∉ S := by simp [S]
  have h4notS : (4 : Fin 5) ∉ S := by simp [S]
  let v0 : FoldVert S := some ⟨0, h0notS⟩
  let v4 : FoldVert S := some ⟨4, h4notS⟩
  let C₁ : Finset (FoldVert S) := {none, v0}
  let C₂ : Finset (FoldVert S) := {none, v4}
  let 𝒞f : Finset (Finset (FoldVert S)) := {C₁, C₂}
  have hC1_cl : (foldGraph path5Graph S).IsClique (C₁ : Set (FoldVert S)) := by
    intro a ha b hb hne
    simp only [C₁, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨1, Or.inr (Or.inl rfl), show path5Graph.Adj 1 0 by decide⟩
    · exact ⟨1, Or.inr (Or.inl rfl), show path5Graph.Adj 1 0 by decide⟩
    · exact (hne rfl).elim
  have hC2_cl : (foldGraph path5Graph S).IsClique (C₂ : Set (FoldVert S)) := by
    intro a ha b hb hne
    simp only [C₂, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨3, Or.inr (Or.inr rfl), show path5Graph.Adj 3 4 by decide⟩
    · exact ⟨3, Or.inr (Or.inr rfl), show path5Graph.Adj 3 4 by decide⟩
    · exact (hne rfl).elim
  have h𝒞f_vcc : IsVCC (foldGraph path5Graph S) 𝒞f := by
    refine isVCC_iff.mpr ⟨fun C hC ↦ ?_, fun z ↦ ?_⟩
    · rcases Finset.mem_insert.mp hC with rfl | hC'
      · exact hC1_cl
      · rw [Finset.mem_singleton.mp hC']; exact hC2_cl
    · cases z with
      | none => exact ⟨C₁, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
      | some x =>
        rcases x with ⟨xv, hxS⟩
        have hx04 : xv = 0 ∨ xv = 4 := by fin_cases xv <;> simp_all [S]
        rcases hx04 with rfl | rfl
        · exact ⟨C₁, Finset.mem_insert_self _ _, by simp [C₁, v0]⟩
        · exact ⟨C₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by simp [C₂, v4]⟩
  have hneC12 : C₁ ≠ C₂ := fun h ↦ by
    have hv0_in : v0 ∈ C₂ := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v0)
    simp only [C₂, Finset.mem_insert, Finset.mem_singleton] at hv0_in
    rcases hv0_in with h1 | h2
    · dsimp only [v0] at h1; cases h1
    · exact absurd (show (0 : Fin 5) = 4 from congrArg Subtype.val (Option.some.inj h2))
        (by decide)
  have h𝒞f_card : 𝒞f.card = 2 := Finset.card_pair hneC12
  have hge2 : ∀ 𝒟 : Finset (Finset (FoldVert S)), IsVCC (foldGraph path5Graph S) 𝒟 →
      2 ≤ 𝒟.card := by
    intro 𝒟 h𝒟
    have h𝒟' := isVCC_iff.mp h𝒟
    obtain ⟨D0, hD0m, h0⟩ := h𝒟'.2 v0
    obtain ⟨D4, hD4m, h4⟩ := h𝒟'.2 v4
    have hne04 : D0 ≠ D4 := fun h ↦ by
      have hadj : (foldGraph path5Graph S).Adj v0 v4 :=
        h𝒟'.1 D4 hD4m (h ▸ h0) h4 (fun heq ↦
          absurd (show (0 : Fin 5) = 4 from congrArg Subtype.val (Option.some.inj heq))
            (by decide))
      exact absurd (show path5Graph.Adj 0 4 from hadj) (by decide)
    have hpair : ({D0, D4} : Finset (Finset (FoldVert S))) ⊆ 𝒟 := by
      intro D hD; simp only [Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hpair
    rw [Finset.card_pair hne04] at hc
    exact hc
  have h𝒞f_min : IsMinVCC (foldGraph path5Graph S) 𝒞f :=
    isMinVCC_iff.mpr ⟨h𝒞f_vcc, fun 𝒟 h𝒟 ↦ h𝒞f_card.le.trans (hge2 𝒟 h𝒟)⟩
  have hred := vcc_reduction_degree2_folding hfold
  refine ⟨path5Graph, 2, 1, 3, 𝒞f, C₁, C₂, hfold, hred.1, h𝒞f_min,
    Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
    hneC12, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _,
    hred.2 𝒞f C₁ h𝒞f_min (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)⟩

end Papers.arxiv_2306_17804
