module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant Asthana, Shreev Goyal, "Rainbow Stars
   and Rota's Basis Conjecture for Graphic Matroids", arXiv:2310.19242,
   https://arxiv.org/abs/2310.19242v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19242.DistinctCenters

/-!
# Canonical Distinct-Center Star Graph Family and Small-Order Witnesses

Formalization of the `4`-vertex and `5`-vertex worked examples from Section 3.1 of Asthana and
Goyal (`arXiv:2310.19242v1`, *"Rainbow Stars and Rota's Basis Conjecture for Graphic Matroids"*),
realized as instances of the canonical `n`-vertex family `distinctCenterStarGraph n`.

## Main declarations

* `Papers.arxiv_2310_19242.distinctCenterStarGraph`: canonical `n`-vertex edge-colored
  multigraph whose `n - 1` color classes under `Prod.fst` are spanning stars with pairwise distinct
  centers `Fin.castLE (Nat.sub_le n 1) k`.
* `Papers.arxiv_2310_19242.distinctCenterStarGraph_colorClass_isSpanningStarAt`,
  `Papers.arxiv_2310_19242.distinctCenterStarGraph_connected`,
  `Papers.arxiv_2310_19242.distinctCenterStarGraph_ncard_edgeSet`,
  `Papers.arxiv_2310_19242.distinctCenterStarGraph_starsToStars`,
  `Papers.arxiv_2310_19242.distinctCenterStarGraph_existsUnique_isRainbowSpanningStarDecomp`,
  `Papers.arxiv_2310_19242.distinctCenterStarGraph_decomp_eq`: structural API and unique
  decomposition characterization for `distinctCenterStarGraph n`.
* `Papers.arxiv_2310_19242.distinctCenterStarGraph_four_witness`,
  `Papers.arxiv_2310_19242.distinctCenterStarGraph_five_witness`: the explicit `4`-vertex
  (`9`-edge) and `5`-vertex (`16`-edge) Section 3.1 witnesses.

## Source correspondence

Source paper: Anant Asthana and Shreev Goyal, `arXiv:2310.19242v1` (`main.tex`), Section 3.1:

* `n = 4` and `n = 5` distinct-center examples (lines 262–575): `distinctCenterStarGraph`,
  `distinctCenterStarGraph_decomp_eq`, `distinctCenterStarGraph_four_witness`,
  `distinctCenterStarGraph_five_witness`.

## Formalization Notes

None.
-/

public section

open Set Function Finset Graph
open scoped Graph

namespace Papers.arxiv_2310_19242

section Witnesses

/-- Canonical `n`-vertex edge-colored multigraph whose color classes under `Prod.fst` are `n - 1`
spanning stars with pairwise distinct centers `Fin.castLE (Nat.sub_le n 1) k`. -/
def distinctCenterStarGraph (n : ℕ) : Graph (Fin n) (Fin (n - 1) × Fin n) where
  vertexSet := Set.univ
  edgeSet := {e : Fin (n - 1) × Fin n | e.2 ≠ Fin.castLE (Nat.sub_le n 1) e.1}
  IsLink e x y :=
    e.2 ≠ Fin.castLE (Nat.sub_le n 1) e.1 ∧
      ((x = Fin.castLE (Nat.sub_le n 1) e.1 ∧ y = e.2) ∨
        (x = e.2 ∧ y = Fin.castLE (Nat.sub_le n 1) e.1))
  isLink_symm _ _ := ⟨fun _ _ h ↦
    ⟨h.1, h.2.elim (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩) (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩)⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun he ↦ ⟨Fin.castLE (Nat.sub_le n 1) e.1, e.2, he, Or.inl ⟨rfl, rfl⟩⟩,
     fun ⟨_, _, h⟩ ↦ h.1⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The vertex set of `distinctCenterStarGraph n` is `Set.univ`. -/
@[simp, grind =] theorem vertexSet_distinctCenterStarGraph (n : ℕ) :
    V(distinctCenterStarGraph n) = Set.univ := by
  rw [distinctCenterStarGraph]

/-- The edge set of `distinctCenterStarGraph n`. -/
@[simp, grind =] theorem edgeSet_distinctCenterStarGraph (n : ℕ) :
    E(distinctCenterStarGraph n) =
      {e : Fin (n - 1) × Fin n | e.2 ≠ Fin.castLE (Nat.sub_le n 1) e.1} := by
  rw [distinctCenterStarGraph]

/-- Link characterization of `distinctCenterStarGraph n`. -/
@[simp, grind =] theorem distinctCenterStarGraph_isLink_iff (n : ℕ)
    {e : Fin (n - 1) × Fin n} {x y : Fin n} :
    (distinctCenterStarGraph n).IsLink e x y ↔
      e.2 ≠ Fin.castLE (Nat.sub_le n 1) e.1 ∧
        ((x = Fin.castLE (Nat.sub_le n 1) e.1 ∧ y = e.2) ∨
          (x = e.2 ∧ y = Fin.castLE (Nat.sub_le n 1) e.1)) := by
  rw [distinctCenterStarGraph]

/-- Every color class `k : Fin (n - 1)` of `distinctCenterStarGraph n` under `Prod.fst` is a
spanning star centered at `Fin.castLE (Nat.sub_le n 1) k`. -/
theorem distinctCenterStarGraph_colorClass_isSpanningStarAt (n : ℕ) (k : Fin (n - 1)) :
    IsSpanningStarAt (colorClass (distinctCenterStarGraph n) Prod.fst k)
      (distinctCenterStarGraph n) (Fin.castLE (Nat.sub_le n 1) k) := by
  let G := distinctCenterStarGraph n
  have hres : colorClass G Prod.fst k = G.restrict (E(G) ∩ {e | e.1 = k}) := by
    rw [colorClass_def]
    refine Graph.ext (by simp) fun e x y ↦ ?_
    simp only [restrict_isLink, mem_inter_iff, mem_ofPred_eq, G]
    exact ⟨fun ⟨hc, hl⟩ ↦ ⟨⟨hl.edge_mem, hc⟩, hl⟩, fun ⟨⟨_, hc⟩, hl⟩ ↦ ⟨hc, hl⟩⟩
  rw [hres]
  refine isSpanningStarAt_restrict (by simp [G]) (fun e ⟨heE, hck⟩ ↦ ?_) (fun v _ hvr ↦ ?_)
  · refine ⟨e.2, ?_, ?_⟩
    · intro hEq
      rw [edgeSet_distinctCenterStarGraph, mem_ofPred_eq, hck] at heE
      exact heE hEq
    · rw [distinctCenterStarGraph_isLink_iff]
      rw [edgeSet_distinctCenterStarGraph, mem_ofPred_eq] at heE
      exact ⟨heE, Or.inl ⟨congrArg (Fin.castLE (Nat.sub_le n 1)) hck.symm, rfl⟩⟩
  · refine ⟨(k, v), ⟨⟨?_, rfl⟩, ?_⟩, fun e ⟨⟨heE, hck⟩, hlink⟩ ↦ ?_⟩
    · rw [edgeSet_distinctCenterStarGraph, mem_ofPred_eq]
      exact hvr
    · rw [distinctCenterStarGraph_isLink_iff]
      exact ⟨hvr, Or.inl ⟨rfl, rfl⟩⟩
    · rw [distinctCenterStarGraph_isLink_iff] at hlink
      rcases hlink.2 with ⟨_, rfl⟩ | ⟨_, hve⟩
      · exact Prod.ext hck rfl
      · exact (hvr (hve.trans (congrArg (Fin.castLE (Nat.sub_le n 1)) hck))).elim

/-- For `1 ≤ n`, `distinctCenterStarGraph n` is connected. -/
theorem distinctCenterStarGraph_connected {n : ℕ} (hn : 1 ≤ n) :
    (distinctCenterStarGraph n).Connected := by
  by_cases hn1 : n = 1
  · subst hn1
    refine connected_of_vertexSet_eq_singleton (x := 0) ?_
    ext x
    simp [Fin.eq_zero x]
  · have hpos : 0 < n - 1 := by omega
    exact (distinctCenterStarGraph_colorClass_isSpanningStarAt n ⟨0, hpos⟩).isSpanningTree.connected

/-- `distinctCenterStarGraph n` has `(n - 1) * (n - 1)` edges. -/
theorem distinctCenterStarGraph_ncard_edgeSet {n : ℕ} :
    E(distinctCenterStarGraph n).ncard = (n - 1) * (n - 1) := by
  have hmono : IsMonoSpanningTreeColoring (distinctCenterStarGraph n) Prod.fst :=
    (isMonoSpanningTreeColoring_def _ _).mpr fun k ↦
      (distinctCenterStarGraph_colorClass_isSpanningStarAt n k).isSpanningTree
  rw [hmono.ncard_edgeSet, vertexSet_distinctCenterStarGraph]
  simp

/-- For `1 ≤ n`, `distinctCenterStarGraph n` satisfies `StarsToStars` under `Prod.fst`. -/
theorem distinctCenterStarGraph_starsToStars {n : ℕ} (hn : 1 ≤ n) :
    StarsToStars (distinctCenterStarGraph n) Prod.fst := by
  have hcard : Fintype.card (Fin (n - 1)) = V(distinctCenterStarGraph n).ncard - 1 := by
    simp
  exact starsToStars_of_injective_center (distinctCenterStarGraph_connected hn) hcard
    (distinctCenterStarGraph_colorClass_isSpanningStarAt n)
    (Fin.castLE_injective (Nat.sub_le n 1))

/-- For `1 ≤ n`, `distinctCenterStarGraph n` admits a unique rainbow spanning star decomposition
under `Prod.fst`. -/
theorem distinctCenterStarGraph_existsUnique_isRainbowSpanningStarDecomp {n : ℕ} (hn : 1 ≤ n) :
    ∃! D : Set (Graph (Fin n) (Fin (n - 1) × Fin n)),
      IsRainbowSpanningStarDecomp (distinctCenterStarGraph n) Prod.fst D := by
  have hcard : Fintype.card (Fin (n - 1)) = V(distinctCenterStarGraph n).ncard - 1 := by
    simp
  exact existsUnique_isRainbowSpanningStarDecomp_of_injective_center
    (distinctCenterStarGraph_connected hn) hcard
    (distinctCenterStarGraph_colorClass_isSpanningStarAt n)
    (Fin.castLE_injective (Nat.sub_le n 1))

/-- For `1 ≤ n`, every rainbow spanning star decomposition of
`(distinctCenterStarGraph n, Prod.fst)` equals the range of `distinctCenterRainbowStar` with
uncolored vertex `⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩`. -/
theorem distinctCenterStarGraph_decomp_eq {n : ℕ} (hn : 1 ≤ n)
    {D : Set (Graph (Fin n) (Fin (n - 1) × Fin n))}
    (hD : IsRainbowSpanningStarDecomp (distinctCenterStarGraph n) Prod.fst D) :
    D = Set.range (distinctCenterRainbowStar (distinctCenterStarGraph n) Prod.fst
      (Fin.castLE (Nat.sub_le n 1)) ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := by
  let v₀ : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hv₀_not : v₀ ∉ Set.range (Fin.castLE (Nat.sub_le n 1)) := by
    rintro ⟨k, hk⟩
    have hval : (Fin.castLE (Nat.sub_le n 1) k : ℕ) = v₀.1 := congrArg Fin.val hk
    simp only [Fin.val_castLE, v₀] at hval
    omega
  exact isRainbowSpanningStarDecomp_eq_range_distinctCenterRainbowStar
    (distinctCenterStarGraph_connected hn) (by simp)
    (distinctCenterStarGraph_colorClass_isSpanningStarAt n)
    (Fin.castLE_injective (Nat.sub_le n 1)) (Set.mem_univ v₀) hv₀_not hD

/-- **4-vertex witness**: `distinctCenterStarGraph 4` has `4` vertices, `9` edges colored with `3`
colors (`Fin 3`), monochromatic spanning stars centered at `0, 1, 2 : Fin 4`, satisfies
`StarsToStars`, and admits a unique rainbow spanning star decomposition. -/
theorem distinctCenterStarGraph_four_witness :
    let G := distinctCenterStarGraph 4
    let center : Fin 3 → Fin 4 := Fin.castLE (by omega)
    V(G).ncard = 4 ∧ Fintype.card (Fin 3) = 3 ∧ E(G).ncard = 9 ∧ G.Connected ∧
      Injective center ∧
      (∀ k : Fin 3, IsSpanningStarAt (colorClass G Prod.fst k) G (center k)) ∧
      StarsToStars G Prod.fst ∧
      (∃! D : Set (Graph (Fin 4) (Fin 3 × Fin 4)), IsRainbowSpanningStarDecomp G Prod.fst D) ∧
      Nat.card {D : Set (Graph (Fin 4) (Fin 3 × Fin 4)) //
        IsRainbowSpanningStarDecomp G Prod.fst D} = 1 := by
  refine ⟨by simp, by simp, distinctCenterStarGraph_ncard_edgeSet,
    distinctCenterStarGraph_connected (by omega), Fin.castLE_injective _,
    distinctCenterStarGraph_colorClass_isSpanningStarAt 4,
    distinctCenterStarGraph_starsToStars (by omega),
    distinctCenterStarGraph_existsUnique_isRainbowSpanningStarDecomp (by omega), ?_⟩
  exact natCard_isRainbowSpanningStarDecomp_of_injective_center
    (distinctCenterStarGraph_connected (by omega)) (by simp)
    (distinctCenterStarGraph_colorClass_isSpanningStarAt 4) (Fin.castLE_injective _)

/-- **5-vertex witness**: `distinctCenterStarGraph 5` has `5` vertices, `16` edges colored with `4`
colors (`Fin 4`), monochromatic spanning stars centered at `0, 1, 2, 3 : Fin 5`, satisfies
`StarsToStars`, and admits a unique rainbow spanning star decomposition. -/
theorem distinctCenterStarGraph_five_witness :
    let G := distinctCenterStarGraph 5
    let center : Fin 4 → Fin 5 := Fin.castLE (by omega)
    V(G).ncard = 5 ∧ Fintype.card (Fin 4) = 4 ∧ E(G).ncard = 16 ∧ G.Connected ∧
      Injective center ∧
      (∀ k : Fin 4, IsSpanningStarAt (colorClass G Prod.fst k) G (center k)) ∧
      StarsToStars G Prod.fst ∧
      (∃! D : Set (Graph (Fin 5) (Fin 4 × Fin 5)), IsRainbowSpanningStarDecomp G Prod.fst D) ∧
      Nat.card {D : Set (Graph (Fin 5) (Fin 4 × Fin 5)) //
        IsRainbowSpanningStarDecomp G Prod.fst D} = 1 := by
  refine ⟨by simp, by simp, distinctCenterStarGraph_ncard_edgeSet,
    distinctCenterStarGraph_connected (by omega), Fin.castLE_injective _,
    distinctCenterStarGraph_colorClass_isSpanningStarAt 5,
    distinctCenterStarGraph_starsToStars (by omega),
    distinctCenterStarGraph_existsUnique_isRainbowSpanningStarDecomp (by omega), ?_⟩
  exact natCard_isRainbowSpanningStarDecomp_of_injective_center
    (distinctCenterStarGraph_connected (by omega)) (by simp)
    (distinctCenterStarGraph_colorClass_isSpanningStarAt 5) (Fin.castLE_injective _)

end Witnesses

end Papers.arxiv_2310_19242
