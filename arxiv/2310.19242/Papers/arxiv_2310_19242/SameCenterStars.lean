module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant Asthana, Shreev Goyal, "Rainbow Stars
   and Rota's Basis Conjecture for Graphic Matroids", arXiv:2310.19242,
   https://arxiv.org/abs/2310.19242v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19242.IdenticalTrees

/-!
# Same-Center Monochromatic Spanning Stars and Enumeration

Formalization of Section 3.2 of Asthana and Goyal (`arXiv:2310.19242v2`,
*"Rainbow Stars and Rota's Basis Conjecture for Graphic Matroids"*):

1. When all monochromatic spanning stars of `(G, c)` share a common center `r`, every spanning tree
   of `G` is a spanning star centered at `r`. Therefore `StarsToStars G c` holds and the number
   of unordered rainbow spanning star decompositions is
   `L_{n-1} / (n-1)! = shaoWeiSum (n - 1)` (`\label{thm:latin}` and Equations (1)–(2)).
2. Concrete verification on the canonical same-center star multigraph `sameCenterStarGraph n` for
   `n = 1, 2, 3, 4, 5` (yielding Table counts `1, 1, 1, 2, 24`).

## Main declarations

* `Papers.arxiv_2310_19242.isSpanningStarAt_of_same_center`,
  `Papers.arxiv_2310_19242.isRainbowSpanningStarDecomp_iff_treeDecomp_of_same_center`,
  `Papers.arxiv_2310_19242.starsToStars_of_same_center`,
  `Papers.arxiv_2310_19242.starsToStars_of_exists_same_center`: every spanning tree is a
  common-center star and `StarsToStars` holds.
* `Papers.arxiv_2310_19242.rainbowStarDecompEquivLatinRowSet`,
  `Papers.arxiv_2310_19242.factorial_mul_card_rainbowStarDecomp_eq_card_latinSquare`,
  `Papers.arxiv_2310_19242.card_rainbowStarDecomp_eq_div_factorial`,
  `Papers.arxiv_2310_19242.card_rainbowStarDecomp_eq_shaoWeiSum`,
  `card_rainbowStarDecomp_eq_sum_isZeroOne`: Latin-square quotient count and Shao–Wei permanent
  formula (Equations (1)–(2)).
* `Papers.arxiv_2310_19242.sameCenterStarGraph`,
  `Papers.arxiv_2310_19242.starsToStars_sameCenterStarGraph`,
  `Papers.arxiv_2310_19242.card_rainbowStarDecomp_sameCenterStarGraph_eq_shaoWeiSum`,
  `Papers.arxiv_2310_19242.card_rainbowStarDecomp_sameCenterStarGraph_one` through `_five`:
  canonical `n`-vertex family and exact `1 ≤ n ≤ 5` table entries (`1, 1, 1, 2, 24`).

## Source correspondence

Source paper: Anant Asthana and Shreev Goyal, `arXiv:2310.19242v2` (`main.tex`), Section 3.2:

* `\label{thm:starssame}`: `isSpanningStarAt_of_same_center`,
  `isRainbowSpanningStarDecomp_iff_treeDecomp_of_same_center`, `starsToStars_of_same_center`,
  `starsToStars_of_exists_same_center`.
* `\label{thm:latin}`: `rainbowStarDecompEquivLatinRowSet`,
  `factorial_mul_card_rainbowStarDecomp_eq_card_latinSquare`,
  `card_rainbowStarDecomp_eq_div_factorial`.
* Equations (1)–(2) and Table (`1 ≤ n ≤ 5`, lines 863–885): Equation (1) is
  `LatinSquare.card_latinSquare_eq_factorial_mul_shaoWeiSum` (imported from
  `PaperLib.Combinatorics.LatinSquare.ShaoWei`); Equation (2) is
  `card_rainbowStarDecomp_eq_shaoWeiSum` and `card_rainbowStarDecomp_eq_sum_isZeroOne`; Table
  entries `1, 1, 1, 2, 24` for `1 ≤ n ≤ 5` are
  `card_rainbowStarDecomp_sameCenterStarGraph_one` through `_five`.

## Formalization Notes

None.
-/

public section

open Set Function Finset Graph
open scoped Graph

universe u v w

namespace Papers.arxiv_2310_19242

/-! ### 1. Same-Center Monochromatic Spanning Stars -/

section SameCenterStars

variable {α : Type u} {β : Type v} {ι : Type w} {G T : Graph α β} {c : β → ι}

/-- When `ι` is nonempty and every color class `colorClass G c k` is a spanning star of `G`
centered at `r`, every spanning tree `T` of `G` is also a spanning star centered at `r`. -/
theorem isSpanningStarAt_of_same_center [Nonempty ι] {r : α}
    (hstar : ∀ k : ι, IsSpanningStarAt (colorClass G c k) G r)
    (hT : T.IsSpanningTree G) : IsSpanningStarAt T G r := by
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  refine (isSpanningStarAt_def T G r).mpr
    ⟨hT, (isStarAt_def T r).mpr ⟨hT.isTree, hT.vertexSet_eq.symm ▸ (hstar k₀).center_mem, ?_⟩⟩
  intro e heT
  have heG : e ∈ E(G) := hT.le.edgeSet_mono heT
  have hec : e ∈ E(colorClass G c (c e)) := mem_edgeSet_colorClass_iff.mpr ⟨heG, rfl⟩
  have hincG : G.Inc e r :=
    ((hstar (c e)).isStarAt.inc_center hec).mono (colorClass_le G c (c e))
  exact (hT.le.inc_congr heT).mpr hincG

/-- When every monochromatic color class of `(G, c)` is a spanning star centered at `r`, a
collection `D` is a rainbow spanning star decomposition iff it is a rainbow spanning tree
decomposition. -/
theorem isRainbowSpanningStarDecomp_iff_treeDecomp_of_same_center [Fintype ι] {r : α}
    (hstar : ∀ k : ι, IsSpanningStarAt (colorClass G c k) G r) (D : Set (Graph α β)) :
    IsRainbowSpanningStarDecomp G c D ↔ IsRainbowSpanningTreeDecomp G c D := by
  refine ⟨IsRainbowSpanningStarDecomp.isRainbowSpanningTreeDecomp, fun hD ↦ ?_⟩
  refine (isRainbowSpanningStarDecomp_def G c D).mpr
    ⟨hD.encard_eq, fun S hS ↦ ?_, hD.pairwise_disjoint, hD.biUnion_edgeSet_eq⟩
  by_cases hempty : IsEmpty ι
  · have hzero : D.encard = 0 := by rw [hD.encard_eq, Fintype.card_eq_zero, Nat.cast_zero]
    rw [encard_eq_zero.mp hzero] at hS
    exact hS.elim
  · rw [not_isEmpty_iff] at hempty
    have hST := hD.isRainbowSpanningTree_of_mem hS
    exact (isRainbowSpanningStar_def S G c).mpr
      ⟨(isSpanningStarAt_of_same_center hstar hST.isSpanningTree).isSpanningStar, hST.isRainbow⟩

private lemma isMonoSpanningTreeColoring_of_same_center {r : α}
    (hstar : ∀ k : ι, IsSpanningStarAt (colorClass G c k) G r) :
    IsMonoSpanningTreeColoring G c :=
  (isMonoSpanningTreeColoring_def G c).mpr fun k ↦ (hstar k).isSpanningTree

private lemma hasSameUnderlyingEdges_of_same_center {r : α}
    (hstar : ∀ k : ι, IsSpanningStarAt (colorClass G c k) G r) :
    ∀ k₁ k₂ : ι, HasSameUnderlyingEdges (colorClass G c k₁) (colorClass G c k₂) :=
  fun k₁ k₂ ↦ (hstar k₁).hasSameUnderlyingEdges (hstar k₂)

/-- `StarsToStars G c` holds whenever `G` is connected, `Fintype.card ι = V(G).ncard - 1`, and
all monochromatic spanning stars share an explicit common center `r`. -/
theorem starsToStars_of_same_center [Finite V(G)] [Fintype ι]
    (hG : G.Connected) (hcard : Fintype.card ι = V(G).ncard - 1)
    (r : α) (hstar : ∀ k : ι, IsSpanningStarAt (colorClass G c k) G r) :
    StarsToStars G c := by
  obtain ⟨D, hD⟩ := (treesToTrees_def G c).mp (treesToTrees_of_same_underlying_trees hG hcard
    (isMonoSpanningTreeColoring_of_same_center hstar)
    (hasSameUnderlyingEdges_of_same_center hstar))
  exact (starsToStars_def G c).mpr
    ⟨D, (isRainbowSpanningStarDecomp_iff_treeDecomp_of_same_center hstar D).mpr hD⟩

/-- `StarsToStars G c` holds whenever `G` is connected, `Fintype.card ι = V(G).ncard - 1`, and
there exists a vertex `r` serving as center of every monochromatic spanning star. -/
theorem starsToStars_of_exists_same_center [Finite V(G)] [Fintype ι]
    (hG : G.Connected) (hcard : Fintype.card ι = V(G).ncard - 1)
    (hstar : ∃ r : α, ∀ k : ι, IsSpanningStarAt (colorClass G c k) G r) :
    StarsToStars G c :=
  let ⟨r, hr⟩ := hstar
  starsToStars_of_same_center hG hcard r hr

/-- Explicit equivalence between rainbow spanning star decompositions of a same-center
monochromatic spanning star graph and unordered Latin row sets of order `V(G).ncard - 1`. -/
noncomputable def rainbowStarDecompEquivLatinRowSet
    [Finite V(G)] [Fintype ι] (hG : G.Connected)
    (hcard : Fintype.card ι = V(G).ncard - 1)
    {r : α} (hstar : ∀ k : ι, IsSpanningStarAt (colorClass G c k) G r) :
    {D : Set (Graph α β) // IsRainbowSpanningStarDecomp G c D} ≃
      {S : Finset (Equiv.Perm (Fin (V(G).ncard - 1))) // LatinSquare.IsLatinRowSet S} :=
  (Equiv.subtypeEquivRight (isRainbowSpanningStarDecomp_iff_treeDecomp_of_same_center hstar)).trans
    (rainbowTreeDecompEquivLatinRowSet hG hcard
      (isMonoSpanningTreeColoring_of_same_center hstar)
      (hasSameUnderlyingEdges_of_same_center hstar))

/-- When all monochromatic spanning stars share center `r`, `(V(G).ncard - 1)!` times the number
of rainbow spanning star decompositions equals `Nat.card (LatinSquare (Fin (V(G).ncard - 1)))`. -/
theorem factorial_mul_card_rainbowStarDecomp_eq_card_latinSquare
    [Finite V(G)] [Fintype ι] (hG : G.Connected)
    (hcard : Fintype.card ι = V(G).ncard - 1)
    {r : α} (hstar : ∀ k : ι, IsSpanningStarAt (colorClass G c k) G r) :
    (V(G).ncard - 1).factorial *
        Nat.card {D : Set (Graph α β) // IsRainbowSpanningStarDecomp G c D} =
      Nat.card (LatinSquare (Fin (V(G).ncard - 1))) := by
  rw [Nat.card_congr (rainbowStarDecompEquivLatinRowSet hG hcard hstar)]
  simpa only [Fintype.card_fin] using
    LatinSquare.factorial_mul_card_latinRowSet_eq_card_latinSquare (Fin (V(G).ncard - 1))

/-- When all monochromatic spanning stars share center `r`, the number of collections of `n - 1`
edge-disjoint rainbow spanning stars equals `L_{n-1} / (n - 1)!`, where `n = V(G).ncard`. -/
theorem card_rainbowStarDecomp_eq_div_factorial
    [Finite V(G)] [Fintype ι] (hG : G.Connected)
    (hcard : Fintype.card ι = V(G).ncard - 1)
    {r : α} (hstar : ∀ k : ι, IsSpanningStarAt (colorClass G c k) G r) :
    Nat.card {D : Set (Graph α β) // IsRainbowSpanningStarDecomp G c D} =
      Nat.card (LatinSquare (Fin (V(G).ncard - 1))) / (V(G).ncard - 1).factorial := by
  rw [Nat.card_congr (rainbowStarDecompEquivLatinRowSet hG hcard hstar)]
  simpa only [Fintype.card_fin] using
    LatinSquare.card_latinRowSet_eq_card_latinSquare_div_factorial (Fin (V(G).ncard - 1))

/-- When all monochromatic spanning stars share center `r`, the number of rainbow spanning star
decompositions equals `LatinSquare.shaoWeiSum (V(G).ncard - 1)`. -/
theorem card_rainbowStarDecomp_eq_shaoWeiSum
    [Finite V(G)] [Fintype ι] (hG : G.Connected)
    (hcard : Fintype.card ι = V(G).ncard - 1)
    {r : α} (hstar : ∀ k : ι, IsSpanningStarAt (colorClass G c k) G r) :
    (Nat.card {D : Set (Graph α β) // IsRainbowSpanningStarDecomp G c D} : ℤ) =
      LatinSquare.shaoWeiSum (V(G).ncard - 1) := by
  rw [Nat.card_congr (rainbowStarDecompEquivLatinRowSet hG hcard hstar)]
  exact LatinSquare.card_latinRowSet_eq_shaoWeiSum (V(G).ncard - 1)

/-- Explicit Shao–Wei `{0, 1}`-matrix sum formula (Equation (2)) for the number of rainbow
spanning star decompositions under a common star center `r`. -/
theorem card_rainbowStarDecomp_eq_sum_isZeroOne
    [Finite V(G)] [Fintype ι] (hG : G.Connected)
    (hcard : Fintype.card ι = V(G).ncard - 1)
    {r : α} (hstar : ∀ k : ι, IsSpanningStarAt (colorClass G c k) G r) :
    (Nat.card {D : Set (Graph α β) // IsRainbowSpanningStarDecomp G c D} : ℤ) =
      ∑ A : {A : Matrix (Fin (V(G).ncard - 1)) (Fin (V(G).ncard - 1)) ℕ // A.IsZeroOne},
        (-1 : ℤ) ^ A.1.zeroCount * ((A.1.permanent).choose (V(G).ncard - 1) : ℤ) := by
  rw [card_rainbowStarDecomp_eq_shaoWeiSum hG hcard hstar]
  exact LatinSquare.shaoWeiSum_eq_sum_isZeroOne (V(G).ncard - 1)

end SameCenterStars

/-! ### 2. Concrete Same-Center Star Family and Small-Order Table (`1 ≤ n ≤ 5`) -/

section ConcreteWitnesses

/-- The canonical multigraph on `Fin n` (for `n ≥ 1`) consisting of `n - 1` monochromatic
spanning stars all centered at `0`. Each edge `(k, j) : Fin (n - 1) × Fin (n - 1)` has color `k`
and links `0` with `⟨j.1 + 1, _⟩`. -/
def sameCenterStarGraph (n : ℕ) [NeZero n] : Graph (Fin n) (Fin (n - 1) × Fin (n - 1)) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y :=
    (x = 0 ∧ y.1 = e.2.1 + 1) ∨ (x.1 = e.2.1 + 1 ∧ y = 0)
  isLink_symm _ _ := ⟨fun _ _ h ↦ by tauto⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w (⟨rfl, hy⟩ | ⟨hx, rfl⟩) (⟨rfl, hw⟩ | ⟨hv, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr (Fin.ext (hx.trans hw.symm))
    · exact Or.inl (Fin.ext (hx.trans hv.symm))
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨0, ⟨e.2.1 + 1, by have := e.2.isLt; have := NeZero.pos n; omega⟩,
      Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Definitional unfolding of `sameCenterStarGraph` vertex set. -/
@[simp, grind =] theorem sameCenterStarGraph_vertexSet (n : ℕ) [NeZero n] :
    V(sameCenterStarGraph n) = Set.univ := by
  rw [sameCenterStarGraph]

/-- Definitional unfolding of `sameCenterStarGraph` edge set. -/
@[simp, grind =] theorem sameCenterStarGraph_edgeSet (n : ℕ) [NeZero n] :
    E(sameCenterStarGraph n) = Set.univ := by
  rw [sameCenterStarGraph]

/-- Link characterization in `sameCenterStarGraph n`. -/
@[simp, grind =] theorem sameCenterStarGraph_isLink (n : ℕ) [NeZero n]
    (e : Fin (n - 1) × Fin (n - 1)) (x y : Fin n) :
    (sameCenterStarGraph n).IsLink e x y ↔
      (x = 0 ∧ y.1 = e.2.1 + 1) ∨ (x.1 = e.2.1 + 1 ∧ y = 0) := by
  rw [sameCenterStarGraph]

/-- `sameCenterStarGraph n` is connected for all `n ≥ 1`. -/
theorem connected_sameCenterStarGraph (n : ℕ) [NeZero n] : (sameCenterStarGraph n).Connected := by
  rw [connected_iff_forall_reachable]
  have hreach0 : ∀ v : Fin n, (sameCenterStarGraph n).Reachable 0 v := fun v ↦ by
    by_cases hv : v = 0
    · subst hv; exact Reachable.refl (by simp)
    · have hvpos : 0 < v.1 := Nat.pos_of_ne_zero (fun h ↦ hv (Fin.ext h))
      let j : Fin (n - 1) := ⟨v.1 - 1, by have := v.isLt; omega⟩
      have hlink : (sameCenterStarGraph n).IsLink (j, j) 0 v :=
        (sameCenterStarGraph_isLink n (j, j) 0 v).mpr (Or.inl ⟨rfl, by simp [j]; omega⟩)
      exact hlink.reachable
  exact ⟨⟨0, by simp⟩, fun x y _ _ ↦ (hreach0 x).symm.trans (hreach0 y)⟩

/-- Every color class of `(sameCenterStarGraph n, Prod.fst)` is a spanning star centered at `0`. -/
theorem isSpanningStarAt_colorClass_sameCenterStarGraph (n : ℕ) [NeZero n] (k : Fin (n - 1)) :
    IsSpanningStarAt (colorClass (sameCenterStarGraph n) Prod.fst k) (sameCenterStarGraph n) 0 := by
  rw [colorClass_def]
  refine isSpanningStarAt_restrict (by simp) (fun e he ↦ ?_) (fun v _ hvr ↦ ?_)
  · let y : Fin n := ⟨e.2.1 + 1, by have := e.2.isLt; have := NeZero.pos n; omega⟩
    have hy0 : y ≠ 0 := Fin.ext_iff.not.mpr (by simp [y])
    exact ⟨y, hy0, (sameCenterStarGraph_isLink n e 0 y).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  · have hvpos : 0 < v.1 := Nat.pos_of_ne_zero (fun h ↦ hvr (Fin.ext h))
    let j : Fin (n - 1) := ⟨v.1 - 1, by have := v.isLt; omega⟩
    refine ⟨(k, j), ⟨rfl, (sameCenterStarGraph_isLink n (k, j) 0 v).mpr
      (Or.inl ⟨rfl, by simp [j]; omega⟩)⟩, fun e ⟨hek, he⟩ ↦ ?_⟩
    rcases (sameCenterStarGraph_isLink n e 0 v).mp he with ⟨_, hy⟩ | ⟨hx, _⟩
    · exact Prod.ext hek (Fin.ext (by simp only [j]; omega))
    · exact absurd hx (by simp)

/-- `StarsToStars` holds for `(sameCenterStarGraph n, Prod.fst)` for every `n ≥ 1`. -/
theorem starsToStars_sameCenterStarGraph (n : ℕ) [NeZero n] :
    StarsToStars (sameCenterStarGraph n) Prod.fst :=
  starsToStars_of_same_center (connected_sameCenterStarGraph n)
    (by rw [Fintype.card_fin, sameCenterStarGraph_vertexSet, Set.ncard_univ, Nat.card_fin])
    0 (isSpanningStarAt_colorClass_sameCenterStarGraph n)

/-- The number of rainbow spanning star decompositions of `(sameCenterStarGraph n, Prod.fst)`
equals `LatinSquare.shaoWeiSum (n - 1)`. -/
theorem card_rainbowStarDecomp_sameCenterStarGraph_eq_shaoWeiSum (n : ℕ) [NeZero n] :
    (Nat.card {D : Set (Graph (Fin n) (Fin (n - 1) × Fin (n - 1))) //
        IsRainbowSpanningStarDecomp (sameCenterStarGraph n) Prod.fst D} : ℤ) =
      LatinSquare.shaoWeiSum (n - 1) := by
  have hcard : Fintype.card (Fin (n - 1)) = V(sameCenterStarGraph n).ncard - 1 := by
    rw [Fintype.card_fin, sameCenterStarGraph_vertexSet, Set.ncard_univ, Nat.card_fin]
  simpa only [sameCenterStarGraph_vertexSet, Set.ncard_univ, Nat.card_fin] using
    card_rainbowStarDecomp_eq_shaoWeiSum (connected_sameCenterStarGraph n) hcard
      (isSpanningStarAt_colorClass_sameCenterStarGraph n)

/-- Table entry `Ω(1) = 1`: `(sameCenterStarGraph 1, Prod.fst)` has `1` rainbow star
decomposition. -/
theorem card_rainbowStarDecomp_sameCenterStarGraph_one :
    Nat.card {D : Set (Graph (Fin 1) (Fin 0 × Fin 0)) //
        IsRainbowSpanningStarDecomp (sameCenterStarGraph 1) Prod.fst D} = 1 := by
  have h := card_rainbowStarDecomp_sameCenterStarGraph_eq_shaoWeiSum 1
  exact Int.ofNat.inj (h.trans LatinSquare.shaoWeiSum_zero)

/-- Table entry `Ω(2) = 1`: `(sameCenterStarGraph 2, Prod.fst)` has `1` rainbow star
decomposition. -/
theorem card_rainbowStarDecomp_sameCenterStarGraph_two :
    Nat.card {D : Set (Graph (Fin 2) (Fin 1 × Fin 1)) //
        IsRainbowSpanningStarDecomp (sameCenterStarGraph 2) Prod.fst D} = 1 := by
  have h := card_rainbowStarDecomp_sameCenterStarGraph_eq_shaoWeiSum 2
  exact Int.ofNat.inj (h.trans LatinSquare.shaoWeiSum_one)

/-- Table entry `Ω(3) = 1`: `(sameCenterStarGraph 3, Prod.fst)` has `1` rainbow star
decomposition. -/
theorem card_rainbowStarDecomp_sameCenterStarGraph_three :
    Nat.card {D : Set (Graph (Fin 3) (Fin 2 × Fin 2)) //
        IsRainbowSpanningStarDecomp (sameCenterStarGraph 3) Prod.fst D} = 1 := by
  have h := card_rainbowStarDecomp_sameCenterStarGraph_eq_shaoWeiSum 3
  exact Int.ofNat.inj (h.trans LatinSquare.shaoWeiSum_two)

/-- Table entry `Ω(4) = 2`: `(sameCenterStarGraph 4, Prod.fst)` has `2` rainbow star
decompositions. -/
theorem card_rainbowStarDecomp_sameCenterStarGraph_four :
    Nat.card {D : Set (Graph (Fin 4) (Fin 3 × Fin 3)) //
        IsRainbowSpanningStarDecomp (sameCenterStarGraph 4) Prod.fst D} = 2 := by
  have h := card_rainbowStarDecomp_sameCenterStarGraph_eq_shaoWeiSum 4
  exact Int.ofNat.inj (h.trans LatinSquare.shaoWeiSum_three)

/-- Table entry `Ω(5) = 24`: `(sameCenterStarGraph 5, Prod.fst)` has `24` rainbow star
decompositions. -/
theorem card_rainbowStarDecomp_sameCenterStarGraph_five :
    Nat.card {D : Set (Graph (Fin 5) (Fin 4 × Fin 4)) //
        IsRainbowSpanningStarDecomp (sameCenterStarGraph 5) Prod.fst D} = 24 := by
  have h := card_rainbowStarDecomp_sameCenterStarGraph_eq_shaoWeiSum 5
  exact Int.ofNat.inj (h.trans LatinSquare.shaoWeiSum_four)

end ConcreteWitnesses

end Papers.arxiv_2310_19242
