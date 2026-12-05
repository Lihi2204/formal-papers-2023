module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fabian, Patrick Morris, Tibor Szabó,
   "Slow graph bootstrap percolation II: Accelerating properties", arXiv:2311.18786,
   https://arxiv.org/abs/2311.18786. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# The Diamond-Chain Graph and Bipartite Host Locking

This module formalizes the `18`-vertex diamond-chain graph `SimpleGraph.diamondChainGraph` (`H'`)
and its bipartite-host locking property from Section `sec:counterexample` of `arXiv:2311.18786`:

1. **Diamond chain and host graph**: `SimpleGraph.diamondChainGraph` joins four `4`-vertex
   diamonds (`{1..4}`, `{5..8}`, `{10..13}`, `{14..17}`) into a cycle through two degree-`2`
   vertices `0` and `9`; `SimpleGraph.diamondHostGraph G` embeds `G` on `Sum.inl` and `H'` on
   `Sum.inr` with all cross-edges joining `Sum.inl` to `{Sum.inr 0, Sum.inr 9}`.
2. **Host locking under single-edge deletion**:
   `SimpleGraph.diamondChainGraph_deleteEdge_embedding_eq` shows that for any bipartite graph `G`
   and any edge `s(a, b)` of `H'`, every copy of `H' - s(a, b)` inside `diamondHostGraph G` maps
   `V(H')` onto `Set.range Sum.inr` and maps `{0, 9}` onto `{.inr 0, .inr 9}`.
3. **Self-stability**: `SimpleGraph.diamondChainGraph_isBootstrapStable` establishes that `H'` is
   `H'`-bootstrap stable (`obs:H'-self-stable `).

## Main declarations

- `SimpleGraph.diamondChainGraph`, `SimpleGraph.diamondChainGraph_def`,
  `SimpleGraph.diamondChainGraph_adj`, `SimpleGraph.instDecidableRelDiamondChainGraphAdj`,
  `SimpleGraph.diamondChainGraph_degree_eq`
- `SimpleGraph.diamondHostGraph`, `SimpleGraph.diamondHostGraph_def`,
  `SimpleGraph.diamondHostGraph_adj`
- `SimpleGraph.diamondChainGraph_deleteEdge_embedding_eq`
- `SimpleGraph.diamondChainGraph_isBootstrapStable`

## Source correspondence

Corresponds to `Paper_II.tex` Section `sec:counterexample`:
Observation `obs:H'-self-stable ` and Claim `clm:counter_embedding`.

## Formalization Notes

None.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Definitions of `diamondChainGraph` and `diamondHostGraph` -/

section Defs

/-- The `18`-vertex diamond-chain graph `H'` on `Fin 18` consisting of the `18`-cycle together with
the eight diamond chords `{1, 3}, {2, 4}, {5, 7}, {6, 8}, {10, 12}, {11, 13}, {14, 16},
{15, 17}`. -/
def diamondChainGraph : SimpleGraph (Fin 18) where
  Adj u v := (u.1 + 1) % 18 = v.1 ∨ (v.1 + 1) % 18 = u.1 ∨
    s(u, v) ∈ ({s(1, 3), s(2, 4), s(5, 7), s(6, 8), s(10, 12), s(11, 13), s(14, 16), s(15, 17)} :
      Finset (Sym2 (Fin 18)))
  symm := ⟨fun u v h ↦ by
    rcases h with h1 | h2 | h3
    exacts [.inr (.inl h1), .inl h2, .inr (.inr (by rwa [Sym2.eq_swap (a := v)]))]⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

/-- Definitional expansion of `SimpleGraph.diamondChainGraph`. -/
lemma diamondChainGraph_def :
    diamondChainGraph =
      { Adj := fun u v ↦ (u.1 + 1) % 18 = v.1 ∨ (v.1 + 1) % 18 = u.1 ∨
            s(u, v) ∈ ({s(1, 3), s(2, 4), s(5, 7), s(6, 8), s(10, 12), s(11, 13),
              s(14, 16), s(15, 17)} : Finset (Sym2 (Fin 18)))
        symm := diamondChainGraph.symm
        loopless := diamondChainGraph.loopless } := rfl

/-- Adjacency characterization of `SimpleGraph.diamondChainGraph`. -/
@[simp, grind =] theorem diamondChainGraph_adj {u v : Fin 18} :
    diamondChainGraph.Adj u v ↔
      (u.1 + 1) % 18 = v.1 ∨ (v.1 + 1) % 18 = u.1 ∨
        s(u, v) ∈ ({s(1, 3), s(2, 4), s(5, 7), s(6, 8), s(10, 12), s(11, 13),
          s(14, 16), s(15, 17)} : Finset (Sym2 (Fin 18))) := Iff.rfl

/-- Decidability of adjacency for `SimpleGraph.diamondChainGraph`. -/
instance instDecidableRelDiamondChainGraphAdj : DecidableRel diamondChainGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.1 + 1) % 18 = v.1 ∨ (v.1 + 1) % 18 = u.1 ∨
    s(u, v) ∈ ({s(1, 3), s(2, 4), s(5, 7), s(6, 8), s(10, 12), s(11, 13),
      s(14, 16), s(15, 17)} : Finset (Sym2 (Fin 18)))))

/-- The host graph on `V ⊕ Fin 18` combining an induced copy of `G` on `Sum.inl`, an induced copy
of `SimpleGraph.diamondChainGraph` on `Sum.inr`, and all cross-edges between `Sum.inl` and
`{Sum.inr 0, Sum.inr 9}`. -/
def diamondHostGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ Fin 18) where
  Adj u v := match u, v with
    | .inl x, .inl y => G.Adj x y
    | .inl _, .inr s => s = 0 ∨ s = 9
    | .inr s, .inl _ => s = 0 ∨ s = 9
    | .inr s₁, .inr s₂ => diamondChainGraph.Adj s₁ s₂
  symm := ⟨fun u v h ↦ by
    rcases u with x | s₁ <;> rcases v with y | s₂
    all_goals first | exact h | exact h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases u with x | s
    exacts [G.loopless.irrefl x h, diamondChainGraph.loopless.irrefl s h]⟩

/-- Definitional expansion of `SimpleGraph.diamondHostGraph`. -/
lemma diamondHostGraph_def {V : Type*} (G : SimpleGraph V) :
    diamondHostGraph G =
      { Adj := fun u v ↦ match u, v with
          | .inl x, .inl y => G.Adj x y
          | .inl _, .inr s => s = 0 ∨ s = 9
          | .inr s, .inl _ => s = 0 ∨ s = 9
          | .inr s₁, .inr s₂ => diamondChainGraph.Adj s₁ s₂
        symm := (diamondHostGraph G).symm
        loopless := (diamondHostGraph G).loopless } := rfl

/-- Adjacency characterization of `SimpleGraph.diamondHostGraph`. -/
@[simp, grind =] theorem diamondHostGraph_adj {V : Type*} {G : SimpleGraph V}
    {u v : V ⊕ Fin 18} :
    (diamondHostGraph G).Adj u v ↔
      match u, v with
      | .inl x, .inl y => G.Adj x y
      | .inl _, .inr s => s = 0 ∨ s = 9
      | .inr s, .inl _ => s = 0 ∨ s = 9
      | .inr s₁, .inr s₂ => diamondChainGraph.Adj s₁ s₂ := Iff.rfl

end Defs

/-! ### 2. Diamond Classification and Finite `Fin 18` Structure -/

section DiamondAnalysis

private def IsGraphDiamond {U : Type*} (G : SimpleGraph U) (d₀ d₁ d₂ d₃ : U) : Prop :=
  G.Adj d₀ d₂ ∧ G.Adj d₀ d₃ ∧ G.Adj d₁ d₂ ∧ G.Adj d₁ d₃ ∧ G.Adj d₂ d₃ ∧ d₀ ≠ d₁

private lemma isGraphDiamond_inj {U : Type*} {G : SimpleGraph U} {d₀ d₁ d₂ d₃ : U}
    (hd : IsGraphDiamond G d₀ d₁ d₂ d₃) :
    d₀ ≠ d₁ ∧ d₀ ≠ d₂ ∧ d₀ ≠ d₃ ∧ d₁ ≠ d₂ ∧ d₁ ≠ d₃ ∧ d₂ ≠ d₃ :=
  ⟨hd.2.2.2.2.2, hd.1.ne, hd.2.1.ne, hd.2.2.1.ne, hd.2.2.2.1.ne, hd.2.2.2.2.1.ne⟩

private lemma map_diamond {U₁ U₂ : Type*} {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}
    (φ : G₁.Copy G₂) {d₀ d₁ d₂ d₃ : U₁} (hd : IsGraphDiamond G₁ d₀ d₁ d₂ d₃) :
    IsGraphDiamond G₂ (φ d₀) (φ d₁) (φ d₂) (φ d₃) :=
  ⟨φ.toHom.map_adj hd.1, φ.toHom.map_adj hd.2.1, φ.toHom.map_adj hd.2.2.1,
    φ.toHom.map_adj hd.2.2.2.1, φ.toHom.map_adj hd.2.2.2.2.1, φ.injective.ne hd.2.2.2.2.2⟩

private def stdDiamondSet : Fin 4 → Finset (Fin 18)
  | 0 => {1, 2, 3, 4}
  | 1 => {5, 6, 7, 8}
  | 2 => {10, 11, 12, 13}
  | 3 => {14, 15, 16, 17}

private def stdDiamondDeg2 : Fin 4 → Finset (Fin 18)
  | 0 => {1, 4}
  | 1 => {5, 8}
  | 2 => {10, 13}
  | 3 => {14, 17}

private def stdDiamondDeg3 : Fin 4 → Finset (Fin 18)
  | 0 => {2, 3}
  | 1 => {6, 7}
  | 2 => {11, 12}
  | 3 => {15, 16}

private def stdDiamondTuple : Fin 4 → Fin 18 × Fin 18 × Fin 18 × Fin 18
  | 0 => (1, 4, 2, 3)
  | 1 => (5, 8, 6, 7)
  | 2 => (10, 13, 11, 12)
  | 3 => (14, 17, 15, 16)

private def dcNbrs (i : Fin 18) : Finset (Fin 18) := match i.1 with
  | 0 => {1, 17} | 1 => {0, 2, 3} | 2 => {1, 3, 4} | 3 => {1, 2, 4} | 4 => {2, 3, 5}
  | 5 => {4, 6, 7} | 6 => {5, 7, 8} | 7 => {5, 6, 8} | 8 => {6, 7, 9} | 9 => {8, 10}
  | 10 => {9, 11, 12} | 11 => {10, 12, 13} | 12 => {10, 11, 13} | 13 => {11, 12, 14}
  | 14 => {13, 15, 16} | 15 => {14, 16, 17} | 16 => {14, 15, 17} | _ => {15, 16, 0}

private lemma mem_dcNbrs_iff : ∀ u v : Fin 18, v ∈ dcNbrs u ↔ diamondChainGraph.Adj u v := by
  decide

/-- The degree of any vertex `x` in `SimpleGraph.diamondChainGraph` equals `2` for `x ∈ {0, 9}`
and `3` otherwise. -/
theorem diamondChainGraph_degree_eq (x : Fin 18) :
    diamondChainGraph.degree x = if x = 0 ∨ x = 9 then 2 else 3 := by
  have h : ∀ u : Fin 18, (dcNbrs u).card = if u = 0 ∨ u = 9 then 2 else 3 := by decide
  rw [← card_neighborFinset_eq_degree, ← h x]
  congr 1; ext v; rw [mem_neighborFinset, mem_dcNbrs_iff]

private lemma diamondChainGraph_triangle_dcNbrs :
    ∀ x : Fin 18, ∀ y ∈ dcNbrs x, ∀ z ∈ dcNbrs x, diamondChainGraph.Adj y z →
      ∃ k : Fin 4, x ∈ stdDiamondSet k ∧ y ∈ stdDiamondSet k ∧ z ∈ stdDiamondSet k := by
  decide

private lemma diamondChainGraph_triangle_block {x y z : Fin 18}
    (hxy : diamondChainGraph.Adj x y) (hxz : diamondChainGraph.Adj x z)
    (hyz : diamondChainGraph.Adj y z) :
    ∃ k : Fin 4, x ∈ stdDiamondSet k ∧ y ∈ stdDiamondSet k ∧ z ∈ stdDiamondSet k :=
  diamondChainGraph_triangle_dcNbrs x y ((mem_dcNbrs_iff x y).mpr hxy)
    z ((mem_dcNbrs_iff x z).mpr hxz) hyz

private lemma stdDiamondSet_disjoint {k₁ k₂ : Fin 4} {u : Fin 18}
    (h1 : u ∈ stdDiamondSet k₁) (h2 : u ∈ stdDiamondSet k₂) : k₁ = k₂ := by
  revert k₁ k₂ u h1 h2; decide

private lemma diamondChainGraph_diamond_in_block :
    ∀ (k : Fin 4), ∀ d₀ ∈ stdDiamondSet k, ∀ d₁ ∈ stdDiamondSet k,
      ∀ d₂ ∈ stdDiamondSet k, ∀ d₃ ∈ stdDiamondSet k,
        d₀ ≠ d₁ → diamondChainGraph.Adj d₀ d₂ → diamondChainGraph.Adj d₀ d₃ →
        diamondChainGraph.Adj d₁ d₂ → diamondChainGraph.Adj d₁ d₃ →
        diamondChainGraph.Adj d₂ d₃ →
        ({d₀, d₁} : Finset (Fin 18)) = stdDiamondDeg2 k ∧
          ({d₂, d₃} : Finset (Fin 18)) = stdDiamondDeg3 k := by
  decide

private lemma diamondChainGraph_diamond_classify {d₀ d₁ d₂ d₃ : Fin 18}
    (hd : IsGraphDiamond diamondChainGraph d₀ d₁ d₂ d₃) :
    ∃ k : Fin 4, ({d₀, d₁} : Finset (Fin 18)) = stdDiamondDeg2 k ∧
      ({d₂, d₃} : Finset (Fin 18)) = stdDiamondDeg3 k := by
  obtain ⟨k₁, h0, h2, h3⟩ := diamondChainGraph_triangle_block hd.1 hd.2.1 hd.2.2.2.2.1
  obtain ⟨k₂, h1, h2', _⟩ := diamondChainGraph_triangle_block hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1
  have hk := stdDiamondSet_disjoint h2 h2'; subst hk
  exact ⟨k₁, diamondChainGraph_diamond_in_block k₁ d₀ h0 d₁ h1 d₂ h2 d₃ h3
    hd.2.2.2.2.2 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1⟩

private lemma fin2_not_all_ne {a b c : Fin 2} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : False := by
  revert a b c h1 h2 h3; decide

private lemma not_bipartite_triangle {V : Type*} {G : SimpleGraph V} (hbip : G.IsBipartite)
    {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) : False := by
  obtain ⟨c⟩ := hbip
  exact fin2_not_all_ne (c.valid hxy) (c.valid hxz) (c.valid hyz)

private lemma diamondChainGraph_zero_nine_not_adj : ¬ diamondChainGraph.Adj 0 9 := by decide

private lemma diamondHostGraph_diamond_classify {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) {u₀ u₁ u₂ u₃ : V ⊕ Fin 18}
    (hd : IsGraphDiamond (diamondHostGraph G) u₀ u₁ u₂ u₃) :
    (∃ (k : Fin 4) (d₀ d₁ d₂ d₃ : Fin 18),
      u₀ = .inr d₀ ∧ u₁ = .inr d₁ ∧ u₂ = .inr d₂ ∧ u₃ = .inr d₃ ∧
      ({d₀, d₁} : Finset (Fin 18)) = stdDiamondDeg2 k ∧
      ({d₂, d₃} : Finset (Fin 18)) = stdDiamondDeg3 k) ∨
    (∃ (s : Fin 18) (x₀ x₁ x₂ : V),
      (s = 0 ∨ s = 9) ∧ u₀ = .inl x₀ ∧ u₁ = .inl x₁ ∧ u₂ = .inr s ∧ u₃ = .inl x₂) ∨
    (∃ (s : Fin 18) (x₀ x₁ x₂ : V),
      (s = 0 ∨ s = 9) ∧ u₀ = .inl x₀ ∧ u₁ = .inl x₁ ∧ u₂ = .inl x₂ ∧ u₃ = .inr s) ∨
    (∃ (s₀ s₁ : Fin 18) (x₂ x₃ : V),
      ({s₀, s₁} : Finset (Fin 18)) = {0, 9} ∧
      u₀ = .inr s₀ ∧ u₁ = .inr s₁ ∧ u₂ = .inl x₂ ∧ u₃ = .inl x₃) := by
  have h09 := diamondChainGraph_zero_nine_not_adj
  obtain ⟨hne01, _, _, _, _, _⟩ := isGraphDiamond_inj hd
  rcases u₂ with v₂ | s₂ <;> rcases u₃ with v₃ | s₃
  · rcases u₀ with v₀ | s₀
    · exact False.elim (not_bipartite_triangle hbip hd.1 hd.2.1 hd.2.2.2.2.1)
    · rcases u₁ with v₁ | s₁
      · exact False.elim (not_bipartite_triangle hbip hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1)
      · have hs₀ : s₀ = 0 ∨ s₀ = 9 := hd.1
        have hs₁ : s₁ = 0 ∨ s₁ = 9 := hd.2.2.1
        have hsne : s₀ ≠ s₁ := fun h ↦ hne01 (congrArg Sum.inr h)
        refine .inr (.inr (.inr ⟨s₀, s₁, v₂, v₃, ?_, rfl, rfl, rfl, rfl⟩))
        rcases hs₀ with rfl | rfl <;> rcases hs₁ with rfl | rfl
        exacts [absurd rfl hsne, rfl, Finset.pair_comm 9 0, absurd rfl hsne]
  · have hs₃ : s₃ = 0 ∨ s₃ = 9 := hd.2.2.2.2.1
    rcases u₀ with v₀ | s₀
    · rcases u₁ with v₁ | s₁
      · exact .inr (.inr (.inl ⟨s₃, v₀, v₁, v₂, hs₃, rfl, rfl, rfl, rfl⟩))
      · exfalso
        have hs₁ : s₁ = 0 ∨ s₁ = 9 := hd.2.2.1
        have hadj13 : diamondChainGraph.Adj s₁ s₃ := hd.2.2.2.1
        rcases hs₁ with rfl | rfl <;> rcases hs₃ with rfl | rfl
        exacts [diamondChainGraph.loopless.irrefl 0 hadj13, h09 hadj13,
          h09 hadj13.symm, diamondChainGraph.loopless.irrefl 9 hadj13]
    · exfalso
      have hs₀ : s₀ = 0 ∨ s₀ = 9 := hd.1
      have hadj03 : diamondChainGraph.Adj s₀ s₃ := hd.2.1
      rcases hs₀ with rfl | rfl <;> rcases hs₃ with rfl | rfl
      exacts [diamondChainGraph.loopless.irrefl 0 hadj03, h09 hadj03,
        h09 hadj03.symm, diamondChainGraph.loopless.irrefl 9 hadj03]
  · have hs₂ : s₂ = 0 ∨ s₂ = 9 := hd.2.2.2.2.1
    rcases u₀ with v₀ | s₀
    · rcases u₁ with v₁ | s₁
      · exact .inr (.inl ⟨s₂, v₀, v₁, v₃, hs₂, rfl, rfl, rfl, rfl⟩)
      · exfalso
        have hs₁ : s₁ = 0 ∨ s₁ = 9 := hd.2.2.2.1
        have hadj12 : diamondChainGraph.Adj s₁ s₂ := hd.2.2.1
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
        exacts [diamondChainGraph.loopless.irrefl 0 hadj12, h09 hadj12,
          h09 hadj12.symm, diamondChainGraph.loopless.irrefl 9 hadj12]
    · exfalso
      have hs₀ : s₀ = 0 ∨ s₀ = 9 := hd.2.1
      have hadj02 : diamondChainGraph.Adj s₀ s₂ := hd.1
      rcases hs₀ with rfl | rfl <;> rcases hs₂ with rfl | rfl
      exacts [diamondChainGraph.loopless.irrefl 0 hadj02, h09 hadj02,
        h09 hadj02.symm, diamondChainGraph.loopless.irrefl 9 hadj02]
  · rcases u₀ with v₀ | s₀
    · exfalso
      have hs₂ : s₂ = 0 ∨ s₂ = 9 := hd.1
      have hs₃ : s₃ = 0 ∨ s₃ = 9 := hd.2.1
      have hadj23 : diamondChainGraph.Adj s₂ s₃ := hd.2.2.2.2.1
      rcases hs₂ with rfl | rfl <;> rcases hs₃ with rfl | rfl
      exacts [diamondChainGraph.loopless.irrefl 0 hadj23, h09 hadj23,
        h09 hadj23.symm, diamondChainGraph.loopless.irrefl 9 hadj23]
    · rcases u₁ with v₁ | s₁
      · exfalso
        have hs₂ : s₂ = 0 ∨ s₂ = 9 := hd.2.2.1
        have hs₃ : s₃ = 0 ∨ s₃ = 9 := hd.2.2.2.1
        have hadj23 : diamondChainGraph.Adj s₂ s₃ := hd.2.2.2.2.1
        rcases hs₂ with rfl | rfl <;> rcases hs₃ with rfl | rfl
        exacts [diamondChainGraph.loopless.irrefl 0 hadj23, h09 hadj23,
          h09 hadj23.symm, diamondChainGraph.loopless.irrefl 9 hadj23]
      · have hd' : IsGraphDiamond diamondChainGraph s₀ s₁ s₂ s₃ :=
          ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, fun h ↦ hne01 (congrArg Sum.inr h)⟩
        obtain ⟨k, h01, h23⟩ := diamondChainGraph_diamond_classify hd'
        exact .inl ⟨k, s₀, s₁, s₂, s₃, rfl, rfl, rfl, rfl, h01, h23⟩

private lemma stdDiamondSet_not_zero_nine :
    ∀ (k : Fin 4), (0 : Fin 18) ∉ stdDiamondSet k ∧ (9 : Fin 18) ∉ stdDiamondSet k := by
  decide

private lemma stdDiamondDeg_sub :
    ∀ (k : Fin 4), stdDiamondDeg2 k ⊆ stdDiamondSet k ∧ stdDiamondDeg3 k ⊆ stdDiamondSet k := by
  decide

private lemma stdDiamondSet_eq_union :
    ∀ (k : Fin 4), stdDiamondSet k = stdDiamondDeg2 k ∪ stdDiamondDeg3 k := by
  decide

private lemma stdDiamondDeg2_card : ∀ (k : Fin 4), (stdDiamondDeg2 k).card = 2 := by decide

private lemma stdDiamondTuple_spec : ∀ (k : Fin 4),
    let d := stdDiamondTuple k
    diamondChainGraph.Adj d.1 d.2.2.1 ∧ diamondChainGraph.Adj d.1 d.2.2.2 ∧
      diamondChainGraph.Adj d.2.1 d.2.2.1 ∧ diamondChainGraph.Adj d.2.1 d.2.2.2 ∧
      diamondChainGraph.Adj d.2.2.1 d.2.2.2 ∧ d.1 ≠ d.2.1 ∧
      d.1 ∈ stdDiamondSet k ∧ d.2.1 ∈ stdDiamondSet k ∧
      d.2.2.1 ∈ stdDiamondSet k ∧ d.2.2.2 ∈ stdDiamondSet k := by
  decide

private lemma stdDiamondSet_eq_tuple_finset : ∀ (k : Fin 4),
    stdDiamondSet k =
      {(stdDiamondTuple k).1, (stdDiamondTuple k).2.1,
       (stdDiamondTuple k).2.2.1, (stdDiamondTuple k).2.2.2} := by
  decide

private lemma stdDiamondDeg2_pair_iff {k : Fin 4} {d₀ d₁ : Fin 18} :
    ({d₀, d₁} : Finset (Fin 18)) = stdDiamondDeg2 k ↔
      (k = 0 ∧ (d₀ = 1 ∧ d₁ = 4 ∨ d₀ = 4 ∧ d₁ = 1)) ∨
      (k = 1 ∧ (d₀ = 5 ∧ d₁ = 8 ∨ d₀ = 8 ∧ d₁ = 5)) ∨
      (k = 2 ∧ (d₀ = 10 ∧ d₁ = 13 ∨ d₀ = 13 ∧ d₁ = 10)) ∨
      (k = 3 ∧ (d₀ = 14 ∧ d₁ = 17 ∨ d₀ = 17 ∧ d₁ = 14)) := by
  constructor
  · intro h
    have h0 : d₀ ∈ stdDiamondDeg2 k := h ▸ Finset.mem_insert_self d₀ _
    have h1 : d₁ ∈ stdDiamondDeg2 k := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d₁)
    have hne : d₀ ≠ d₁ := fun heq ↦ by
      subst heq
      have hc : ({d₀} : Finset (Fin 18)).card = (stdDiamondDeg2 k).card := by
        simpa using congrArg Finset.card h
      rw [Finset.card_singleton, stdDiamondDeg2_card k] at hc; cases hc
    revert k d₀ d₁ h0 h1 hne; decide
  · rintro (⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) <;>
      ext x <;> simp [stdDiamondDeg2] <;> tauto

private lemma diamondChainGraph_adj_zero_nine_deg2
    (s : Fin 18) (k : Fin 4) (d₀ d₁ : Fin 18)
    (hs : s = 0 ∨ s = 9) (hdeg2 : ({d₀, d₁} : Finset (Fin 18)) = stdDiamondDeg2 k)
    (hadj : diamondChainGraph.Adj s d₀) :
    (s = 0 ∧ k = 0 ∧ d₀ = 1 ∧ d₁ = 4) ∨
    (s = 0 ∧ k = 3 ∧ d₀ = 17 ∧ d₁ = 14) ∨
    (s = 9 ∧ k = 1 ∧ d₀ = 8 ∧ d₁ = 5) ∨
    (s = 9 ∧ k = 2 ∧ d₀ = 10 ∧ d₁ = 13) := by
  rw [stdDiamondDeg2_pair_iff] at hdeg2
  rcases hs with rfl | rfl <;>
    rcases hdeg2 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  all_goals first
    | exact absurd hadj (by decide)
    | exact .inl ⟨rfl, rfl, rfl, rfl⟩
    | exact .inr (.inl ⟨rfl, rfl, rfl, rfl⟩)
    | exact .inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩))
    | exact .inr (.inr (.inr ⟨rfl, rfl, rfl, rfl⟩))

private lemma diamondChainGraph_adj_bridge_deg2
    (k₁ k₂ : Fin 4) (d₁ d₀' d₁' : Fin 18)
    (hd₁ : d₁ = 4 ∧ k₁ = 0 ∨ d₁ = 14 ∧ k₁ = 3 ∨ d₁ = 5 ∧ k₁ = 1 ∨ d₁ = 13 ∧ k₁ = 2)
    (hdeg2 : ({d₀', d₁'} : Finset (Fin 18)) = stdDiamondDeg2 k₂)
    (hadj : diamondChainGraph.Adj d₁ d₀') :
    (d₁ = 4 ∧ k₂ = 1 ∧ d₀' = 5 ∧ d₁' = 8) ∨
    (d₁ = 14 ∧ k₂ = 2 ∧ d₀' = 13 ∧ d₁' = 10) ∨
    (d₁ = 5 ∧ k₂ = 0 ∧ d₀' = 4 ∧ d₁' = 1) ∨
    (d₁ = 13 ∧ k₂ = 3 ∧ d₀' = 14 ∧ d₁' = 17) := by
  rw [stdDiamondDeg2_pair_iff] at hdeg2
  rcases hd₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hdeg2 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  all_goals first
    | exact absurd hadj (by decide)
    | exact .inl ⟨rfl, rfl, rfl, rfl⟩
    | exact .inr (.inl ⟨rfl, rfl, rfl, rfl⟩)
    | exact .inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩))
    | exact .inr (.inr (.inr ⟨rfl, rfl, rfl, rfl⟩))

private lemma diamondChainGraph_deg2_unique_external (d x : Fin 18) :
    ((d = 8 ∧ x ∉ stdDiamondSet 1) → diamondChainGraph.Adj d x → x = 9) ∧
    ((d = 10 ∧ x ∉ stdDiamondSet 2) → diamondChainGraph.Adj d x → x = 9) ∧
    ((d = 1 ∧ x ∉ stdDiamondSet 0) → diamondChainGraph.Adj d x → x = 0) ∧
    ((d = 17 ∧ x ∉ stdDiamondSet 3) → diamondChainGraph.Adj d x → x = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨rfl, hx⟩ hadj; have hm := (mem_dcNbrs_iff 8 x).mpr hadj; revert x hx hm; decide
  · rintro ⟨rfl, hx⟩ hadj; have hm := (mem_dcNbrs_iff 10 x).mpr hadj; revert x hx hm; decide
  · rintro ⟨rfl, hx⟩ hadj; have hm := (mem_dcNbrs_iff 1 x).mpr hadj; revert x hx hm; decide
  · rintro ⟨rfl, hx⟩ hadj; have hm := (mem_dcNbrs_iff 17 x).mpr hadj; revert x hx hm; decide

end DiamondAnalysis

/-! ### 3. Symmetries and `{0, 9}` Locking -/

section SymmetriesAndLocking

private def zeroWingSet : Finset (Fin 18) := {14, 15, 16, 17, 0, 1, 2, 3, 4}

private def dcSymEquiv : Fin 18 ≃ Fin 18 where
  toFun i := ⟨(i.1 + 9) % 18, Nat.mod_lt _ (by omega)⟩
  invFun i := ⟨(i.1 + 9) % 18, Nat.mod_lt _ (by omega)⟩
  left_inv i := Fin.ext (by dsimp only; omega)
  right_inv i := Fin.ext (by dsimp only; omega)

private lemma dcSymEquiv_adj_iff :
    ∀ u v : Fin 18, diamondChainGraph.Adj (dcSymEquiv u) (dcSymEquiv v) ↔
      diamondChainGraph.Adj u v := by
  decide

private lemma dcSymEquiv_zero_nine :
    dcSymEquiv 0 = 9 ∧ dcSymEquiv 9 = 0 := by decide

private lemma dcSymEquiv_notMem_zeroWingSet :
    ∀ a ∈ zeroWingSet, dcSymEquiv a ∉ zeroWingSet := by decide

private lemma diamondChainGraph_wing_or_sym {a b : Fin 18} (hab : diamondChainGraph.Adj a b) :
    ((∀ x ∈ zeroWingSet, ∀ y ∈ zeroWingSet, s(x, y) ≠ s(a, b)) ∧
      ((∀ x y : Fin 18, x.1 ≤ 9 → y.1 ≤ 9 → s(x, y) ≠ s(a, b)) ∨
       (∀ x y : Fin 18, (9 ≤ x.1 ∨ x = 0) → (9 ≤ y.1 ∨ y = 0) → s(x, y) ≠ s(a, b)))) ∨
    ((∀ x ∈ zeroWingSet, ∀ y ∈ zeroWingSet, s(x, y) ≠ s(dcSymEquiv a, dcSymEquiv b)) ∧
      ((∀ x y : Fin 18, x.1 ≤ 9 → y.1 ≤ 9 → s(x, y) ≠ s(dcSymEquiv a, dcSymEquiv b)) ∨
       (∀ x y : Fin 18, (9 ≤ x.1 ∨ x = 0) → (9 ≤ y.1 ∨ y = 0) →
          s(x, y) ≠ s(dcSymEquiv a, dcSymEquiv b)))) := by
  have hhalf_of_adj : ∀ {u v : Fin 18}, diamondChainGraph.Adj u v →
      (∀ x y : Fin 18, x.1 ≤ 9 → y.1 ≤ 9 → s(x, y) ≠ s(u, v)) ∨
      (∀ x y : Fin 18, (9 ≤ x.1 ∨ x = 0) → (9 ≤ y.1 ∨ y = 0) → s(x, y) ≠ s(u, v)) := by
    intro u v huv
    by_cases hu : 0 < u.1 ∧ u.1 < 9
    · right; intro x y hx hy heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · rcases hx with hx9 | rfl <;> omega
      · rcases hy with hy9 | rfl <;> omega
    · by_cases hv : 0 < v.1 ∧ v.1 < 9
      · right; intro x y hx hy heq
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · rcases hy with hy9 | rfl <;> omega
        · rcases hx with hx9 | rfl <;> omega
      · by_cases hu2 : 10 ≤ u.1
        · left; intro x y hx hy heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> omega
        · by_cases hv2 : 10 ≤ v.1
          · left; intro x y hx hy heq
            rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> omega
          · exfalso
            have hu09 : u = 0 ∨ u = 9 := by
              rcases (show u.1 = 0 ∨ u.1 = 9 by omega) with h | h
              exacts [.inl (Fin.ext h), .inr (Fin.ext h)]
            have hv09 : v = 0 ∨ v = 9 := by
              rcases (show v.1 = 0 ∨ v.1 = 9 by omega) with h | h
              exacts [.inl (Fin.ext h), .inr (Fin.ext h)]
            rcases hu09 with rfl | rfl <;> rcases hv09 with rfl | rfl <;>
              revert huv <;> decide
  by_cases haw : a ∉ zeroWingSet
  · left; refine ⟨fun x hx _ hy heq ↦ ?_, hhalf_of_adj hab⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩; exacts [haw hx, haw hy]
  · by_cases hbw : b ∉ zeroWingSet
    · left; refine ⟨fun _ hx _ hy heq ↦ ?_, hhalf_of_adj hab⟩
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩; exacts [hbw hy, hbw hx]
    · push Not at haw hbw
      right
      have has := dcSymEquiv_notMem_zeroWingSet a haw
      refine ⟨fun x hx _ hy heq ↦ ?_, hhalf_of_adj ((dcSymEquiv_adj_iff a b).mpr hab)⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩; exacts [has hx, has hy]

private def dcReflectEquiv : Fin 18 ≃ Fin 18 where
  toFun i := ⟨(18 - i.1) % 18, Nat.mod_lt _ (by omega)⟩
  invFun i := ⟨(18 - i.1) % 18, Nat.mod_lt _ (by omega)⟩
  left_inv i := Fin.ext (by dsimp only; omega)
  right_inv i := Fin.ext (by dsimp only; omega)

private lemma dcReflectEquiv_self (x : Fin 18) : dcReflectEquiv (dcReflectEquiv x) = x :=
  dcReflectEquiv.left_inv x

private lemma dcReflectEquiv_adj_all :
    ∀ u v : Fin 18, diamondChainGraph.Adj u v →
      diamondChainGraph.Adj (dcReflectEquiv u) (dcReflectEquiv v) := by
  decide

private lemma dcReflectEquiv_adj_iff (u v : Fin 18) :
    diamondChainGraph.Adj (dcReflectEquiv u) (dcReflectEquiv v) ↔
      diamondChainGraph.Adj u v :=
  ⟨fun huv ↦ by
    have h := dcReflectEquiv_adj_all _ _ huv
    rwa [dcReflectEquiv_self, dcReflectEquiv_self] at h,
   dcReflectEquiv_adj_all u v⟩

private lemma dcReflectEquiv_zero_nine :
    dcReflectEquiv 0 = 0 ∧ dcReflectEquiv 9 = 9 := by decide

private lemma dcReflectEquiv_mem_zeroWingSet :
    ∀ x ∈ zeroWingSet, dcReflectEquiv x ∈ zeroWingSet := by decide

private lemma dcReflectEquiv_half :
    ∀ x : Fin 18, x.1 ≤ 9 → 9 ≤ (dcReflectEquiv x).1 ∨ dcReflectEquiv x = 0 := by decide

private lemma dcReflectEquiv_wing_and_half {a b : Fin 18}
    (hwing : ∀ x ∈ zeroWingSet, ∀ y ∈ zeroWingSet, s(x, y) ≠ s(a, b))
    (hhalf : ∀ x y : Fin 18, (9 ≤ x.1 ∨ x = 0) → (9 ≤ y.1 ∨ y = 0) → s(x, y) ≠ s(a, b)) :
    (∀ x ∈ zeroWingSet, ∀ y ∈ zeroWingSet, s(x, y) ≠ s(dcReflectEquiv a, dcReflectEquiv b)) ∧
      (∀ x y : Fin 18, x.1 ≤ 9 → y.1 ≤ 9 → s(x, y) ≠ s(dcReflectEquiv a, dcReflectEquiv b)) := by
  refine ⟨fun x hx y hy heq ↦ ?_, fun x y hx hy heq ↦ ?_⟩
  · apply hwing (dcReflectEquiv x) (dcReflectEquiv_mem_zeroWingSet x hx)
      (dcReflectEquiv y) (dcReflectEquiv_mem_zeroWingSet y hy)
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [dcReflectEquiv_self, dcReflectEquiv_self]
    · rw [dcReflectEquiv_self, dcReflectEquiv_self, Sym2.eq_swap]
  · apply hhalf (dcReflectEquiv x) (dcReflectEquiv y)
      (dcReflectEquiv_half x hx) (dcReflectEquiv_half y hy)
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [dcReflectEquiv_self, dcReflectEquiv_self]
    · rw [dcReflectEquiv_self, dcReflectEquiv_self, Sym2.eq_swap]

private lemma diamondChainGraph_disj_type1 {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) {Hdel : SimpleGraph (Fin 18)}
    (φ : Hdel.Copy (diamondHostGraph G))
    {z₀ z₉ d₀ d₁ d₂ d₃ : Fin 18}
    (hpair : ({φ z₀, φ z₉} : Set (V ⊕ Fin 18)) = {.inr 0, .inr 9})
    (hz₀ : z₀ ∉ ({d₀, d₁, d₂, d₃} : Finset (Fin 18)))
    (hz₉ : z₉ ∉ ({d₀, d₁, d₂, d₃} : Finset (Fin 18)))
    (hD : IsGraphDiamond Hdel d₀ d₁ d₂ d₃) :
    ∃ (k : Fin 4) (s₀ s₁ s₂ s₃ : Fin 18),
      φ d₀ = .inr s₀ ∧ φ d₁ = .inr s₁ ∧ φ d₂ = .inr s₂ ∧ φ d₃ = .inr s₃ ∧
      ({s₀, s₁} : Finset (Fin 18)) = stdDiamondDeg2 k ∧
      ({s₂, s₃} : Finset (Fin 18)) = stdDiamondDeg3 k := by
  have hnot09 : ∀ d ∈ ({d₀, d₁, d₂, d₃} : Finset (Fin 18)), φ d ≠ .inr 0 ∧ φ d ≠ .inr 9 := by
    intro d hd; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hm : (.inr 0 : V ⊕ Fin 18) ∈ ({φ z₀, φ z₉} : Set _) := by rw [hpair]; simp
      rcases hm with hm | hm
      exacts [hz₀ (φ.injective (h.trans hm) ▸ hd), hz₉ (φ.injective (h.trans hm) ▸ hd)]
    · have hm : (.inr 9 : V ⊕ Fin 18) ∈ ({φ z₀, φ z₉} : Set _) := by rw [hpair]; simp
      rcases hm with hm | hm
      exacts [hz₀ (φ.injective (h.trans hm) ▸ hd), hz₉ (φ.injective (h.trans hm) ▸ hd)]
  rcases diamondHostGraph_diamond_classify hbip (map_diamond φ hD) with
    ⟨k, s₀, s₁, s₂, s₃, h0, h1, h2, h3, hdeg2, hdeg3⟩ |
    ⟨s, _, _, _, hs, _, _, h2, _⟩ |
    ⟨s, _, _, _, hs, _, _, _, h3⟩ |
    ⟨s₀, s₁, _, _, hs01, h0, _, _, _⟩
  · exact ⟨k, s₀, s₁, s₂, s₃, h0, h1, h2, h3, hdeg2, hdeg3⟩
  · exfalso; have h := hnot09 d₂ (by simp); rcases hs with rfl | rfl; exacts [h.1 h2, h.2 h2]
  · exfalso; have h := hnot09 d₃ (by simp); rcases hs with rfl | rfl; exacts [h.1 h3, h.2 h3]
  · exfalso; have h := hnot09 d₀ (by simp)
    have hs₀ : s₀ = 0 ∨ s₀ = 9 := by
      simpa using (hs01 ▸ Finset.mem_insert_self s₀ {s₁} : s₀ ∈ ({0, 9} : Finset (Fin 18)))
    rcases hs₀ with rfl | rfl; exacts [h.1 h0, h.2 h0]

private lemma diamondChainGraph_no_two_valid_nbrs :
    ∀ (s : Fin 18), s ≠ 0 → s ≠ 9 →
      ∀ r₁ ∈ dcNbrs s, ∀ r₂ ∈ dcNbrs s, r₁ ≠ r₂ →
        (r₁ = 0 ∨ r₁ = 9 ∨ ∃ k : Fin 4, r₁ ∈ stdDiamondDeg2 k ∧ s ∉ stdDiamondSet k) →
        (r₂ = 0 ∨ r₂ = 9 ∨ ∃ k : Fin 4, r₂ ∈ stdDiamondDeg2 k ∧ s ∉ stdDiamondSet k) →
        False := by
  decide

private lemma pair_dc_23_1516_disj :
    ∀ z₀ ∈ ({(2 : Fin 18), 3} : Finset (Fin 18)),
    ∀ z₃ ∈ ({(15 : Fin 18), 16} : Finset (Fin 18)),
      z₀ ≠ z₃ ∧ z₀ ∉ ({(5 : Fin 18), 8, 6, 7} : Finset (Fin 18)) ∧
        z₃ ∉ ({(5 : Fin 18), 8, 6, 7} : Finset (Fin 18)) := by
  decide

private lemma diamondChainGraph_canonical_zero_nine {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) {a b : Fin 18}
    (hwing : ∀ x ∈ zeroWingSet, ∀ y ∈ zeroWingSet, s(x, y) ≠ s(a, b))
    (hhalf : ∀ x y : Fin 18, x.1 ≤ 9 → y.1 ≤ 9 → s(x, y) ≠ s(a, b))
    (φ : (diamondChainGraph.deleteEdges {s(a, b)}).Copy (diamondHostGraph G)) :
    ({φ 0, φ 9} : Set (V ⊕ Fin 18)) = {.inr 0, .inr 9} := by
  let Hdel := diamondChainGraph.deleteEdges {s(a, b)}
  have hadj_W : ∀ x ∈ zeroWingSet, ∀ y ∈ zeroWingSet, diamondChainGraph.Adj x y → Hdel.Adj x y :=
    fun x hx y hy h ↦ deleteEdges_adj.mpr ⟨h, hwing x hx y hy⟩
  have hadj_U : ∀ x y : Fin 18, x.1 ≤ 9 → y.1 ≤ 9 → diamondChainGraph.Adj x y → Hdel.Adj x y :=
    fun x y hx hy h ↦ deleteEdges_adj.mpr ⟨h, hhalf x y hx hy⟩
  have hD0 : IsGraphDiamond Hdel 1 4 2 3 :=
    ⟨hadj_U 1 2 (by decide) (by decide) (by decide),
     hadj_U 1 3 (by decide) (by decide) (by decide),
     hadj_U 4 2 (by decide) (by decide) (by decide),
     hadj_U 4 3 (by decide) (by decide) (by decide),
     hadj_U 2 3 (by decide) (by decide) (by decide), by decide⟩
  have hD3 : IsGraphDiamond Hdel 17 14 15 16 :=
    ⟨hadj_W 17 (by decide) 15 (by decide) (by decide),
     hadj_W 17 (by decide) 16 (by decide) (by decide),
     hadj_W 14 (by decide) 15 (by decide) (by decide),
     hadj_W 14 (by decide) 16 (by decide) (by decide),
     hadj_W 15 (by decide) 16 (by decide) (by decide), by decide⟩
  have hD1 : IsGraphDiamond Hdel 5 8 6 7 :=
    ⟨hadj_U 5 6 (by decide) (by decide) (by decide),
     hadj_U 5 7 (by decide) (by decide) (by decide),
     hadj_U 8 6 (by decide) (by decide) (by decide),
     hadj_U 8 7 (by decide) (by decide) (by decide),
     hadj_U 6 7 (by decide) (by decide) (by decide), by decide⟩
  have h01 : Hdel.Adj 0 1 := hadj_W 0 (by decide) 1 (by decide) (by decide)
  have h017 : Hdel.Adj 0 17 := hadj_W 0 (by decide) 17 (by decide) (by decide)
  have h45 : Hdel.Adj 4 5 := hadj_U 4 5 (by decide) (by decide) (by decide)
  have h89 : Hdel.Adj 8 9 := hadj_U 8 9 (by decide) (by decide) (by decide)
  have htype1_not09 : ∀ (k : Fin 4) (d₀ d₁ d₂ d₃ : Fin 18),
      ({d₀, d₁} : Finset (Fin 18)) = stdDiamondDeg2 k →
      ({d₂, d₃} : Finset (Fin 18)) = stdDiamondDeg3 k →
      (d₀ ≠ 0 ∧ d₀ ≠ 9) ∧ (d₁ ≠ 0 ∧ d₁ ≠ 9) ∧ (d₂ ≠ 0 ∧ d₂ ≠ 9) ∧ (d₃ ≠ 0 ∧ d₃ ≠ 9) := by
    intro k d₀ d₁ d₂ d₃ h2 h3
    have hsub2 := (stdDiamondDeg_sub k).1
    have hsub3 := (stdDiamondDeg_sub k).2
    have hno := stdDiamondSet_not_zero_nine k
    have hm0 : d₀ ∈ stdDiamondSet k := hsub2 (h2 ▸ Finset.mem_insert_self d₀ _)
    have hm1 : d₁ ∈ stdDiamondSet k :=
      hsub2 (h2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d₁))
    have hm2 : d₂ ∈ stdDiamondSet k := hsub3 (h3 ▸ Finset.mem_insert_self d₂ _)
    have hm3 : d₃ ∈ stdDiamondSet k :=
      hsub3 (h3 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d₃))
    exact ⟨⟨fun h ↦ hno.1 (h ▸ hm0), fun h ↦ hno.2 (h ▸ hm0)⟩,
           ⟨fun h ↦ hno.1 (h ▸ hm1), fun h ↦ hno.2 (h ▸ hm1)⟩,
           ⟨fun h ↦ hno.1 (h ▸ hm2), fun h ↦ hno.2 (h ▸ hm2)⟩,
           ⟨fun h ↦ hno.1 (h ▸ hm3), fun h ↦ hno.2 (h ▸ hm3)⟩⟩
  have hφ0 : φ 0 = .inr 0 ∨ φ 0 = .inr 9 := by
    cases h0_eq : φ 0 with
    | inl v₀ =>
      exfalso
      have hnot_t1 : ∀ {d₀ : Fin 18}, Hdel.Adj 0 d₀ →
          ∀ (k : Fin 4) (s₀ s₁ s₂ s₃ : Fin 18),
            φ d₀ = .inr s₀ → ({s₀, s₁} : Finset (Fin 18)) = stdDiamondDeg2 k →
            ({s₂, s₃} : Finset (Fin 18)) = stdDiamondDeg3 k → False := by
        intro d₀ hadj0 k s₀ s₁ s₂ s₃ hr0 h2 h3
        have hno := (htype1_not09 k s₀ s₁ s₂ s₃ h2 h3).1
        have hm : (diamondHostGraph G).Adj (φ 0) (φ d₀) := φ.toHom.map_adj hadj0
        rw [h0_eq, hr0, diamondHostGraph_adj] at hm
        exact hm.elim hno.1 hno.2
      have hD0_t2 : ∃ (s₀ : Fin 18) (z₀ : Fin 18),
          (s₀ = 0 ∨ s₀ = 9) ∧ z₀ ∈ ({(2 : Fin 18), 3} : Finset (Fin 18)) ∧
          φ z₀ = .inr s₀ ∧ ∃ x₄ : V, φ 4 = .inl x₄ := by
        rcases diamondHostGraph_diamond_classify hbip (map_diamond φ hD0) with
          ⟨k, s₀, s₁, s₂, s₃, hr0, _, _, _, hdeg2, hdeg3⟩ |
          ⟨s, _, x₁, _, hs, _, hr1, hr2, _⟩ |
          ⟨s, _, x₁, _, hs, _, hr1, _, hr3⟩ |
          ⟨s₀, s₁, _, _, hs01, hr0, hr1, _, _⟩
        · exact False.elim (hnot_t1 h01 k s₀ s₁ s₂ s₃ hr0 hdeg2 hdeg3)
        · exact ⟨s, 2, hs, by simp, hr2, x₁, hr1⟩
        · exact ⟨s, 3, hs, by simp, hr3, x₁, hr1⟩
        · exfalso
          have hpair : ({φ 1, φ 4} : Set (V ⊕ Fin 18)) = {.inr 0, .inr 9} := by
            rw [hr0, hr1]; ext z
            have := Finset.ext_iff.mp hs01
            cases z with | inl _ => simp | inr sz => simpa using this sz
          obtain ⟨k, t₀, t₁, t₂, t₃, ht0, _, _, _, hdeg2, hdeg3⟩ :=
            diamondChainGraph_disj_type1 hbip φ hpair (by decide) (by decide) hD3
          exact hnot_t1 h017 k t₀ t₁ t₂ t₃ ht0 hdeg2 hdeg3
      have hD3_t2 : ∃ (s₃ : Fin 18) (z₃ : Fin 18),
          (s₃ = 0 ∨ s₃ = 9) ∧ z₃ ∈ ({(15 : Fin 18), 16} : Finset (Fin 18)) ∧
          φ z₃ = .inr s₃ := by
        rcases diamondHostGraph_diamond_classify hbip (map_diamond φ hD3) with
          ⟨k, s₀, s₁, s₂, s₃, hr0, _, _, _, hdeg2, hdeg3⟩ |
          ⟨s, _, _, _, hs, _, _, hr2, _⟩ |
          ⟨s, _, _, _, hs, _, _, _, hr3⟩ |
          ⟨s₀, s₁, _, _, hs01, hr0, hr1, _, _⟩
        · exact False.elim (hnot_t1 h017 k s₀ s₁ s₂ s₃ hr0 hdeg2 hdeg3)
        · exact ⟨s, 15, hs, by simp, hr2⟩
        · exact ⟨s, 16, hs, by simp, hr3⟩
        · exfalso
          have hpair : ({φ 17, φ 14} : Set (V ⊕ Fin 18)) = {.inr 0, .inr 9} := by
            rw [hr0, hr1]; ext z
            have := Finset.ext_iff.mp hs01
            cases z with | inl _ => simp | inr sz => simpa using this sz
          obtain ⟨k, t₀, t₁, t₂, t₃, ht0, _, _, _, hdeg2, hdeg3⟩ :=
            diamondChainGraph_disj_type1 hbip φ hpair (by decide) (by decide) hD0
          exact hnot_t1 h01 k t₀ t₁ t₂ t₃ ht0 hdeg2 hdeg3
      obtain ⟨s₀, z₀, hs₀, hz₀_mem, hφz₀, x₄, hφ4⟩ := hD0_t2
      obtain ⟨s₃, z₃, hs₃, hz₃_mem, hφz₃⟩ := hD3_t2
      obtain ⟨hz_ne, hz₀_not_D1, hz₃_not_D1⟩ := pair_dc_23_1516_disj z₀ hz₀_mem z₃ hz₃_mem
      have hs_ne : s₀ ≠ s₃ := fun h ↦
        hz_ne (φ.injective (hφz₀.trans ((congrArg Sum.inr h).trans hφz₃.symm)))
      have hpair_z : ({φ z₀, φ z₃} : Set (V ⊕ Fin 18)) = {.inr 0, .inr 9} := by
        rw [hφz₀, hφz₃]
        rcases hs₀ with rfl | rfl <;> rcases hs₃ with rfl | rfl
        exacts [absurd rfl hs_ne, rfl, Set.pair_comm _ _, absurd rfl hs_ne]
      obtain ⟨k₁, t₀, t₁, t₂, t₃, hφ5, _, _, _, hdeg2_1, hdeg3_1⟩ :=
        diamondChainGraph_disj_type1 hbip φ hpair_z hz₀_not_D1 hz₃_not_D1 hD1
      have hno5 := (htype1_not09 k₁ t₀ t₁ t₂ t₃ hdeg2_1 hdeg3_1).1
      have hm45 : (diamondHostGraph G).Adj (φ 4) (φ 5) := φ.toHom.map_adj h45
      rw [hφ4, hφ5, diamondHostGraph_adj] at hm45
      exact hm45.elim hno5.1 hno5.2
    | inr s_zero =>
      by_contra hnot
      push Not at hnot
      have hs_ne0 : s_zero ≠ 0 := fun h ↦ hnot.1 (congrArg Sum.inr h)
      have hs_ne9 : s_zero ≠ 9 := fun h ↦ hnot.2 (congrArg Sum.inr h)
      have hφ1_inr : ∃ r₁ : Fin 18, φ 1 = .inr r₁ ∧ diamondChainGraph.Adj s_zero r₁ := by
        have hm : (diamondHostGraph G).Adj (φ 0) (φ 1) := φ.toHom.map_adj h01
        rw [h0_eq] at hm
        cases h1 : φ 1 with
        | inl _ => rw [h1, diamondHostGraph_adj] at hm; exact False.elim (hm.elim hs_ne0 hs_ne9)
        | inr r₁ => rw [h1, diamondHostGraph_adj] at hm; exact ⟨r₁, rfl, hm⟩
      have hφ17_inr : ∃ r₁₇ : Fin 18, φ 17 = .inr r₁₇ ∧ diamondChainGraph.Adj s_zero r₁₇ := by
        have hm : (diamondHostGraph G).Adj (φ 0) (φ 17) := φ.toHom.map_adj h017
        rw [h0_eq] at hm
        cases h17 : φ 17 with
        | inl _ => rw [h17, diamondHostGraph_adj] at hm; exact False.elim (hm.elim hs_ne0 hs_ne9)
        | inr r₁₇ => rw [h17, diamondHostGraph_adj] at hm; exact ⟨r₁₇, rfl, hm⟩
      obtain ⟨r₁, hφ1, hadj_s1⟩ := hφ1_inr
      obtain ⟨r₁₇, hφ17, hadj_s17⟩ := hφ17_inr
      have hvalid_r1 : r₁ = 0 ∨ r₁ = 9 ∨
          ∃ k₀ : Fin 4, r₁ ∈ stdDiamondDeg2 k₀ ∧ s_zero ∉ stdDiamondSet k₀ := by
        rcases diamondHostGraph_diamond_classify hbip (map_diamond φ hD0) with
          ⟨k₀, d₀, d₁, d₂, d₃, hr0, hr1, hr2, hr3, hdeg2, hdeg3⟩ |
          ⟨_, _, _, _, _, hr0, _, _, _⟩ |
          ⟨_, _, _, _, _, hr0, _, _, _⟩ |
          ⟨d₀, _, _, _, hs01, hr0, _, _, _⟩
        · have hd0 : d₀ = r₁ := Sum.inr.inj (hr0.symm.trans hφ1)
          refine .inr (.inr ⟨k₀, hd0 ▸ hdeg2 ▸ Finset.mem_insert_self d₀ _, fun hmem ↦ ?_⟩)
          rw [stdDiamondSet_eq_union k₀, ← hdeg2, ← hdeg3] at hmem
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with (rfl | rfl) | (rfl | rfl)
          · exact absurd (φ.injective (h0_eq.trans hr0.symm)) (by decide)
          · exact absurd (φ.injective (h0_eq.trans hr1.symm)) (by decide)
          · exact absurd (φ.injective (h0_eq.trans hr2.symm)) (by decide)
          · exact absurd (φ.injective (h0_eq.trans hr3.symm)) (by decide)
        · rw [hφ1] at hr0; cases hr0
        · rw [hφ1] at hr0; cases hr0
        · have hd0 : d₀ = r₁ := Sum.inr.inj (hr0.symm.trans hφ1)
          have hm : r₁ = 0 ∨ r₁ = 9 := by
            simpa [hd0] using
              (hs01 ▸ Finset.mem_insert_self d₀ _ : d₀ ∈ ({0, 9} : Finset (Fin 18)))
          rcases hm with rfl | rfl; exacts [.inl rfl, .inr (.inl rfl)]
      have hvalid_r17 : r₁₇ = 0 ∨ r₁₇ = 9 ∨
          ∃ k₃ : Fin 4, r₁₇ ∈ stdDiamondDeg2 k₃ ∧ s_zero ∉ stdDiamondSet k₃ := by
        rcases diamondHostGraph_diamond_classify hbip (map_diamond φ hD3) with
          ⟨k₃, d₀, d₁, d₂, d₃, hr0, hr1, hr2, hr3, hdeg2, hdeg3⟩ |
          ⟨_, _, _, _, _, hr0, _, _, _⟩ |
          ⟨_, _, _, _, _, hr0, _, _, _⟩ |
          ⟨d₀, _, _, _, hs01, hr0, _, _, _⟩
        · have hd0 : d₀ = r₁₇ := Sum.inr.inj (hr0.symm.trans hφ17)
          refine .inr (.inr ⟨k₃, hd0 ▸ hdeg2 ▸ Finset.mem_insert_self d₀ _, fun hmem ↦ ?_⟩)
          rw [stdDiamondSet_eq_union k₃, ← hdeg2, ← hdeg3] at hmem
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with (rfl | rfl) | (rfl | rfl)
          · exact absurd (φ.injective (h0_eq.trans hr0.symm)) (by decide)
          · exact absurd (φ.injective (h0_eq.trans hr1.symm)) (by decide)
          · exact absurd (φ.injective (h0_eq.trans hr2.symm)) (by decide)
          · exact absurd (φ.injective (h0_eq.trans hr3.symm)) (by decide)
        · rw [hφ17] at hr0; cases hr0
        · rw [hφ17] at hr0; cases hr0
        · have hd0 : d₀ = r₁₇ := Sum.inr.inj (hr0.symm.trans hφ17)
          have hm : r₁₇ = 0 ∨ r₁₇ = 9 := by
            simpa [hd0] using
              (hs01 ▸ Finset.mem_insert_self d₀ _ : d₀ ∈ ({0, 9} : Finset (Fin 18)))
          rcases hm with rfl | rfl; exacts [.inl rfl, .inr (.inl rfl)]
      have hr_ne : r₁ ≠ r₁₇ := fun h ↦
        absurd (φ.injective (hφ1.trans ((congrArg Sum.inr h).trans hφ17.symm))) (by decide)
      exact diamondChainGraph_no_two_valid_nbrs s_zero hs_ne0 hs_ne9
        r₁ ((mem_dcNbrs_iff s_zero r₁).mpr hadj_s1)
        r₁₇ ((mem_dcNbrs_iff s_zero r₁₇).mpr hadj_s17)
        hr_ne hvalid_r1 hvalid_r17
  obtain ⟨s₀, hs₀, hφ0_eq⟩ : ∃ s₀ : Fin 18, (s₀ = 0 ∨ s₀ = 9) ∧ φ 0 = .inr s₀ := by
    rcases hφ0 with h | h; exacts [⟨0, .inl rfl, h⟩, ⟨9, .inr rfl, h⟩]
  have hD0_t1 : ∃ (k₀ : Fin 4) (d₀ d₁ d₂ d₃ : Fin 18),
      φ 1 = .inr d₀ ∧ φ 4 = .inr d₁ ∧ φ 2 = .inr d₂ ∧ φ 3 = .inr d₃ ∧
      ({d₀, d₁} : Finset (Fin 18)) = stdDiamondDeg2 k₀ ∧
      ({d₂, d₃} : Finset (Fin 18)) = stdDiamondDeg3 k₀ := by
    rcases diamondHostGraph_diamond_classify hbip (map_diamond φ hD0) with
      ⟨k₀, d₀, d₁, d₂, d₃, hr0, hr1, hr2, hr3, hdeg2, hdeg3⟩ |
      ⟨s', _, _, _, hs', _, hr1, hr2, _⟩ |
      ⟨s', _, _, _, hs', _, hr1, _, hr3⟩ |
      ⟨d₀, _, _, _, hs01, hr0, _, _, _⟩
    · exact ⟨k₀, d₀, d₁, d₂, d₃, hr0, hr1, hr2, hr3, hdeg2, hdeg3⟩
    · exfalso
      have hs_ne : s₀ ≠ s' := fun h ↦
        absurd (φ.injective (hφ0_eq.trans ((congrArg Sum.inr h).trans hr2.symm))) (by decide)
      have hpair : ({φ 0, φ 2} : Set (V ⊕ Fin 18)) = {.inr 0, .inr 9} := by
        rw [hφ0_eq, hr2]
        rcases hs₀ with rfl | rfl <;> rcases hs' with rfl | rfl
        exacts [absurd rfl hs_ne, rfl, Set.pair_comm _ _, absurd rfl hs_ne]
      obtain ⟨k₁, t₀, t₁, t₂, t₃, hφ5, _, _, _, hdeg2_1, hdeg3_1⟩ :=
        diamondChainGraph_disj_type1 hbip φ hpair (by decide) (by decide) hD1
      have hno5 := (htype1_not09 k₁ t₀ t₁ t₂ t₃ hdeg2_1 hdeg3_1).1
      have hm45 : (diamondHostGraph G).Adj (φ 4) (φ 5) := φ.toHom.map_adj h45
      rw [hr1, hφ5, diamondHostGraph_adj] at hm45
      exact hm45.elim hno5.1 hno5.2
    · exfalso
      have hs_ne : s₀ ≠ s' := fun h ↦
        absurd (φ.injective (hφ0_eq.trans ((congrArg Sum.inr h).trans hr3.symm))) (by decide)
      have hpair : ({φ 0, φ 3} : Set (V ⊕ Fin 18)) = {.inr 0, .inr 9} := by
        rw [hφ0_eq, hr3]
        rcases hs₀ with rfl | rfl <;> rcases hs' with rfl | rfl
        exacts [absurd rfl hs_ne, rfl, Set.pair_comm _ _, absurd rfl hs_ne]
      obtain ⟨k₁, t₀, t₁, t₂, t₃, hφ5, _, _, _, hdeg2_1, hdeg3_1⟩ :=
        diamondChainGraph_disj_type1 hbip φ hpair (by decide) (by decide) hD1
      have hno5 := (htype1_not09 k₁ t₀ t₁ t₂ t₃ hdeg2_1 hdeg3_1).1
      have hm45 : (diamondHostGraph G).Adj (φ 4) (φ 5) := φ.toHom.map_adj h45
      rw [hr1, hφ5, diamondHostGraph_adj] at hm45
      exact hm45.elim hno5.1 hno5.2
    · exfalso
      have h09_adj := diamondChainGraph_zero_nine_not_adj
      have hd0_mem : d₀ = 0 ∨ d₀ = 9 := by
        simpa using (hs01 ▸ Finset.mem_insert_self d₀ _ : d₀ ∈ ({0, 9} : Finset (Fin 18)))
      have hm01 : (diamondHostGraph G).Adj (φ 0) (φ 1) := φ.toHom.map_adj h01
      rw [hφ0_eq, hr0, diamondHostGraph_adj] at hm01
      rcases hs₀ with rfl | rfl <;> rcases hd0_mem with rfl | rfl
      exacts [diamondChainGraph.loopless.irrefl 0 hm01, h09_adj hm01,
        h09_adj hm01.symm, diamondChainGraph.loopless.irrefl 9 hm01]
  obtain ⟨k₀, d₀, d₁, d₂, d₃, hφ1, hφ4, _, _, hdeg2_0, hdeg3_0⟩ := hD0_t1
  have hd1_not09 := (htype1_not09 k₀ d₀ d₁ d₂ d₃ hdeg2_0 hdeg3_0).2.1
  have hφ5_inr : ∃ t₀ : Fin 18, φ 5 = .inr t₀ ∧ diamondChainGraph.Adj d₁ t₀ := by
    have hm45 : (diamondHostGraph G).Adj (φ 4) (φ 5) := φ.toHom.map_adj h45
    rw [hφ4] at hm45
    cases h5 : φ 5 with
    | inl _ =>
      rw [h5, diamondHostGraph_adj] at hm45; exact False.elim (hm45.elim hd1_not09.1 hd1_not09.2)
    | inr t₀ => rw [h5, diamondHostGraph_adj] at hm45; exact ⟨t₀, rfl, hm45⟩
  obtain ⟨t₀, hφ5, hadj_d1_t0⟩ := hφ5_inr
  have hm01 : diamondChainGraph.Adj s₀ d₀ := by
    have h : (diamondHostGraph G).Adj (φ 0) (φ 1) := φ.toHom.map_adj h01
    rwa [hφ0_eq, hφ1, diamondHostGraph_adj] at h
  have hcases0 := diamondChainGraph_adj_zero_nine_deg2 s₀ k₀ d₀ d₁ hs₀ hdeg2_0 hm01
  have hd1_not_adj09 : ¬ diamondChainGraph.Adj d₁ 0 ∧ ¬ diamondChainGraph.Adj d₁ 9 := by
    rcases hcases0 with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> decide
  have hD1_t1 : ∃ (k₁ : Fin 4) (t₁ t₂ t₃ : Fin 18),
      φ 8 = .inr t₁ ∧ φ 6 = .inr t₂ ∧ φ 7 = .inr t₃ ∧
      ({t₀, t₁} : Finset (Fin 18)) = stdDiamondDeg2 k₁ ∧
      ({t₂, t₃} : Finset (Fin 18)) = stdDiamondDeg3 k₁ := by
    rcases diamondHostGraph_diamond_classify hbip (map_diamond φ hD1) with
      ⟨k₁, q₀, q₁, q₂, q₃, hr0, hr1, hr2, hr3, hdeg2_1, hdeg3_1⟩ |
      ⟨_, _, _, _, _, hr0, _, _, _⟩ |
      ⟨_, _, _, _, _, hr0, _, _, _⟩ |
      ⟨q₀, _, _, _, hs01, hr0, _, _, _⟩
    · have hq0 : q₀ = t₀ := Sum.inr.inj (hr0.symm.trans hφ5)
      exact ⟨k₁, q₁, q₂, q₃, hr1, hr2, hr3, hq0 ▸ hdeg2_1, hdeg3_1⟩
    · rw [hφ5] at hr0; cases hr0
    · rw [hφ5] at hr0; cases hr0
    · exfalso
      have hq0 : q₀ = t₀ := Sum.inr.inj (hr0.symm.trans hφ5)
      have hm : t₀ = 0 ∨ t₀ = 9 := by
        simpa [hq0] using
          (hs01 ▸ Finset.mem_insert_self q₀ _ : q₀ ∈ ({0, 9} : Finset (Fin 18)))
      rcases hm with rfl | rfl
      exacts [hd1_not_adj09.1 hadj_d1_t0, hd1_not_adj09.2 hadj_d1_t0]
  obtain ⟨k₁, t₁, t₂, t₃, hφ8, hφ6, hφ7, hdeg2_1, hdeg3_1⟩ := hD1_t1
  have ht1_not09 := (htype1_not09 k₁ t₀ t₁ t₂ t₃ hdeg2_1 hdeg3_1).2.1
  have hφ9_inr : ∃ s₉ : Fin 18, φ 9 = .inr s₉ ∧ diamondChainGraph.Adj t₁ s₉ := by
    have hm89 : (diamondHostGraph G).Adj (φ 8) (φ 9) := φ.toHom.map_adj h89
    rw [hφ8] at hm89
    cases h9 : φ 9 with
    | inl _ =>
      rw [h9, diamondHostGraph_adj] at hm89; exact False.elim (hm89.elim ht1_not09.1 ht1_not09.2)
    | inr s₉ => rw [h9, diamondHostGraph_adj] at hm89; exact ⟨s₉, rfl, hm89⟩
  obtain ⟨s₉, hφ9_eq, hadj_t1_s9⟩ := hφ9_inr
  have hs9_not_D1 : s₉ ∉ stdDiamondSet k₁ := by
    intro hmem
    rw [stdDiamondSet_eq_union k₁, ← hdeg2_1, ← hdeg3_1] at hmem
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with (rfl | rfl) | (rfl | rfl)
    · exact absurd (φ.injective (hφ9_eq.trans hφ5.symm)) (by decide)
    · exact absurd (φ.injective (hφ9_eq.trans hφ8.symm)) (by decide)
    · exact absurd (φ.injective (hφ9_eq.trans hφ6.symm)) (by decide)
    · exact absurd (φ.injective (hφ9_eq.trans hφ7.symm)) (by decide)
  have hd1_info : d₁ = 4 ∧ k₀ = 0 ∨ d₁ = 14 ∧ k₀ = 3 ∨ d₁ = 5 ∧ k₀ = 1 ∨ d₁ = 13 ∧ k₀ = 2 := by
    rcases hcases0 with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩
    exacts [.inl ⟨rfl, rfl⟩, .inr (.inl ⟨rfl, rfl⟩), .inr (.inr (.inl ⟨rfl, rfl⟩)),
      .inr (.inr (.inr ⟨rfl, rfl⟩))]
  have hbridge := diamondChainGraph_adj_bridge_deg2 k₀ k₁ d₁ t₀ t₁ hd1_info hdeg2_1 hadj_d1_t0
  rw [hφ0_eq, hφ9_eq]
  rcases hcases0 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · rcases hbridge with ⟨_, rfl, rfl, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · have hs₉ : s₉ = 9 :=
        (diamondChainGraph_deg2_unique_external 8 s₉).1 ⟨rfl, hs9_not_D1⟩ hadj_t1_s9
      subst hs₉; rfl
    all_goals cases h
  · rcases hbridge with ⟨h, _⟩ | ⟨_, rfl, rfl, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · cases h
    · have hs₉ : s₉ = 9 :=
        (diamondChainGraph_deg2_unique_external 10 s₉).2.1 ⟨rfl, hs9_not_D1⟩ hadj_t1_s9
      subst hs₉; rfl
    all_goals cases h
  · rcases hbridge with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl, rfl, rfl⟩ | ⟨h, _⟩
    · cases h
    · cases h
    · have hs₉ : s₉ = 0 :=
        (diamondChainGraph_deg2_unique_external 1 s₉).2.2.1 ⟨rfl, hs9_not_D1⟩ hadj_t1_s9
      subst hs₉; exact Set.pair_comm _ _
    · cases h
  · rcases hbridge with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl, rfl, rfl⟩
    · cases h
    · cases h
    · cases h
    · have hs₉ : s₉ = 0 :=
        (diamondChainGraph_deg2_unique_external 17 s₉).2.2.2 ⟨rfl, hs9_not_D1⟩ hadj_t1_s9
      subst hs₉; exact Set.pair_comm _ _

private def copyPrecompEquiv {U V' : Type*} {H₁ H₂ : SimpleGraph U} {K : SimpleGraph V'}
    (e : U ≃ U) (hadj : ∀ x y, H₁.Adj x y → H₂.Adj (e x) (e y)) (φ : H₂.Copy K) : H₁.Copy K :=
  ⟨⟨φ ∘ e, fun hxy ↦ φ.toHom.map_adj (hadj _ _ hxy)⟩, φ.injective.comp e.injective⟩

private lemma diamondChainGraph_zero_nine_eq {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) {a b : Fin 18} (hab : diamondChainGraph.Adj a b)
    (φ : (diamondChainGraph.deleteEdges {s(a, b)}).Copy (diamondHostGraph G)) :
    ({φ 0, φ 9} : Set (V ⊕ Fin 18)) = {.inr 0, .inr 9} := by
  have hwh : ∀ {a' b' : Fin 18},
      (∀ x ∈ zeroWingSet, ∀ y ∈ zeroWingSet, s(x, y) ≠ s(a', b')) →
      ((∀ x y : Fin 18, x.1 ≤ 9 → y.1 ≤ 9 → s(x, y) ≠ s(a', b')) ∨
       (∀ x y : Fin 18, (9 ≤ x.1 ∨ x = 0) → (9 ≤ y.1 ∨ y = 0) → s(x, y) ≠ s(a', b'))) →
      ∀ ψ : (diamondChainGraph.deleteEdges {s(a', b')}).Copy (diamondHostGraph G),
        ({ψ 0, ψ 9} : Set (V ⊕ Fin 18)) = {.inr 0, .inr 9} := by
    intro a' b' hwing hhalf ψ
    rcases hhalf with hU | hW
    · exact diamondChainGraph_canonical_zero_nine hbip hwing hU ψ
    · obtain ⟨hwing', hU'⟩ := dcReflectEquiv_wing_and_half hwing hW
      let ψ' : (diamondChainGraph.deleteEdges {s(dcReflectEquiv a', dcReflectEquiv b')}).Copy
          (diamondHostGraph G) :=
        copyPrecompEquiv dcReflectEquiv (fun x y hxy ↦ by
          rw [deleteEdges_adj, Set.mem_singleton_iff] at hxy ⊢
          refine ⟨(dcReflectEquiv_adj_iff x y).mpr hxy.1, fun heq ↦ hxy.2 ?_⟩
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact congrArg₂ (fun p q ↦ s(p, q))
              (dcReflectEquiv.injective (h1.trans (dcReflectEquiv_self a').symm))
              (dcReflectEquiv.injective (h2.trans (dcReflectEquiv_self b').symm))
          · exact (congrArg₂ (fun p q ↦ s(p, q))
              (dcReflectEquiv.injective (h1.trans (dcReflectEquiv_self b').symm))
              (dcReflectEquiv.injective (h2.trans (dcReflectEquiv_self a').symm))).trans
              Sym2.eq_swap) ψ
      have hres := diamondChainGraph_canonical_zero_nine hbip hwing' hU' ψ'
      change ({ψ (dcReflectEquiv 0), ψ (dcReflectEquiv 9)} : Set _) = _ at hres
      rwa [dcReflectEquiv_zero_nine.1, dcReflectEquiv_zero_nine.2] at hres
  rcases diamondChainGraph_wing_or_sym hab with ⟨hwing, hhalf⟩ | ⟨hwing, hhalf⟩
  · exact hwh hwing hhalf φ
  · let ψ : (diamondChainGraph.deleteEdges {s(dcSymEquiv a, dcSymEquiv b)}).Copy
        (diamondHostGraph G) :=
      copyPrecompEquiv dcSymEquiv (fun x y hxy ↦ by
        rw [deleteEdges_adj, Set.mem_singleton_iff] at hxy ⊢
        refine ⟨(dcSymEquiv_adj_iff x y).mpr hxy.1, fun heq ↦ hxy.2 ?_⟩
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact congrArg₂ (fun p q ↦ s(p, q))
            (dcSymEquiv.injective (h1.trans (dcSymEquiv.left_inv a).symm))
            (dcSymEquiv.injective (h2.trans (dcSymEquiv.left_inv b).symm))
        · exact (congrArg₂ (fun p q ↦ s(p, q))
            (dcSymEquiv.injective (h1.trans (dcSymEquiv.left_inv b).symm))
            (dcSymEquiv.injective (h2.trans (dcSymEquiv.left_inv a).symm))).trans
            Sym2.eq_swap) φ
    have hres := hwh hwing hhalf ψ
    change ({φ (dcSymEquiv 0), φ (dcSymEquiv 9)} : Set _) = _ at hres
    rw [dcSymEquiv_zero_nine.1, dcSymEquiv_zero_nine.2, Set.pair_comm] at hres
    exact hres

end SymmetriesAndLocking

/-! ### 4. Full Image Locking and Self-Stability -/

section LockingAndSelfStability

private lemma walk_avoid_zero_nine_inr {V : Type*} {G : SimpleGraph V} {H' : SimpleGraph (Fin 18)}
    (φ : H'.Copy (diamondHostGraph G))
    (h09 : ∀ z : Fin 18, z ≠ 0 → z ≠ 9 → φ z ≠ .inr 0 ∧ φ z ≠ .inr 9)
    {u v : Fin 18} (p : H'.Walk u v) (hp : ∀ z ∈ p.support, z ≠ 0 ∧ z ≠ 9)
    (hu : ∃ s, φ u = .inr s) : ∃ s, φ v = .inr s := by
  induction p with
  | nil => exact hu
  | @cons x y w hxy q ih =>
    apply ih (fun z hz ↦ hp z (List.mem_cons_of_mem x hz))
    obtain ⟨sx, hsx⟩ := hu
    have hx09 := hp x List.mem_cons_self
    have hsx_ne : sx ≠ 0 ∧ sx ≠ 9 :=
      ⟨fun h ↦ (h09 x hx09.1 hx09.2).1 (hsx.trans (congrArg Sum.inr h)),
       fun h ↦ (h09 x hx09.1 hx09.2).2 (hsx.trans (congrArg Sum.inr h))⟩
    have hadj : (diamondHostGraph G).Adj (φ x) (φ y) := φ.toHom.map_adj hxy
    rw [hsx] at hadj
    cases hφy : φ y with
    | inr sy => exact ⟨sy, rfl⟩
    | inl vy =>
      rw [hφy, diamondHostGraph_adj] at hadj; exact False.elim (hadj.elim hsx_ne.1 hsx_ne.2)

private lemma walk_of_path3 {H : SimpleGraph (Fin 18)} {x₀ x₁ x₂ x₃ : Fin 18}
    (h01 : H.Adj x₀ x₁) (h12 : H.Adj x₁ x₂) (h23 : H.Adj x₂ x₃)
    (hs0 : x₀ ≠ 0 ∧ x₀ ≠ 9) (hs1 : x₁ ≠ 0 ∧ x₁ ≠ 9)
    (hs2 : x₂ ≠ 0 ∧ x₂ ≠ 9) (hs3 : x₃ ≠ 0 ∧ x₃ ≠ 9)
    {u v : Fin 18} (hu : u = x₀ ∨ u = x₁ ∨ u = x₂ ∨ u = x₃)
    (hv : v = x₀ ∨ v = x₁ ∨ v = x₂ ∨ v = x₃) :
    ∃ p : H.Walk u v, ∀ z ∈ p.support, z ≠ 0 ∧ z ≠ 9 := by
  have hfrom : ∀ w, w = x₀ ∨ w = x₁ ∨ w = x₂ ∨ w = x₃ →
      ∃ q : H.Walk x₀ w, ∀ z ∈ q.support, z ≠ 0 ∧ z ≠ 9 := fun w hw ↦ by
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨.nil, fun z hz ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hs0⟩
    · exact ⟨.cons h01 .nil, fun z hz ↦ by
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl; exacts [hs0, hs1]⟩
    · exact ⟨.cons h01 (.cons h12 .nil), fun z hz ↦ by
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl | rfl; exacts [hs0, hs1, hs2]⟩
    · exact ⟨.cons h01 (.cons h12 (.cons h23 .nil)), fun z hz ↦ by
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl; exacts [hs0, hs1, hs2, hs3]⟩
  obtain ⟨q₁, hq₁⟩ := hfrom u hu
  obtain ⟨q₂, hq₂⟩ := hfrom v hv
  refine ⟨q₁.reverse.append q₂, fun z hz ↦ ?_⟩
  rcases (Walk.mem_support_append_iff q₁.reverse q₂).mp hz with h | h
  · rw [Walk.support_reverse, List.mem_reverse] at h; exact hq₁ z h
  · exact hq₂ z h

private lemma four_cycle_avoid_edge_walk {a b c₀ c₁ c₂ c₃ : Fin 18}
    (h01 : diamondChainGraph.Adj c₀ c₁) (h12 : diamondChainGraph.Adj c₁ c₂)
    (h23 : diamondChainGraph.Adj c₂ c₃) (h30 : diamondChainGraph.Adj c₃ c₀)
    (hs0 : c₀ ≠ 0 ∧ c₀ ≠ 9) (hs1 : c₁ ≠ 0 ∧ c₁ ≠ 9)
    (hs2 : c₂ ≠ 0 ∧ c₂ ≠ 9) (hs3 : c₃ ≠ 0 ∧ c₃ ≠ 9)
    (hc01 : c₀ ≠ c₁) (hc02 : c₀ ≠ c₂) (hc03 : c₀ ≠ c₃)
    (hc12 : c₁ ≠ c₂) (hc13 : c₁ ≠ c₃) (hc23 : c₂ ≠ c₃)
    {u v : Fin 18} (hu : u = c₀ ∨ u = c₁ ∨ u = c₂ ∨ u = c₃)
    (hv : v = c₀ ∨ v = c₁ ∨ v = c₂ ∨ v = c₃) :
    ∃ p : (diamondChainGraph.deleteEdges {s(a, b)}).Walk u v,
      ∀ z ∈ p.support, z ≠ 0 ∧ z ≠ 9 := by
  let Hdel := diamondChainGraph.deleteEdges {s(a, b)}
  have hadj : ∀ x y, diamondChainGraph.Adj x y → s(x, y) ≠ s(a, b) → Hdel.Adj x y :=
    fun x y hxy hne ↦ deleteEdges_adj.mpr ⟨hxy, hne⟩
  have sym2_ne_left : ∀ {x₁ y₁ x₂ y₂ : Fin 18}, x₁ ≠ x₂ → x₁ ≠ y₂ → s(x₁, y₁) ≠ s(x₂, y₂) := by
    intro x₁ y₁ x₂ y₂ h1 h2 heq
    rcases Sym2.eq_iff.mp heq with ⟨hx, _⟩ | ⟨hx, _⟩; exacts [h1 hx, h2 hx]
  have sym2_ne_right : ∀ {x₁ y₁ x₂ y₂ : Fin 18}, y₁ ≠ x₂ → y₁ ≠ y₂ → s(x₁, y₁) ≠ s(x₂, y₂) := by
    intro x₁ y₁ x₂ y₂ h1 h2 heq
    rcases Sym2.eq_iff.mp heq with ⟨_, hy⟩ | ⟨_, hy⟩; exacts [h2 hy, h1 hy]
  by_cases e01 : s(c₀, c₁) = s(a, b)
  · have e12 : s(c₁, c₂) ≠ s(a, b) := fun h ↦
      sym2_ne_right hc02.symm hc12.symm (h.trans e01.symm)
    have e23 : s(c₂, c₃) ≠ s(a, b) := fun h ↦
      sym2_ne_left hc02.symm hc12.symm (h.trans e01.symm)
    have e30 : s(c₃, c₀) ≠ s(a, b) := fun h ↦
      sym2_ne_left hc03.symm hc13.symm (h.trans e01.symm)
    refine walk_of_path3 (hadj _ _ h12 e12) (hadj _ _ h23 e23) (hadj _ _ h30 e30)
      hs1 hs2 hs3 hs0 ?_ ?_ <;> [rcases hu with rfl | rfl | rfl | rfl;
        rcases hv with rfl | rfl | rfl | rfl] <;> simp
  · by_cases e12 : s(c₁, c₂) = s(a, b)
    · have e23 : s(c₂, c₃) ≠ s(a, b) := fun h ↦
        sym2_ne_right hc13.symm hc23.symm (h.trans e12.symm)
      have e30 : s(c₃, c₀) ≠ s(a, b) := fun h ↦
        sym2_ne_left hc13.symm hc23.symm (h.trans e12.symm)
      refine walk_of_path3 (hadj _ _ h23 e23) (hadj _ _ h30 e30) (hadj _ _ h01 e01)
        hs2 hs3 hs0 hs1 ?_ ?_ <;> [rcases hu with rfl | rfl | rfl | rfl;
          rcases hv with rfl | rfl | rfl | rfl] <;> simp
    · by_cases e23 : s(c₂, c₃) = s(a, b)
      · have e30 : s(c₃, c₀) ≠ s(a, b) := fun h ↦
          sym2_ne_right hc02 hc03 (h.trans e23.symm)
        refine walk_of_path3 (hadj _ _ h30 e30) (hadj _ _ h01 e01) (hadj _ _ h12 e12)
          hs3 hs0 hs1 hs2 ?_ ?_ <;> [rcases hu with rfl | rfl | rfl | rfl;
            rcases hv with rfl | rfl | rfl | rfl] <;> simp
      · exact walk_of_path3 (hadj _ _ h01 e01) (hadj _ _ h12 e12) (hadj _ _ h23 e23)
          hs0 hs1 hs2 hs3 hu hv

private lemma diamondChainGraph_reach_block_pair {a b : Fin 18} (k₁ k₂ : Fin 4)
    (b₁ b₂ : Fin 18) (hb₂ : b₂ ∈ stdDiamondSet k₂)
    (hdisj : ∀ x ∈ stdDiamondSet k₁, ∀ y ∈ stdDiamondSet k₂, x ≠ y)
    (hnot1 : ∀ x ∈ stdDiamondSet k₁, x ≠ 0 ∧ x ≠ 9)
    (hnot2 : ∀ x ∈ stdDiamondSet k₂, x ≠ 0 ∧ x ≠ 9)
    (hbridge : diamondChainGraph.Adj b₁ b₂)
    {c₀ c₁ c₂ c₃ : Fin 18}
    (h01 : diamondChainGraph.Adj c₀ c₁) (h12 : diamondChainGraph.Adj c₁ c₂)
    (h23 : diamondChainGraph.Adj c₂ c₃) (h30 : diamondChainGraph.Adj c₃ c₀)
    (hc0 : c₀ ∈ stdDiamondSet k₁) (hc1 : c₁ ∈ stdDiamondSet k₁)
    (hc2 : c₂ ∈ stdDiamondSet k₁) (hc3 : c₃ ∈ stdDiamondSet k₁)
    (hc01 : c₀ ≠ c₁) (hc02 : c₀ ≠ c₂) (hc03 : c₀ ≠ c₃)
    (hc12 : c₁ ≠ c₂) (hc13 : c₁ ≠ c₃) (hc23 : c₂ ≠ c₃)
    (hb₁_cyc : b₁ = c₀ ∨ b₁ = c₁ ∨ b₁ = c₂ ∨ b₁ = c₃)
    {v : Fin 18} (hv_cyc : v = c₀ ∨ v = c₁ ∨ v = c₂ ∨ v = c₃) (hv_mem : v ∈ stdDiamondSet k₁) :
    ∃ (k : Fin 4) (u : Fin 18),
      (∀ x ∈ stdDiamondSet k, ∀ y ∈ stdDiamondSet k, s(x, y) ≠ s(a, b)) ∧
      u ∈ stdDiamondSet k ∧
      ∃ p : (diamondChainGraph.deleteEdges {s(a, b)}).Walk u v,
        ∀ z ∈ p.support, z ≠ 0 ∧ z ≠ 9 := by
  by_cases hk₁ : ∀ x ∈ stdDiamondSet k₁, ∀ y ∈ stdDiamondSet k₁, s(x, y) ≠ s(a, b)
  · exact ⟨k₁, v, hk₁, hv_mem, .nil, fun z hz ↦ by
      simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hnot1 v hv_mem⟩
  · push Not at hk₁
    obtain ⟨x₀, hx₀, y₀, hy₀, heq_ab⟩ := hk₁
    have hk₂ : ∀ x ∈ stdDiamondSet k₂, ∀ y ∈ stdDiamondSet k₂, s(x, y) ≠ s(a, b) := by
      intro x hx y hy heq
      have hpair := heq.trans heq_ab.symm
      rcases Sym2.eq_iff.mp hpair with ⟨hx', _⟩ | ⟨hx', _⟩
      exacts [hdisj x₀ hx₀ x hx hx'.symm, hdisj y₀ hy₀ x hx hx'.symm]
    have hbr_ne : s(b₂, b₁) ≠ s(a, b) := fun heq ↦ by
      have hpair := heq.trans heq_ab.symm
      rcases Sym2.eq_iff.mp hpair with ⟨hx', _⟩ | ⟨hx', _⟩
      exacts [hdisj x₀ hx₀ b₂ hb₂ hx'.symm, hdisj y₀ hy₀ b₂ hb₂ hx'.symm]
    obtain ⟨p, hp⟩ := four_cycle_avoid_edge_walk (a := a) (b := b) h01 h12 h23 h30
      (hnot1 c₀ hc0) (hnot1 c₁ hc1) (hnot1 c₂ hc2) (hnot1 c₃ hc3)
      hc01 hc02 hc03 hc12 hc13 hc23 hb₁_cyc hv_cyc
    refine ⟨k₂, b₂, hk₂, hb₂,
      .cons (deleteEdges_adj.mpr ⟨hbridge.symm, hbr_ne⟩) p, fun z hz ↦ ?_⟩
    rcases List.mem_cons.mp hz with hzb | hz'
    exacts [hzb ▸ hnot2 b₂ hb₂, hp z hz']

private lemma diamondChainGraph_reach_from_intact_diamond (a b v : Fin 18)
    (hv0 : v ≠ 0) (hv9 : v ≠ 9) :
    ∃ (k : Fin 4) (u : Fin 18),
      (∀ x ∈ stdDiamondSet k, ∀ y ∈ stdDiamondSet k, s(x, y) ≠ s(a, b)) ∧
      u ∈ stdDiamondSet k ∧
      ∃ p : (diamondChainGraph.deleteEdges {s(a, b)}).Walk u v,
        ∀ z ∈ p.support, z ≠ 0 ∧ z ≠ 9 := by
  have hdisj : ∀ (k₁ k₂ : Fin 4), k₁ ≠ k₂ →
      ∀ x ∈ stdDiamondSet k₁, ∀ y ∈ stdDiamondSet k₂, x ≠ y := fun k₁ k₂ hne x hx y hy heq ↦
    hne (stdDiamondSet_disjoint hx (heq ▸ hy))
  have hv_cases :
      (v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 3) ∨
      (v = 5 ∨ v = 6 ∨ v = 8 ∨ v = 7) ∨
      (v = 10 ∨ v = 11 ∨ v = 13 ∨ v = 12) ∨
      (v = 14 ∨ v = 15 ∨ v = 17 ∨ v = 16) := by
    revert v hv0 hv9; decide
  rcases hv_cases with hv | hv | hv | hv
  · exact diamondChainGraph_reach_block_pair 0 1 4 5 (by decide)
      (hdisj 0 1 (by decide)) (fun x _ ↦ by revert x; decide) (fun x _ ↦ by revert x; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hv (by rcases hv with rfl | rfl | rfl | rfl <;> decide)
  · exact diamondChainGraph_reach_block_pair 1 0 5 4 (by decide)
      (hdisj 1 0 (by decide)) (fun x _ ↦ by revert x; decide) (fun x _ ↦ by revert x; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hv (by rcases hv with rfl | rfl | rfl | rfl <;> decide)
  · exact diamondChainGraph_reach_block_pair 2 3 13 14 (by decide)
      (hdisj 2 3 (by decide)) (fun x _ ↦ by revert x; decide) (fun x _ ↦ by revert x; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hv (by rcases hv with rfl | rfl | rfl | rfl <;> decide)
  · exact diamondChainGraph_reach_block_pair 3 2 14 13 (by decide)
      (hdisj 3 2 (by decide)) (fun x _ ↦ by revert x; decide) (fun x _ ↦ by revert x; decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hv (by rcases hv with rfl | rfl | rfl | rfl <;> decide)

/-- Claim `clm:counter_embedding` (`Paper_II.tex`): for any bipartite graph `G` and any edge
`s(a, b)` of `diamondChainGraph`, every embedding `φ` of `diamondChainGraph.deleteEdges {s(a, b)}`
into `diamondHostGraph G` maps `Fin 18` onto `Set.range Sum.inr` and maps `{0, 9}` onto
`{.inr 0, .inr 9}`. -/
theorem diamondChainGraph_deleteEdge_embedding_eq {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) {a b : Fin 18} (hab : diamondChainGraph.Adj a b)
    (φ : (diamondChainGraph.deleteEdges {s(a, b)}).Copy (diamondHostGraph G)) :
    Set.range φ = Set.range (Sum.inr : Fin 18 → V ⊕ Fin 18) ∧
      ({φ 0, φ 9} : Set (V ⊕ Fin 18)) = {.inr 0, .inr 9} := by
  have hpair := diamondChainGraph_zero_nine_eq hbip hab φ
  have h09 : ∀ z : Fin 18, z ≠ 0 → z ≠ 9 → φ z ≠ .inr 0 ∧ φ z ≠ .inr 9 := by
    intro z hz0 hz9; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hm : (.inr 0 : V ⊕ Fin 18) ∈ ({φ 0, φ 9} : Set _) := by rw [hpair]; simp
      rcases hm with hm | hm
      exacts [hz0 (φ.injective (h.trans hm)), hz9 (φ.injective (h.trans hm))]
    · have hm : (.inr 9 : V ⊕ Fin 18) ∈ ({φ 0, φ 9} : Set _) := by rw [hpair]; simp
      rcases hm with hm | hm
      exacts [hz0 (φ.injective (h.trans hm)), hz9 (φ.injective (h.trans hm))]
  have hall_inr : ∀ v : Fin 18, ∃ s : Fin 18, φ v = .inr s := fun v ↦ by
    by_cases hv0 : v = 0
    · subst hv0
      have hm : φ 0 ∈ ({.inr 0, .inr 9} : Set (V ⊕ Fin 18)) := by rw [← hpair]; simp
      rcases hm with h | h; exacts [⟨0, h⟩, ⟨9, h⟩]
    by_cases hv9 : v = 9
    · subst hv9
      have hm : φ 9 ∈ ({.inr 0, .inr 9} : Set (V ⊕ Fin 18)) := by rw [← hpair]; simp
      rcases hm with h | h; exacts [⟨0, h⟩, ⟨9, h⟩]
    obtain ⟨k, u, hk_intact, hu_mem, p, hp⟩ :=
      diamondChainGraph_reach_from_intact_diamond a b v hv0 hv9
    obtain ⟨h02, h03, h12, h13, h23, hne01, h0m, h1m, h2m, h3m⟩ := stdDiamondTuple_spec k
    set d := stdDiamondTuple k
    have hD : IsGraphDiamond (diamondChainGraph.deleteEdges {s(a, b)}) d.1 d.2.1 d.2.2.1 d.2.2.2 :=
      ⟨deleteEdges_adj.mpr ⟨h02, hk_intact d.1 h0m d.2.2.1 h2m⟩,
       deleteEdges_adj.mpr ⟨h03, hk_intact d.1 h0m d.2.2.2 h3m⟩,
       deleteEdges_adj.mpr ⟨h12, hk_intact d.2.1 h1m d.2.2.1 h2m⟩,
       deleteEdges_adj.mpr ⟨h13, hk_intact d.2.1 h1m d.2.2.2 h3m⟩,
       deleteEdges_adj.mpr ⟨h23, hk_intact d.2.2.1 h2m d.2.2.2 h3m⟩, hne01⟩
    have hnot0 : (0 : Fin 18) ∉ ({d.1, d.2.1, d.2.2.1, d.2.2.2} : Finset (Fin 18)) := by
      have hset := stdDiamondSet_eq_tuple_finset k
      change stdDiamondSet k = {d.1, d.2.1, d.2.2.1, d.2.2.2} at hset
      rw [← hset]; exact (stdDiamondSet_not_zero_nine k).1
    have hnot9 : (9 : Fin 18) ∉ ({d.1, d.2.1, d.2.2.1, d.2.2.2} : Finset (Fin 18)) := by
      have hset := stdDiamondSet_eq_tuple_finset k
      change stdDiamondSet k = {d.1, d.2.1, d.2.2.1, d.2.2.2} at hset
      rw [← hset]; exact (stdDiamondSet_not_zero_nine k).2
    obtain ⟨_, s₀, s₁, s₂, s₃, hd₀, hd₁, hd₂, hd₃, _, _⟩ :=
      diamondChainGraph_disj_type1 hbip φ hpair hnot0 hnot9 hD
    have hu_inr : ∃ s : Fin 18, φ u = .inr s := by
      have hset := stdDiamondSet_eq_tuple_finset k
      change stdDiamondSet k = {d.1, d.2.1, d.2.2.1, d.2.2.2} at hset
      rw [hset] at hu_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
      rcases hu_mem with rfl | rfl | rfl | rfl
      exacts [⟨s₀, hd₀⟩, ⟨s₁, hd₁⟩, ⟨s₂, hd₂⟩, ⟨s₃, hd₃⟩]
    exact walk_avoid_zero_nine_inr φ h09 p hp hu_inr
  choose f hf using hall_inr
  have hf_bij : Function.Bijective f :=
    Finite.injective_iff_bijective.mp fun x y h ↦
      φ.injective ((hf x).trans ((congrArg Sum.inr h).trans (hf y).symm))
  refine ⟨?_, hpair⟩
  ext w; simp only [Set.mem_range]; constructor
  · rintro ⟨x, rfl⟩; exact ⟨f x, (hf x).symm⟩
  · rintro ⟨s, rfl⟩; obtain ⟨x, rfl⟩ := hf_bij.2 s; exact ⟨x, hf x⟩

/-- Observation `obs:H'-self-stable ` (`Paper_II.tex`): `diamondChainGraph` is self-stable
(`diamondChainGraph.IsBootstrapStable diamondChainGraph`). -/
theorem diamondChainGraph_isBootstrapStable :
    diamondChainGraph.IsBootstrapStable diamondChainGraph := by
  rw [isBootstrapStable_iff]
  refine le_antisymm ?_ (le_bootstrapStep _ _)
  rintro u v (huv | ⟨a, b, hab, φ, rfl, rfl, hφ⟩)
  · exact huv
  by_contra hnot
  let Hdel := diamondChainGraph.deleteEdges {s(a, b)}
  let φHost : Hdel.Copy (diamondHostGraph (⊥ : SimpleGraph Empty)) :=
    ⟨⟨fun x ↦ .inr (φ x), fun {x y} hxy ↦ by
      have hxy' := deleteEdges_adj.mp hxy
      exact hφ hxy'.1 (by simpa using hxy'.2)⟩, Sum.inr_injective.comp φ.injective⟩
  have hbip : (⊥ : SimpleGraph Empty).IsBipartite :=
    ⟨Coloring.mk Empty.elim fun {x} ↦ Empty.elim x⟩
  have hpair := diamondChainGraph_zero_nine_eq hbip hab φHost
  have hpair09 : ({φ 0, φ 9} : Set (Fin 18)) = {0, 9} := by
    ext x
    have hx : (Sum.inr x : Empty ⊕ Fin 18) ∈ ({φHost 0, φHost 9} : Set _) ↔
        (Sum.inr x : Empty ⊕ Fin 18) ∈ ({.inr 0, .inr 9} : Set _) := by rw [hpair]
    change (Sum.inr x : Empty ⊕ Fin 18) = .inr (φ 0) ∨
        (Sum.inr x : Empty ⊕ Fin 18) = .inr (φ 9) ↔
      (Sum.inr x : Empty ⊕ Fin 18) = .inr 0 ∨
        (Sum.inr x : Empty ⊕ Fin 18) = .inr 9 at hx
    simpa [Sum.inr.injEq] using hx
  have hdeg_eq : ∀ x : Fin 18, diamondChainGraph.degree (φ x) = diamondChainGraph.degree x := by
    intro x
    rw [diamondChainGraph_degree_eq (φ x), diamondChainGraph_degree_eq x]
    have hx09 : (φ x = 0 ∨ φ x = 9) ↔ (x = 0 ∨ x = 9) := by
      have hm : φ x ∈ ({φ 0, φ 9} : Set (Fin 18)) ↔ φ x ∈ ({0, 9} : Set (Fin 18)) := by
        rw [hpair09]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      constructor
      · intro h; rcases hm.mpr h with heq | heq
        · exact .inl (φ.injective heq)
        · exact .inr (φ.injective heq)
      · rintro (rfl | rfl) <;> [exact hm.mp (.inl rfl); exact hm.mp (.inr rfl)]
    simp only [hx09]
  have himg_eq_of_ne : ∀ {x : Fin 18}, x ≠ a → x ≠ b →
      (diamondChainGraph.neighborFinset x).image φ = diamondChainGraph.neighborFinset (φ x) := by
    intro x hxa hxb
    refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      rw [mem_neighborFinset] at hw ⊢
      refine hφ hw fun heq ↦ ?_
      rcases Sym2.eq_iff.mp heq with ⟨hxw, hyb⟩ | ⟨hxb', hwa⟩
      exacts [hxa hxw, hxb hxb']
    · rw [Finset.card_image_of_injective _ φ.injective,
        card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hdeg_eq x]
  have ha_sub : ((diamondChainGraph.neighborFinset a).erase b).image φ ⊂
      diamondChainGraph.neighborFinset (φ a) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hwb, hwa⟩ := Finset.mem_erase.mp hw
      rw [mem_neighborFinset] at hwa ⊢
      refine hφ hwa fun heq ↦ ?_
      rcases Sym2.eq_iff.mp heq with ⟨_, hyb⟩ | ⟨hwb', _⟩
      exacts [hwb hyb, hab.ne hwb']
    · have hcard := congrArg Finset.card heq
      rw [Finset.card_image_of_injective _ φ.injective,
        Finset.card_erase_of_mem ((diamondChainGraph.mem_neighborFinset a b).mpr hab),
        card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hdeg_eq a] at hcard
      have hpos : 0 < diamondChainGraph.degree a :=
        (diamondChainGraph.degree_pos_iff_exists_adj a).mpr ⟨b, hab⟩
      omega
  obtain ⟨y, hy_nbr, hy_not⟩ := Finset.exists_of_ssubset ha_sub
  obtain ⟨z, rfl⟩ := (Finite.injective_iff_bijective.mp φ.injective).2 y
  have hza : z ≠ a := fun h ↦ by
    subst h; exact diamondChainGraph.notMem_neighborFinset_self _ hy_nbr
  have hzb : z ≠ b := fun h ↦ by
    subst h; exact hnot ((diamondChainGraph.mem_neighborFinset _ _).mp hy_nbr)
  have hfa : φ a ∈ (diamondChainGraph.neighborFinset z).image φ := by
    rw [himg_eq_of_ne hza hzb, mem_neighborFinset]
    exact ((diamondChainGraph.mem_neighborFinset _ _).mp hy_nbr).symm
  obtain ⟨w, hw_nbr, hw_eq⟩ := Finset.mem_image.mp hfa
  have hwa : w = a := φ.injective hw_eq
  rw [hwa] at hw_nbr
  exact hy_not (Finset.mem_image_of_mem φ (Finset.mem_erase.mpr
    ⟨hzb, (diamondChainGraph.mem_neighborFinset a z).mpr
      ((diamondChainGraph.mem_neighborFinset z a).mp hw_nbr).symm⟩))

end LockingAndSelfStability

end SimpleGraph
