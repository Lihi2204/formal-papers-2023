module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Este Jaloveckas, Minh Tham Pham
   Nguyen, Lilly Palackal, Jeanette Miriam Lorenz, Hans Ehm, "Efficient learning of Sparse Pauli
   Lindblad models for fully connected qubit topology", arXiv:2311.11639 (v1),
   https://arxiv.org/abs/2311.11639v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11639.Defs
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Nine-Basis `{X, Y, Z}^{⊗ 2}` Edge Coverings, Four-Colorability, and Clique Obstructions

This module formalizes the constant-overhead `9`-basis `{X, Y, Z}^{⊗ 2}` edge-covering theory
from Section 3 (`sec:main_results`, lines 92–141) and the `K_N` (`N ≥ 5`) impossibility note in
Section 4 (`sec:discussion`, line 192) of Jaloveckas, Pham Nguyen, Palackal, Lorenz, and Ehm,
`arXiv:2311.11639v1`, under standard Lean axioms:

1. **Explicit `9 × 4` Pauli arrangement (`tableOnePauli`)**: the nine `4`-qubit measurement
   bases `B_1, …, B_9` (`table:9measbasis`, `fig:maxclique4`), proved to bijectively cover
   `{X, Y, Z}^{⊗ 2}` on every distinct column pair (`tableOnePauli_bijective_of_ne`), hence
   giving an exact `{X, Y, Z}^{⊗ 2}` edge covering of `K_4`
   (`exactlyCoversPauliPairsOnEdges_tableOnePauli`) and of every finite graph on at most `4`
   vertices (`exists_nine_pauliStrings_of_natCard_le_four`).
2. **Sharp `4`-colorability theorem and extension characterization**: pulling back
   `tableOnePauli` along any `4`-coloring proves that every `4`-colorable graph admits `9` Pauli
   strings bijectively covering `{X, Y, Z}^{⊗ 2}` on every edge
   (`exists_nine_pauliStrings_of_colorable_four`). Moreover, extending the four columns of
   `tableOnePauli` to an arbitrary graph `G` succeeds if and only if `G` is `4`-colorable
   (`exists_tableOne_extension_iff_colorable_four`).
3. **Bounded predecessor degree / `2`-degeneracy (`theorem_SIV_vandenBerg2023`)**: every graph
   admitting an ordering in which each vertex has at most `2` earlier neighbors (`2`-degenerate
   qubit topologies) is `3`-colorable, hence `4`-colorable, and therefore admits `9` Pauli
   strings bijectively covering `{X, Y, Z}^{⊗ 2}` on all edges (`theorem_SIV_vandenBerg2023`,
   `exists_nine_pauliStrings_of_isDegenerate`,
   `exists_nine_pauliStrings_of_linearOrder_predecessors`), while `K_4` witnesses that
   `4`-colorability is strictly less restrictive than `2`-degeneracy
   (`completeGraph_fin_four_colorable_not_isDegenerate_two`).
4. **Latin-square obstruction, `K_5`-freeness, and the `K_2 + C_5` counterexample**: any
   `9`-string `{X, Y, Z}^{⊗ 2}` edge covering induces a `2`-coloring of the common neighborhood
   of every edge (`exists_bool_coloring_commonNeighbors_of_edge`,
   `colorable_two_induce_commonNeighbors_of_edge`). This implies `G.CliqueFree 5`
   (`cliqueFree_five_of_exists_nine_pauliStrings`), rules out `9`-string coverings on `K_N` for
   all `N ≥ 5` (`not_exists_nine_pauliStrings_completeGraph`), and shows that the connected
   `7`-vertex join graph `counterexampleGraph` (`K_2 + C_5`) has `cliqueNum = 4` yet admits no
   `9`-string `{X, Y, Z}^{⊗ 2}` edge covering
   (`not_exists_nine_singlePauliCoversEdges_counterexampleGraph`).

## Main declarations

* `Papers.arxiv_2311_11639.tableOnePauli`: the explicit `9 × 4` non-identity Pauli table.
* `Papers.arxiv_2311_11639.tableOnePauli_bijective_of_ne`,
  `Papers.arxiv_2311_11639.exactlyCoversPauliPairsOnEdges_tableOnePauli`: exact edge covering
  on `SimpleGraph.completeGraph (Fin 4)`.
* `Papers.arxiv_2311_11639.exists_nine_pauliStrings_of_colorable_four`: sharp `4`-colorable
  reformulation of the `9`-basis edge-covering theorem.
* `Papers.arxiv_2311_11639.exists_tableOne_extension_iff_colorable_four`: exact equivalence
  between row-wise column extensions of `tableOnePauli` and `G.Colorable 4`.
* `Papers.arxiv_2311_11639.theorem_SIV_vandenBerg2023`,
  `Papers.arxiv_2311_11639.exists_nine_pauliStrings_of_isDegenerate`,
  `Papers.arxiv_2311_11639.exists_nine_pauliStrings_of_linearOrder_predecessors`: `9`-basis
  edge coverings for `2`-degenerate / predecessor-bounded qubit topologies.
* `Papers.arxiv_2311_11639.cliqueFree_five_of_exists_nine_pauliStrings`,
  `Papers.arxiv_2311_11639.not_exists_nine_pauliStrings_completeGraph`: `K_5`-freeness
  necessity and impossibility of `9`-basis coverings on `K_N` for `N ≥ 5`.
* `Papers.arxiv_2311_11639.counterexampleGraph`: the `7`-vertex connected join `K_2 + C_5`
  with `cliqueNum = 4` and no `9`-string `{X, Y, Z}^{⊗ 2}` edge covering.

## Source correspondence

* `main.tex`, lines 96–101 (`theorem:SIV vandenBerg2023`):
  bounded-predecessor `9`-basis theorem and strict relaxation on `K_4`.
* `main.tex`, lines 103–139 (`theorem:reformulation SIV`,
  `fig:maxclique4`, `table:9measbasis`): `9 × 4` basis table and extension argument.
* `main.tex`, line 192 (`sec:discussion`): insufficiency of `9`
  measurement bases for `K_N` when `N ≥ 5`.

## Formalization Notes

In `main.tex`, lines 103–106 (`theorem:reformulation SIV`), the
hypothesis is stated in terms of maximum clique size at most `4` (`G.cliqueNum ≤ 4`), and
line 138 asserts that the four columns of `table:9measbasis` extend to all vertices of `G`
using the same row-wise pattern. As proved in `exists_tableOne_extension_iff_colorable_four`,
extending the four columns of `tableOnePauli` to `G` is equivalent to `G.Colorable 4`.
Moreover, `counterexampleGraph` (`K_2 + C_5` on `Fin 7`) is connected, `K_5`-free, and has
`cliqueNum = 4`, yet admits no `9`-string `{X, Y, Z}^{⊗ 2}` edge covering at all. Replacing
`cliqueNum ≤ 4` by `G.Colorable 4` yields the sharp repair
(`exists_nine_pauliStrings_of_colorable_four`), subsuming both `2`-degenerate graphs and `K_4`.
-/

public section

namespace Papers.arxiv_2311_11639

/-! ### Explicit `9 × 4` Pauli basis arrangement on `K_4` -/

/-- Explicit `9 × 4` arrangement of non-identity Pauli bases `{X, Y, Z}` whose `9` rows give
four-qubit measurement strings bijectively covering `{X, Y, Z}^{⊗ 2}` on every pair of distinct
columns. -/
def tableOnePauli : Fin 9 → Fin 4 → NonIdPauli
  | 0, 0 => .X | 0, 1 => .X | 0, 2 => .X | 0, 3 => .X
  | 1, 0 => .X | 1, 1 => .Y | 1, 2 => .Y | 1, 3 => .Y
  | 2, 0 => .X | 2, 1 => .Z | 2, 2 => .Z | 2, 3 => .Z
  | 3, 0 => .Y | 3, 1 => .X | 3, 2 => .Z | 3, 3 => .Y
  | 4, 0 => .Y | 4, 1 => .Y | 4, 2 => .X | 4, 3 => .Z
  | 5, 0 => .Y | 5, 1 => .Z | 5, 2 => .Y | 5, 3 => .X
  | 6, 0 => .Z | 6, 1 => .X | 6, 2 => .Y | 6, 3 => .Z
  | 7, 0 => .Z | 7, 1 => .Y | 7, 2 => .Z | 7, 3 => .X
  | 8, 0 => .Z | 8, 1 => .Z | 8, 2 => .X | 8, 3 => .Y

/-- Explicit formula for `tableOnePauli` on each row `k : Fin 9` and column `c : Fin 4`. -/
lemma tableOnePauli_def (k : Fin 9) (c : Fin 4) :
    tableOnePauli k c =
      match k, c with
      | 0, _ => .X
      | 1, 0 => .X | 1, 1 => .Y | 1, 2 => .Y | 1, 3 => .Y
      | 2, 0 => .X | 2, 1 => .Z | 2, 2 => .Z | 2, 3 => .Z
      | 3, 0 => .Y | 3, 1 => .X | 3, 2 => .Z | 3, 3 => .Y
      | 4, 0 => .Y | 4, 1 => .Y | 4, 2 => .X | 4, 3 => .Z
      | 5, 0 => .Y | 5, 1 => .Z | 5, 2 => .Y | 5, 3 => .X
      | 6, 0 => .Z | 6, 1 => .X | 6, 2 => .Y | 6, 3 => .Z
      | 7, 0 => .Z | 7, 1 => .Y | 7, 2 => .Z | 7, 3 => .X
      | 8, 0 => .Z | 8, 1 => .Z | 8, 2 => .X | 8, 3 => .Y := by
  fin_cases k <;> fin_cases c <;> rfl

private lemma tableOnePauli_injective_of_ne :
    ∀ c₁ c₂ : Fin 4, c₁ ≠ c₂ →
      ∀ k₁ k₂ : Fin 9,
        (tableOnePauli k₁ c₁, tableOnePauli k₁ c₂) =
          (tableOnePauli k₂ c₁, tableOnePauli k₂ c₂) → k₁ = k₂ := by
  decide

/-- For any two distinct columns `c₁ ≠ c₂` of `tableOnePauli`, the `9` rows bijectively
enumerate all `9` pairs in `NonIdPauli × NonIdPauli`. -/
theorem tableOnePauli_bijective_of_ne {c₁ c₂ : Fin 4} (hne : c₁ ≠ c₂) :
    Function.Bijective (fun k : Fin 9 ↦ (tableOnePauli k c₁, tableOnePauli k c₂)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
  exact fun k₁ k₂ hk ↦ tableOnePauli_injective_of_ne c₁ c₂ hne k₁ k₂ hk

/-- The `9 × 4` arrangement `tableOnePauli` bijectively covers `{X, Y, Z}^{⊗ 2}` on every edge
of the complete graph `K_4`. -/
theorem exactlyCoversPauliPairsOnEdges_tableOnePauli :
    ExactlyCoversPauliPairsOnEdges (SimpleGraph.completeGraph (Fin 4)) tableOnePauli := by
  rw [exactlyCoversPauliPairsOnEdges_iff]
  exact fun _ _ hadj ↦ tableOnePauli_bijective_of_ne hadj

/-- Promoting `tableOnePauli` to `SinglePauli` gives an exact `{X, Y, Z}^{⊗ 2}` edge covering
of `K_4`. -/
theorem singlePauliExactlyCoversEdges_tableOnePauli :
    SinglePauliExactlyCoversEdges (SimpleGraph.completeGraph (Fin 4))
      (fun k c ↦ (tableOnePauli k c).toSinglePauli) :=
  exactlyCoversPauliPairsOnEdges_tableOnePauli.singlePauliExactlyCoversEdges

/-! ### Four-colorable qubit topologies and column-extension characterization -/

/-- Pulling back `tableOnePauli` along a `Fin 4` vertex coloring of `G` yields `9` non-identity
Pauli strings bijectively covering `{X, Y, Z}^{⊗ 2}` on every edge of `G`. -/
theorem exactlyCoversPauliPairsOnEdges_tableOne_comp_coloring {V : Type*} {G : SimpleGraph V}
    (C : G.Coloring (Fin 4)) :
    ExactlyCoversPauliPairsOnEdges G (fun k v ↦ tableOnePauli k (C v)) :=
  exactlyCoversPauliPairsOnEdges_tableOnePauli.comap C

/-- Sharp `4`-colorability theorem: every `4`-colorable graph `G` admits `9` non-identity Pauli
strings bijectively covering `{X, Y, Z}^{⊗ 2}` on every edge of `G`. -/
theorem exists_nine_pauliStrings_of_colorable_four {V : Type*} (G : SimpleGraph V)
    (hcol : G.Colorable 4) :
    ∃ B : Fin 9 → V → NonIdPauli, ExactlyCoversPauliPairsOnEdges G B := by
  let C : G.Coloring (Fin 4) := hcol.toColoring (by simp)
  exact ⟨fun k v ↦ tableOnePauli k (C v),
    exactlyCoversPauliPairsOnEdges_tableOne_comp_coloring C⟩

/-- `SinglePauli` formulation of the `4`-colorable `9`-basis exact edge-covering theorem. -/
theorem exists_nine_singlePauliExactlyCoversEdges_of_colorable_four {V : Type*}
    (G : SimpleGraph V) (hcol : G.Colorable 4) :
    ∃ B : Fin 9 → V → SinglePauli, SinglePauliExactlyCoversEdges G B := by
  obtain ⟨B, hB⟩ := exists_nine_pauliStrings_of_colorable_four G hcol
  exact ⟨fun k v ↦ (B k v).toSinglePauli, hB.singlePauliExactlyCoversEdges⟩

/-- `SinglePauliCoversEdges` corollary for `4`-colorable qubit topologies. -/
theorem exists_nine_singlePauliCoversEdges_of_colorable_four {V : Type*} (G : SimpleGraph V)
    (hcol : G.Colorable 4) :
    ∃ B : Fin 9 → V → SinglePauli, SinglePauliCoversEdges G B := by
  obtain ⟨B, hB⟩ := exists_nine_pauliStrings_of_colorable_four G hcol
  exact ⟨fun k v ↦ (B k v).toSinglePauli, hB.coversPauliPairsOnEdges.singlePauliCoversEdges⟩

/-- Every finite graph on at most `4` vertices is `4`-colorable and therefore admits `9` Pauli
strings bijectively covering `{X, Y, Z}^{⊗ 2}` on every edge, obtained by restricting the four
columns of `tableOnePauli`. -/
theorem exists_nine_pauliStrings_of_natCard_le_four {V : Type*} [Finite V] (G : SimpleGraph V)
    (hcard : Nat.card V ≤ 4) :
    ∃ B : Fin 9 → V → NonIdPauli, ExactlyCoversPauliPairsOnEdges G B := by
  let _ := Fintype.ofFinite V
  have hcard' : Fintype.card V ≤ 4 := by simpa [Nat.card_eq_fintype_card] using hcard
  exact exists_nine_pauliStrings_of_colorable_four G
    (SimpleGraph.Colorable.mono hcard' (SimpleGraph.colorable_of_fintype G))

/-- Restricting to any finite vertex subset `s ⊆ V` of size `s.ncard ≤ 4` (such as a clique of
size at most `4` inside a larger graph `G`) yields `9` Pauli strings bijectively covering
`{X, Y, Z}^{⊗ 2}` on every induced edge of `G.induce s`. -/
theorem exists_nine_pauliStrings_induce_of_ncard_le_four {V : Type*} (G : SimpleGraph V)
    {s : Set V} (hs : s.Finite) (hcard : s.ncard ≤ 4) :
    ∃ B : Fin 9 → s → NonIdPauli, ExactlyCoversPauliPairsOnEdges (G.induce s) B := by
  have _ : Finite s := hs.to_subtype
  exact exists_nine_pauliStrings_of_natCard_le_four (G.induce s) hcard

/-- Assigning each vertex `v` of `G` one of the four column patterns of `tableOnePauli` covers
`{X, Y, Z}^{⊗ 2}` on every edge of `G` if and only if `G` is `4`-colorable. -/
theorem exists_tableOne_covers_iff_colorable_four {V : Type*} (G : SimpleGraph V) :
    (∃ col : V → Fin 4, CoversPauliPairsOnEdges G (fun k v ↦ tableOnePauli k (col v))) ↔
      G.Colorable 4 := by
  constructor
  · rintro ⟨col, hcov⟩
    rw [coversPauliPairsOnEdges_iff] at hcov
    let C : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk col fun {u v} hadj heq ↦ by
      obtain ⟨k, hk⟩ := hcov hadj (.X, .Y)
      have hx : tableOnePauli k (col v) = .X := by
        simpa [heq] using congrArg Prod.fst hk
      have hy : tableOnePauli k (col v) = .Y := congrArg Prod.snd hk
      exact NonIdPauli.noConfusion (hx.symm.trans hy)
    simpa using C.colorable
  · intro hcol
    let C : G.Coloring (Fin 4) := hcol.toColoring (by simp)
    exact ⟨C, (exactlyCoversPauliPairsOnEdges_tableOne_comp_coloring C).coversPauliPairsOnEdges⟩

/-- Assigning each vertex `v` of `G` one of the four column patterns of `tableOnePauli`
bijectively covers `{X, Y, Z}^{⊗ 2}` on every edge of `G` iff `G` is `4`-colorable. -/
theorem exists_tableOne_extension_iff_colorable_four {V : Type*} (G : SimpleGraph V) :
    (∃ col : V → Fin 4,
      ExactlyCoversPauliPairsOnEdges G (fun k v ↦ tableOnePauli k (col v))) ↔
      G.Colorable 4 := by
  rw [← exists_tableOne_covers_iff_colorable_four]
  exact exists_congr fun _ ↦ exactlyCoversPauliPairsOnEdges_iff_covers (by simp)

/-! ### Bounded predecessor degree and `2`-degenerate qubit topologies -/

/-- If the vertices of `G` admit a `2`-degeneracy ordering `ord : Fin n ≃ V` (each vertex is
preceded by at most `2` adjacent vertices), then `G` admits `9` non-identity Pauli strings
bijectively covering `{X, Y, Z}^{⊗ 2}` on every edge. -/
theorem theorem_SIV_vandenBerg2023 {V : Type*} (G : SimpleGraph V) {n : ℕ} {ord : Fin n ≃ V}
    (hord : G.IsDegeneracyOrdering 2 ord) :
    ∃ B : Fin 9 → V → NonIdPauli, ExactlyCoversPauliPairsOnEdges G B :=
  exists_nine_pauliStrings_of_colorable_four G
    (SimpleGraph.Colorable.mono (by decide : 3 ≤ 4) hord.colorable)

/-- `SinglePauli` exact-covering corollary of `theorem_SIV_vandenBerg2023`. -/
theorem theorem_SIV_vandenBerg2023_singlePauli {V : Type*} (G : SimpleGraph V) {n : ℕ}
    {ord : Fin n ≃ V} (hord : G.IsDegeneracyOrdering 2 ord) :
    ∃ B : Fin 9 → V → SinglePauli, SinglePauliExactlyCoversEdges G B := by
  obtain ⟨B, hB⟩ := theorem_SIV_vandenBerg2023 G hord
  exact ⟨fun k v ↦ (B k v).toSinglePauli, hB.singlePauliExactlyCoversEdges⟩

/-- Every `2`-degenerate graph admits `9` non-identity Pauli strings bijectively covering
`{X, Y, Z}^{⊗ 2}` on every edge. -/
theorem exists_nine_pauliStrings_of_isDegenerate {V : Type*} (G : SimpleGraph V)
    (hdeg : G.IsDegenerate 2) :
    ∃ B : Fin 9 → V → NonIdPauli, ExactlyCoversPauliPairsOnEdges G B := by
  obtain ⟨ord, hord⟩ := SimpleGraph.isDegenerate_iff.mp hdeg
  exact theorem_SIV_vandenBerg2023 G hord

/-- On any finite linearly ordered vertex type `V`, if every vertex `v` has at most `d` strictly
smaller neighbors `{u : V | u < v ∧ G.Adj u v}`, then `G` is `d`-degenerate. -/
theorem isDegenerate_of_linearOrder_predecessors {V : Type*} [Finite V] [LinearOrder V]
    (G : SimpleGraph V) {d : ℕ} (hpred : ∀ v : V, {u : V | u < v ∧ G.Adj u v}.ncard ≤ d) :
    G.IsDegenerate d := by
  let _ := Fintype.ofFinite V
  let iso := (Finset.univ : Finset V).orderIsoOfFin (Finset.card_univ (α := V))
  let ord : Fin (Fintype.card V) ≃ V :=
    { toFun := fun i ↦ (iso i : V)
      invFun := fun v ↦ iso.symm ⟨v, Finset.mem_univ v⟩
      left_inv := fun i ↦ by simp
      right_inv := fun v ↦ by simp }
  have hlt : ∀ j i : Fin (Fintype.card V), j < i ↔ ord j < ord i :=
    fun j i ↦ (iso.lt_iff_lt (x := j) (y := i)).symm
  have hord : G.IsDegeneracyOrdering d ord := by
    rw [SimpleGraph.isDegeneracyOrdering_iff]
    intro i
    have himg :
        ord '' {j : Fin (Fintype.card V) | j < i ∧ G.Adj (ord j) (ord i)} =
          {u : V | u < ord i ∧ G.Adj u (ord i)} := by
      ext u
      refine ⟨?_, ?_⟩
      · rintro ⟨j, ⟨hji, hadj⟩, rfl⟩
        exact ⟨(hlt j i).mp hji, hadj⟩
      · rintro ⟨hu, hadj⟩
        refine ⟨ord.symm u, ⟨?_, ?_⟩, ord.apply_symm_apply u⟩
        · rw [hlt, ord.apply_symm_apply]; exact hu
        · simpa [ord.apply_symm_apply] using hadj
    calc
      ({j : Fin (Fintype.card V) | j < i ∧ G.Adj (ord j) (ord i)} : Set _).ncard
        = (ord '' {j : Fin (Fintype.card V) | j < i ∧ G.Adj (ord j) (ord i)}).ncard :=
          (Set.ncard_image_of_injective _ ord.injective).symm
      _ = {u : V | u < ord i ∧ G.Adj u (ord i)}.ncard := by rw [himg]
      _ ≤ d := hpred (ord i)
  exact SimpleGraph.isDegenerate_iff_exists_equiv_fin.mpr ⟨Fintype.card V, ord, hord⟩

/-- Linear-order predecessor formulation of `theorem_SIV_vandenBerg2023`: on a finite linearly
ordered vertex set `V`, if every vertex has at most `2` adjacent predecessors, then `G` admits
`9` Pauli strings bijectively covering `{X, Y, Z}^{⊗ 2}` on every edge. -/
theorem exists_nine_pauliStrings_of_linearOrder_predecessors {V : Type*} [Finite V]
    [LinearOrder V] (G : SimpleGraph V)
    (hpred : ∀ v : V, {u : V | u < v ∧ G.Adj u v}.ncard ≤ 2) :
    ∃ B : Fin 9 → V → NonIdPauli, ExactlyCoversPauliPairsOnEdges G B :=
  exists_nine_pauliStrings_of_isDegenerate G (isDegenerate_of_linearOrder_predecessors G hpred)

/-- The complete graph `K_4` is `4`-colorable (so `9` Pauli strings suffice) yet is not
`2`-degenerate, witnessing that `4`-colorability is strictly less restrictive than the
`2`-degeneracy hypothesis of `theorem_SIV_vandenBerg2023`. -/
theorem completeGraph_fin_four_colorable_not_isDegenerate_two :
    (SimpleGraph.completeGraph (Fin 4)).Colorable 4 ∧
      ¬ (SimpleGraph.completeGraph (Fin 4)).IsDegenerate 2 :=
  ⟨SimpleGraph.colorable_of_fintype (SimpleGraph.completeGraph (Fin 4)),
    SimpleGraph.degeneracy_witness_completeGraph_fin_four.2.2.1⟩

/-! ### `3 × 3` Latin-square dichotomy, common-neighborhood bicoloring, and `K_5`-freeness -/

/-- Diagonal dichotomy for `3 × 3` Latin squares: if `f : Fin 3 × Fin 3 → Fin 3` is injective
along every row and along every column, then the symbol `f (0, 0)` either occupies the entire
main diagonal `{(0, 0), (1, 1), (2, 2)}` or occupies `{(0, 0), (1, 2), (2, 1)}`. -/
private lemma latinSquare_fin_three_diag_dichotomy {f : Fin 3 × Fin 3 → Fin 3}
    (hrow : ∀ x : Fin 3, Function.Injective (fun y : Fin 3 ↦ f (x, y)))
    (hcol : ∀ y : Fin 3, Function.Injective (fun x : Fin 3 ↦ f (x, y))) :
    (f (0, 0) = f (1, 1) ∧ f (0, 0) = f (2, 2)) ∨
      (f (0, 0) = f (1, 2) ∧ f (0, 0) = f (2, 1)) := by
  obtain ⟨y₁, hy₁⟩ := Finite.surjective_of_injective (hrow 1) (f (0, 0))
  obtain ⟨y₂, hy₂⟩ := Finite.surjective_of_injective (hrow 2) (f (0, 0))
  have hy₁_ne0 : y₁ ≠ 0 := fun h ↦ absurd (hcol 0 (h ▸ hy₁)) (by decide)
  have hy₂_ne0 : y₂ ≠ 0 := fun h ↦ absurd (hcol 0 (h ▸ hy₂)) (by decide)
  fin_cases y₁
  · exact absurd rfl hy₁_ne0
  · left
    have hy₂_ne1 : y₂ ≠ 1 := fun h ↦
      absurd (hcol 1 ((h ▸ hy₂).trans hy₁.symm)) (by decide)
    fin_cases y₂
    · exact absurd rfl hy₂_ne0
    · exact absurd rfl hy₂_ne1
    · exact ⟨hy₁.symm, hy₂.symm⟩
  · right
    have hy₂_ne2 : y₂ ≠ 2 := fun h ↦
      absurd (hcol 2 ((h ▸ hy₂).trans hy₁.symm)) (by decide)
    fin_cases y₂
    · exact absurd rfl hy₂_ne0
    · exact ⟨hy₁.symm, hy₂.symm⟩
    · exact absurd rfl hy₂_ne2

/-- Common-neighborhood `Bool`-coloring obstruction for `9`-basis `{X, Y, Z}^{⊗ 2}` coverings:
if `B : Fin 9 → V → NonIdPauli` bijectively covers `{X, Y, Z}^{⊗ 2}` on every edge of `G` and
`G.Adj u₁ u₂`, then there exists `side : V → Bool` taking opposite values on any two adjacent
common neighbors of `u₁` and `u₂`. -/
theorem exists_bool_coloring_commonNeighbors_of_edge {V : Type*} {G : SimpleGraph V}
    {B : Fin 9 → V → NonIdPauli} (hB : ExactlyCoversPauliPairsOnEdges G B)
    {u₁ u₂ : V} (hu : G.Adj u₁ u₂) :
    ∃ side : V → Bool, ∀ ⦃w₁ w₂ : V⦄,
      G.Adj u₁ w₁ → G.Adj u₂ w₁ → G.Adj u₁ w₂ → G.Adj u₂ w₂ → G.Adj w₁ w₂ →
        side w₁ ≠ side w₂ := by
  have hB' := exactlyCoversPauliPairsOnEdges_iff.mp hB
  let pairEquiv : Fin 9 ≃ Fin 3 × Fin 3 :=
    (Equiv.ofBijective (fun k : Fin 9 ↦ (B k u₁, B k u₂)) (hB' hu)).trans
      (finThreeEquivNonIdPauli.symm.prodCongr finThreeEquivNonIdPauli.symm)
  let idx : Fin 3 × Fin 3 ≃ Fin 9 := pairEquiv.symm
  have hidx₁ : ∀ p : Fin 3 × Fin 3, B (idx p) u₁ = finThreeEquivNonIdPauli p.1 := by
    intro p
    have hp1 : finThreeEquivNonIdPauli.symm (B (idx p) u₁) = p.1 :=
      congrArg Prod.fst (pairEquiv.apply_symm_apply p)
    exact (finThreeEquivNonIdPauli.apply_symm_apply _).symm.trans
      (congrArg finThreeEquivNonIdPauli hp1)
  have hidx₂ : ∀ p : Fin 3 × Fin 3, B (idx p) u₂ = finThreeEquivNonIdPauli p.2 := by
    intro p
    have hp2 : finThreeEquivNonIdPauli.symm (B (idx p) u₂) = p.2 :=
      congrArg Prod.snd (pairEquiv.apply_symm_apply p)
    exact (finThreeEquivNonIdPauli.apply_symm_apply _).symm.trans
      (congrArg finThreeEquivNonIdPauli hp2)
  let sq (w : V) (p : Fin 3 × Fin 3) : Fin 3 := finThreeEquivNonIdPauli.symm (B (idx p) w)
  have hsq_latin : ∀ {w : V}, G.Adj u₁ w → G.Adj u₂ w →
      (sq w (0, 0) = sq w (1, 1) ∧ sq w (0, 0) = sq w (2, 2)) ∨
        (sq w (0, 0) = sq w (1, 2) ∧ sq w (0, 0) = sq w (2, 1)) := by
    intro w hw₁ hw₂
    apply latinSquare_fin_three_diag_dichotomy
    · intro x y₁ y₂ hy
      have hBw : B (idx (x, y₁)) w = B (idx (x, y₂)) w :=
        finThreeEquivNonIdPauli.symm.injective hy
      have hBu₁ : B (idx (x, y₁)) u₁ = B (idx (x, y₂)) u₁ := by
        rw [hidx₁ (x, y₁), hidx₁ (x, y₂)]
      have hk : idx (x, y₁) = idx (x, y₂) :=
        (hB' hw₁).injective (Prod.ext hBu₁ hBw)
      exact congrArg Prod.snd (idx.injective hk)
    · intro y x₁ x₂ hx
      have hBw : B (idx (x₁, y)) w = B (idx (x₂, y)) w :=
        finThreeEquivNonIdPauli.symm.injective hx
      have hBu₂ : B (idx (x₁, y)) u₂ = B (idx (x₂, y)) u₂ := by
        rw [hidx₂ (x₁, y), hidx₂ (x₂, y)]
      have hk : idx (x₁, y) = idx (x₂, y) :=
        (hB' hw₂).injective (Prod.ext hBu₂ hBw)
      exact congrArg Prod.fst (idx.injective hk)
  refine ⟨fun w ↦ decide (sq w (0, 0) = sq w (1, 1)), ?_⟩
  intro w₁ w₂ hw₁₁ hw₁₂ hw₂₁ hw₂₂ hw₁₂_adj heq
  have horth : Function.Injective (fun p : Fin 3 × Fin 3 ↦ (sq w₁ p, sq w₂ p)) := by
    intro p₁ p₂ hp
    have hBw₁ : B (idx p₁) w₁ = B (idx p₂) w₁ :=
      finThreeEquivNonIdPauli.symm.injective (congrArg Prod.fst hp)
    have hBw₂ : B (idx p₁) w₂ = B (idx p₂) w₂ :=
      finThreeEquivNonIdPauli.symm.injective (congrArg Prod.snd hp)
    exact idx.injective ((hB' hw₁₂_adj).injective (Prod.ext hBw₁ hBw₂))
  by_cases h₁ : sq w₁ (0, 0) = sq w₁ (1, 1)
  · have h₂ : sq w₂ (0, 0) = sq w₂ (1, 1) := by simpa [h₁] using heq.symm
    have h00_11 : ((0 : Fin 3), (0 : Fin 3)) = (1, 1) := horth (Prod.ext h₁ h₂)
    exact absurd (congrArg Prod.fst h00_11) (by decide)
  · have h₂_ne : sq w₂ (0, 0) ≠ sq w₂ (1, 1) := fun h₂ ↦ by simp [h₁, h₂] at heq
    have hd₁ : sq w₁ (0, 0) = sq w₁ (1, 2) :=
      (hsq_latin hw₁₁ hw₁₂).elim (fun h ↦ absurd h.1 h₁) And.left
    have hd₂ : sq w₂ (0, 0) = sq w₂ (1, 2) :=
      (hsq_latin hw₂₁ hw₂₂).elim (fun h ↦ absurd h.1 h₂_ne) And.left
    have h00_12 : ((0 : Fin 3), (0 : Fin 3)) = (1, 2) := horth (Prod.ext hd₁ hd₂)
    exact absurd (congrArg Prod.fst h00_12) (by decide)

/-- In any graph `G` admitting `9` Pauli strings that cover `{X, Y, Z}^{⊗ 2}` on every edge, the
subgraph induced on the common neighborhood `{w : V | G.Adj u₁ w ∧ G.Adj u₂ w}` of any edge
`G.Adj u₁ u₂` is `2`-colorable. -/
theorem colorable_two_induce_commonNeighbors_of_edge {V : Type*} {G : SimpleGraph V}
    {B : Fin 9 → V → NonIdPauli} (hB : ExactlyCoversPauliPairsOnEdges G B)
    {u₁ u₂ : V} (hu : G.Adj u₁ u₂) :
    (G.induce {w : V | G.Adj u₁ w ∧ G.Adj u₂ w}).Colorable 2 := by
  obtain ⟨side, hside⟩ := exists_bool_coloring_commonNeighbors_of_edge hB hu
  let C : (G.induce {w : V | G.Adj u₁ w ∧ G.Adj u₂ w}).Coloring Bool :=
    SimpleGraph.Coloring.mk (fun w ↦ side w.1) fun {w₁ w₂} hadj ↦
      hside w₁.2.1 w₁.2.2 w₂.2.1 w₂.2.2 hadj
  simpa using C.colorable

/-- Any graph admitting `9` non-identity Pauli strings that bijectively cover `{X, Y, Z}^{⊗ 2}`
on every edge is `K_5`-free (`G.CliqueFree 5`). -/
theorem cliqueFree_five_of_exactlyCoversPauliPairsOnEdges {V : Type*} {G : SimpleGraph V}
    {B : Fin 9 → V → NonIdPauli} (hB : ExactlyCoversPauliPairsOnEdges G B) :
    G.CliqueFree 5 := by
  by_contra hnot
  let emb : SimpleGraph.completeGraph (Fin 5) ↪g G :=
    SimpleGraph.topEmbeddingOfNotCliqueFree hnot
  have hB₅ : ExactlyCoversPauliPairsOnEdges (SimpleGraph.completeGraph (Fin 5))
      (fun k i ↦ B k (emb i)) := hB.comap emb.toHom
  obtain ⟨side, hside⟩ :=
    exists_bool_coloring_commonNeighbors_of_edge hB₅
      (by decide : (SimpleGraph.completeGraph (Fin 5)).Adj 0 1)
  have h23 : side 2 ≠ side 3 :=
    hside (by decide) (by decide) (by decide) (by decide) (by decide)
  have h24 : side 2 ≠ side 4 :=
    hside (by decide) (by decide) (by decide) (by decide) (by decide)
  have h34 : side 3 ≠ side 4 :=
    hside (by decide) (by decide) (by decide) (by decide) (by decide)
  cases hb2 : side 2 <;> cases hb3 : side 3 <;> cases hb4 : side 4 <;> simp_all

/-- Necessary clique condition: if `9` `SinglePauli` strings cover `{X, Y, Z}^{⊗ 2}` on every
edge of `G`, then `G` contains no `5`-clique (`G.CliqueFree 5`). -/
theorem cliqueFree_five_of_exists_nine_pauliStrings {V : Type*} {G : SimpleGraph V}
    (h : ∃ B : Fin 9 → V → SinglePauli, SinglePauliCoversEdges G B) :
    G.CliqueFree 5 := by
  obtain ⟨B, hB⟩ := (exists_nine_singlePauliCoversEdges_iff G).mp h
  exact cliqueFree_five_of_exactlyCoversPauliPairsOnEdges hB

/-- Consequently, any graph admitting `9` Pauli strings covering `{X, Y, Z}^{⊗ 2}` on every edge
has clique number `G.cliqueNum ≤ 4`. -/
theorem cliqueNum_le_four_of_exists_nine_pauliStrings {V : Type*} {G : SimpleGraph V}
    (h : ∃ B : Fin 9 → V → SinglePauli, SinglePauliCoversEdges G B) :
    G.cliqueNum ≤ 4 := by
  have hcf : G.CliqueFree 5 := cliqueFree_five_of_exists_nine_pauliStrings h
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  by_contra hgt
  exact (hcf.mono (by omega : 5 ≤ G.cliqueNum)) s hs

/-- Impossibility of `9` measurement bases on `K_N` for `N ≥ 5`: on a fully connected `N`-qubit
topology with `5 ≤ N`, no family of `9` Pauli strings covers `{X, Y, Z}^{⊗ 2}` on every edge. -/
theorem not_exists_nine_pauliStrings_completeGraph {N : ℕ} (hN : 5 ≤ N) :
    ¬ ∃ B : Fin 9 → Fin N → SinglePauli,
      SinglePauliCoversEdges (SimpleGraph.completeGraph (Fin N)) B := by
  intro h
  have hcf := cliqueFree_five_of_exists_nine_pauliStrings h
  let emb : SimpleGraph.completeGraph (Fin 5) ↪g SimpleGraph.completeGraph (Fin N) :=
    SimpleGraph.Embedding.completeGraph (Fin.castLEEmb hN)
  exact emb.isContained.not_cliqueFree hcf

/-- `NonIdPauli` exact-covering version of `not_exists_nine_pauliStrings_completeGraph` for
`5 ≤ N`. -/
theorem not_exists_nine_nonIdPauliStrings_completeGraph {N : ℕ} (hN : 5 ≤ N) :
    ¬ ∃ B : Fin 9 → Fin N → NonIdPauli,
      ExactlyCoversPauliPairsOnEdges (SimpleGraph.completeGraph (Fin N)) B := by
  rw [← exists_nine_singlePauliCoversEdges_iff]
  exact not_exists_nine_pauliStrings_completeGraph hN

/-! ### Seven-vertex counterexample `K_2 + C_5` (`cliqueNum = 4`, no `9`-basis covering) -/

/-- Boolean adjacency function for the `7`-vertex join graph `K_2 + C_5` on `Fin 7`: vertices
`0, 1` form an apex edge adjacent to every other vertex, and vertices `2, 3, 4, 5, 6` form the
`5`-cycle `2 - 3 - 4 - 5 - 6 - 2`. -/
@[expose] def counterexampleAdjBool (u v : Fin 7) : Bool :=
  u != v &&
    (u.val < 2 || v.val < 2 ||
      match u.val, v.val with
      | 2, 3 | 3, 2 | 3, 4 | 4, 3 | 4, 5 | 5, 4 | 5, 6 | 6, 5 | 6, 2 | 2, 6 => true
      | _, _ => false)

/-- The `7`-vertex connected join graph `K_2 + C_5` on `Fin 7`, in which vertices `0, 1` form an
apex edge adjacent to every other vertex and vertices `2, 3, 4, 5, 6` form the `5`-cycle
`2 - 3 - 4 - 5 - 6 - 2`. -/
@[expose] def counterexampleGraph : SimpleGraph (Fin 7) where
  Adj u v := counterexampleAdjBool u v = true
  symm := ⟨(by decide :
    ∀ u v : Fin 7, counterexampleAdjBool u v = true → counterexampleAdjBool v u = true)⟩
  loopless := ⟨(by decide : ∀ v : Fin 7, ¬ counterexampleAdjBool v v = true)⟩

/-- Decidability of adjacency in `counterexampleGraph`. -/
instance instDecidableRelCounterexampleGraphAdj : DecidableRel counterexampleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (counterexampleAdjBool u v = true))

/-- Explicit characterization of adjacency in `counterexampleGraph` (`K_2 + C_5`). -/
lemma counterexampleGraph_adj_iff (u v : Fin 7) :
    counterexampleGraph.Adj u v ↔
      u ≠ v ∧
        (u.val < 2 ∨ v.val < 2 ∨
          (u, v) = (2, 3) ∨ (u, v) = (3, 2) ∨
          (u, v) = (3, 4) ∨ (u, v) = (4, 3) ∨
          (u, v) = (4, 5) ∨ (u, v) = (5, 4) ∨
          (u, v) = (5, 6) ∨ (u, v) = (6, 5) ∨
          (u, v) = (6, 2) ∨ (u, v) = (2, 6)) := by
  revert u v
  decide

/-- `counterexampleGraph` (`K_2 + C_5`) is connected. -/
theorem counterexampleGraph_connected : counterexampleGraph.Connected := by
  have h0 : ∀ v : Fin 7, counterexampleGraph.Reachable 0 v := by
    intro v
    by_cases hv : (0 : Fin 7) = v
    · subst hv; exact SimpleGraph.Reachable.rfl
    · have hadj : counterexampleGraph.Adj 0 v := by revert v hv; decide
      exact hadj.reachable
  exact ⟨fun u w ↦ (h0 u).symm.trans (h0 w)⟩

private lemma counterexampleGraph_no_cycle_triangle :
    ∀ a b c : Fin 7,
      ¬ a.val < 2 → ¬ b.val < 2 → ¬ c.val < 2 →
        counterexampleGraph.Adj a b → counterexampleGraph.Adj b c →
          ¬ counterexampleGraph.Adj a c := by
  decide

private lemma counterexampleGraph_card_le_four_of_isClique {s : Finset (Fin 7)}
    (hs : counterexampleGraph.IsClique s) : s.card ≤ 4 := by
  let s₁ : Finset (Fin 7) := s.filter fun v : Fin 7 ↦ v.val < 2
  let s₂ : Finset (Fin 7) := s.filter fun v : Fin 7 ↦ ¬ v.val < 2
  have hsub : s ⊆ s₁ ∪ s₂ := fun v hv ↦ by simp [s₁, s₂, hv]; omega
  have hpart : s.card ≤ s₁.card + s₂.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le s₁ s₂)
  have hs₁_sub : s₁ ⊆ ({0, 1} : Finset (Fin 7)) := by
    intro v hv
    have hvlt : v.val < 2 := (Finset.mem_filter.mp hv).2
    fin_cases v <;> simp_all
  have hs₁_le : s₁.card ≤ 2 :=
    (Finset.card_le_card hs₁_sub).trans (by decide : ({0, 1} : Finset (Fin 7)).card ≤ 2)
  have hs₂_le : s₂.card ≤ 2 := by
    by_contra hgt
    have h2lt : 2 < s₂.card := by omega
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h2lt
    rcases Finset.mem_filter.mp ha with ⟨has, ha2⟩
    rcases Finset.mem_filter.mp hb with ⟨hbs, hb2⟩
    rcases Finset.mem_filter.mp hc with ⟨hcs, hc2⟩
    exact counterexampleGraph_no_cycle_triangle a b c ha2 hb2 hc2
      (hs has hbs hab) (hs hbs hcs hbc) (hs has hcs hac)
  omega

/-- `counterexampleGraph` (`K_2 + C_5`) is `K_5`-free (`CliqueFree 5`). -/
theorem counterexampleGraph_cliqueFree_five : counterexampleGraph.CliqueFree 5 := by
  intro s hs
  have hle : s.card ≤ 4 := counterexampleGraph_card_le_four_of_isClique hs.isClique
  have hcard : s.card = 5 := hs.card_eq
  omega

/-- The vertex set `{0, 1, 2, 3}` forms a `4`-clique in `counterexampleGraph`. -/
theorem counterexampleGraph_isNClique_four :
    counterexampleGraph.IsNClique 4 ({0, 1, 2, 3} : Finset (Fin 7)) := by
  refine ⟨?_, by decide⟩
  decide

/-- `counterexampleGraph` (`K_2 + C_5`) has maximum clique size `cliqueNum = 4`. -/
theorem counterexampleGraph_cliqueNum_eq_four : counterexampleGraph.cliqueNum = 4 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := counterexampleGraph.exists_isNClique_cliqueNum
    have hle : s.card ≤ 4 := counterexampleGraph_card_le_four_of_isClique hs.isClique
    have hcard : s.card = counterexampleGraph.cliqueNum := hs.card_eq
    omega
  · have h4 := counterexampleGraph_isNClique_four.isClique.card_le_cliqueNum
    simpa [counterexampleGraph_isNClique_four.card_eq] using h4

/-- `counterexampleGraph` (`K_2 + C_5`) admits no `9` non-identity Pauli strings bijectively
covering `{X, Y, Z}^{⊗ 2}` on every edge, since the common neighborhood `{2, 3, 4, 5, 6}` of
the apex edge `(0, 1)` induces the non-bipartite `5`-cycle `C_5`. -/
theorem not_exists_nine_pauliStrings_counterexampleGraph :
    ¬ ∃ B : Fin 9 → Fin 7 → NonIdPauli,
      ExactlyCoversPauliPairsOnEdges counterexampleGraph B := by
  rintro ⟨B, hB⟩
  obtain ⟨side, hside⟩ :=
    exists_bool_coloring_commonNeighbors_of_edge hB
      (by decide : counterexampleGraph.Adj 0 1)
  have h23 : side 2 ≠ side 3 :=
    hside (by decide) (by decide) (by decide) (by decide) (by decide)
  have h34 : side 3 ≠ side 4 :=
    hside (by decide) (by decide) (by decide) (by decide) (by decide)
  have h45 : side 4 ≠ side 5 :=
    hside (by decide) (by decide) (by decide) (by decide) (by decide)
  have h56 : side 5 ≠ side 6 :=
    hside (by decide) (by decide) (by decide) (by decide) (by decide)
  have h62 : side 6 ≠ side 2 :=
    hside (by decide) (by decide) (by decide) (by decide) (by decide)
  cases hb2 : side 2 <;> cases hb3 : side 3 <;> cases hb4 : side 4 <;>
    cases hb5 : side 5 <;> cases hb6 : side 6 <;> simp_all

/-- `SinglePauli` counterexample theorem: although `counterexampleGraph` is connected and has
`cliqueNum = 4`, no family of `9` `SinglePauli` strings covers `{X, Y, Z}^{⊗ 2}` on all edges of
`counterexampleGraph`. -/
theorem not_exists_nine_singlePauliCoversEdges_counterexampleGraph :
    ¬ ∃ B : Fin 9 → Fin 7 → SinglePauli,
      SinglePauliCoversEdges counterexampleGraph B := by
  rw [exists_nine_singlePauliCoversEdges_iff]
  exact not_exists_nine_pauliStrings_counterexampleGraph

/-- `counterexampleGraph` is not `4`-colorable. -/
theorem not_colorable_four_counterexampleGraph : ¬ counterexampleGraph.Colorable 4 :=
  fun hcol ↦
    not_exists_nine_pauliStrings_counterexampleGraph
      (exists_nine_pauliStrings_of_colorable_four counterexampleGraph hcol)

/-- `counterexampleGraph` (`K_2 + C_5`) is `5`-colorable, so its chromatic number is `5` while
its clique number is `4`. -/
theorem colorable_five_counterexampleGraph : counterexampleGraph.Colorable 5 := by
  let col : Fin 7 → Fin 5
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 3 | 6 => 4
  have hvalid : ∀ u v : Fin 7, counterexampleGraph.Adj u v → col u ≠ col v := by decide
  let C : counterexampleGraph.Coloring (Fin 5) := SimpleGraph.Coloring.mk col fun hadj ↦
    hvalid _ _ hadj
  simpa using C.colorable

end Papers.arxiv_2311_11639
