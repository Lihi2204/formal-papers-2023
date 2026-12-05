module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Steiner, "Hadwiger’s conjecture and
   topological bounds", arXiv:2312.17130 (v1), https://arxiv.org/abs/2312.17130, DOI:
   https://doi.org/10.1016/j.ejc.2024.104033. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphImmersion.Conjectures
public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.Hypergraph.Defs
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Sym.Sym2

/-!
# Foundational Definitions, Box Complexes, Zig-Zag Bounds, and Kneser Representations

This module formalizes the foundational definitions and combinatorial bounds from Section 1 of
Raphael Steiner, *"Hadwiger's conjecture and topological bounds"* (`arXiv:2312.17130v1`):

1. **Hadwiger's conjecture (`hadwigerConjecture_iff_ge_one`)**: equivalence between canonical
   `SimpleGraph.HadwigerConjecture` and the positive-integer formulation for finite graphs `G` with
   `(t : ℕ∞) ≤ G.chromaticNumber` (`t ≥ 1`).
2. **Box complexes (`boxComplexZero`, `boxComplexPre`, `boxComplex`)**: $\mathsf{B}_0(G)$ and
   $\mathsf{B}(G)$ on $V(G) \times \{0, 1\}$ (requiring each projection $X_1, X_2$ to have a common
   neighbor in $G$), $\mathsf{B}(G) \le \mathsf{B}_0(G)$, and concrete witnesses on $K_2$ and
   $K_3$.
3. **Zig-zag number (`IsZigzag`, `maxZigzagLength`, `zigZagNumber`)**: alternating
   complete-bipartite color-increasing sequences, `zigZagNumber G ≤ G.chromaticNumber` in `ℕ∞`,
   `le_zigZagNumber`, `exists_zigzag_of_le_zigZagNumber`, and the Simonyi–Tardos
   $K_{\lfloor t/2\rfloor,\lceil t/2\rceil}$ subgraph and $K_{\lfloor t/2\rfloor+1}$ minor bounds.
4. **Kneser representations and 2-colorability defect**: `hypergraphKneserGraph`,
   `IsKneserRepresentation`, `exists_kneserRepresentation`, `IsTwoColorableAfterDeletion`,
   `isTwoColorableAfterDeletion_iff_induce_isProperColoring`, `twoColorabilityDefect` (valued in
   `ℕ∞` with `⊤` when no finite deletion leaves a $2$-colorable hypergraph), and
   `exists_min_twoColorable_deletion`.

## Main declarations

* `hadwigerConjecture_iff_ge_one`.
* `boxComplexZero`, `boxComplexPre`, `boxComplex`, `boxComplex_le_boxComplexZero`,
  `exists_boxComplex_witness_completeGraph_fin2`, `exists_boxComplex_witness_completeGraph_fin3`.
* `IsZigzag`, `maxZigzagLength`, `zigZagNumber`, `zigZagNumber_le_of_coloring`,
  `le_zigZagNumber`, `zigZagNumber_le_chromaticNumber`,
  `exists_zigzag_of_coloring_of_le_zigZagNumber`, `exists_zigzag_of_le_zigZagNumber`,
  `simonyiTardos_bipartite_of_le_zigZagNumber`,
  `simonyiTardos_bipartite_and_minor_of_le_zigZagNumber`.
* `hypergraphKneserGraph`, `IsKneserRepresentation`, `exists_kneserRepresentation_nonempty_edges`,
  `exists_kneserRepresentation`, `IsTwoColorableAfterDeletion`,
  `isTwoColorableAfterDeletion_iff_induce_isProperColoring`, `twoColorabilityDefect`,
  `twoColorabilityDefect_le_card`, `le_twoColorabilityDefect`,
  `twoColorabilityDefect_eq_top_iff`, `exists_min_twoColorable_deletion`,
  `exists_empty_hyperedge_not_twoColorableAfterDeletion`.

## Source correspondence

Corresponds to `main.tex`, Section 1: `\label{con:hadwiger}`
(`hadwigerConjecture_iff_ge_one`), Definition 1 (`boxComplexZero`, `boxComplexPre`, `boxComplex`),
Definition 2 (`IsZigzag`, `maxZigzagLength`, `zigZagNumber`, `zigZagNumber_le_chromaticNumber`),
Simonyi–Tardos observation (`simonyiTardos_bipartite_and_minor_of_le_zigZagNumber`), and
Definition 3 (`hypergraphKneserGraph`, `IsKneserRepresentation`, `exists_kneserRepresentation`,
`twoColorabilityDefect`). For `\label{def:kneserschrijver}`, the formalization directly uses
canonical `SimpleGraph.kneserGraph` and `SimpleGraph.schrijverGraph`.

## Formalization Notes

In Definition 3 (`main.tex:125-131`), hypergraphs in Kneser and colorability-defect theory
implicitly exclude the empty hyperedge (`∅ ∉ E(H)`, equivalently `H.HasNonemptyEdges`): on
`TauCeti.Combinatorics.Hypergraph.Basic`, `Hypergraph V` allows `∅ ∈ E(H)`, for which
`{U | IsTwoColorableAfterDeletion H U}` is empty (`twoColorabilityDefect H = ⊤`) while
`hypergraphKneserGraph H` on `E(H) = {∅}` has chromatic number `1` and no $K_2$-minor
(`exists_empty_hyperedge_not_twoColorableAfterDeletion`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_17130

open SimpleGraph Finset Hypergraph

/-! ### 1. Hadwiger's Conjecture -/

section HadwigerConjecture

/-- Equivalence between canonical `SimpleGraph.HadwigerConjecture` and the positive-integer
formulation: for every `t ≥ 1` and every finite simple graph `G` on `V : Type u` with
`(t : ℕ∞) ≤ G.chromaticNumber`, `G` contains $K_t$ as a minor. -/
theorem hadwigerConjecture_iff_ge_one.{u} :
    SimpleGraph.HadwigerConjecture ↔
      ∀ (t : ℕ), 1 ≤ t → ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
        (t : ℕ∞) ≤ G.chromaticNumber → G.HasCliqueMinor t := by
  constructor
  · intro h t _ V _ G hchi
    obtain ⟨hfin⟩ := nonempty_fintype V
    have hne_top : G.chromaticNumber ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card
    have hle : t ≤ G.chromaticNumber.toNat := by
      rwa [← ENat.natCast_toNat hne_top, Nat.cast_le] at hchi
    have hsub : IsMinor (completeGraph (Fin t)) (completeGraph (Fin G.chromaticNumber.toNat)) :=
      IsMinor.of_injective_of_adj (Fin.castLE_injective hle) fun _ _ hne ↦
        (Fin.castLE_injective hle).ne hne
    exact hsub.trans (h.hasCliqueMinor G)
  · intro h
    refine hadwigerConjecture_iff.{u}.mpr fun V _ G ↦ ?_
    rcases Nat.eq_zero_or_pos G.chromaticNumber.toNat with h0 | hpos
    · rw [h0]
      exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    · exact h G.chromaticNumber.toNat hpos V G (ENat.natCast_toNat_le_self _)

end HadwigerConjecture

/-! ### 2. Box Complexes -/

section BoxComplexes

variable {V : Type*}

/-- The box complex $\mathsf{B}_0(G)$ of a graph `G` on vertex set `V × Fin 2`: a nonempty finite
subset `X : Finset (V × Fin 2)` is a face iff its left projection `{x | (x, 0) ∈ X}` and right
projection `{y | (y, 1) ∈ X}` are complete to each other in `G`. -/
def boxComplexZero (G : SimpleGraph V) : AbstractSimplicialComplex (V × Fin 2) where
  faces := {X : Finset (V × Fin 2) |
    X.Nonempty ∧ ∀ x y : V, (x, (0 : Fin 2)) ∈ X → (y, (1 : Fin 2)) ∈ X → G.Adj x y}
  isRelLowerSet_faces := by
    rintro X ⟨hX, hcomp⟩
    exact ⟨hX, fun {Y} hYX hY ↦ ⟨hY, fun x y hx hy ↦ hcomp x y (hYX hx) (hYX hy)⟩⟩
  singleton_mem p := by
    refine ⟨Finset.singleton_nonempty p, fun x y hx hy ↦ ?_⟩
    rw [Finset.mem_singleton] at hx hy
    have h0 : (0 : Fin 2) = p.2 := congrArg Prod.snd hx
    have h1 : (1 : Fin 2) = p.2 := congrArg Prod.snd hy
    exact absurd (h0.trans h1.symm) (by decide)

/-- Membership characterization for `boxComplexZero G`. -/
@[simp, grind =]
lemma mem_boxComplexZero_iff {G : SimpleGraph V} {X : Finset (V × Fin 2)} :
    X ∈ boxComplexZero G ↔
      X.Nonempty ∧ ∀ x y : V, (x, (0 : Fin 2)) ∈ X → (y, (1 : Fin 2)) ∈ X → G.Adj x y :=
  Iff.rfl

/-- Pre-complex underlying the box complex $\mathsf{B}(G)$ for an arbitrary graph `G`: faces of
`boxComplexZero G` whose left projection `{x | (x, 0) ∈ X}` and right projection
`{y | (y, 1) ∈ X}` each admit at least one common neighbor in `G`. -/
def boxComplexPre (G : SimpleGraph V) : PreAbstractSimplicialComplex (V × Fin 2) where
  faces := {X : Finset (V × Fin 2) |
    X ∈ boxComplexZero G ∧
      (∃ z₁ : V, ∀ x : V, (x, (0 : Fin 2)) ∈ X → G.Adj z₁ x) ∧
      (∃ z₂ : V, ∀ y : V, (y, (1 : Fin 2)) ∈ X → G.Adj z₂ y)}
  isRelLowerSet_faces := by
    rintro X ⟨hX0, ⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩
    refine ⟨(mem_boxComplexZero_iff.mp hX0).1, fun {Y} hYX hY ↦ ?_⟩
    exact ⟨((boxComplexZero G).isRelLowerSet_faces hX0).2 hYX hY,
      ⟨z₁, fun x hx ↦ hz₁ x (hYX hx)⟩, ⟨z₂, fun y hy ↦ hz₂ y (hYX hy)⟩⟩

/-- Membership characterization for `boxComplexPre G`. -/
@[simp, grind =]
lemma mem_boxComplexPre_iff {G : SimpleGraph V} {X : Finset (V × Fin 2)} :
    X ∈ boxComplexPre G ↔
      X ∈ boxComplexZero G ∧
        (∃ z₁ : V, ∀ x : V, (x, (0 : Fin 2)) ∈ X → G.Adj z₁ x) ∧
        (∃ z₂ : V, ∀ y : V, (y, (1 : Fin 2)) ∈ X → G.Adj z₂ y) :=
  Iff.rfl

/-- The box complex $\mathsf{B}(G)$ of a graph `G` without isolated vertices (`∀ v, ∃ w, G.Adj v w`)
as an `AbstractSimplicialComplex (V × Fin 2)`. -/
def boxComplex (G : SimpleGraph V) (hG : ∀ v : V, ∃ w : V, G.Adj v w) :
    AbstractSimplicialComplex (V × Fin 2) where
  toPreAbstractSimplicialComplex := boxComplexPre G
  singleton_mem := fun ⟨v, i⟩ ↦ by
    obtain ⟨w, hvw⟩ := hG v
    refine ⟨(boxComplexZero G).singleton_mem (v, i), ⟨w, ?_⟩, ⟨w, ?_⟩⟩
    · intro x hx
      rw [Finset.mem_singleton, Prod.mk.injEq] at hx
      exact hx.1 ▸ hvw.symm
    · intro y hy
      rw [Finset.mem_singleton, Prod.mk.injEq] at hy
      exact hy.1 ▸ hvw.symm

/-- Membership characterization for `boxComplex G hG`. -/
@[simp, grind =]
lemma mem_boxComplex_iff {G : SimpleGraph V} (hG : ∀ v : V, ∃ w : V, G.Adj v w)
    {X : Finset (V × Fin 2)} :
    X ∈ boxComplex G hG ↔
      X ∈ boxComplexZero G ∧
        (∃ z₁ : V, ∀ x : V, (x, (0 : Fin 2)) ∈ X → G.Adj z₁ x) ∧
        (∃ z₂ : V, ∀ y : V, (y, (1 : Fin 2)) ∈ X → G.Adj z₂ y) :=
  Iff.rfl

/-- Every face of $\mathsf{B}(G)$ is a face of $\mathsf{B}_0(G)$. -/
theorem boxComplex_le_boxComplexZero {G : SimpleGraph V} (hG : ∀ v : V, ∃ w : V, G.Adj v w) :
    boxComplex G hG ≤ boxComplexZero G :=
  fun _ hX ↦ ((mem_boxComplex_iff hG).mp hX).1

/-- Concrete non-vacuity witness on $K_2$: the cross-edge `{(0, 0), (1, 1)}` is a face of
$\mathsf{B}(K_2)$ (since `1` neighbors `0` and `0` neighbors `1`). -/
theorem exists_boxComplex_witness_completeGraph_fin2 :
    ∃ (hK2 : ∀ v : Fin 2, ∃ w : Fin 2, (completeGraph (Fin 2)).Adj v w),
      ({((0 : Fin 2), (0 : Fin 2)), ((1 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)) ∈
        boxComplex (completeGraph (Fin 2)) hK2 := by
  have hK2 : ∀ v : Fin 2, ∃ w : Fin 2, (completeGraph (Fin 2)).Adj v w := by decide
  refine ⟨hK2, ?_⟩
  rw [mem_boxComplex_iff, mem_boxComplexZero_iff]
  exact ⟨⟨by simp, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩⟩

/-- Concrete non-vacuity and strict inclusion witness on $K_3$: `{(0, 0), (1, 1)}` belongs to
$\mathsf{B}(K_3)$, whereas `{(0, 0), (1, 0), (2, 0)}` belongs to $\mathsf{B}_0(K_3)$ but not
$\mathsf{B}(K_3)$ (since `{0, 1, 2}` has no common neighbor in $K_3$). -/
theorem exists_boxComplex_witness_completeGraph_fin3 :
    ∃ (hK3 : ∀ v : Fin 3, ∃ w : Fin 3, (completeGraph (Fin 3)).Adj v w),
      ({((0 : Fin 3), (0 : Fin 2)), ((1 : Fin 3), (1 : Fin 2))} : Finset (Fin 3 × Fin 2)) ∈
        boxComplex (completeGraph (Fin 3)) hK3 ∧
      ({((0 : Fin 3), (0 : Fin 2)), ((1 : Fin 3), (0 : Fin 2)),
        ((2 : Fin 3), (0 : Fin 2))} : Finset (Fin 3 × Fin 2)) ∈
        boxComplexZero (completeGraph (Fin 3)) ∧
      ({((0 : Fin 3), (0 : Fin 2)), ((1 : Fin 3), (0 : Fin 2)),
        ((2 : Fin 3), (0 : Fin 2))} : Finset (Fin 3 × Fin 2)) ∉
        boxComplex (completeGraph (Fin 3)) hK3 := by
  have hK3 : ∀ v : Fin 3, ∃ w : Fin 3, (completeGraph (Fin 3)).Adj v w := by decide
  refine ⟨hK3, ?_, ?_, ?_⟩
  · rw [mem_boxComplex_iff, mem_boxComplexZero_iff]
    exact ⟨⟨by simp, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩⟩
  · rw [mem_boxComplexZero_iff]
    exact ⟨by simp, by decide⟩
  · rw [mem_boxComplex_iff]
    rintro ⟨_, ⟨z₁, hz₁⟩, _⟩
    have h0 : z₁ ≠ 0 := hz₁ 0 (by simp)
    have h1 : z₁ ≠ 1 := hz₁ 1 (by simp)
    have h2 : z₁ ≠ 2 := hz₁ 2 (by simp)
    fin_cases z₁ <;> contradiction

end BoxComplexes

/-! ### 3. Zig-Zag Number and Simonyi–Tardos Bounds -/

section ZigZagNumber

variable {V : Type*}

/-- A sequence `z : Fin k → V` is a *zig-zag* of length `k` in `(G, c)` if `c ∘ z` is strictly
increasing and `{z i | i.val % 2 = 0}` is complete to `{z j | j.val % 2 = 1}` in `G`. -/
@[expose]
def IsZigzag (G : SimpleGraph V) (c : V → ℕ) (k : ℕ) (z : Fin k → V) : Prop :=
  StrictMono (c ∘ z) ∧
    ∀ i j : Fin k, i.val % 2 = 0 → j.val % 2 = 1 → G.Adj (z i) (z j)

/-- Definitional expansion of `IsZigzag`. -/
lemma isZigzag_def (G : SimpleGraph V) (c : V → ℕ) (k : ℕ) (z : Fin k → V) :
    IsZigzag G c k z =
      (StrictMono (c ∘ z) ∧
        ∀ i j : Fin k, i.val % 2 = 0 → j.val % 2 = 1 → G.Adj (z i) (z j)) := rfl

/-- Unfolding characterization of `IsZigzag`. -/
@[simp, grind =]
lemma isZigzag_iff (G : SimpleGraph V) (c : V → ℕ) (k : ℕ) (z : Fin k → V) :
    IsZigzag G c k z ↔
      StrictMono (c ∘ z) ∧
        ∀ i j : Fin k, i.val % 2 = 0 → j.val % 2 = 1 → G.Adj (z i) (z j) := Iff.rfl

/-- Every vertex map `c : V → ℕ` admits the trivial zig-zag of length `0`. -/
lemma isZigzag_zero (G : SimpleGraph V) (c : V → ℕ) :
    IsZigzag G c 0 Fin.elim0 :=
  ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- The maximum length of a zig-zag in `(G, c)`, valued in `ℕ∞` (`⊤` when `(G, c)` admits
arbitrarily long zig-zags). -/
noncomputable def maxZigzagLength (G : SimpleGraph V) (c : V → ℕ) : ℕ∞ :=
  sSup ((fun k : ℕ ↦ (k : ℕ∞)) '' {k : ℕ | ∃ z : Fin k → V, IsZigzag G c k z})

/-- The zig-zag number $\mathrm{zig}(G)$ in `ℕ∞`: the infimum over all proper colorings
`c : G.Coloring ℕ` of the maximum length of a zig-zag in `(G, c)` (`⊤` when `G` is not
countably colorable, matching `SimpleGraph.chromaticNumber`). -/
noncomputable def zigZagNumber (G : SimpleGraph V) : ℕ∞ :=
  sInf (Set.range fun c : G.Coloring ℕ ↦ maxZigzagLength G c)

/-- Every `k`-coloring `c : G.Coloring (Fin k)` certifies `zigZagNumber G ≤ (k : ℕ∞)`. -/
theorem zigZagNumber_le_of_coloring {G : SimpleGraph V} {k : ℕ}
    (c : G.Coloring (Fin k)) : zigZagNumber G ≤ (k : ℕ∞) := by
  let c' : G.Coloring ℕ :=
    Coloring.mk (fun v ↦ (c v).val) (fun h ↦ Fin.val_injective.ne (c.valid h))
  have hmax : maxZigzagLength G c' ≤ (k : ℕ∞) := by
    refine sSup_le ?_
    rintro _ ⟨m, ⟨z, hz, _⟩, rfl⟩
    let f : Fin m → Fin k := fun i ↦ c (z i)
    have hf : Function.Injective f := fun i j hij ↦ hz.injective (congrArg Fin.val hij)
    exact Nat.cast_le.mpr (by simpa using Fintype.card_le_of_injective f hf)
  have hmem : maxZigzagLength G c' ∈ Set.range (fun d : G.Coloring ℕ ↦ maxZigzagLength G d) :=
    ⟨c', rfl⟩
  exact (sInf_le hmem).trans hmax

/-- Lower-bound criterion for `zigZagNumber G`: if every proper `ℕ`-coloring of `G` admits a
zig-zag of length `t`, then `(t : ℕ∞) ≤ zigZagNumber G`. -/
theorem le_zigZagNumber {G : SimpleGraph V} {t : ℕ}
    (h : ∀ c : G.Coloring ℕ, ∃ z : Fin t → V, IsZigzag G c t z) :
    (t : ℕ∞) ≤ zigZagNumber G := by
  refine le_sInf ?_
  rintro _ ⟨c, rfl⟩
  have hmem : (t : ℕ∞) ∈ (fun k : ℕ ↦ (k : ℕ∞)) '' {k : ℕ | ∃ z : Fin k → V, IsZigzag G c k z} :=
    ⟨t, h c, rfl⟩
  exact le_sSup hmem

/-- On an empty vertex type, `zigZagNumber G = 0`. -/
@[simp]
theorem zigZagNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : zigZagNumber G = 0 :=
  nonpos_iff_eq_zero.mp <|
    zigZagNumber_le_of_coloring (k := 0) (Coloring.mk isEmptyElim fun {v} ↦ isEmptyElim v)

/-- For every simple graph `G`, `zigZagNumber G ≤ G.chromaticNumber`. -/
theorem zigZagNumber_le_chromaticNumber (G : SimpleGraph V) :
    zigZagNumber G ≤ G.chromaticNumber := by
  by_cases htop : G.chromaticNumber = ⊤
  · simp [htop]
  · have hcol : G.Colorable (ENat.toNat G.chromaticNumber) :=
      colorable_of_chromaticNumber_ne_top htop
    exact (zigZagNumber_le_of_coloring hcol.some).trans_eq (ENat.natCast_toNat htop)

/-- For any proper coloring `c : G.Coloring ℕ` of a finite graph `G` with
`(t : ℕ∞) ≤ zigZagNumber G`, `(G, c)` contains a zig-zag of length `t`. -/
theorem exists_zigzag_of_coloring_of_le_zigZagNumber [Finite V] {G : SimpleGraph V}
    (c : G.Coloring ℕ) {t : ℕ} (ht : (t : ℕ∞) ≤ zigZagNumber G) :
    ∃ z : Fin t → V, IsZigzag G c t z := by
  cases nonempty_fintype V
  have hmem_c : maxZigzagLength G c ∈ Set.range (fun d : G.Coloring ℕ ↦ maxZigzagLength G d) :=
    ⟨c, rfl⟩
  have ht_max : (t : ℕ∞) ≤ maxZigzagLength G c := ht.trans (sInf_le hmem_c)
  let Z : Set ℕ := {m : ℕ | ∃ z : Fin m → V, IsZigzag G c m z}
  have hZ_ne : Z.Nonempty := ⟨0, Fin.elim0, isZigzag_zero G c⟩
  have hZ_bdd : BddAbove Z := by
    refine ⟨Fintype.card V, ?_⟩
    rintro m ⟨z, hz⟩
    simpa using Fintype.card_le_of_injective z fun _ _ h ↦ hz.1.injective (congrArg c h)
  obtain ⟨z, hz⟩ := Nat.sSup_mem hZ_ne hZ_bdd
  have hmax_le : maxZigzagLength G c ≤ ((sSup Z : ℕ) : ℕ∞) := by
    refine sSup_le ?_
    rintro _ ⟨m, ⟨zm, hzm⟩, rfl⟩
    exact Nat.cast_le.mpr (le_csSup hZ_bdd ⟨zm, hzm⟩)
  have ht_le : t ≤ sSup Z := Nat.cast_le.mp (ht_max.trans hmax_le)
  refine ⟨fun i : Fin t ↦ z ⟨i.val, lt_of_lt_of_le i.isLt ht_le⟩,
    fun _ _ hij ↦ hz.1 (Fin.mk_lt_mk.mpr hij),
    fun i j hi hj ↦ hz.2 ⟨i.val, lt_of_lt_of_le i.isLt ht_le⟩
      ⟨j.val, lt_of_lt_of_le j.isLt ht_le⟩ hi hj⟩

/-- Every finite graph `G` with `(t : ℕ∞) ≤ zigZagNumber G` admits an optimal coloring `c` and a
zig-zag of length `t` in `(G, c)`. -/
theorem exists_zigzag_of_le_zigZagNumber [Finite V] {G : SimpleGraph V}
    {t : ℕ} (ht : (t : ℕ∞) ≤ zigZagNumber G) :
    ∃ (c : G.Coloring ℕ) (z : Fin t → V), IsZigzag G c t z := by
  cases nonempty_fintype V
  let c0 : G.Coloring ℕ :=
    Coloring.mk (fun v ↦ (Fintype.equivFin V v).val)
      (fun h ↦ Fin.val_injective.ne ((Fintype.equivFin V).injective.ne h.ne))
  obtain ⟨z, hz⟩ := exists_zigzag_of_coloring_of_le_zigZagNumber c0 ht
  exact ⟨c0, z, hz⟩

/-- **Simonyi–Tardos bipartite subgraph bound**: every finite graph `G` with
`(t : ℕ∞) ≤ zigZagNumber G` contains the complete bipartite graph
$K_{\lfloor t/2\rfloor, \lceil t/2\rceil}$ as a subgraph. -/
theorem simonyiTardos_bipartite_of_le_zigZagNumber [Finite V] {G : SimpleGraph V}
    {t : ℕ} (ht : (t : ℕ∞) ≤ zigZagNumber G) :
    completeBipartiteGraph (Fin (t / 2)) (Fin ((t + 1) / 2)) ⊑ G := by
  obtain ⟨c, z, hz⟩ := exists_zigzag_of_le_zigZagNumber ht
  let f : Fin (t / 2) ⊕ Fin ((t + 1) / 2) → V := fun
    | .inl b => z ⟨2 * b.val + 1, by omega⟩
    | .inr a => z ⟨2 * a.val, by omega⟩
  have hval : ∀ {i j : Fin t}, z i = z j → i.val = j.val :=
    fun h ↦ congrArg Fin.val (hz.1.injective (congrArg c h))
  have hinj : Function.Injective f := by
    rintro (b₁ | a₁) (b₂ | a₂) h <;> have hv := hval h <;> dsimp at hv
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  rintro (b₁ | a₁) (b₂ | a₂) hadj
  · simp at hadj
  · exact (hz.2 ⟨2 * a₂.val, by omega⟩ ⟨2 * b₁.val + 1, by omega⟩
      (by dsimp; omega) (by dsimp; omega)).symm
  · exact hz.2 ⟨2 * a₁.val, by omega⟩ ⟨2 * b₂.val + 1, by omega⟩
      (by dsimp; omega) (by dsimp; omega)
  · simp at hadj

private lemma completeBipartiteGraph_hasCliqueMinor {m r : ℕ} (hmr : m ≤ r) (hr1 : 1 ≤ r) :
    (completeBipartiteGraph (Fin m) (Fin r)).HasCliqueMinor (m + 1) := by
  let B : Fin (m + 1) → Set (Fin m ⊕ Fin r) := fun i ↦
    if hi : i.val < m - 1 then {Sum.inl ⟨i.val, by omega⟩, Sum.inr ⟨i.val, by omega⟩}
    else if hi2 : i.val < m then {Sum.inl ⟨i.val, hi2⟩}
    else {Sum.inr ⟨m - 1, by omega⟩}
  have hinl : ∀ (i : Fin (m + 1)) (hi : i.val < m), Sum.inl ⟨i.val, hi⟩ ∈ B i := by
    intro i hi; dsimp only [B]; split_ifs <;> simp
  have hinr : ∀ (i : Fin (m + 1)), i.val ≠ m - 1 → ∃ b : Fin r, Sum.inr b ∈ B i := by
    intro i hne
    by_cases hi1 : i.val < m - 1
    · exact ⟨⟨i.val, by omega⟩, by simp only [B, hi1, ↓reduceDIte]; simp⟩
    · have hi2 : ¬ i.val < m := by omega
      exact ⟨⟨m - 1, by omega⟩, by simp only [B, hi1, hi2, ↓reduceDIte]; simp⟩
  have hmem_idx : ∀ {i : Fin (m + 1)} {x : Fin m ⊕ Fin r}, x ∈ B i →
      (∃ a : Fin m, x = Sum.inl a ∧ a.val = i.val) ∨
      (∃ b : Fin r, x = Sum.inr b ∧
        ((i.val < m - 1 ∧ b.val = i.val) ∨ (i.val = m ∧ b.val = m - 1))) := by
    intro i x hx; dsimp only [B] at hx; split_ifs at hx with hi1 hi2
    · rcases hx with rfl | rfl
      · exact Or.inl ⟨_, rfl, rfl⟩
      · exact Or.inr ⟨_, rfl, Or.inl ⟨hi1, rfl⟩⟩
    · subst hx; exact Or.inl ⟨_, rfl, rfl⟩
    · subst hx; exact Or.inr ⟨_, rfl, Or.inr ⟨by omega, rfl⟩⟩
  refine ⟨B, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · dsimp only [B]; split_ifs <;> simp
  · rw [connected_iff]
    by_cases hi : i.val < m - 1
    · refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_,
        ⟨⟨Sum.inl ⟨i.val, by omega⟩, by simp only [B, hi, ↓reduceDIte]; simp⟩⟩⟩
      simp only [B, hi, ↓reduceDIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      have hadj0 : (completeBipartiteGraph (Fin m) (Fin r)).Adj
          (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩) := by
        simp [completeBipartiteGraph]
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact Reachable.refl _
      · exact Adj.reachable hadj0
      · exact Adj.reachable hadj0.symm
      · exact Reachable.refl _
    · by_cases hi2 : i.val < m
      · refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_,
          ⟨⟨Sum.inl ⟨i.val, hi2⟩, by simp only [B, hi, hi2, ↓reduceDIte]; simp⟩⟩⟩
        simp only [B, hi, hi2, ↓reduceDIte, Set.mem_singleton_iff] at hu hv; subst hu hv; rfl
      · refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_,
          ⟨⟨Sum.inr ⟨m - 1, by omega⟩, by simp only [B, hi, hi2, ↓reduceDIte]; simp⟩⟩⟩
        simp only [B, hi, hi2, ↓reduceDIte, Set.mem_singleton_iff] at hu hv; subst hu hv; rfl
  · dsimp only; rw [Set.disjoint_left]; intro x hxi hxj
    have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
    rcases hmem_idx hxi with ⟨a₁, rfl, ha₁⟩ | ⟨b₁, rfl, hb₁⟩ <;>
      rcases hmem_idx hxj with ⟨a₂, h2, ha₂⟩ | ⟨b₂, h2, hb₂⟩ <;> cases h2
    · omega
    · rcases hb₁ with ⟨_, h1⟩ | ⟨h1, _⟩ <;> rcases hb₂ with ⟨_, h2⟩ | ⟨h2, _⟩ <;> omega
  · have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
    by_cases him : i.val < m
    · by_cases hjm1 : j.val = m - 1
      · obtain ⟨bi, hbi⟩ := hinr i (by omega)
        exact ⟨Sum.inr bi, hbi, Sum.inl ⟨j.val, by omega⟩, hinl j (by omega),
          by simp [completeBipartiteGraph]⟩
      · obtain ⟨bj, hbj⟩ := hinr j hjm1
        exact ⟨Sum.inl ⟨i.val, him⟩, hinl i him, Sum.inr bj, hbj, by simp [completeBipartiteGraph]⟩
    · obtain ⟨bi, hbi⟩ := hinr i (by omega)
      exact ⟨Sum.inr bi, hbi, Sum.inl ⟨j.val, by omega⟩, hinl j (by omega),
        by simp [completeBipartiteGraph]⟩

/-- **Simonyi–Tardos bipartite and clique-minor bound**: for every positive integer `1 ≤ t`, every
finite graph `G` with `(t : ℕ∞) ≤ zigZagNumber G` contains
$K_{\lfloor t/2\rfloor, \lceil t/2\rceil}$ as a subgraph and therefore contains
$K_{\lfloor t/2\rfloor + 1}$ as a minor. -/
theorem simonyiTardos_bipartite_and_minor_of_le_zigZagNumber [Finite V] {G : SimpleGraph V}
    {t : ℕ} (ht1 : 1 ≤ t) (ht : (t : ℕ∞) ≤ zigZagNumber G) :
    (completeBipartiteGraph (Fin (t / 2)) (Fin ((t + 1) / 2)) ⊑ G) ∧
      G.HasCliqueMinor (t / 2 + 1) := by
  have hbip := simonyiTardos_bipartite_of_le_zigZagNumber ht
  exact ⟨hbip, (completeBipartiteGraph_hasCliqueMinor (by omega) (by omega)).trans hbip.isMinor⟩

end ZigZagNumber

/-! ### 4. Kneser Representations and 2-Colorability Defect -/

section KneserRepresentationsAndDefect

variable {V W : Type*}

/-- The Kneser graph $\mathrm{KG}(\mathcal{H})$ of a hypergraph `H` on vertex type `E(H)`:
two hyperedges are adjacent iff they are distinct and disjoint. -/
@[expose]
def hypergraphKneserGraph (H : Hypergraph V) : SimpleGraph E(H) where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ Disjoint e₁.1 e₂.1
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `hypergraphKneserGraph`. -/
lemma hypergraphKneserGraph_def (H : Hypergraph V) :
    (hypergraphKneserGraph H).Adj = fun e₁ e₂ ↦ e₁ ≠ e₂ ∧ Disjoint e₁.1 e₂.1 := rfl

/-- Adjacency characterization for `hypergraphKneserGraph`. -/
@[simp, grind =]
lemma hypergraphKneserGraph_adj {H : Hypergraph V} (e₁ e₂ : E(H)) :
    (hypergraphKneserGraph H).Adj e₁ e₂ ↔ e₁ ≠ e₂ ∧ Disjoint e₁.1 e₂.1 := Iff.rfl

/-- When `∅ ∉ E(H)`, adjacency in `hypergraphKneserGraph H` is equivalent to disjointness. -/
lemma hypergraphKneserGraph_adj_iff_disjoint {H : Hypergraph V} (hH : ∅ ∉ E(H)) (e₁ e₂ : E(H)) :
    (hypergraphKneserGraph H).Adj e₁ e₂ ↔ Disjoint e₁.1 e₂.1 := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ ?_, h⟩⟩
  subst heq
  have hemp : e₁.1 = ∅ := Set.ext fun x ↦ ⟨fun hx ↦ (Set.disjoint_left.mp h hx hx).elim, False.elim⟩
  exact hH (hemp ▸ e₁.2)

/-- A hypergraph `H` is a *Kneser representation* of a simple graph `G` if
`hypergraphKneserGraph H` is isomorphic to `G`. -/
@[expose]
def IsKneserRepresentation (G : SimpleGraph W) (H : Hypergraph V) : Prop :=
  Nonempty (hypergraphKneserGraph H ≃g G)

/-- Definitional expansion of `IsKneserRepresentation`. -/
lemma isKneserRepresentation_def (G : SimpleGraph W) (H : Hypergraph V) :
    IsKneserRepresentation G H = Nonempty (hypergraphKneserGraph H ≃g G) := rfl

/-- Unfolding characterization of `IsKneserRepresentation`. -/
@[simp, grind =]
lemma isKneserRepresentation_iff (G : SimpleGraph W) (H : Hypergraph V) :
    IsKneserRepresentation G H ↔ Nonempty (hypergraphKneserGraph H ≃g G) := Iff.rfl

/-- Every simple graph `G` on `W` admits a Kneser representation `H : Hypergraph (Sym2 W ⊕ W)`
without empty hyperedges. -/
theorem exists_kneserRepresentation_nonempty_edges (G : SimpleGraph W) :
    ∃ H : Hypergraph (Sym2 W ⊕ W), ∅ ∉ E(H) ∧ IsKneserRepresentation G H := by
  let edgeOf : W → Set (Sym2 W ⊕ W) := fun w ↦
    {Sum.inr w} ∪ {x : Sym2 W ⊕ W | ∃ e ∈ Gᶜ.edgeSet, w ∈ e ∧ Sum.inl e = x}
  have hedgeOf_inj : Function.Injective edgeOf := fun u v huv ↦ by
    have hu : Sum.inr u ∈ edgeOf v := huv ▸ Or.inl rfl
    rcases hu with h | ⟨_, _, _, h⟩; · exact Sum.inr.inj h
    · cases h
  let H : Hypergraph (Sym2 W ⊕ W) :=
    { vertexSet := Set.univ, edgeSet := Set.range edgeOf,
      subset_vertexSet_of_mem_edgeSet' := fun _ _ _ _ ↦ trivial }
  have hH_nonempty : ∅ ∉ E(H) := by
    rintro ⟨w, hw⟩; exact (hw ▸ Or.inl rfl : Sum.inr w ∈ (∅ : Set (Sym2 W ⊕ W)))
  let iso : G ≃g hypergraphKneserGraph H :=
    { toFun := fun w ↦ ⟨edgeOf w, ⟨w, rfl⟩⟩, invFun := fun e ↦ e.2.choose,
      left_inv := fun w ↦ hedgeOf_inj (⟨edgeOf w, ⟨w, rfl⟩⟩ : E(H)).2.choose_spec,
      right_inv := fun e ↦ Subtype.ext e.2.choose_spec,
      map_rel_iff' := by
        intro u v
        change (hypergraphKneserGraph H).Adj ⟨edgeOf u, ⟨u, rfl⟩⟩ ⟨edgeOf v, ⟨v, rfl⟩⟩ ↔ G.Adj u v
        rw [hypergraphKneserGraph_adj_iff_disjoint hH_nonempty]
        refine ⟨fun hdisj ↦ ?_, fun hadj ↦ ?_⟩
        · by_contra hnot
          by_cases huv : u = v
          · subst huv; exact Set.disjoint_left.mp hdisj (Or.inl rfl) (Or.inl rfl)
          · have hc : Gᶜ.Adj u v := ⟨huv, hnot⟩
            exact Set.disjoint_left.mp hdisj
              (Or.inr ⟨s(u, v), hc, Sym2.mem_mk_left u v, rfl⟩)
              (Or.inr ⟨s(u, v), hc, Sym2.mem_mk_right u v, rfl⟩)
        · rw [Set.disjoint_left]
          rintro (e | w) hmu hmv
          · rcases hmu with h | ⟨e₁, he₁, hu₁, h₁⟩; · cases h
            rcases hmv with h | ⟨e₂, he₂, hv₂, h₂⟩; · cases h
            obtain rfl := Sum.inl.inj (h₁.trans h₂.symm)
            induction e₁ using Sym2.ind with
            | _ a b =>
              rw [SimpleGraph.mem_edgeSet, compl_adj] at he₁
              simp only [Sym2.mem_iff] at hu₁ hv₂
              rcases hu₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl <;>
                simp_all [SimpleGraph.adj_comm]
          · rcases hmu with h | ⟨_, _, _, h⟩
            · rcases hmv with h' | ⟨_, _, _, h'⟩
              · obtain rfl := (Sum.inr.inj h).symm.trans (Sum.inr.inj h')
                exact G.loopless.irrefl u hadj
              · cases h'
            · cases h }
  exact ⟨H, hH_nonempty, ⟨iso.symm⟩⟩

/-- Every simple graph `G` admits a Kneser representation. -/
theorem exists_kneserRepresentation (G : SimpleGraph W) :
    ∃ H : Hypergraph (Sym2 W ⊕ W), IsKneserRepresentation G H :=
  let ⟨H, _, hrep⟩ := exists_kneserRepresentation_nonempty_edges G
  ⟨H, hrep⟩

/-- A hypergraph `H` is *2-colorable after deleting `U : Set V`* if there exists `f : V → Bool`
such that no hyperedge `e ∈ E(H)` disjoint from `U` is monochromatic under `f`. -/
@[expose]
def IsTwoColorableAfterDeletion (H : Hypergraph V) (U : Set V) : Prop :=
  ∃ f : V → Bool, ∀ e ∈ E(H), Disjoint e U →
    (∃ x ∈ e, f x = false) ∧ (∃ y ∈ e, f y = true)

/-- Definitional expansion of `IsTwoColorableAfterDeletion`. -/
lemma isTwoColorableAfterDeletion_def (H : Hypergraph V) (U : Set V) :
    IsTwoColorableAfterDeletion H U =
      (∃ f : V → Bool, ∀ e ∈ E(H), Disjoint e U →
        (∃ x ∈ e, f x = false) ∧ (∃ y ∈ e, f y = true)) := rfl

/-- Equivalence between `IsTwoColorableAfterDeletion H U` and canonical proper Boolean
`2`-colorability (`Hypergraph.IsProperColoring`) of the induced hypergraph `H.induce Uᶜ`. -/
theorem isTwoColorableAfterDeletion_iff_induce_isProperColoring (H : Hypergraph V) (U : Set V) :
    IsTwoColorableAfterDeletion H U ↔ ∃ f : V → Bool, (H.induce Uᶜ).IsProperColoring f := by
  simp only [IsTwoColorableAfterDeletion, Hypergraph.isProperColoring_def,
    Hypergraph.mem_induce_edgeSet_iff, Set.subset_compl_iff_disjoint_right]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f, fun e ⟨he, hdisj⟩ ↦ ?_⟩, fun ⟨f, hf⟩ ↦ ⟨f, fun e he hdisj ↦ ?_⟩⟩
  · obtain ⟨⟨x, hx, hfx⟩, ⟨y, hy, hfy⟩⟩ := hf e he hdisj
    exact ⟨x, hx, y, hy, by rw [hfx, hfy]; decide⟩
  · obtain ⟨x, hx, y, hy, hne⟩ := hf e ⟨he, hdisj⟩
    cases hfx : f x <;> cases hfy : f y
    · exact absurd (hfx.trans hfy.symm) hne
    · exact ⟨⟨x, hx, hfx⟩, ⟨y, hy, hfy⟩⟩
    · exact ⟨⟨y, hy, hfy⟩, ⟨x, hx, hfx⟩⟩
    · exact absurd (hfx.trans hfy.symm) hne

/-- The *$2$-colorability defect* $\mathrm{cd}(\mathcal{H})$ of a hypergraph `H` in `ℕ∞`: the
infimum of `(U.card : ℕ∞)` over all finite subsets `U : Finset V` whose deletion leaves a
$2$-colorable hypergraph (`⊤` when no such finite deletion exists, matching
`SimpleGraph.chromaticNumber`). -/
noncomputable def twoColorabilityDefect (H : Hypergraph V) : ℕ∞ :=
  sInf ((fun U : Finset V ↦ (U.card : ℕ∞)) '' {U : Finset V | IsTwoColorableAfterDeletion H U})

/-- Any finite deletion set `U : Finset V` leaving `H` $2$-colorable bounds
`twoColorabilityDefect H` from above. -/
theorem twoColorabilityDefect_le_card {H : Hypergraph V} {U : Finset V}
    (hU : IsTwoColorableAfterDeletion H U) :
    twoColorabilityDefect H ≤ (U.card : ℕ∞) :=
  sInf_le ⟨U, hU, rfl⟩

/-- Lower-bound criterion for `twoColorabilityDefect H`: if `m ≤ (U.card : ℕ∞)` for every finite
deletion set `U : Finset V` leaving `H` $2$-colorable, then `m ≤ twoColorabilityDefect H`. -/
theorem le_twoColorabilityDefect {H : Hypergraph V} {m : ℕ∞}
    (hmin : ∀ U : Finset V, IsTwoColorableAfterDeletion H U → m ≤ (U.card : ℕ∞)) :
    m ≤ twoColorabilityDefect H := by
  refine le_sInf ?_
  rintro _ ⟨U, hU, rfl⟩
  exact hmin U hU

/-- `twoColorabilityDefect H = ⊤` if and only if no finite deletion set `U : Finset V` leaves `H`
$2$-colorable. -/
@[simp]
theorem twoColorabilityDefect_eq_top_iff {H : Hypergraph V} :
    twoColorabilityDefect H = ⊤ ↔ ∀ U : Finset V, ¬ IsTwoColorableAfterDeletion H U := by
  simp [twoColorabilityDefect, sInf_eq_top]

private lemma isTwoColorableAfterDeletion_univ [Fintype V] {H : Hypergraph V} (hH : ∅ ∉ E(H)) :
    IsTwoColorableAfterDeletion H ((Finset.univ : Finset V) : Set V) := by
  refine ⟨fun _ ↦ false, fun e he hdisj ↦ ?_⟩
  exfalso; apply hH; convert he using 1
  ext x; simp only [Set.mem_empty_iff_false, false_iff]
  exact fun hx ↦ Set.disjoint_left.mp hdisj hx (by simp)

/-- Every hypergraph `H` on a finite vertex type `V` with `∅ ∉ E(H)` admits a finite deletion set
`U : Finset V` achieving `twoColorabilityDefect H`. -/
theorem exists_min_twoColorable_deletion [Finite V] {H : Hypergraph V} (hH : ∅ ∉ E(H)) :
    ∃ U : Finset V, (U.card : ℕ∞) = twoColorabilityDefect H ∧ IsTwoColorableAfterDeletion H U ∧
      ∀ U' : Finset V, IsTwoColorableAfterDeletion H U' → U.card ≤ U'.card := by
  cases nonempty_fintype V
  let S : Set ℕ := {n : ℕ | ∃ U : Finset V, U.card = n ∧ IsTwoColorableAfterDeletion H U}
  have hS_ne : S.Nonempty :=
    ⟨(Finset.univ : Finset V).card, Finset.univ, rfl, isTwoColorableAfterDeletion_univ hH⟩
  obtain ⟨U, hU_card, hU_two⟩ := Nat.sInf_mem hS_ne
  have hmin : ∀ U' : Finset V, IsTwoColorableAfterDeletion H U' → U.card ≤ U'.card := by
    intro U' hU'
    rw [hU_card]
    exact csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ⟨U', rfl, hU'⟩
  refine ⟨U, le_antisymm ?_ (twoColorabilityDefect_le_card hU_two), hU_two, hmin⟩
  exact le_twoColorabilityDefect fun U' hU' ↦ Nat.cast_le.mpr (hmin U' hU')

/-- Boundary counterexample explaining the nonempty-hyperedges hypothesis `∅ ∉ E(H)`: on `Fin 1`,
the hypergraph with single empty hyperedge `E(H) = {∅}` represents $K_1$ (`chromaticNumber = 1`
and no $K_2$-minor), yet no deletion set `U ⊆ Fin 1` makes `H.induce Uᶜ` properly $2$-colorable, so
`twoColorabilityDefect H = ⊤`, directly refuting both `twoColorabilityDefect H ≤ G.chromaticNumber`
and `(2 : ℕ∞) ≤ twoColorabilityDefect H → G.HasCliqueMinor 2` when `∅ ∈ E(H)`. -/
theorem exists_empty_hyperedge_not_twoColorableAfterDeletion :
    ∃ H : Hypergraph (Fin 1), ∅ ∈ E(H) ∧
      IsKneserRepresentation (completeGraph (Fin 1)) H ∧
      (completeGraph (Fin 1)).chromaticNumber = 1 ∧
      twoColorabilityDefect H = ⊤ ∧
      ¬ (twoColorabilityDefect H ≤ (completeGraph (Fin 1)).chromaticNumber) ∧
      ((2 : ℕ∞) ≤ twoColorabilityDefect H ∧ ¬ (completeGraph (Fin 1)).HasCliqueMinor 2) ∧
      ∀ U : Set (Fin 1), ¬ IsTwoColorableAfterDeletion H U := by
  let H : Hypergraph (Fin 1) :=
    { vertexSet := Set.univ
      edgeSet := {∅}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ _ _ ↦ trivial }
  have hno : ∀ U : Set (Fin 1), ¬ IsTwoColorableAfterDeletion H U := by
    intro U ⟨f, hf⟩
    obtain ⟨⟨x, hx, _⟩, _⟩ := hf ∅ (Set.mem_singleton ∅) (Set.empty_disjoint U)
    exact hx
  have htop : twoColorabilityDefect H = ⊤ :=
    twoColorabilityDefect_eq_top_iff.mpr fun U ↦ hno U
  have hchi : (completeGraph (Fin 1)).chromaticNumber = 1 := by simp
  have hno_minor : ¬ (completeGraph (Fin 1)).HasCliqueMinor 2 := by
    intro hminor
    have hle := hminor.le_card
    simp at hle
  refine ⟨H, Set.mem_singleton ∅, ?_, hchi, htop, ?_, ⟨by simp [htop], hno_minor⟩, hno⟩
  · refine ⟨{ toFun := fun _ ↦ 0
              invFun := fun _ ↦ ⟨∅, Set.mem_singleton ∅⟩
              left_inv := fun ⟨e, he⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp he).symm
              right_inv := fun x ↦ Subsingleton.elim 0 x
              map_rel_iff' := fun {a b} ↦ by
                have hab : a = b := Subtype.ext
                  ((Set.mem_singleton_iff.mp a.2).trans (Set.mem_singleton_iff.mp b.2).symm)
                subst hab; simp }⟩
  · rw [htop, hchi]
    simp

end KneserRepresentationsAndDefect

end Papers.arxiv_2312_17130
