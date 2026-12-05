module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupali S. Jain, B. Surendranath Reddy,
   Wajid M. Shaikh, "Construction of Linear Codes from the Unit Graph $G(\mathbb{Z}_{n})$",
   arXiv:2307.05169, https://arxiv.org/abs/2307.05169. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeConnectivity.DiamBound
public import PaperLib.Combinatorics.SimpleGraph.UnitGraph.Metric
public import PaperLib.InformationTheory.Coding.GraphIncidence

/-!
# Preliminaries on Linear Codes, Edge Connectivity, and Unit Graphs

This module specializes the general graph-incidence and unit-graph results to `ZMod q` linear
codes and `SimpleGraph.unitGraph`:

## Main declarations

* `Papers.arxiv_2307_05169.HasCodeParameters`, `hasCodeParameters_iff`: the `[n, k, d]_F`
  linear-code parameter predicate.
* `dual_finrank_eq`: dimension formula `dim(C⊥) = |ι| - dim(C)`.
* `chartrand_edgeConnectivity`: Chartrand's edge-connectivity equality `λ(G) = δ(G)` when
  `diam(G) ≤ 2`.
* `plesnikZnam_edgeConnectivity`: Plesník–Znám's edge-connectivity equality `λ(G) = δ(G)` for
  bipartite graphs with `diam(G) ≤ 3`.
* `unitGraph_regular_of_not_isUnit_two`, `unitGraph_degrees_of_isUnit_two`: degree and regularity
  formulas for `unitGraph R` on finite rings.
* `unitGraph_girth_of_card_units_eq_two`, `unitGraph_girth_of_three_le_encard_units`,
  `unitGraph_girth_of_three_le_card_units`: Su–Zhou girth classification for unit graphs.
* `binary_incidenceCode_parameters`, `bipartite_incidenceCode_parameters`: parameters
  `[|E|, |V|-1, λ(G)]` of incidence codes over `ZMod 2` and `ZMod q`.
* `dual_incidenceCode_hammingMinDist`: dual minimum distance `d(C_q(H)⊥) = girth(G)` when `q = 2`
  or `Even G.girth`, assuming `¬ G.IsAcyclic`.

## Source correspondence

`Construction_code_unit_graphs_2.tex` (`arXiv:2307.05169`),
Section 2:
* `\label{thm8}`: `dual_finrank_eq`.
* `\label{thm3}`: `chartrand_edgeConnectivity`.
* `\label{thm4}`: `plesnikZnam_edgeConnectivity`.
* `\label{thm1}`: `unitGraph_regular_of_not_isUnit_two`, `unitGraph_degrees_of_isUnit_two`.
* `\label{thm7}`: `unitGraph_girth_of_card_units_eq_two`,
  `unitGraph_girth_of_three_le_encard_units`, `unitGraph_girth_of_three_le_card_units`.
* `\label{thm2}`: `binary_incidenceCode_parameters`.
* `\label{thm5}`: `bipartite_incidenceCode_parameters`.
* `\label{thm6}`: `dual_incidenceCode_hammingMinDist`.
-/

@[expose] public section

namespace Papers.arxiv_2307_05169

open SimpleGraph TauCeti

/-- `HasCodeParameters C len dim dist` expresses that `C : LinearCode F ι` is a
`[len, dim, dist]_F` linear code: coordinate length `Fintype.card ι = len`, dimension
`Module.finrank F C = dim`, and minimum Hamming distance `(C : Set (ι → F)).hammingMinDist = dist`.
-/
def HasCodeParameters {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    (C : LinearCode F ι) (len dim dist : ℕ) : Prop :=
  Fintype.card ι = len ∧ Module.finrank F C = dim ∧ (C : Set (ι → F)).hammingMinDist = dist

/-- Definitional unfolding of `HasCodeParameters`. -/
@[simp]
theorem hasCodeParameters_iff {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    (C : LinearCode F ι) (len dim dist : ℕ) :
    HasCodeParameters C len dim dist ↔
      Fintype.card ι = len ∧ Module.finrank F C = dim ∧
        (C : Set (ι → F)).hammingMinDist = dist :=
  Iff.rfl

/-- Dimension of the Euclidean dual code `C⊥` equals ambient length minus `Module.finrank F C`. -/
theorem dual_finrank_eq {F ι : Type*} [Field F] [Fintype ι] (C : LinearCode F ι) :
    Module.finrank F C.euclideanDual = Fintype.card ι - Module.finrank F C := by
  have h := Submodule.finrank_add_finrank_euclideanDual C
  omega

/-- A finite nontrivial connected simple graph of diameter at most `2` has edge connectivity equal
to its minimum degree (Chartrand). -/
theorem chartrand_edgeConnectivity {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hd : G.diam ≤ 2) :
    G.edgeConnectivity = G.minDegree ∧ G.edgeConnectivity.toNat = G.minDegree :=
  ⟨hG.edgeConnectivity_eq_minDegree_of_diam_le_two hd,
    hG.toNat_edgeConnectivity_eq_minDegree_of_diam_le_two hd⟩

/-- A finite nontrivial connected bipartite simple graph of diameter at most `3` has edge
connectivity equal to its minimum degree (Plesník–Znám). -/
theorem plesnikZnam_edgeConnectivity {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hbip : G.IsBipartite)
    (hd : G.diam ≤ 3) :
    G.edgeConnectivity = G.minDegree ∧ G.edgeConnectivity.toNat = G.minDegree :=
  ⟨hG.edgeConnectivity_eq_minDegree_of_isBipartite_of_diam_le_three hbip hd,
    hG.toNat_edgeConnectivity_eq_minDegree_of_isBipartite_of_diam_le_three hbip hd⟩

/-- For a finite ring `R` with `2 ∉ Rˣ`, `unitGraph R` is regular of degree `Nat.card Rˣ`. -/
theorem unitGraph_regular_of_not_isUnit_two {R : Type*} [Ring R] [Finite R]
    (h2 : ¬ IsUnit (2 : R)) [(unitGraph R).LocallyFinite] :
    (unitGraph R).IsRegularOfDegree (Nat.card Rˣ) :=
  isRegularOfDegree_unitGraph_of_not_isUnit_two h2

/-- For a finite ring `R` with `2 ∈ Rˣ`, unit vertices in `unitGraph R` have degree
`Nat.card Rˣ - 1` and non-unit vertices have degree `Nat.card Rˣ`. -/
theorem unitGraph_degrees_of_isUnit_two {R : Type*} [Ring R] [Finite R]
    (h2 : IsUnit (2 : R)) :
    (∀ x : R, IsUnit x → ∀ [Fintype ↑((unitGraph R).neighborSet x)],
      (unitGraph R).degree x = Nat.card Rˣ - 1) ∧
    (∀ x : R, ¬ IsUnit x → ∀ [Fintype ↑((unitGraph R).neighborSet x)],
      (unitGraph R).degree x = Nat.card Rˣ) :=
  ⟨fun _ hx _ ↦ degree_unitGraph_of_isUnit_two_of_isUnit h2 hx,
    fun _ hx _ ↦ degree_unitGraph_of_isUnit_two_of_not_isUnit h2 hx⟩

/-- For any ring `R` with `Nat.card Rˣ = 2` and `¬ (unitGraph R).IsAcyclic`, the girth of
`unitGraph R` lies in `{3, 4, 6}` (in fact `{4, 6}`). -/
theorem unitGraph_girth_of_card_units_eq_two {R : Type*} [Ring R]
    (h2 : Nat.card Rˣ = 2) (hcyc : ¬ (unitGraph R).IsAcyclic) :
    (unitGraph R).girth ∈ ({3, 4, 6} : Set ℕ) := by
  rcases girth_unitGraph_mem_of_card_units_eq_two h2 hcyc with h4 | h6
  · simp [h4]
  · simp [h6]

/-- For any ring `R` with at least three units (`3 ≤ ENat.card Rˣ`), `(unitGraph R).girth` lies
in `{3, 4}`. -/
theorem unitGraph_girth_of_three_le_encard_units {R : Type*} [Ring R]
    (h3 : 3 ≤ ENat.card Rˣ) :
    (unitGraph R).girth ∈ ({3, 4} : Set ℕ) :=
  girth_unitGraph_mem_of_three_le_encard_units h3

/-- For any ring `R` with finite unit group of cardinality at least `3` (`3 ≤ Nat.card Rˣ`),
`(unitGraph R).girth` lies in `{3, 4}`. -/
theorem unitGraph_girth_of_three_le_card_units {R : Type*} [Ring R]
    (h3 : 3 ≤ Nat.card Rˣ) :
    (unitGraph R).girth ∈ ({3, 4} : Set ℕ) :=
  girth_unitGraph_mem_of_three_le_card_units h3

/-- The binary incidence code of a finite nontrivial connected graph `G` has parameters
`[|E|, |V| - 1, λ(G)]₂`. -/
theorem binary_incidenceCode_parameters {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    HasCodeParameters (G.incidenceCode (ZMod 2)) G.edgeFinset.card (Fintype.card V - 1)
      G.edgeConnectivity.toNat ∧
    ((G.incidenceCode (ZMod 2) : Set (G.edgeFinset → ZMod 2)).hammingMinDist : ℕ∞) =
      G.edgeConnectivity :=
  ⟨⟨Fintype.card_coe _, finrank_incidenceCode_of_char_two G hG (ZMod 2),
      hammingMinDist_incidenceCode_eq_toNat_of_char_two G hG (ZMod 2)⟩,
    hammingMinDist_incidenceCode_of_char_two G hG (ZMod 2)⟩

/-- For any prime `q`, the `q`-ary incidence code of a finite nontrivial connected bipartite graph
`G` has parameters `[|E|, |V| - 1, λ(G)]_q`. -/
theorem bipartite_incidenceCode_parameters {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hbip : G.IsBipartite)
    (q : ℕ) [Fact q.Prime] :
    HasCodeParameters (G.incidenceCode (ZMod q)) G.edgeFinset.card (Fintype.card V - 1)
      G.edgeConnectivity.toNat ∧
    ((G.incidenceCode (ZMod q) : Set (G.edgeFinset → ZMod q)).hammingMinDist : ℕ∞) =
      G.edgeConnectivity :=
  ⟨⟨Fintype.card_coe _, finrank_incidenceCode_of_isBipartite G hG hbip (ZMod q),
      hammingMinDist_incidenceCode_eq_toNat_of_isBipartite G hG hbip (ZMod q)⟩,
    hammingMinDist_incidenceCode_of_isBipartite G hG hbip (ZMod q)⟩

/-- For a non-acyclic graph `G` and prime `q`, if `q = 2` or `Even G.girth`, then the minimum
Hamming distance of the dual incidence code `(G.incidenceCode (ZMod q)).euclideanDual` equals
`G.girth`. -/
theorem dual_incidenceCode_hammingMinDist {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (hcyc : ¬ G.IsAcyclic)
    (q : ℕ) [Fact q.Prime] (hpar : q = 2 ∨ Even G.girth) :
    ((G.incidenceCode (ZMod q)).euclideanDual :
      Set (G.edgeFinset → ZMod q)).hammingMinDist = G.girth := by
  have hpar' : CharP (ZMod q) 2 ∨ Even G.girth := by
    rcases hpar with rfl | heven
    · exact Or.inl (inferInstance : CharP (ZMod 2) 2)
    · exact Or.inr heven
  exact hammingMinDist_euclideanDual_incidenceCode_eq_girth G (ZMod q) hcyc hpar'

end Papers.arxiv_2307_05169
