module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anita Arora, Rajiv Mishra, "Eccentric graph
   of trees and their Cartesian products", arXiv:2309.06338v1, https://arxiv.org/abs/2309.06338,
   DOI: https://doi.org/10.1016/j.disc.2024.114062. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06338.CartesianProducts

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Eccentric Graphs of Grids and Cartesian Products of Cycles (Sections 4.2 and 4.3)

This module formalizes **Section 4.2** (*Cartesian product of two path graphs*,
`Verson2.tex:1621-1996`) and **Section 4.3** (*Cartesian product of two cycle graphs*,
`Verson2.tex:1998-2148`) of Anita Arora and Rajiv Mishra, *Eccentric graph of trees and their
Cartesian products* (`arXiv:2309.06338v1`):

1. **Grid graphs `pathGraph m □ pathGraph n` (`2 ≤ m, 2 ≤ n`)**:
   - Four-quadrant vertex-eccentricity formulas (`natEccent_boxProd_pathGraph_quadrants` and
     `natEccent_boxProd_pathGraph_eq_ite`, `Verson2.tex:1675-1680`).
   - Counterexample (`natEccent_boxProd_pathGraph_corner_ne_add`) to the literal `m + n` corner
     eccentricity note (`Verson2.tex:1681`) and sharp `m + n - 2` corner maximum-eccentricity
     theorem (`natEccent_boxProd_pathGraph_corners_and_le`).
   - Four-quadrant corner adjacency in `(pathGraph m □ pathGraph n).eccentricGraph`
     (`eccentricGraph_boxProd_pathGraph_adj_corners`, `Verson2.tex:1683-1688`).
   - Counterexample (`counterexample_grid_eccentricGraph_girth_three_two`:
     `(pathGraph 3 □ pathGraph 2).eccentricGraph.girth = 6 ≠ 4`) to the unguarded `m = 2` /
     `n = 2` parity prose (`Verson2.tex:1690`), sharp 4-branch `{0, 3, 6, 4}` classification
     (`girth_eccentricGraph_boxProd_pathGraph`), and `4 ≤ m, 4 ≤ n` corollary
     (`girth_eccentricGraph_boxProd_pathGraph_of_four_le`).
2. **Cartesian products of cycles `cycleGraph n □ cycleGraph m` (`3 ≤ n, 3 ≤ m`)**:
   - Even–even isomorphism `(cycleGraph (2 * a) □ cycleGraph (2 * b)).eccentricGraph ≃g
     disjointEdgesGraph (2 * a * b)` (`eccentricGraphBoxProdCycleEvenEvenIso`,
     `Verson2.tex:2000-2002`).
   - Counterexample (`counterexample_cycle_even_odd_step_one_not_adj`) showing that stepping by
     `+1` in the odd-cycle coordinate (`Verson2.tex:2006-2012`) fails for `m ≥ 5` (`C₄ □ C₅`),
     paired with the repaired step-`⌊m / 2⌋` cycle decomposition and explicit isomorphism
     `eccentricGraphBoxProdCycleEvenOddIso` onto `disjointCyclesGraph a (2 * (2 * b + 1))`.
   - Counterexample (`counterexample_cycle_odd_even_eccentricGraph_girth`: `C₃ □ C₄` has eccentric
     girth `6 ≠ 4`) to the omitted `Odd n ∧ Even m` branch of `Verson2.tex:2120-2125`, sharp
     5-branch `{0, 3, 2 * m, 2 * n, 4}` girth theorem (`girth_eccentricGraph_boxProd_cycleGraph`),
     and the prose parity characterization (`even_girth_eccentricGraph_boxProd_cycleGraph_iff`,
     `Verson2.tex:2118`).
   - **Proposition 2** (`Verson2.tex:2131-2133`): explicit self-eccentric-graph isomorphism
     `eccentricGraphBoxProdCycleGraphOddSelfIso` for odd `n`.

## Main declarations

- `Papers.arxiv_2309_06338.boxProdIsoPiBoxProdBool`
- `Papers.arxiv_2309_06338.natEccent_boxProd_pathGraph_quadrants`,
  `Papers.arxiv_2309_06338.natEccent_boxProd_pathGraph_eq_ite`,
  `Papers.arxiv_2309_06338.natEccent_boxProd_pathGraph_corner_ne_add`,
  `Papers.arxiv_2309_06338.natEccent_boxProd_pathGraph_corners_and_le`,
  `Papers.arxiv_2309_06338.eccentricGraph_boxProd_pathGraph_adj_corners`
- `Papers.arxiv_2309_06338.counterexample_grid_eccentricGraph_girth_three_two`,
  `Papers.arxiv_2309_06338.girth_eccentricGraph_boxProd_pathGraph`,
  `Papers.arxiv_2309_06338.girth_eccentricGraph_boxProd_pathGraph_of_four_le`
- `Papers.arxiv_2309_06338.eccentricGraphBoxProdCycleEvenEvenIso`,
  `Papers.arxiv_2309_06338.counterexample_cycle_even_odd_step_one_not_adj`,
  `Papers.arxiv_2309_06338.eccentricGraphBoxProdCycleEvenOddIso`,
  `Papers.arxiv_2309_06338.counterexample_cycle_odd_even_eccentricGraph_girth`,
  `Papers.arxiv_2309_06338.girth_eccentricGraph_boxProd_cycleGraph`,
  `Papers.arxiv_2309_06338.even_girth_eccentricGraph_boxProd_cycleGraph_iff`
- `Papers.arxiv_2309_06338.eccentricGraphBoxProdCycleGraphOddSelfIso`,
  `Papers.arxiv_2309_06338.nonempty_eccentricGraph_boxProd_cycleGraph_iso_self_of_odd`

## Source correspondence

Corresponds to `Verson2.tex`:
- Section 4.2 (lines 1621–1996): grid eccentricity/adjacency formulas and eccentric-girth parity.
- Section 4.3 (lines 1998–2148): `E(C_n □ C_m)` structure, girth classification, and Proposition 2.

## Formalization Notes

See `README.md#formalization-notes` for:
1. `Verson2.tex:1681`: corner eccentricity of `P_m □ P_n` is `m + n - 2` (not `m + n`).
2. `Verson2.tex:1690`: when `(m, n) = (odd ≥ 3, 2)` or `(2, odd ≥ 3)`, `girth(E(P_m □ P_n)) = 6`
   (by Theorem 5), not `4`.
3. `Verson2.tex:2006-2012`: in `E(C_n □ C_m)` (`n` even, `m` odd), consecutive vertices step by
   `± ⌊m / 2⌋ (mod m)` in `C_m` rather than `+1 (mod m)` when `m ≥ 5`.
4. `Verson2.tex:2120-2125`: the displayed equation for `girth(E(C_n □ C_m))` omits the symmetric
   `2 * n` branch when `n` is odd and `m` is even.
-/

public section

namespace Papers.arxiv_2309_06338

open SimpleGraph

/-! ### 1. Binary Product Isomorphism Helpers -/

section ProductIsoHelpers

/-- Two-factor vertex-type family on `Bool` for binary Cartesian product bridges. -/
abbrev boolTwoType.{u} (V₁ V₂ : Type u) : Bool → Type u
  | false => V₁
  | true => V₂

/-- Two-factor graph family on `Bool` for binary Cartesian product bridges. -/
abbrev boolTwoGraph.{u} {V₁ V₂ : Type u} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    ∀ b : Bool, SimpleGraph (boolTwoType V₁ V₂ b)
  | false => G₁
  | true => G₂

/-- Canonical graph isomorphism identifying `G₁ □ G₂` with `piBoxProd` over `Bool`. -/
def boxProdIsoPiBoxProdBool.{u} {V₁ V₂ : Type u} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    G₁ □ G₂ ≃g piBoxProd (boolTwoGraph G₁ G₂) :=
  let eqv : V₁ × V₂ ≃ ∀ b : Bool, boolTwoType V₁ V₂ b :=
    { toFun := fun p b ↦ match b with | false => p.1 | true => p.2
      invFun := fun f ↦ (f false, f true)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ funext fun b ↦ by cases b <;> rfl }
  { toEquiv := eqv
    map_rel_iff' := fun {p q} ↦ by
      rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
      change (piBoxProd (boolTwoGraph G₁ G₂)).Adj (eqv (p₁, p₂)) (eqv (q₁, q₂)) ↔ _
      rw [piBoxProd_adj, boxProd_adj, Bool.exists_bool, Bool.forall_bool, Bool.forall_bool]
      dsimp [eqv, boolTwoGraph]
      tauto }

/-- Commutativity isomorphism `G₁ □ G₂ ≃g G₂ □ G₁` for Cartesian box products. -/
def boxProdCommIso {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    G₁ □ G₂ ≃g G₂ □ G₁ where
  toEquiv := Equiv.prodComm V₁ V₂
  map_rel_iff' {p q} := by
    rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
    rw [boxProd_adj, boxProd_adj, or_comm]; rfl

/-- Componentwise graph isomorphisms induce a Kronecker (`tensorProd`) graph isomorphism. -/
def tensorProdIso {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) :
    G₁.tensorProd G₂ ≃g H₁.tensorProd H₂ where
  toEquiv := Equiv.prodCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' {p q} := by
    rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
    rw [tensorProd_adj, tensorProd_adj]
    simp only [RelIso.coe_fn_toEquiv, Equiv.prodCongr_apply, Prod.map_apply,
      e₁.map_rel_iff, e₂.map_rel_iff]

end ProductIsoHelpers

/-! ### 2. Section 4.2: Grid Graphs `P_m □ P_n` -/

section GridGraphs

private lemma dist_pathGraph_val {n : ℕ} (i j : Fin n) :
    (pathGraph n).dist i j = max i.1 j.1 - min i.1 j.1 := by
  rw [dist_pathGraph]; omega

/-- Four-quadrant vertex-eccentricity formulas for the `m × n` grid `pathGraph m □ pathGraph n`
(`Verson2.tex:1675-1680`, translating 1-indexed `(i₁, j₁) ∈ [1, m] × [1, n]` to 0-indexed
`(i, j) : Fin m × Fin n` with `i₁ = i.1 + 1`, `j₁ = j.1 + 1`, `⌈m/2⌉ = (m + 1) / 2`, and
`⌊m/2⌋ = m / 2`). -/
theorem natEccent_boxProd_pathGraph_quadrants {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (i : Fin m) (j : Fin n) :
    (i.1 + 1 ≤ (m + 1) / 2 ∧ j.1 + 1 ≤ (n + 1) / 2 →
      (pathGraph m □ pathGraph n).natEccent (i, j) =
        (pathGraph m □ pathGraph n).dist (i, j) (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)) ∧
    (m / 2 < i.1 + 1 ∧ n / 2 < j.1 + 1 →
      (pathGraph m □ pathGraph n).natEccent (i, j) =
        (pathGraph m □ pathGraph n).dist (i, j) (⟨0, by omega⟩, ⟨0, by omega⟩)) ∧
    (i.1 + 1 ≤ (m + 1) / 2 ∧ n / 2 < j.1 + 1 →
      (pathGraph m □ pathGraph n).natEccent (i, j) =
        (pathGraph m □ pathGraph n).dist (i, j) (⟨m - 1, by omega⟩, ⟨0, by omega⟩)) ∧
    (m / 2 < i.1 + 1 ∧ j.1 + 1 ≤ (n + 1) / 2 →
      (pathGraph m □ pathGraph n).natEccent (i, j) =
        (pathGraph m □ pathGraph n).dist (i, j) (⟨0, by omega⟩, ⟨n - 1, by omega⟩)) := by
  have hcm : (pathGraph m).Connected := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; exact connected_pathGraph_add_one k
  have hcn : (pathGraph n).Connected := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; exact connected_pathGraph_add_one k
  have hi := i.isLt; have hj := j.isLt
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩ <;>
  · rw [natEccent_boxProd_eq_add hcm hcn, dist_boxProd_eq_add hcm hcn,
      natEccent_pathGraph, natEccent_pathGraph, dist_pathGraph_val, dist_pathGraph_val]
    dsimp; omega

/-- Totalized piecewise form of the four-quadrant grid eccentricity formula
(`Verson2.tex:1675-1680`). -/
theorem natEccent_boxProd_pathGraph_eq_ite {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (i : Fin m) (j : Fin n) :
    (pathGraph m □ pathGraph n).natEccent (i, j) =
      if i.1 + 1 ≤ (m + 1) / 2 ∧ j.1 + 1 ≤ (n + 1) / 2 then
        (pathGraph m □ pathGraph n).dist (i, j) (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)
      else if m / 2 < i.1 + 1 ∧ n / 2 < j.1 + 1 then
        (pathGraph m □ pathGraph n).dist (i, j) (⟨0, by omega⟩, ⟨0, by omega⟩)
      else if i.1 + 1 ≤ (m + 1) / 2 ∧ n / 2 < j.1 + 1 then
        (pathGraph m □ pathGraph n).dist (i, j) (⟨m - 1, by omega⟩, ⟨0, by omega⟩)
      else
        (pathGraph m □ pathGraph n).dist (i, j) (⟨0, by omega⟩, ⟨n - 1, by omega⟩) := by
  obtain ⟨q1, q2, q3, q4⟩ := natEccent_boxProd_pathGraph_quadrants hm hn i j
  split_ifs with h1 h2 h3
  · exact q1 h1
  · exact q2 h2
  · exact q3 h3
  · exact q4 ⟨by omega, by omega⟩

/-- **Counterexample to literal `m + n` corner eccentricity** (`Verson2.tex:1681`): for every
`2 ≤ m` and `2 ≤ n`, the corner `(0, 0)` of `pathGraph m □ pathGraph n` has eccentricity
`m + n - 2`, which is strictly smaller than (hence unequal to) `m + n`. -/
theorem natEccent_boxProd_pathGraph_corner_ne_add {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (pathGraph m □ pathGraph n).natEccent (⟨0, by omega⟩, ⟨0, by omega⟩) = m + n - 2 ∧
      (pathGraph m □ pathGraph n).natEccent (⟨0, by omega⟩, ⟨0, by omega⟩) ≠ m + n := by
  have hcm : (pathGraph m).Connected := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; exact connected_pathGraph_add_one k
  have hcn : (pathGraph n).Connected := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; exact connected_pathGraph_add_one k
  rw [natEccent_boxProd_eq_add hcm hcn, natEccent_pathGraph, natEccent_pathGraph]
  dsimp; omega

/-- **Sharp corner maximum-eccentricity theorem** (`Verson2.tex:1681`, repaired): on
`pathGraph m □ pathGraph n` (`2 ≤ m, 2 ≤ n`), all four corners have eccentricity `m + n - 2`, and
every vertex `(i, j)` has eccentricity `≤ m + n - 2`. -/
theorem natEccent_boxProd_pathGraph_corners_and_le {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (pathGraph m □ pathGraph n).natEccent (⟨0, by omega⟩, ⟨0, by omega⟩) = m + n - 2 ∧
      (pathGraph m □ pathGraph n).natEccent (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = m + n - 2 ∧
      (pathGraph m □ pathGraph n).natEccent (⟨m - 1, by omega⟩, ⟨0, by omega⟩) = m + n - 2 ∧
      (pathGraph m □ pathGraph n).natEccent (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) = m + n - 2 ∧
      ∀ p : Fin m × Fin n, (pathGraph m □ pathGraph n).natEccent p ≤ m + n - 2 := by
  have hcm : (pathGraph m).Connected := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; exact connected_pathGraph_add_one k
  have hcn : (pathGraph n).Connected := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; exact connected_pathGraph_add_one k
  refine ⟨?_, ?_, ?_, ?_, fun ⟨i, j⟩ ↦ ?_⟩
  · rw [natEccent_boxProd_eq_add hcm hcn, natEccent_pathGraph, natEccent_pathGraph]; dsimp; omega
  · rw [natEccent_boxProd_eq_add hcm hcn, natEccent_pathGraph, natEccent_pathGraph]; dsimp; omega
  · rw [natEccent_boxProd_eq_add hcm hcn, natEccent_pathGraph, natEccent_pathGraph]; dsimp; omega
  · rw [natEccent_boxProd_eq_add hcm hcn, natEccent_pathGraph, natEccent_pathGraph]; dsimp; omega
  · have hi := i.isLt; have hj := j.isLt
    rw [natEccent_boxProd_eq_add hcm hcn, natEccent_pathGraph, natEccent_pathGraph]
    omega

/-- Four-quadrant eccentric-graph corner adjacency in `pathGraph m □ pathGraph n`
(`Verson2.tex:1683-1688`). -/
theorem eccentricGraph_boxProd_pathGraph_adj_corners {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (i : Fin m) (j : Fin n) :
    (i.1 + 1 ≤ (m + 1) / 2 ∧ j.1 + 1 ≤ (n + 1) / 2 →
      (pathGraph m □ pathGraph n).eccentricGraph.Adj (i, j)
        (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)) ∧
    (m / 2 < i.1 + 1 ∧ n / 2 < j.1 + 1 →
      (pathGraph m □ pathGraph n).eccentricGraph.Adj (i, j)
        (⟨0, by omega⟩, ⟨0, by omega⟩)) ∧
    (i.1 + 1 ≤ (m + 1) / 2 ∧ n / 2 < j.1 + 1 →
      (pathGraph m □ pathGraph n).eccentricGraph.Adj (i, j)
        (⟨m - 1, by omega⟩, ⟨0, by omega⟩)) ∧
    (m / 2 < i.1 + 1 ∧ j.1 + 1 ≤ (n + 1) / 2 →
      (pathGraph m □ pathGraph n).eccentricGraph.Adj (i, j)
        (⟨0, by omega⟩, ⟨n - 1, by omega⟩)) := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hi := i.isLt; have hj := j.isLt
  refine ⟨fun ⟨h1, h2⟩ ↦ Or.inr ?_, fun ⟨h1, h2⟩ ↦ Or.inr ?_,
    fun ⟨h1, h2⟩ ↦ Or.inr ?_, fun ⟨h1, h2⟩ ↦ Or.inr ?_⟩ <;>
  · rw [isEccentricTo_boxProd_iff, isEccentricTo_pathGraph_iff hm, isEccentricTo_pathGraph_iff hn]
    dsimp; omega

private lemma girth_eccentricGraph_pathGraph_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    (pathGraph k).eccentricGraph.girth = if Even k then 0 else 3 := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  have : Nontrivial (Fin (d + 1)) := Fin.nontrivial_iff_two_le.mpr hk
  have hT : (pathGraph (d + 1)).IsTree := isTree_pathGraph_add_one d
  have hdiam : (pathGraph (d + 1)).diam = d := diam_pathGraph (d + 1)
  split_ifs with heven
  · have hodd_d : Odd (pathGraph (d + 1)).diam := by
      rw [hdiam]; obtain ⟨r, hr⟩ := heven; refine ⟨r - 1, by omega⟩
    have huniq : HasUniqueDiametricalPath (pathGraph (d + 1)) := by
      rw [hasUniqueDiametricalPath_iff_unique_pair_of_isTree hT]
      refine ⟨⟨0, by omega⟩, ⟨d, by omega⟩, ?_, fun x y hxy ↦ ?_⟩
      · rw [dist_pathGraph_val, hdiam]; dsimp; omega
      · rw [dist_pathGraph_val, hdiam] at hxy
        have hx := x.isLt; have hy := y.isLt
        rw [Sym2.eq_iff]
        rcases le_or_gt x.1 y.1 with hle | hgt
        · left; exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
        · right; exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
    exact (girth_eccentricGraph_eq_zero_iff_of_isTree hT).mpr ⟨hodd_d, huniq⟩
  · have heven_d : Even (pathGraph (d + 1)).diam := by
      rw [hdiam]
      obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp heven
      exact ⟨r, by omega⟩
    exact hT.girth_eccentricGraph_eq_three_of_even_diam heven_d

private lemma isC4Free_eccentricGraph_pathGraph_of_odd {k : ℕ} (hk : 2 ≤ k) (hodd : Odd k) :
    IsC4Free (pathGraph k).eccentricGraph := by
  have hk3 : 3 ≤ k := by obtain ⟨r, rfl⟩ := hodd; omega
  exact (Iso.isC4Free_iff (eccentricGraphPathGraphOddOfThreeLeIso hk3 hodd)).mp
    (isC4Free_oddPathEccentricModel ((k - 3) / 2))

private lemma nonempty_pathGraph_iso_two_iff {k : ℕ} :
    Nonempty (pathGraph k ≃g pathGraph 2) ↔ k = 2 := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ ⟨h ▸ SimpleGraph.Iso.refl⟩⟩
  simpa using Fintype.card_eq.mpr ⟨e.toEquiv⟩

/-- **Sharp classification of the eccentric girth of a grid graph** (`Verson2.tex:1690`, repaired
via Theorem 5): for all `2 ≤ m` and `2 ≤ n`, `(pathGraph m □ pathGraph n).eccentricGraph.girth` is:
- `0` if both `m` and `n` are even,
- `3` if both `m` and `n` are odd,
- `6` if `(m = 2 ∧ Odd n) ∨ (Odd m ∧ n = 2)`,
- `4` otherwise (when one of `m, n` is odd and the other is even `≥ 4`). -/
theorem girth_eccentricGraph_boxProd_pathGraph {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (pathGraph m □ pathGraph n).eccentricGraph.girth =
      if Even m ∧ Even n then 0
      else if Odd m ∧ Odd n then 3
      else if (m = 2 ∧ Odd n) ∨ (Odd m ∧ n = 2) then 6
      else 4 := by
  let V := boolTwoType (Fin m) (Fin n)
  let T := boolTwoGraph (pathGraph m) (pathGraph n)
  have : ∀ i : Bool, Finite (V i) := fun i ↦ by cases i <;> infer_instance
  have : ∀ i : Bool, Nontrivial (V i) := fun i ↦ by
    cases i
    · exact Fin.nontrivial_iff_two_le.mpr hm
    · exact Fin.nontrivial_iff_two_le.mpr hn
  have hT : ∀ i : Bool, (T i).IsTree := fun i ↦ by
    cases i
    · obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩; exact isTree_pathGraph_add_one a
    · obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩; exact isTree_pathGraph_add_one b
  rw [SimpleGraph.Iso.girth_eq
      (boxProdIsoPiBoxProdBool (pathGraph m) (pathGraph n)).eccentricGraphIso]
  have hmain := girth_eccentricGraph_piBoxProd_trees hT
  have hg0 : (T false).eccentricGraph.girth = if Even m then 0 else 3 :=
    girth_eccentricGraph_pathGraph_of_two_le hm
  have hg1 : (T true).eccentricGraph.girth = if Even n then 0 else 3 :=
    girth_eccentricGraph_pathGraph_of_two_le hn
  have hall0_iff : (∀ i : Bool, (T i).eccentricGraph.girth = 0) ↔ Even m ∧ Even n := by
    rw [Bool.forall_bool, hg0, hg1]
    by_cases em : Even m <;> by_cases en : Even n <;> simp [em, en]
  have hall3_iff : (∀ i : Bool, (T i).eccentricGraph.girth = 3) ↔ Odd m ∧ Odd n := by
    rw [Bool.forall_bool, hg0, hg1, ← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd]
    by_cases em : Even m <;> by_cases en : Even n <;> simp [em, en]
  have hex6_iff :
      (∃ i₀ : Bool, (∃ j : Bool, j ≠ i₀) ∧ IsC4Free (T i₀).eccentricGraph ∧
        (T i₀).eccentricGraph.girth = 3 ∧
        ∀ j : Bool, j ≠ i₀ → Nonempty (T j ≃g pathGraph 2)) ↔
      (m = 2 ∧ Odd n) ∨ (Odd m ∧ n = 2) := by
    rw [Bool.exists_bool]
    have h0 : ((∃ j : Bool, j ≠ false) ∧ IsC4Free (T false).eccentricGraph ∧
        (T false).eccentricGraph.girth = 3 ∧
        ∀ j : Bool, j ≠ false → Nonempty (T j ≃g pathGraph 2)) ↔ Odd m ∧ n = 2 := by
      have hj0 : ∃ j : Bool, j ≠ false := ⟨true, by decide⟩
      have hall_j0 : (∀ j : Bool, j ≠ false → Nonempty (T j ≃g pathGraph 2)) ↔ n = 2 := by
        rw [Bool.forall_bool]
        simpa using nonempty_pathGraph_iso_two_iff (k := n)
      rw [hall_j0, hg0]
      constructor
      · rintro ⟨_, _, h3, hn2⟩
        have hoddm : Odd m := Nat.not_even_iff_odd.mp fun em ↦ by simp [em] at h3
        exact ⟨hoddm, hn2⟩
      · rintro ⟨hoddm, hn2⟩
        have nem : ¬ Even m := Nat.not_even_iff_odd.mpr hoddm
        exact ⟨hj0, isC4Free_eccentricGraph_pathGraph_of_odd hm hoddm, by simp [nem], hn2⟩
    have h1 : ((∃ j : Bool, j ≠ true) ∧ IsC4Free (T true).eccentricGraph ∧
        (T true).eccentricGraph.girth = 3 ∧
        ∀ j : Bool, j ≠ true → Nonempty (T j ≃g pathGraph 2)) ↔ m = 2 ∧ Odd n := by
      have hj1 : ∃ j : Bool, j ≠ true := ⟨false, by decide⟩
      have hall_j1 : (∀ j : Bool, j ≠ true → Nonempty (T j ≃g pathGraph 2)) ↔ m = 2 := by
        rw [Bool.forall_bool]
        simpa using nonempty_pathGraph_iso_two_iff (k := m)
      rw [hall_j1, hg1]
      constructor
      · rintro ⟨_, _, h3, hm2⟩
        have hoddn : Odd n := Nat.not_even_iff_odd.mp fun en ↦ by simp [en] at h3
        exact ⟨hm2, hoddn⟩
      · rintro ⟨hm2, hoddn⟩
        have nen : ¬ Even n := Nat.not_even_iff_odd.mpr hoddn
        exact ⟨hj1, isC4Free_eccentricGraph_pathGraph_of_odd hn hoddn, by simp [nen], hm2⟩
    rw [h0, h1, or_comm]
  split_ifs with hee hoo h6
  · exact hmain.1 (hall0_iff.mpr hee)
  · exact hmain.2.1 (hall3_iff.mpr hoo)
  · exact hmain.2.2.1 (hex6_iff.mpr h6)
  · exact hmain.2.2.2 (mt hall0_iff.mp hee) (mt hall3_iff.mp hoo) (mt hex6_iff.mp h6)

/-- **Counterexample to the unguarded mixed-parity grid prose** (`Verson2.tex:1690`): for `m = 3`
(odd, `≥ 2`) and `n = 2` (even, `≥ 2`), exactly one of `m` and `n` is even, yet
`(pathGraph 3 □ pathGraph 2).eccentricGraph.girth = 6` (`≠ 4`). -/
theorem counterexample_grid_eccentricGraph_girth_three_two :
    Odd 3 ∧ Even 2 ∧ (pathGraph 3 □ pathGraph 2).eccentricGraph.girth = 6 ∧
      (pathGraph 3 □ pathGraph 2).eccentricGraph.girth ≠ 4 := by
  have hg := girth_eccentricGraph_boxProd_pathGraph (m := 3) (n := 2) (by decide) (by decide)
  have ho3 : Odd 3 := by decide
  have he2 : Even 2 := by decide
  have hne3 : ¬ Even 3 := by decide
  have hno2 : ¬ Odd 2 := by decide
  simp only [ho3, he2, hne3, hno2, and_false, false_and, true_and, or_true, ↓reduceIte] at hg
  exact ⟨ho3, he2, hg, by omega⟩

/-- For every odd `m ≥ 3`, `(pathGraph m □ pathGraph 2).eccentricGraph.girth = 6`. -/
theorem girth_eccentricGraph_pathGraph_odd_boxProd_two {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    (pathGraph m □ pathGraph 2).eccentricGraph.girth = 6 := by
  rw [girth_eccentricGraph_boxProd_pathGraph (by omega) (by decide)]
  have hnem : ¬ Even m := Nat.not_even_iff_odd.mpr hodd
  have hno2 : ¬ Odd 2 := by decide
  simp [hodd, hnem, hno2]

/-- Whenever `4 ≤ m` and `4 ≤ n` (excluding the `P₂` boundary), the three-branch parity rule of
`Verson2.tex:1690` holds verbatim. -/
theorem girth_eccentricGraph_boxProd_pathGraph_of_four_le {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    (pathGraph m □ pathGraph n).eccentricGraph.girth =
      if Even m ∧ Even n then 0
      else if Odd m ∧ Odd n then 3
      else 4 := by
  rw [girth_eccentricGraph_boxProd_pathGraph (by omega) (by omega)]
  have hm2 : m ≠ 2 := by omega
  have hn2 : n ≠ 2 := by omega
  simp [hm2, hn2]

end GridGraphs

/-! ### 3. Section 4.3: Cartesian Products of Two Cycle Graphs -/

section CycleProducts

private def disjointEdgesTensorIso (a b : ℕ) :
    (disjointEdgesGraph a).tensorProd (disjointEdgesGraph b) ≃g
      disjointEdgesGraph (2 * a * b) := by
  let eqvIdx : (Fin a × Fin b) × Fin 2 ≃ Fin (2 * a * b) :=
    ((Equiv.prodAssoc (Fin a) (Fin b) (Fin 2)).trans
      (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv)).trans
      (finProdFinEquiv.trans (finCongr (by ring)))
  let eqvAll : (Fin a × Bool) × (Fin b × Bool) ≃ Fin (2 * a * b) × Bool :=
    { toFun := fun ((i, s), (j, t)) ↦ (eqvIdx ((i, j), if s == t then 0 else 1), s)
      invFun := fun (u, s) ↦
        let p := eqvIdx.symm u
        ((p.1.1, s), (p.1.2, if p.2.1 = 0 then s else !s))
      left_inv := fun ((i, s), (j, t)) ↦ by
        dsimp
        rw [Equiv.symm_apply_apply]
        cases s <;> cases t <;> rfl
      right_inv := fun (u, s) ↦ by
        obtain ⟨⟨⟨i, j⟩, p⟩, rfl⟩ := eqvIdx.surjective u
        dsimp
        rw [Equiv.symm_apply_apply]
        fin_cases p <;> cases s <;> rfl }
  refine
    { toEquiv := eqvAll
      map_rel_iff' := fun {x y} ↦ ?_ }
  rcases x with ⟨⟨i₁, s₁⟩, ⟨j₁, t₁⟩⟩
  rcases y with ⟨⟨i₂, s₂⟩, ⟨j₂, t₂⟩⟩
  rw [disjointEdgesGraph_adj, tensorProd_adj, disjointEdgesGraph_adj, disjointEdgesGraph_adj]
  dsimp [eqvAll]
  rw [eqvIdx.injective.eq_iff, Prod.mk.injEq, Prod.mk.injEq]
  cases s₁ <;> cases t₁ <;> cases s₂ <;> cases t₂ <;> simp

private lemma connected_cycleGraph_of_two_le {n : ℕ} (hn : 2 ≤ n) : (cycleGraph n).Connected := by
  by_cases hn2 : n = 2
  · subst hn2
    rw [cycleGraph_two_eq_top]
    exact connected_top
  · have hn3 : 3 ≤ n := by omega
    have : NeZero n := ⟨by omega⟩
    have hstep : ∀ (m : ℕ) (i : Fin n), (cycleGraph n).Reachable i (i + Fin.ofNat n m) := by
      intro m
      induction m with
      | zero =>
        intro i
        have h0 : i + Fin.ofNat n 0 = i := by ext; simp
        rw [h0]
      | succ m ih =>
        intro i
        have hadj : (cycleGraph n).Adj i (i + 1) := TauCeti.cycleGraph_adj_add_one hn3 i
        have hEq : i + 1 + Fin.ofNat n m = i + Fin.ofNat n (m + 1) := by
          rw [add_assoc]; congr 1; ext
          simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one' n,
            Nat.mod_eq_of_lt (by omega : 1 < n), Nat.add_mod_mod, Nat.add_comm 1 m]
        exact hadj.reachable.trans (hEq ▸ ih (i + 1))
    refine ⟨fun u v ↦ ?_⟩
    have hu : (cycleGraph n).Reachable 0 u := by
      have hEq : (0 : Fin n) + Fin.ofNat n u.1 = u := by ext; simp
      exact hEq ▸ hstep u.1 0
    have hv : (cycleGraph n).Reachable 0 v := by
      have hEq : (0 : Fin n) + Fin.ofNat n v.1 = v := by ext; simp
      exact hEq ▸ hstep v.1 0
    exact hu.symm.trans hv

private lemma cycleGraph_adj_iff_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (x y : Fin n) :
    (cycleGraph n).Adj x y ↔ y = x + 1 ∨ x = y + 1 :=
  ⟨TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj, fun h ↦
    h.elim (fun hy ↦ hy ▸ TauCeti.cycleGraph_adj_add_one hn x)
      (fun hx ↦ (hx ▸ TauCeti.cycleGraph_adj_add_one hn y).symm)⟩

/-- Even–even cycle product structure (`Verson2.tex:2000-2002`): for all `1 ≤ a` and `1 ≤ b`,
`(cycleGraph (2 * a) □ cycleGraph (2 * b)).eccentricGraph` is isomorphic to
`disjointEdgesGraph (2 * a * b)` (`(2ab) K₂`). -/
def eccentricGraphBoxProdCycleEvenEvenIso {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (cycleGraph (2 * a) □ cycleGraph (2 * b)).eccentricGraph ≃g
      disjointEdgesGraph (2 * a * b) := by
  have : Nontrivial (Fin (2 * a)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have : Nontrivial (Fin (2 * b)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  exact (eccentricGraphBoxProdIsoTensorProdOfConstNatEccent
    (connected_cycleGraph_of_two_le (by omega))
    (connected_cycleGraph_of_two_le (by omega))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)).trans
    ((tensorProdIso (eccentricGraphCycleGraphEvenIso ha)
      (eccentricGraphCycleGraphEvenIso hb)).trans (disjointEdgesTensorIso a b))

/-- **Counterexample to the literal `+1` odd-cycle step in `E(C_n □ C_m)`**
(`Verson2.tex:2006-2012`): on `cycleGraph 4 □ cycleGraph 5` (`n = 4` even, `m = 5` odd), `(0, 0)`
(1-indexed `(1, 1)`) and `(2, 1)` (1-indexed `(n/2 + 1, 2) = (3, 2)`) are *not* adjacent in
`(cycleGraph 4 □ cycleGraph 5).eccentricGraph`. -/
theorem counterexample_cycle_even_odd_step_one_not_adj :
    Even 4 ∧ Odd 5 ∧ ¬ (cycleGraph 4 □ cycleGraph 5).eccentricGraph.Adj (0, 0) (2, 1) := by
  refine ⟨by decide, by decide, fun hadj ↦ ?_⟩
  rw [eccentricGraph_boxProd_eq_tensorProd_of_const_natEccent
    (connected_cycleGraph_of_two_le (by decide))
    (connected_cycleGraph_of_two_le (by decide))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp), tensorProd_adj] at hadj
  have h5 := (eccentricGraph_cycleGraph_odd_adj (k := 2) (by decide) 0 1).mp hadj.2
  revert h5; decide

private def cycleDoubleOddEquiv {b : ℕ} (hb : 1 ≤ b) :
    Fin (2 * (2 * b + 1)) ≃ Bool × Fin (2 * b + 1) where
  toFun k := (decide (k.1 % 2 = 1), ⟨k.1 % (2 * b + 1), Nat.mod_lt _ (by omega)⟩)
  invFun p :=
    if decide (p.2.1 % 2 = 1) = p.1 then ⟨p.2.1, by omega⟩
    else ⟨p.2.1 + (2 * b + 1), by omega⟩
  left_inv k := by
    have hk := k.isLt
    dsimp
    by_cases hlt : k.1 < 2 * b + 1
    · simp [Nat.mod_eq_of_lt hlt]
    · have hmod : k.1 % (2 * b + 1) = k.1 - (2 * b + 1) := by
        rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
      have hpar : decide ((k.1 - (2 * b + 1)) % 2 = 1) ≠ decide (k.1 % 2 = 1) := by
        rcases Nat.mod_two_eq_zero_or_one k.1 with h0 | h1
        · have hsub1 : (k.1 - (2 * b + 1)) % 2 = 1 := by omega
          simp [h0, hsub1]
        · have hsub0 : (k.1 - (2 * b + 1)) % 2 = 0 := by omega
          simp [h1, hsub0]
      simp only [hmod, hpar, ↓reduceIte]
      ext; dsimp; omega
  right_inv := by
    rintro ⟨s, r⟩
    have hr := r.isLt
    dsimp
    by_cases hs : decide (r.1 % 2 = 1) = s
    · simp [hs, Nat.mod_eq_of_lt hr]
    · have hmod : (r.1 + (2 * b + 1)) % (2 * b + 1) = r.1 := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
      have hpar : decide ((r.1 + (2 * b + 1)) % 2 = 1) = s := by
        cases s <;> rcases Nat.mod_two_eq_zero_or_one r.1 with h0 | h1
        · exact (hs (by simp [h0])).elim
        · have hadd0 : (r.1 + (2 * b + 1)) % 2 = 0 := by omega
          simp [hadd0]
        · have hadd1 : (r.1 + (2 * b + 1)) % 2 = 1 := by omega
          simp [hadd1]
        · exact (hs (by simp [h1])).elim
      simp only [hs, ↓reduceIte, hmod, hpar]

private lemma cycleDoubleOddEquiv_add_one {b : ℕ} (hb : 1 ≤ b) (k : Fin (2 * (2 * b + 1))) :
    have : NeZero (2 * (2 * b + 1)) := ⟨by omega⟩
    have : NeZero (2 * b + 1) := ⟨by omega⟩
    cycleDoubleOddEquiv hb (k + 1) =
      (!(cycleDoubleOddEquiv hb k).1, (cycleDoubleOddEquiv hb k).2 + 1) := by
  intro _ _
  have : NeZero (2 * (2 * b + 1)) := ⟨by omega⟩
  have : NeZero (2 * b + 1) := ⟨by omega⟩
  have hk := k.isLt
  have hk1_val : (k + 1).1 = if k.1 + 1 < 2 * (2 * b + 1) then k.1 + 1 else 0 := by
    rw [Fin.val_add, Fin.val_one' (2 * (2 * b + 1)),
      Nat.mod_eq_of_lt (by omega : 1 < 2 * (2 * b + 1))]
    by_cases h : k.1 + 1 < 2 * (2 * b + 1)
    · simp [h, Nat.mod_eq_of_lt h]
    · have heq : k.1 + 1 = 2 * (2 * b + 1) := by omega
      simp [heq]
  refine Prod.ext ?_ (Fin.ext ?_)
  · dsimp [cycleDoubleOddEquiv]
    rw [hk1_val]
    split_ifs with h
    · rcases Nat.mod_two_eq_zero_or_one k.1 with h0 | h1
      · have hadd1 : (k.1 + 1) % 2 = 1 := by omega
        simp [h0, hadd1]
      · have hadd0 : (k.1 + 1) % 2 = 0 := by omega
        simp [h1, hadd0]
    · have hk_odd : k.1 % 2 = 1 := by omega
      simp [hk_odd]
  · change (k + 1).1 % (2 * b + 1) =
        ((⟨k.1 % (2 * b + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * b + 1)) + 1).1
    rw [hk1_val, Fin.val_add, Fin.val_one' (2 * b + 1),
      Nat.mod_eq_of_lt (by omega : 1 < 2 * b + 1)]
    dsimp
    split_ifs with h
    · rw [Nat.mod_add_mod]
    · have hk_eq : k.1 = (2 * b + 1) + 2 * b := by omega
      have hmod : k.1 % (2 * b + 1) + 1 = 2 * b + 1 := by
        rw [hk_eq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      simp [hmod]

private def disjointEdgesTensorCycleOddIso (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    (disjointEdgesGraph a).tensorProd (cycleGraph (2 * b + 1)) ≃g
      disjointCyclesGraph a (2 * (2 * b + 1)) := by
  let φ := cycleDoubleOddEquiv hb
  let eqv : (Fin a × Bool) × Fin (2 * b + 1) ≃ Fin a × Fin (2 * (2 * b + 1)) :=
    { toFun := fun ((i, s), r) ↦ (i, φ.symm (s, r))
      invFun := fun (i, k) ↦ ((i, (φ k).1), (φ k).2)
      left_inv := fun ((i, s), r) ↦ by simp
      right_inv := fun (i, k) ↦ by simp }
  refine
    { toEquiv := eqv
      map_rel_iff' := fun {x y} ↦ ?_ }
  have : NeZero (2 * (2 * b + 1)) := ⟨by omega⟩
  have : NeZero (2 * b + 1) := ⟨by omega⟩
  obtain ⟨⟨i₁, k₁⟩, rfl⟩ := eqv.symm.surjective x
  obtain ⟨⟨i₂, k₂⟩, rfl⟩ := eqv.symm.surjective y
  change (disjointCyclesGraph a (2 * (2 * b + 1))).Adj (eqv (eqv.symm (i₁, k₁)))
      (eqv (eqv.symm (i₂, k₂))) ↔ _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, disjointCyclesGraph_adj, tensorProd_adj,
    disjointEdgesGraph_adj, cycleGraph_adj_iff_add_one (by omega),
    cycleGraph_adj_iff_add_one (by omega)]
  dsimp [eqv]
  rw [and_assoc]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro (rfl | rfl)
    · rw [cycleDoubleOddEquiv_add_one hb k₁]
      exact ⟨by dsimp; cases (φ k₁).1 <;> decide, Or.inl rfl⟩
    · rw [cycleDoubleOddEquiv_add_one hb k₂]
      exact ⟨by dsimp; cases (φ k₂).1 <;> decide, Or.inr rfl⟩
  · rintro ⟨hs_ne, hr | hr⟩
    · left
      have hs_eq : (φ k₂).1 = !(φ k₁).1 := by
        revert hs_ne; cases (φ k₁).1 <;> cases (φ k₂).1 <;> decide
      exact φ.injective (Prod.ext hs_eq hr |>.trans (cycleDoubleOddEquiv_add_one hb k₁).symm)
    · right
      have hs_eq : (φ k₁).1 = !(φ k₂).1 := by
        revert hs_ne; cases (φ k₁).1 <;> cases (φ k₂).1 <;> decide
      exact φ.injective (Prod.ext hs_eq hr |>.trans (cycleDoubleOddEquiv_add_one hb k₂).symm)

/-- **Repaired even–odd cycle product structure** (`Verson2.tex:2004-2013`): for all `1 ≤ a` and
`1 ≤ b`, `(cycleGraph (2 * a) □ cycleGraph (2 * b + 1)).eccentricGraph` is isomorphic to
`disjointCyclesGraph a (2 * (2 * b + 1))` (`a` vertex-disjoint cycles of length `2 * (2 * b + 1)`),
obtained by stepping by `+a (mod 2a)` in the first coordinate and `+b (mod 2b + 1)` in the second
coordinate. -/
def eccentricGraphBoxProdCycleEvenOddIso {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (cycleGraph (2 * a) □ cycleGraph (2 * b + 1)).eccentricGraph ≃g
      disjointCyclesGraph a (2 * (2 * b + 1)) := by
  have : Nontrivial (Fin (2 * a)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have : Nontrivial (Fin (2 * b + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  exact (eccentricGraphBoxProdIsoTensorProdOfConstNatEccent
    (connected_cycleGraph_of_two_le (by omega))
    (connected_cycleGraph_of_two_le (by omega))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)).trans
    ((tensorProdIso (eccentricGraphCycleGraphEvenIso ha)
      (eccentricGraphCycleGraphOddIso hb)).trans (disjointEdgesTensorCycleOddIso a hb))

/-- Consecutive vertices along each of the `a` repaired `2(2b + 1)`-cycles of
`eccentricGraphBoxProdCycleEvenOddIso` are adjacent in
`(cycleGraph (2 * a) □ cycleGraph (2 * b + 1)).eccentricGraph`. -/
theorem eccentricGraph_boxProd_cycleEvenOdd_adj_succ {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (i : Fin a) (k : Fin (2 * (2 * b + 1))) :
    have : NeZero (2 * (2 * b + 1)) := ⟨by omega⟩
    (cycleGraph (2 * a) □ cycleGraph (2 * b + 1)).eccentricGraph.Adj
      ((eccentricGraphBoxProdCycleEvenOddIso ha hb).symm (i, k))
      ((eccentricGraphBoxProdCycleEvenOddIso ha hb).symm (i, k + 1)) := by
  intro _
  rw [(eccentricGraphBoxProdCycleEvenOddIso ha hb).symm.map_rel_iff, disjointCyclesGraph_adj]
  exact ⟨rfl, TauCeti.cycleGraph_adj_add_one (by omega) k⟩

private def cycleGraphIsoDisjointCyclesOne (m : ℕ) :
    cycleGraph m ≃g disjointCyclesGraph 1 m where
  toFun x := (0, x)
  invFun p := p.2
  left_inv _ := rfl
  right_inv p := Prod.ext (Subsingleton.elim 0 p.1) rfl
  map_rel_iff' := by intro x y; simp [disjointCyclesGraph_adj]

private lemma girth_eccentricGraph_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).eccentricGraph.girth = if Even n then 0 else n := by
  split_ifs with heven
  · obtain ⟨a, ha⟩ := heven
    have ha_eq : n = 2 * a := by omega
    subst ha_eq
    have ha1 : 1 ≤ a := by omega
    exact (SimpleGraph.Iso.girth_eq (eccentricGraphCycleGraphEvenIso ha1)).trans
      (isAcyclic_disjointEdgesGraph a).girth_eq_zero
  · obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp heven
    subst hb
    have hb1 : 1 ≤ b := by omega
    exact (SimpleGraph.Iso.girth_eq (eccentricGraphCycleGraphOddIso hb1)).trans
      ((SimpleGraph.Iso.girth_eq (cycleGraphIsoDisjointCyclesOne (2 * b + 1))).trans
        (girth_disjointCyclesGraph (le_refl 1) (by omega)))

/-- Triangle-product observation (`Verson2.tex:2062`, Figure 13):
`(cycleGraph 3 □ cycleGraph 3).eccentricGraph.girth = 3`. -/
theorem girth_eccentricGraph_boxProd_cycleGraph_three :
    (cycleGraph 3 □ cycleGraph 3).eccentricGraph.girth = 3 := by
  let V := boolTwoType (Fin 3) (Fin 3)
  let G := boolTwoGraph (cycleGraph 3) (cycleGraph 3)
  have : ∀ i : Bool, Finite (V i) := fun i ↦ by cases i <;> infer_instance
  have : ∀ i : Bool, Nontrivial (V i) := fun i ↦ by cases i <;> infer_instance
  rw [SimpleGraph.Iso.girth_eq
      (boxProdIsoPiBoxProdBool (cycleGraph 3) (cycleGraph 3)).eccentricGraphIso]
  refine girth_eccentricGraph_piBoxProd_eq_three_iff.mpr fun i ↦ ?_
  have hg3 := girth_eccentricGraph_cycleGraph_of_three_le (n := 3) (by decide)
  have hne : ¬ Even 3 := by decide
  simp only [hne, ↓reduceIte] at hg3
  cases i <;> exact hg3

/-- **Sharp classification of the eccentric girth of `cycleGraph n □ cycleGraph m`**
(`Verson2.tex:2120-2125`, repaired by restoring the symmetric `2 * n` branch for `Odd n ∧ Even m`):
for all `3 ≤ n` and `3 ≤ m`, `(cycleGraph n □ cycleGraph m).eccentricGraph.girth` is:
- `0` if both `n` and `m` are even,
- `3` if `n = 3 ∧ m = 3`,
- `2 * m` if `n` is even and `m` is odd,
- `2 * n` if `n` is odd and `m` is even,
- `4` otherwise (when `n` and `m` are both odd and not both `3`). -/
theorem girth_eccentricGraph_boxProd_cycleGraph {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    (cycleGraph n □ cycleGraph m).eccentricGraph.girth =
      if Even n ∧ Even m then 0
      else if n = 3 ∧ m = 3 then 3
      else if Even n ∧ Odd m then 2 * m
      else if Odd n ∧ Even m then 2 * n
      else 4 := by
  split_ifs with hee h33 heo hoe
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hee
    have hn_eq : n = 2 * a := by omega
    have hm_eq : m = 2 * b := by omega
    subst hn_eq; subst hm_eq
    exact (SimpleGraph.Iso.girth_eq (eccentricGraphBoxProdCycleEvenEvenIso
      (by omega) (by omega))).trans (isAcyclic_disjointEdgesGraph _).girth_eq_zero
  · rw [h33.1, h33.2]
    exact girth_eccentricGraph_boxProd_cycleGraph_three
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := heo
    have hn_eq : n = 2 * a := by omega
    subst hn_eq; subst hb
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    exact (SimpleGraph.Iso.girth_eq (eccentricGraphBoxProdCycleEvenOddIso ha1 hb1)).trans
      (girth_disjointCyclesGraph ha1 (by omega))
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hoe
    have hm_eq : m = 2 * b := by omega
    subst ha; subst hm_eq
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    exact (SimpleGraph.Iso.girth_eq
      ((boxProdCommIso (cycleGraph (2 * a + 1)) (cycleGraph (2 * b))).eccentricGraphIso.trans
        (eccentricGraphBoxProdCycleEvenOddIso hb1 ha1))).trans
      (girth_disjointCyclesGraph hb1 (by omega))
  · -- Remaining case: `Odd n ∧ Odd m ∧ ¬ (n = 3 ∧ m = 3)` -> Theorem 4 gives `4`.
    have hon : Odd n := by
      rw [← Nat.not_even_iff_odd]; intro en
      rcases Nat.even_or_odd m with em | om
      · exact hee ⟨en, em⟩
      · exact heo ⟨en, om⟩
    have hom : Odd m := by
      rw [← Nat.not_even_iff_odd]; intro em
      exact hoe ⟨hon, em⟩
    have hnen : ¬ Even n := Nat.not_even_iff_odd.mpr hon
    have hnem : ¬ Even m := Nat.not_even_iff_odd.mpr hom
    let V := boolTwoType (Fin n) (Fin m)
    let G := boolTwoGraph (cycleGraph n) (cycleGraph m)
    have : ∀ i : Bool, Finite (V i) := fun i ↦ by cases i <;> infer_instance
    have : ∀ i : Bool, Nontrivial (V i) := fun i ↦ by
      cases i
      · exact Fin.nontrivial_iff_two_le.mpr (by omega)
      · exact Fin.nontrivial_iff_two_le.mpr (by omega)
    have hconn : ∀ i : Bool, (G i).Connected := fun i ↦ by
      cases i
      · exact connected_cycleGraph_of_two_le (by omega)
      · exact connected_cycleGraph_of_two_le (by omega)
    have hg0 : (G false).eccentricGraph.girth = n := by
      simpa [hnen] using girth_eccentricGraph_cycleGraph_of_three_le hn
    have hg1 : (G true).eccentricGraph.girth = m := by
      simpa [hnem] using girth_eccentricGraph_cycleGraph_of_three_le hm
    have hnot3 : ¬ ∀ i : Bool, (G i).eccentricGraph.girth = 3 := by
      rw [Bool.forall_bool, hg0, hg1]; exact h33
    rw [SimpleGraph.Iso.girth_eq
      (boxProdIsoPiBoxProdBool (cycleGraph n) (cycleGraph m)).eccentricGraphIso]
    exact girth_eccentricGraph_piBoxProd_eq_four hconn (s := false) (t := true) (by decide)
      (by rw [hg0]; omega) (by rw [hg1]; omega) hnot3

/-- **Counterexample to the omitted `Odd n ∧ Even m` branch** (`Verson2.tex:2120-2125`): for
`n = 3` (odd) and `m = 4` (even), the literal displayed formula falls into `otherwise` (`4`),
whereas `(cycleGraph 3 □ cycleGraph 4).eccentricGraph.girth = 6` (`= 2 * 3 ≠ 4`). -/
theorem counterexample_cycle_odd_even_eccentricGraph_girth :
    Odd 3 ∧ Even 4 ∧ ¬ (Even 3 ∧ Even 4) ∧ ¬ (3 = 3 ∧ 4 = 3) ∧ ¬ (Even 3 ∧ Odd 4) ∧
      (cycleGraph 3 □ cycleGraph 4).eccentricGraph.girth = 6 ∧
      (cycleGraph 3 □ cycleGraph 4).eccentricGraph.girth ≠ 4 := by
  have hg := girth_eccentricGraph_boxProd_cycleGraph (n := 3) (m := 4) (by decide) (by decide)
  have ho3 : Odd 3 := by decide
  have he4 : Even 4 := by decide
  have hne3 : ¬ Even 3 := by decide
  have hno4 : ¬ Odd 4 := by decide
  simp only [ho3, he4, hne3, hno4, false_and, and_true, ↓reduceIte] at hg
  exact ⟨ho3, he4, by decide, by decide, by decide, hg, by rw [hg]; decide⟩

/-- Prose parity theorem (`Verson2.tex:2118`): for all `3 ≤ n` and `3 ≤ m`, the eccentric girth of
`cycleGraph n □ cycleGraph m` is even if and only if `¬ (n = 3 ∧ m = 3)`. -/
theorem even_girth_eccentricGraph_boxProd_cycleGraph_iff {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    Even ((cycleGraph n □ cycleGraph m).eccentricGraph.girth) ↔ ¬ (n = 3 ∧ m = 3) := by
  rw [girth_eccentricGraph_boxProd_cycleGraph hn hm]
  split_ifs with hee h33 heo hoe
  · refine ⟨fun _ h ↦ ?_, fun _ ↦ Even.zero⟩
    rw [h.1] at hee
    exact absurd hee.1 (by decide)
  · rw [h33.1, h33.2]; decide
  · simp [h33]
  · simp [h33]
  · exact ⟨fun _ ↦ h33, fun _ ↦ ⟨2, rfl⟩⟩

private def oddAddMod {k : ℕ} (a b : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
  if h : a.1 + b.1 < 2 * k + 1 then ⟨a.1 + b.1, h⟩
  else ⟨a.1 + b.1 - (2 * k + 1), by have := a.isLt; have := b.isLt; omega⟩

private lemma oddAddMod_spec {k : ℕ} (a b : Fin (2 * k + 1)) :
    (oddAddMod a b).1 = a.1 + b.1 ∨ (oddAddMod a b).1 + (2 * k + 1) = a.1 + b.1 := by
  dsimp [oddAddMod]; split_ifs with h <;> dsimp
  · exact Or.inl rfl
  · exact Or.inr (by omega)

private def oddSubMod {k : ℕ} (a b : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
  if h : b.1 ≤ a.1 then ⟨a.1 - b.1, by have := a.isLt; omega⟩
  else ⟨a.1 + (2 * k + 1) - b.1, by have := a.isLt; have := b.isLt; omega⟩

private lemma oddSubMod_spec {k : ℕ} (a b : Fin (2 * k + 1)) :
    (oddSubMod a b).1 + b.1 = a.1 ∨ (oddSubMod a b).1 + b.1 = a.1 + (2 * k + 1) := by
  dsimp [oddSubMod]; split_ifs with h <;> dsimp
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private def oddHalfMod {k : ℕ} (a : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
  if _ : a.1 % 2 = 0 then ⟨a.1 / 2, by have := a.isLt; omega⟩
  else ⟨(a.1 + (2 * k + 1)) / 2, by have := a.isLt; omega⟩

private lemma oddHalfMod_spec {k : ℕ} (a : Fin (2 * k + 1)) :
    2 * (oddHalfMod a).1 = a.1 ∨ 2 * (oddHalfMod a).1 = a.1 + (2 * k + 1) := by
  dsimp [oddHalfMod]; split_ifs with h <;> dsimp
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private lemma oddHalfMod_add_sub {k : ℕ} (i j : Fin (2 * k + 1)) :
    oddHalfMod (oddAddMod (oddAddMod i j) (oddSubMod i j)) = i := by
  have := i.isLt; have := j.isLt
  have := (oddAddMod i j).isLt; have := (oddSubMod i j).isLt
  have := (oddAddMod (oddAddMod i j) (oddSubMod i j)).isLt
  have := (oddHalfMod (oddAddMod (oddAddMod i j) (oddSubMod i j))).isLt
  apply Fin.ext
  obtain h1 | h1 := oddAddMod_spec i j <;>
  obtain h2 | h2 := oddSubMod_spec i j <;>
  obtain h3 | h3 := oddAddMod_spec (oddAddMod i j) (oddSubMod i j) <;>
  obtain h4 | h4 := oddHalfMod_spec (oddAddMod (oddAddMod i j) (oddSubMod i j)) <;>
  omega

private lemma oddHalfMod_sub_sub {k : ℕ} (i j : Fin (2 * k + 1)) :
    oddHalfMod (oddSubMod (oddAddMod i j) (oddSubMod i j)) = j := by
  have := i.isLt; have := j.isLt
  have := (oddAddMod i j).isLt; have := (oddSubMod i j).isLt
  have := (oddSubMod (oddAddMod i j) (oddSubMod i j)).isLt
  have := (oddHalfMod (oddSubMod (oddAddMod i j) (oddSubMod i j))).isLt
  apply Fin.ext
  obtain h1 | h1 := oddAddMod_spec i j <;>
  obtain h2 | h2 := oddSubMod_spec i j <;>
  obtain h3 | h3 := oddSubMod_spec (oddAddMod i j) (oddSubMod i j) <;>
  obtain h4 | h4 := oddHalfMod_spec (oddSubMod (oddAddMod i j) (oddSubMod i j)) <;>
  omega

private lemma oddAddMod_half_half {k : ℕ} (s t : Fin (2 * k + 1)) :
    oddAddMod (oddHalfMod (oddAddMod s t)) (oddHalfMod (oddSubMod s t)) = s := by
  have := s.isLt; have := t.isLt
  have := (oddAddMod s t).isLt; have := (oddSubMod s t).isLt
  have := (oddHalfMod (oddAddMod s t)).isLt; have := (oddHalfMod (oddSubMod s t)).isLt
  have := (oddAddMod (oddHalfMod (oddAddMod s t)) (oddHalfMod (oddSubMod s t))).isLt
  apply Fin.ext
  obtain h1 | h1 := oddAddMod_spec s t <;>
  obtain h2 | h2 := oddSubMod_spec s t <;>
  obtain h3 | h3 := oddHalfMod_spec (oddAddMod s t) <;>
  obtain h4 | h4 := oddHalfMod_spec (oddSubMod s t) <;>
  obtain h5 | h5 := oddAddMod_spec (oddHalfMod (oddAddMod s t)) (oddHalfMod (oddSubMod s t)) <;>
  omega

private lemma oddSubMod_half_half {k : ℕ} (s t : Fin (2 * k + 1)) :
    oddSubMod (oddHalfMod (oddAddMod s t)) (oddHalfMod (oddSubMod s t)) = t := by
  have := s.isLt; have := t.isLt
  have := (oddAddMod s t).isLt; have := (oddSubMod s t).isLt
  have := (oddHalfMod (oddAddMod s t)).isLt; have := (oddHalfMod (oddSubMod s t)).isLt
  have := (oddSubMod (oddHalfMod (oddAddMod s t)) (oddHalfMod (oddSubMod s t))).isLt
  apply Fin.ext
  obtain h1 | h1 := oddAddMod_spec s t <;>
  obtain h2 | h2 := oddSubMod_spec s t <;>
  obtain h3 | h3 := oddHalfMod_spec (oddAddMod s t) <;>
  obtain h4 | h4 := oddHalfMod_spec (oddSubMod s t) <;>
  obtain h5 | h5 := oddSubMod_spec (oddHalfMod (oddAddMod s t)) (oddHalfMod (oddSubMod s t)) <;>
  omega

private lemma cycleGraph_odd_adj_val_iff {k : ℕ} (hk : 1 ≤ k) (x y : Fin (2 * k + 1)) :
    (cycleGraph (2 * k + 1)).Adj x y ↔
      (y.1 = x.1 + 1 ∨ (x.1 = 2 * k ∧ y.1 = 0)) ∨
      (x.1 = y.1 + 1 ∨ (y.1 = 2 * k ∧ x.1 = 0)) := by
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  have hsucc : ∀ a b : Fin (2 * k + 1), b = a + 1 ↔
      b.1 = a.1 + 1 ∨ (a.1 = 2 * k ∧ b.1 = 0) := fun a b ↦ by
    have ha := a.isLt; have hb := b.isLt
    rw [Fin.ext_iff, Fin.val_add, Fin.val_one' (2 * k + 1),
      Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 1)]
    by_cases h : a.1 + 1 < 2 * k + 1
    · rw [Nat.mod_eq_of_lt h]; omega
    · have ha_eq : a.1 = 2 * k := by omega
      have hmod0 : (a.1 + 1) % (2 * k + 1) = 0 := by rw [ha_eq, Nat.mod_self]
      rw [hmod0]; omega
  rw [cycleGraph_adj_iff_add_one (by omega), hsucc x y, hsucc y x]

private lemma oddAddSub_adj_iff {k : ℕ} (hk : 1 ≤ k) (i₁ j₁ i₂ j₂ : Fin (2 * k + 1)) :
    ((cycleGraph (2 * k + 1)).tensorProd (cycleGraph (2 * k + 1))).Adj
        (oddAddMod i₁ j₁, oddSubMod i₁ j₁) (oddAddMod i₂ j₂, oddSubMod i₂ j₂) ↔
      (cycleGraph (2 * k + 1) □ cycleGraph (2 * k + 1)).Adj (i₁, j₁) (i₂, j₂) := by
  rw [tensorProd_adj, boxProd_adj]
  dsimp only
  rw [cycleGraph_odd_adj_val_iff hk, cycleGraph_odd_adj_val_iff hk,
    cycleGraph_odd_adj_val_iff hk, cycleGraph_odd_adj_val_iff hk, Fin.ext_iff, Fin.ext_iff]
  have := i₁.isLt; have := j₁.isLt; have := i₂.isLt; have := j₂.isLt
  have := (oddAddMod i₁ j₁).isLt; have := (oddSubMod i₁ j₁).isLt
  have := (oddAddMod i₂ j₂).isLt; have := (oddSubMod i₂ j₂).isLt
  constructor
  · rintro ⟨hA | hA, hS | hS⟩
    · refine Or.inl ⟨Or.inl ?_, ?_⟩ <;>
        (obtain ha₁ | ha₁ := oddAddMod_spec i₁ j₁ <;> obtain hs₁ | hs₁ := oddSubMod_spec i₁ j₁ <;>
         obtain ha₂ | ha₂ := oddAddMod_spec i₂ j₂ <;> obtain hs₂ | hs₂ := oddSubMod_spec i₂ j₂ <;>
         omega)
    · refine Or.inr ⟨Or.inl ?_, ?_⟩ <;>
        (obtain ha₁ | ha₁ := oddAddMod_spec i₁ j₁ <;> obtain hs₁ | hs₁ := oddSubMod_spec i₁ j₁ <;>
         obtain ha₂ | ha₂ := oddAddMod_spec i₂ j₂ <;> obtain hs₂ | hs₂ := oddSubMod_spec i₂ j₂ <;>
         omega)
    · refine Or.inr ⟨Or.inr ?_, ?_⟩ <;>
        (obtain ha₁ | ha₁ := oddAddMod_spec i₁ j₁ <;> obtain hs₁ | hs₁ := oddSubMod_spec i₁ j₁ <;>
         obtain ha₂ | ha₂ := oddAddMod_spec i₂ j₂ <;> obtain hs₂ | hs₂ := oddSubMod_spec i₂ j₂ <;>
         omega)
    · refine Or.inl ⟨Or.inr ?_, ?_⟩ <;>
        (obtain ha₁ | ha₁ := oddAddMod_spec i₁ j₁ <;> obtain hs₁ | hs₁ := oddSubMod_spec i₁ j₁ <;>
         obtain ha₂ | ha₂ := oddAddMod_spec i₂ j₂ <;> obtain hs₂ | hs₂ := oddSubMod_spec i₂ j₂ <;>
         omega)
  · rintro (⟨hi | hi, hj_eq⟩ | ⟨hj | hj, hi_eq⟩)
    · refine ⟨Or.inl ?_, Or.inl ?_⟩ <;>
        (obtain ha₁ | ha₁ := oddAddMod_spec i₁ j₁ <;> obtain hs₁ | hs₁ := oddSubMod_spec i₁ j₁ <;>
         obtain ha₂ | ha₂ := oddAddMod_spec i₂ j₂ <;> obtain hs₂ | hs₂ := oddSubMod_spec i₂ j₂ <;>
         omega)
    · refine ⟨Or.inr ?_, Or.inr ?_⟩ <;>
        (obtain ha₁ | ha₁ := oddAddMod_spec i₁ j₁ <;> obtain hs₁ | hs₁ := oddSubMod_spec i₁ j₁ <;>
         obtain ha₂ | ha₂ := oddAddMod_spec i₂ j₂ <;> obtain hs₂ | hs₂ := oddSubMod_spec i₂ j₂ <;>
         omega)
    · refine ⟨Or.inl ?_, Or.inr ?_⟩ <;>
        (obtain ha₁ | ha₁ := oddAddMod_spec i₁ j₁ <;> obtain hs₁ | hs₁ := oddSubMod_spec i₁ j₁ <;>
         obtain ha₂ | ha₂ := oddAddMod_spec i₂ j₂ <;> obtain hs₂ | hs₂ := oddSubMod_spec i₂ j₂ <;>
         omega)
    · refine ⟨Or.inr ?_, Or.inl ?_⟩ <;>
        (obtain ha₁ | ha₁ := oddAddMod_spec i₁ j₁ <;> obtain hs₁ | hs₁ := oddSubMod_spec i₁ j₁ <;>
         obtain ha₂ | ha₂ := oddAddMod_spec i₂ j₂ <;> obtain hs₂ | hs₂ := oddSubMod_spec i₂ j₂ <;>
         omega)

private def boxProdCycleOddIsoTensorProd {k : ℕ} (hk : 1 ≤ k) :
    cycleGraph (2 * k + 1) □ cycleGraph (2 * k + 1) ≃g
      (cycleGraph (2 * k + 1)).tensorProd (cycleGraph (2 * k + 1)) where
  toFun := fun (i, j) ↦ (oddAddMod i j, oddSubMod i j)
  invFun := fun (s, t) ↦ (oddHalfMod (oddAddMod s t), oddHalfMod (oddSubMod s t))
  left_inv := fun (i, j) ↦ Prod.ext (oddHalfMod_add_sub i j) (oddHalfMod_sub_sub i j)
  right_inv := fun (s, t) ↦ Prod.ext (oddAddMod_half_half s t) (oddSubMod_half_half s t)
  map_rel_iff' := fun {p q} ↦ oddAddSub_adj_iff hk p.1 p.2 q.1 q.2

/-- **Proposition 2** (`Verson2.tex:2131-2133`, parameterized odd order `n = 2 * k + 1`): the
eccentric graph of `cycleGraph (2 * k + 1) □ cycleGraph (2 * k + 1)` is explicitly isomorphic to
`cycleGraph (2 * k + 1) □ cycleGraph (2 * k + 1)`. -/
def eccentricGraphBoxProdCycleGraphOddSelfIso : (k : ℕ) →
    (cycleGraph (2 * k + 1) □ cycleGraph (2 * k + 1)).eccentricGraph ≃g
      cycleGraph (2 * k + 1) □ cycleGraph (2 * k + 1)
  | 0 =>
    { toEquiv := Equiv.refl _
      map_rel_iff' := fun {p q} ↦ by
        have hpq : p = q := Prod.ext (Fin.ext (by have := p.1.isLt; have := q.1.isLt; omega))
          (Fin.ext (by have := p.2.isLt; have := q.2.isLt; omega))
        subst hpq
        simp }
  | k' + 1 => by
    let k := k' + 1
    have hk : 1 ≤ k := Nat.succ_pos k'
    have : Nontrivial (Fin (2 * k + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    have hc : (cycleGraph (2 * k + 1)).Connected := connected_cycleGraph_of_two_le (by omega)
    exact (eccentricGraphBoxProdIsoTensorProdOfConstNatEccent hc hc
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)).trans
      ((tensorProdIso (eccentricGraphCycleGraphOddIso hk)
        (eccentricGraphCycleGraphOddIso hk)).trans (boxProdCycleOddIsoTensorProd hk).symm)

/-- **Proposition 2** (`Verson2.tex:2131-2133`): for every odd `n`, the eccentric graph of
`cycleGraph n □ cycleGraph n` is isomorphic to `cycleGraph n □ cycleGraph n`. -/
theorem nonempty_eccentricGraph_boxProd_cycleGraph_iso_self_of_odd {n : ℕ} (hodd : Odd n) :
    Nonempty ((cycleGraph n □ cycleGraph n).eccentricGraph ≃g cycleGraph n □ cycleGraph n) := by
  obtain ⟨k, rfl⟩ := hodd
  exact ⟨eccentricGraphBoxProdCycleGraphOddSelfIso k⟩

end CycleProducts

end Papers.arxiv_2309_06338
