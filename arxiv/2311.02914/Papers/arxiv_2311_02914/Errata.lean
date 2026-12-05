module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seog-Jin Kim, Xiaopan Lian, "Tight Upper
   Bound on the Clique Size in the Square of 2-Degenerate Graphs", arXiv:2311.02914,
   https://arxiv.org/abs/2311.02914, DOI: https://doi.org/10.1002/jgt.23201. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02914.Defs
public import Papers.arxiv_2311_02914.JStar
public import Papers.arxiv_2311_02914.NiceBound
public import Papers.arxiv_2311_02914.FinalStep
public import Mathlib.Algebra.Order.Field.Rat

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Verified Counterexamples to Source Discrepancies

Compiling counterexamples on genuine `SimpleGraph` and `ℚ` carriers for four discrepancies in
`arXiv:2311.02914` (`Clique-bound-2-generate-graph-Nov6.tex`):

1. **Unnamed Claim (Section 3.3, lines 1717–1719)**: When $U \neq \emptyset$, the auxiliary
   bipartite graph $J^*$ need not be $2$-degenerate. Two disjoint triangles on `Fin 6` with
   $W = \emptyset$ and $U = T^* = \mathrm{univ}$ satisfy all standing assumptions and
   Claim `\label{claim:UW}`, yet $J^*$ contains an induced $K_{3,3}$ and is not $2$-degenerate.
2. **Claim `\label{claim:valueofxyz}` (Section 3.3, lines 1751–1760)**: Parts (1), (2), and (3)
   do not hold unconditionally when $U \neq \emptyset$. Three $2$-degenerate graphs satisfying
   $\#T^* = 6$, $U \subseteq T^*$, $W \cap T^* = \emptyset$, and Claim `\label{claim:UW}` witness
   $x + y + z = 9 > 8$, $(y + z = 4 \wedge z = 2 \neq 0)$, and $z = 3 > 2$, respectively.
3. **Claim `\label{claim:discharge}` proof step (Appendix, line 2168)**: The displayed reduction
   $(15 D + 6 \cdot 72) / (D / 4 - 4) = 60 + (12 \cdot 144) / (D - 4)$ differs from the exact
   rational identity $60 + 2688 / (D - 16)$; at $D = 1733$ ($D > 1732$), the right-hand side is
   below $61$ whereas the left-hand side strictly exceeds $61$.
4. **Claim `\label{size of S(ij)}` proof step (Section 3.3, line 1585)**: Properties (a)–(e)
   and Remark `\label{rem:ScapV}` (`|N_G(w) ∩ S*| ≤ 2`) do not by themselves exclude a common
   neighbor `w ∈ R_v` of `v ∈ V_{i,j}` and `u ∈ S_{i,j} ⊆ S \ S*`. An $8$-vertex $2$-degenerate
   graph satisfies (a)–(e) and Remark `\label{rem:ScapV}` while the unique common neighbor of
   `v ∈ V_{0,1}` and `u ∈ S_{0,1}` lies in `R_v`.

## Main declarations

- `counterexampleGraphK3`, `counterexampleGraphK3_isDegenerate`,
  `counterexampleGraphK3_isSubgraphDegenerate`, `counterexampleGraphK3_not_jStar_isDegenerate`,
  `counterexample_jStar_not_isDegenerate`
- `counterexampleGraphXYZ1`, `counterexampleTstarXYZ1`, `counterexampleUXYZ1`,
  `counterexampleWXYZ1`, `counterexampleGraphXYZ1_isDegenerate`,
  `counterexample_claim_valueofxyz_part1`
- `counterexampleGraphXYZ2`, `counterexampleGraphXYZ2_isDegenerate`,
  `counterexample_claim_valueofxyz_part2`
- `counterexampleGraphXYZ3`, `counterexampleGraphXYZ3_isDegenerate`,
  `counterexample_claim_valueofxyz_part3`
- `discharge_exact_identity`, `discharge_bound_exceeds_61_at_1733`, `discharge_bound_lt_61_iff`
- `counterexampleGraphRv`, `counterexampleOrdStarRv`, `counterexampleGraphRv_isDegenerate`,
  `counterexample_rv_step_fails`

## Source correspondence

Corresponds to `Clique-bound-2-generate-graph-Nov6.tex`:
- Section 3.3, Unnamed Claim (lines 1717–1719): `counterexampleGraphK3`,
  `counterexampleGraphK3_not_jStar_isDegenerate`, `counterexample_jStar_not_isDegenerate`.
- Section 3.3, Claim `\label{claim:valueofxyz}` (lines 1751–1760):
  `counterexample_claim_valueofxyz_part1`, `counterexample_claim_valueofxyz_part2`,
  `counterexample_claim_valueofxyz_part3`.
- Appendix, Claim `\label{claim:discharge}` (lines 2158–2171, display at line 2168):
  `discharge_exact_identity`, `discharge_bound_exceeds_61_at_1733`, `discharge_bound_lt_61_iff`.
- Section 3.3, Claim `\label{size of S(ij)}` proof step (line 1585):
  `counterexampleGraphRv`, `counterexample_rv_step_fails`.

## Formalization Notes

Each section certifies one of the four discrepancies documented in
`README.md#formalization-notes`; the repaired statements used in the proof of
Theorem `\label{thm:Main}` and Theorem `\label{thm:modify}` are proved in `JStar`, `Discharging`,
and `FinalStep`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2311_02914

open SimpleGraph

/-! ### 1. Discrepancy 1: Non-2-Degeneracy of `J*` When `U ≠ ∅` (Section 3.3, lines 1717–1719) -/

section JStarNotDegenerate

/-- Two vertex-disjoint triangles on `Fin 6`, on `{0, 1, 2}` and `{3, 4, 5}`. Every vertex has
degree $2$, so the graph is $2$-degenerate and satisfies Claim `\label{claim:UW}`(1) for
$U = T^* = \mathrm{univ}$, while `jStar` contains an induced $K_{3,3}$. -/
def counterexampleGraphK3 : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
theorem counterexampleGraphK3_def :
    counterexampleGraphK3.Adj = fun u v ↦
      u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val)) := by rfl
@[simp, grind =] theorem counterexampleGraphK3_adj {u v : Fin 6} :
    counterexampleGraphK3.Adj u v ↔
      u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val)) := by rfl

/-- Decidability of adjacency in `counterexampleGraphK3`. -/
instance instDecidableRelCounterexampleGraphK3Adj : DecidableRel counterexampleGraphK3.Adj :=
  fun _ _ ↦ decidable_of_iff' _ counterexampleGraphK3_adj

/-- `counterexampleGraphK3` is $2$-degenerate (witnessed by the identity ordering on `Fin 6`). -/
theorem counterexampleGraphK3_isDegenerate : counterexampleGraphK3.IsDegenerate 2 :=
  isDegenerate_iff_exists_equiv_fin.mpr
    ⟨6, Equiv.refl (Fin 6), isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mpr (by decide)⟩

/-- `counterexampleGraphK3` is $2$-subgraph-degenerate. -/
theorem counterexampleGraphK3_isSubgraphDegenerate : counterexampleGraphK3.IsSubgraphDegenerate 2 :=
  counterexampleGraphK3_isDegenerate.isSubgraphDegenerate

/-- For `counterexampleGraphK3` with $W = \emptyset$ and $U = T^* = \mathrm{univ}$, the auxiliary
graph `jStar` is not $2$-degenerate: the vertices $\{u_0^*, u_1^*, u_2^*, t_0, t_1, t_2\}$ induce a
copy of $K_{3,3}$, in which every vertex has degree $3 > 2$. -/
theorem counterexampleGraphK3_not_jStar_isDegenerate :
    ¬ (jStar counterexampleGraphK3 (∅ : Finset (Fin 6))
        Finset.univ Finset.univ).IsDegenerate 2 := by
  intro hdeg
  set J := jStar counterexampleGraphK3 (∅ : Finset (Fin 6)) Finset.univ Finset.univ
  let V := JStarVertex (∅ : Finset (Fin 6)) Finset.univ Finset.univ
  let fL : Fin 3 → V := fun i ↦ .inUStar ⟨⟨i.val, by omega⟩, Finset.mem_univ _⟩
  let fR : Fin 3 → V := fun i ↦ .inT ⟨⟨i.val, by omega⟩, Finset.mem_univ _⟩
  let L : Finset V := Finset.univ.image fL
  let R : Finset V := Finset.univ.image fR
  let S : Finset V := L ∪ R
  have hLcard : #L = 3 := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦
      Fin.ext (congrArg (fun x ↦ x.1.val) (JStarVertex.inUStar.inj h))]
    simp
  have hRcard : #R = 3 := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦
      Fin.ext (congrArg (fun x ↦ x.1.val) (JStarVertex.inT.inj h))]
    simp
  have hLR : ∀ x ∈ L, ∀ y ∈ R, J.Adj x y := by
    rintro _ hx _ hy
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    refine jStar_adj_inUStar_inT.mpr ?_
    by_cases hij : (⟨j.val, by omega⟩ : Fin 6) = ⟨i.val, by omega⟩
    · exact Or.inl hij
    · exact Or.inr (counterexampleGraphK3_adj.mpr ⟨Ne.symm hij, Or.inl ⟨i.isLt, j.isLt⟩⟩)
  obtain ⟨v, hvS, hvcard⟩ :=
    isSubgraphDegenerate_iff.mp hdeg.isSubgraphDegenerate (S : Set _) S.finite_toSet
      ⟨fL 0, Finset.mem_coe.mpr (Finset.mem_union_left R (Finset.mem_image_of_mem _ (by simp)))⟩
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hvS) with hvL | hvR
  · have hsub : (R : Set _) ⊆ {w ∈ (S : Set _) | J.Adj v w} := fun y hy ↦
      ⟨Finset.mem_coe.mpr (Finset.mem_union_right L (Finset.mem_coe.mp hy)),
        hLR v hvL y (Finset.mem_coe.mp hy)⟩
    have h3 := Set.ncard_le_ncard hsub (S.finite_toSet.subset fun _ h ↦ h.1)
    rw [Set.ncard_coe_finset, hRcard] at h3; omega
  · have hsub : (L : Set _) ⊆ {w ∈ (S : Set _) | J.Adj v w} := fun x hx ↦
      ⟨Finset.mem_coe.mpr (Finset.mem_union_left R (Finset.mem_coe.mp hx)),
        (hLR x (Finset.mem_coe.mp hx) v hvR).symm⟩
    have h3 := Set.ncard_le_ncard hsub (S.finite_toSet.subset fun _ h ↦ h.1)
    rw [Set.ncard_coe_finset, hLcard] at h3; omega

/-- Complete counterexample to the Section 3.3 Unnamed Claim (lines 1717–1719):
`counterexampleGraphK3` with $W = \emptyset$ and $U = T^* = \mathrm{univ}$ satisfies all standing
hypotheses ($2$-degeneracy, $\#T^* = 6$, $U \subseteq T^*$, $W \cap T^* = \emptyset$, and
Claim `\label{claim:UW}`(1)–(2)), yet `jStar` is not $2$-degenerate. -/
theorem counterexample_jStar_not_isDegenerate :
    counterexampleGraphK3.IsDegenerate 2 ∧ counterexampleGraphK3.IsSubgraphDegenerate 2 ∧
      #(Finset.univ : Finset (Fin 6)) = 6 ∧ (Finset.univ : Finset (Fin 6)) ⊆ Finset.univ ∧
      Disjoint (∅ : Finset (Fin 6)) Finset.univ ∧
      (∀ u ∈ (Finset.univ : Finset (Fin 6)),
        2 ≤ #(counterexampleGraphK3.neighborFinset u ∩ Finset.univ) ∧
          #(counterexampleGraphK3.neighborFinset u ∩ Finset.univ) ≤ 5) ∧
      (∀ w ∈ (∅ : Finset (Fin 6)),
        2 ≤ #(counterexampleGraphK3.neighborFinset w ∩ Finset.univ) ∧
          #(counterexampleGraphK3.neighborFinset w ∩ Finset.univ) ≤ 6) ∧
      ¬ (jStar counterexampleGraphK3 (∅ : Finset (Fin 6))
          Finset.univ Finset.univ).IsDegenerate 2 :=
  ⟨counterexampleGraphK3_isDegenerate, counterexampleGraphK3_isSubgraphDegenerate, by decide,
    Finset.Subset.refl _, Finset.disjoint_empty_left _, by decide, by decide,
    counterexampleGraphK3_not_jStar_isDegenerate⟩

end JStarNotDegenerate

/-! ### 2. Discrepancy 2: Counterexamples to Claim `\label{claim:valueofxyz}` (lines 1751–1760) -/

section ClaimValueOfXYZ

/-- A $12$-vertex $2$-degenerate graph with triangle `{0, 1, 2}` and three pairs of degree-$3$
vertices `{6, 7}`, `{8, 9}`, `{10, 11}` adjacent to `{3, 0, 1}`, `{4, 1, 2}`, and `{5, 0, 2}`
respectively. With $T^* = \{0, \dots, 5\}$, $U = \{0, 1, 2\}$, and $W = \{6, \dots, 11\}$, it yields
$x = 9, y = 0, z = 0$, refuting Claim `\label{claim:valueofxyz}`(1). -/
def counterexampleGraphXYZ1 : SimpleGraph (Fin 12) where
  Adj u v :=
    let a := min u.val v.val; let b := max u.val v.val
    (a < b ∧ b < 3) ∨ ((b = 6 ∨ b = 7) ∧ (a = 0 ∨ a = 1 ∨ a = 3)) ∨
      ((b = 8 ∨ b = 9) ∧ (a = 1 ∨ a = 2 ∨ a = 4)) ∨
      ((b = 10 ∨ b = 11) ∧ (a = 0 ∨ a = 2 ∨ a = 5))
  symm := ⟨fun _ _ h ↦ by simpa [min_comm, max_comm] using h⟩
  loopless := ⟨fun _ h ↦ by simp only [min_self, max_self] at h; omega⟩
theorem counterexampleGraphXYZ1_def :
    counterexampleGraphXYZ1.Adj = fun u v ↦
      let a := min u.val v.val; let b := max u.val v.val
      (a < b ∧ b < 3) ∨ ((b = 6 ∨ b = 7) ∧ (a = 0 ∨ a = 1 ∨ a = 3)) ∨
        ((b = 8 ∨ b = 9) ∧ (a = 1 ∨ a = 2 ∨ a = 4)) ∨
        ((b = 10 ∨ b = 11) ∧ (a = 0 ∨ a = 2 ∨ a = 5)) := by rfl
@[simp, grind =] theorem counterexampleGraphXYZ1_adj {u v : Fin 12} :
    counterexampleGraphXYZ1.Adj u v ↔
      let a := min u.val v.val; let b := max u.val v.val
      (a < b ∧ b < 3) ∨ ((b = 6 ∨ b = 7) ∧ (a = 0 ∨ a = 1 ∨ a = 3)) ∨
        ((b = 8 ∨ b = 9) ∧ (a = 1 ∨ a = 2 ∨ a = 4)) ∨
        ((b = 10 ∨ b = 11) ∧ (a = 0 ∨ a = 2 ∨ a = 5)) := by rfl

/-- Decidability of adjacency in `counterexampleGraphXYZ1`. -/
instance instDecidableRelCounterexampleGraphXYZ1Adj : DecidableRel counterexampleGraphXYZ1.Adj :=
  fun _ _ ↦ decidable_of_iff' _ counterexampleGraphXYZ1_adj

/-- The $6$-vertex set $T^* = \{0, 1, 2, 3, 4, 5\}$ in `counterexampleGraphXYZ1`. -/
def counterexampleTstarXYZ1 : Finset (Fin 12) := {0, 1, 2, 3, 4, 5}
theorem counterexampleTstarXYZ1_def : counterexampleTstarXYZ1 = {0, 1, 2, 3, 4, 5} := by rfl

/-- The subset $U = \{0, 1, 2\} \subseteq T^*$ in `counterexampleGraphXYZ1`. -/
def counterexampleUXYZ1 : Finset (Fin 12) := {0, 1, 2}
theorem counterexampleUXYZ1_def : counterexampleUXYZ1 = {0, 1, 2} := by rfl

/-- The subset $W = \{6, 7, 8, 9, 10, 11\}$ disjoint from $T^*$ in `counterexampleGraphXYZ1`. -/
def counterexampleWXYZ1 : Finset (Fin 12) := {6, 7, 8, 9, 10, 11}
theorem counterexampleWXYZ1_def : counterexampleWXYZ1 = {6, 7, 8, 9, 10, 11} := by rfl

private def xyz1Order : Fin 12 ≃ Fin 12 where
  toFun
    | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 11 | 4 => 10 | 5 => 5
    | 6 => 9 | 7 => 8 | 8 => 4 | 9 => 7 | 10 => 6 | 11 => 3
  invFun
    | 2 => 0 | 1 => 1 | 0 => 2 | 11 => 3 | 10 => 4 | 5 => 5
    | 9 => 6 | 8 => 7 | 4 => 8 | 7 => 9 | 6 => 10 | 3 => 11
  left_inv := by decide
  right_inv := by decide

/-- `counterexampleGraphXYZ1` is $2$-degenerate (witnessed by the earlier-degeneracy ordering
`2, 1, 0, 11, 10, 5, 9, 8, 4, 7, 6, 3`, whose reverse is the later-degeneracy ordering
`3, 6, 7, 4, 8, 9, 5, 10, 11, 0, 1, 2`). -/
theorem counterexampleGraphXYZ1_isDegenerate : counterexampleGraphXYZ1.IsDegenerate 2 :=
  isDegenerate_iff_exists_equiv_fin.mpr
    ⟨12, xyz1Order, isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mpr (by decide)⟩

/-- Counterexample to Claim `\label{claim:valueofxyz}`(1) (line 1753): `counterexampleGraphXYZ1`
with $T^* = \{0, \dots, 5\}$, $U = \{0, 1, 2\}$, $W = \{6, \dots, 11\}$ satisfies all standing
assumptions and Claim `\label{claim:UW}`(1)–(2), yet has $x = 9, y = 0, z = 0$ and hence
$x + y + z > 8$. -/
theorem counterexample_claim_valueofxyz_part1 :
    counterexampleGraphXYZ1.IsDegenerate 2 ∧ counterexampleGraphXYZ1.IsSubgraphDegenerate 2 ∧
      #counterexampleTstarXYZ1 = 6 ∧ counterexampleUXYZ1 ⊆ counterexampleTstarXYZ1 ∧
      Disjoint counterexampleWXYZ1 counterexampleTstarXYZ1 ∧
      (∀ u ∈ counterexampleUXYZ1,
        2 ≤ #(counterexampleGraphXYZ1.neighborFinset u ∩ counterexampleTstarXYZ1) ∧
          #(counterexampleGraphXYZ1.neighborFinset u ∩ counterexampleTstarXYZ1) ≤ 5) ∧
      (∀ w ∈ counterexampleWXYZ1,
        2 ≤ #(counterexampleGraphXYZ1.neighborFinset w ∩ counterexampleTstarXYZ1) ∧
          #(counterexampleGraphXYZ1.neighborFinset w ∩ counterexampleTstarXYZ1) ≤ 6) ∧
      (jStarX counterexampleGraphXYZ1 counterexampleWXYZ1 counterexampleUXYZ1
          counterexampleTstarXYZ1 = 9 ∧
        jStarY counterexampleGraphXYZ1 counterexampleWXYZ1 counterexampleUXYZ1
          counterexampleTstarXYZ1 = 0 ∧
        jStarZ counterexampleGraphXYZ1 counterexampleWXYZ1 counterexampleUXYZ1
          counterexampleTstarXYZ1 = 0) ∧
      8 < jStarX counterexampleGraphXYZ1 counterexampleWXYZ1 counterexampleUXYZ1
          counterexampleTstarXYZ1 +
        jStarY counterexampleGraphXYZ1 counterexampleWXYZ1 counterexampleUXYZ1
          counterexampleTstarXYZ1 +
        jStarZ counterexampleGraphXYZ1 counterexampleWXYZ1 counterexampleUXYZ1
          counterexampleTstarXYZ1 := by
  have hUT : counterexampleUXYZ1 ⊆ counterexampleTstarXYZ1 := by decide
  have hX : jStarX counterexampleGraphXYZ1 counterexampleWXYZ1 counterexampleUXYZ1
      counterexampleTstarXYZ1 = 9 := by rw [jStarX_eq hUT]; decide
  have hY : jStarY counterexampleGraphXYZ1 counterexampleWXYZ1 counterexampleUXYZ1
      counterexampleTstarXYZ1 = 0 := by rw [jStarY_eq hUT]; decide
  have hZ : jStarZ counterexampleGraphXYZ1 counterexampleWXYZ1 counterexampleUXYZ1
      counterexampleTstarXYZ1 = 0 := by rw [jStarZ_eq hUT]; decide
  exact ⟨counterexampleGraphXYZ1_isDegenerate,
    counterexampleGraphXYZ1_isDegenerate.isSubgraphDegenerate,
    by decide, hUT, by decide, by decide, by decide, ⟨hX, hY, hZ⟩, by omega⟩

/-- A $6$-vertex $2$-degenerate graph with edge set
`0-1, 0-2, 1-2, 0-3, 2-3, 0-4, 2-4, 3-5, 4-5` and degree sequence `(4, 2, 4, 3, 3, 2)`. With
$W = \emptyset$ and $U = T^* = \mathrm{univ}$, it gives $x = 2, y = 2, z = 2$, refuting the
equality assertion of Claim `\label{claim:valueofxyz}`(2). -/
def counterexampleGraphXYZ2 : SimpleGraph (Fin 6) where
  Adj u v :=
    let a := min u.val v.val; let b := max u.val v.val
    (a < b ∧ b < 3) ∨ ((b = 3 ∨ b = 4) ∧ (a = 0 ∨ a = 2)) ∨ (b = 5 ∧ (a = 3 ∨ a = 4))
  symm := ⟨fun _ _ h ↦ by simpa [min_comm, max_comm] using h⟩
  loopless := ⟨fun _ h ↦ by simp only [min_self, max_self] at h; omega⟩
theorem counterexampleGraphXYZ2_def :
    counterexampleGraphXYZ2.Adj = fun u v ↦
      let a := min u.val v.val; let b := max u.val v.val
      (a < b ∧ b < 3) ∨ ((b = 3 ∨ b = 4) ∧ (a = 0 ∨ a = 2)) ∨ (b = 5 ∧ (a = 3 ∨ a = 4)) := by rfl
@[simp, grind =] theorem counterexampleGraphXYZ2_adj {u v : Fin 6} :
    counterexampleGraphXYZ2.Adj u v ↔
      let a := min u.val v.val; let b := max u.val v.val
      (a < b ∧ b < 3) ∨ ((b = 3 ∨ b = 4) ∧ (a = 0 ∨ a = 2)) ∨ (b = 5 ∧ (a = 3 ∨ a = 4)) := by rfl

/-- Decidability of adjacency in `counterexampleGraphXYZ2`. -/
instance instDecidableRelCounterexampleGraphXYZ2Adj : DecidableRel counterexampleGraphXYZ2.Adj :=
  fun _ _ ↦ decidable_of_iff' _ counterexampleGraphXYZ2_adj

/-- `counterexampleGraphXYZ2` is $2$-degenerate (witnessed by the identity ordering on `Fin 6`,
whose reverse `Fin.revPerm` is a later $2$-degeneracy ordering). -/
theorem counterexampleGraphXYZ2_isDegenerate : counterexampleGraphXYZ2.IsDegenerate 2 :=
  isDegenerate_iff_exists_equiv_fin.mpr
    ⟨6, Equiv.refl (Fin 6), isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mpr (by decide)⟩

/-- Counterexample to Claim `\label{claim:valueofxyz}`(2) (line 1755): `counterexampleGraphXYZ2`
with $W = \emptyset$ and $U = T^* = \mathrm{univ}$ satisfies all standing assumptions and
Claim `\label{claim:UW}`(1)–(2), yet has $x = 2, y = 2, z = 2$, so $y + z = 4$ with $z \neq 0$. -/
theorem counterexample_claim_valueofxyz_part2 :
    counterexampleGraphXYZ2.IsDegenerate 2 ∧ counterexampleGraphXYZ2.IsSubgraphDegenerate 2 ∧
      #(Finset.univ : Finset (Fin 6)) = 6 ∧ (Finset.univ : Finset (Fin 6)) ⊆ Finset.univ ∧
      Disjoint (∅ : Finset (Fin 6)) Finset.univ ∧
      (∀ u ∈ (Finset.univ : Finset (Fin 6)),
        2 ≤ #(counterexampleGraphXYZ2.neighborFinset u ∩ Finset.univ) ∧
          #(counterexampleGraphXYZ2.neighborFinset u ∩ Finset.univ) ≤ 5) ∧
      (∀ w ∈ (∅ : Finset (Fin 6)),
        2 ≤ #(counterexampleGraphXYZ2.neighborFinset w ∩ Finset.univ) ∧
          #(counterexampleGraphXYZ2.neighborFinset w ∩ Finset.univ) ≤ 6) ∧
      (jStarX counterexampleGraphXYZ2 (∅ : Finset (Fin 6)) Finset.univ Finset.univ = 2 ∧
        jStarY counterexampleGraphXYZ2 (∅ : Finset (Fin 6)) Finset.univ Finset.univ = 2 ∧
        jStarZ counterexampleGraphXYZ2 (∅ : Finset (Fin 6)) Finset.univ Finset.univ = 2) ∧
      (jStarY counterexampleGraphXYZ2 (∅ : Finset (Fin 6)) Finset.univ Finset.univ +
          jStarZ counterexampleGraphXYZ2 (∅ : Finset (Fin 6)) Finset.univ Finset.univ = 4 ∧
        jStarZ counterexampleGraphXYZ2 (∅ : Finset (Fin 6)) Finset.univ Finset.univ ≠ 0) := by
  have hUT : (Finset.univ : Finset (Fin 6)) ⊆ Finset.univ := Finset.Subset.refl _
  have hX : jStarX counterexampleGraphXYZ2 (∅ : Finset (Fin 6)) Finset.univ Finset.univ = 2 := by
    rw [jStarX_eq hUT]; decide
  have hY : jStarY counterexampleGraphXYZ2 (∅ : Finset (Fin 6)) Finset.univ Finset.univ = 2 := by
    rw [jStarY_eq hUT]; decide
  have hZ : jStarZ counterexampleGraphXYZ2 (∅ : Finset (Fin 6)) Finset.univ Finset.univ = 2 := by
    rw [jStarZ_eq hUT]; decide
  exact ⟨counterexampleGraphXYZ2_isDegenerate,
    counterexampleGraphXYZ2_isDegenerate.isSubgraphDegenerate,
    by decide, hUT, Finset.disjoint_empty_left _, by decide, by decide, ⟨hX, hY, hZ⟩,
    ⟨by omega, by omega⟩⟩

/-- A $6$-vertex $2$-degenerate graph (the $3$-sun) with edge set
`0-1, 1-2, 0-2, 3-0, 3-1, 4-1, 4-2, 5-0, 5-2` and degree sequence `(4, 4, 4, 2, 2, 2)`. With
$W = \emptyset$ and $U = T^* = \mathrm{univ}$, it gives $x = 3, y = 0, z = 3$, refuting
Claim `\label{claim:valueofxyz}`(3). -/
def counterexampleGraphXYZ3 : SimpleGraph (Fin 6) where
  Adj u v :=
    let a := min u.val v.val; let b := max u.val v.val
    (a < b ∧ b < 3) ∨ (b = 3 ∧ (a = 0 ∨ a = 1)) ∨
      (b = 4 ∧ (a = 1 ∨ a = 2)) ∨ (b = 5 ∧ (a = 0 ∨ a = 2))
  symm := ⟨fun _ _ h ↦ by simpa [min_comm, max_comm] using h⟩
  loopless := ⟨fun _ h ↦ by simp only [min_self, max_self] at h; omega⟩
theorem counterexampleGraphXYZ3_def :
    counterexampleGraphXYZ3.Adj = fun u v ↦
      let a := min u.val v.val; let b := max u.val v.val
      (a < b ∧ b < 3) ∨ (b = 3 ∧ (a = 0 ∨ a = 1)) ∨
        (b = 4 ∧ (a = 1 ∨ a = 2)) ∨ (b = 5 ∧ (a = 0 ∨ a = 2)) := by rfl
@[simp, grind =] theorem counterexampleGraphXYZ3_adj {u v : Fin 6} :
    counterexampleGraphXYZ3.Adj u v ↔
      let a := min u.val v.val; let b := max u.val v.val
      (a < b ∧ b < 3) ∨ (b = 3 ∧ (a = 0 ∨ a = 1)) ∨
        (b = 4 ∧ (a = 1 ∨ a = 2)) ∨ (b = 5 ∧ (a = 0 ∨ a = 2)) := by rfl

/-- Decidability of adjacency in `counterexampleGraphXYZ3`. -/
instance instDecidableRelCounterexampleGraphXYZ3Adj : DecidableRel counterexampleGraphXYZ3.Adj :=
  fun _ _ ↦ decidable_of_iff' _ counterexampleGraphXYZ3_adj

/-- `counterexampleGraphXYZ3` is $2$-degenerate (witnessed by the identity ordering on `Fin 6`,
whose reverse `Fin.revPerm` is a later $2$-degeneracy ordering). -/
theorem counterexampleGraphXYZ3_isDegenerate : counterexampleGraphXYZ3.IsDegenerate 2 :=
  isDegenerate_iff_exists_equiv_fin.mpr
    ⟨6, Equiv.refl (Fin 6), isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mpr (by decide)⟩

/-- Counterexample to Claim `\label{claim:valueofxyz}`(3) (line 1758): `counterexampleGraphXYZ3`
with $W = \emptyset$ and $U = T^* = \mathrm{univ}$ satisfies all standing assumptions and
Claim `\label{claim:UW}`(1)–(2), yet has $x = 3, y = 0, z = 3$ and hence $z > 2$. -/
theorem counterexample_claim_valueofxyz_part3 :
    counterexampleGraphXYZ3.IsDegenerate 2 ∧ counterexampleGraphXYZ3.IsSubgraphDegenerate 2 ∧
      #(Finset.univ : Finset (Fin 6)) = 6 ∧ (Finset.univ : Finset (Fin 6)) ⊆ Finset.univ ∧
      Disjoint (∅ : Finset (Fin 6)) Finset.univ ∧
      (∀ u ∈ (Finset.univ : Finset (Fin 6)),
        2 ≤ #(counterexampleGraphXYZ3.neighborFinset u ∩ Finset.univ) ∧
          #(counterexampleGraphXYZ3.neighborFinset u ∩ Finset.univ) ≤ 5) ∧
      (∀ w ∈ (∅ : Finset (Fin 6)),
        2 ≤ #(counterexampleGraphXYZ3.neighborFinset w ∩ Finset.univ) ∧
          #(counterexampleGraphXYZ3.neighborFinset w ∩ Finset.univ) ≤ 6) ∧
      (jStarX counterexampleGraphXYZ3 (∅ : Finset (Fin 6)) Finset.univ Finset.univ = 3 ∧
        jStarY counterexampleGraphXYZ3 (∅ : Finset (Fin 6)) Finset.univ Finset.univ = 0 ∧
        jStarZ counterexampleGraphXYZ3 (∅ : Finset (Fin 6)) Finset.univ Finset.univ = 3) ∧
      2 < jStarZ counterexampleGraphXYZ3 (∅ : Finset (Fin 6)) Finset.univ Finset.univ := by
  have hUT : (Finset.univ : Finset (Fin 6)) ⊆ Finset.univ := Finset.Subset.refl _
  have hX : jStarX counterexampleGraphXYZ3 (∅ : Finset (Fin 6)) Finset.univ Finset.univ = 3 := by
    rw [jStarX_eq hUT]; decide
  have hY : jStarY counterexampleGraphXYZ3 (∅ : Finset (Fin 6)) Finset.univ Finset.univ = 0 := by
    rw [jStarY_eq hUT]; decide
  have hZ : jStarZ counterexampleGraphXYZ3 (∅ : Finset (Fin 6)) Finset.univ Finset.univ = 3 := by
    rw [jStarZ_eq hUT]; decide
  exact ⟨counterexampleGraphXYZ3_isDegenerate,
    counterexampleGraphXYZ3_isDegenerate.isSubgraphDegenerate,
    by decide, hUT, Finset.disjoint_empty_left _, by decide, by decide, ⟨hX, hY, hZ⟩, by omega⟩

end ClaimValueOfXYZ

/-! ### 3. Discrepancy 3: Discharging Arithmetic Identity (Appendix, line 2168) -/

section DischargeArithmetic

/-- Exact rational identity for the left-hand expression in the proof of Claim
`\label{claim:discharge}` (line 2168): for every $D \neq 16$,
$(15 D + 6 \cdot 72) / (D / 4 - 4) = 60 + 2688 / (D - 16)$. -/
theorem discharge_exact_identity (D : ℚ) (hD : D ≠ 16) :
    (15 * D + 6 * 72) / (D / 4 - 4) = 60 + 2688 / (D - 16) := by
  have h1 : D / 4 - 4 ≠ 0 := by intro h; apply hD; linarith
  have h2 : D - 16 ≠ 0 := sub_ne_zero.mpr hD
  rw [div_eq_iff h1]; field_simp [h2]; ring

/-- Numerical witness at $D = 1733$ (satisfying $D > 1732$ in the proof of Claim
`\label{claim:discharge}`, line 2168): the exact discharging ratio $(15 D + 6 \cdot 72) / (D/4 - 4)$
strictly exceeds $61$, whereas the simplified expression $60 + (12 \cdot 144) / (D - 4)$ is strictly
less than $61$. -/
theorem discharge_bound_exceeds_61_at_1733 :
    (61 : ℚ) < (15 * 1733 + 6 * 72) / ((1733 : ℚ) / 4 - 4) ∧
      (60 : ℚ) + (12 * 144) / (1733 - 4) < 61 := by
  norm_num

/-- Sharp threshold for the exact discharging ratio at line 2168: for $D > 16$,
$(15 D + 6 \cdot 72) / (D / 4 - 4) < 61$ if and only if $D > 2704$. -/
theorem discharge_bound_lt_61_iff (D : ℚ) (hD : 16 < D) :
    (15 * D + 6 * 72) / (D / 4 - 4) < 61 ↔ 2704 < D := by
  rw [discharge_exact_identity D (ne_of_gt hD)]
  have hpos : 0 < D - 16 := sub_pos.mpr hD
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := (div_lt_one hpos).mp (by linarith : 2688 / (D - 16) < 1); linarith
  · have hlt : 2688 / (D - 16) < 1 := (div_lt_one hpos).mpr (by linarith); linarith

end DischargeArithmetic

/-! ### 4. Discrepancy 4: Excluding `w ∈ R_v` via Remark `rem:ScapV` (Section 3.3, line 1585) -/

section RvStepDiscrepancy

/-- An $8$-vertex $2$-degenerate graph on `Fin 8` where `T* = {0, 1, 2, 3}`, `S* = {4, 5}`,
`S = {4, 5, 7}`, and `R* = {6, 7}`. Every edge meets `S`, `S` is a clique in `G^2`, and
`G* = deleteEdgesOutside G S*` satisfies properties (a)–(e) and Remark `\label{rem:ScapV}`, yet
the unique common neighbor `w = 6` of `v = 4 ∈ V_{0,1}` and `u = 7 ∈ S_{0,1}` lies in `R_v`. -/
def counterexampleGraphRv : SimpleGraph (Fin 8) where
  Adj u v :=
    let a := min u.val v.val; let b := max u.val v.val
    (a = 0 ∧ b = 4) ∨ (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 5) ∨ (a = 3 ∧ b = 5) ∨
      (a = 4 ∧ b = 6) ∨ (a = 5 ∧ b = 6) ∨ (a = 2 ∧ b = 7) ∨ (a = 3 ∧ b = 7) ∨ (a = 6 ∧ b = 7)
  symm := ⟨fun _ _ h ↦ by simpa only [min_comm, max_comm] using h⟩
  loopless := ⟨fun _ h ↦ by simp only [min_self, max_self] at h; omega⟩
theorem counterexampleGraphRv_def :
    counterexampleGraphRv.Adj = fun u v ↦
      let a := min u.val v.val; let b := max u.val v.val
      (a = 0 ∧ b = 4) ∨ (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 5) ∨ (a = 3 ∧ b = 5) ∨
        (a = 4 ∧ b = 6) ∨ (a = 5 ∧ b = 6) ∨ (a = 2 ∧ b = 7) ∨ (a = 3 ∧ b = 7) ∨
        (a = 6 ∧ b = 7) := by rfl
@[simp, grind =] theorem counterexampleGraphRv_adj {u v : Fin 8} :
    counterexampleGraphRv.Adj u v ↔
      let a := min u.val v.val; let b := max u.val v.val
      (a = 0 ∧ b = 4) ∨ (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 5) ∨ (a = 3 ∧ b = 5) ∨
        (a = 4 ∧ b = 6) ∨ (a = 5 ∧ b = 6) ∨ (a = 2 ∧ b = 7) ∨ (a = 3 ∧ b = 7) ∨
        (a = 6 ∧ b = 7) := by rfl

/-- Decidability of adjacency in `counterexampleGraphRv`. -/
instance instDecidableRelCounterexampleGraphRvAdj : DecidableRel counterexampleGraphRv.Adj :=
  fun _ _ ↦ decidable_of_iff' _ counterexampleGraphRv_adj

/-- Decidability of adjacency in `deleteEdgesOutside counterexampleGraphRv {4, 5}`. -/
instance instDecidableRelCounterexampleGraphRvStarAdj :
    DecidableRel (deleteEdgesOutside counterexampleGraphRv
      (({4, 5} : Finset (Fin 8)) : Set (Fin 8))).Adj :=
  fun _ _ ↦ decidable_of_iff' _ deleteEdgesOutside_adj

/-- Ordering `[7, 6, 4, 5, 0, 1, 2, 3]` witnessing that `G* = deleteEdgesOutside G {4, 5}` is nice
with respect to `S* = {4, 5}` with `T* = {0, 1, 2, 3}` and `R* = {6, 7}`. -/
def counterexampleOrdStarRv : Fin 8 ≃ Fin 8 where
  toFun := ![7, 6, 4, 5, 0, 1, 2, 3]
  invFun := ![4, 5, 6, 7, 2, 3, 1, 0]
  left_inv := by decide
  right_inv := by decide
theorem counterexampleOrdStarRv_toFun :
    counterexampleOrdStarRv.toFun = ![7, 6, 4, 5, 0, 1, 2, 3] := by rfl
theorem counterexampleOrdStarRv_invFun :
    counterexampleOrdStarRv.invFun = ![4, 5, 6, 7, 2, 3, 1, 0] := by rfl

private def counterexampleOrdDegRv : Fin 8 ≃ Fin 8 where
  toFun := ![2, 3, 5, 7, 6, 4, 0, 1]
  invFun := ![6, 7, 0, 1, 5, 2, 4, 3]
  left_inv := by decide
  right_inv := by decide

/-- `counterexampleGraphRv` is $2$-degenerate (witnessed by `[2, 3, 5, 7, 6, 4, 0, 1]`). -/
theorem counterexampleGraphRv_isDegenerate : counterexampleGraphRv.IsDegenerate 2 :=
  isDegenerate_iff_exists_equiv_fin.mpr
    ⟨8, counterexampleOrdDegRv,
      isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mpr (by decide)⟩

/-- Counterexample to the proof step at Section 3.3, Claim `\label{size of S(ij)}` (line 1585):
`counterexampleGraphRv` with `S = {4, 5, 7}`, `S* = {4, 5}`, `G* = deleteEdgesOutside G S*`, and
`ord* = counterexampleOrdStarRv` satisfies $2$-degeneracy, properties (a)–(e) (every edge meets
`S`, `S` is a clique in `G^2`, `S* ⊆ S`, `#(S \ S*) ≤ 60`, `G*` is nice with respect to `S*` with
order `ord*`, and both `S*` and `V \ S*` are independent in `G*`), and Remark `\label{rem:ScapV}`
(`#(N_G(w) ∩ S*) ≤ 2` for every `w ∈ R*`). Yet for `0, 1 ∈ T*`, `4 ∈ V_{0,1}`, `5 ∈ D_{0,1}`, and
`7 ∈ S_{0,1}`, every common neighbor `w` of `4` and `7` in `G` belongs to `R_4` (specifically
`w = 6 ∈ R_4`), so Remark `\label{rem:ScapV}` alone does not imply `w ∈ R* \ R_v`. -/
theorem counterexample_rv_step_fails :
    let G := counterexampleGraphRv
    let S : Finset (Fin 8) := {4, 5, 7}
    let Sstar : Finset (Fin 8) := {4, 5}
    let Gstar := deleteEdgesOutside G (Sstar : Set (Fin 8))
    let Tstar := afterSet Gstar Sstar counterexampleOrdStarRv
    let Rstar := restSet Gstar Sstar counterexampleOrdStarRv
    G.IsDegenerate 2 ∧
      (∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S) ∧
      (G.graphPower 2).IsClique (S : Set (Fin 8)) ∧
      Sstar ⊆ S ∧ #(S \ Sstar) ≤ 60 ∧
      IsNiceWithOrder Gstar (Sstar : Set (Fin 8)) counterexampleOrdStarRv ∧
      Gstar.IsIndepSet (Sstar : Set (Fin 8))ᶜ ∧
      (∀ r ∈ Rstar, #(G.neighborFinset r ∩ Sstar) ≤ 2) ∧
      (0 : Fin 8) ∈ Tstar ∧ (1 : Fin 8) ∈ Tstar ∧
      (4 : Fin 8) ∈ vPair Gstar Sstar 0 1 ∧
      (5 : Fin 8) ∈ dPair Gstar Sstar 0 1 ∧
      (7 : Fin 8) ∈ sPair G S Sstar 0 1 ∧
      (6 : Fin 8) ∈ rvSet Gstar Rstar (dPair Gstar Sstar 0 1) 4 ∧
      (∀ w : Fin 8, G.Adj 4 w → G.Adj w 7 →
        w ∈ rvSet Gstar Rstar (dPair Gstar Sstar 0 1) 4) := by
  dsimp only
  let G := counterexampleGraphRv
  let S : Finset (Fin 8) := {4, 5, 7}
  let Sstar : Finset (Fin 8) := {4, 5}
  let Gstar := deleteEdgesOutside G (Sstar : Set (Fin 8))
  let Tstar := afterSet Gstar Sstar counterexampleOrdStarRv
  let Rstar := restSet Gstar Sstar counterexampleOrdStarRv
  have hScl : (G.graphPower 2).IsClique (S : Set (Fin 8)) := by
    intro a ha b hb hne
    rw [graphPower_two_adj_iff]
    refine ⟨hne, Or.inr ⟨6, ?_, ?_⟩⟩
    · have ha' : a = 4 ∨ a = 5 ∨ a = 7 := by simpa [S] using ha
      rcases ha' with rfl | rfl | rfl <;> decide
    · have hb' : b = 4 ∨ b = 5 ∨ b = 7 := by simpa [S] using hb
      rcases hb' with rfl | rfl | rfl <;> decide
  have hSstarCl : (Gstar.graphPower 2).IsClique (Sstar : Set (Fin 8)) := by
    intro a ha b hb hne
    rw [graphPower_two_adj_iff]
    refine ⟨hne, Or.inr ⟨6, ?_, ?_⟩⟩
    · have ha' : a = 4 ∨ a = 5 := by simpa [Sstar] using ha
      rcases ha' with rfl | rfl <;> exact deleteEdgesOutside_adj.mpr ⟨by decide, Or.inl (by decide)⟩
    · have hb' : b = 4 ∨ b = 5 := by simpa [Sstar] using hb
      rcases hb' with rfl | rfl <;> exact deleteEdgesOutside_adj.mpr ⟨by decide, Or.inr (by decide)⟩
  have hIndStar : Gstar.IsIndepSet (Sstar : Set (Fin 8)) := by
    intro a ha b hb _ hadj
    have ha' : a = 4 ∨ a = 5 := by simpa [Sstar] using ha
    have hb' : b = 4 ∨ b = 5 := by simpa [Sstar] using hb
    have hGadj := (deleteEdgesOutside_adj.mp hadj).1
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> exact absurd hGadj (by decide)
  have hOrdStar : IsLaterDegeneracyOrdering Gstar 2 counterexampleOrdStarRv := by
    rw [isLaterDegeneracyOrdering_iff_card_laterNeighborFinset_le]
    intro i
    rw [laterNeighborFinset_def]
    have hsub : (Finset.univ.filter fun j ↦
        i < j ∧ Gstar.Adj (counterexampleOrdStarRv i) (counterexampleOrdStarRv j)) =
        Finset.univ.filter fun j ↦ i < j ∧
          G.Adj (counterexampleOrdStarRv i) (counterexampleOrdStarRv j) ∧
          (counterexampleOrdStarRv i ∈ Sstar ∨ counterexampleOrdStarRv j ∈ Sstar) := by
      ext j; simp [Gstar, deleteEdgesOutside_adj]
    rw [hsub]
    fin_cases i <;> decide
  have hConStar : IsConsecutiveInOrder (Sstar : Set (Fin 8)) counterexampleOrdStarRv := by
    rw [isConsecutiveInOrder_iff]
    intro i j k hij hjk hi hk
    have hi23 : i = 2 ∨ i = 3 := by fin_cases i <;> simp_all [Sstar, counterexampleOrdStarRv]
    have hk23 : k = 2 ∨ k = 3 := by fin_cases k <;> simp_all [Sstar, counterexampleOrdStarRv]
    have hj23 : j = 2 ∨ j = 3 := by
      rcases hi23 with rfl | rfl <;> rcases hk23 with rfl | rfl <;>
        exact (by omega : j.val = 2 ∨ j.val = 3).imp Fin.ext Fin.ext
    rcases hj23 with rfl | rfl <;> decide
  have hNice : IsNiceWithOrder Gstar (Sstar : Set (Fin 8)) counterexampleOrdStarRv :=
    isNiceWithOrder_iff.mpr ⟨hSstarCl, hIndStar, hOrdStar, hConStar⟩
  have hT0 : (0 : Fin 8) ∈ Tstar := by
    rw [mem_afterSet]; refine ⟨by decide, ⟨4, by decide, ?_⟩⟩
    exact deleteEdgesOutside_adj.mpr ⟨by decide, Or.inr (by decide)⟩
  have hT1 : (1 : Fin 8) ∈ Tstar := by
    rw [mem_afterSet]; refine ⟨by decide, ⟨4, by decide, ?_⟩⟩
    exact deleteEdgesOutside_adj.mpr ⟨by decide, Or.inr (by decide)⟩
  have hR6 : (6 : Fin 8) ∈ Rstar := by
    rw [mem_restSet, mem_afterSet]; refine ⟨by decide, fun h ↦ ?_⟩
    have := h.1 4 (by decide); exact absurd this (by decide)
  have hR_deg : ∀ r ∈ Rstar, #(G.neighborFinset r ∩ Sstar) ≤ 2 := by
    intro r _; exact (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
  have hV4 : (4 : Fin 8) ∈ vPair Gstar Sstar 0 1 := by
    rw [mem_vPair]
    exact ⟨by decide, deleteEdgesOutside_adj.mpr ⟨by decide, Or.inl (by decide)⟩,
      deleteEdgesOutside_adj.mpr ⟨by decide, Or.inl (by decide)⟩⟩
  have hD5 : (5 : Fin 8) ∈ dPair Gstar Sstar 0 1 := by
    rw [mem_dPair]
    refine ⟨by decide, fun h ↦ ?_, fun h ↦ ?_⟩
    · exact absurd (deleteEdgesOutside_adj.mp h).1 (by decide)
    · exact absurd (deleteEdgesOutside_adj.mp h).1 (by decide)
  have hS7 : (7 : Fin 8) ∈ sPair G S Sstar 0 1 := by
    rw [mem_sPair]; exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hRv6 : (6 : Fin 8) ∈ rvSet Gstar Rstar (dPair Gstar Sstar 0 1) 4 := by
    rw [mem_rvSet]
    exact ⟨hR6, deleteEdgesOutside_adj.mpr ⟨by decide, Or.inl (by decide)⟩,
      5, hD5, deleteEdgesOutside_adj.mpr ⟨by decide, Or.inr (by decide)⟩⟩
  have hAllRv : ∀ w : Fin 8, G.Adj 4 w → G.Adj w 7 →
      w ∈ rvSet Gstar Rstar (dPair Gstar Sstar 0 1) 4 := by
    intro w h4w hw7
    have hw6 : w = 6 := by
      fin_cases w <;> first | rfl | exact absurd h4w (by decide) | exact absurd hw7 (by decide)
    exact hw6 ▸ hRv6
  refine ⟨counterexampleGraphRv_isDegenerate, by decide, hScl, by decide, by decide, hNice,
    isIndepSet_compl_deleteEdgesOutside, hR_deg, hT0, hT1, hV4, hD5, hS7, hRv6, hAllRv⟩

end RvStepDiscrepancy

end Papers.arxiv_2311_02914

