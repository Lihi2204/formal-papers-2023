module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmin Aguillon, Eric Burkholder, Xingyu
   Cheng, Spencer Eddins, Emma Harrell, Kenji Kozai, Elijah Leake, Pedro Morales, "Linking
   number of monotonic cycles in random book embeddings of complete graphs", arXiv:2301.02082,
   https://arxiv.org/abs/2301.02082v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02082.InteriorEdges
public import Papers.arxiv_2301_02082.MeanSquaredLinking
public import Papers.arxiv_2301_02082.EulerianDistribution
public import Papers.arxiv_2301_02082.CycleEnumeration

/-!
# Solomon's Link Witness and Link Type Distribution in Random Book Embeddings of $K_6$

This module formalizes the concrete $K_6$ book-embedding witness realizing Solomon's link with
linking number $-2$ (Section 4, Figure 3, Table 1 of `arXiv:2301.02082`) and the exact
distribution of two-component link types (trivial link, Hopf link, and Solomon's link) in
random book embeddings of $K_6$ (Section 5, Figure 8).

## Main declarations

- `k6CycleP1`, `k6CycleQ1`, `k6CycleP2`, `k6CycleQ2`, `k6CycleP3`, `k6CycleQ3`: the three
  canonical pairs of disjoint oriented $3$-cycles in $K_6$ having $i = 1, 2, 3$ interior edges
  each and $0, 4, 6$ crossings respectively.
- `solomonPermK6`, `solomonPermK6_table1_rows`, `linkingNumber_solomonPermK6`: explicit height
  permutation of the $9$ interior edges of $K_6$ realizing Table 1 (sheet ranks
  `(4, 3, 2, 1, 0, 5)` and crossing signs `-1, -1, -1, -1, +1, -1`) and Figure 3 with
  $\ell(P_3 \cup Q_3) = -2$.
- `K6LinkType`, `classifyLinkingNumber`, `k6_linkingNumber_mem_Icc`,
  `classifyLinkingNumber_eq_trivial_iff`, `classifyLinkingNumber_eq_hopf_iff`,
  `classifyLinkingNumber_eq_solomon_iff`: topological link-type classification on $K_6$
  ($\ell = 0$ trivial link, $\ell = \pm 1$ Hopf link, $\ell = \pm 2$ Solomon's link) and
  exhaustiveness of $\ell \in \{-2, -1, 0, 1, 2\}$ for all disjoint $3$-cycles in $K_6$.
- `k6CondProbTrivial`, `k6CondProbHopf`, `k6CondProbSolomon`: conditional probabilities of
  trivial, Hopf, and Solomon links given $i \in \{1, 2, 3\}$ interior edges, together with direct
  empirical proportions over `Equiv.Perm (InteriorEdge 6)` for arbitrary disjoint $3$-cycles.
- `K6DisjointCyclePair`, `k6LeftCycle`, `k6RightCycle`, `k6InteriorPairCount`, `k6ProbTrivial`,
  `k6ProbHopf`, `k6ProbSolomon`, `totalMeanSquaredLinking_three`: the $10$ unordered pairs of
  disjoint $3$-cycles in $K_6$, overall empirical and closed-form probabilities $151/200$,
  $73/300$, $1/600$, expected link counts $151/20$, $73/30$, $1/60$, and $49/20$ per random book
  embedding, and $\mathbb{E}[\ell^2] = 1/4$.

## Source correspondence

- Section 4 (`rev4.tex` lines 469–549, Figure 3 , Table 1
  ): `k6CycleP3`, `k6CycleQ3`, `solomonPermK6`,
  `solomonPermK6_table1_rows`, and `linkingNumber_solomonPermK6`.
- Section 5 (`rev4.tex` lines 1027–1148, Figure 8 ): `k6CycleP1`,
  `k6CycleQ1`, `k6CycleP2`, `k6CycleQ2`, `K6LinkType`, `classifyLinkingNumber`,
  `k6_linkingNumber_mem_Icc`, `k6CondProbTrivial`, `k6CondProbHopf`, `k6CondProbSolomon`,
  `K6DisjointCyclePair`, `k6ProbTrivial`, `k6ProbHopf`, `k6ProbSolomon`, and
  `totalMeanSquaredLinking_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_02082

/-! ### Three canonical pairs of disjoint $3$-cycles in $K_6$ -/

section K6CyclePairs

/-- Three-element vertex sequence `(a, b, c) : Fin 3 → Fin 6` in $K_6$. -/
def tripleVerts (a b c : Fin 6) : Fin 3 → Fin 6
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

/-- Construct an oriented $3$-cycle `(a, b, c)` in $K_6$ from three pairwise distinct vertices. -/
def mkCycle6 (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    OrientedCycle 6 3 where
  verts := tripleVerts a b c
  three_le := le_rfl
  injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [tripleVerts]

/-- First $3$-cycle $P_1 = (v_1, v_2, v_3)$ (`0, 1, 2`) of the $i = 1$ interior-edge pair in
$K_6$ (Figure 8, left). -/
def k6CycleP1 : OrientedCycle 6 3 :=
  mkCycle6 0 1 2 (by decide) (by decide) (by decide)

/-- Second $3$-cycle $Q_1 = (v_4, v_5, v_6)$ (`3, 4, 5`) of the $i = 1$ interior-edge pair in
$K_6$ (Figure 8, left). -/
def k6CycleQ1 : OrientedCycle 6 3 :=
  mkCycle6 3 4 5 (by decide) (by decide) (by decide)

/-- First $3$-cycle $P_2 = (v_1, v_3, v_4)$ (`0, 2, 3`) of the $i = 2$ interior-edge pair in
$K_6$ (Figure 8, middle). -/
def k6CycleP2 : OrientedCycle 6 3 :=
  mkCycle6 0 2 3 (by decide) (by decide) (by decide)

/-- Second $3$-cycle $Q_2 = (v_2, v_5, v_6)$ (`1, 4, 5`) of the $i = 2$ interior-edge pair in
$K_6$ (Figure 8, middle). -/
def k6CycleQ2 : OrientedCycle 6 3 :=
  mkCycle6 1 4 5 (by decide) (by decide) (by decide)

/-- First $3$-cycle $P_3 = (v_1, v_3, v_5)$ (`0, 2, 4`) of the $i = 3$ interior-edge pair in
$K_6$ (Figure 3 and Figure 8, right). -/
def k6CycleP3 : OrientedCycle 6 3 :=
  mkCycle6 0 2 4 (by decide) (by decide) (by decide)

/-- Second $3$-cycle $Q_3 = (v_2, v_4, v_6)$ (`1, 3, 5`) of the $i = 3$ interior-edge pair in
$K_6$ (Figure 3 and Figure 8, right). -/
def k6CycleQ3 : OrientedCycle 6 3 :=
  mkCycle6 1 3 5 (by decide) (by decide) (by decide)

private lemma disjointCycles_of_fin3 {N : ℕ} (P Q : OrientedCycle N 3)
    (h : ∀ i j : Fin 3, P.verts i ≠ Q.verts j) : DisjointCycles P Q := by
  rw [disjointCycles_iff, Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  exact h i j hj.symm

private lemma isStrictlyIncreasing_mkCycle6 (a b c : Fin 6)
    (hab : a < b) (hbc : b < c) :
    (mkCycle6 a b c hab.ne (lt_trans hab hbc).ne hbc.ne).IsStrictlyIncreasing := by
  refine ⟨0, fun r ↦ ?_⟩
  fin_cases r <;> simp [mkCycle6, tripleVerts, cycShift_def, hab, hbc]

/-- `k6CycleP1` and `k6CycleQ1` are vertex-disjoint. -/
theorem disjointCycles_k6CycleP1_k6CycleQ1 : DisjointCycles k6CycleP1 k6CycleQ1 :=
  disjointCycles_of_fin3 _ _ fun i j ↦ by fin_cases i <;> fin_cases j <;> decide

/-- `k6CycleP2` and `k6CycleQ2` are vertex-disjoint. -/
theorem disjointCycles_k6CycleP2_k6CycleQ2 : DisjointCycles k6CycleP2 k6CycleQ2 :=
  disjointCycles_of_fin3 _ _ fun i j ↦ by fin_cases i <;> fin_cases j <;> decide

/-- `k6CycleP3` and `k6CycleQ3` are vertex-disjoint. -/
theorem disjointCycles_k6CycleP3_k6CycleQ3 : DisjointCycles k6CycleP3 k6CycleQ3 :=
  disjointCycles_of_fin3 _ _ fun i j ↦ by fin_cases i <;> fin_cases j <;> decide

/-- `k6CycleP1` is strictly increasing and hence monotonic. -/
theorem isStrictlyIncreasing_k6CycleP1 : k6CycleP1.IsStrictlyIncreasing :=
  isStrictlyIncreasing_mkCycle6 0 1 2 (by decide) (by decide)

/-- `k6CycleQ1` is strictly increasing and hence monotonic. -/
theorem isStrictlyIncreasing_k6CycleQ1 : k6CycleQ1.IsStrictlyIncreasing :=
  isStrictlyIncreasing_mkCycle6 3 4 5 (by decide) (by decide)

/-- `k6CycleP2` is strictly increasing and hence monotonic. -/
theorem isStrictlyIncreasing_k6CycleP2 : k6CycleP2.IsStrictlyIncreasing :=
  isStrictlyIncreasing_mkCycle6 0 2 3 (by decide) (by decide)

/-- `k6CycleQ2` is strictly increasing and hence monotonic. -/
theorem isStrictlyIncreasing_k6CycleQ2 : k6CycleQ2.IsStrictlyIncreasing :=
  isStrictlyIncreasing_mkCycle6 1 4 5 (by decide) (by decide)

/-- `k6CycleP3` is strictly increasing and hence monotonic. -/
theorem isStrictlyIncreasing_k6CycleP3 : k6CycleP3.IsStrictlyIncreasing :=
  isStrictlyIncreasing_mkCycle6 0 2 4 (by decide) (by decide)

/-- `k6CycleQ3` is strictly increasing and hence monotonic. -/
theorem isStrictlyIncreasing_k6CycleQ3 : k6CycleQ3.IsStrictlyIncreasing :=
  isStrictlyIncreasing_mkCycle6 1 3 5 (by decide) (by decide)

private lemma interiorEdgeCount_mkCycle6 (a b c : Fin 6)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    [Decidable (IsInteriorEdge 6 a b)] [Decidable (IsInteriorEdge 6 b c)]
    [Decidable (IsInteriorEdge 6 c a)] :
    (mkCycle6 a b c hab hac hbc).interiorEdgeCount =
      (if IsInteriorEdge 6 a b then 1 else 0) +
      (if IsInteriorEdge 6 b c then 1 else 0) +
      (if IsInteriorEdge 6 c a then 1 else 0) := by
  classical
  rw [OrientedCycle.interiorEdgeCount_eq_card_filter]
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  have h0not : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
  have h1not : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have he0 : (mkCycle6 a b c hab hac hbc).dirEdge 0 = (a, b) := rfl
  have he1 : (mkCycle6 a b c hab hac hbc).dirEdge 1 = (b, c) := rfl
  have he2 : (mkCycle6 a b c hab hac hbc).dirEdge 2 = (c, a) := rfl
  rw [he0, he1, he2]
  by_cases hab' : IsInteriorEdge 6 a b <;>
    by_cases hbc' : IsInteriorEdge 6 b c <;>
    by_cases hca' : IsInteriorEdge 6 c a <;>
    simp [hab', hbc', hca', h0not, h1not]

private lemma not_isInteriorEdge_6 {u v : Fin 6}
    (h : ¬ (u ≠ v ∧ ¬ (u ≠ v ∧ ((v.val + 6 - u.val) % 6 = 1 ∨
      (u.val + 6 - v.val) % 6 = 1)))) : ¬ IsInteriorEdge 6 u v := by
  rw [isInteriorEdge_iff, isExteriorEdge_iff, cycDist_def, cycDist_def]
  exact h

/-- Decidable arithmetic helper for `IsInteriorEdge 6 u v`. -/
theorem isInteriorEdge_6 {u v : Fin 6}
    (h : u ≠ v ∧ ¬ (u ≠ v ∧ ((v.val + 6 - u.val) % 6 = 1 ∨
      (u.val + 6 - v.val) % 6 = 1))) : IsInteriorEdge 6 u v := by
  rw [isInteriorEdge_iff, isExteriorEdge_iff, cycDist_def, cycDist_def]
  exact h

/-- `k6CycleP1` has `1` interior edge (`(2, 0)`). -/
theorem interiorEdgeCount_k6CycleP1 : k6CycleP1.interiorEdgeCount = 1 := by
  classical
  rw [k6CycleP1, interiorEdgeCount_mkCycle6,
    ite_eq_right (not_isInteriorEdge_6 (by decide)),
    ite_eq_right (not_isInteriorEdge_6 (by decide)),
    ite_eq_left (isInteriorEdge_6 (by decide))]

/-- `k6CycleQ1` has `1` interior edge (`(5, 3)`). -/
theorem interiorEdgeCount_k6CycleQ1 : k6CycleQ1.interiorEdgeCount = 1 := by
  classical
  rw [k6CycleQ1, interiorEdgeCount_mkCycle6,
    ite_eq_right (not_isInteriorEdge_6 (by decide)),
    ite_eq_right (not_isInteriorEdge_6 (by decide)),
    ite_eq_left (isInteriorEdge_6 (by decide))]

/-- `k6CycleP2` has `2` interior edges (`(0, 2)` and `(3, 0)`). -/
theorem interiorEdgeCount_k6CycleP2 : k6CycleP2.interiorEdgeCount = 2 := by
  classical
  rw [k6CycleP2, interiorEdgeCount_mkCycle6,
    ite_eq_left (isInteriorEdge_6 (by decide)),
    ite_eq_right (not_isInteriorEdge_6 (by decide)),
    ite_eq_left (isInteriorEdge_6 (by decide))]

/-- `k6CycleQ2` has `2` interior edges (`(1, 4)` and `(5, 1)`). -/
theorem interiorEdgeCount_k6CycleQ2 : k6CycleQ2.interiorEdgeCount = 2 := by
  classical
  rw [k6CycleQ2, interiorEdgeCount_mkCycle6,
    ite_eq_left (isInteriorEdge_6 (by decide)),
    ite_eq_right (not_isInteriorEdge_6 (by decide)),
    ite_eq_left (isInteriorEdge_6 (by decide))]

/-- `k6CycleP3` has `3` interior edges (`(0, 2)`, `(2, 4)`, and `(4, 0)`). -/
theorem interiorEdgeCount_k6CycleP3 : k6CycleP3.interiorEdgeCount = 3 := by
  classical
  rw [k6CycleP3, interiorEdgeCount_mkCycle6,
    ite_eq_left (isInteriorEdge_6 (by decide)),
    ite_eq_left (isInteriorEdge_6 (by decide)),
    ite_eq_left (isInteriorEdge_6 (by decide))]

/-- `k6CycleQ3` has `3` interior edges (`(1, 3)`, `(3, 5)`, and `(5, 1)`). -/
theorem interiorEdgeCount_k6CycleQ3 : k6CycleQ3.interiorEdgeCount = 3 := by
  classical
  rw [k6CycleQ3, interiorEdgeCount_mkCycle6,
    ite_eq_left (isInteriorEdge_6 (by decide)),
    ite_eq_left (isInteriorEdge_6 (by decide)),
    ite_eq_left (isInteriorEdge_6 (by decide))]

/-- `k6CycleP1` and `k6CycleQ1` have `0` crossings in the circular diagram. -/
theorem crossingCount_k6CycleP1_k6CycleQ1 : crossingCount k6CycleP1 k6CycleQ1 = 0 :=
  crossingCount_eq_zero_of_one disjointCycles_k6CycleP1_k6CycleQ1
    (Or.inl isStrictlyIncreasing_k6CycleP1) (Or.inl isStrictlyIncreasing_k6CycleQ1)
    interiorEdgeCount_k6CycleP1

/-- `k6CycleP2` and `k6CycleQ2` have `4` crossings in the circular diagram. -/
theorem crossingCount_k6CycleP2_k6CycleQ2 : crossingCount k6CycleP2 k6CycleQ2 = 4 := by
  have h := crossingCount_eq_two_mul_of_two_le disjointCycles_k6CycleP2_k6CycleQ2
    (Or.inl isStrictlyIncreasing_k6CycleP2) (Or.inl isStrictlyIncreasing_k6CycleQ2)
    (by rw [interiorEdgeCount_k6CycleP2])
  rw [interiorEdgeCount_k6CycleP2] at h
  exact h

/-- `k6CycleP3` and `k6CycleQ3` have `6` crossings in the circular diagram. -/
theorem crossingCount_k6CycleP3_k6CycleQ3 : crossingCount k6CycleP3 k6CycleQ3 = 6 := by
  have h := crossingCount_eq_two_mul_of_two_le disjointCycles_k6CycleP3_k6CycleQ3
    (Or.inl isStrictlyIncreasing_k6CycleP3) (Or.inl isStrictlyIncreasing_k6CycleQ3)
    (by rw [interiorEdgeCount_k6CycleP3]; omega)
  rw [interiorEdgeCount_k6CycleP3] at h
  exact h

private lemma not_crossesPosDir_6 {u v w z : Fin 6}
    (h : ¬ (0 < (w.val + 6 - u.val) % 6 ∧
      (w.val + 6 - u.val) % 6 < (v.val + 6 - u.val) % 6 ∧
      (v.val + 6 - u.val) % 6 < (z.val + 6 - u.val) % 6)) :
    ¬ CrossesPosDir 6 u v w z := h

private lemma dirCrossingSign_eq_zero_of_not_crosses (σ : Equiv.Perm (InteriorEdge 6))
    {u v w z : Fin 6}
    (hp : ¬ CrossesPosDir 6 u v w z) (hn : ¬ CrossesNegDir 6 u v w z) :
    dirCrossingSign σ u v w z = 0 := by
  by_cases h1 : IsInteriorEdge 6 u v
  · by_cases h2 : IsInteriorEdge 6 w z
    · exact (dite_eq_left h1).trans
        ((dite_eq_left h2).trans ((ite_eq_right hp).trans (ite_eq_right hn)))
    · exact (dite_eq_left h1).trans (dite_eq_right h2)
  · exact dite_eq_right h1

/-- Every book embedding of $K_6$ gives `k6CycleP1` and `k6CycleQ1` linking number `0`. -/
theorem linkingNumber_k6CycleP1_k6CycleQ1 (σ : Equiv.Perm (InteriorEdge 6)) :
    linkingNumber σ k6CycleP1 k6CycleQ1 = 0 := by
  have hzero : ∀ r s : Fin 3,
      dirCrossingSign σ (k6CycleP1.dirEdge r).1 (k6CycleP1.dirEdge r).2
        (k6CycleQ1.dirEdge s).1 (k6CycleQ1.dirEdge s).2 = 0 := by
    intro r s
    refine dirCrossingSign_eq_zero_of_not_crosses σ (not_crossesPosDir_6 ?_)
      (not_crossesPosDir_6 ?_)
    · fin_cases r <;> fin_cases s <;>
        simp only [k6CycleP1, k6CycleQ1, OrientedCycle.dirEdge_fst,
          OrientedCycle.dirEdge_snd, cycNext_def] <;> decide
    · fin_cases r <;> fin_cases s <;>
        simp only [k6CycleP1, k6CycleQ1, OrientedCycle.dirEdge_fst,
          OrientedCycle.dirEdge_snd, cycNext_def] <;> decide
  rw [linkingNumber_def, crossingSum_def]
  simp only [hzero, Finset.sum_const_zero, Int.zero_ediv]

end K6CyclePairs

/-! ### Solomon's link witness in $K_6$ (Section 4, Figure 3, Table 1) -/

section SolomonWitness

/-- Symmetric height lookup on vertex pairs `(u, v)` of $K_6$ realizing Table 1 (`(0, 2) ↦ 4`,
`(1, 3) ↦ 3`, `(2, 4) ↦ 2`, `(3, 5) ↦ 1`, `(4, 0) ↦ 0`, `(5, 1) ↦ 5`, `(0, 3) ↦ 6`,
`(1, 4) ↦ 7`, `(2, 5) ↦ 8`). -/
def solomonPairHeight (u v : Fin 6) : Fin 9 :=
  match if u.val ≤ v.val then (u.val, v.val) else (v.val, u.val) with
  | (0, 2) => 4
  | (1, 3) => 3
  | (2, 4) => 2
  | (3, 5) => 1
  | (0, 4) => 0
  | (1, 5) => 5
  | (0, 3) => 6
  | (1, 4) => 7
  | (2, 5) => 8
  | _ => 0

/-- Symmetry of `solomonPairHeight`. -/
theorem solomonPairHeight_symm (u v : Fin 6) :
    solomonPairHeight u v = solomonPairHeight v u := by
  fin_cases u <;> fin_cases v <;> rfl

/-- Inverse map `Fin 9 → InteriorEdge 6` assigning each sheet height `0..8` to its interior edge
of $K_6$ in the Solomon link witness. -/
def solomonInvEdge : Fin 9 → InteriorEdge 6
  | ⟨0, _⟩ => InteriorEdge.mk (isInteriorEdge_6 (u := 4) (v := 0) (by decide))
  | ⟨1, _⟩ => InteriorEdge.mk (isInteriorEdge_6 (u := 3) (v := 5) (by decide))
  | ⟨2, _⟩ => InteriorEdge.mk (isInteriorEdge_6 (u := 2) (v := 4) (by decide))
  | ⟨3, _⟩ => InteriorEdge.mk (isInteriorEdge_6 (u := 1) (v := 3) (by decide))
  | ⟨4, _⟩ => InteriorEdge.mk (isInteriorEdge_6 (u := 0) (v := 2) (by decide))
  | ⟨5, _⟩ => InteriorEdge.mk (isInteriorEdge_6 (u := 5) (v := 1) (by decide))
  | ⟨6, _⟩ => InteriorEdge.mk (isInteriorEdge_6 (u := 0) (v := 3) (by decide))
  | ⟨7, _⟩ => InteriorEdge.mk (isInteriorEdge_6 (u := 1) (v := 4) (by decide))
  | ⟨8, _⟩ => InteriorEdge.mk (isInteriorEdge_6 (u := 2) (v := 5) (by decide))

private lemma solomonInvEdge_solomonPairHeight (u v : Fin 6)
    (h : IsInteriorEdge 6 u v) :
    (solomonInvEdge (solomonPairHeight u v)).1 = s(u, v) := by
  fin_cases u <;> fin_cases v
  all_goals first
    | exact absurd h (not_isInteriorEdge_6 (by decide))
    | rfl
    | exact Sym2.eq_swap

/-- Explicit bijection `InteriorEdge 6 ≃ Fin 9` assigning the Table 1 sheet heights
`(4, 3, 2, 1, 0, 5)` to `(e₁, e₂, e₃, e₄, e₅, e₆)` and `(6, 7, 8)` to the three main diagonals
of $K_6$. -/
def solomonHeightEquiv : InteriorEdge 6 ≃ Fin 9 where
  toFun e := Sym2.lift ⟨solomonPairHeight, fun _ _ ↦ solomonPairHeight_symm _ _⟩ e.1
  invFun := solomonInvEdge
  left_inv := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      exact Subtype.ext (solomonInvEdge_solomonPairHeight u v he)
  right_inv := by
    intro k
    fin_cases k <;> (dsimp only [solomonInvEdge, Sym2.lift_mk]; decide)

/-- Explicit height permutation of the $9$ interior edges of $K_6$ realizing Table 1 and Figure 3
(`e₁ = (0, 2)` at height `4`, `e₂ = (1, 3)` at height `3`, `e₃ = (2, 4)` at height `2`,
`e₄ = (3, 5)` at height `1`, `e₅ = (4, 0)` at height `0`, `e₆ = (5, 1)` at height `5`, and
`(0, 3), (1, 4), (2, 5)` at heights `6, 7, 8`). -/
noncomputable def solomonPermK6 : Equiv.Perm (InteriorEdge 6) :=
  let eFin : InteriorEdge 6 ≃ Fin 9 :=
    (@Fintype.equivFin (InteriorEdge 6) (instFintypeInteriorEdge 6)).trans
      (finCongr (card_interiorEdge (by omega : 3 ≤ 6)))
  Equiv.trans solomonHeightEquiv eFin.symm

private lemma edgeHeight_solomonPermK6_val (e : InteriorEdge 6) :
    (edgeHeight solomonPermK6 e).val = (solomonHeightEquiv e).val :=
  congrArg Fin.val
    ((@Fintype.equivFin (InteriorEdge 6) (instFintypeInteriorEdge 6)).apply_symm_apply _)

private lemma crossesPosDir_6 {u v w z : Fin 6}
    (h : 0 < (w.val + 6 - u.val) % 6 ∧
      (w.val + 6 - u.val) % 6 < (v.val + 6 - u.val) % 6 ∧
      (v.val + 6 - u.val) % 6 < (z.val + 6 - u.val) % 6) :
    CrossesPosDir 6 u v w z := h

private lemma dirCrossingSign_solomon_pos {u v w z : Fin 6}
    (h1 : IsInteriorEdge 6 u v) (h2 : IsInteriorEdge 6 w z)
    (hp : CrossesPosDir 6 u v w z)
    (hlt : (solomonHeightEquiv (dirToInteriorEdge h2)).val <
      (solomonHeightEquiv (dirToInteriorEdge h1)).val) :
    dirCrossingSign solomonPermK6 u v w z = -1 := by
  have hlt' : edgeHeight solomonPermK6 (dirToInteriorEdge h2) <
      edgeHeight solomonPermK6 (dirToInteriorEdge h1) := by
    rw [Fin.lt_def, edgeHeight_solomonPermK6_val, edgeHeight_solomonPermK6_val]
    exact hlt
  exact (dite_eq_left h1).trans
    ((dite_eq_left h2).trans ((ite_eq_left hp).trans (ite_eq_left hlt')))

private lemma dirCrossingSign_solomon_pos_top {u v w z : Fin 6}
    (h1 : IsInteriorEdge 6 u v) (h2 : IsInteriorEdge 6 w z)
    (hp : CrossesPosDir 6 u v w z)
    (hge : ¬ (solomonHeightEquiv (dirToInteriorEdge h2)).val <
      (solomonHeightEquiv (dirToInteriorEdge h1)).val) :
    dirCrossingSign solomonPermK6 u v w z = 1 := by
  have hge' : ¬ edgeHeight solomonPermK6 (dirToInteriorEdge h2) <
      edgeHeight solomonPermK6 (dirToInteriorEdge h1) := by
    rw [Fin.lt_def, edgeHeight_solomonPermK6_val, edgeHeight_solomonPermK6_val]
    exact hge
  exact (dite_eq_left h1).trans
    ((dite_eq_left h2).trans ((ite_eq_left hp).trans (ite_eq_right hge')))

private lemma dirCrossingSign_solomon_neg {u v w z : Fin 6}
    (h1 : IsInteriorEdge 6 u v) (h2 : IsInteriorEdge 6 w z)
    (hnp : ¬ CrossesPosDir 6 u v w z) (hn : CrossesNegDir 6 u v w z)
    (hlt : (solomonHeightEquiv (dirToInteriorEdge h1)).val <
      (solomonHeightEquiv (dirToInteriorEdge h2)).val) :
    dirCrossingSign solomonPermK6 u v w z = -1 := by
  have hlt' : edgeHeight solomonPermK6 (dirToInteriorEdge h1) <
      edgeHeight solomonPermK6 (dirToInteriorEdge h2) := by
    rw [Fin.lt_def, edgeHeight_solomonPermK6_val, edgeHeight_solomonPermK6_val]
    exact hlt
  exact (dite_eq_left h1).trans
    ((dite_eq_left h2).trans ((ite_eq_right hnp).trans ((ite_eq_left hn).trans (ite_eq_left hlt'))))

private lemma dirCrossingSign_solomon_entry (r s : Fin 3) :
    dirCrossingSign solomonPermK6 (k6CycleP3.dirEdge r).1 (k6CycleP3.dirEdge r).2
      (k6CycleQ3.dirEdge s).1 (k6CycleQ3.dirEdge s).2 =
    match r.val, s.val with
    | 0, 0 => -1
    | 0, 2 => -1
    | 1, 0 => -1
    | 1, 1 => -1
    | 2, 1 => -1
    | 2, 2 => 1
    | _, _ => 0 := by
  fin_cases r <;> fin_cases s <;>
    simp only [k6CycleP3, k6CycleQ3, OrientedCycle.dirEdge_fst,
      OrientedCycle.dirEdge_snd, cycNext_def]
  · exact dirCrossingSign_solomon_pos (isInteriorEdge_6 (by decide))
      (isInteriorEdge_6 (by decide)) (crossesPosDir_6 (by decide)) (by decide)
  · exact dirCrossingSign_eq_zero_of_not_crosses solomonPermK6
      (not_crossesPosDir_6 (by decide)) (not_crossesPosDir_6 (by decide))
  · exact dirCrossingSign_solomon_neg (isInteriorEdge_6 (by decide))
      (isInteriorEdge_6 (by decide)) (not_crossesPosDir_6 (by decide))
      (crossesPosDir_6 (by decide)) (by decide)
  · exact dirCrossingSign_solomon_neg (isInteriorEdge_6 (by decide))
      (isInteriorEdge_6 (by decide)) (not_crossesPosDir_6 (by decide))
      (crossesPosDir_6 (by decide)) (by decide)
  · exact dirCrossingSign_solomon_pos (isInteriorEdge_6 (by decide))
      (isInteriorEdge_6 (by decide)) (crossesPosDir_6 (by decide)) (by decide)
  · exact dirCrossingSign_eq_zero_of_not_crosses solomonPermK6
      (not_crossesPosDir_6 (by decide)) (not_crossesPosDir_6 (by decide))
  · exact dirCrossingSign_eq_zero_of_not_crosses solomonPermK6
      (not_crossesPosDir_6 (by decide)) (not_crossesPosDir_6 (by decide))
  · exact dirCrossingSign_solomon_neg (isInteriorEdge_6 (by decide))
      (isInteriorEdge_6 (by decide)) (not_crossesPosDir_6 (by decide))
      (crossesPosDir_6 (by decide)) (by decide)
  · exact dirCrossingSign_solomon_pos_top (isInteriorEdge_6 (by decide))
      (isInteriorEdge_6 (by decide)) (crossesPosDir_6 (by decide)) (by decide)

/-- **Solomon's link witness (`rev4.tex` lines 469–549, Figure 3, Table 1)**: under
`solomonPermK6`, the two disjoint $3$-cycles `k6CycleP3 = (0, 2, 4)` and
`k6CycleQ3 = (1, 3, 5)` in $K_6$ have linking number `-2`. -/
theorem linkingNumber_solomonPermK6 :
    linkingNumber solomonPermK6 k6CycleP3 k6CycleQ3 = -2 := by
  rw [linkingNumber_def, crossingSum_def]
  simp only [dirCrossingSign_solomon_entry, Fin.sum_univ_three]
  norm_num

/-- **Table 1 (, `rev4.tex` lines 528–539)**: under
`solomonPermK6`, the six edges `e₁ = (0, 2)`, `e₂ = (1, 3)`, `e₃ = (2, 4)`, `e₄ = (3, 5)`,
`e₅ = (4, 0)`, and `e₆ = (5, 1)` have 0-indexed sheet height ranks `(4, 3, 2, 1, 0, 5)`
(corresponding to 1-indexed `(5, 4, 3, 2, 1, 6)`), and the crossings between `e_j` and `e_{j+1}`
(`j = 1, …, 6`, with `e_7 = e_1`) have signs `-1, -1, -1, -1, 1, -1`. -/
theorem solomonPermK6_table1_rows :
    ((edgeHeight solomonPermK6
        (dirToInteriorEdge (isInteriorEdge_6 (u := 0) (v := 2) (by decide)))).val = 4 ∧
     (edgeHeight solomonPermK6
        (dirToInteriorEdge (isInteriorEdge_6 (u := 1) (v := 3) (by decide)))).val = 3 ∧
     (edgeHeight solomonPermK6
        (dirToInteriorEdge (isInteriorEdge_6 (u := 2) (v := 4) (by decide)))).val = 2 ∧
     (edgeHeight solomonPermK6
        (dirToInteriorEdge (isInteriorEdge_6 (u := 3) (v := 5) (by decide)))).val = 1 ∧
     (edgeHeight solomonPermK6
        (dirToInteriorEdge (isInteriorEdge_6 (u := 4) (v := 0) (by decide)))).val = 0 ∧
     (edgeHeight solomonPermK6
        (dirToInteriorEdge (isInteriorEdge_6 (u := 5) (v := 1) (by decide)))).val = 5) ∧
    (dirCrossingSign solomonPermK6 0 2 1 3 = -1 ∧
     dirCrossingSign solomonPermK6 1 3 2 4 = -1 ∧
     dirCrossingSign solomonPermK6 2 4 3 5 = -1 ∧
     dirCrossingSign solomonPermK6 3 5 4 0 = -1 ∧
     dirCrossingSign solomonPermK6 4 0 5 1 = 1 ∧
     dirCrossingSign solomonPermK6 5 1 0 2 = -1) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [edgeHeight_solomonPermK6_val]; decide
  · rw [edgeHeight_solomonPermK6_val]; decide
  · rw [edgeHeight_solomonPermK6_val]; decide
  · rw [edgeHeight_solomonPermK6_val]; decide
  · rw [edgeHeight_solomonPermK6_val]; decide
  · rw [edgeHeight_solomonPermK6_val]; decide
  · exact dirCrossingSign_solomon_entry 0 0
  · exact (dirCrossingSign_symm solomonPermK6 1 3 2 4).trans (dirCrossingSign_solomon_entry 1 0)
  · exact dirCrossingSign_solomon_entry 1 1
  · exact (dirCrossingSign_symm solomonPermK6 3 5 4 0).trans (dirCrossingSign_solomon_entry 2 1)
  · exact dirCrossingSign_solomon_entry 2 2
  · exact (dirCrossingSign_symm solomonPermK6 5 1 0 2).trans (dirCrossingSign_solomon_entry 0 2)

end SolomonWitness

/-! ### Section 5: $K_6$ link classification and probabilities -/

section K6Classification

/-- Topological link types of two disjoint $3$-cycles in a book embedding of $K_6$: the trivial
link ($\ell = 0$), the Hopf link ($\ell = \pm 1$), and Solomon's link ($\ell = \pm 2$). -/
inductive K6LinkType : Type
  | trivialLink
  | hopfLink
  | solomonLink
  deriving DecidableEq, Repr

/-- Classify a linking number `l : ℤ` of two disjoint $3$-cycles in a book embedding of $K_6$
into its topological link type (`0 ↦ trivialLink`, `±1 ↦ hopfLink`, `±2 ↦ solomonLink`). -/
def classifyLinkingNumber (l : ℤ) : K6LinkType :=
  if l = 0 then .trivialLink
  else if l = 1 ∨ l = -1 then .hopfLink
  else if l = 2 ∨ l = -2 then .solomonLink
  else .trivialLink

/-- `classifyLinkingNumber` sends `0` to `trivialLink`. -/
@[simp]
theorem classifyLinkingNumber_zero : classifyLinkingNumber 0 = .trivialLink := rfl

/-- `classifyLinkingNumber` sends `1` to `hopfLink`. -/
@[simp]
theorem classifyLinkingNumber_one : classifyLinkingNumber 1 = .hopfLink := rfl

/-- `classifyLinkingNumber` sends `-1` to `hopfLink`. -/
@[simp]
theorem classifyLinkingNumber_neg_one : classifyLinkingNumber (-1) = .hopfLink := rfl

/-- `classifyLinkingNumber` sends `2` to `solomonLink`. -/
@[simp]
theorem classifyLinkingNumber_two : classifyLinkingNumber 2 = .solomonLink := rfl

/-- `classifyLinkingNumber` sends `-2` to `solomonLink`. -/
@[simp]
theorem classifyLinkingNumber_neg_two : classifyLinkingNumber (-2) = .solomonLink := rfl

/-- Orientation reversal (`l ↦ -l`) preserves `classifyLinkingNumber`. -/
theorem classifyLinkingNumber_neg (l : ℤ) :
    classifyLinkingNumber (-l) = classifyLinkingNumber l := by
  dsimp only [classifyLinkingNumber]
  split_ifs <;> first | rfl | omega

/-- Conditional probability that two disjoint $3$-cycles in $K_6$ with $i$ interior edges form
the trivial link ($\ell = 0$) in a uniform random book embedding. -/
def k6CondProbTrivial (i : ℕ) : ℚ :=
  eulerianLinkingProb i 0

/-- Conditional probability that two disjoint $3$-cycles in $K_6$ with $i$ interior edges form
the Hopf link ($\ell = \pm 1$) in a uniform random book embedding. -/
def k6CondProbHopf (i : ℕ) : ℚ :=
  eulerianLinkingProb i (-1) + eulerianLinkingProb i 1

/-- Conditional probability that two disjoint $3$-cycles in $K_6$ with $i$ interior edges form
Solomon's link ($\ell = \pm 2$) in a uniform random book embedding. -/
def k6CondProbSolomon (i : ℕ) : ℚ :=
  eulerianLinkingProb i (-2) + eulerianLinkingProb i 2

private lemma eulerianLinkingProb_eval (i : ℕ) (l : ℤ) (c f : ℕ)
    (hc : eulerianLinkingCount i l = c) (hf : (2 * i - 1).factorial = f) :
    eulerianLinkingProb i l = (c : ℚ) / (f : ℚ) := by
  rw [eulerianLinkingProb_def, hc, hf]

private lemma eulerianLinkingProb_one_zero : eulerianLinkingProb 1 0 = 1 := by
  rw [eulerianLinkingProb_eval 1 0 1 1 (by rw [eulerianLinkingCount_def]; decide) rfl]
  norm_num

private lemma eulerianLinkingProb_one_one : eulerianLinkingProb 1 1 = 0 := by
  rw [eulerianLinkingProb_eval 1 1 0 1 (by rw [eulerianLinkingCount_def]; decide) rfl]
  norm_num

private lemma eulerianLinkingProb_one_neg_one : eulerianLinkingProb 1 (-1) = 0 := by
  rw [eulerianLinkingProb_eval 1 (-1) 0 1 (by rw [eulerianLinkingCount_def]; decide) rfl]
  norm_num

private lemma eulerianLinkingProb_one_two : eulerianLinkingProb 1 2 = 0 := by
  rw [eulerianLinkingProb_eval 1 2 0 1 (by rw [eulerianLinkingCount_def]; decide) rfl]
  norm_num

private lemma eulerianLinkingProb_one_neg_two : eulerianLinkingProb 1 (-2) = 0 := by
  rw [eulerianLinkingProb_eval 1 (-2) 0 1 (by rw [eulerianLinkingCount_def]; decide) rfl]
  norm_num

private lemma eulerianLinkingProb_two_zero : eulerianLinkingProb 2 0 = 2 / 3 := by
  rw [eulerianLinkingProb_eval 2 0 4 6 (by rw [eulerianLinkingCount_def]; decide) rfl]
  norm_num

private lemma eulerianLinkingProb_two_one : eulerianLinkingProb 2 1 = 1 / 6 := by
  rw [eulerianLinkingProb_eval 2 1 1 6 (by rw [eulerianLinkingCount_def]; decide) rfl]
  norm_num

private lemma eulerianLinkingProb_two_neg_one : eulerianLinkingProb 2 (-1) = 1 / 6 := by
  rw [eulerianLinkingProb_eval 2 (-1) 1 6 (by rw [eulerianLinkingCount_def]; decide) rfl]
  norm_num

private lemma eulerianLinkingProb_two_two : eulerianLinkingProb 2 2 = 0 := by
  rw [eulerianLinkingProb_eval 2 2 0 6 (by rw [eulerianLinkingCount_def]; decide) rfl]
  norm_num

private lemma eulerianLinkingProb_two_neg_two : eulerianLinkingProb 2 (-2) = 0 := by
  rw [eulerianLinkingProb_eval 2 (-2) 0 6 (by rw [eulerianLinkingCount_def]; decide) rfl]
  norm_num

private lemma eulerianLinkingProb_three_zero : eulerianLinkingProb 3 0 = 11 / 20 := by
  rw [eulerianLinkingProb_eval 3 0 66 120 (by rw [eulerianLinkingCount_def]; decide) rfl]
  norm_num

private lemma eulerianLinkingProb_three_one : eulerianLinkingProb 3 1 = 13 / 60 := by
  rw [eulerianLinkingProb_eval 3 1 26 120 (by rw [eulerianLinkingCount_def]; decide) rfl]
  norm_num

private lemma eulerianLinkingProb_three_neg_one : eulerianLinkingProb 3 (-1) = 13 / 60 := by
  rw [eulerianLinkingProb_eval 3 (-1) 26 120 (by rw [eulerianLinkingCount_def]; decide) rfl]
  norm_num

private lemma eulerianLinkingProb_three_two : eulerianLinkingProb 3 2 = 1 / 120 := by
  rw [eulerianLinkingProb_eval 3 2 1 120 (by rw [eulerianLinkingCount_def]; decide) rfl]
  norm_num

private lemma eulerianLinkingProb_three_neg_two : eulerianLinkingProb 3 (-2) = 1 / 120 := by
  rw [eulerianLinkingProb_eval 3 (-2) 1 120 (by rw [eulerianLinkingCount_def]; decide) rfl]
  norm_num

/-- For $i = 1$ interior edge, the conditional probability of the trivial link is `1`. -/
theorem k6CondProbTrivial_one : k6CondProbTrivial 1 = 1 :=
  eulerianLinkingProb_one_zero

/-- For $i = 1$ interior edge, the conditional probability of the Hopf link is `0`. -/
theorem k6CondProbHopf_one : k6CondProbHopf 1 = 0 := by
  rw [k6CondProbHopf, eulerianLinkingProb_one_neg_one, eulerianLinkingProb_one_one, add_zero]

/-- For $i = 1$ interior edge, the conditional probability of Solomon's link is `0`. -/
theorem k6CondProbSolomon_one : k6CondProbSolomon 1 = 0 := by
  rw [k6CondProbSolomon, eulerianLinkingProb_one_neg_two, eulerianLinkingProb_one_two, add_zero]

/-- For $i = 2$ interior edges, the conditional probability of the trivial link is `2 / 3`. -/
theorem k6CondProbTrivial_two : k6CondProbTrivial 2 = 2 / 3 :=
  eulerianLinkingProb_two_zero

/-- For $i = 2$ interior edges, the conditional probability of the Hopf link is `1 / 3`. -/
theorem k6CondProbHopf_two : k6CondProbHopf 2 = 1 / 3 := by
  rw [k6CondProbHopf, eulerianLinkingProb_two_neg_one, eulerianLinkingProb_two_one]
  norm_num

/-- For $i = 2$ interior edges, the conditional probability of Solomon's link is `0`. -/
theorem k6CondProbSolomon_two : k6CondProbSolomon 2 = 0 := by
  rw [k6CondProbSolomon, eulerianLinkingProb_two_neg_two, eulerianLinkingProb_two_two, add_zero]

/-- For $i = 3$ interior edges, the conditional probability of the trivial link is `11 / 20`. -/
theorem k6CondProbTrivial_three : k6CondProbTrivial 3 = 11 / 20 :=
  eulerianLinkingProb_three_zero

/-- For $i = 3$ interior edges, the conditional probability of the Hopf link is `13 / 30`. -/
theorem k6CondProbHopf_three : k6CondProbHopf 3 = 13 / 30 := by
  rw [k6CondProbHopf, eulerianLinkingProb_three_neg_one, eulerianLinkingProb_three_one]
  norm_num

/-- For $i = 3$ interior edges, the conditional probability of Solomon's link is `1 / 60`. -/
theorem k6CondProbSolomon_three : k6CondProbSolomon 3 = 1 / 60 := by
  rw [k6CondProbSolomon, eulerianLinkingProb_three_neg_two, eulerianLinkingProb_three_two]
  norm_num

/-- Number $\binom{3}{3 - i} \binom{2}{3 - i}$ of unordered pairs of disjoint $3$-cycles in $K_6$
having $i$ interior edges each (`3`, `6`, and `1` for $i = 1, 2, 3$, summing to `10`). -/
def k6InteriorPairCount (i : ℕ) : ℕ :=
  Nat.choose 3 (3 - i) * Nat.choose 2 (3 - i)

/-- The counts of disjoint $3$-cycle pairs in $K_6$ for $i = 1, 2, 3$ interior edges are `3`,
`6`, and `1`, summing to `10`. -/
theorem k6InteriorPairCount_values :
    k6InteriorPairCount 1 = 3 ∧ k6InteriorPairCount 2 = 6 ∧ k6InteriorPairCount 3 = 1 ∧
      (∑ i ∈ Finset.Icc 1 3, k6InteriorPairCount i) = 10 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  decide

/-- Overall probability that a uniformly chosen pair of disjoint $3$-cycles in a random book
embedding of $K_6$ forms the trivial link. -/
def k6ProbTrivial : ℚ :=
  (∑ i ∈ Finset.Icc 1 3, (k6InteriorPairCount i : ℚ) * k6CondProbTrivial i) /
    (Nat.choose 5 2 : ℚ)

/-- Overall probability that a uniformly chosen pair of disjoint $3$-cycles in a random book
embedding of $K_6$ forms the Hopf link. -/
def k6ProbHopf : ℚ :=
  (∑ i ∈ Finset.Icc 1 3, (k6InteriorPairCount i : ℚ) * k6CondProbHopf i) /
    (Nat.choose 5 2 : ℚ)

/-- Overall probability that a uniformly chosen pair of disjoint $3$-cycles in a random book
embedding of $K_6$ forms Solomon's link. -/
def k6ProbSolomon : ℚ :=
  (∑ i ∈ Finset.Icc 1 3, (k6InteriorPairCount i : ℚ) * k6CondProbSolomon i) /
    (Nat.choose 5 2 : ℚ)

private lemma sum_Icc_one_three_rat (f : ℕ → ℚ) :
    (∑ i ∈ Finset.Icc 1 3, f i) = f 1 + f 2 + f 3 := by
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, add_assoc]

private lemma choose_five_two_eq : Nat.choose 5 2 = 10 := by decide

/-- The overall probability of the trivial link in a random book embedding of $K_6$ is
`151 / 200`. -/
theorem k6ProbTrivial_eq : k6ProbTrivial = 151 / 200 := by
  rw [k6ProbTrivial, sum_Icc_one_three_rat, choose_five_two_eq]
  simp only [k6InteriorPairCount, k6CondProbTrivial_one, k6CondProbTrivial_two,
    k6CondProbTrivial_three]
  norm_num

/-- The overall probability of the Hopf link in a random book embedding of $K_6$ is `73 / 300`. -/
theorem k6ProbHopf_eq : k6ProbHopf = 73 / 300 := by
  rw [k6ProbHopf, sum_Icc_one_three_rat, choose_five_two_eq]
  simp only [k6InteriorPairCount, k6CondProbHopf_one, k6CondProbHopf_two,
    k6CondProbHopf_three]
  norm_num

/-- The overall probability of Solomon's link in a random book embedding of $K_6$ is
`1 / 600`. -/
theorem k6ProbSolomon_eq : k6ProbSolomon = 1 / 600 := by
  rw [k6ProbSolomon, sum_Icc_one_three_rat, choose_five_two_eq]
  simp only [k6InteriorPairCount, k6CondProbSolomon_one, k6CondProbSolomon_two,
    k6CondProbSolomon_three]
  norm_num

/-- The probabilities of trivial, Hopf, and Solomon links in $K_6$ sum to `1`. -/
theorem k6Prob_sum_eq_one : k6ProbTrivial + k6ProbHopf + k6ProbSolomon = 1 := by
  rw [k6ProbTrivial_eq, k6ProbHopf_eq, k6ProbSolomon_eq]
  norm_num

/-- Expected number of trivial links among the `10` disjoint $3$-cycle pairs in a random book
embedding of $K_6$ is `151 / 20`. -/
theorem expected_k6_trivial : 10 * k6ProbTrivial = 151 / 20 := by
  rw [k6ProbTrivial_eq]
  norm_num

/-- Expected number of Hopf links among the `10` disjoint $3$-cycle pairs in a random book
embedding of $K_6$ is `73 / 30`. -/
theorem expected_k6_hopf : 10 * k6ProbHopf = 73 / 30 := by
  rw [k6ProbHopf_eq]
  norm_num

/-- Expected number of Solomon's links among the `10` disjoint $3$-cycle pairs in a random book
embedding of $K_6$ is `1 / 60`. -/
theorem expected_k6_solomon : 10 * k6ProbSolomon = 1 / 60 := by
  rw [k6ProbSolomon_eq]
  norm_num

/-- Expected total number of non-trivial links (Hopf or Solomon) among the `10` disjoint
$3$-cycle pairs in a random book embedding of $K_6$ is `49 / 20`. -/
theorem expected_k6_nontrivial : 10 * (k6ProbHopf + k6ProbSolomon) = 49 / 20 := by
  rw [k6ProbHopf_eq, k6ProbSolomon_eq]
  norm_num

/-- Mean squared linking number of two disjoint $3$-cycles in a random book embedding of $K_6$
equals `1 / 4`. -/
theorem totalMeanSquaredLinking_three : totalMeanSquaredLinking 3 = 1 / 4 := by
  rw [totalMeanSquaredLinking_eq (by omega : 3 ≤ 3), choose_five_two_eq]
  norm_num

end K6Classification

/-! ### Direct book-embedding classification and empirical probabilities on $K_6$ -/

section K6EmpiricalDistribution

attribute [local instance] instFintypeInteriorEdge

/-- Any two vertex-disjoint `3`-cycles in $K_6$ have linking number in `{-2, -1, 0, 1, 2}` under
every book embedding (`rev4.tex` lines 1033–1038). -/
theorem k6_linkingNumber_mem_Icc {P Q : OrientedCycle 6 3}
    (hdisj : DisjointCycles P Q) (σ : Equiv.Perm (InteriorEdge 6)) :
    linkingNumber σ P Q ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
  have hP : P.IsMonotonic := P.isMonotonic_of_three
  have hQ : Q.IsMonotonic := Q.isMonotonic_of_three
  obtain ⟨_, hi1, hi3⟩ := orientedCycle_interiorEdgeCount_eq (m := 3) (n := 3) hdisj hP hQ
  have hi_cases : P.interiorEdgeCount = 1 ∨ 2 ≤ P.interiorEdgeCount := by omega
  rcases hi_cases with h1 | hge2
  · have hl0 : linkingNumber σ P Q = 0 :=
      linkingNumber_eq_zero_of_interiorEdgeCount_one (m := 3) (n := 3) hdisj hP hQ h1 σ
    rw [hl0]
    decide
  · set l := linkingNumber σ P Q
    have hcard_pos : 1 ≤ ((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
        fun τ ↦ linkingNumber τ P Q = l).card :=
      Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, rfl⟩⟩
    have hcnt := card_perm_linkingNumber_eq_of_isMonotonic (m := 3) (n := 3) hdisj hP hQ hge2 l
    have hprod_pos : 0 < Fintype.card (Equiv.Perm (InteriorEdge 6)) *
        eulerianLinkingCount P.interiorEdgeCount l := by
      rw [← hcnt]
      exact Nat.mul_pos hcard_pos (Nat.factorial_pos _)
    have heul_pos : 0 < eulerianLinkingCount P.interiorEdgeCount l :=
      Nat.pos_of_mul_pos_left hprod_pos
    rw [eulerianLinkingCount_def] at heul_pos
    split_ifs at heul_pos with h1l
    · have hlt : ((P.interiorEdgeCount : ℤ) + l - 1).toNat < 2 * P.interiorEdgeCount - 1 := by
        by_contra hge
        rw [Nat.eulerianNumber_eq_zero_of_le (by omega) (by omega)] at heul_pos
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · omega

/-- For any disjoint `3`-cycles `P, Q` in $K_6$ and any book embedding `σ`, `classifyLinkingNumber`
yields `.trivialLink` if and only if `linkingNumber σ P Q = 0`. -/
theorem classifyLinkingNumber_eq_trivial_iff {P Q : OrientedCycle 6 3}
    (hdisj : DisjointCycles P Q) (σ : Equiv.Perm (InteriorEdge 6)) :
    classifyLinkingNumber (linkingNumber σ P Q) = .trivialLink ↔ linkingNumber σ P Q = 0 := by
  have hmem := k6_linkingNumber_mem_Icc hdisj σ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h <;> simp [h]

/-- For any disjoint `3`-cycles `P, Q` in $K_6$ and any book embedding `σ`, `classifyLinkingNumber`
yields `.hopfLink` if and only if `linkingNumber σ P Q = 1 ∨ linkingNumber σ P Q = -1`. -/
theorem classifyLinkingNumber_eq_hopf_iff {P Q : OrientedCycle 6 3}
    (hdisj : DisjointCycles P Q) (σ : Equiv.Perm (InteriorEdge 6)) :
    classifyLinkingNumber (linkingNumber σ P Q) = .hopfLink ↔
      linkingNumber σ P Q = 1 ∨ linkingNumber σ P Q = -1 := by
  have hmem := k6_linkingNumber_mem_Icc hdisj σ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h <;> simp [h]

/-- For any disjoint `3`-cycles `P, Q` in $K_6$ and any book embedding `σ`, `classifyLinkingNumber`
yields `.solomonLink` if and only if `linkingNumber σ P Q = 2 ∨ linkingNumber σ P Q = -2`. -/
theorem classifyLinkingNumber_eq_solomon_iff {P Q : OrientedCycle 6 3}
    (hdisj : DisjointCycles P Q) (σ : Equiv.Perm (InteriorEdge 6)) :
    classifyLinkingNumber (linkingNumber σ P Q) = .solomonLink ↔
      linkingNumber σ P Q = 2 ∨ linkingNumber σ P Q = -2 := by
  have hmem := k6_linkingNumber_mem_Icc hdisj σ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h <;> simp [h]

private lemma card_filter_linkingNumber_eq_of_one {P Q : OrientedCycle 6 3}
    (hdisj : DisjointCycles P Q) (h1 : P.interiorEdgeCount = 1) (l : ℤ) :
    (((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
        fun σ ↦ linkingNumber σ P Q = l).card : ℚ) /
      (Fintype.card (Equiv.Perm (InteriorEdge 6)) : ℚ) =
    eulerianLinkingProb 1 l := by
  have hP := P.isMonotonic_of_three
  have hQ := Q.isMonotonic_of_three
  have hperm : (Fintype.card (Equiv.Perm (InteriorEdge 6)) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hl0 : l = 0
  · subst hl0
    have hall : ((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
        fun σ ↦ linkingNumber σ P Q = 0) = Finset.univ := by
      ext σ
      simp [linkingNumber_eq_zero_of_interiorEdgeCount_one (m := 3) (n := 3) hdisj hP hQ h1 σ]
    rw [hall, Finset.card_univ, div_self hperm, eulerianLinkingProb_one_zero]
  · have hemp : ((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
        fun σ ↦ linkingNumber σ P Q = l) = ∅ := by
      ext σ
      simp [linkingNumber_eq_zero_of_interiorEdgeCount_one (m := 3) (n := 3) hdisj hP hQ h1 σ,
        Ne.symm hl0]
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div, eulerianLinkingProb_def,
      eulerianLinkingCount_def]
    split_ifs with h1l
    · simp only [Nat.cast_one]
      rw [Nat.eulerianNumber_eq_zero_of_le (by omega) (by omega), Nat.cast_zero, zero_div]
    · simp

private lemma prob_linkingNumber_eq_k6 {P Q : OrientedCycle 6 3}
    (hdisj : DisjointCycles P Q) {i : ℕ} (hi : P.interiorEdgeCount = i) (l : ℤ) :
    (((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
        fun σ ↦ linkingNumber σ P Q = l).card : ℚ) /
      (Fintype.card (Equiv.Perm (InteriorEdge 6)) : ℚ) =
    eulerianLinkingProb i l := by
  have hP := P.isMonotonic_of_three
  have hQ := Q.isMonotonic_of_three
  obtain ⟨_, hi1, _⟩ := orientedCycle_interiorEdgeCount_eq (m := 3) (n := 3) hdisj hP hQ
  by_cases h1 : P.interiorEdgeCount = 1
  · have hi_eq : i = 1 := hi.symm.trans h1
    subst hi_eq
    exact card_filter_linkingNumber_eq_of_one hdisj h1 l
  · rw [← hi]
    exact prob_linkingNumber_eq_of_isMonotonic (m := 3) (n := 3) hdisj hP hQ (by omega) l

/-- For any disjoint `3`-cycles `P, Q` in $K_6$ with `P.interiorEdgeCount = i`, the proportion of
random book embeddings forming the trivial link equals `k6CondProbTrivial i`
(`rev4.tex` lines 1104–1117). -/
theorem k6CondProbTrivial_eq_of_disjointCycles {P Q : OrientedCycle 6 3}
    (hdisj : DisjointCycles P Q) {i : ℕ} (hi : P.interiorEdgeCount = i) :
    (((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
        fun σ ↦ classifyLinkingNumber (linkingNumber σ P Q) = .trivialLink).card : ℚ) /
      (Fintype.card (Equiv.Perm (InteriorEdge 6)) : ℚ) =
    k6CondProbTrivial i := by
  have hfilt : ((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
      fun σ ↦ classifyLinkingNumber (linkingNumber σ P Q) = .trivialLink) =
      ((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
        fun σ ↦ linkingNumber σ P Q = 0) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      classifyLinkingNumber_eq_trivial_iff hdisj σ]
  rw [hfilt, k6CondProbTrivial]
  exact prob_linkingNumber_eq_k6 hdisj hi 0

/-- For any disjoint `3`-cycles `P, Q` in $K_6$ with `P.interiorEdgeCount = i`, the proportion of
random book embeddings forming the Hopf link equals `k6CondProbHopf i`
(`rev4.tex` lines 1104–1117). -/
theorem k6CondProbHopf_eq_of_disjointCycles {P Q : OrientedCycle 6 3}
    (hdisj : DisjointCycles P Q) {i : ℕ} (hi : P.interiorEdgeCount = i) :
    (((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
        fun σ ↦ classifyLinkingNumber (linkingNumber σ P Q) = .hopfLink).card : ℚ) /
      (Fintype.card (Equiv.Perm (InteriorEdge 6)) : ℚ) =
    k6CondProbHopf i := by
  classical
  have hunion : ((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
      fun σ ↦ classifyLinkingNumber (linkingNumber σ P Q) = .hopfLink) =
      ((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
        fun σ ↦ linkingNumber σ P Q = -1) ∪
      ((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
        fun σ ↦ linkingNumber σ P Q = 1) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      classifyLinkingNumber_eq_hopf_iff hdisj σ]
    tauto
  have hdisj_f : Disjoint
      ((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
        fun σ ↦ linkingNumber σ P Q = -1)
      ((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
        fun σ ↦ linkingNumber σ P Q = 1) := by
    rw [Finset.disjoint_filter]
    intro σ _ h1 h2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj_f, Nat.cast_add, add_div, k6CondProbHopf,
    prob_linkingNumber_eq_k6 hdisj hi (-1), prob_linkingNumber_eq_k6 hdisj hi 1]

/-- For any disjoint `3`-cycles `P, Q` in $K_6$ with `P.interiorEdgeCount = i`, the proportion of
random book embeddings forming Solomon's link equals `k6CondProbSolomon i`
(`rev4.tex` lines 1104–1117). -/
theorem k6CondProbSolomon_eq_of_disjointCycles {P Q : OrientedCycle 6 3}
    (hdisj : DisjointCycles P Q) {i : ℕ} (hi : P.interiorEdgeCount = i) :
    (((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
        fun σ ↦ classifyLinkingNumber (linkingNumber σ P Q) = .solomonLink).card : ℚ) /
      (Fintype.card (Equiv.Perm (InteriorEdge 6)) : ℚ) =
    k6CondProbSolomon i := by
  classical
  have hunion : ((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
      fun σ ↦ classifyLinkingNumber (linkingNumber σ P Q) = .solomonLink) =
      ((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
        fun σ ↦ linkingNumber σ P Q = -2) ∪
      ((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
        fun σ ↦ linkingNumber σ P Q = 2) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      classifyLinkingNumber_eq_solomon_iff hdisj σ]
    tauto
  have hdisj_f : Disjoint
      ((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
        fun σ ↦ linkingNumber σ P Q = -2)
      ((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
        fun σ ↦ linkingNumber σ P Q = 2) := by
    rw [Finset.disjoint_filter]
    intro σ _ h1 h2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj_f, Nat.cast_add, add_div, k6CondProbSolomon,
    prob_linkingNumber_eq_k6 hdisj hi (-2), prob_linkingNumber_eq_k6 hdisj hi 2]

/-- Direct book-embedding trivial-link proportion for the canonical $i = 1$ pair `(P₁, Q₁)`
equals `1`. -/
theorem k6CondProbTrivial_k6CycleP1_k6CycleQ1 :
    (((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
        fun σ ↦ classifyLinkingNumber (linkingNumber σ k6CycleP1 k6CycleQ1) =
          .trivialLink).card : ℚ) /
      (Fintype.card (Equiv.Perm (InteriorEdge 6)) : ℚ) = 1 :=
  (k6CondProbTrivial_eq_of_disjointCycles disjointCycles_k6CycleP1_k6CycleQ1
    interiorEdgeCount_k6CycleP1).trans k6CondProbTrivial_one

/-- Direct book-embedding Hopf-link proportion for the canonical $i = 1$ pair `(P₁, Q₁)`
equals `0`. -/
theorem k6CondProbHopf_k6CycleP1_k6CycleQ1 :
    (((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
        fun σ ↦ classifyLinkingNumber (linkingNumber σ k6CycleP1 k6CycleQ1) =
          .hopfLink).card : ℚ) /
      (Fintype.card (Equiv.Perm (InteriorEdge 6)) : ℚ) = 0 :=
  (k6CondProbHopf_eq_of_disjointCycles disjointCycles_k6CycleP1_k6CycleQ1
    interiorEdgeCount_k6CycleP1).trans k6CondProbHopf_one

/-- Direct book-embedding Solomon-link proportion for the canonical $i = 1$ pair `(P₁, Q₁)`
equals `0`. -/
theorem k6CondProbSolomon_k6CycleP1_k6CycleQ1 :
    (((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
        fun σ ↦ classifyLinkingNumber (linkingNumber σ k6CycleP1 k6CycleQ1) =
          .solomonLink).card : ℚ) /
      (Fintype.card (Equiv.Perm (InteriorEdge 6)) : ℚ) = 0 :=
  (k6CondProbSolomon_eq_of_disjointCycles disjointCycles_k6CycleP1_k6CycleQ1
    interiorEdgeCount_k6CycleP1).trans k6CondProbSolomon_one

/-- Direct book-embedding trivial-link proportion for the canonical $i = 2$ pair `(P₂, Q₂)`
equals `2 / 3`. -/
theorem k6CondProbTrivial_k6CycleP2_k6CycleQ2 :
    (((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
        fun σ ↦ classifyLinkingNumber (linkingNumber σ k6CycleP2 k6CycleQ2) =
          .trivialLink).card : ℚ) /
      (Fintype.card (Equiv.Perm (InteriorEdge 6)) : ℚ) = 2 / 3 :=
  (k6CondProbTrivial_eq_of_disjointCycles disjointCycles_k6CycleP2_k6CycleQ2
    interiorEdgeCount_k6CycleP2).trans k6CondProbTrivial_two

/-- Direct book-embedding Hopf-link proportion for the canonical $i = 2$ pair `(P₂, Q₂)`
equals `1 / 3`. -/
theorem k6CondProbHopf_k6CycleP2_k6CycleQ2 :
    (((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
        fun σ ↦ classifyLinkingNumber (linkingNumber σ k6CycleP2 k6CycleQ2) =
          .hopfLink).card : ℚ) /
      (Fintype.card (Equiv.Perm (InteriorEdge 6)) : ℚ) = 1 / 3 :=
  (k6CondProbHopf_eq_of_disjointCycles disjointCycles_k6CycleP2_k6CycleQ2
    interiorEdgeCount_k6CycleP2).trans k6CondProbHopf_two

/-- Direct book-embedding Solomon-link proportion for the canonical $i = 2$ pair `(P₂, Q₂)`
equals `0`. -/
theorem k6CondProbSolomon_k6CycleP2_k6CycleQ2 :
    (((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
        fun σ ↦ classifyLinkingNumber (linkingNumber σ k6CycleP2 k6CycleQ2) =
          .solomonLink).card : ℚ) /
      (Fintype.card (Equiv.Perm (InteriorEdge 6)) : ℚ) = 0 :=
  (k6CondProbSolomon_eq_of_disjointCycles disjointCycles_k6CycleP2_k6CycleQ2
    interiorEdgeCount_k6CycleP2).trans k6CondProbSolomon_two

/-- Direct book-embedding trivial-link proportion for the canonical $i = 3$ pair `(P₃, Q₃)`
equals `11 / 20`. -/
theorem k6CondProbTrivial_k6CycleP3_k6CycleQ3 :
    (((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
        fun σ ↦ classifyLinkingNumber (linkingNumber σ k6CycleP3 k6CycleQ3) =
          .trivialLink).card : ℚ) /
      (Fintype.card (Equiv.Perm (InteriorEdge 6)) : ℚ) = 11 / 20 :=
  (k6CondProbTrivial_eq_of_disjointCycles disjointCycles_k6CycleP3_k6CycleQ3
    interiorEdgeCount_k6CycleP3).trans k6CondProbTrivial_three

/-- Direct book-embedding Hopf-link proportion for the canonical $i = 3$ pair `(P₃, Q₃)`
equals `13 / 30`. -/
theorem k6CondProbHopf_k6CycleP3_k6CycleQ3 :
    (((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
        fun σ ↦ classifyLinkingNumber (linkingNumber σ k6CycleP3 k6CycleQ3) =
          .hopfLink).card : ℚ) /
      (Fintype.card (Equiv.Perm (InteriorEdge 6)) : ℚ) = 13 / 30 :=
  (k6CondProbHopf_eq_of_disjointCycles disjointCycles_k6CycleP3_k6CycleQ3
    interiorEdgeCount_k6CycleP3).trans k6CondProbHopf_three

/-- Direct book-embedding Solomon-link proportion for the canonical $i = 3$ pair `(P₃, Q₃)`
equals `1 / 60`. -/
theorem k6CondProbSolomon_k6CycleP3_k6CycleQ3 :
    (((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
        fun σ ↦ classifyLinkingNumber (linkingNumber σ k6CycleP3 k6CycleQ3) =
          .solomonLink).card : ℚ) /
      (Fintype.card (Equiv.Perm (InteriorEdge 6)) : ℚ) = 1 / 60 :=
  (k6CondProbSolomon_eq_of_disjointCycles disjointCycles_k6CycleP3_k6CycleQ3
    interiorEdgeCount_k6CycleP3).trans k6CondProbSolomon_three

/-- Unordered pairs `s(A, B)` of disjoint `3`-element vertex subsets of `Fin 6`, representing the
`10` unordered pairs of disjoint $3$-cycles in $K_6$ (`rev4.tex` lines 1033–1049, 1118–1147). -/
def K6DisjointCyclePair : Type :=
  { e : Sym2 (Finset (Fin 6)) //
    ∀ a b, e = s(a, b) → a.card = 3 ∧ b.card = 3 ∧ Disjoint a b }

/-- `Fintype` instance on `K6DisjointCyclePair`. -/
@[instance_reducible]
noncomputable instance instFintypeK6DisjointCyclePair : Fintype K6DisjointCyclePair := by
  classical
  exact Subtype.fintype _

/-- Canonical left oriented $3$-cycle associated to `p : K6DisjointCyclePair`. -/
noncomputable def k6LeftCycle (p : K6DisjointCyclePair) : OrientedCycle 6 3 :=
  strictlyIncreasingCycleOfFinset le_rfl p.1.out.1
    (p.2 p.1.out.1 p.1.out.2 p.1.out_eq.symm).1

/-- Canonical right oriented $3$-cycle associated to `p : K6DisjointCyclePair`. -/
noncomputable def k6RightCycle (p : K6DisjointCyclePair) : OrientedCycle 6 3 :=
  strictlyIncreasingCycleOfFinset le_rfl p.1.out.2
    (p.2 p.1.out.1 p.1.out.2 p.1.out_eq.symm).2.1

/-- `k6LeftCycle p` and `k6RightCycle p` are vertex-disjoint for every `p : K6DisjointCyclePair`. -/
theorem disjointCycles_k6LeftCycle_k6RightCycle (p : K6DisjointCyclePair) :
    DisjointCycles (k6LeftCycle p) (k6RightCycle p) := by
  rw [disjointCycles_iff, Set.disjoint_left]
  rintro _ ⟨r, rfl⟩ ⟨s, hs⟩
  have h1 : (k6LeftCycle p).verts r ∈ p.1.out.1 :=
    p.1.out.1.orderEmbOfFin_mem (p.2 p.1.out.1 p.1.out.2 p.1.out_eq.symm).1 r
  have h2 : (k6RightCycle p).verts s ∈ p.1.out.2 :=
    p.1.out.2.orderEmbOfFin_mem (p.2 p.1.out.1 p.1.out.2 p.1.out_eq.symm).2.1 s
  exact Finset.disjoint_left.mp (p.2 p.1.out.1 p.1.out.2 p.1.out_eq.symm).2.2 h1 (hs ▸ h2)

/-- `k6LeftCycle p` and `k6RightCycle p` have the same interior edge count, lying in `{1, 2, 3}`. -/
theorem k6LeftCycle_interiorEdgeCount_mem (p : K6DisjointCyclePair) :
    (k6LeftCycle p).interiorEdgeCount = (k6RightCycle p).interiorEdgeCount ∧
      (k6LeftCycle p).interiorEdgeCount ∈ Finset.Icc 1 3 := by
  obtain ⟨heq, hi1, hi3⟩ := orientedCycle_interiorEdgeCount_eq (m := 3) (n := 3)
    (disjointCycles_k6LeftCycle_k6RightCycle p)
    (k6LeftCycle p).isMonotonic_of_three (k6RightCycle p).isMonotonic_of_three
  exact ⟨heq, Finset.mem_Icc.mpr ⟨hi1, hi3⟩⟩

private noncomputable def k6PairFiberEquiv (i : ℕ) :
    { p : K6DisjointCyclePair // (k6LeftCycle p).interiorEdgeCount = i } ≃
      DisjointMonotonicCyclePairEq 3 i where
  toFun p := ⟨p.1.1, fun a b hab ↦ by
    obtain ⟨ha, hb, hdisj⟩ := p.1.2 a b hab
    have hL : boundaryTransitionCount 6 p.1.1.out.1 = i :=
      (strictlyIncreasingCycleOfFinset_interiorEdgeCount le_rfl _ _).symm.trans p.2
    have hR : boundaryTransitionCount 6 p.1.1.out.2 = i :=
      (strictlyIncreasingCycleOfFinset_interiorEdgeCount le_rfl _ _).symm.trans
        ((k6LeftCycle_interiorEdgeCount_mem p.1).1.symm.trans p.2)
    have hout : s(p.1.1.out.1, p.1.1.out.2) = s(a, b) := p.1.1.out_eq.trans hab
    rw [Sym2.eq_iff] at hout
    rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨ha, hb, hdisj, h1 ▸ hL, h2 ▸ hR⟩
    · exact ⟨ha, hb, hdisj, h2 ▸ hR, h1 ▸ hL⟩⟩
  invFun q := ⟨⟨q.1, fun a b hab ↦ ⟨(q.2 a b hab).1, (q.2 a b hab).2.1, (q.2 a b hab).2.2.1⟩⟩, by
    dsimp only [k6LeftCycle]
    rw [strictlyIncreasingCycleOfFinset_interiorEdgeCount]
    exact (q.2 q.1.out.1 q.1.out.2 q.1.out_eq.symm).2.2.2.1⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- The number of pairs `p : K6DisjointCyclePair` with `(k6LeftCycle p).interiorEdgeCount = i`
equals `k6InteriorPairCount i` (`3`, `6`, and `1` for `i = 1, 2, 3`). -/
theorem card_k6DisjointCyclePair_interiorEdgeCount {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    ((Finset.univ : Finset K6DisjointCyclePair).filter
      fun p ↦ (k6LeftCycle p).interiorEdgeCount = i).card = k6InteriorPairCount i := by
  rw [← Fintype.card_subtype, Fintype.card_congr (k6PairFiberEquiv i),
    card_disjointMonotonicCyclePairEq le_rfl hi1 hi3, k6InteriorPairCount]

/-- There are `10` unordered pairs of disjoint $3$-cycles in $K_6$ (`rev4.tex` line 1139). -/
theorem card_k6DisjointCyclePair : Fintype.card K6DisjointCyclePair = 10 := by
  have hmaps : ∀ p ∈ (Finset.univ : Finset K6DisjointCyclePair),
      (k6LeftCycle p).interiorEdgeCount ∈ Finset.Icc 1 3 :=
    fun p _ ↦ (k6LeftCycle_interiorEdgeCount_mem p).2
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
  have hcongr : (∑ i ∈ Finset.Icc 1 3,
      ((Finset.univ : Finset K6DisjointCyclePair).filter
        fun p ↦ (k6LeftCycle p).interiorEdgeCount = i).card) =
      ∑ i ∈ Finset.Icc 1 3, k6InteriorPairCount i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    exact card_k6DisjointCyclePair_interiorEdgeCount hi.1 hi.2
  rw [hcongr]
  exact k6InteriorPairCount_values.2.2.2

private lemma k6EmpiricalProb_eq_sum (t : K6LinkType) (condProb : ℕ → ℚ)
    (hcond : ∀ (P Q : OrientedCycle 6 3), DisjointCycles P Q → ∀ i : ℕ, P.interiorEdgeCount = i →
      (((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
          fun σ ↦ classifyLinkingNumber (linkingNumber σ P Q) = t).card : ℚ) /
        (Fintype.card (Equiv.Perm (InteriorEdge 6)) : ℚ) = condProb i) :
    (((Finset.univ : Finset (K6DisjointCyclePair × Equiv.Perm (InteriorEdge 6))).filter
        fun x ↦ classifyLinkingNumber
          (linkingNumber x.2 (k6LeftCycle x.1) (k6RightCycle x.1)) = t).card : ℚ) /
      (Fintype.card (K6DisjointCyclePair × Equiv.Perm (InteriorEdge 6)) : ℚ) =
    (∑ i ∈ Finset.Icc 1 3, (k6InteriorPairCount i : ℚ) * condProb i) /
      (Nat.choose 5 2 : ℚ) := by
  have hcard_prod :
      (((Finset.univ : Finset (K6DisjointCyclePair × Equiv.Perm (InteriorEdge 6))).filter
          fun x ↦ classifyLinkingNumber
            (linkingNumber x.2 (k6LeftCycle x.1) (k6RightCycle x.1)) = t).card : ℚ) =
      ∑ p : K6DisjointCyclePair,
        (((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
            fun σ ↦ classifyLinkingNumber
              (linkingNumber σ (k6LeftCycle p) (k6RightCycle p)) = t).card : ℚ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.card_filter]
    push_cast
    rfl
  have hden : (Fintype.card (K6DisjointCyclePair × Equiv.Perm (InteriorEdge 6)) : ℚ) =
      (Nat.choose 5 2 : ℚ) * (Fintype.card (Equiv.Perm (InteriorEdge 6)) : ℚ) := by
    rw [Fintype.card_prod, card_k6DisjointCyclePair, choose_five_two_eq]
    push_cast
    rfl
  rw [hcard_prod, hden, div_mul_eq_div_div_swap]
  congr 1
  rw [div_eq_mul_inv, Finset.sum_mul]
  have hterm : ∀ p : K6DisjointCyclePair,
      (((Finset.univ : Finset (Equiv.Perm (InteriorEdge 6))).filter
          fun σ ↦ classifyLinkingNumber
            (linkingNumber σ (k6LeftCycle p) (k6RightCycle p)) = t).card : ℚ) *
        (Fintype.card (Equiv.Perm (InteriorEdge 6)) : ℚ)⁻¹ =
      condProb (k6LeftCycle p).interiorEdgeCount := fun p ↦ by
    rw [← div_eq_mul_inv]
    exact hcond (k6LeftCycle p) (k6RightCycle p) (disjointCycles_k6LeftCycle_k6RightCycle p)
      (k6LeftCycle p).interiorEdgeCount rfl
  simp_rw [hterm]
  have hmaps : ∀ p ∈ (Finset.univ : Finset K6DisjointCyclePair),
      (k6LeftCycle p).interiorEdgeCount ∈ Finset.Icc 1 3 :=
    fun p _ ↦ (k6LeftCycle_interiorEdgeCount_mem p).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hconst : (∑ p ∈ (Finset.univ : Finset K6DisjointCyclePair).filter
        fun p ↦ (k6LeftCycle p).interiorEdgeCount = i,
      condProb (k6LeftCycle p).interiorEdgeCount) =
      ∑ _p ∈ (Finset.univ : Finset K6DisjointCyclePair).filter
        fun p ↦ (k6LeftCycle p).interiorEdgeCount = i, condProb i :=
    Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul,
    card_k6DisjointCyclePair_interiorEdgeCount hi.1 hi.2]

/-- Direct empirical proportion of pairs
`(p, σ) : K6DisjointCyclePair × Equiv.Perm (InteriorEdge 6)` forming the trivial link equals
`k6ProbTrivial = 151 / 200` (`rev4.tex` lines 1120–1125). -/
theorem k6EmpiricalProbTrivial_eq :
    (((Finset.univ : Finset (K6DisjointCyclePair × Equiv.Perm (InteriorEdge 6))).filter
        fun x ↦ classifyLinkingNumber
          (linkingNumber x.2 (k6LeftCycle x.1) (k6RightCycle x.1)) = .trivialLink).card : ℚ) /
      (Fintype.card (K6DisjointCyclePair × Equiv.Perm (InteriorEdge 6)) : ℚ) =
    151 / 200 := by
  rw [k6EmpiricalProb_eq_sum .trivialLink k6CondProbTrivial
    (fun _ _ hdisj _ hi ↦ k6CondProbTrivial_eq_of_disjointCycles hdisj hi)]
  exact k6ProbTrivial_eq

/-- Direct empirical proportion of pairs
`(p, σ) : K6DisjointCyclePair × Equiv.Perm (InteriorEdge 6)` forming the Hopf link equals
`k6ProbHopf = 73 / 300` (`rev4.tex` lines 1126–1131). -/
theorem k6EmpiricalProbHopf_eq :
    (((Finset.univ : Finset (K6DisjointCyclePair × Equiv.Perm (InteriorEdge 6))).filter
        fun x ↦ classifyLinkingNumber
          (linkingNumber x.2 (k6LeftCycle x.1) (k6RightCycle x.1)) = .hopfLink).card : ℚ) /
      (Fintype.card (K6DisjointCyclePair × Equiv.Perm (InteriorEdge 6)) : ℚ) =
    73 / 300 := by
  rw [k6EmpiricalProb_eq_sum .hopfLink k6CondProbHopf
    (fun _ _ hdisj _ hi ↦ k6CondProbHopf_eq_of_disjointCycles hdisj hi)]
  exact k6ProbHopf_eq

/-- Direct empirical proportion of pairs
`(p, σ) : K6DisjointCyclePair × Equiv.Perm (InteriorEdge 6)` forming Solomon's link equals
`k6ProbSolomon = 1 / 600` (`rev4.tex` lines 1132–1137). -/
theorem k6EmpiricalProbSolomon_eq :
    (((Finset.univ : Finset (K6DisjointCyclePair × Equiv.Perm (InteriorEdge 6))).filter
        fun x ↦ classifyLinkingNumber
          (linkingNumber x.2 (k6LeftCycle x.1) (k6RightCycle x.1)) = .solomonLink).card : ℚ) /
      (Fintype.card (K6DisjointCyclePair × Equiv.Perm (InteriorEdge 6)) : ℚ) =
    1 / 600 := by
  rw [k6EmpiricalProb_eq_sum .solomonLink k6CondProbSolomon
    (fun _ _ hdisj _ hi ↦ k6CondProbSolomon_eq_of_disjointCycles hdisj hi)]
  exact k6ProbSolomon_eq

private lemma expected_k6_linkType_count_eq (t : K6LinkType) :
    (∑ σ : Equiv.Perm (InteriorEdge 6),
      (((Finset.univ : Finset K6DisjointCyclePair).filter
          fun p ↦ classifyLinkingNumber
            (linkingNumber σ (k6LeftCycle p) (k6RightCycle p)) = t).card : ℚ)) /
      (Fintype.card (Equiv.Perm (InteriorEdge 6)) : ℚ) =
    10 * ((((Finset.univ : Finset (K6DisjointCyclePair × Equiv.Perm (InteriorEdge 6))).filter
          fun x ↦ classifyLinkingNumber
            (linkingNumber x.2 (k6LeftCycle x.1) (k6RightCycle x.1)) = t).card : ℚ) /
        (Fintype.card (K6DisjointCyclePair × Equiv.Perm (InteriorEdge 6)) : ℚ)) := by
  have hsum :
      (∑ σ : Equiv.Perm (InteriorEdge 6),
        (((Finset.univ : Finset K6DisjointCyclePair).filter
            fun p ↦ classifyLinkingNumber
              (linkingNumber σ (k6LeftCycle p) (k6RightCycle p)) = t).card : ℚ)) =
      (((Finset.univ : Finset (K6DisjointCyclePair × Equiv.Perm (InteriorEdge 6))).filter
          fun x ↦ classifyLinkingNumber
            (linkingNumber x.2 (k6LeftCycle x.1) (k6RightCycle x.1)) = t).card : ℚ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [hsum, Fintype.card_prod, card_k6DisjointCyclePair]
  push_cast
  ring

/-- Expected number of trivial links per random book embedding of $K_6$ (averaged over
`σ : Equiv.Perm (InteriorEdge 6)`) equals `151 / 20` (`rev4.tex` lines 1139–1142). -/
theorem expected_k6_trivial_count :
    (∑ σ : Equiv.Perm (InteriorEdge 6),
      (((Finset.univ : Finset K6DisjointCyclePair).filter
          fun p ↦ classifyLinkingNumber
            (linkingNumber σ (k6LeftCycle p) (k6RightCycle p)) = .trivialLink).card : ℚ)) /
      (Fintype.card (Equiv.Perm (InteriorEdge 6)) : ℚ) =
    151 / 20 := by
  rw [expected_k6_linkType_count_eq .trivialLink, k6EmpiricalProbTrivial_eq]
  norm_num

/-- Expected number of Hopf links per random book embedding of $K_6$ (averaged over
`σ : Equiv.Perm (InteriorEdge 6)`) equals `73 / 30` (`rev4.tex` lines 1139–1142). -/
theorem expected_k6_hopf_count :
    (∑ σ : Equiv.Perm (InteriorEdge 6),
      (((Finset.univ : Finset K6DisjointCyclePair).filter
          fun p ↦ classifyLinkingNumber
            (linkingNumber σ (k6LeftCycle p) (k6RightCycle p)) = .hopfLink).card : ℚ)) /
      (Fintype.card (Equiv.Perm (InteriorEdge 6)) : ℚ) =
    73 / 30 := by
  rw [expected_k6_linkType_count_eq .hopfLink, k6EmpiricalProbHopf_eq]
  norm_num

/-- Expected number of Solomon's links per random book embedding of $K_6$ (averaged over
`σ : Equiv.Perm (InteriorEdge 6)`) equals `1 / 60` (`rev4.tex` lines 1139–1142). -/
theorem expected_k6_solomon_count :
    (∑ σ : Equiv.Perm (InteriorEdge 6),
      (((Finset.univ : Finset K6DisjointCyclePair).filter
          fun p ↦ classifyLinkingNumber
            (linkingNumber σ (k6LeftCycle p) (k6RightCycle p)) = .solomonLink).card : ℚ)) /
      (Fintype.card (Equiv.Perm (InteriorEdge 6)) : ℚ) =
    1 / 60 := by
  rw [expected_k6_linkType_count_eq .solomonLink, k6EmpiricalProbSolomon_eq]
  norm_num

/-- Expected number of non-trivial links per random book embedding of $K_6$ (averaged over
`σ : Equiv.Perm (InteriorEdge 6)`) equals `49 / 20` (`rev4.tex` lines 1142–1147). -/
theorem expected_k6_nontrivial_count :
    (∑ σ : Equiv.Perm (InteriorEdge 6),
      (((Finset.univ : Finset K6DisjointCyclePair).filter
          fun p ↦ classifyLinkingNumber
            (linkingNumber σ (k6LeftCycle p) (k6RightCycle p)) ≠ .trivialLink).card : ℚ)) /
      (Fintype.card (Equiv.Perm (InteriorEdge 6)) : ℚ) =
    49 / 20 := by
  classical
  have hpart : ∀ σ : Equiv.Perm (InteriorEdge 6),
      (((Finset.univ : Finset K6DisjointCyclePair).filter
          fun p ↦ classifyLinkingNumber
            (linkingNumber σ (k6LeftCycle p) (k6RightCycle p)) ≠ .trivialLink).card : ℚ) =
      (((Finset.univ : Finset K6DisjointCyclePair).filter
          fun p ↦ classifyLinkingNumber
            (linkingNumber σ (k6LeftCycle p) (k6RightCycle p)) = .hopfLink).card : ℚ) +
      (((Finset.univ : Finset K6DisjointCyclePair).filter
          fun p ↦ classifyLinkingNumber
            (linkingNumber σ (k6LeftCycle p) (k6RightCycle p)) = .solomonLink).card : ℚ) := by
    intro σ
    have hunion : ((Finset.univ : Finset K6DisjointCyclePair).filter
        fun p ↦ classifyLinkingNumber
          (linkingNumber σ (k6LeftCycle p) (k6RightCycle p)) ≠ .trivialLink) =
        ((Finset.univ : Finset K6DisjointCyclePair).filter
          fun p ↦ classifyLinkingNumber
            (linkingNumber σ (k6LeftCycle p) (k6RightCycle p)) = .hopfLink) ∪
        ((Finset.univ : Finset K6DisjointCyclePair).filter
          fun p ↦ classifyLinkingNumber
            (linkingNumber σ (k6LeftCycle p) (k6RightCycle p)) = .solomonLink) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      rcases h : classifyLinkingNumber (linkingNumber σ (k6LeftCycle p) (k6RightCycle p)) with
        _ | _ | _ <;> simp
    have hdisj : Disjoint
        ((Finset.univ : Finset K6DisjointCyclePair).filter
          fun p ↦ classifyLinkingNumber
            (linkingNumber σ (k6LeftCycle p) (k6RightCycle p)) = .hopfLink)
        ((Finset.univ : Finset K6DisjointCyclePair).filter
          fun p ↦ classifyLinkingNumber
            (linkingNumber σ (k6LeftCycle p) (k6RightCycle p)) = .solomonLink) := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      rw [h1] at h2
      cases h2
    rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  simp_rw [hpart, Finset.sum_add_distrib, add_div]
  rw [expected_k6_hopf_count, expected_k6_solomon_count]
  norm_num

end K6EmpiricalDistribution

end Papers.arxiv_2301_02082
