module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raju Nandi, "Matrices with simple symmetric
   digraphs and their group inverses", arXiv:2312.08691, https://arxiv.org/abs/2312.08691.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08691.Classification

/-!
# Concrete Examples and Errata Counterexamples for `arXiv:2312.08691`

This module instantiates the general theory on every concrete matrix and digraph example from
Raju Nandi's preprint (`arXiv:2312.08691`), together with machine-checked Lean counterexamples
for the two compiled-source discrepancies:

1. **Example 1.2 (Section 1)**: `example12D1 ∈ \mathcal{D}` (10-vertex strongly connected digraph)
   and `example12D2 ∉ \mathcal{D}` (vertex `3`, labeled `4` in the paper, is non-pendant and has
   no pendant neighbor).
2. **Example 2.12 (Section 2)**: 10×10 matrix `example212A` over `ℝ` (and `example212A_rat` over
   `ℚ`) with digraph `D₁`, verifying `deltaMatrix example212A = -96 ≠ 0`,
   `IsGroupInvertible example212A`, and `drazinInverse example212A 4 6 = 1` (the `(5, 7)` entry).
3. **Remark 2.4 (Section 2)**: `example12D1` admits multiple distinct cycle chains between
   vertices `0` and `2` (`[0, 1, 2]` and `[0, 3, 2]`), whereas alternating cycle chains remain
   unique.
4. **Example 3.1 (Section 3)**: 5×5 matrices `example31A` (strongly connected in $\mathcal{D}$
   whose group inverse `example31A_hash` does not lie in $\mathcal{D}$) and `example31B`
   (star-tree matrix with `drazinInverse example31B = example31B` and `D(B^{\#}) ∈ \mathcal{D}`).
5. **Example 3.3 (Section 3)**: 5×5 simple symmetric matrix `example33A` outside $\mathcal{D}$
   whose group inverse `example33A_hash` is not simple symmetric (`D(A^{\#})` has self-loops).
6. **Errata counterexamples**:
   - **Remark 2.2 (`K₂` edge case)**: `k2Matrix = !![0, (1 : ℝ); 1, 0]` has strongly connected
     digraph in $\mathcal{D}$ with `0` non-pendant vertices, yet its unique maximum matching has
     cardinality `1 ≠ 0` and its two pendant vertices are adjacent.
   - **Remark 2.6(i) ($s = 0$ single-pendant intersection typo)**: in the 4-vertex corona matrix
     `coronaFourMatrix` (non-pendant `{0, 1}` with unique pendant neighbors `2` and `3`), the
     single-index intersection $\bigcap_{m=1}^{0+1} \mathbb{M}(i_m) = \mathbb{M}(2)$ is nonempty.
   - **Additional non-vacuity benchmarks**: `example31B_tree_witness` (Theorem 1.3 tree
     digraph in $\mathcal{D}$ with $\Delta_B = 1$) and `disconnectedCoronaMatrix_witness`
     (disconnected 6-vertex corona `K₂ ⊔ C₄` realizing Proposition 3.5(ii) without strong
     connectivity).
-/

@[expose] public section

namespace Papers.arxiv_2312_08691

/-! ### 1. Helper Lemmas for Finite Concrete Digraphs -/

section Helpers

private lemma decide_isClassD {V : Type*} {D : Digraph V}
    (h1 : D.IsLoopless) (h2 : D.IsSymmetric)
    (h3 : ∀ i : V, IsNonPendant D i → ∃ j : V, IsPendant D j ∧ D.Adj i j) :
    IsClassD D :=
  ⟨h1, h2, h3⟩

private lemma pendant_unique_of_eq {V : Type*} {D : Digraph V} (hD : IsSimpleSymmetric D)
    {i j : V} (hij : D.Adj i j) (huniq : ∀ k : V, D.Adj i k → k = j) : IsPendant D i :=
  (hD.isPendant_iff_existsUnique_adj).mpr ⟨j, hij, huniq⟩

private lemma isNonPendant_of_two_adj {V : Type*} {D : Digraph V} (hD : IsSimpleSymmetric D)
    {i j k : V} (hij : D.Adj i j) (hik : D.Adj i k) (hjk : j ≠ k) : IsNonPendant D i := fun hi ↦
  hjk (hi.eq_of_adj hD hij hik)

private lemma isSimpleSymmetric_fin_rat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hdiag : ∀ i : Fin n, A i i = 0)
    (hsym : ∀ i j : Fin n, A i j = 0 ↔ A j i = 0) :
    IsSimpleSymmetric (matrixDigraph A) :=
  (isSimpleSymmetric_matrixDigraph_iff A).mpr ⟨hdiag, fun i j ↦ not_congr (hsym i j)⟩

private lemma pendantNeighbors_eq_of {V : Type*} [Fintype V] {D : Digraph V} {q : V}
    {S : Finset V} (h : ∀ k : V, (IsPendant D k ∧ D.Adj q k) ↔ k ∈ S) :
    pendantNeighbors D q = S := by
  ext k
  rw [mem_pendantNeighbors_iff]
  exact h k

private lemma stronglyConnected_of_zero_reach {n : ℕ} [NeZero n] {D : Digraph (Fin n)}
    (hD : IsSimpleSymmetric D) (hreach : ∀ i : Fin n, Relation.ReflTransGen D.Adj 0 i) :
    D.IsStronglyConnected := by
  intro u v
  have hu0 : Relation.ReflTransGen D.Adj u 0 := by
    have h0u := hreach u
    clear hreach
    induction h0u with
    | refl => exact .refl
    | @tail a b _ hab ih => exact (Relation.ReflTransGen.single (hD.adj_symm hab)).trans ih
  exact hu0.trans (hreach v)

end Helpers

/-! ### 2. Example 1.2, Remark 2.4, and Example 2.12 (10×10 Matrix and Digraphs $D_1, D_2$) -/

section Examples12And212

/-- A 10×10 rational matrix `A` (0-indexed: vertex `k ∈ {1..10}` corresponds to `k - 1`). -/
def example212A_rat : Matrix (Fin 10) (Fin 10) ℚ :=
  !![ 0, -2,  0,  2, 2, 1,  0, 0,  0, 0;
     -1,  0,  1,  0, 0, 0, -3, 0,  0, 0;
      0,  3,  0, -1, 0, 0,  0, 2,  2, 0;
     -1,  0,  1,  0, 0, 0,  0, 0,  0, 2;
      1,  0,  0,  0, 0, 0,  0, 0,  0, 0;
     -3,  0,  0,  0, 0, 0,  0, 0,  0, 0;
      0, -2,  0,  0, 0, 0,  0, 0,  0, 0;
      0,  0,  3,  0, 0, 0,  0, 0,  0, 0;
      0,  0, -1,  0, 0, 0,  0, 0,  0, 0;
      0,  0,  0,  2, 0, 0,  0, 0,  0, 0]

/-- Real-valued version of `example212A_rat`. -/
noncomputable def example212A : Matrix (Fin 10) (Fin 10) ℝ :=
  example212A_rat.map ((↑) : ℚ → ℝ)

private lemma example212A_eq_rat :
    matrixDigraph example212A = matrixDigraph example212A_rat := by
  ext i j
  simp only [matrixDigraph_adj, example212A, Matrix.map_apply, ne_eq, Rat.cast_eq_zero]

/-- The 10-vertex digraph `matrixDigraph example212A_rat`. -/
abbrev example12D1 : Digraph (Fin 10) := matrixDigraph example212A_rat

/-- `example12D1` is simple symmetric and strongly connected. -/
theorem isSimpleSymmetric_and_stronglyConnected_example12D1 :
    IsSimpleSymmetric example12D1 ∧ example12D1.IsStronglyConnected := by
  have hsymm : IsSimpleSymmetric example12D1 :=
    isSimpleSymmetric_fin_rat example212A_rat
      (fun i ↦ by fin_cases i <;> rfl)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
  refine ⟨hsymm, stronglyConnected_of_zero_reach hsymm fun i ↦ ?_⟩
  fin_cases i
  · exact .refl
  · exact Relation.ReflTransGen.single (by decide)
  · exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (by decide : example12D1.Adj 0 1))
      (Relation.ReflTransGen.single (by decide : example12D1.Adj 1 2))
  · exact Relation.ReflTransGen.single (by decide)
  · exact Relation.ReflTransGen.single (by decide)
  · exact Relation.ReflTransGen.single (by decide)
  · exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (by decide : example12D1.Adj 0 1))
      (Relation.ReflTransGen.single (by decide : example12D1.Adj 1 6))
  · exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.trans (Relation.ReflTransGen.single (by decide : example12D1.Adj 0 1))
        (Relation.ReflTransGen.single (by decide : example12D1.Adj 1 2)))
      (Relation.ReflTransGen.single (by decide : example12D1.Adj 2 7))
  · exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.trans (Relation.ReflTransGen.single (by decide : example12D1.Adj 0 1))
        (Relation.ReflTransGen.single (by decide : example12D1.Adj 1 2)))
      (Relation.ReflTransGen.single (by decide : example12D1.Adj 2 8))
  · exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (by decide : example12D1.Adj 0 3))
      (Relation.ReflTransGen.single (by decide : example12D1.Adj 3 9))

/-- `example12D1` belongs to class $\mathcal{D}$. -/
theorem isClassD_example12D1 : IsClassD example12D1 := by
  have hsymm := isSimpleSymmetric_and_stronglyConnected_example12D1.1
  refine decide_isClassD hsymm.1 hsymm.2 fun i hi ↦ ?_
  fin_cases i
  · refine ⟨4, pendant_unique_of_eq hsymm (by decide : example12D1.Adj 4 0) fun k hk ↦ ?_,
      by decide⟩
    fin_cases k <;> first | rfl | exact absurd hk (by decide)
  · refine ⟨6, pendant_unique_of_eq hsymm (by decide : example12D1.Adj 6 1) fun k hk ↦ ?_,
      by decide⟩
    fin_cases k <;> first | rfl | exact absurd hk (by decide)
  · refine ⟨7, pendant_unique_of_eq hsymm (by decide : example12D1.Adj 7 2) fun k hk ↦ ?_,
      by decide⟩
    fin_cases k <;> first | rfl | exact absurd hk (by decide)
  · refine ⟨9, pendant_unique_of_eq hsymm (by decide : example12D1.Adj 9 3) fun k hk ↦ ?_,
      by decide⟩
    fin_cases k <;> first | rfl | exact absurd hk (by decide)
  · exact (hi (pendant_unique_of_eq hsymm (by decide : example12D1.Adj 4 0) fun k hk ↦ by
      fin_cases k <;> first | rfl | exact absurd hk (by decide))).elim
  · exact (hi (pendant_unique_of_eq hsymm (by decide : example12D1.Adj 5 0) fun k hk ↦ by
      fin_cases k <;> first | rfl | exact absurd hk (by decide))).elim
  · exact (hi (pendant_unique_of_eq hsymm (by decide : example12D1.Adj 6 1) fun k hk ↦ by
      fin_cases k <;> first | rfl | exact absurd hk (by decide))).elim
  · exact (hi (pendant_unique_of_eq hsymm (by decide : example12D1.Adj 7 2) fun k hk ↦ by
      fin_cases k <;> first | rfl | exact absurd hk (by decide))).elim
  · exact (hi (pendant_unique_of_eq hsymm (by decide : example12D1.Adj 8 2) fun k hk ↦ by
      fin_cases k <;> first | rfl | exact absurd hk (by decide))).elim
  · exact (hi (pendant_unique_of_eq hsymm (by decide : example12D1.Adj 9 3) fun k hk ↦ by
      fin_cases k <;> first | rfl | exact absurd hk (by decide))).elim

/-- `example12D1` has two distinct cycle chains `[0, 1, 2]` and `[0, 3, 2]` between vertices `0`
and `2`, illustrating that simple symmetric digraphs in $\mathcal{D}$ need not have unique general
cycle chains (even though alternating cycle chains are unique). -/
theorem remark24_multiple_cycleChains :
    IsCycleChain example12D1 0 2 [0, 1, 2] ∧
      IsCycleChain example12D1 0 2 [0, 3, 2] ∧
      ([0, 1, 2] : List (Fin 10)) ≠ [0, 3, 2] := by
  have hsymm := isSimpleSymmetric_and_stronglyConnected_example12D1.1
  refine ⟨?_, ?_, by decide⟩
  · refine ⟨by decide, by decide, rfl, rfl, ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, hsymm.isTwoCycle_mk_iff, and_true]
    exact ⟨by decide, by decide⟩
  · refine ⟨by decide, by decide, rfl, rfl, ?_⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, hsymm.isTwoCycle_mk_iff, and_true]
    exact ⟨by decide, by decide⟩

/-- A 9-vertex simple symmetric digraph where vertex `3` (the fourth vertex) is adjacent only to
non-pendant vertices `0` and `2`, so `example12D2 ∉ \mathcal{D}`. -/
def example12D2 : Digraph (Fin 9) where
  Adj u v :=
    let s := s(u, v)
    s = s(0, 1) ∨ s = s(0, 3) ∨ s = s(0, 4) ∨ s = s(0, 5) ∨
      s = s(1, 2) ∨ s = s(1, 6) ∨ s = s(2, 3) ∨ s = s(2, 7) ∨ s = s(2, 8)

theorem example12D2_adj_iff (u v : Fin 9) :
    example12D2.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 3) ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(0, 5) ∨
        s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 6) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(2, 7) ∨
        s(u, v) = s(2, 8) := .rfl

instance : DecidableRel example12D2.Adj := fun u v ↦
  decidable_of_iff _ (example12D2_adj_iff u v).symm

/-- `example12D2` is simple symmetric. -/
theorem isSimpleSymmetric_example12D2 : IsSimpleSymmetric example12D2 := by
  refine ⟨fun u hu ↦ ?_, fun u v huv ↦ ?_⟩
  · fin_cases u <;> exact absurd hu (by decide)
  · fin_cases u <;> fin_cases v <;> simp_all [example12D2_adj_iff, Sym2.eq_swap]

/-- In `example12D2`, vertex `3` (the fourth vertex) is non-pendant and is not adjacent to any
pendant vertex, so `example12D2 ∉ \mathcal{D}`. -/
theorem not_isClassD_example12D2 : ¬ IsClassD example12D2 := by
  intro hD
  have hsymm := isSimpleSymmetric_example12D2
  have h3_np : IsNonPendant example12D2 3 :=
    isNonPendant_of_two_adj hsymm (by decide : example12D2.Adj 3 0)
      (by decide : example12D2.Adj 3 2) (by decide)
  obtain ⟨j, hj, h3j⟩ := hD.exists_pendant_adj h3_np
  fin_cases j
  · exact isNonPendant_of_two_adj hsymm (by decide : example12D2.Adj 0 1)
      (by decide : example12D2.Adj 0 4) (by decide) hj
  · exact absurd h3j (by decide)
  · exact isNonPendant_of_two_adj hsymm (by decide : example12D2.Adj 2 1)
      (by decide : example12D2.Adj 2 7) (by decide) hj
  · exact absurd h3j (by decide)
  · exact absurd h3j (by decide)
  · exact absurd h3j (by decide)
  · exact absurd h3j (by decide)
  · exact absurd h3j (by decide)
  · exact absurd h3j (by decide)

private lemma example12D1_pendant_neighbors :
    pendantNeighbors example12D1 0 = {4, 5} ∧
      pendantNeighbors example12D1 1 = {6} ∧
      pendantNeighbors example12D1 2 = {7, 8} ∧
      pendantNeighbors example12D1 3 = {9} := by
  have hsymm := isSimpleSymmetric_and_stronglyConnected_example12D1.1
  have hp4 : IsPendant example12D1 4 := pendant_unique_of_eq hsymm
    (by decide : example12D1.Adj 4 0)
    fun k hk ↦ by fin_cases k <;> first | rfl | exact absurd hk (by decide)
  have hp5 : IsPendant example12D1 5 := pendant_unique_of_eq hsymm
    (by decide : example12D1.Adj 5 0)
    fun k hk ↦ by fin_cases k <;> first | rfl | exact absurd hk (by decide)
  have hp6 : IsPendant example12D1 6 := pendant_unique_of_eq hsymm
    (by decide : example12D1.Adj 6 1)
    fun k hk ↦ by fin_cases k <;> first | rfl | exact absurd hk (by decide)
  have hp7 : IsPendant example12D1 7 := pendant_unique_of_eq hsymm
    (by decide : example12D1.Adj 7 2)
    fun k hk ↦ by fin_cases k <;> first | rfl | exact absurd hk (by decide)
  have hp8 : IsPendant example12D1 8 := pendant_unique_of_eq hsymm
    (by decide : example12D1.Adj 8 2)
    fun k hk ↦ by fin_cases k <;> first | rfl | exact absurd hk (by decide)
  have hp9 : IsPendant example12D1 9 := pendant_unique_of_eq hsymm
    (by decide : example12D1.Adj 9 3)
    fun k hk ↦ by fin_cases k <;> first | rfl | exact absurd hk (by decide)
  have h0 : ¬ IsPendant example12D1 0 :=
    isNonPendant_of_two_adj hsymm (by decide : example12D1.Adj 0 4)
      (by decide : example12D1.Adj 0 5) (by decide)
  have h1 : ¬ IsPendant example12D1 1 :=
    isNonPendant_of_two_adj hsymm (by decide : example12D1.Adj 1 0)
      (by decide : example12D1.Adj 1 6) (by decide)
  have h2 : ¬ IsPendant example12D1 2 :=
    isNonPendant_of_two_adj hsymm (by decide : example12D1.Adj 2 7)
      (by decide : example12D1.Adj 2 8) (by decide)
  have h3 : ¬ IsPendant example12D1 3 :=
    isNonPendant_of_two_adj hsymm (by decide : example12D1.Adj 3 0)
      (by decide : example12D1.Adj 3 9) (by decide)
  refine ⟨pendantNeighbors_eq_of fun k ↦ ?_, pendantNeighbors_eq_of fun k ↦ ?_,
      pendantNeighbors_eq_of fun k ↦ ?_, pendantNeighbors_eq_of fun k ↦ ?_⟩
  · fin_cases k
    · exact ⟨fun h ↦ (h0 h.1).elim, by decide⟩
    · exact ⟨fun h ↦ (h1 h.1).elim, by decide⟩
    · exact ⟨fun h ↦ (h2 h.1).elim, by decide⟩
    · exact ⟨fun h ↦ (h3 h.1).elim, by decide⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hp4, by decide⟩⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hp5, by decide⟩⟩
    · exact ⟨fun h ↦ absurd h.2 (by decide), by decide⟩
    · exact ⟨fun h ↦ absurd h.2 (by decide), by decide⟩
    · exact ⟨fun h ↦ absurd h.2 (by decide), by decide⟩
    · exact ⟨fun h ↦ absurd h.2 (by decide), by decide⟩
  · fin_cases k
    · exact ⟨fun h ↦ (h0 h.1).elim, by decide⟩
    · exact ⟨fun h ↦ (h1 h.1).elim, by decide⟩
    · exact ⟨fun h ↦ (h2 h.1).elim, by decide⟩
    · exact ⟨fun h ↦ (h3 h.1).elim, by decide⟩
    · exact ⟨fun h ↦ absurd h.2 (by decide), by decide⟩
    · exact ⟨fun h ↦ absurd h.2 (by decide), by decide⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hp6, by decide⟩⟩
    · exact ⟨fun h ↦ absurd h.2 (by decide), by decide⟩
    · exact ⟨fun h ↦ absurd h.2 (by decide), by decide⟩
    · exact ⟨fun h ↦ absurd h.2 (by decide), by decide⟩
  · fin_cases k
    · exact ⟨fun h ↦ (h0 h.1).elim, by decide⟩
    · exact ⟨fun h ↦ (h1 h.1).elim, by decide⟩
    · exact ⟨fun h ↦ (h2 h.1).elim, by decide⟩
    · exact ⟨fun h ↦ (h3 h.1).elim, by decide⟩
    · exact ⟨fun h ↦ absurd h.2 (by decide), by decide⟩
    · exact ⟨fun h ↦ absurd h.2 (by decide), by decide⟩
    · exact ⟨fun h ↦ absurd h.2 (by decide), by decide⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hp7, by decide⟩⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hp8, by decide⟩⟩
    · exact ⟨fun h ↦ absurd h.2 (by decide), by decide⟩
  · fin_cases k
    · exact ⟨fun h ↦ (h0 h.1).elim, by decide⟩
    · exact ⟨fun h ↦ (h1 h.1).elim, by decide⟩
    · exact ⟨fun h ↦ (h2 h.1).elim, by decide⟩
    · exact ⟨fun h ↦ (h3 h.1).elim, by decide⟩
    · exact ⟨fun h ↦ absurd h.2 (by decide), by decide⟩
    · exact ⟨fun h ↦ absurd h.2 (by decide), by decide⟩
    · exact ⟨fun h ↦ absurd h.2 (by decide), by decide⟩
    · exact ⟨fun h ↦ absurd h.2 (by decide), by decide⟩
    · exact ⟨fun h ↦ absurd h.2 (by decide), by decide⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hp9, by decide⟩⟩

private lemma example12D1_nonPendantFinset :
    nonPendantFinset example12D1 = {0, 1, 2, 3} := by
  have hsymm := isSimpleSymmetric_and_stronglyConnected_example12D1.1
  have hp4 : IsPendant example12D1 4 := pendant_unique_of_eq hsymm
    (by decide : example12D1.Adj 4 0)
    fun k hk ↦ by fin_cases k <;> first | rfl | exact absurd hk (by decide)
  have hp5 : IsPendant example12D1 5 := pendant_unique_of_eq hsymm
    (by decide : example12D1.Adj 5 0)
    fun k hk ↦ by fin_cases k <;> first | rfl | exact absurd hk (by decide)
  have hp6 : IsPendant example12D1 6 := pendant_unique_of_eq hsymm
    (by decide : example12D1.Adj 6 1)
    fun k hk ↦ by fin_cases k <;> first | rfl | exact absurd hk (by decide)
  have hp7 : IsPendant example12D1 7 := pendant_unique_of_eq hsymm
    (by decide : example12D1.Adj 7 2)
    fun k hk ↦ by fin_cases k <;> first | rfl | exact absurd hk (by decide)
  have hp8 : IsPendant example12D1 8 := pendant_unique_of_eq hsymm
    (by decide : example12D1.Adj 8 2)
    fun k hk ↦ by fin_cases k <;> first | rfl | exact absurd hk (by decide)
  have hp9 : IsPendant example12D1 9 := pendant_unique_of_eq hsymm
    (by decide : example12D1.Adj 9 3)
    fun k hk ↦ by fin_cases k <;> first | rfl | exact absurd hk (by decide)
  have h0 : ¬ IsPendant example12D1 0 :=
    isNonPendant_of_two_adj hsymm (by decide : example12D1.Adj 0 4)
      (by decide : example12D1.Adj 0 5) (by decide)
  have h1 : ¬ IsPendant example12D1 1 :=
    isNonPendant_of_two_adj hsymm (by decide : example12D1.Adj 1 0)
      (by decide : example12D1.Adj 1 6) (by decide)
  have h2 : ¬ IsPendant example12D1 2 :=
    isNonPendant_of_two_adj hsymm (by decide : example12D1.Adj 2 7)
      (by decide : example12D1.Adj 2 8) (by decide)
  have h3 : ¬ IsPendant example12D1 3 :=
    isNonPendant_of_two_adj hsymm (by decide : example12D1.Adj 3 0)
      (by decide : example12D1.Adj 3 9) (by decide)
  ext k
  fin_cases k
  · simp [mem_nonPendantFinset_iff, h0]
  · simp [mem_nonPendantFinset_iff, h1]
  · simp [mem_nonPendantFinset_iff, h2]
  · simp [mem_nonPendantFinset_iff, h3]
  · simp [mem_nonPendantFinset_iff, hp4]
  · simp [mem_nonPendantFinset_iff, hp5]
  · simp [mem_nonPendantFinset_iff, hp6]
  · simp [mem_nonPendantFinset_iff, hp7]
  · simp [mem_nonPendantFinset_iff, hp8]
  · simp [mem_nonPendantFinset_iff, hp9]

/-- For the 10×10 real matrix `example212A`, $\Delta_A = -96 \neq 0$, `example212A` is group
invertible, and `(drazinInverse example212A) 4 6 = 1` (the `(5, 7)` entry in 1-based indexing). -/
theorem example212_values :
    deltaMatrix example212A = (-96 : ℝ) ∧
      IsGroupInvertible example212A ∧
      drazinInverse example212A 4 6 = (1 : ℝ) := by
  have hD : IsClassD (matrixDigraph example212A) := by
    rw [example212A_eq_rat]; exact isClassD_example12D1
  have hconn : (matrixDigraph example212A).IsStronglyConnected := by
    rw [example212A_eq_rat]; exact isSimpleSymmetric_and_stronglyConnected_example12D1.2
  have h3 : 3 ≤ Fintype.card (Fin 10) := by decide
  have hQ : nonPendantFinset (matrixDigraph example212A) = {0, 1, 2, 3} := by
    rw [example212A_eq_rat]; exact example12D1_nonPendantFinset
  have hNp : pendantNeighbors (matrixDigraph example212A) 0 = {4, 5} ∧
      pendantNeighbors (matrixDigraph example212A) 1 = {6} ∧
      pendantNeighbors (matrixDigraph example212A) 2 = {7, 8} ∧
      pendantNeighbors (matrixDigraph example212A) 3 = {9} := by
    rw [example212A_eq_rat]; exact example12D1_pendant_neighbors
  have ha0 : alphaCoeff example212A 0 = -1 := by
    rw [alphaCoeff_def, hNp.1, Finset.sum_pair (by decide)]
    norm_num [example212A, example212A_rat]
  have ha1 : alphaCoeff example212A 1 = 6 := by
    rw [alphaCoeff_def, hNp.2.1, Finset.sum_singleton]
    norm_num [example212A, example212A_rat]
  have ha2 : alphaCoeff example212A 2 = 4 := by
    rw [alphaCoeff_def, hNp.2.2.1, Finset.sum_pair (by decide)]
    norm_num [example212A, example212A_rat]
  have ha3 : alphaCoeff example212A 3 = 4 := by
    rw [alphaCoeff_def, hNp.2.2.2, Finset.sum_singleton]
    norm_num [example212A, example212A_rat]
  have hdelta : deltaMatrix example212A = (-96 : ℝ) := by
    rw [hD.deltaMatrix_eq_prod_alphaCoeff hconn h3, hQ]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, ha0, ha1, ha2, ha3]
    norm_num
  have hdelta_ne : deltaMatrix example212A ≠ 0 := by rw [hdelta]; norm_num
  have hgi : IsGroupInvertible example212A :=
    (hD.isGroupInvertible_iff_deltaMatrix_ne_zero hconn).mpr hdelta_ne
  have h4_mem : (4 : Fin 10) ∈ pendantNeighbors (matrixDigraph example212A) 0 := by
    rw [hNp.1]; simp
  have hp4 : IsPendant (matrixDigraph example212A) 4 :=
    (mem_pendantNeighbors_iff.mp h4_mem).1
  have h04 : (matrixDigraph example212A).Adj 0 4 := by
    rw [example212A_eq_rat]; decide
  have h6_mem : (6 : Fin 10) ∈ pendantNeighbors (matrixDigraph example212A) 1 := by
    rw [hNp.2.1]; simp
  have hp6 : IsPendant (matrixDigraph example212A) 6 :=
    (mem_pendantNeighbors_iff.mp h6_mem).1
  have h16 : (matrixDigraph example212A).Adj 1 6 := by
    rw [example212A_eq_rat]; decide
  have h0_np : IsNonPendant (matrixDigraph example212A) 0 :=
    mem_nonPendantFinset_iff.mp (hQ ▸ by simp)
  have h1_np : IsNonPendant (matrixDigraph example212A) 1 :=
    mem_nonPendantFinset_iff.mp (hQ ▸ by simp)
  have h01_adj : (matrixDigraph example212A).Adj 0 1 := by
    rw [example212A_eq_rat]; decide
  have hmu : muEntry example212A 4 6 = (-96 : ℝ) := by
    rw [hD.muEntry_pendant_pendant_adj hconn h3 hp4 h04 hp6 h16 (by decide) h01_adj,
      hD.sum_betaBar_length_three_eq_prod_erase_erase hconn h3 h0_np h1_np (by decide) h01_adj
        h4_mem h6_mem, hQ]
    have her : ((({0, 1, 2, 3} : Finset (Fin 10)).erase 0).erase 1) = {2, 3} := by decide
    rw [her, Finset.prod_pair (by decide), ha2, ha3]
    norm_num [example212A, example212A_rat]
  have hentry : drazinInverse example212A 4 6 = (1 : ℝ) := by
    rw [hD.drazinInverse_apply hconn hdelta_ne, hmu, hdelta]
    norm_num
  exact ⟨hdelta, hgi, hentry⟩

end Examples12And212

/-! ### 3. Examples 3.1 and 3.3 (5×5 Concrete Witnesses) -/

section Examples31And33

/-- A 5×5 rational matrix whose digraph belongs to $\mathcal{D}$ while its group inverse's digraph
does not. -/
def example31A_rat : Matrix (Fin 5) (Fin 5) ℚ :=
  !![0,  2, -1, 0, 0;
     1,  0,  0, 1, 1;
     1,  0,  0, 0, 0;
     0, -2,  0, 0, 0;
     0, -2,  0, 0, 0]

/-- Real-valued version of `example31A_rat`. -/
noncomputable def example31A : Matrix (Fin 5) (Fin 5) ℝ :=
  example31A_rat.map ((↑) : ℚ → ℝ)

/-- Explicit rational group inverse of `example31A_rat`. -/
def example31A_hash_rat : Matrix (Fin 5) (Fin 5) ℚ :=
  !![ 0,   0,    1,      0,      0;
      0,   0,    0, -1 / 4, -1 / 4;
     -1,   0,    0, -1 / 2, -1 / 2;
      0, 1 / 2, -1 / 2,  0,      0;
      0, 1 / 2, -1 / 2,  0,      0]

/-- Real-valued version of `example31A_hash_rat`. -/
noncomputable def example31A_hash : Matrix (Fin 5) (Fin 5) ℝ :=
  example31A_hash_rat.map ((↑) : ℚ → ℝ)

/-- A 5×5 rational star-tree matrix centered at `0` equal to its own group inverse. -/
def example31B_rat : Matrix (Fin 5) (Fin 5) ℚ :=
  !![ 0, 1, 1, 2, -1;
     -1, 0, 0, 0,  0;
      2, 0, 0, 0,  0;
      1, 0, 0, 0,  0;
      2, 0, 0, 0,  0]

/-- Real-valued version of `example31B_rat`. -/
noncomputable def example31B : Matrix (Fin 5) (Fin 5) ℝ :=
  example31B_rat.map ((↑) : ℚ → ℝ)

/-- A 5×5 rational matrix with simple symmetric digraph outside $\mathcal{D}$. -/
def example33A_rat : Matrix (Fin 5) (Fin 5) ℚ :=
  !![0, 2, 1, 2, 1;
     2, 0, 2, 0, 0;
     1, 2, 0, 0, 0;
     2, 0, 0, 0, 0;
     1, 0, 0, 0, 0]

/-- Real-valued version of `example33A_rat`. -/
noncomputable def example33A : Matrix (Fin 5) (Fin 5) ℝ :=
  example33A_rat.map ((↑) : ℚ → ℝ)

/-- Explicit rational group inverse of `example33A_rat` (having nonzero diagonal entries). -/
def example33A_hash_rat : Matrix (Fin 5) (Fin 5) ℚ :=
  !![    0,       0,       0,   2 / 5,   1 / 5;
         0,       0,   1 / 2,  -1 / 5, -1 / 10;
         0,   1 / 2,       0,  -2 / 5,  -1 / 5;
     2 / 5,  -1 / 5,  -2 / 5,  8 / 25,  4 / 25;
     1 / 5, -1 / 10,  -1 / 5,  4 / 25,  2 / 25]

/-- Real-valued version of `example33A_hash_rat`. -/
noncomputable def example33A_hash : Matrix (Fin 5) (Fin 5) ℝ :=
  example33A_hash_rat.map ((↑) : ℚ → ℝ)

private lemma matrix_map_rat_eq_drazinInverse {n : ℕ} {M X : Matrix (Fin n) (Fin n) ℚ}
    (h1 : M * X * M = M) (h2 : X * M * X = X) (h3 : M * X = X * M) :
    drazinInverse (M.map ((↑) : ℚ → ℝ)) = X.map ((↑) : ℚ → ℝ) := by
  let f : ℚ →+* ℝ := Rat.castHom ℝ
  have hf : ((↑) : ℚ → ℝ) = f := rfl
  rw [hf]
  refine (Matrix.eq_drazinInverse_of_group_inverse ?_ ?_ ?_).symm
  · calc M.map f * X.map f * M.map f = (M * X * M).map f := by
          simp only [← Matrix.map_mul]
      _ = M.map f := congrArg (Matrix.map · f) h1
  · calc X.map f * M.map f * X.map f = (X * M * X).map f := by
          simp only [← Matrix.map_mul]
      _ = X.map f := congrArg (Matrix.map · f) h2
  · calc M.map f * X.map f = (M * X).map f := by simp only [← Matrix.map_mul]
      _ = (X * M).map f := congrArg (Matrix.map · f) h3
      _ = X.map f * M.map f := by simp only [Matrix.map_mul]

private lemma rat_mul_eq {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℚ}
    (h : ∀ i j : Fin n, (∑ k : Fin n, A i k * B k j) = C i j) : A * B = C := by
  ext i j; exact h i j

/-- `drazinInverse example31A = example31A_hash`, `D(example31A)` is strongly connected in
$\mathcal{D}$, and `D(drazinInverse example31A) ∉ \mathcal{D}`. -/
theorem example31A_witness :
    drazinInverse example31A = example31A_hash ∧
      IsClassD (matrixDigraph example31A) ∧
      (matrixDigraph example31A).IsStronglyConnected ∧
      ¬ IsClassD (matrixDigraph (drazinInverse example31A)) := by
  let P31 : Matrix (Fin 5) (Fin 5) ℚ :=
    !![1, 0, 0,  0,  0;
       0, 1, 0,  0,  0;
       0, 0, 1,  0,  0;
       0, 0, 0, 1/2, 1/2;
       0, 0, 0, 1/2, 1/2]
  have hAX : example31A_rat * example31A_hash_rat = P31 := by
    apply rat_mul_eq; intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_five, example31A_rat, example31A_hash_rat, P31]
  have hXA : example31A_hash_rat * example31A_rat = P31 := by
    apply rat_mul_eq; intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_five, example31A_rat, example31A_hash_rat, P31]
  have h1 : example31A_rat * example31A_hash_rat * example31A_rat = example31A_rat := by
    rw [hAX]; apply rat_mul_eq; intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_five, example31A_rat, P31]
  have h2 : example31A_hash_rat * example31A_rat * example31A_hash_rat = example31A_hash_rat := by
    rw [hXA]; apply rat_mul_eq; intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_five, example31A_hash_rat, P31]
  have h3 : example31A_rat * example31A_hash_rat = example31A_hash_rat * example31A_rat :=
    hAX.trans hXA.symm
  have hdi : drazinInverse example31A = example31A_hash :=
    matrix_map_rat_eq_drazinInverse h1 h2 h3
  have hD_rat : matrixDigraph example31A = matrixDigraph example31A_rat := by
    ext i j; simp [example31A]
  have hsymm : IsSimpleSymmetric (matrixDigraph example31A_rat) :=
    isSimpleSymmetric_fin_rat example31A_rat
      (fun i ↦ by fin_cases i <;> rfl)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
  have hD : IsClassD (matrixDigraph example31A) := by
    rw [hD_rat]
    refine decide_isClassD hsymm.1 hsymm.2 fun i hi ↦ ?_
    fin_cases i
    · refine ⟨2, pendant_unique_of_eq hsymm
        (by decide : (matrixDigraph example31A_rat).Adj 2 0) fun k hk ↦ by
        fin_cases k <;> first | rfl | exact absurd hk (by decide), by decide⟩
    · refine ⟨3, pendant_unique_of_eq hsymm
        (by decide : (matrixDigraph example31A_rat).Adj 3 1) fun k hk ↦ by
        fin_cases k <;> first | rfl | exact absurd hk (by decide), by decide⟩
    · exact (hi (pendant_unique_of_eq hsymm
        (by decide : (matrixDigraph example31A_rat).Adj 2 0) fun k hk ↦ by
        fin_cases k <;> first | rfl | exact absurd hk (by decide))).elim
    · exact (hi (pendant_unique_of_eq hsymm
        (by decide : (matrixDigraph example31A_rat).Adj 3 1) fun k hk ↦ by
        fin_cases k <;> first | rfl | exact absurd hk (by decide))).elim
    · exact (hi (pendant_unique_of_eq hsymm
        (by decide : (matrixDigraph example31A_rat).Adj 4 1) fun k hk ↦ by
        fin_cases k <;> first | rfl | exact absurd hk (by decide))).elim
  have hconn : (matrixDigraph example31A).IsStronglyConnected := by
    rw [hD_rat]
    refine stronglyConnected_of_zero_reach hsymm fun i ↦ ?_
    fin_cases i
    · exact .refl
    · exact Relation.ReflTransGen.single (by decide)
    · exact Relation.ReflTransGen.single (by decide)
    · exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (by decide :
        (matrixDigraph example31A_rat).Adj 0 1)) (Relation.ReflTransGen.single (by decide))
    · exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (by decide :
        (matrixDigraph example31A_rat).Adj 0 1)) (Relation.ReflTransGen.single (by decide))
  have hnot : ¬ IsClassD (matrixDigraph (drazinInverse example31A)) := by
    rw [hdi]
    have hD'_rat : matrixDigraph example31A_hash = matrixDigraph example31A_hash_rat := by
      ext i j; simp [example31A_hash]
    rw [hD'_rat]
    intro hD'
    have hsymm' : IsSimpleSymmetric (matrixDigraph example31A_hash_rat) := hD'.isSimpleSymmetric
    have h13 : (matrixDigraph example31A_hash_rat).Adj 1 3 := by
      rw [matrixDigraph_adj]; norm_num [example31A_hash_rat]
    have h14 : (matrixDigraph example31A_hash_rat).Adj 1 4 := by
      rw [matrixDigraph_adj]; norm_num [example31A_hash_rat]
    have h31 : (matrixDigraph example31A_hash_rat).Adj 3 1 := by
      rw [matrixDigraph_adj]; norm_num [example31A_hash_rat]
    have h32 : (matrixDigraph example31A_hash_rat).Adj 3 2 := by
      rw [matrixDigraph_adj]; norm_num [example31A_hash_rat]
    have h41 : (matrixDigraph example31A_hash_rat).Adj 4 1 := by
      rw [matrixDigraph_adj]; norm_num [example31A_hash_rat]
    have h42 : (matrixDigraph example31A_hash_rat).Adj 4 2 := by
      rw [matrixDigraph_adj]; norm_num [example31A_hash_rat]
    have h1_np : IsNonPendant (matrixDigraph example31A_hash_rat) 1 :=
      isNonPendant_of_two_adj hsymm' h13 h14 (by decide)
    obtain ⟨j, hj, h1j⟩ := hD'.exists_pendant_adj h1_np
    fin_cases j
    · exact absurd h1j (by rw [matrixDigraph_adj]; norm_num [example31A_hash_rat])
    · exact absurd h1j (by rw [matrixDigraph_adj]; norm_num [example31A_hash_rat])
    · exact absurd h1j (by rw [matrixDigraph_adj]; norm_num [example31A_hash_rat])
    · exact isNonPendant_of_two_adj hsymm' h31 h32 (by decide) hj
    · exact isNonPendant_of_two_adj hsymm' h41 h42 (by decide) hj
  exact ⟨hdi, hD, hconn, hnot⟩

/-- `example31B` has star-tree digraph centered at `0`, satisfies
`drazinInverse example31B = example31B`, and has `D(drazinInverse example31B) ∈ \mathcal{D}`. -/
theorem example31B_witness :
    IsStarTreeDigraph (matrixDigraph example31B) ∧
      drazinInverse example31B = example31B ∧
      IsClassD (matrixDigraph (drazinInverse example31B)) := by
  let P31B : Matrix (Fin 5) (Fin 5) ℚ :=
    !![1, 0,   0,   0,   0;
       0, -1, -1, -2,  1;
       0,  2,  2,  4, -2;
       0,  1,  1,  2, -1;
       0,  2,  2,  4, -2]
  have hBB : example31B_rat * example31B_rat = P31B := by
    apply rat_mul_eq; intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_five, example31B_rat, P31B]
  have h1 : example31B_rat * example31B_rat * example31B_rat = example31B_rat := by
    rw [hBB]; apply rat_mul_eq; intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_five, example31B_rat, P31B]
  have hdi : drazinInverse example31B = example31B :=
    matrix_map_rat_eq_drazinInverse h1 h1 rfl
  have hD_rat : matrixDigraph example31B = matrixDigraph example31B_rat := by
    ext i j; simp [example31B]
  have hstar : IsStarTreeDigraph (matrixDigraph example31B) := by
    rw [hD_rat]
    refine ⟨0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [example31B_rat, SimpleGraph.starGraph_adj]
  have hD : IsClassD (matrixDigraph (drazinInverse example31B)) := by
    rw [hdi, hD_rat]
    have hsymm : IsSimpleSymmetric (matrixDigraph example31B_rat) :=
      isSimpleSymmetric_fin_rat example31B_rat
        (fun i ↦ by fin_cases i <;> rfl)
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
    refine decide_isClassD hsymm.1 hsymm.2 fun i hi ↦ ?_
    fin_cases i
    · refine ⟨1, pendant_unique_of_eq hsymm
        (by decide : (matrixDigraph example31B_rat).Adj 1 0) fun k hk ↦ by
        fin_cases k <;> first | rfl | exact absurd hk (by decide), by decide⟩
    · exact (hi (pendant_unique_of_eq hsymm
        (by decide : (matrixDigraph example31B_rat).Adj 1 0) fun k hk ↦ by
        fin_cases k <;> first | rfl | exact absurd hk (by decide))).elim
    · exact (hi (pendant_unique_of_eq hsymm
        (by decide : (matrixDigraph example31B_rat).Adj 2 0) fun k hk ↦ by
        fin_cases k <;> first | rfl | exact absurd hk (by decide))).elim
    · exact (hi (pendant_unique_of_eq hsymm
        (by decide : (matrixDigraph example31B_rat).Adj 3 0) fun k hk ↦ by
        fin_cases k <;> first | rfl | exact absurd hk (by decide))).elim
    · exact (hi (pendant_unique_of_eq hsymm
        (by decide : (matrixDigraph example31B_rat).Adj 4 0) fun k hk ↦ by
        fin_cases k <;> first | rfl | exact absurd hk (by decide))).elim
  exact ⟨hstar, hdi, hD⟩

/-- `drazinInverse example33A = example33A_hash`, `D(example33A)` is simple symmetric (though
outside $\mathcal{D}$), while `D(drazinInverse example33A)` is not simple symmetric because
`(drazinInverse example33A) 3 3 = 8/25 ≠ 0`. -/
theorem example33_witness :
    drazinInverse example33A = example33A_hash ∧
      IsSimpleSymmetric (matrixDigraph example33A) ∧
      ¬ IsClassD (matrixDigraph example33A) ∧
      ¬ IsSimpleSymmetric (matrixDigraph (drazinInverse example33A)) := by
  let P33 : Matrix (Fin 5) (Fin 5) ℚ :=
    !![1, 0, 0,   0,    0;
       0, 1, 0,   0,    0;
       0, 0, 1,   0,    0;
       0, 0, 0, 4/5,  2/5;
       0, 0, 0, 2/5,  1/5]
  have hAX : example33A_rat * example33A_hash_rat = P33 := by
    apply rat_mul_eq; intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_five, example33A_rat, example33A_hash_rat, P33]
  have hXA : example33A_hash_rat * example33A_rat = P33 := by
    apply rat_mul_eq; intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_five, example33A_rat, example33A_hash_rat, P33]
  have h1 : example33A_rat * example33A_hash_rat * example33A_rat = example33A_rat := by
    rw [hAX]; apply rat_mul_eq; intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_five, example33A_rat, P33]
  have h2 : example33A_hash_rat * example33A_rat * example33A_hash_rat = example33A_hash_rat := by
    rw [hXA]; apply rat_mul_eq; intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_five, example33A_hash_rat, P33]
  have h3 : example33A_rat * example33A_hash_rat = example33A_hash_rat * example33A_rat :=
    hAX.trans hXA.symm
  have hdi : drazinInverse example33A = example33A_hash :=
    matrix_map_rat_eq_drazinInverse h1 h2 h3
  have hD_rat : matrixDigraph example33A = matrixDigraph example33A_rat := by
    ext i j; simp [example33A]
  have hsymm : IsSimpleSymmetric (matrixDigraph example33A) := by
    rw [hD_rat]
    exact isSimpleSymmetric_fin_rat example33A_rat
      (fun i ↦ by fin_cases i <;> rfl)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
  have hnot_D : ¬ IsClassD (matrixDigraph example33A) := by
    rw [hD_rat]
    intro hD
    have hsymm' := hD.isSimpleSymmetric
    have h1_np : IsNonPendant (matrixDigraph example33A_rat) 1 :=
      isNonPendant_of_two_adj hsymm' (by decide : (matrixDigraph example33A_rat).Adj 1 0)
        (by decide : (matrixDigraph example33A_rat).Adj 1 2) (by decide)
    obtain ⟨j, hj, h1j⟩ := hD.exists_pendant_adj h1_np
    fin_cases j
    · exact isNonPendant_of_two_adj hsymm' (by decide : (matrixDigraph example33A_rat).Adj 0 1)
        (by decide : (matrixDigraph example33A_rat).Adj 0 3) (by decide) hj
    · exact absurd h1j (by decide)
    · exact isNonPendant_of_two_adj hsymm' (by decide : (matrixDigraph example33A_rat).Adj 2 0)
        (by decide : (matrixDigraph example33A_rat).Adj 2 1) (by decide) hj
    · exact absurd h1j (by decide)
    · exact absurd h1j (by decide)
  have hnot_symm' : ¬ IsSimpleSymmetric (matrixDigraph (drazinInverse example33A)) := by
    rw [hdi]
    intro hs
    have hloop : (matrixDigraph example33A_hash).Adj 3 3 := by
      rw [matrixDigraph_adj]; norm_num [example33A_hash, example33A_hash_rat]
    exact hs.isLoopless 3 hloop
  exact ⟨hdi, hsymm, hnot_D, hnot_symm'⟩

end Examples31And33

/-! ### 4. Joint Non-Vacuity Benchmarks and Errata Counterexamples -/

section NonVacuityAndErrata

/-- A 4-vertex strongly connected corona matrix `C₄` (non-pendant `{0, 1}` with unique pendant
neighbors `2` and `3`), realizing `IsCoronaDigraph`, `IsClassD`, and nonzero `deltaMatrix`. -/
def coronaFourMatrix_rat : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, 1, 1, 0;
     1, 0, 0, 1;
     1, 0, 0, 0;
     0, 1, 0, 0]

/-- Real-valued version of `coronaFourMatrix`. -/
noncomputable def coronaFourMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  coronaFourMatrix_rat.map ((↑) : ℚ → ℝ)

private lemma coronaFourMatrix_eq_rat :
    matrixDigraph coronaFourMatrix = matrixDigraph coronaFourMatrix_rat := by
  ext i j; simp [coronaFourMatrix]

/-- `coronaFourMatrix` is a genuine strongly connected corona digraph with `deltaMatrix = 1 ≠ 0`
whose group inverse equals its matrix inverse and also has a corona digraph. -/
theorem coronaFourMatrix_witness :
    IsCoronaDigraph (matrixDigraph coronaFourMatrix) ∧
      (matrixDigraph coronaFourMatrix).IsStronglyConnected ∧
      deltaMatrix coronaFourMatrix = 1 ∧
      IsCoronaDigraph (matrixDigraph (drazinInverse coronaFourMatrix)) := by
  have hsymm_rat : IsSimpleSymmetric (matrixDigraph coronaFourMatrix_rat) :=
    isSimpleSymmetric_fin_rat coronaFourMatrix_rat
      (fun i ↦ by fin_cases i <;> rfl)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
  have hcor : IsCoronaDigraph (matrixDigraph coronaFourMatrix) := by
    rw [coronaFourMatrix_eq_rat]
    refine ⟨hsymm_rat, fun i hi ↦ ?_⟩
    fin_cases i
    · refine ⟨2, ⟨pendant_unique_of_eq hsymm_rat
        (by decide : (matrixDigraph coronaFourMatrix_rat).Adj 2 0) fun k hk ↦ by
        fin_cases k <;> first | rfl | exact absurd hk (by decide), by decide⟩, ?_⟩
      rintro j ⟨hj, h0j⟩
      fin_cases j
      · exact absurd h0j (by decide)
      · exact (isNonPendant_of_two_adj hsymm_rat
          (by decide : (matrixDigraph coronaFourMatrix_rat).Adj 1 0)
          (by decide : (matrixDigraph coronaFourMatrix_rat).Adj 1 3) (by decide) hj).elim
      · rfl
      · exact absurd h0j (by decide)
    · refine ⟨3, ⟨pendant_unique_of_eq hsymm_rat
        (by decide : (matrixDigraph coronaFourMatrix_rat).Adj 3 1) fun k hk ↦ by
        fin_cases k <;> first | rfl | exact absurd hk (by decide), by decide⟩, ?_⟩
      rintro j ⟨hj, h1j⟩
      fin_cases j
      · exact (isNonPendant_of_two_adj hsymm_rat
          (by decide : (matrixDigraph coronaFourMatrix_rat).Adj 0 1)
          (by decide : (matrixDigraph coronaFourMatrix_rat).Adj 0 2) (by decide) hj).elim
      · exact absurd h1j (by decide)
      · exact absurd h1j (by decide)
      · rfl
    · exact (hi (pendant_unique_of_eq hsymm_rat
        (by decide : (matrixDigraph coronaFourMatrix_rat).Adj 2 0) fun k hk ↦ by
        fin_cases k <;> first | rfl | exact absurd hk (by decide))).elim
    · exact (hi (pendant_unique_of_eq hsymm_rat
        (by decide : (matrixDigraph coronaFourMatrix_rat).Adj 3 1) fun k hk ↦ by
        fin_cases k <;> first | rfl | exact absurd hk (by decide))).elim
  have hconn : (matrixDigraph coronaFourMatrix).IsStronglyConnected := by
    rw [coronaFourMatrix_eq_rat]
    refine stronglyConnected_of_zero_reach hsymm_rat fun i ↦ ?_
    fin_cases i
    · exact .refl
    · exact Relation.ReflTransGen.single (by decide)
    · exact Relation.ReflTransGen.single (by decide)
    · exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (by decide :
        (matrixDigraph coronaFourMatrix_rat).Adj 0 1)) (Relation.ReflTransGen.single (by decide))
  have hD := hcor.isClassD
  have hQ : nonPendantFinset (matrixDigraph coronaFourMatrix) = {0, 1} := by
    rw [coronaFourMatrix_eq_rat]
    have hp2 : IsPendant (matrixDigraph coronaFourMatrix_rat) 2 := pendant_unique_of_eq hsymm_rat
      (by decide : (matrixDigraph coronaFourMatrix_rat).Adj 2 0)
      fun k hk ↦ by fin_cases k <;> first | rfl | exact absurd hk (by decide)
    have hp3 : IsPendant (matrixDigraph coronaFourMatrix_rat) 3 := pendant_unique_of_eq hsymm_rat
      (by decide : (matrixDigraph coronaFourMatrix_rat).Adj 3 1)
      fun k hk ↦ by fin_cases k <;> first | rfl | exact absurd hk (by decide)
    have h0 : ¬ IsPendant (matrixDigraph coronaFourMatrix_rat) 0 :=
      isNonPendant_of_two_adj hsymm_rat
        (by decide : (matrixDigraph coronaFourMatrix_rat).Adj 0 1)
        (by decide : (matrixDigraph coronaFourMatrix_rat).Adj 0 2) (by decide)
    have h1 : ¬ IsPendant (matrixDigraph coronaFourMatrix_rat) 1 :=
      isNonPendant_of_two_adj hsymm_rat
        (by decide : (matrixDigraph coronaFourMatrix_rat).Adj 1 0)
        (by decide : (matrixDigraph coronaFourMatrix_rat).Adj 1 3) (by decide)
    ext k; fin_cases k
    · simp [mem_nonPendantFinset_iff, h0]
    · simp [mem_nonPendantFinset_iff, h1]
    · simp [mem_nonPendantFinset_iff, hp2]
    · simp [mem_nonPendantFinset_iff, hp3]
  have hNp0 : pendantNeighbors (matrixDigraph coronaFourMatrix) 0 = {2} := by
    rw [coronaFourMatrix_eq_rat]
    have hp2 : IsPendant (matrixDigraph coronaFourMatrix_rat) 2 := pendant_unique_of_eq hsymm_rat
      (by decide : (matrixDigraph coronaFourMatrix_rat).Adj 2 0)
      fun k hk ↦ by fin_cases k <;> first | rfl | exact absurd hk (by decide)
    refine pendantNeighbors_eq_of fun k ↦ ?_
    fin_cases k
    · exact ⟨fun h ↦ absurd h.2 (by decide), by decide⟩
    · exact ⟨fun h ↦ (isNonPendant_of_two_adj hsymm_rat
        (by decide : (matrixDigraph coronaFourMatrix_rat).Adj 1 0)
        (by decide : (matrixDigraph coronaFourMatrix_rat).Adj 1 3) (by decide) h.1).elim,
        by decide⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hp2, by decide⟩⟩
    · exact ⟨fun h ↦ absurd h.2 (by decide), by decide⟩
  have hNp1 : pendantNeighbors (matrixDigraph coronaFourMatrix) 1 = {3} := by
    rw [coronaFourMatrix_eq_rat]
    have hp3 : IsPendant (matrixDigraph coronaFourMatrix_rat) 3 := pendant_unique_of_eq hsymm_rat
      (by decide : (matrixDigraph coronaFourMatrix_rat).Adj 3 1)
      fun k hk ↦ by fin_cases k <;> first | rfl | exact absurd hk (by decide)
    refine pendantNeighbors_eq_of fun k ↦ ?_
    fin_cases k
    · exact ⟨fun h ↦ (isNonPendant_of_two_adj hsymm_rat
        (by decide : (matrixDigraph coronaFourMatrix_rat).Adj 0 1)
        (by decide : (matrixDigraph coronaFourMatrix_rat).Adj 0 2) (by decide) h.1).elim,
        by decide⟩
    · exact ⟨fun h ↦ absurd h.2 (by decide), by decide⟩
    · exact ⟨fun h ↦ absurd h.2 (by decide), by decide⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hp3, by decide⟩⟩
  have hdelta : deltaMatrix coronaFourMatrix = 1 := by
    rw [hD.deltaMatrix_eq_prod_alphaCoeff hconn (by decide : 3 ≤ Fintype.card (Fin 4)), hQ,
      Finset.prod_pair (by decide)]
    rw [alphaCoeff_def, alphaCoeff_def, hNp0, hNp1, Finset.sum_singleton, Finset.sum_singleton]
    norm_num [coronaFourMatrix, coronaFourMatrix_rat]
  exact ⟨hcor, hconn, hdelta, hcor.matrixDigraph_drazinInverse⟩

/-- `example31B` has a tree digraph in $\mathcal{D}$ with `deltaMatrix example31B = 1 ≠ 0`,
witnessing non-vacuity of the tree-digraph group inverse formula. -/
theorem example31B_tree_witness :
    IsTreeDigraph (matrixDigraph example31B) ∧
      IsClassD (matrixDigraph example31B) ∧
      deltaMatrix example31B = 1 := by
  obtain ⟨hstar, hdi, hD⟩ := example31B_witness
  have htree : IsTreeDigraph (matrixDigraph example31B) := hstar.isTreeDigraph
  have hD' : IsClassD (matrixDigraph example31B) := by rwa [← hdi]
  have hsymm_rat : IsSimpleSymmetric (matrixDigraph example31B_rat) :=
    isSimpleSymmetric_fin_rat example31B_rat
      (fun i ↦ by fin_cases i <;> rfl)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
  have hD_rat : matrixDigraph example31B = matrixDigraph example31B_rat := by
    ext i j; simp [example31B]
  have hQ : nonPendantFinset (matrixDigraph example31B) = {0} := by
    rw [hD_rat]
    have h0 : ¬ IsPendant (matrixDigraph example31B_rat) 0 :=
      isNonPendant_of_two_adj hsymm_rat
        (by decide : (matrixDigraph example31B_rat).Adj 0 1)
        (by decide : (matrixDigraph example31B_rat).Adj 0 2) (by decide)
    ext k; fin_cases k
    · simp [mem_nonPendantFinset_iff, h0]
    · simp [mem_nonPendantFinset_iff, pendant_unique_of_eq hsymm_rat
        (by decide : (matrixDigraph example31B_rat).Adj 1 0) fun m hm ↦ by
        fin_cases m <;> first | rfl | exact absurd hm (by decide)]
    · simp [mem_nonPendantFinset_iff, pendant_unique_of_eq hsymm_rat
        (by decide : (matrixDigraph example31B_rat).Adj 2 0) fun m hm ↦ by
        fin_cases m <;> first | rfl | exact absurd hm (by decide)]
    · simp [mem_nonPendantFinset_iff, pendant_unique_of_eq hsymm_rat
        (by decide : (matrixDigraph example31B_rat).Adj 3 0) fun m hm ↦ by
        fin_cases m <;> first | rfl | exact absurd hm (by decide)]
    · simp [mem_nonPendantFinset_iff, pendant_unique_of_eq hsymm_rat
        (by decide : (matrixDigraph example31B_rat).Adj 4 0) fun m hm ↦ by
        fin_cases m <;> first | rfl | exact absurd hm (by decide)]
  have hNp0 : pendantNeighbors (matrixDigraph example31B) 0 = {1, 2, 3, 4} := by
    rw [hD_rat]
    refine pendantNeighbors_eq_of fun k ↦ ?_
    fin_cases k
    · exact ⟨fun h ↦ absurd h.2 (by decide), by decide⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨pendant_unique_of_eq hsymm_rat
        (by decide : (matrixDigraph example31B_rat).Adj 1 0) fun m hm ↦ by
        fin_cases m <;> first | rfl | exact absurd hm (by decide), by decide⟩⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨pendant_unique_of_eq hsymm_rat
        (by decide : (matrixDigraph example31B_rat).Adj 2 0) fun m hm ↦ by
        fin_cases m <;> first | rfl | exact absurd hm (by decide), by decide⟩⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨pendant_unique_of_eq hsymm_rat
        (by decide : (matrixDigraph example31B_rat).Adj 3 0) fun m hm ↦ by
        fin_cases m <;> first | rfl | exact absurd hm (by decide), by decide⟩⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨pendant_unique_of_eq hsymm_rat
        (by decide : (matrixDigraph example31B_rat).Adj 4 0) fun m hm ↦ by
        fin_cases m <;> first | rfl | exact absurd hm (by decide), by decide⟩⟩
  have hdelta : deltaMatrix example31B = 1 := by
    rw [hD'.deltaMatrix_eq_prod_alphaCoeff htree.1 (by decide : 3 ≤ Fintype.card (Fin 5)), hQ,
      Finset.prod_singleton, alphaCoeff_def, hNp0]
    norm_num [Finset.sum_insert, Finset.sum_singleton, example31B, example31B_rat]
  exact ⟨htree, hD', hdelta⟩

/-- The 2×2 matrix `k2Matrix = !![0, (1 : ℝ); 1, 0]` has strongly connected digraph in
$\mathcal{D}$ with `0` non-pendant vertices, yet its unique maximum matching has cardinality `1 ≠ 0`
(showing that the `k`-card matching formula requires `3 ≤ Fintype.card V`). -/
noncomputable def k2Matrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- Counterexample on `k2Matrix`: `D(k2Matrix) ∈ \mathcal{D}` is strongly connected with `0`
non-pendant vertices and a maximum matching of cardinality `1`. -/
theorem erratum_remark22_k2Matrix :
    IsClassD (matrixDigraph k2Matrix) ∧
      (matrixDigraph k2Matrix).IsStronglyConnected ∧
      (nonPendantFinset (matrixDigraph k2Matrix)).card = 0 ∧
      ∃ M ∈ maxMatchings (matrixDigraph k2Matrix), M.card = 1 := by
  let k2_rat : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 1, 0]
  have hD_rat : matrixDigraph k2Matrix = matrixDigraph k2_rat := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [k2Matrix, k2_rat]
  have hsymm_rat : IsSimpleSymmetric (matrixDigraph k2_rat) :=
    isSimpleSymmetric_fin_rat k2_rat
      (fun i ↦ by fin_cases i <;> rfl)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
  have hsymm : IsSimpleSymmetric (matrixDigraph k2Matrix) := hD_rat ▸ hsymm_rat
  have hconn : (matrixDigraph k2Matrix).IsStronglyConnected := by
    rw [hD_rat]
    refine stronglyConnected_of_zero_reach hsymm_rat fun i ↦ ?_
    fin_cases i
    · exact .refl
    · exact Relation.ReflTransGen.single (by decide)
  have hp0 : IsPendant (matrixDigraph k2Matrix) 0 := by
    rw [hD_rat]
    exact pendant_unique_of_eq hsymm_rat (by decide : (matrixDigraph k2_rat).Adj 0 1)
      fun k hk ↦ by fin_cases k <;> first | rfl | exact absurd hk (by decide)
  have hp1 : IsPendant (matrixDigraph k2Matrix) 1 := by
    rw [hD_rat]
    exact pendant_unique_of_eq hsymm_rat (by decide : (matrixDigraph k2_rat).Adj 1 0)
      fun k hk ↦ by fin_cases k <;> first | rfl | exact absurd hk (by decide)
  have hD : IsClassD (matrixDigraph k2Matrix) := by
    refine decide_isClassD hsymm.1 hsymm.2 fun i hi ↦ ?_
    fin_cases i
    · exact (hi hp0).elim
    · exact (hi hp1).elim
  have hQ0 : (nonPendantFinset (matrixDigraph k2Matrix)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rw [mem_nonPendantFinset_iff] at hi
    fin_cases i
    · exact hi hp0
    · exact hi hp1
  obtain ⟨M, hM⟩ := maxMatchings_nonempty (matrixDigraph k2Matrix)
  have hcard1 : M.card = 1 := by
    have hMmax : IsMaximumMatching (matrixDigraph k2Matrix) M := mem_maxMatchings_iff.mp hM
    have hsing : IsMaximumMatching (matrixDigraph k2Matrix) {s(0, 1)} := by
      refine ⟨isCycleMatching_singleton_iff.mpr (hsymm.isTwoCycle_mk_iff.mpr (by
        rw [hD_rat]; decide)), fun M' hM' ↦ ?_⟩
      by_cases he : M' = ∅
      · subst he; simp
      · obtain ⟨e, he'⟩ := Finset.nonempty_iff_ne_empty.mpr he
        have hsub : M' ⊆ {s(0, 1)} := fun x hx ↦ by
          rcases x with ⟨a, b⟩
          have hne := (hM'.isTwoCycle hx).ne
          fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
        simpa using Finset.card_le_card hsub
    exact hMmax.card_eq hsing
  exact ⟨hD, hconn, hQ0, M, hM, hcard1⟩

/-- Disconnected 6-vertex corona matrix `K₂ ⊔ C₄` realizing corona preservation under group
inversion (`IsCoronaDigraph.matrixDigraph_drazinInverse`) without strong connectivity. -/
noncomputable def disconnectedCoronaMatrix : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ :=
  Matrix.fromBlocks k2Matrix 0 0 coronaFourMatrix

/-- `disconnectedCoronaMatrix` is a disconnected corona digraph whose group inverse also has a
corona digraph. -/
theorem disconnectedCoronaMatrix_witness :
    IsCoronaDigraph (matrixDigraph disconnectedCoronaMatrix) ∧
      ¬ (matrixDigraph disconnectedCoronaMatrix).IsStronglyConnected ∧
      IsCoronaDigraph (matrixDigraph (drazinInverse disconnectedCoronaMatrix)) := by
  let B := disconnectedCoronaMatrix
  have hcor4 : IsCoronaDigraph (matrixDigraph coronaFourMatrix) := coronaFourMatrix_witness.1
  have hcor2 : IsCoronaDigraph (matrixDigraph k2Matrix) := by
    have hs := erratum_remark22_k2Matrix.1.isSimpleSymmetric
    refine ⟨hs, fun i hi ↦ ?_⟩
    exfalso
    fin_cases i
    · exact hi (by
        rw [hs.isPendant_iff_existsUnique_adj]
        refine ⟨1, by simp [k2Matrix], fun k hk ↦ ?_⟩
        fin_cases k <;> simp_all [k2Matrix])
    · exact hi (by
        rw [hs.isPendant_iff_existsUnique_adj]
        refine ⟨0, by simp [k2Matrix], fun k hk ↦ ?_⟩
        fin_cases k <;> simp_all [k2Matrix])
  have hadj_inl : ∀ u v : Fin 2,
      (matrixDigraph B).Adj (Sum.inl u) (Sum.inl v) ↔ (matrixDigraph k2Matrix).Adj u v :=
    fun u v ↦ by simp [B, disconnectedCoronaMatrix]
  have hadj_inr : ∀ u v : Fin 4,
      (matrixDigraph B).Adj (Sum.inr u) (Sum.inr v) ↔ (matrixDigraph coronaFourMatrix).Adj u v :=
    fun u v ↦ by simp [B, disconnectedCoronaMatrix]
  have hadj_cross1 : ∀ (u : Fin 2) (v : Fin 4), ¬ (matrixDigraph B).Adj (Sum.inl u) (Sum.inr v) :=
    fun u v ↦ by simp [B, disconnectedCoronaMatrix]
  have hadj_cross2 : ∀ (u : Fin 4) (v : Fin 2), ¬ (matrixDigraph B).Adj (Sum.inr u) (Sum.inl v) :=
    fun u v ↦ by simp [B, disconnectedCoronaMatrix]
  have hsymm : IsSimpleSymmetric (matrixDigraph B) := by
    refine ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
    · cases x with
      | inl u => exact hcor2.1.isLoopless u ((hadj_inl u u).mp hx)
      | inr v => exact hcor4.1.isLoopless v ((hadj_inr v v).mp hx)
    · cases x with
      | inl u =>
        cases y with
        | inl u' => exact (hadj_inl u' u).mpr (hcor2.1.adj_symm ((hadj_inl u u').mp hxy))
        | inr v => exact absurd hxy (hadj_cross1 u v)
      | inr v =>
        cases y with
        | inl u => exact absurd hxy (hadj_cross2 v u)
        | inr v' => exact (hadj_inr v' v).mpr (hcor4.1.adj_symm ((hadj_inr v v').mp hxy))
  have hp_inl : ∀ u : Fin 2, IsPendant (matrixDigraph B) (Sum.inl u) ↔
      IsPendant (matrixDigraph k2Matrix) u := fun u ↦ by
    rw [hsymm.isPendant_iff_existsUnique_adj, hcor2.1.isPendant_iff_existsUnique_adj]
    refine ⟨fun ⟨y, hy, hu⟩ ↦ ?_, fun ⟨v, hv, hu⟩ ↦ ?_⟩
    · cases y with
      | inl v => exact ⟨v, (hadj_inl u v).mp hy, fun w hw ↦
          Sum.inl.inj (hu (Sum.inl w) ((hadj_inl u w).mpr hw))⟩
      | inr v => exact absurd hy (hadj_cross1 u v)
    · refine ⟨Sum.inl v, (hadj_inl u v).mpr hv, fun y hy ↦ ?_⟩
      cases y with
      | inl w => exact congrArg Sum.inl (hu w ((hadj_inl u w).mp hy))
      | inr w => exact absurd hy (hadj_cross1 u w)
  have hp_inr : ∀ v : Fin 4, IsPendant (matrixDigraph B) (Sum.inr v) ↔
      IsPendant (matrixDigraph coronaFourMatrix) v := fun v ↦ by
    rw [hsymm.isPendant_iff_existsUnique_adj, hcor4.1.isPendant_iff_existsUnique_adj]
    refine ⟨fun ⟨y, hy, hu⟩ ↦ ?_, fun ⟨w, hw, hu⟩ ↦ ?_⟩
    · cases y with
      | inl u => exact absurd hy (hadj_cross2 v u)
      | inr w => exact ⟨w, (hadj_inr v w).mp hy, fun z hz ↦
          Sum.inr.inj (hu (Sum.inr z) ((hadj_inr v z).mpr hz))⟩
    · refine ⟨Sum.inr w, (hadj_inr v w).mpr hw, fun y hy ↦ ?_⟩
      cases y with
      | inl u => exact absurd hy (hadj_cross2 v u)
      | inr z => exact congrArg Sum.inr (hu z ((hadj_inr v z).mp hy))
  have hcor : IsCoronaDigraph (matrixDigraph B) := by
    refine ⟨hsymm, fun x hx ↦ ?_⟩
    cases x with
    | inl u =>
      exfalso
      apply hx
      rw [hp_inl]
      by_contra hu
      obtain ⟨j, _, _⟩ := hcor2.2 u hu
      fin_cases u
      · exact hu (by rw [hcor2.1.isPendant_iff_existsUnique_adj]; exact ⟨1, by simp [k2Matrix],
          fun k hk ↦ by fin_cases k <;> simp_all [k2Matrix]⟩)
      · exact hu (by rw [hcor2.1.isPendant_iff_existsUnique_adj]; exact ⟨0, by simp [k2Matrix],
          fun k hk ↦ by fin_cases k <;> simp_all [k2Matrix]⟩)
    | inr v =>
      have hv : IsNonPendant (matrixDigraph coronaFourMatrix) v := fun h ↦ hx ((hp_inr v).mpr h)
      obtain ⟨w, ⟨hw, hvw⟩, hu⟩ := hcor4.2 v hv
      refine ⟨Sum.inr w, ⟨(hp_inr w).mpr hw, (hadj_inr v w).mpr hvw⟩, ?_⟩
      rintro y ⟨hy, hxy⟩
      cases y with
      | inl u => exact absurd hxy (hadj_cross2 v u)
      | inr z => exact congrArg Sum.inr (hu z ⟨(hp_inr z).mp hy, (hadj_inr v z).mp hxy⟩)
  have hnot_conn : ¬ (matrixDigraph B).IsStronglyConnected := by
    intro hconn
    have hreach := hconn (Sum.inl 0) (Sum.inr 0)
    have hinv : ∀ {y : Fin 2 ⊕ Fin 4},
        Relation.ReflTransGen (matrixDigraph B).Adj (Sum.inl 0) y → ∃ u : Fin 2, y = Sum.inl u := by
      intro y hy
      induction hy with
      | refl => exact ⟨0, rfl⟩
      | @tail a b _ hab ih =>
        obtain ⟨u, rfl⟩ := ih
        cases b with
        | inl u' => exact ⟨u', rfl⟩
        | inr v => exact absurd hab (hadj_cross1 u v)
    obtain ⟨u, hu⟩ := hinv hreach
    exact Sum.inl_ne_inr hu.symm
  exact ⟨hcor, hnot_conn, hcor.matrixDigraph_drazinInverse⟩

/-- In the 4-vertex strongly connected corona matrix `coronaFourMatrix`, non-pendant vertex `0` has
a single pendant neighbor `2`, so the single-index intersection over pendant neighbors equals
`matchedMaxMatchings (matrixDigraph coronaFourMatrix) 2`, which is nonempty. -/
theorem erratum_remark26_single_pendant :
    IsClassD (matrixDigraph coronaFourMatrix) ∧
      (matrixDigraph coronaFourMatrix).IsStronglyConnected ∧
      pendantNeighbors (matrixDigraph coronaFourMatrix) 0 = {2} ∧
      (matchedMaxMatchings (matrixDigraph coronaFourMatrix) 2).Nonempty ∧
      (⋂ p ∈ pendantNeighbors (matrixDigraph coronaFourMatrix) 0,
        (matchedMaxMatchings (matrixDigraph coronaFourMatrix) p :
          Set (Finset (Sym2 (Fin 4))))).Nonempty := by
  have hw := coronaFourMatrix_witness
  have hcor := hw.1
  have hconn := hw.2.1
  have hD := hcor.isClassD
  have hsymm_rat : IsSimpleSymmetric (matrixDigraph coronaFourMatrix_rat) :=
    isSimpleSymmetric_fin_rat coronaFourMatrix_rat
      (fun i ↦ by fin_cases i <;> rfl)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)
  have hNp0 : pendantNeighbors (matrixDigraph coronaFourMatrix) 0 = {2} := by
    rw [coronaFourMatrix_eq_rat]
    have hp2 : IsPendant (matrixDigraph coronaFourMatrix_rat) 2 := pendant_unique_of_eq hsymm_rat
      (by decide : (matrixDigraph coronaFourMatrix_rat).Adj 2 0)
      fun k hk ↦ by fin_cases k <;> first | rfl | exact absurd hk (by decide)
    refine pendantNeighbors_eq_of fun k ↦ ?_
    fin_cases k
    · exact ⟨fun h ↦ absurd h.2 (by decide), by decide⟩
    · exact ⟨fun h ↦ (isNonPendant_of_two_adj hsymm_rat
        (by decide : (matrixDigraph coronaFourMatrix_rat).Adj 1 0)
        (by decide : (matrixDigraph coronaFourMatrix_rat).Adj 1 3) (by decide) h.1).elim,
        by decide⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨hp2, by decide⟩⟩
    · exact ⟨fun h ↦ absurd h.2 (by decide), by decide⟩
  have h0_np : IsNonPendant (matrixDigraph coronaFourMatrix) 0 := by
    rw [coronaFourMatrix_eq_rat]
    exact isNonPendant_of_two_adj hsymm_rat
      (by decide : (matrixDigraph coronaFourMatrix_rat).Adj 0 1)
      (by decide : (matrixDigraph coronaFourMatrix_rat).Adj 0 2) (by decide)
  have hunion := hD.matchedMaxMatchings_pendant_biUnion hconn (hD.pendantNeighbors_nonempty h0_np)
  rw [hNp0, Finset.singleton_biUnion] at hunion
  have hne2 : (matchedMaxMatchings (matrixDigraph coronaFourMatrix) 2).Nonempty := by
    rw [hunion]
    exact maxMatchings_nonempty _
  refine ⟨hD, hconn, hNp0, hne2, ?_⟩
  rw [hNp0]
  simpa using hne2

end NonVacuityAndErrata

end Papers.arxiv_2312_08691
