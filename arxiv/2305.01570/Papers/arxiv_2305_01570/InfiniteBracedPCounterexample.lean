module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Grasegger, Jan Legerský, "Flexibility
   and rigidity of frameworks consisting of triangles and parallelograms", arXiv:2305.01570v2,
   https://arxiv.org/abs/2305.01570, DOI: https://doi.org/10.1016/j.comgeo.2023.102055. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01570.Defs
public import Papers.arxiv_2305_01570.PFrameworks
public import Papers.arxiv_2305_01570.InfiniteCounterexample

/-!
# Countably Infinite Braced P-Framework Counterexample

This file constructs an explicit, countably infinite braced P-framework
`(bpBracedGraph, bpUnbracedGraph, bpPlacement)` on `ℕ × Fin 6` demonstrating that finiteness is
necessary in Corollary 1.18 of Grasegger and Legerský's *Flexibility and rigidity of frameworks
consisting of triangles and parallelograms* (`arXiv:2305.01570v2`):

* `bpUnbracedGraph` is a connected P-framework on `ℕ × Fin 6` obtained from `infCounterGraph` by
  removing the triangle braces `B_n F_{n+1}` and `A_n C_{n+1}` and adjoining degree-2 vertices
  `G_n` and `H_n` completing the parallelograms `(A_{n+1}, B_n, G_n, F_{n+1})` and
  `(A_{n+1}, A_n, H_n, C_{n+1})`.
* Every ribbon of `bpUnbracedGraph` is explicitly classified as one of three bipartition edge-cut
  families (the vertical rung ribbon, level-`n` spine ribbons, and level-`n` side ribbons).
* Adding back the brace diagonals `B_n F_{n+1}` and `A_n C_{n+1}` yields a connected braced
  P-framework `(bpBracedGraph, bpUnbracedGraph, bpPlacement)` with exactly one angle-preserving
  class (`Subsingleton (APClass bpBracedGraph)`), hence infinitesimally rigid by
  `cor_Pframeworks_infFlex_iff`.
* Extending `infCounterPath` to `G_n` and `H_n` by parallelogram completion produces a non-trivial
  continuous flex on `[0, 1)`.

All proofs rely solely on standard Lean axioms.
-/

public section

open scoped EuclideanGeometry InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2305_01570

/-! ### Vertices, Embedding, and Graph Definitions -/

section BracedPGraph

/-- Spine vertex $A_n$ of the countably infinite braced P-framework on `ℕ × Fin 6`. -/
@[nolint defsWithUnderscore]
abbrev bpA (n : ℕ) : ℕ × Fin 6 := (n, 0)

/-- Parallel spine vertex $F_n$ of the countably infinite braced P-framework. -/
@[nolint defsWithUnderscore]
abbrev bpF (n : ℕ) : ℕ × Fin 6 := (n, 1)

/-- Parallelogram vertex $B_n$ of the countably infinite braced P-framework. -/
@[nolint defsWithUnderscore]
abbrev bpB (n : ℕ) : ℕ × Fin 6 := (n, 2)

/-- Parallelogram vertex $C_n$ of the countably infinite braced P-framework. -/
@[nolint defsWithUnderscore]
abbrev bpC (n : ℕ) : ℕ × Fin 6 := (n, 3)

/-- Degree-2 vertex $G_n$ completing the parallelogram $(A_{n+1}, B_n, G_n, F_{n+1})$. -/
@[nolint defsWithUnderscore]
abbrev bpG (n : ℕ) : ℕ × Fin 6 := (n, 4)

/-- Degree-2 vertex $H_n$ completing the parallelogram $(A_{n+1}, A_n, H_n, C_{n+1})$. -/
@[nolint defsWithUnderscore]
abbrev bpH (n : ℕ) : ℕ × Fin 6 := (n, 5)

/-- Canonical inclusion of `ℕ × Fin 4` into `ℕ × Fin 6`. -/
@[nolint defsWithUnderscore]
def embed4 (v : ℕ × Fin 4) : ℕ × Fin 6 :=
  (v.1, ⟨v.2.val, by omega⟩)

theorem embed4_def (v : ℕ × Fin 4) : embed4 v = (v.1, ⟨v.2.val, by omega⟩) := by rfl

@[simp] theorem embed4_vA (n : ℕ) : embed4 (vA n) = bpA n := by rfl
@[simp] theorem embed4_vF (n : ℕ) : embed4 (vF n) = bpF n := by rfl
@[simp] theorem embed4_vB (n : ℕ) : embed4 (vB n) = bpB n := by rfl
@[simp] theorem embed4_vC (n : ℕ) : embed4 (vC n) = bpC n := by rfl

/-- The inclusion `embed4` is injective. -/
theorem embed4_injective : Function.Injective embed4 := by
  rintro ⟨n, i⟩ ⟨m, j⟩ h
  simp only [embed4_def, Prod.mk.injEq, Fin.mk.injEq] at h
  exact Prod.ext h.1 (Fin.ext h.2)

/-- Directed adjacency relation for the unbraced P-framework subgraph on `ℕ × Fin 6`. -/
private def bpUnbracedDir (u v : ℕ × Fin 6) : Prop :=
  (∃ n : ℕ, u = bpA n ∧ v = bpA (n + 1)) ∨
  (∃ n : ℕ, u = bpF n ∧ v = bpF (n + 1)) ∨
  (∃ n : ℕ, u = bpA n ∧ v = bpF n) ∨
  (∃ n : ℕ, u = bpA (n + 1) ∧ v = bpB n) ∨
  (∃ n : ℕ, u = bpB n ∧ v = bpC n) ∨
  (∃ n : ℕ, u = bpA n ∧ v = bpC n) ∨
  (∃ n : ℕ, u = bpG n ∧ v = bpB n) ∨
  (∃ n : ℕ, u = bpG n ∧ v = bpF (n + 1)) ∨
  (∃ n : ℕ, u = bpH n ∧ v = bpA n) ∨
  (∃ n : ℕ, u = bpH n ∧ v = bpC (n + 1))

private theorem bpUnbracedDir_irrefl (u : ℕ × Fin 6) : ¬bpUnbracedDir u u := by
  rintro (⟨n, h1, h2⟩ | ⟨n, h1, h2⟩ | ⟨n, h1, h2⟩ | ⟨n, h1, h2⟩ | ⟨n, h1, h2⟩ |
    ⟨n, h1, h2⟩ | ⟨n, h1, h2⟩ | ⟨n, h1, h2⟩ | ⟨n, h1, h2⟩ | ⟨n, h1, h2⟩) <;>
    (have h := h1.symm.trans h2; simp [bpA, bpF, bpB, bpC, bpG, bpH] at h)

/-- The unbraced countably infinite P-framework graph on `ℕ × Fin 6`. -/
@[nolint defsWithUnderscore]
def bpUnbracedGraph : SimpleGraph (ℕ × Fin 6) where
  Adj u v := bpUnbracedDir u v ∨ bpUnbracedDir v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ h.elim (bpUnbracedDir_irrefl u) (bpUnbracedDir_irrefl u)⟩

theorem bpUnbracedGraph_adj_AA (n : ℕ) : bpUnbracedGraph.Adj (bpA n) (bpA (n + 1)) :=
  Or.inl (Or.inl ⟨n, rfl, rfl⟩)

theorem bpUnbracedGraph_adj_FF (n : ℕ) : bpUnbracedGraph.Adj (bpF n) (bpF (n + 1)) :=
  Or.inl (Or.inr (Or.inl ⟨n, rfl, rfl⟩))

theorem bpUnbracedGraph_adj_AF (n : ℕ) : bpUnbracedGraph.Adj (bpA n) (bpF n) :=
  Or.inl (Or.inr (Or.inr (Or.inl ⟨n, rfl, rfl⟩)))

theorem bpUnbracedGraph_adj_AB (n : ℕ) : bpUnbracedGraph.Adj (bpA (n + 1)) (bpB n) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, rfl, rfl⟩))))

theorem bpUnbracedGraph_adj_BC (n : ℕ) : bpUnbracedGraph.Adj (bpB n) (bpC n) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, rfl, rfl⟩)))))

theorem bpUnbracedGraph_adj_AC (n : ℕ) : bpUnbracedGraph.Adj (bpA n) (bpC n) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, rfl, rfl⟩))))))

theorem bpUnbracedGraph_adj_GB (n : ℕ) : bpUnbracedGraph.Adj (bpG n) (bpB n) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, rfl, rfl⟩)))))))

theorem bpUnbracedGraph_adj_GF (n : ℕ) : bpUnbracedGraph.Adj (bpG n) (bpF (n + 1)) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, rfl, rfl⟩))))))))

theorem bpUnbracedGraph_adj_HA (n : ℕ) : bpUnbracedGraph.Adj (bpH n) (bpA n) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨n, rfl, rfl⟩)))))))))

theorem bpUnbracedGraph_adj_HC (n : ℕ) : bpUnbracedGraph.Adj (bpH n) (bpC (n + 1)) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr ⟨n, rfl, rfl⟩)))))))))

/-- Directed brace edges added to `bpUnbracedGraph` to form `bpBracedGraph`. -/
private def bpBraceDir (u v : ℕ × Fin 6) : Prop :=
  (∃ n : ℕ, u = bpB n ∧ v = bpF (n + 1)) ∨
  (∃ n : ℕ, u = bpA n ∧ v = bpC (n + 1))

private theorem bpBraceDir_irrefl (u : ℕ × Fin 6) : ¬bpBraceDir u u := by
  rintro (⟨n, h1, h2⟩ | ⟨n, h1, h2⟩) <;>
    (have h := h1.symm.trans h2; simp [bpA, bpF, bpB, bpC] at h)

/-- The braced countably infinite P-framework graph obtained from `bpUnbracedGraph` by adjoining
the brace diagonals `B_n F_{n+1}` and `A_n C_{n+1}`. -/
@[nolint defsWithUnderscore]
def bpBracedGraph : SimpleGraph (ℕ × Fin 6) where
  Adj u v := bpUnbracedGraph.Adj u v ∨ bpBraceDir u v ∨ bpBraceDir v u
  symm := ⟨fun _ _ h ↦ h.elim (fun h' ↦ Or.inl h'.symm) (fun h' ↦ Or.inr h'.symm)⟩
  loopless := ⟨fun u h ↦ h.elim (bpUnbracedGraph.loopless.irrefl u)
    (fun h' ↦ h'.elim (bpBraceDir_irrefl u) (bpBraceDir_irrefl u))⟩

theorem bpUnbracedGraph_le_bpBracedGraph : bpUnbracedGraph ≤ bpBracedGraph :=
  fun _ _ h ↦ Or.inl h

theorem bpBracedGraph_adj_BF (n : ℕ) : bpBracedGraph.Adj (bpB n) (bpF (n + 1)) :=
  Or.inr (Or.inl (Or.inl ⟨n, rfl, rfl⟩))

theorem bpBracedGraph_adj_AC_next (n : ℕ) : bpBracedGraph.Adj (bpA n) (bpC (n + 1)) :=
  Or.inr (Or.inl (Or.inr ⟨n, rfl, rfl⟩))

/-- Explicit neighbor predicate for `bpUnbracedGraph`, used to factor all six vertex
neighborhood characterizations. -/
private def bpUnbracedNeighbors : ℕ × Fin 6 → ℕ × Fin 6 → Prop
  | (n, ⟨0, _⟩), x => x = bpA (n + 1) ∨ (0 < n ∧ x = bpA (n - 1)) ∨ x = bpF n ∨
      (0 < n ∧ x = bpB (n - 1)) ∨ x = bpC n ∨ x = bpH n
  | (n, ⟨1, _⟩), x => x = bpF (n + 1) ∨ (0 < n ∧ x = bpF (n - 1)) ∨ x = bpA n ∨
      (0 < n ∧ x = bpG (n - 1))
  | (n, ⟨2, _⟩), x => x = bpA (n + 1) ∨ x = bpC n ∨ x = bpG n
  | (n, ⟨3, _⟩), x => x = bpB n ∨ x = bpA n ∨ (0 < n ∧ x = bpH (n - 1))
  | (n, ⟨4, _⟩), x => x = bpB n ∨ x = bpF (n + 1)
  | (n, ⟨5, _⟩), x => x = bpA n ∨ x = bpC (n + 1)

private theorem bpUnbracedDir_imp_neighbors {u v : ℕ × Fin 6} (h : bpUnbracedDir u v) :
    bpUnbracedNeighbors u v ∧ bpUnbracedNeighbors v u := by
  rcases h with ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ |
    ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ |
    ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ <;>
    simp [bpUnbracedNeighbors, bpA, bpF, bpB, bpC, bpG, bpH]

private theorem bpUnbracedGraph_adj_imp_neighbors {u v : ℕ × Fin 6}
    (h : bpUnbracedGraph.Adj u v) : bpUnbracedNeighbors u v :=
  h.elim (fun hd ↦ (bpUnbracedDir_imp_neighbors hd).1)
    (fun hd ↦ (bpUnbracedDir_imp_neighbors hd).2)

/-- Explicit neighbor characterization for `bpA n` in `bpUnbracedGraph`. -/
theorem adj_bpA_iff (n : ℕ) (x : ℕ × Fin 6) :
    bpUnbracedGraph.Adj (bpA n) x ↔
      x = bpA (n + 1) ∨ (0 < n ∧ x = bpA (n - 1)) ∨ x = bpF n ∨
      (0 < n ∧ x = bpB (n - 1)) ∨ x = bpC n ∨ x = bpH n := by
  refine ⟨fun h ↦ bpUnbracedGraph_adj_imp_neighbors h, ?_⟩
  rintro (rfl | ⟨hn, rfl⟩ | rfl | ⟨hn, rfl⟩ | rfl | rfl)
  · exact bpUnbracedGraph_adj_AA n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simpa using (bpUnbracedGraph_adj_AA k).symm
  · exact bpUnbracedGraph_adj_AF n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simpa using bpUnbracedGraph_adj_AB k
  · exact bpUnbracedGraph_adj_AC n
  · exact (bpUnbracedGraph_adj_HA n).symm

/-- Explicit neighbor characterization for `bpF n` in `bpUnbracedGraph`. -/
theorem adj_bpF_iff (n : ℕ) (x : ℕ × Fin 6) :
    bpUnbracedGraph.Adj (bpF n) x ↔
      x = bpF (n + 1) ∨ (0 < n ∧ x = bpF (n - 1)) ∨ x = bpA n ∨
      (0 < n ∧ x = bpG (n - 1)) := by
  refine ⟨fun h ↦ bpUnbracedGraph_adj_imp_neighbors h, ?_⟩
  rintro (rfl | ⟨hn, rfl⟩ | rfl | ⟨hn, rfl⟩)
  · exact bpUnbracedGraph_adj_FF n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simpa using (bpUnbracedGraph_adj_FF k).symm
  · exact (bpUnbracedGraph_adj_AF n).symm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simpa using (bpUnbracedGraph_adj_GF k).symm

/-- Explicit neighbor characterization for `bpB n` in `bpUnbracedGraph`. -/
theorem adj_bpB_iff (n : ℕ) (x : ℕ × Fin 6) :
    bpUnbracedGraph.Adj (bpB n) x ↔
      x = bpA (n + 1) ∨ x = bpC n ∨ x = bpG n := by
  refine ⟨fun h ↦ bpUnbracedGraph_adj_imp_neighbors h, ?_⟩
  rintro (rfl | rfl | rfl)
  · exact (bpUnbracedGraph_adj_AB n).symm
  · exact bpUnbracedGraph_adj_BC n
  · exact (bpUnbracedGraph_adj_GB n).symm

/-- Explicit neighbor characterization for `bpC n` in `bpUnbracedGraph`. -/
theorem adj_bpC_iff (n : ℕ) (x : ℕ × Fin 6) :
    bpUnbracedGraph.Adj (bpC n) x ↔
      x = bpB n ∨ x = bpA n ∨ (0 < n ∧ x = bpH (n - 1)) := by
  refine ⟨fun h ↦ bpUnbracedGraph_adj_imp_neighbors h, ?_⟩
  rintro (rfl | rfl | ⟨hn, rfl⟩)
  · exact (bpUnbracedGraph_adj_BC n).symm
  · exact (bpUnbracedGraph_adj_AC n).symm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simpa using (bpUnbracedGraph_adj_HC k).symm

/-- Explicit neighbor characterization for `bpG n` in `bpUnbracedGraph`. -/
theorem adj_bpG_iff (n : ℕ) (x : ℕ × Fin 6) :
    bpUnbracedGraph.Adj (bpG n) x ↔ x = bpB n ∨ x = bpF (n + 1) := by
  refine ⟨fun h ↦ bpUnbracedGraph_adj_imp_neighbors h, ?_⟩
  rintro (rfl | rfl)
  · exact bpUnbracedGraph_adj_GB n
  · exact bpUnbracedGraph_adj_GF n

/-- Explicit neighbor characterization for `bpH n` in `bpUnbracedGraph`. -/
theorem adj_bpH_iff (n : ℕ) (x : ℕ × Fin 6) :
    bpUnbracedGraph.Adj (bpH n) x ↔ x = bpA n ∨ x = bpC (n + 1) := by
  refine ⟨fun h ↦ bpUnbracedGraph_adj_imp_neighbors h, ?_⟩
  rintro (rfl | rfl)
  · exact bpUnbracedGraph_adj_HA n
  · exact bpUnbracedGraph_adj_HC n

/-- `bpUnbracedGraph` is connected. -/
theorem bpUnbracedGraph_connected : bpUnbracedGraph.Connected := by
  have hA0 : ∀ n : ℕ, bpUnbracedGraph.Reachable (bpA 0) (bpA n) := by
    intro n
    induction n with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ k ih => exact ih.trans (bpUnbracedGraph_adj_AA k).reachable
  have hreach0 : ∀ x : ℕ × Fin 6, bpUnbracedGraph.Reachable (bpA 0) x := by
    rintro ⟨n, i⟩
    fin_cases i
    · exact hA0 n
    · exact (hA0 n).trans (bpUnbracedGraph_adj_AF n).reachable
    · exact (hA0 (n + 1)).trans (bpUnbracedGraph_adj_AB n).reachable
    · exact (hA0 n).trans (bpUnbracedGraph_adj_AC n).reachable
    · exact ((hA0 (n + 1)).trans (bpUnbracedGraph_adj_AB n).reachable).trans
        (bpUnbracedGraph_adj_GB n).symm.reachable
    · exact (hA0 n).trans (bpUnbracedGraph_adj_HA n).symm.reachable
  exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩

/-- `bpBracedGraph` is connected. -/
theorem bpBracedGraph_connected : bpBracedGraph.Connected :=
  bpUnbracedGraph_connected.mono bpUnbracedGraph_le_bpBracedGraph

end BracedPGraph

/-! ### Complete 4-Cycle Classification of `bpUnbracedGraph` -/

section FourCycleClassification

theorem bpUnbracedGraph_fourCycle_AF (n : ℕ) :
    IsFourCycle bpUnbracedGraph (bpA n) (bpA (n + 1)) (bpF (n + 1)) (bpF n) := by
  rw [isFourCycle_def]
  exact ⟨by simp [bpA, bpF], by simp [bpA, bpF], bpUnbracedGraph_adj_AA n,
    bpUnbracedGraph_adj_AF (n + 1), (bpUnbracedGraph_adj_FF n).symm,
    (bpUnbracedGraph_adj_AF n).symm⟩

theorem bpUnbracedGraph_fourCycle_Q (n : ℕ) :
    IsFourCycle bpUnbracedGraph (bpA (n + 1)) (bpB n) (bpC n) (bpA n) := by
  rw [isFourCycle_def]
  exact ⟨by simp [bpA, bpC], by simp [bpB, bpA], bpUnbracedGraph_adj_AB n,
    bpUnbracedGraph_adj_BC n, (bpUnbracedGraph_adj_AC n).symm, bpUnbracedGraph_adj_AA n⟩

theorem bpUnbracedGraph_fourCycle_G (n : ℕ) :
    IsFourCycle bpUnbracedGraph (bpA (n + 1)) (bpB n) (bpG n) (bpF (n + 1)) := by
  rw [isFourCycle_def]
  exact ⟨by simp [bpA, bpG], by simp [bpB, bpF], bpUnbracedGraph_adj_AB n,
    (bpUnbracedGraph_adj_GB n).symm, bpUnbracedGraph_adj_GF n,
    (bpUnbracedGraph_adj_AF (n + 1)).symm⟩

theorem bpUnbracedGraph_fourCycle_H (n : ℕ) :
    IsFourCycle bpUnbracedGraph (bpA (n + 1)) (bpA n) (bpH n) (bpC (n + 1)) := by
  rw [isFourCycle_def]
  exact ⟨by simp [bpA, bpH], by simp [bpA, bpC], (bpUnbracedGraph_adj_AA n).symm,
    (bpUnbracedGraph_adj_HA n).symm, bpUnbracedGraph_adj_HC n,
    (bpUnbracedGraph_adj_AC (n + 1)).symm⟩

private theorem fourCycle_from_bpG {n : ℕ} {x y z : ℕ × Fin 6}
    (h4 : IsFourCycle bpUnbracedGraph (bpG n) x y z) :
    (x = bpB n ∧ y = bpA (n + 1) ∧ z = bpF (n + 1)) ∨
    (x = bpF (n + 1) ∧ y = bpA (n + 1) ∧ z = bpB n) := by
  rw [isFourCycle_def] at h4
  rcases h4 with ⟨hgy, hxz, hgx, hxy, hyz, hzg⟩
  have hcommon : ∀ w, w ≠ bpG n →
      bpUnbracedGraph.Adj (bpB n) w → bpUnbracedGraph.Adj (bpF (n + 1)) w →
      w = bpA (n + 1) := by
    intro w hw hbw hfw
    rw [adj_bpB_iff] at hbw
    rcases hbw with rfl | rfl | rfl
    · rfl
    · rw [adj_bpF_iff] at hfw
      rcases hfw with h | ⟨_, h⟩ | h | ⟨_, h⟩ <;> simp [bpA, bpF, bpC, bpG] at h
    · exact (hw rfl).elim
  have hgz : bpUnbracedGraph.Adj (bpG n) z := hzg.symm
  rw [adj_bpG_iff] at hgx hgz
  rcases hgx with rfl | rfl <;> rcases hgz with rfl | rfl
  · exact (hxz rfl).elim
  · exact Or.inl ⟨rfl, hcommon y hgy.symm hxy hyz.symm, rfl⟩
  · exact Or.inr ⟨rfl, hcommon y hgy.symm hyz.symm hxy, rfl⟩
  · exact (hxz rfl).elim

private theorem fourCycle_from_bpH {n : ℕ} {x y z : ℕ × Fin 6}
    (h4 : IsFourCycle bpUnbracedGraph (bpH n) x y z) :
    (x = bpA n ∧ y = bpA (n + 1) ∧ z = bpC (n + 1)) ∨
    (x = bpC (n + 1) ∧ y = bpA (n + 1) ∧ z = bpA n) := by
  rw [isFourCycle_def] at h4
  rcases h4 with ⟨hhy, hxz, hhx, hxy, hyz, hzh⟩
  have hcommon : ∀ w, w ≠ bpH n →
      bpUnbracedGraph.Adj (bpA n) w → bpUnbracedGraph.Adj (bpC (n + 1)) w →
      w = bpA (n + 1) := by
    intro w hw haw hcw
    rw [adj_bpC_iff] at hcw
    rcases hcw with rfl | rfl | ⟨_, h⟩
    · rw [adj_bpA_iff] at haw
      rcases haw with h' | ⟨_, h'⟩ | h' | ⟨_, h'⟩ | h' | h' <;>
        simp [bpA, bpF, bpB, bpC, bpH] at h'; omega
    · rfl
    · simp only [Nat.add_sub_cancel] at h; exact (hw h).elim
  have hhz : bpUnbracedGraph.Adj (bpH n) z := hzh.symm
  rw [adj_bpH_iff] at hhx hhz
  rcases hhx with rfl | rfl <;> rcases hhz with rfl | rfl
  · exact (hxz rfl).elim
  · exact Or.inl ⟨rfl, hcommon y hhy.symm hxy hyz.symm, rfl⟩
  · exact Or.inr ⟨rfl, hcommon y hhy.symm hyz.symm hxy, rfl⟩
  · exact (hxz rfl).elim

private theorem fourCycle_from_bpB_noGH {n : ℕ} {x y z : ℕ × Fin 6}
    (hx4 : x.2 ≠ 4) (hy5 : y.2 ≠ 5) (hz4 : z.2 ≠ 4)
    (h4 : IsFourCycle bpUnbracedGraph (bpB n) x y z) :
    (x = bpA (n + 1) ∧ y = bpA n ∧ z = bpC n) ∨
    (x = bpC n ∧ y = bpA n ∧ z = bpA (n + 1)) := by
  rw [isFourCycle_def] at h4
  rcases h4 with ⟨hby, hxz, hbx, hxy, hyz, hzb⟩
  have hcommon : ∀ w, w ≠ bpB n → w.2 ≠ 5 →
      bpUnbracedGraph.Adj (bpC n) w → w = bpA n := by
    intro w hwb hw5 hcw
    rw [adj_bpC_iff] at hcw
    rcases hcw with rfl | rfl | ⟨_, rfl⟩
    · exact (hwb rfl).elim
    · rfl
    · exact (hw5 rfl).elim
  have hbz : bpUnbracedGraph.Adj (bpB n) z := hzb.symm
  rw [adj_bpB_iff] at hbx hbz
  rcases hbx with rfl | rfl | rfl <;> rcases hbz with rfl | rfl | rfl
  all_goals try exact (hxz rfl).elim
  all_goals try exact (hx4 rfl).elim
  all_goals try exact (hz4 rfl).elim
  · exact Or.inl ⟨rfl, hcommon y hby.symm hy5 hyz.symm, rfl⟩
  · exact Or.inr ⟨rfl, hcommon y hby.symm hy5 hxy, rfl⟩

private theorem fourCycle_from_bpC_noBGH {n : ℕ} {x y z : ℕ × Fin 6}
    (hx2 : x.2 ≠ 2) (hx5 : x.2 ≠ 5) (hz2 : z.2 ≠ 2) (hz5 : z.2 ≠ 5)
    (h4 : IsFourCycle bpUnbracedGraph (bpC n) x y z) : False := by
  rw [isFourCycle_def] at h4
  rcases h4 with ⟨_, hxz, hcx, _, _, hzc⟩
  have hcz : bpUnbracedGraph.Adj (bpC n) z := hzc.symm
  rw [adj_bpC_iff] at hcx hcz
  rcases hcx with rfl | rfl | ⟨_, rfl⟩ <;> rcases hcz with rfl | rfl | ⟨_, rfl⟩
  all_goals first | exact hx2 rfl | exact hx5 rfl | exact hz2 rfl | exact hz5 rfl | exact hxz rfl

/-- Elimination principle for 4-cycles in `bpUnbracedGraph`: any dihedral-invariant property
holding on the four canonical parallelogram families holds on every 4-cycle. -/
private theorem bpUnbracedGraph_fourCycle_elim
    {P : (ℕ × Fin 6) → (ℕ × Fin 6) → (ℕ × Fin 6) → (ℕ × Fin 6) → Prop}
    (hrot : ∀ {u v w z}, P u v w z → P v w z u)
    (hrev : ∀ {u v w z}, P u v w z → P u z w v)
    (hAF : ∀ n, P (bpA n) (bpA (n + 1)) (bpF (n + 1)) (bpF n))
    (hQ : ∀ n, P (bpA (n + 1)) (bpB n) (bpC n) (bpA n))
    (hG : ∀ n, P (bpA (n + 1)) (bpB n) (bpG n) (bpF (n + 1)))
    (hH : ∀ n, P (bpA (n + 1)) (bpA n) (bpH n) (bpC (n + 1)))
    {u v w z : ℕ × Fin 6} (h4 : IsFourCycle bpUnbracedGraph u v w z) :
    P u v w z := by
  have hP_G : ∀ n a b c, IsFourCycle bpUnbracedGraph (bpG n) a b c → P (bpG n) a b c := by
    intro n a b c h
    rcases fourCycle_from_bpG h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hrev (hrot (hrot (hG n)))
    · exact hrot (hrot (hG n))
  have hP_H : ∀ n a b c, IsFourCycle bpUnbracedGraph (bpH n) a b c → P (bpH n) a b c := by
    intro n a b c h
    rcases fourCycle_from_bpH h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hrev (hrot (hrot (hH n)))
    · exact hrot (hrot (hH n))
  have hP_B : ∀ n a b c, a.2 ≠ 4 → b.2 ≠ 5 → c.2 ≠ 4 →
      IsFourCycle bpUnbracedGraph (bpB n) a b c → P (bpB n) a b c := by
    intro n a b c ha4 hb5 hc4 h
    rcases fourCycle_from_bpB_noGH ha4 hb5 hc4 h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hrev (hrot (hQ n))
    · exact hrot (hQ n)
  have hP_A_ladder : ∀ n a b c,
      (a.2 = 0 ∨ a.2 = 1) → (b.2 = 0 ∨ b.2 = 1) → (c.2 = 0 ∨ c.2 = 1) →
      IsFourCycle bpUnbracedGraph (bpA n) a b c → P (bpA n) a b c := by
    intro n a b c ha hb hc h
    rw [isFourCycle_def] at h
    rcases h with ⟨hab_ne, hac_ne, hna, hab', hbc', hcn⟩
    have hnc : bpUnbracedGraph.Adj (bpA n) c := hcn.symm
    have hA_lad : ∀ {k : ℕ} {x : ℕ × Fin 6}, (x.2 = 0 ∨ x.2 = 1) →
        bpUnbracedGraph.Adj (bpA k) x →
        x = bpA (k + 1) ∨ (0 < k ∧ x = bpA (k - 1)) ∨ x = bpF k := by
      intro k x hx hadj
      rw [adj_bpA_iff] at hadj
      rcases hadj with rfl | ⟨hk, rfl⟩ | rfl | ⟨_, rfl⟩ | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨hk, rfl⟩)
      · exact Or.inr (Or.inr rfl)
      · simp at hx
      · simp at hx
      · simp at hx
    have hF_lad : ∀ {k : ℕ} {x : ℕ × Fin 6}, (x.2 = 0 ∨ x.2 = 1) →
        bpUnbracedGraph.Adj (bpF k) x →
        x = bpF (k + 1) ∨ (0 < k ∧ x = bpF (k - 1)) ∨ x = bpA k := by
      intro k x hx hadj
      rw [adj_bpF_iff] at hadj
      rcases hadj with rfl | ⟨hk, rfl⟩ | rfl | ⟨_, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨hk, rfl⟩)
      · exact Or.inr (Or.inr rfl)
      · simp at hx
    have hcommon_AA : ∀ {m : ℕ} {w : ℕ × Fin 6}, w ≠ bpA (m + 1) → (w.2 = 0 ∨ w.2 = 1) →
        bpUnbracedGraph.Adj (bpA (m + 2)) w → bpUnbracedGraph.Adj (bpA m) w → False := by
      intro m w hne hw h1 h2
      rcases hA_lad hw h1 with rfl | ⟨_, rfl⟩ | rfl <;>
        rcases hA_lad hw h2 with h | ⟨_, h⟩ | h <;>
        simp [bpA, bpF] at h hne; omega
    have hcommon_AF_succ : ∀ {k : ℕ} {w : ℕ × Fin 6}, w ≠ bpA k → (w.2 = 0 ∨ w.2 = 1) →
        bpUnbracedGraph.Adj (bpA (k + 1)) w → bpUnbracedGraph.Adj (bpF k) w →
        w = bpF (k + 1) := by
      intro k w hne hw h1 h2
      rcases hA_lad hw h1 with rfl | ⟨_, rfl⟩ | rfl <;>
        rcases hF_lad hw h2 with h | ⟨_, h⟩ | h <;>
        simp [bpA, bpF] at h hne ⊢; omega
    have hcommon_AF_pred : ∀ {m : ℕ} {w : ℕ × Fin 6}, w ≠ bpA (m + 1) → (w.2 = 0 ∨ w.2 = 1) →
        bpUnbracedGraph.Adj (bpA m) w → bpUnbracedGraph.Adj (bpF (m + 1)) w →
        w = bpF m := by
      intro m w hne hw h1 h2
      rcases hA_lad hw h1 with rfl | ⟨_, rfl⟩ | rfl <;>
        rcases hF_lad hw h2 with h | ⟨_, h⟩ | h <;>
        simp [bpA, bpF] at h hne ⊢
    rcases hA_lad ha hna with rfl | ⟨hn, rfl⟩ | rfl <;>
      rcases hA_lad hc hnc with rfl | ⟨hn', rfl⟩ | rfl
    · exact (hac_ne rfl).elim
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'.ne'
      exact (hcommon_AA hab_ne.symm hb hab' (by simpa using hbc'.symm)).elim
    · have hb_eq := hcommon_AF_succ hab_ne.symm hb hab' hbc'.symm
      subst hb_eq; exact hAF n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact (hcommon_AA hab_ne.symm hb hbc'.symm (by simpa using hab')).elim
    · exact (hac_ne rfl).elim
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have hb_eq := hcommon_AF_pred hab_ne.symm hb (by simpa using hab') hbc'.symm
      subst hb_eq; simpa using hrev (hrot (hAF m))
    · have hb_eq := hcommon_AF_succ hab_ne.symm hb hbc'.symm hab'
      subst hb_eq; exact hrev (hAF n)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'.ne'
      have hb_eq := hcommon_AF_pred hab_ne.symm hb (by simpa using hbc'.symm) hab'
      subst hb_eq; simpa using hrot (hAF m)
    · exact (hac_ne rfl).elim
  by_cases hu4 : u.2 = 4; · rcases u with ⟨n, _⟩; subst hu4; exact hP_G n v w z h4
  by_cases hv4 : v.2 = 4
  · rcases v with ⟨n, _⟩; subst hv4; exact hrot (hrot (hrot (hP_G n w z u h4.rot)))
  by_cases hw4 : w.2 = 4
  · rcases w with ⟨n, _⟩; subst hw4; exact hrot (hrot (hP_G n z u v h4.rot.rot))
  by_cases hz4 : z.2 = 4
  · rcases z with ⟨n, _⟩; subst hz4; exact hrot (hP_G n u v w h4.rot.rot.rot)
  by_cases hu5 : u.2 = 5; · rcases u with ⟨n, _⟩; subst hu5; exact hP_H n v w z h4
  by_cases hv5 : v.2 = 5
  · rcases v with ⟨n, _⟩; subst hv5; exact hrot (hrot (hrot (hP_H n w z u h4.rot)))
  by_cases hw5 : w.2 = 5
  · rcases w with ⟨n, _⟩; subst hw5; exact hrot (hrot (hP_H n z u v h4.rot.rot))
  by_cases hz5 : z.2 = 5
  · rcases z with ⟨n, _⟩; subst hz5; exact hrot (hP_H n u v w h4.rot.rot.rot)
  by_cases hu2 : u.2 = 2; · rcases u with ⟨n, _⟩; subst hu2; exact hP_B n v w z hv4 hw5 hz4 h4
  by_cases hv2 : v.2 = 2
  · rcases v with ⟨n, _⟩; subst hv2; exact hrot (hrot (hrot (hP_B n w z u hw4 hz5 hu4 h4.rot)))
  by_cases hw2 : w.2 = 2
  · rcases w with ⟨n, _⟩; subst hw2; exact hrot (hrot (hP_B n z u v hz4 hu5 hv4 h4.rot.rot))
  by_cases hz2 : z.2 = 2
  · rcases z with ⟨n, _⟩; subst hz2; exact hrot (hP_B n u v w hu4 hv5 hw4 h4.rot.rot.rot)
  by_cases hu3 : u.2 = 3
  · rcases u with ⟨n, _⟩; subst hu3; exact (fourCycle_from_bpC_noBGH hv2 hv5 hz2 hz5 h4).elim
  by_cases hv3 : v.2 = 3
  · rcases v with ⟨n, _⟩; subst hv3; exact (fourCycle_from_bpC_noBGH hw2 hw5 hu2 hu5 h4.rot).elim
  by_cases hw3 : w.2 = 3
  · rcases w with ⟨n, _⟩; subst hw3
    exact (fourCycle_from_bpC_noBGH hz2 hz5 hv2 hv5 h4.rot.rot).elim
  by_cases hz3 : z.2 = 3
  · rcases z with ⟨n, _⟩; subst hz3
    exact (fourCycle_from_bpC_noBGH hu2 hu5 hw2 hw5 h4.rot.rot.rot).elim
  have h01 : ∀ x : ℕ × Fin 6, x.2 ≠ 2 → x.2 ≠ 3 → x.2 ≠ 4 → x.2 ≠ 5 → x.2 = 0 ∨ x.2 = 1 := by
    rintro ⟨_, i⟩ h2 h3 h4' h5; fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (h2 rfl).elim
    · exact (h3 rfl).elim
    · exact (h4' rfl).elim
    · exact (h5 rfl).elim
  have hu01 := h01 u hu2 hu3 hu4 hu5
  have hv01 := h01 v hv2 hv3 hv4 hv5
  have hw01 := h01 w hw2 hw3 hw4 hw5
  have hz01 := h01 z hz2 hz3 hz4 hz5
  rcases hu01 with hu0 | hu1
  · rcases u with ⟨n, _⟩; subst hu0; exact hP_A_ladder n v w z hv01 hw01 hz01 h4
  rcases hv01 with hv0 | hv1
  · rcases v with ⟨n, _⟩; subst hv0
    exact hrot (hrot (hrot (hP_A_ladder n w z u hw01 hz01 (Or.inr hu1) h4.rot)))
  rcases hw01 with hw0 | hw1
  · rcases w with ⟨n, _⟩; subst hw0
    exact hrot (hrot (hP_A_ladder n z u v hz01 (Or.inr hu1) (Or.inr hv1) h4.rot.rot))
  rcases hz01 with hz0 | hz1
  · rcases z with ⟨n, _⟩; subst hz0
    exact hrot (hP_A_ladder n u v w (Or.inr hu1) (Or.inr hv1) (Or.inr hw1) h4.rot.rot.rot)
  rcases u with ⟨nu, _⟩; subst hu1; rcases v with ⟨nv, _⟩; subst hv1
  rcases w with ⟨nw, _⟩; subst hw1; rcases z with ⟨nz, _⟩; subst hz1
  rw [isFourCycle_def] at h4
  rcases h4 with ⟨huw, hvz, huv, hvw, hwz, hzu⟩
  have hFF_only : ∀ a b : ℕ, bpUnbracedGraph.Adj (bpF a) (bpF b) →
      b = a + 1 ∨ (0 < a ∧ b = a - 1) := by
    intro a b h; rw [adj_bpF_iff] at h
    rcases h with h' | ⟨ha, h'⟩ | h' | ⟨_, h'⟩ <;>
      simp only [bpA, bpF, bpG, Prod.mk.injEq, Fin.reduceEq, and_false, and_true] at h'
    · exact Or.inl h'
    · exact Or.inr ⟨ha, h'⟩
  have h1 := hFF_only nu nv huv; have h2 := hFF_only nv nw hvw
  have h3 := hFF_only nw nz hwz; have h4' := hFF_only nz nu hzu
  have hne_uw : nu ≠ nw := fun h ↦ huw (by rw [h])
  have hne_vz : nv ≠ nz := fun h ↦ hvz (by rw [h])
  omega

end FourCycleClassification

/-! ### Ribbon Classification and Bipartition Edge Cuts of `bpUnbracedGraph` -/

section RibbonCuts

/-- Index set of the three ribbon families of `bpUnbracedGraph`:
`inl ()` is the vertical rung ribbon, `inr (inl n)` is the level-`n` spine ribbon, and
`inr (inr n)` is the level-`n` side ribbon. -/
private abbrev RibbonIdx := Unit ⊕ ℕ ⊕ ℕ

private def cutSet : RibbonIdx → Set (ℕ × Fin 6)
  | Sum.inl () => {v | v.2 = 1 ∨ v.2 = 4}
  | Sum.inr (Sum.inl n) =>
      {v | ((v.2 = 0 ∨ v.2 = 1 ∨ v.2 = 3 ∨ v.2 = 5) ∧ v.1 ≤ n) ∨
           ((v.2 = 2 ∨ v.2 = 4) ∧ v.1 < n)}
  | Sum.inr (Sum.inr n) =>
      {v | ((v.2 = 2 ∨ v.2 = 3 ∨ v.2 = 4) ∧ v.1 = n) ∨ (v.2 = 5 ∧ v.1 + 1 = n)}

private def edgeCrosses (idx : RibbonIdx) (u v : ℕ × Fin 6) : Prop :=
  (u ∈ cutSet idx ∧ v ∉ cutSet idx) ∨ (v ∈ cutSet idx ∧ u ∉ cutSet idx)

private theorem edgeCrosses_symm {idx : RibbonIdx} {u v : ℕ × Fin 6} :
    edgeCrosses idx u v ↔ edgeCrosses idx v u :=
  Or.comm

private theorem cutSet_nonempty (idx : RibbonIdx) : (cutSet idx).Nonempty := by
  rcases idx with ⟨⟩ | n | n
  · exact ⟨bpF 0, Or.inl rfl⟩
  · exact ⟨bpA 0, Or.inl ⟨Or.inl rfl, Nat.zero_le n⟩⟩
  · exact ⟨bpB n, Or.inl ⟨Or.inl rfl, rfl⟩⟩

private theorem cutSet_compl_nonempty (idx : RibbonIdx) : (cutSet idx)ᶜ.Nonempty := by
  rcases idx with ⟨⟩ | n | n
  · exact ⟨bpA 0, by simp [cutSet, bpA]⟩
  · exact ⟨bpA (n + 1), by simp [cutSet, bpA]⟩
  · exact ⟨bpA 0, by simp [cutSet, bpA]⟩

private theorem edgeCrosses_AA (idx : RibbonIdx) (n : ℕ) :
    edgeCrosses idx (bpA n) (bpA (n + 1)) ↔ idx = Sum.inr (Sum.inl n) := by
  rcases idx with ⟨⟩ | m | m <;> simp [edgeCrosses, cutSet, bpA]; omega

private theorem edgeCrosses_FF (idx : RibbonIdx) (n : ℕ) :
    edgeCrosses idx (bpF n) (bpF (n + 1)) ↔ idx = Sum.inr (Sum.inl n) := by
  rcases idx with ⟨⟩ | m | m <;> simp [edgeCrosses, cutSet, bpF]; omega

private theorem edgeCrosses_AF (idx : RibbonIdx) (n : ℕ) :
    edgeCrosses idx (bpA n) (bpF n) ↔ idx = Sum.inl () := by
  rcases idx with ⟨⟩ | m | m <;> simp [edgeCrosses, cutSet, bpA, bpF]

private theorem edgeCrosses_AB (idx : RibbonIdx) (n : ℕ) :
    edgeCrosses idx (bpA (n + 1)) (bpB n) ↔ idx = Sum.inr (Sum.inr n) := by
  rcases idx with ⟨⟩ | m | m <;> simp [edgeCrosses, cutSet, bpA, bpB]; omega

private theorem edgeCrosses_BC (idx : RibbonIdx) (n : ℕ) :
    edgeCrosses idx (bpB n) (bpC n) ↔ idx = Sum.inr (Sum.inl n) := by
  rcases idx with ⟨⟩ | m | m <;> simp [edgeCrosses, cutSet, bpB, bpC]; omega

private theorem edgeCrosses_AC (idx : RibbonIdx) (n : ℕ) :
    edgeCrosses idx (bpA n) (bpC n) ↔ idx = Sum.inr (Sum.inr n) := by
  rcases idx with ⟨⟩ | m | m <;> simp [edgeCrosses, cutSet, bpA, bpC]; omega

private theorem edgeCrosses_GB (idx : RibbonIdx) (n : ℕ) :
    edgeCrosses idx (bpG n) (bpB n) ↔ idx = Sum.inl () := by
  rcases idx with ⟨⟩ | m | m <;> simp [edgeCrosses, cutSet, bpG, bpB]

private theorem edgeCrosses_GF (idx : RibbonIdx) (n : ℕ) :
    edgeCrosses idx (bpG n) (bpF (n + 1)) ↔ idx = Sum.inr (Sum.inr n) := by
  rcases idx with ⟨⟩ | m | m <;> simp [edgeCrosses, cutSet, bpG, bpF]; omega

private theorem edgeCrosses_HA (idx : RibbonIdx) (n : ℕ) :
    edgeCrosses idx (bpH n) (bpA n) ↔ idx = Sum.inr (Sum.inr (n + 1)) := by
  rcases idx with ⟨⟩ | m | m <;> simp [edgeCrosses, cutSet, bpH, bpA]; omega

private theorem edgeCrosses_HC (idx : RibbonIdx) (n : ℕ) :
    edgeCrosses idx (bpH n) (bpC (n + 1)) ↔ idx = Sum.inr (Sum.inl n) := by
  rcases idx with ⟨⟩ | m | m <;> simp [edgeCrosses, cutSet, bpH, bpC]; omega

/-- Every 4-cycle in `bpUnbracedGraph` has opposite edges crossing the exact same ribbon cut. -/
private theorem fourCycle_edgeCrosses_iff (idx : RibbonIdx) {u v w z : ℕ × Fin 6}
    (h4 : IsFourCycle bpUnbracedGraph u v w z) :
    (edgeCrosses idx u v ↔ edgeCrosses idx w z) ∧
    (edgeCrosses idx v w ↔ edgeCrosses idx z u) := by
  refine bpUnbracedGraph_fourCycle_elim
    (P := fun a b c d ↦ (edgeCrosses idx a b ↔ edgeCrosses idx c d) ∧
      (edgeCrosses idx b c ↔ edgeCrosses idx d a))
    ?_ ?_ ?_ ?_ ?_ ?_ h4
  · intro a b c d ⟨h1, h2⟩
    exact ⟨h2, h1.symm⟩
  · intro a b c d ⟨h1, h2⟩
    exact ⟨edgeCrosses_symm.trans (h2.symm.trans edgeCrosses_symm),
      edgeCrosses_symm.trans (h1.symm.trans edgeCrosses_symm)⟩
  · intro n
    exact ⟨by rw [edgeCrosses_AA, edgeCrosses_symm, edgeCrosses_FF],
      by rw [edgeCrosses_AF, edgeCrosses_symm, edgeCrosses_AF]⟩
  · intro n
    exact ⟨by rw [edgeCrosses_AB, edgeCrosses_symm, edgeCrosses_AC],
      by rw [edgeCrosses_BC, edgeCrosses_AA]⟩
  · intro n
    exact ⟨by rw [edgeCrosses_AB, edgeCrosses_GF],
      by rw [edgeCrosses_symm (u := bpB n), edgeCrosses_GB, edgeCrosses_symm, edgeCrosses_AF]⟩
  · intro n
    exact ⟨by rw [edgeCrosses_symm (u := bpA (n + 1)), edgeCrosses_AA, edgeCrosses_HC],
      by rw [edgeCrosses_symm (u := bpA n), edgeCrosses_HA, edgeCrosses_symm, edgeCrosses_AC]⟩

/-- Symmetric lift of `edgeCrosses idx` to `Sym2 (ℕ × Fin 6)`. -/
private def sym2Crosses (idx : RibbonIdx) (e : Sym2 (ℕ × Fin 6)) : Prop :=
  Sym2.lift ⟨fun u v ↦ edgeCrosses idx u v, fun _ _ ↦ propext edgeCrosses_symm⟩ e

private theorem sym2Crosses_mk (idx : RibbonIdx) (u v : ℕ × Fin 6) :
    sym2Crosses idx s(u, v) ↔ edgeCrosses idx u v := Iff.rfl

private theorem ribbonRel_sym2Crosses_iff (idx : RibbonIdx)
    {e₁ e₂ : bpUnbracedGraph.edgeSet} (h : RibbonRel bpUnbracedGraph e₁ e₂) :
    sym2Crosses idx e₁.1 ↔ sym2Crosses idx e₂.1 := by
  rw [ribbonRel_def] at h
  induction h with
  | refl => exact Iff.rfl
  | tail _ hstep ih =>
    rcases (parRel_def bpUnbracedGraph _ _ ▸ hstep) with ⟨u, v, w, z, h4, h1, h2⟩
    rw [ih, h1, h2, sym2Crosses_mk, sym2Crosses_mk]
    exact (fourCycle_edgeCrosses_iff idx h4).1

private def repEdge : RibbonIdx → bpUnbracedGraph.edgeSet
  | Sum.inl () => ⟨s(bpA 0, bpF 0), bpUnbracedGraph.mem_edgeSet.mpr (bpUnbracedGraph_adj_AF 0)⟩
  | Sum.inr (Sum.inl n) =>
      ⟨s(bpA n, bpA (n + 1)), bpUnbracedGraph.mem_edgeSet.mpr (bpUnbracedGraph_adj_AA n)⟩
  | Sum.inr (Sum.inr n) =>
      ⟨s(bpA n, bpC n), bpUnbracedGraph.mem_edgeSet.mpr (bpUnbracedGraph_adj_AC n)⟩

private theorem repEdge_crosses (idx : RibbonIdx) : sym2Crosses idx (repEdge idx).1 := by
  rcases idx with ⟨⟩ | n | n
  · exact (edgeCrosses_AF (Sum.inl ()) 0).mpr rfl
  · exact (edgeCrosses_AA (Sum.inr (Sum.inl n)) n).mpr rfl
  · exact (edgeCrosses_AC (Sum.inr (Sum.inr n)) n).mpr rfl

private theorem ribbonRel_AF_zero (n : ℕ) :
    RibbonRel bpUnbracedGraph
      ⟨s(bpA n, bpF n), bpUnbracedGraph.mem_edgeSet.mpr (bpUnbracedGraph_adj_AF n)⟩
      (repEdge (Sum.inl ())) := by
  induction n with
  | zero => exact RibbonRel.refl _ _
  | succ k ih =>
    refine RibbonRel.trans (RibbonRel.of_par (parRel_def _ _ _ ▸
      ⟨bpA (k + 1), bpF (k + 1), bpF k, bpA k, (bpUnbracedGraph_fourCycle_AF k).rot,
        rfl, Sym2.eq_swap⟩)) ih

private theorem edge_ribbon_classify {u v : ℕ × Fin 6} (h : bpUnbracedGraph.Adj u v) :
    ∃ idx : RibbonIdx,
      (∀ idx' : RibbonIdx, edgeCrosses idx' u v ↔ idx' = idx) ∧
      RibbonRel bpUnbracedGraph ⟨s(u, v), bpUnbracedGraph.mem_edgeSet.mpr h⟩ (repEdge idx) := by
  have hdir : ∀ a b : ℕ × Fin 6, (hd : bpUnbracedDir a b) →
      ∃ idx : RibbonIdx,
        (∀ idx' : RibbonIdx, edgeCrosses idx' a b ↔ idx' = idx) ∧
        RibbonRel bpUnbracedGraph
          ⟨s(a, b), bpUnbracedGraph.mem_edgeSet.mpr (Or.inl hd)⟩ (repEdge idx) := by
    intro a b hd
    rcases hd with ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ |
      ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ |
      ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩
    · exact ⟨Sum.inr (Sum.inl n), fun idx' ↦ edgeCrosses_AA idx' n, RibbonRel.refl _ _⟩
    · refine ⟨Sum.inr (Sum.inl n), fun idx' ↦ edgeCrosses_FF idx' n,
        RibbonRel.of_par (parRel_def _ _ _ ▸
          ⟨bpF (n + 1), bpF n, bpA n, bpA (n + 1),
            (bpUnbracedGraph_fourCycle_AF n).rot.rot, Sym2.eq_swap, rfl⟩)⟩
    · exact ⟨Sum.inl (), fun idx' ↦ edgeCrosses_AF idx' n, ribbonRel_AF_zero n⟩
    · refine ⟨Sum.inr (Sum.inr n), fun idx' ↦ edgeCrosses_AB idx' n,
        RibbonRel.of_par (parRel_def _ _ _ ▸
          ⟨bpA (n + 1), bpB n, bpC n, bpA n, bpUnbracedGraph_fourCycle_Q n, rfl, Sym2.eq_swap⟩)⟩
    · refine ⟨Sum.inr (Sum.inl n), fun idx' ↦ edgeCrosses_BC idx' n,
        RibbonRel.of_par (parRel_def _ _ _ ▸
          ⟨bpB n, bpC n, bpA n, bpA (n + 1), (bpUnbracedGraph_fourCycle_Q n).rot, rfl, rfl⟩)⟩
    · exact ⟨Sum.inr (Sum.inr n), fun idx' ↦ edgeCrosses_AC idx' n, RibbonRel.refl _ _⟩
    · refine ⟨Sum.inl (), fun idx' ↦ edgeCrosses_GB idx' n,
        RibbonRel.trans (RibbonRel.of_par (parRel_def _ _ _ ▸
          ⟨bpB n, bpG n, bpF (n + 1), bpA (n + 1), (bpUnbracedGraph_fourCycle_G n).rot,
            Sym2.eq_swap, Sym2.eq_swap⟩)) (ribbonRel_AF_zero (n + 1))⟩
    · refine ⟨Sum.inr (Sum.inr n), fun idx' ↦ edgeCrosses_GF idx' n,
        RibbonRel.trans
          (e₂ := ⟨s(bpA (n + 1), bpB n),
            bpUnbracedGraph.mem_edgeSet.mpr (bpUnbracedGraph_adj_AB n)⟩)
          (RibbonRel.of_par (parRel_def _ _ _ ▸
            ⟨bpG n, bpF (n + 1), bpA (n + 1), bpB n, (bpUnbracedGraph_fourCycle_G n).rot.rot,
              rfl, rfl⟩))
          (RibbonRel.of_par (parRel_def _ _ _ ▸
            ⟨bpA (n + 1), bpB n, bpC n, bpA n, bpUnbracedGraph_fourCycle_Q n,
              rfl, Sym2.eq_swap⟩))⟩
    · refine ⟨Sum.inr (Sum.inr (n + 1)), fun idx' ↦ edgeCrosses_HA idx' n,
        RibbonRel.of_par (parRel_def _ _ _ ▸
          ⟨bpA n, bpH n, bpC (n + 1), bpA (n + 1), (bpUnbracedGraph_fourCycle_H n).rot,
            Sym2.eq_swap, Sym2.eq_swap⟩)⟩
    · refine ⟨Sum.inr (Sum.inl n), fun idx' ↦ edgeCrosses_HC idx' n,
        RibbonRel.of_par (parRel_def _ _ _ ▸
          ⟨bpH n, bpC (n + 1), bpA (n + 1), bpA n, (bpUnbracedGraph_fourCycle_H n).rot.rot,
            rfl, Sym2.eq_swap⟩)⟩
  rcases h with hd | hd
  · exact hdir u v hd
  · rcases hdir v u hd with ⟨idx, hcross, hrel⟩
    refine ⟨idx, fun idx' ↦ edgeCrosses_symm.trans (hcross idx'), ?_⟩
    have hswap : (⟨s(u, v), bpUnbracedGraph.mem_edgeSet.mpr (Or.inr hd)⟩ :
        bpUnbracedGraph.edgeSet) =
        ⟨s(v, u), bpUnbracedGraph.mem_edgeSet.mpr (Or.inl hd)⟩ := Subtype.ext Sym2.eq_swap
    rwa [hswap]

/-- Every ribbon of `bpUnbracedGraph` is a bipartition edge cut. -/
theorem bpUnbracedGraph_ribbon_isBipartitionEdgeCut (rib : Ribbon bpUnbracedGraph) :
    IsBipartitionEdgeCut bpUnbracedGraph (ribbonEdges bpUnbracedGraph rib) := by
  obtain ⟨⟨e₀_val, he₀⟩, hrib₀⟩ := ribbonOf_surjective bpUnbracedGraph rib
  induction e₀_val using Sym2.ind with | _ u₀ v₀ =>
  have h₀ : bpUnbracedGraph.Adj u₀ v₀ := bpUnbracedGraph.mem_edgeSet.mp he₀
  rcases edge_ribbon_classify h₀ with ⟨idx, _, hrel₀⟩
  have hrib_eq : rib = ribbonOf bpUnbracedGraph (repEdge idx) :=
    hrib₀.symm.trans (ribbonOf_eq_iff.mpr hrel₀)
  rw [isBipartitionEdgeCut_def]
  refine ⟨cutSet idx, cutSet_nonempty idx, cutSet_compl_nonempty idx, fun u v huv ↦ ?_⟩
  rw [mem_ribbonEdges_iff]
  constructor
  · rintro ⟨h', hr⟩
    have hrel : RibbonRel bpUnbracedGraph
        ⟨s(u, v), bpUnbracedGraph.mem_edgeSet.mpr h'⟩ (repEdge idx) :=
      ribbonOf_eq_iff.mp ((ribbonOfAdj_def bpUnbracedGraph h').symm.trans (hr.trans hrib_eq))
    exact (sym2Crosses_mk idx u v).mp
      ((ribbonRel_sym2Crosses_iff idx hrel).mpr (repEdge_crosses idx))
  · intro hcross
    rcases edge_ribbon_classify huv with ⟨idx', huniq, hrel⟩
    have hidx : idx' = idx := ((huniq idx).mp hcross).symm
    subst hidx
    exact ⟨huv, (ribbonOfAdj_def bpUnbracedGraph huv).trans
      ((ribbonOf_eq_iff.mpr hrel).trans hrib_eq.symm)⟩

end RibbonCuts

/-! ### Placement, Continuous Flex, Injectivity, and Braced P-Framework Verification -/

section BracedPPlacement

/-- Explicit continuous 1-parameter family of placements
$\rho_t : \mathbb{N} \times \mathrm{Fin}\,6 \to \mathbb{R}^2$ extending `infCounterPath` to the
parallelogram completion vertices `G_n` and `H_n`. -/
@[nolint defsWithUnderscore]
noncomputable def bpPath (t : ℝ) : ℕ × Fin 6 → EuclideanSpace ℝ (Fin 2)
  | (n, ⟨0, _⟩) => infCounterPath t (vA n)
  | (n, ⟨1, _⟩) => infCounterPath t (vF n)
  | (n, ⟨2, _⟩) => infCounterPath t (vB n)
  | (n, ⟨3, _⟩) => infCounterPath t (vC n)
  | (n, ⟨4, _⟩) => infCounterPath t (vB n) + infCounterPath t (vF (n + 1)) -
      infCounterPath t (vA (n + 1))
  | (n, ⟨5, _⟩) => infCounterPath t (vA n) + infCounterPath t (vC (n + 1)) -
      infCounterPath t (vA (n + 1))

/-- The initial placement $\rho = \rho_0$ of the countably infinite braced P-framework. -/
@[nolint defsWithUnderscore]
noncomputable def bpPlacement : ℕ × Fin 6 → EuclideanSpace ℝ (Fin 2) :=
  bpPath 0

theorem bpPlacement_def : bpPlacement = bpPath 0 := by rfl

theorem bpPath_bpA (t : ℝ) (n : ℕ) : bpPath t (bpA n) = infCounterPath t (vA n) := by rfl
theorem bpPath_bpF (t : ℝ) (n : ℕ) : bpPath t (bpF n) = infCounterPath t (vF n) := by rfl
theorem bpPath_bpB (t : ℝ) (n : ℕ) : bpPath t (bpB n) = infCounterPath t (vB n) := by rfl
theorem bpPath_bpC (t : ℝ) (n : ℕ) : bpPath t (bpC n) = infCounterPath t (vC n) := by rfl

theorem bpPath_bpG (t : ℝ) (n : ℕ) :
    bpPath t (bpG n) =
      infCounterPath t (vB n) + infCounterPath t (vF (n + 1)) -
        infCounterPath t (vA (n + 1)) := by rfl

theorem bpPath_bpH (t : ℝ) (n : ℕ) :
    bpPath t (bpH n) =
      infCounterPath t (vA n) + infCounterPath t (vC (n + 1)) -
        infCounterPath t (vA (n + 1)) := by rfl

theorem bpPath_embed4 (t : ℝ) (v : ℕ × Fin 4) :
    bpPath t (embed4 v) = infCounterPath t v := by
  rcases v with ⟨n, i⟩
  fin_cases i <;> rfl

theorem bpPlacement_embed4 (v : ℕ × Fin 4) :
    bpPlacement (embed4 v) = infCounterPlacement v := by
  rw [bpPlacement_def, infCounterPlacement_def, bpPath_embed4]

private theorem bpPlacement_bpA (n : ℕ) : bpPlacement (bpA n) = spinePos n 0 := by
  rw [bpPlacement_def, bpPath_bpA, infCounterPath_vA]

private theorem bpPlacement_bpF (n : ℕ) : bpPlacement (bpF n) = spinePos n 0 + strutVec := by
  rw [bpPlacement_def, bpPath_bpF, infCounterPath_vF]

private theorem bpPlacement_bpB (n : ℕ) :
    bpPlacement (bpB n) = spinePos (n + 1) 0 + sideLen n • unitVec 0 := by
  rw [bpPlacement_def, bpPath_bpB, infCounterPath_vB]

private theorem bpPlacement_bpC (n : ℕ) :
    bpPlacement (bpC n) = spinePos n 0 + sideLen n • unitVec 0 := by
  rw [bpPlacement_def, bpPath_bpC, infCounterPath_vC, betaAngle_zero, neg_zero]

private theorem bpPlacement_bpG (n : ℕ) :
    bpPlacement (bpG n) = spinePos (n + 1) 0 + sideLen n • unitVec 0 + strutVec := by
  rw [bpPlacement_def, bpPath_bpG, infCounterPath_vB, infCounterPath_vF, infCounterPath_vA]; abel

private theorem bpPlacement_bpH (n : ℕ) :
    bpPlacement (bpH n) = spinePos n 0 + sideLen (n + 1) • unitVec 0 := by
  rw [bpPlacement_def, bpPath_bpH, infCounterPath_vA, infCounterPath_vC, infCounterPath_vA,
    betaAngle_zero, neg_zero]; abel

private theorem spinePos_zero_sub_succ (n : ℕ) :
    spinePos n 0 - spinePos (n + 1) 0 = (2 : ℝ) • unitVec baseAngle := by
  rw [spinePos_zero, spinePos_zero]
  apply fin2_ext <;>
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one] <;> ring

theorem continuous_bpPath : Continuous bpPath := by
  have hcomp : ∀ v : ℕ × Fin 4, Continuous (fun t : ℝ ↦ infCounterPath t v) := fun v ↦
    (continuous_apply v).comp continuous_infCounterPath
  rw [continuous_pi_iff]
  rintro ⟨n, i⟩
  match i with
  | ⟨0, _⟩ => exact hcomp (vA n)
  | ⟨1, _⟩ => exact hcomp (vF n)
  | ⟨2, _⟩ => exact hcomp (vB n)
  | ⟨3, _⟩ => exact hcomp (vC n)
  | ⟨4, _⟩ => exact ((hcomp (vB n)).add (hcomp (vF (n + 1)))).sub (hcomp (vA (n + 1)))
  | ⟨5, _⟩ => exact ((hcomp (vA n)).add (hcomp (vC (n + 1)))).sub (hcomp (vA (n + 1)))

/-- Linear separating functional $L(p) = p_0 \sin c_0 - p_1 \cos c_0$. -/
private noncomputable def bpSepFunc (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p 0 * Real.sin baseAngle - p 1 * Real.cos baseAngle

private theorem bpSepFunc_bpA (n : ℕ) : bpSepFunc (bpPlacement (bpA n)) = 0 := by
  simp only [bpSepFunc, bpPlacement_bpA, spinePos_zero, PiLp.smul_apply, smul_eq_mul,
    unitVec_zero, unitVec_one]; ring

private theorem bpSepFunc_bpF (n : ℕ) :
    bpSepFunc (bpPlacement (bpF n)) = 3 * Real.cos baseAngle := by
  simp only [bpSepFunc, bpPlacement_bpF, spinePos_zero, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, unitVec_zero, unitVec_one, strutVec_zero, strutVec_one]; ring

private theorem bpSepFunc_bpB (n : ℕ) :
    bpSepFunc (bpPlacement (bpB n)) = sideLen n * Real.sin baseAngle := by
  simp only [bpSepFunc, bpPlacement_bpB, spinePos_zero, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, unitVec_zero, unitVec_one, Real.cos_zero, Real.sin_zero]; ring

private theorem bpSepFunc_bpC (n : ℕ) :
    bpSepFunc (bpPlacement (bpC n)) = sideLen n * Real.sin baseAngle := by
  simp only [bpSepFunc, bpPlacement_bpC, spinePos_zero, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, unitVec_zero, unitVec_one, Real.cos_zero, Real.sin_zero]; ring

private theorem bpSepFunc_bpG (n : ℕ) :
    bpSepFunc (bpPlacement (bpG n)) =
      3 * Real.cos baseAngle + sideLen n * Real.sin baseAngle := by
  simp only [bpSepFunc, bpPlacement_bpG, spinePos_zero, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, unitVec_zero, unitVec_one, strutVec_zero, strutVec_one,
    Real.cos_zero, Real.sin_zero]; ring

private theorem bpSepFunc_bpH (n : ℕ) :
    bpSepFunc (bpPlacement (bpH n)) = sideLen (n + 1) * Real.sin baseAngle := by
  simp only [bpSepFunc, bpPlacement_bpH, spinePos_zero, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, unitVec_zero, unitVec_one, Real.cos_zero, Real.sin_zero]; ring

/-- `bpPlacement` is injective on `ℕ × Fin 6`. -/
theorem bpPlacement_injective : Function.Injective bpPlacement := by
  have hsin := sin_baseAngle_pos
  have hsin_le := sin_baseAngle_le
  have hcos := cos_baseAngle_gt
  have hprod_pos : ∀ k, 0 < sideLen k * Real.sin baseAngle :=
    fun k ↦ mul_pos (sideLen_pos k) hsin
  have hprod_lt_F : ∀ k, sideLen k * Real.sin baseAngle < 3 * Real.cos baseAngle := by
    intro k
    have hle : sideLen k * Real.sin baseAngle ≤ 1 * (1 / 20) :=
      mul_le_mul (sideLen_le k) hsin_le hsin.le zero_le_one
    linarith
  have hBC_ne : ∀ n m, bpPlacement (bpB n) ≠ bpPlacement (bpC m) := by
    intro n m hEq
    have hx := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hEq
    have hy := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hEq
    simp only [bpPlacement_bpB, bpPlacement_bpC, spinePos_zero, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, unitVec_zero, unitVec_one, Real.cos_zero, Real.sin_zero] at hx hy
    have hm : m = n + 1 := (Nat.cast_injective (by nlinarith : ((n + 1 : ℕ) : ℝ) = m)).symm
    subst hm
    exact sideLen_ne_succ n (by linarith)
  have hBH_ne : ∀ n m, bpPlacement (bpB n) ≠ bpPlacement (bpH m) := by
    intro n m hEq
    have hx := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hEq
    have hy := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hEq
    simp only [bpPlacement_bpB, bpPlacement_bpH, spinePos_zero, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, unitVec_zero, unitVec_one, Real.cos_zero, Real.sin_zero] at hx hy
    have hm : m = n + 1 := (Nat.cast_injective (by nlinarith : ((n + 1 : ℕ) : ℝ) = m)).symm
    subst hm
    exact sideLen_ne_add_two n (by linarith)
  have hCH_ne : ∀ n m, bpPlacement (bpC n) ≠ bpPlacement (bpH m) := by
    intro n m hEq
    have hx := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hEq
    have hy := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hEq
    simp only [bpPlacement_bpC, bpPlacement_bpH, spinePos_zero, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, unitVec_zero, unitVec_one, Real.cos_zero, Real.sin_zero] at hx hy
    have hm : n = m := Nat.cast_injective (by nlinarith : (n : ℝ) = m)
    subst hm
    exact sideLen_ne_succ n (by linarith)
  have hAux : ∀ (n m : ℕ) (i j : Fin 6), i ≤ j →
      bpPlacement (n, i) = bpPlacement (m, j) → (n, i) = (m, j) := by
    intro n m i j hij hEq
    have hsep := congrArg bpSepFunc hEq
    have hy := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hEq
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      change bpPlacement (bpA n) 1 = bpPlacement (bpA m) 1 at hy
      simp only [bpPlacement_bpA, spinePos_zero, PiLp.smul_apply, smul_eq_mul, unitVec_one] at hy
      exact Prod.ext (Nat.cast_injective (by nlinarith : (n : ℝ) = m)) rfl
    | ⟨0, _⟩, ⟨1, _⟩ =>
      change bpSepFunc (bpPlacement (bpA n)) = bpSepFunc (bpPlacement (bpF m)) at hsep
      rw [bpSepFunc_bpA, bpSepFunc_bpF] at hsep; linarith
    | ⟨0, _⟩, ⟨2, _⟩ =>
      change bpSepFunc (bpPlacement (bpA n)) = bpSepFunc (bpPlacement (bpB m)) at hsep
      rw [bpSepFunc_bpA, bpSepFunc_bpB] at hsep; linarith [hprod_pos m]
    | ⟨0, _⟩, ⟨3, _⟩ =>
      change bpSepFunc (bpPlacement (bpA n)) = bpSepFunc (bpPlacement (bpC m)) at hsep
      rw [bpSepFunc_bpA, bpSepFunc_bpC] at hsep; linarith [hprod_pos m]
    | ⟨0, _⟩, ⟨4, _⟩ =>
      change bpSepFunc (bpPlacement (bpA n)) = bpSepFunc (bpPlacement (bpG m)) at hsep
      rw [bpSepFunc_bpA, bpSepFunc_bpG] at hsep; linarith [hprod_pos m]
    | ⟨0, _⟩, ⟨5, _⟩ =>
      change bpSepFunc (bpPlacement (bpA n)) = bpSepFunc (bpPlacement (bpH m)) at hsep
      rw [bpSepFunc_bpA, bpSepFunc_bpH] at hsep; linarith [hprod_pos (m + 1)]
    | ⟨1, _⟩, ⟨1, _⟩ =>
      change bpPlacement (bpF n) 1 = bpPlacement (bpF m) 1 at hy
      simp only [bpPlacement_bpF, spinePos_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        unitVec_one, strutVec_one] at hy
      exact Prod.ext (Nat.cast_injective (by nlinarith : (n : ℝ) = m)) rfl
    | ⟨1, _⟩, ⟨2, _⟩ =>
      change bpSepFunc (bpPlacement (bpF n)) = bpSepFunc (bpPlacement (bpB m)) at hsep
      rw [bpSepFunc_bpF, bpSepFunc_bpB] at hsep; linarith [hprod_lt_F m]
    | ⟨1, _⟩, ⟨3, _⟩ =>
      change bpSepFunc (bpPlacement (bpF n)) = bpSepFunc (bpPlacement (bpC m)) at hsep
      rw [bpSepFunc_bpF, bpSepFunc_bpC] at hsep; linarith [hprod_lt_F m]
    | ⟨1, _⟩, ⟨4, _⟩ =>
      change bpSepFunc (bpPlacement (bpF n)) = bpSepFunc (bpPlacement (bpG m)) at hsep
      rw [bpSepFunc_bpF, bpSepFunc_bpG] at hsep; linarith [hprod_pos m]
    | ⟨1, _⟩, ⟨5, _⟩ =>
      change bpSepFunc (bpPlacement (bpF n)) = bpSepFunc (bpPlacement (bpH m)) at hsep
      rw [bpSepFunc_bpF, bpSepFunc_bpH] at hsep; linarith [hprod_lt_F (m + 1)]
    | ⟨2, _⟩, ⟨2, _⟩ =>
      change bpPlacement (bpB n) 1 = bpPlacement (bpB m) 1 at hy
      simp only [bpPlacement_bpB, spinePos_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        unitVec_one, Real.sin_zero] at hy
      have hnm : ((n + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by nlinarith
      exact Prod.ext (Nat.succ.inj (Nat.cast_injective hnm)) rfl
    | ⟨2, _⟩, ⟨3, _⟩ => exact (hBC_ne n m hEq).elim
    | ⟨2, _⟩, ⟨4, _⟩ =>
      change bpSepFunc (bpPlacement (bpB n)) = bpSepFunc (bpPlacement (bpG m)) at hsep
      rw [bpSepFunc_bpB, bpSepFunc_bpG] at hsep; linarith [hprod_lt_F n, hprod_pos m]
    | ⟨2, _⟩, ⟨5, _⟩ => exact (hBH_ne n m hEq).elim
    | ⟨3, _⟩, ⟨3, _⟩ =>
      change bpPlacement (bpC n) 1 = bpPlacement (bpC m) 1 at hy
      simp only [bpPlacement_bpC, spinePos_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        unitVec_one, Real.sin_zero] at hy
      exact Prod.ext (Nat.cast_injective (by nlinarith : (n : ℝ) = m)) rfl
    | ⟨3, _⟩, ⟨4, _⟩ =>
      change bpSepFunc (bpPlacement (bpC n)) = bpSepFunc (bpPlacement (bpG m)) at hsep
      rw [bpSepFunc_bpC, bpSepFunc_bpG] at hsep; linarith [hprod_lt_F n, hprod_pos m]
    | ⟨3, _⟩, ⟨5, _⟩ => exact (hCH_ne n m hEq).elim
    | ⟨4, _⟩, ⟨4, _⟩ =>
      change bpPlacement (bpG n) 1 = bpPlacement (bpG m) 1 at hy
      simp only [bpPlacement_bpG, spinePos_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        unitVec_one, strutVec_one, Real.sin_zero] at hy
      have hnm : ((n + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by nlinarith
      exact Prod.ext (Nat.succ.inj (Nat.cast_injective hnm)) rfl
    | ⟨4, _⟩, ⟨5, _⟩ =>
      change bpSepFunc (bpPlacement (bpG n)) = bpSepFunc (bpPlacement (bpH m)) at hsep
      rw [bpSepFunc_bpG, bpSepFunc_bpH] at hsep; linarith [hprod_lt_F (m + 1), hprod_pos n]
    | ⟨5, _⟩, ⟨5, _⟩ =>
      change bpPlacement (bpH n) 1 = bpPlacement (bpH m) 1 at hy
      simp only [bpPlacement_bpH, spinePos_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        unitVec_one, Real.sin_zero] at hy
      exact Prod.ext (Nat.cast_injective (by nlinarith : (n : ℝ) = m)) rfl
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ |
      ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ |
      ⟨4, _⟩, ⟨0, _⟩ | ⟨4, _⟩, ⟨1, _⟩ | ⟨4, _⟩, ⟨2, _⟩ | ⟨4, _⟩, ⟨3, _⟩ |
      ⟨5, _⟩, ⟨0, _⟩ | ⟨5, _⟩, ⟨1, _⟩ | ⟨5, _⟩, ⟨2, _⟩ | ⟨5, _⟩, ⟨3, _⟩ |
      ⟨5, _⟩, ⟨4, _⟩ => simp at hij
  rintro ⟨n, i⟩ ⟨m, j⟩ hEq
  rcases le_total i j with hij | hji
  · exact hAux n m i j hij hEq
  · exact (hAux m n j i hji hEq.symm).symm

private theorem isNonDegenerateParallelogram_rev_bp {V : Type*}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} {u v w z : V}
    (h : IsNonDegenerateParallelogram ρ u v w z) :
    IsNonDegenerateParallelogram ρ u z w v := by
  have hother := h.other_sides
  rw [isNonDegenerateParallelogram_def] at h ⊢
  refine ⟨hother.symm, ?_⟩
  rw [det2_swap]
  exact neg_ne_zero.mpr h.2

/-- Every 4-cycle in `bpUnbracedGraph` forms a non-degenerate parallelogram under `bpPlacement`. -/
theorem bpPlacement_parallelograms {u v w z : ℕ × Fin 6}
    (h4 : IsFourCycle bpUnbracedGraph u v w z) :
    IsNonDegenerateParallelogram bpPlacement u v w z := by
  have hsin := sin_baseAngle_pos
  have hcos := cos_baseAngle_gt
  refine bpUnbracedGraph_fourCycle_elim
    (P := fun a b c d ↦ IsNonDegenerateParallelogram bpPlacement a b c d)
    IsNonDegenerateParallelogram.rot isNonDegenerateParallelogram_rev_bp
    ?_ ?_ ?_ ?_ h4
  · intro n
    rw [isNonDegenerateParallelogram_def]
    have h1 : bpPlacement (bpA (n + 1)) - bpPlacement (bpA n) =
        -((2 : ℝ) • unitVec baseAngle) := by
      rw [bpPlacement_bpA, bpPlacement_bpA, ← neg_sub, spinePos_zero_sub_succ]
    have h2 : bpPlacement (bpF (n + 1)) - bpPlacement (bpF n) =
        -((2 : ℝ) • unitVec baseAngle) := by
      rw [bpPlacement_bpF, bpPlacement_bpF, add_sub_add_right_eq_sub, ← neg_sub,
        spinePos_zero_sub_succ]
    have h3 : bpPlacement (bpF n) - bpPlacement (bpA n) = strutVec := by
      rw [bpPlacement_bpF, bpPlacement_bpA]; abel
    refine ⟨h1.trans h2.symm, ?_⟩
    rw [h1, h3, det2_neg_left, det2_smul_left, det2_def, unitVec_zero, unitVec_one,
      strutVec_zero, strutVec_one]
    nlinarith
  · intro n
    rw [isNonDegenerateParallelogram_def]
    have h1 : bpPlacement (bpB n) - bpPlacement (bpA (n + 1)) = sideLen n • unitVec 0 := by
      rw [bpPlacement_bpB, bpPlacement_bpA]; abel
    have h2 : bpPlacement (bpC n) - bpPlacement (bpA n) = sideLen n • unitVec 0 := by
      rw [bpPlacement_bpC, bpPlacement_bpA]; abel
    have h3 : bpPlacement (bpA n) - bpPlacement (bpA (n + 1)) = (2 : ℝ) • unitVec baseAngle := by
      rw [bpPlacement_bpA, bpPlacement_bpA, spinePos_zero_sub_succ]
    refine ⟨h1.trans h2.symm, ?_⟩
    rw [h1, h3, det2_smul_left, det2_smul_right, det2_def, unitVec_zero, unitVec_one,
      unitVec_zero, unitVec_one, Real.cos_zero, Real.sin_zero]
    have hr := sideLen_pos n; nlinarith
  · intro n
    rw [isNonDegenerateParallelogram_def]
    have h1 : bpPlacement (bpB n) - bpPlacement (bpA (n + 1)) = sideLen n • unitVec 0 := by
      rw [bpPlacement_bpB, bpPlacement_bpA]; abel
    have h2 : bpPlacement (bpG n) - bpPlacement (bpF (n + 1)) = sideLen n • unitVec 0 := by
      rw [bpPlacement_bpG, bpPlacement_bpF]; abel
    have h3 : bpPlacement (bpF (n + 1)) - bpPlacement (bpA (n + 1)) = strutVec := by
      rw [bpPlacement_bpF, bpPlacement_bpA]; abel
    refine ⟨h1.trans h2.symm, ?_⟩
    rw [h1, h3, det2_smul_left, det2_def, unitVec_zero, unitVec_one, Real.cos_zero, Real.sin_zero,
      strutVec_zero, strutVec_one]
    have hr := sideLen_pos n; nlinarith
  · intro n
    rw [isNonDegenerateParallelogram_def]
    have h1 : bpPlacement (bpA n) - bpPlacement (bpA (n + 1)) = (2 : ℝ) • unitVec baseAngle := by
      rw [bpPlacement_bpA, bpPlacement_bpA, spinePos_zero_sub_succ]
    have h2 : bpPlacement (bpH n) - bpPlacement (bpC (n + 1)) = (2 : ℝ) • unitVec baseAngle := by
      rw [bpPlacement_bpH, bpPlacement_bpC, add_sub_add_right_eq_sub, spinePos_zero_sub_succ]
    have h3 : bpPlacement (bpC (n + 1)) - bpPlacement (bpA (n + 1)) =
        sideLen (n + 1) • unitVec 0 := by
      rw [bpPlacement_bpC, bpPlacement_bpA]; abel
    refine ⟨h1.trans h2.symm, ?_⟩
    rw [h1, h3, det2_smul_left, det2_smul_right, det2_def, unitVec_zero, unitVec_one,
      unitVec_zero, unitVec_one, Real.cos_zero, Real.sin_zero]
    have hr := sideLen_pos (n + 1); nlinarith

/-- `(bpUnbracedGraph, bpPlacement)` is an unbraced P-framework. -/
theorem bpUnbracedGraph_isPFramework : IsPFramework bpUnbracedGraph bpPlacement := by
  rw [isPFramework_def, isParallelogramPlacement_def]
  exact ⟨bpUnbracedGraph_connected,
    ⟨bpPlacement_injective, fun _ _ _ _ h ↦
      bpPlacement_parallelograms (isInducedFourCycle_def _ _ _ _ _ ▸ h).1⟩,
    bpUnbracedGraph_ribbon_isBipartitionEdgeCut⟩

/-- `(bpBracedGraph, bpUnbracedGraph, bpPlacement)` is a braced P-framework. -/
theorem bpBracedGraph_isBracedPFramework :
    IsBracedPFramework bpBracedGraph bpUnbracedGraph bpPlacement := by
  rw [isBracedPFramework_def]
  refine ⟨bpUnbracedGraph_isPFramework, bpUnbracedGraph_le_bpBracedGraph, ?_, ?_, ?_⟩
  · refine ⟨s(bpB 0, bpF 1), bpBracedGraph.mem_edgeSet.mpr (bpBracedGraph_adj_BF 0), ?_⟩
    rw [SimpleGraph.mem_edgeSet, adj_bpB_iff]
    rintro (h | h | h) <;> simp [bpA, bpF, bpC, bpG] at h
  · exact ⟨s(bpA 0, bpA 1), bpUnbracedGraph.mem_edgeSet.mpr (bpUnbracedGraph_adj_AA 0)⟩
  · intro u v huv hnot
    rcases huv with hu | hb | hb
    · exact (hnot hu).elim
    · rcases hb with ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩
      · exact ⟨bpA (n + 1), bpG n, (bpUnbracedGraph_fourCycle_G n).rot.rev⟩
      · exact ⟨bpA (n + 1), bpH n, (bpUnbracedGraph_fourCycle_H n).rot.rev⟩
    · rcases hb with ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩
      · exact ⟨bpA (n + 1), bpG n, (bpUnbracedGraph_fourCycle_G n).rot.rot.rot⟩
      · exact ⟨bpA (n + 1), bpH n, (bpUnbracedGraph_fourCycle_H n).rot.rot.rot⟩

end BracedPPlacement

/-! ### Single Angle-Preserving Class, Continuous Flexibility, and Infinitesimal Rigidity -/

section CounterexampleResults

private theorem embed4_adj {u v : ℕ × Fin 4} (h : infCounterGraph.Adj u v) :
    bpBracedGraph.Adj (embed4 u) (embed4 v) := by
  rcases u with ⟨n, i⟩
  match i with
  | ⟨0, _⟩ =>
    change infCounterGraph.Adj (vA n) v at h
    rw [adj_vA_iff] at h
    rcases h with rfl | ⟨hn, rfl⟩ | rfl | ⟨hn, rfl⟩ | rfl | rfl
    · exact bpUnbracedGraph_le_bpBracedGraph (bpUnbracedGraph_adj_AA n)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simpa [embed4_vA] using
        bpUnbracedGraph_le_bpBracedGraph (bpUnbracedGraph_adj_AA k).symm
    · exact bpUnbracedGraph_le_bpBracedGraph (bpUnbracedGraph_adj_AF n)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simpa [embed4_vA, embed4_vB] using
        bpUnbracedGraph_le_bpBracedGraph (bpUnbracedGraph_adj_AB k)
    · exact bpUnbracedGraph_le_bpBracedGraph (bpUnbracedGraph_adj_AC n)
    · exact bpBracedGraph_adj_AC_next n
  | ⟨1, _⟩ =>
    change infCounterGraph.Adj (vF n) v at h
    rw [adj_vF_iff] at h
    rcases h with rfl | ⟨hn, rfl⟩ | rfl | ⟨hn, rfl⟩
    · exact bpUnbracedGraph_le_bpBracedGraph (bpUnbracedGraph_adj_FF n)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simpa [embed4_vF] using
        bpUnbracedGraph_le_bpBracedGraph (bpUnbracedGraph_adj_FF k).symm
    · exact bpUnbracedGraph_le_bpBracedGraph (bpUnbracedGraph_adj_AF n).symm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simpa [embed4_vF, embed4_vB] using (bpBracedGraph_adj_BF k).symm
  | ⟨2, _⟩ =>
    change infCounterGraph.Adj (vB n) v at h
    rw [adj_vB_iff] at h
    rcases h with rfl | rfl | rfl
    · exact bpUnbracedGraph_le_bpBracedGraph (bpUnbracedGraph_adj_AB n).symm
    · exact bpBracedGraph_adj_BF n
    · exact bpUnbracedGraph_le_bpBracedGraph (bpUnbracedGraph_adj_BC n)
  | ⟨3, _⟩ =>
    change infCounterGraph.Adj (vC n) v at h
    rw [adj_vC_iff] at h
    rcases h with rfl | rfl | ⟨hn, rfl⟩
    · exact bpUnbracedGraph_le_bpBracedGraph (bpUnbracedGraph_adj_BC n).symm
    · exact bpUnbracedGraph_le_bpBracedGraph (bpUnbracedGraph_adj_AC n).symm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simpa [embed4_vC, embed4_vA] using (bpBracedGraph_adj_AC_next k).symm

private def embed4Edge (e : infCounterGraph.edgeSet) : bpBracedGraph.edgeSet :=
  ⟨Sym2.map embed4 e.1, by
    rcases e with ⟨e_val, he⟩
    induction e_val using Sym2.ind with | _ u v =>
    exact bpBracedGraph.mem_edgeSet.mpr (embed4_adj (infCounterGraph.mem_edgeSet.mp he))⟩

private theorem embed4Edge_apRel {e₁ e₂ : infCounterGraph.edgeSet}
    (h : APRel infCounterGraph e₁ e₂) :
    APRel bpBracedGraph (embed4Edge e₁) (embed4Edge e₂) := by
  rw [apRel_def] at h
  induction h with
  | refl => exact APRel.refl _ _
  | tail _ hstep ih =>
    refine ih.trans ?_
    rcases hstep with htri | hpar
    · rcases (triRel_def infCounterGraph _ _ ▸ htri) with ⟨u, v, w, h3, h1, h2⟩
      have h3' := isThreeCycle_def infCounterGraph u v w ▸ h3
      have h3b : IsThreeCycle bpBracedGraph (embed4 u) (embed4 v) (embed4 w) :=
        isThreeCycle_def bpBracedGraph _ _ _ ▸
          ⟨embed4_adj h3'.1, embed4_adj h3'.2.1, embed4_adj h3'.2.2⟩
      have hmap : ∀ {e : infCounterGraph.edgeSet},
          (e.1 = s(u, v) ∨ e.1 = s(v, w) ∨ e.1 = s(w, u)) →
          ((embed4Edge e).1 = s(embed4 u, embed4 v) ∨
            (embed4Edge e).1 = s(embed4 v, embed4 w) ∨
            (embed4Edge e).1 = s(embed4 w, embed4 u)) := by
        intro e he
        rcases he with h' | h' | h'
        · exact Or.inl (by simp [embed4Edge, h'])
        · exact Or.inr (Or.inl (by simp [embed4Edge, h']))
        · exact Or.inr (Or.inr (by simp [embed4Edge, h']))
      exact APRel.of_tri (triRel_def bpBracedGraph _ _ ▸
        ⟨embed4 u, embed4 v, embed4 w, h3b, hmap h1, hmap h2⟩)
    · rcases (parRel_def infCounterGraph _ _ ▸ hpar) with ⟨u, v, w, z, h4, h1, h2⟩
      have h4' := isFourCycle_def infCounterGraph u v w z ▸ h4
      have h4b : IsFourCycle bpBracedGraph (embed4 u) (embed4 v) (embed4 w) (embed4 z) :=
        isFourCycle_def bpBracedGraph _ _ _ _ ▸
          ⟨embed4_injective.ne h4'.1, embed4_injective.ne h4'.2.1, embed4_adj h4'.2.2.1,
            embed4_adj h4'.2.2.2.1, embed4_adj h4'.2.2.2.2.1, embed4_adj h4'.2.2.2.2.2⟩
      exact APRel.of_par (parRel_def bpBracedGraph _ _ ▸
        ⟨embed4 u, embed4 v, embed4 w, embed4 z, h4b,
          by simp [embed4Edge, h1], by simp [embed4Edge, h2]⟩)

/-- `bpBracedGraph` has exactly one angle-preserving class. -/
theorem subsingleton_apClass_bpBracedGraph : Subsingleton (APClass bpBracedGraph) := by
  let e₀ : infCounterGraph.edgeSet :=
    ⟨s(vA 0, vF 0), infCounterGraph.mem_edgeSet.mpr (infCounterGraph_adj_AF 0)⟩
  let r₀ : APClass bpBracedGraph := apClassOf bpBracedGraph (embed4Edge e₀)
  have hSub := subsingleton_apClass_infCounterGraph
  have hembed : ∀ {u v : ℕ × Fin 4} (h : infCounterGraph.Adj u v),
      apClassOfAdj bpBracedGraph (embed4_adj h) = r₀ := by
    intro u v h
    have hrel : APRel infCounterGraph ⟨s(u, v), infCounterGraph.mem_edgeSet.mpr h⟩ e₀ :=
      apClassOf_eq_iff.mp (Subsingleton.elim _ _)
    rw [apClassOfAdj_def]
    exact apClassOf_eq_iff.mpr (embed4Edge_apRel hrel)
  have hFourMono : ∀ {a b c d : ℕ × Fin 6}, IsFourCycle bpUnbracedGraph a b c d →
      IsFourCycle bpBracedGraph a b c d := by
    intro a b c d h4
    have h4' := isFourCycle_def bpUnbracedGraph a b c d ▸ h4
    exact isFourCycle_def bpBracedGraph a b c d ▸
      ⟨h4'.1, h4'.2.1, bpUnbracedGraph_le_bpBracedGraph h4'.2.2.1,
        bpUnbracedGraph_le_bpBracedGraph h4'.2.2.2.1,
        bpUnbracedGraph_le_bpBracedGraph h4'.2.2.2.2.1,
        bpUnbracedGraph_le_bpBracedGraph h4'.2.2.2.2.2⟩
  have hdir_unbraced : ∀ a b : ℕ × Fin 6, (hd : bpUnbracedDir a b) →
      apClassOfAdj bpBracedGraph (bpUnbracedGraph_le_bpBracedGraph (Or.inl hd)) = r₀ := by
    intro a b hd
    rcases hd with ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ |
      ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ |
      ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩
    · exact hembed (infCounterGraph_adj_AA n)
    · exact hembed (infCounterGraph_adj_FF n)
    · exact hembed (infCounterGraph_adj_AF n)
    · exact hembed (infCounterGraph_adj_AB n)
    · exact hembed (infCounterGraph_adj_BC n)
    · exact hembed (infCounterGraph_adj_AC n)
    · rw [← hembed (infCounterGraph_adj_AF (n + 1)), apClassOfAdj_eq_iff]
      exact APRel.of_par (parRel_def _ _ _ ▸
        ⟨bpB n, bpG n, bpF (n + 1), bpA (n + 1),
          hFourMono (bpUnbracedGraph_fourCycle_G n).rot, Sym2.eq_swap, Sym2.eq_swap⟩)
    · rw [← hembed (infCounterGraph_adj_AB n), apClassOfAdj_eq_iff]
      exact APRel.of_par (parRel_def _ _ _ ▸
        ⟨bpG n, bpF (n + 1), bpA (n + 1), bpB n,
          hFourMono (bpUnbracedGraph_fourCycle_G n).rot.rot, rfl, rfl⟩)
    · rw [← hembed (infCounterGraph_adj_AC (n + 1)), apClassOfAdj_eq_iff]
      exact APRel.of_par (parRel_def _ _ _ ▸
        ⟨bpA n, bpH n, bpC (n + 1), bpA (n + 1),
          hFourMono (bpUnbracedGraph_fourCycle_H n).rot, Sym2.eq_swap, Sym2.eq_swap⟩)
    · rw [← hembed (infCounterGraph_adj_AA n), apClassOfAdj_eq_iff]
      exact APRel.of_par (parRel_def _ _ _ ▸
        ⟨bpH n, bpC (n + 1), bpA (n + 1), bpA n,
          hFourMono (bpUnbracedGraph_fourCycle_H n).rot.rot, rfl, Sym2.eq_swap⟩)
  have hdir_brace : ∀ a b : ℕ × Fin 6, (hb : bpBraceDir a b) →
      apClassOfAdj bpBracedGraph (Or.inr (Or.inl hb)) = r₀ := by
    intro a b hb
    rcases hb with ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩
    · exact hembed (infCounterGraph_adj_BF n)
    · exact hembed (infCounterGraph_adj_AC_next n)
  have hall : ∀ e : bpBracedGraph.edgeSet, apClassOf bpBracedGraph e = r₀ := by
    rintro ⟨e_val, he⟩
    induction e_val using Sym2.ind with | _ u v =>
    rcases bpBracedGraph.mem_edgeSet.mp he with (hd | hd) | hb | hb
    · rw [← apClassOfAdj_def bpBracedGraph (bpUnbracedGraph_le_bpBracedGraph (Or.inl hd))]
      exact hdir_unbraced u v hd
    · rw [show (⟨s(u, v), he⟩ : bpBracedGraph.edgeSet) =
          ⟨s(v, u), bpBracedGraph.mem_edgeSet.mpr (bpUnbracedGraph_le_bpBracedGraph (Or.inl hd))⟩
        from Subtype.ext Sym2.eq_swap, ← apClassOfAdj_def]
      exact hdir_unbraced v u hd
    · rw [← apClassOfAdj_def bpBracedGraph (Or.inr (Or.inl hb))]
      exact hdir_brace u v hb
    · rw [show (⟨s(u, v), he⟩ : bpBracedGraph.edgeSet) =
          ⟨s(v, u), bpBracedGraph.mem_edgeSet.mpr (Or.inr (Or.inl hb))⟩
        from Subtype.ext Sym2.eq_swap, ← apClassOfAdj_def]
      exact hdir_brace v u hb
  refine ⟨fun r₁ r₂ ↦ ?_⟩
  obtain ⟨e₁, rfl⟩ := apClassOf_surjective bpBracedGraph r₁
  obtain ⟨e₂, rfl⟩ := apClassOf_surjective bpBracedGraph r₂
  rw [hall e₁, hall e₂]

/-- Edge length preservation of `bpBracedGraph` along `bpPath t` for all $t \in [0, 1)$. -/
theorem bpPath_equivalent {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    EuclideanGeometry.AreFrameworkEquivalent bpBracedGraph bpPlacement (bpPath t) := by
  have heq4 := infCounterPath_equivalent ht
  have hEmbedEq : ∀ {a b : ℕ × Fin 4}, infCounterGraph.Adj a b →
      ‖bpPlacement (embed4 a) - bpPlacement (embed4 b)‖ =
        ‖bpPath t (embed4 a) - bpPath t (embed4 b)‖ := fun hab ↦ by
    rw [bpPlacement_embed4, bpPlacement_embed4, bpPath_embed4, bpPath_embed4]
    exact heq4 hab
  have hdir_unbraced : ∀ a b : ℕ × Fin 6, bpUnbracedDir a b →
      ‖bpPlacement a - bpPlacement b‖ = ‖bpPath t a - bpPath t b‖ := by
    intro a b hd
    rcases hd with ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ |
      ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ |
      ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩
    · simpa only [embed4_vA] using hEmbedEq (infCounterGraph_adj_AA n)
    · simpa only [embed4_vF] using hEmbedEq (infCounterGraph_adj_FF n)
    · simpa only [embed4_vA, embed4_vF] using hEmbedEq (infCounterGraph_adj_AF n)
    · simpa only [embed4_vA, embed4_vB] using hEmbedEq (infCounterGraph_adj_AB n)
    · simpa only [embed4_vB, embed4_vC] using hEmbedEq (infCounterGraph_adj_BC n)
    · simpa only [embed4_vA, embed4_vC] using hEmbedEq (infCounterGraph_adj_AC n)
    · have hsub : ∀ s : ℝ, bpPath s (bpG n) - bpPath s (bpB n) =
          infCounterPath s (vF (n + 1)) - infCounterPath s (vA (n + 1)) := fun s ↦ by
        simp only [bpPath_bpG, bpPath_bpB]; abel
      rw [bpPlacement_def, hsub 0, hsub t]
      simpa only [infCounterPlacement_def] using heq4 (infCounterGraph_adj_AF (n + 1)).symm
    · have hsub : ∀ s : ℝ, bpPath s (bpG n) - bpPath s (bpF (n + 1)) =
          infCounterPath s (vB n) - infCounterPath s (vA (n + 1)) := fun s ↦ by
        simp only [bpPath_bpG, bpPath_bpF]; abel
      rw [bpPlacement_def, hsub 0, hsub t]
      simpa only [infCounterPlacement_def] using heq4 (infCounterGraph_adj_AB n).symm
    · have hsub : ∀ s : ℝ, bpPath s (bpH n) - bpPath s (bpA n) =
          infCounterPath s (vC (n + 1)) - infCounterPath s (vA (n + 1)) := fun s ↦ by
        simp only [bpPath_bpH, bpPath_bpA]; abel
      rw [bpPlacement_def, hsub 0, hsub t]
      simpa only [infCounterPlacement_def] using heq4 (infCounterGraph_adj_AC (n + 1)).symm
    · have hsub : ∀ s : ℝ, bpPath s (bpH n) - bpPath s (bpC (n + 1)) =
          infCounterPath s (vA n) - infCounterPath s (vA (n + 1)) := fun s ↦ by
        simp only [bpPath_bpH, bpPath_bpC]; abel
      rw [bpPlacement_def, hsub 0, hsub t]
      simpa only [infCounterPlacement_def] using heq4 (infCounterGraph_adj_AA n)
  have hdir_brace : ∀ a b : ℕ × Fin 6, bpBraceDir a b →
      ‖bpPlacement a - bpPlacement b‖ = ‖bpPath t a - bpPath t b‖ := by
    intro a b hb
    rcases hb with ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩
    · simpa only [embed4_vB, embed4_vF] using hEmbedEq (infCounterGraph_adj_BF n)
    · simpa only [embed4_vA, embed4_vC] using hEmbedEq (infCounterGraph_adj_AC_next n)
  intro u v huv
  rcases huv with (hd | hd) | hb | hb
  · exact hdir_unbraced u v hd
  · rw [norm_sub_rev, norm_sub_rev (bpPath t u)]; exact hdir_unbraced v u hd
  · exact hdir_brace u v hb
  · rw [norm_sub_rev, norm_sub_rev (bpPath t u)]; exact hdir_brace v u hb

/-- For every $t \in (0, 1)$, `bpPath t` is not congruent to `bpPlacement`. -/
theorem bpPath_not_congruent {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ¬EuclideanGeometry.AreFrameworkCongruent bpPlacement (bpPath t) := by
  intro hcong
  refine infCounterPath_not_congruent ht
    (EuclideanGeometry.areFrameworkCongruent_iff.mpr fun u v ↦ ?_)
  have h := EuclideanGeometry.areFrameworkCongruent_iff.mp hcong (embed4 u) (embed4 v)
  simpa only [bpPlacement_embed4, bpPath_embed4] using h

/-- The braced P-framework `(bpBracedGraph, bpPlacement)` is continuously flexible on `[0, 1)`. -/
theorem bpBracedGraph_flexible : IsFlexible bpBracedGraph bpPlacement := by
  let f : ContinuousFlex bpBracedGraph bpPlacement :=
    { ε := 1
      ε_pos := zero_lt_one
      path := bpPath
      continuousOn_path := continuous_bpPath.continuousOn
      path_zero := rfl
      isPlacement := fun t ht ↦ by
        rw [isPlacement_def]
        intro u v huv hEq
        have heq := bpPath_equivalent ht huv
        rw [hEq, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at heq
        exact bpBracedGraph.ne_of_adj huv (bpPlacement_injective heq)
      equivalent := fun _ ht ↦ bpPath_equivalent ht }
  rw [isFlexible_def]
  exact ⟨f, ContinuousFlex.isNontrivial_def f ▸ fun _ ht ↦ bpPath_not_congruent ht⟩

/-- The braced P-framework `(bpBracedGraph, bpPlacement)` is infinitesimally rigid (not
infinitesimally flexible). -/
theorem bpBracedGraph_not_infinitesimallyFlexible :
    ¬IsInfinitesimallyFlexible bpBracedGraph bpPlacement := by
  rw [cor_Pframeworks_infFlex_iff bpBracedGraph_isBracedPFramework]
  exact not_nontrivial_iff_subsingleton.mpr subsingleton_apClass_bpBracedGraph

/-- There exists a countably infinite, connected braced P-framework `(G, G', ρ)` in $\mathbb{R}^2$
with a single angle-preserving class (`Subsingleton (APClass G)`), which is infinitesimally rigid
yet continuously flexible. -/
theorem exists_infinite_bracedPFramework_counterexample :
    ∃ (V : Type) (_ : Infinite V) (_ : Countable V) (G G' : SimpleGraph V)
      (ρ : V → EuclideanSpace ℝ (Fin 2)),
      IsBracedPFramework G G' ρ ∧
      G.Connected ∧
      Subsingleton (APClass G) ∧
      ¬Nontrivial (APClass G) ∧
      IsFlexible G ρ ∧
      ¬IsInfinitesimallyFlexible G ρ :=
  ⟨ℕ × Fin 6, inferInstance, inferInstance, bpBracedGraph, bpUnbracedGraph, bpPlacement,
    bpBracedGraph_isBracedPFramework,
    bpBracedGraph_connected,
    subsingleton_apClass_bpBracedGraph,
    not_nontrivial_iff_subsingleton.mpr subsingleton_apClass_bpBracedGraph,
    bpBracedGraph_flexible,
    bpBracedGraph_not_infinitesimallyFlexible⟩

end CounterexampleResults

end Papers.arxiv_2305_01570
