module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ljubisa Stankovic, Milos Dakovic, Ali
   Bagheri Bardi, Milos Brajovic, Isidora Stankovic, "Fourier Analysis of Signals on Directed
   Acyclic Graphs (DAG) Using Graph Zero-Padding", arXiv:2311.01073 (v3),
   https://arxiv.org/abs/2311.01073. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01073.ConnectedDAG
public import Papers.arxiv_2311_01073.Defs
public import Papers.arxiv_2311_01073.GeneralDAG
public import Papers.arxiv_2311_01073.GraphSignalProcessing
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Order.Star.Rat
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic.FinCases

/-!
# Worked Numerical Examples and Formal Errata Counterexamples

Formalizes the worked 8-vertex DAG examples from Sections 5 and 6.2 of Stankovic et al.,
"Fourier Analysis of Signals on Directed Acyclic Graphs (DAG) Using Graph Zero-Padding"
(`arXiv:2311.01073v3`), together with machine-checked counterexamples witnessing two statement
discrepancies in the compiled source:

1. **Algorithm 1 (`\label{alg-dag-connecting}`, lines 420–428)**: when `1 < s.card`, the literal
   pseudocode connects the sources in `s` inside `G₂` without removing `s` from `G₁` (`remove
   source s from G₁` appears only in the `else` branch), leaving `G₁` fixed forever whenever the
   input DAG has at least two sources.
2. **Section 6.1 (line 469)**: a nilpotent DAG adjacency matrix `A` with nilpotency index `P`
   (`A ^ P = 0` and `A ^ (P - 1) ≠ 0`) need not have geometric multiplicity `dim ker(A) = P + 1`
   nor `P + 1` nontrivial Jordan blocks (`pathDigraph 3` has `P = 3` and `dim ker(A) = 1`, while
   the empty digraph on `Fin 3` has `P = 1` and `dim ker(A) = 3`).

## Main declarations

- `Papers.arxiv_2311_01073.exampleDisconnectedDAG8`,
  `Papers.arxiv_2311_01073.exampleConnectedDAG8`: the 8-vertex disconnected and connected DAGs
  of Sections 3, 5, and 6.2.
- `Papers.arxiv_2311_01073.det_zeroPad_exampleConnectedDAG8_two`,
  `Papers.arxiv_2311_01073.det_generalZeroPad_exampleDisconnectedDAG8_two`,
  `Papers.arxiv_2311_01073.exampleSecondOrderFilter_generalZeroPad_two`: verification of the
  `M = 2` zero-padded determinants (`-1`) and second-order filter output preservation.
- `Papers.arxiv_2311_01073.literalAlg1Step_fixes_two_source_dag`: counterexample showing
  non-termination of the literal Algorithm 1 pseudocode on a two-source DAG.
- `Papers.arxiv_2311_01073.pathDigraph3_nilpotency_and_finrank_ker`,
  `Papers.arxiv_2311_01073.emptyDigraph3_nilpotency_and_finrank_ker`: counterexamples to the
  Section 6.1 geometric multiplicity and Jordan block count formula.
-/

public section

namespace Papers.arxiv_2311_01073

open Matrix Finset

section WorkedExamplesSection5And6

/-- The 8-vertex disconnected DAG from Sections 3 and 6.2 (`\label{DAG_E}`(a)), indexed on
`Fin 8` (0-based for vertices `1..8`) with edges `(1,2), (1,3), (1,7), (2,5), (2,6), (3,4),
(4,5), (5,8), (6,7), (7,8)`. -/
def exampleDisconnectedDAG8 : Digraph (Fin 8) where
  Adj i j :=
    (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 6)) ∨
    (i = 1 ∧ (j = 4 ∨ j = 5)) ∨
    (i = 2 ∧ j = 3) ∨
    (i = 3 ∧ j = 4) ∨
    (i = 4 ∧ j = 7) ∨
    (i = 5 ∧ j = 6) ∨
    (i = 6 ∧ j = 7)

@[simp]
theorem exampleDisconnectedDAG8_adj (i j : Fin 8) :
    exampleDisconnectedDAG8.Adj i j ↔
      (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 6)) ∨
      (i = 1 ∧ (j = 4 ∨ j = 5)) ∨
      (i = 2 ∧ j = 3) ∨
      (i = 3 ∧ j = 4) ∨
      (i = 4 ∧ j = 7) ∨
      (i = 5 ∧ j = 6) ∨
      (i = 6 ∧ j = 7) := by
  rfl

instance : DecidableRel exampleDisconnectedDAG8.Adj := fun i j ↦
  decidable_of_iff _ (exampleDisconnectedDAG8_adj i j).symm

/-- Every edge of `exampleDisconnectedDAG8` goes strictly forward (`i < j`). -/
theorem exampleDisconnectedDAG8_lt_of_adj {i j : Fin 8} (hij : exampleDisconnectedDAG8.Adj i j) :
    i < j := by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- `exampleDisconnectedDAG8` is acyclic. -/
theorem exampleDisconnectedDAG8_isAcyclic : exampleDisconnectedDAG8.IsAcyclic := by
  refine Digraph.isAcyclic_iff_exists_equiv_fin.2 ⟨finCongr (Fintype.card_fin 8).symm, ?_⟩
  intro i j hij
  exact Fin.lt_def.2 (exampleDisconnectedDAG8_lt_of_adj hij)

private lemma le_of_reflTransGen_exampleDisconnectedDAG8 {i j : Fin 8}
    (h : Relation.ReflTransGen exampleDisconnectedDAG8.Adj i j) : i ≤ j := by
  induction h with
  | refl => exact le_rfl
  | tail _ hxy ih => exact le_trans ih (le_of_lt (exampleDisconnectedDAG8_lt_of_adj hxy))

/-- `exampleDisconnectedDAG8` is not connected (`¬ IsConnectedDAG`): vertices `1` and `2`
(vertices 2 and 3 in 1-based numbering) have no directed path in either direction. -/
theorem not_isConnectedDAG_exampleDisconnectedDAG8 :
    ¬ IsConnectedDAG exampleDisconnectedDAG8 := by
  intro hconn
  have hreach := (isConnectedDAG_iff.1 hconn).2 (1 : Fin 8) (2 : Fin 8)
  have h12 : ¬ Relation.ReflTransGen exampleDisconnectedDAG8.Adj 1 2 := by
    intro h
    rcases Relation.ReflTransGen.cases_head h with hne | ⟨w, h1w, hw2⟩
    · exact absurd hne (by decide)
    · have hle := le_of_reflTransGen_exampleDisconnectedDAG8 hw2
      fin_cases w <;> simp at h1w hle
  have h21 : ¬ Relation.ReflTransGen exampleDisconnectedDAG8.Adj 2 1 := fun h ↦ by
    have hle := le_of_reflTransGen_exampleDisconnectedDAG8 h
    simp at hle
  exact hreach.elim h12 h21

private lemma exampleDisconnectedDAG8_adjMatrix_apply (i j : Fin 8) :
    exampleDisconnectedDAG8.adjMatrix ℚ i j =
      if exampleDisconnectedDAG8.Adj i j then 1 else 0 := by
  simp [Digraph.adjMatrix_apply]

/-- The adjacency matrix of `exampleDisconnectedDAG8` over `ℚ` has nilpotency index `5`:
`A ^ 5 = 0` and `A ^ 4 ≠ 0` (Section 6.2). -/
theorem exampleDisconnectedDAG8_nilpotency_five :
    (exampleDisconnectedDAG8.adjMatrix ℚ) ^ 5 = 0 ∧
      (exampleDisconnectedDAG8.adjMatrix ℚ) ^ 4 ≠ 0 := by
  set A := exampleDisconnectedDAG8.adjMatrix ℚ
  have hA : ∀ i j : Fin 8, A i j = if exampleDisconnectedDAG8.Adj i j then 1 else 0 :=
    exampleDisconnectedDAG8_adjMatrix_apply
  have hA2 : ∀ i j : Fin 8, (A ^ 2) i j = ∑ k : Fin 8, A i k * A k j := fun i j ↦ by
    rw [sq, Matrix.mul_apply]
  have hA3 : ∀ i j : Fin 8, (A ^ 3) i j = ∑ k : Fin 8, (A ^ 2) i k * A k j := fun i j ↦ by
    rw [pow_succ, Matrix.mul_apply]
  have hA4 : ∀ i j : Fin 8, (A ^ 4) i j = ∑ k : Fin 8, (A ^ 3) i k * A k j := fun i j ↦ by
    rw [pow_succ, Matrix.mul_apply]
  have hA5 : ∀ i j : Fin 8, (A ^ 5) i j = ∑ k : Fin 8, (A ^ 4) i k * A k j := fun i j ↦ by
    rw [pow_succ, Matrix.mul_apply]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hA5, hA4, hA3, hA2, hA, Fin.sum_univ_eight]
  · intro h4
    have h07 : (A ^ 4) 0 7 = 0 := by rw [h4]; rfl
    simp [hA4, hA3, hA2, hA, Fin.sum_univ_eight] at h07

/-- The 8-vertex connected DAG from Sections 3 and 5 (`\label{DAG_E}`(b)), obtained from
`exampleDisconnectedDAG8` by adding the two edges `(1, 2)` and `(4, 5)` (`(2,3)` and `(5,6)` in
1-based numbering). -/
def exampleConnectedDAG8 : Digraph (Fin 8) where
  Adj i j := exampleDisconnectedDAG8.Adj i j ∨ (i = 1 ∧ j = 2) ∨ (i = 4 ∧ j = 5)

@[simp]
theorem exampleConnectedDAG8_adj (i j : Fin 8) :
    exampleConnectedDAG8.Adj i j ↔
      exampleDisconnectedDAG8.Adj i j ∨ (i = 1 ∧ j = 2) ∨ (i = 4 ∧ j = 5) := by
  rfl

instance : DecidableRel exampleConnectedDAG8.Adj := fun i j ↦
  decidable_of_iff _ (exampleConnectedDAG8_adj i j).symm

/-- Every edge of `exampleConnectedDAG8` satisfies `i < j`. -/
theorem exampleConnectedDAG8_lt_of_adj {i j : Fin 8} (hij : exampleConnectedDAG8.Adj i j) :
    i < j := by
  rcases hij with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact exampleDisconnectedDAG8_lt_of_adj h
  · decide
  · decide

/-- `exampleConnectedDAG8` is a canonical connected DAG (`IsCanonicalConnectedDAG`). -/
theorem isCanonicalConnectedDAG_exampleConnectedDAG8 :
    IsCanonicalConnectedDAG exampleConnectedDAG8 := by
  refine isCanonicalConnectedDAG_iff_forall_lt.2 ⟨fun _ _ h ↦ exampleConnectedDAG8_lt_of_adj h, ?_⟩
  intro i hi
  have hi' : i < 7 := by omega
  interval_cases i <;> simp

/-- With `M = 2` zero-padding vertices, the `10 × 10` adjacency matrix of
`zeroPadConnectedDigraph exampleConnectedDAG8 2` (Section 5) has determinant `-1`. -/
theorem det_zeroPad_exampleConnectedDAG8_two :
    ((zeroPadConnectedDigraph exampleConnectedDAG8 2).adjMatrix ℤ).det = -1 := by
  rw [adjMatrix_zeroPadConnectedDigraph]
  have hstrict : ∀ i j : Fin 8, j ≤ i → exampleConnectedDAG8.adjMatrix ℤ i j = 0 :=
    (isCanonicalConnectedDAG_exampleConnectedDAG8.adjMatrix_strictlyUpperTriangular (R := ℤ)).2
  have hsuper : ∀ (i : ℕ) (hi : i + 1 < 8),
      exampleConnectedDAG8.adjMatrix ℤ ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ = 1 :=
    fun i hi ↦ Digraph.adjMatrix_apply_of_adj
      ((isCanonicalConnectedDAG_iff.1 isCanonicalConnectedDAG_exampleConnectedDAG8).2 i hi)
  rw [det_connectedZeroPadBlocks (by omega) (by omega) hstrict hsuper]
  norm_num

/-- The two connecting edges `{(1, 2), (4, 5)}` (`(2,3)` and `(5,6)` in 1-based numbering)
added to `exampleDisconnectedDAG8` in Section 6.2 (`\label{DAG_G}`). -/
def exampleAddedEdges8 : Fin 2 → Fin 8 × Fin 8
  | 0 => (1, 2)
  | 1 => (4, 5)

/-- With `K = 2` connecting paths and `M = 2` zero-padding vertices (`14` vertices total,
`\label{DAG_F}`), the general zero-padded adjacency matrix of `exampleDisconnectedDAG8` has
determinant `-1`. -/
theorem det_generalZeroPad_exampleDisconnectedDAG8_two :
    ((generalZeroPadDigraph exampleDisconnectedDAG8 2 exampleAddedEdges8 2).adjMatrix ℤ).det =
      -1 := by
  have hAdded : ∀ r : Fin 2, ∃ (i : ℕ) (hi : i + 1 < 8),
      exampleAddedEdges8 r = (⟨i, Nat.lt_of_succ_lt hi⟩, ⟨i + 1, hi⟩) ∧
        ¬ exampleDisconnectedDAG8.Adj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ := by
    intro r
    fin_cases r
    · exact ⟨1, by omega, rfl, by simp⟩
    · exact ⟨4, by omega, rfl, by simp⟩
  have hInj : Function.Injective exampleAddedEdges8 := by
    intro r₁ r₂ h
    fin_cases r₁ <;> fin_cases r₂ <;> simp [exampleAddedEdges8] at h ⊢
  have hCov : ∀ (i : ℕ) (hi : i + 1 < 8),
      exampleDisconnectedDAG8.Adj ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ ∨
        ∃ r : Fin 2, exampleAddedEdges8 r = (⟨i, Nat.lt_of_succ_lt hi⟩, ⟨i + 1, hi⟩) := by
    intro i hi
    have hi' : i < 7 := by omega
    interval_cases i
    · exact Or.inl (by simp)
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr ⟨1, rfl⟩
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
  rw [det_generalZeroPadDigraph_adjMatrix (by omega)
    (fun _ _ h ↦ exampleDisconnectedDAG8_lt_of_adj h) hAdded hInj hCov ℤ]
  norm_num

/-- Filter coefficients `[1, 1, 1]` for the second-order graph system `y = x + A x + A² x`
studied in Section 6.2 (`\label{DAG_ESig}`, `\label{DAG_FSist}`). -/
def exampleSecondOrderCoeffs : Fin 3 → ℚ := fun _ ↦ 1

/-- On `exampleDisconnectedDAG8`, zero-padding with `M = 2` (`\label{DAG_F}`) preserves the
output of the second-order system `y = x + A x + A² x` identically on all `8` original vertices
for every signal `x : Fin 8 → ℚ`. -/
theorem exampleSecondOrderFilter_generalZeroPad_two (x : Fin 8 → ℚ) (u : Fin 8) :
    graphSystemOutput
        ((generalZeroPadDigraph exampleDisconnectedDAG8 2 exampleAddedEdges8 2).adjMatrix ℚ)
        2 exampleSecondOrderCoeffs (generalZeroPadSignal x) (Sum.inl u) =
      graphSystemOutput (exampleDisconnectedDAG8.adjMatrix ℚ) 2 exampleSecondOrderCoeffs x u :=
  graphSystemOutput_generalZeroPad_inl exampleDisconnectedDAG8 exampleAddedEdges8
    exampleSecondOrderCoeffs x le_rfl u

/-- With `M = 4` zero-padding vertices per added path (matching nilpotency index `5` in Section
6.2), any polynomial filter of arbitrary order `S` agrees on `Fin 8` with its order-`4`
truncation on the zero-padded DAG. -/
theorem exampleArbitraryOrderFilter_generalZeroPad_four {S : ℕ} (h : Fin (S + 1) → ℚ)
    (x : Fin 8 → ℚ) (u : Fin 8) :
    graphSystemOutput
        ((generalZeroPadDigraph exampleDisconnectedDAG8 2 exampleAddedEdges8 4).adjMatrix ℚ)
        (min S 4)
        (fun s ↦ h ⟨s.1, Nat.lt_succ_of_le (le_trans (Nat.le_of_lt_succ s.2) (min_le_left _ _))⟩)
        (generalZeroPadSignal x) (Sum.inl u) =
      graphSystemOutput (exampleDisconnectedDAG8.adjMatrix ℚ) S h x u :=
  graphSystemOutput_generalZeroPad_of_pow_eq_zero exampleDisconnectedDAG8 exampleAddedEdges8
    exampleDisconnectedDAG8_nilpotency_five.1 (by omega) h x u

/-- Non-vacuity witness for spectral GFT/IGFT filter recovery: zero-padding `pathDigraph 2` with
`M = 2` yields a complex-diagonalizable `4 × 4` zero-padded adjacency matrix whose spectral
filter recovers any filter of order `S ≤ 2` on `Fin 2`. -/
theorem exists_complex_diagonalizable_zeroPad_witness :
    ∃ (V_eig : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ) (lam : Fin 2 ⊕ Fin 2 → ℂ),
      connectedZeroPadBlocks ((pathDigraph 2).adjMatrix ℂ) 2 =
        (V_eig : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) * Matrix.diagonal lam *
          (↑V_eig⁻¹ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) ∧
      ∀ {S : ℕ}, S ≤ 2 → ∀ (h : Fin (S + 1) → ℂ) (x : Fin 2 → ℂ) (i : Fin 2),
        igft V_eig (spectralFilter lam S h (gft V_eig (zeroPadSignal 2 x))) (Sum.inl i) =
          graphSystemOutput ((pathDigraph 2).adjMatrix ℂ) S h x i := by
  have hdiag := adjMatrix_cycleDigraph_eq_conj_diagonal (N := 4) (by omega)
  let e : (Fin 2 ⊕ Fin 2) ≃ Fin 4 := finSumFinEquiv
  let P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
    ((cycleDFTEigenvectorMatrix 4 (by omega) : Matrix (Fin 4) (Fin 4) ℂ)).submatrix e e
  let Pinv : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
    ((↑(cycleDFTEigenvectorMatrix 4 (by omega))⁻¹ : Matrix (Fin 4) (Fin 4) ℂ)).submatrix e e
  have hPPinv : P * Pinv = 1 := by
    ext a b
    simp only [P, Pinv, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [Fintype.sum_equiv e (fun k ↦ (cycleDFTEigenvectorMatrix 4 (by omega) : Matrix _ _ ℂ) (e a)
      (e k) * (↑(cycleDFTEigenvectorMatrix 4 (by omega))⁻¹ : Matrix _ _ ℂ) (e k) (e b))
      (fun m ↦ (cycleDFTEigenvectorMatrix 4 (by omega) : Matrix _ _ ℂ) (e a) m *
        (↑(cycleDFTEigenvectorMatrix 4 (by omega))⁻¹ : Matrix _ _ ℂ) m (e b)) (fun _ ↦ rfl)]
    change ((cycleDFTEigenvectorMatrix 4 (by omega) : Matrix (Fin 4) (Fin 4) ℂ) *
      (↑(cycleDFTEigenvectorMatrix 4 (by omega))⁻¹ : Matrix (Fin 4) (Fin 4) ℂ)) (e a) (e b) = _
    rw [Units.mul_inv]
    simp [Matrix.one_apply, e.injective.eq_iff]
  have hPinvP : Pinv * P = 1 := by
    ext a b
    simp only [P, Pinv, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [Fintype.sum_equiv e (fun k ↦ (↑(cycleDFTEigenvectorMatrix 4 (by omega))⁻¹ : Matrix _ _ ℂ)
      (e a) (e k) * (cycleDFTEigenvectorMatrix 4 (by omega) : Matrix _ _ ℂ) (e k) (e b))
      (fun m ↦ (↑(cycleDFTEigenvectorMatrix 4 (by omega))⁻¹ : Matrix _ _ ℂ) (e a) m *
        (cycleDFTEigenvectorMatrix 4 (by omega) : Matrix _ _ ℂ) m (e b)) (fun _ ↦ rfl)]
    change ((↑(cycleDFTEigenvectorMatrix 4 (by omega))⁻¹ : Matrix (Fin 4) (Fin 4) ℂ) *
      (cycleDFTEigenvectorMatrix 4 (by omega) : Matrix (Fin 4) (Fin 4) ℂ)) (e a) (e b) = _
    rw [Units.inv_mul]
    simp [Matrix.one_apply, e.injective.eq_iff]
  let V_eig : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ := ⟨P, Pinv, hPPinv, hPinvP⟩
  let lam : Fin 2 ⊕ Fin 2 → ℂ := fun u ↦ cycleEigenvalue 4 (e u)
  have hconn : connectedZeroPadBlocks ((pathDigraph 2).adjMatrix ℂ) 2 =
      (V_eig : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) * Matrix.diagonal lam *
        (↑V_eig⁻¹ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
    rw [← adjMatrix_zeroPadConnectedDigraph (pathDigraph 2)]
    have hadj : (zeroPadConnectedDigraph (pathDigraph 2) 2).adjMatrix ℂ =
        ((cycleDigraph 4).adjMatrix ℂ).submatrix e e := by
      classical
      ext a b
      have heq := (zeroPadConnectedPathIsoCycle 2 2 (by omega) (by omega)).map_rel_iff
        (a := a) (b := b)
      rw [zeroPadConnectedPathIsoCycle_apply, zeroPadConnectedPathIsoCycle_apply] at heq
      by_cases hrel : (zeroPadConnectedDigraph (pathDigraph 2) 2).Adj a b
      · rw [Digraph.adjMatrix_apply_of_adj hrel, Matrix.submatrix_apply,
          Digraph.adjMatrix_apply_of_adj (heq.mpr hrel)]
      · rw [Digraph.adjMatrix_apply_of_not_adj hrel, Matrix.submatrix_apply,
          Digraph.adjMatrix_apply_of_not_adj (mt heq.mp hrel)]
    rw [hadj, hdiag]
    have h1 : ((cycleDFTEigenvectorMatrix 4 (by omega) : Matrix (Fin 4) (Fin 4) ℂ) *
          Matrix.diagonal (cycleEigenvalue 4)).submatrix e e =
        P * Matrix.diagonal lam := by
      rw [← Matrix.submatrix_mul_equiv (e₂ := e)]
      congr 1
      ext i j
      by_cases hij : i = j <;> simp [lam, hij]
    rw [← Matrix.submatrix_mul_equiv (e₂ := e), h1]
    rfl
  exact ⟨V_eig, lam, hconn, fun hS h x i ↦
    igft_spectralFilter_connectedZeroPad (pathDigraph 2) V_eig lam hconn h x hS i⟩

end WorkedExamplesSection5And6

section SourceErrataCounterexamples

/-- Helper adding consecutive edges along a vertex list `l` to a digraph `G`. -/
def addPathEdges {V : Type*} (G : Digraph V) (l : List V) : Digraph V where
  Adj u v := G.Adj u v ∨ (u, v) ∈ l.zip l.tail

/-- One iteration of the literal `while` loop in Algorithm 1 (`\label{alg-dag-connecting}`,
lines 420–428), where `remove source s from G₁` appears only in the `else` branch (`s.card ≤ 1`).
-/
def literalAlg1Step {V : Type*} [Fintype V] [LinearOrder V] (D : Digraph V)
    [DecidableRel D.Adj] (state : Finset V × Digraph V) : Finset V × Digraph V :=
  let s := inducedSources D state.1
  if 1 < s.card then
    (state.1, addPathEdges state.2 (s.sort (· ≤ ·)))
  else
    (state.1 \ s, state.2)

/-- **Counterexample to termination of the literal Algorithm 1 pseudocode (`lines 420–428`)**:
on the 2-vertex edgeless DAG `⊥ : Digraph (Fin 2)` (which has two sources `0` and `1`), one
iteration of `literalAlg1Step` leaves the active vertex set `G₁ = Finset.univ` completely
unchanged (`G₁' = G₁` with `G₁'.Nonempty`), causing the `while` loop to diverge. -/
theorem literalAlg1Step_fixes_two_source_dag :
    let D : Digraph (Fin 2) := ⊥
    let state₀ : Finset (Fin 2) × Digraph (Fin 2) := (Finset.univ, D)
    (literalAlg1Step D state₀).1 = state₀.1 ∧ (literalAlg1Step D state₀).1.Nonempty := by
  dsimp only [literalAlg1Step]
  have hsrcs : inducedSources (⊥ : Digraph (Fin 2)) Finset.univ = Finset.univ := by
    ext v; simp [inducedSources_def]
  rw [hsrcs]
  simp

/-- **First counterexample to Section 6.1 (line 469)**: the adjacency matrix `A` of
`pathDigraph 3` over `ℚ` is nilpotent with nilpotency index `P = 3` (`A ^ 3 = 0` and
`A ^ 2 ≠ 0`), yet the geometric multiplicity of `0` is `dim ker(A) = 1 ≠ P + 1 = 4` (and `A`
has `1` Jordan block of size `3`, not `4` nontrivial Jordan blocks). -/
theorem pathDigraph3_nilpotency_and_finrank_ker :
    let A := (pathDigraph 3).adjMatrix ℚ
    A ^ 3 = 0 ∧ A ^ 2 ≠ 0 ∧ Module.finrank ℚ (LinearMap.ker A.mulVecLin) = 1 ∧ 1 ≠ 3 + 1 := by
  dsimp only
  refine ⟨adjMatrix_pathDigraph_pow_eq_zero 3 ℚ, ?_, ?_, by omega⟩
  · intro h2
    have h02 : (((pathDigraph 3).adjMatrix ℚ) ^ 2) 0 2 = 0 := by rw [h2]; rfl
    rw [pow_adjMatrix_pathDigraph_apply] at h02
    simp at h02
  · have hker : LinearMap.ker ((pathDigraph 3).adjMatrix ℚ).mulVecLin =
        Submodule.span ℚ ({(fun i : Fin 3 ↦ if i = 0 then (1 : ℚ) else 0)} : Set (Fin 3 → ℚ)) := by
      ext v
      rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
      refine ⟨fun hv ↦ ⟨v 0, ?_⟩, ?_⟩
      · ext i
        have h0 := congrFun hv 0
        have h1 := congrFun hv 1
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          adjMatrix_pathDigraph_apply, Pi.zero_apply] at h0 h1
        norm_num at h0 h1
        fin_cases i <;> simp [h0, h1]
      · rintro ⟨c, rfl⟩
        ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, adjMatrix_pathDigraph_apply]
    rw [hker, finrank_span_singleton]
    intro h0
    have h00 := congrFun h0 0
    simp at h00

/-- **Second counterexample to Section 6.1 (line 469)**: the adjacency matrix `A` of the empty
digraph on `Fin 3` over `ℚ` has nilpotency index `P = 1` (`A ^ 1 = 0` and `A ^ 0 ≠ 0`), yet the
geometric multiplicity of `0` is `dim ker(A) = 3 ≠ P + 1 = 2` (and `A` has `0` nontrivial
Jordan blocks of size `≥ 2`). -/
theorem emptyDigraph3_nilpotency_and_finrank_ker :
    let A := (⊥ : Digraph (Fin 3)).adjMatrix ℚ
    A ^ 1 = 0 ∧ A ^ 0 ≠ 0 ∧ Module.finrank ℚ (LinearMap.ker A.mulVecLin) = 3 ∧ 3 ≠ 1 + 1 := by
  dsimp only
  have hA0 : (⊥ : Digraph (Fin 3)).adjMatrix ℚ = 0 := by
    classical
    ext i j; simp [Digraph.adjMatrix_apply]
  refine ⟨by rw [hA0, pow_one], by simp, ?_, by omega⟩
  have hlin : ((⊥ : Digraph (Fin 3)).adjMatrix ℚ).mulVecLin = 0 := by
    ext v i; simp [hA0]
  rw [hlin, LinearMap.ker_zero, finrank_top, Module.finrank_pi, Fintype.card_fin]

end SourceErrataCounterexamples

end Papers.arxiv_2311_01073
