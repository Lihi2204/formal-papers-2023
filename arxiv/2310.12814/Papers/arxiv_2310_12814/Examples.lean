module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Sonar, Satyam Guragain, Ravi
   Srivastava, "On Spectrum of Neighbourhood Corona Product of Signed Graphs", arXiv:2310.12814v1,
   https://arxiv.org/abs/2310.12814v1, DOI: https://doi.org/10.1007/978-981-97-6798-4_7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12814.AdjacencySpectrum
public import Papers.arxiv_2310_12814.LaplacianSpectrum
public import Papers.arxiv_2310_12814.Structure
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.IncMatrix

/-!
# Incidence Identity, Balancedness Corollaries, and the `C₃ * P₂` Spectral Example

This module formalizes:

1. **Vertex-edge incidence identity**: `R(H) I_m R(H)ᵀ = Q(H)` via `SimpleGraph.incMatrix`
   restricted to `G.edgeFinset` (`m = |E(H)|`).
2. **Forward balancedness corollary and `G₁ = ⊥` sharpness**: every unbalanced neighbourhood corona
   product forces a forbidden edge in one of the factors, whereas `G₁ = ⊥` yields a balanced
   product despite a forbidden positive edge between oppositely marked vertices in `G₂`.
3. **Hermitian power-trace invariance**: equality of characteristic polynomials for real Hermitian
   matrices implies equality of `(M ^ k).trace` for all `k : ℕ`, enabling fast finite
   counterexamples.
4. **Worked `C₃ * P₂` spectral example**: exact factor spectra of `(C₃, +, +1)` and `(P₂, +, +1)`
   and the exact `A`-, `Q`-, and `L`-spectrum multisets of `C₃ * P₂`.

## Main declarations

* `Papers.arxiv_2310_12814.incMatrix_submatrix_edgeFinset_mul_one_mul_transpose`
* `Papers.arxiv_2310_12814.hasForbiddenBalancedEdge_of_not_isBalanced_nbhdCorona`
* `Papers.arxiv_2310_12814.botLeft_isBalanced_nbhdCorona_with_forbiddenEdge`
* `Papers.arxiv_2310_12814.trace_pow_eq_of_charpoly_eq`
* `Papers.arxiv_2310_12814.example_A_spectrum`,
  `Papers.arxiv_2310_12814.example_Q_spectrum`,
  `Papers.arxiv_2310_12814.example_L_spectrum`

## Source correspondence

Corresponds to the vertex-edge incidence matrix remark in Section 1, the forward implication of the
balancedness criterion in Subsection 2.1, and the worked `C₃ * P₂` example at the end of Section 2
of `arXiv:2310.12814v1`.

## Formalization Notes

* Subsection 2.1 omits `G₁ ≠ ⊥` (witnessed by `botLeft_isBalanced_nbhdCorona_with_forbiddenEdge`).
* The worked `C₃ * P₂` example in `arXiv:2310.12814v1` rounds irrational eigenvalues to four
  decimal places (`-1.3723, 4.3723, 2.5359, 9.4641, 1.6277, 7.3723`); here we formalize the exact
  algebraic radicals `(3 ± √33) / 2`, `6 ± 2√3`, and `(9 ± √33) / 2`.
-/

@[expose] public section

open Finset Function
open scoped Matrix Polynomial

namespace Papers.arxiv_2310_12814

/-! ### 1. Vertex-Edge Incidence Identity `R(H) I_m R(H)ᵀ = Q(H)` -/

section IncidenceIdentity

/-- For any finite simple graph `G` and semiring `R`, restricting the columns of `G.incMatrix R`
to `G.edgeFinset` gives an `n × m` incidence matrix `R(H)` satisfying
`R(H) * I_m * R(H)ᵀ = G.signlessLapMatrix R`. -/
theorem incMatrix_submatrix_edgeFinset_mul_one_mul_transpose {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [Semiring R] :
    (G.incMatrix R).submatrix id (Subtype.val : G.edgeFinset → Sym2 V) *
        (1 : Matrix G.edgeFinset G.edgeFinset R) *
        ((G.incMatrix R).submatrix id (Subtype.val : G.edgeFinset → Sym2 V))ᵀ =
      G.signlessLapMatrix R := by
  classical
  rw [Matrix.mul_one]
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  have hsum : (∑ e : G.edgeFinset, G.incMatrix R u e.1 * G.incMatrix R v e.1) =
      ∑ e : Sym2 V, G.incMatrix R u e * G.incMatrix R v e := by
    rw [Finset.sum_coe_sort G.edgeFinset fun e ↦ G.incMatrix R u e * G.incMatrix R v e]
    refine Finset.sum_subset (Finset.subset_univ G.edgeFinset) fun e _ he ↦ ?_
    have he_set : e ∉ G.edgeSet := by simpa [SimpleGraph.mem_edgeFinset] using he
    have hu : e ∉ G.incidenceSet u := fun hmem ↦ he_set hmem.1
    rw [G.incMatrix_of_notMem_incidenceSet hu, zero_mul]
  have hmul : (∑ e : Sym2 V, G.incMatrix R u e * G.incMatrix R v e) =
      (G.incMatrix R * (G.incMatrix R)ᵀ) u v := by
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  rw [hsum, hmul, SimpleGraph.incMatrix_mul_transpose, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv
    simp [SimpleGraph.signlessLapMatrix_apply_eq]
  · simp [huv, SimpleGraph.signlessLapMatrix_apply_ne]

end IncidenceIdentity

/-! ### 2. Balancedness Forward Corollary and `G₁ = ⊥` Sharpness -/

section BalancednessCorollaries

/-- If the neighbourhood corona product `Γ₁ * Γ₂` is unbalanced, then either `(G₁, σ₁, μ₁)` or
`(G₂, σ₂, μ₂)` contains a forbidden edge under `HasForbiddenBalancedEdge`. -/
theorem hasForbiddenBalancedEdge_of_not_isBalanced_nbhdCorona {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (σ₁ : G₁.EdgeLabeling ℤˣ)
    (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ)
    (hnb : ¬ SimpleGraph.IsBalanced (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂)) :
    HasForbiddenBalancedEdge G₁ σ₁ μ₁ ∨ HasForbiddenBalancedEdge G₂ σ₂ μ₂ := by
  by_contra hnone
  push Not at hnone
  exact hnb (isBalanced_nbhdCorona_of_not_hasForbiddenBalancedEdge G₁ G₂ σ₁ σ₂ μ₁ μ₂
    hnone.1 hnone.2)

/-- Sharpness witness showing `G₁ ≠ ⊥` is required for the converse of the balancedness criterion:
with `G₁ = ⊥` on `Fin 2` and `G₂ = K₂` carrying all-positive signature and non-constant marking
`![1, -1]`, both factors are balanced and `G₂` has a positive edge between oppositely marked
vertices, yet `Γ₁ * Γ₂` is balanced. -/
theorem botLeft_isBalanced_nbhdCorona_with_forbiddenEdge :
    let G₁ : SimpleGraph (Fin 2) := ⊥
    let G₂ : SimpleGraph (Fin 2) := ⊤
    let σ₁ := SimpleGraph.allPositiveSignature G₁
    let σ₂ := SimpleGraph.allPositiveSignature G₂
    let μ₁ : Fin 2 → ℤˣ := fun _ ↦ 1
    let μ₂ : Fin 2 → ℤˣ := ![1, -1]
    SimpleGraph.IsBalanced σ₁ ∧ SimpleGraph.IsBalanced σ₂ ∧
      HasForbiddenBalancedEdge G₂ σ₂ μ₂ ∧
      SimpleGraph.IsBalanced (nbhdCoronaSig G₁ G₂ σ₁ σ₂ μ₁ μ₂) := by
  refine ⟨SimpleGraph.isBalanced_allPositive _, SimpleGraph.isBalanced_allPositive _,
    ⟨0, 1, by decide, Or.inl ⟨rfl, by decide⟩⟩, ?_⟩
  rw [isBalanced_nbhdCorona_iff_of_bot_left _ _ _ _ _ _ rfl]
  intro _ _
  exact SimpleGraph.isBalanced_allPositive _

end BalancednessCorollaries

/-! ### 3. Hermitian Power-Trace Invariance -/

section TracePowerInvariance

/-- For a real Hermitian matrix `M`, `(M ^ k).trace` equals the sum of `k`-th powers of its
`matrixSpectrum` eigenvalues. -/
theorem trace_pow_eq_sum_map_matrixSpectrum {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) (k : ℕ) :
    (M ^ k).trace = ((matrixSpectrum M).map (· ^ k)).sum := by
  have hpow : M ^ k = Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hM.eigenvectorUnitary
      (Matrix.diagonal fun i ↦ hM.eigenvalues i ^ k) := by
    conv_lhs => rw [hM.spectral_theorem]
    rw [← map_pow, Matrix.diagonal_pow]
    rfl
  rw [hpow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal, matrixSpectrum_def,
    hM.roots_charpoly_eq_eigenvalues, Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

/-- Characteristic-polynomial equality for real Hermitian matrices implies equality of
`(M ^ k).trace` for every `k : ℕ`. -/
theorem trace_pow_eq_of_charpoly_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {M₁ : Matrix V₁ V₁ ℝ} {M₂ : Matrix V₂ V₂ ℝ}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) (hchar : M₁.charpoly = M₂.charpoly) (k : ℕ) :
    (M₁ ^ k).trace = (M₂ ^ k).trace := by
  rw [trace_pow_eq_sum_map_matrixSpectrum hM₁ k, trace_pow_eq_sum_map_matrixSpectrum hM₂ k,
    matrixSpectrum_def, matrixSpectrum_def, hchar]

/-- Contrapositive of `trace_pow_eq_of_charpoly_eq`: distinct `k`-th power traces certify distinct
characteristic polynomials. -/
theorem charpoly_ne_of_trace_pow_ne {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {M₁ : Matrix V₁ V₁ ℝ} {M₂ : Matrix V₂ V₂ ℝ}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) {k : ℕ}
    (hne : (M₁ ^ k).trace ≠ (M₂ ^ k).trace) :
    M₁.charpoly ≠ M₂.charpoly :=
  fun hchar ↦ hne (trace_pow_eq_of_charpoly_eq hM₁ hM₂ hchar k)

end TracePowerInvariance

/-! ### 4. Worked `C₃ * P₂` Spectral Example (Section 2.2.3) -/

section PaperExampleC3P2

/-- Characteristic polynomial formula for a `2 × 2` real matrix. -/
theorem charpoly_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.charpoly =
      (Polynomial.X - Polynomial.C (M 0 0)) * (Polynomial.X - Polynomial.C (M 1 1)) -
        Polynomial.C (M 0 1 * M 1 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), neg_mul, mul_neg, neg_neg,
    Polynomial.C_mul]

/-- Characteristic polynomial formula for a `3 × 3` real matrix. -/
theorem charpoly_fin_three (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.charpoly =
      (Polynomial.X - Polynomial.C (M 0 0)) * (Polynomial.X - Polynomial.C (M 1 1)) *
          (Polynomial.X - Polynomial.C (M 2 2)) -
        Polynomial.C (M 0 1 * M 1 0) * (Polynomial.X - Polynomial.C (M 2 2)) -
        Polynomial.C (M 0 2 * M 2 0) * (Polynomial.X - Polynomial.C (M 1 1)) -
        Polynomial.C (M 1 2 * M 2 1) * (Polynomial.X - Polynomial.C (M 0 0)) -
        Polynomial.C (M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 2 1 * M 1 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1),
    Polynomial.C_add, Polynomial.C_mul]
  ring

private lemma cycleThree_adj_iff_ne (u v : Fin 3) :
    (SimpleGraph.cycleGraph 3).Adj u v ↔ u ≠ v := by
  fin_cases u <;> fin_cases v <;> decide

private lemma cycleThree_degree (v : Fin 3) : (SimpleGraph.cycleGraph 3).degree v = 2 := by
  fin_cases v <;> decide

/-- Characteristic polynomial of `A(C₃, +)` over `ℝ`: `(X + 1)^2 (X - 2)`. -/
theorem charpoly_signedAdjMatrix_cycleThree :
    ((SimpleGraph.cycleGraph 3).signedAdjMatrix
      (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3)) ℝ).charpoly =
      (Polynomial.X + 1) ^ 2 * (Polynomial.X - 2) := by
  rw [charpoly_fin_three]
  simp [SimpleGraph.signedAdjMatrix_apply, cycleThree_adj_iff_ne]
  ring

/-- `A`-spectrum of `(C₃, +)`: `{-1, -1, 2}`. -/
theorem matrixSpectrum_signedAdjMatrix_cycleThree :
    matrixSpectrum ((SimpleGraph.cycleGraph 3).signedAdjMatrix
      (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3)) ℝ) = {-1, -1, 2} := by
  rw [matrixSpectrum_def, charpoly_signedAdjMatrix_cycleThree]
  have h1 : (Polynomial.X + 1 : ℝ[X]) ^ 2 ≠ 0 :=
    pow_ne_zero _ (by simpa [sub_neg_eq_add] using Polynomial.X_sub_C_ne_zero (-1 : ℝ))
  have h2 : (Polynomial.X - 2 : ℝ[X]) ≠ 0 := by
    simpa [Polynomial.C_ofNat] using Polynomial.X_sub_C_ne_zero (2 : ℝ)
  rw [Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_pow]
  have r1 : (Polynomial.X + 1 : ℝ[X]).roots = {-1} := by
    simpa [sub_neg_eq_add] using Polynomial.roots_X_sub_C (-1 : ℝ)
  have r2 : (Polynomial.X - 2 : ℝ[X]).roots = {2} := by
    simpa [Polynomial.C_ofNat] using Polynomial.roots_X_sub_C (2 : ℝ)
  rw [r1, r2]
  simp [Multiset.nsmul_singleton, Multiset.replicate_succ]

/-- Characteristic polynomial of `Q(C₃, +)` over `ℝ`: `(X - 1)^2 (X - 4)`. -/
theorem charpoly_signedSignlessLapMatrix_cycleThree :
    ((SimpleGraph.cycleGraph 3).signedSignlessLapMatrix
      (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3)) ℝ).charpoly =
      (Polynomial.X - 1) ^ 2 * (Polynomial.X - 4) := by
  rw [charpoly_fin_three]
  simp [SimpleGraph.signedSignlessLapMatrix_apply_eq,
    SimpleGraph.signedSignlessLapMatrix_apply_ne, cycleThree_degree, cycleThree_adj_iff_ne,
    Polynomial.C_ofNat]
  ring

/-- `Q`-spectrum of `(C₃, +)`: `{1, 1, 4}`. -/
theorem matrixSpectrum_signedSignlessLapMatrix_cycleThree :
    matrixSpectrum ((SimpleGraph.cycleGraph 3).signedSignlessLapMatrix
      (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3)) ℝ) = {1, 1, 4} := by
  rw [matrixSpectrum_def, charpoly_signedSignlessLapMatrix_cycleThree]
  have h1 : (Polynomial.X - 1 : ℝ[X]) ^ 2 ≠ 0 :=
    pow_ne_zero _ (by simpa [Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℝ))
  have h2 : (Polynomial.X - 4 : ℝ[X]) ≠ 0 := by
    simpa [Polynomial.C_ofNat] using Polynomial.X_sub_C_ne_zero (4 : ℝ)
  rw [Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_pow]
  have r1 : (Polynomial.X - 1 : ℝ[X]).roots = {1} := by
    simpa [Polynomial.C_1] using Polynomial.roots_X_sub_C (1 : ℝ)
  have r2 : (Polynomial.X - 4 : ℝ[X]).roots = {4} := by
    simpa [Polynomial.C_ofNat] using Polynomial.roots_X_sub_C (4 : ℝ)
  rw [r1, r2]
  simp [Multiset.nsmul_singleton, Multiset.replicate_succ]

/-- Characteristic polynomial of `L(C₃, +)` over `ℝ`: `X (X - 3)^2`. -/
theorem charpoly_signedLapMatrix_cycleThree :
    ((SimpleGraph.cycleGraph 3).signedLapMatrix
      (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3)) ℝ).charpoly =
      Polynomial.X * (Polynomial.X - 3) ^ 2 := by
  rw [charpoly_fin_three]
  simp [SimpleGraph.signedLapMatrix_apply_eq,
    SimpleGraph.signedLapMatrix_apply_ne, cycleThree_degree, cycleThree_adj_iff_ne,
    Polynomial.C_ofNat]
  ring

/-- `L`-spectrum of `(C₃, +)`: `{0, 3, 3}`. -/
theorem matrixSpectrum_signedLapMatrix_cycleThree :
    matrixSpectrum ((SimpleGraph.cycleGraph 3).signedLapMatrix
      (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3)) ℝ) = {0, 3, 3} := by
  rw [matrixSpectrum_def, charpoly_signedLapMatrix_cycleThree]
  have h1 : (Polynomial.X : ℝ[X]) ≠ 0 := Polynomial.X_ne_zero
  have h2 : (Polynomial.X - 3 : ℝ[X]) ^ 2 ≠ 0 :=
    pow_ne_zero _ (by simpa [Polynomial.C_ofNat] using Polynomial.X_sub_C_ne_zero (3 : ℝ))
  rw [Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X, Polynomial.roots_pow]
  have r2 : (Polynomial.X - 3 : ℝ[X]).roots = {3} := by
    simpa [Polynomial.C_ofNat] using Polynomial.roots_X_sub_C (3 : ℝ)
  rw [r2]
  simp only [Multiset.nsmul_singleton, Multiset.replicate_succ, Multiset.replicate_zero,
    Multiset.insert_eq_cons, ← Multiset.singleton_add]
  ac_rfl

/-- `(pathGraph 2, allPositive)` is `(1, 1)`-co-regular. -/
theorem isCoRegular_pathTwo :
    SimpleGraph.IsCoRegular (SimpleGraph.allPositiveSignature (SimpleGraph.pathGraph 2)) 1 1 := by
  refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
  · fin_cases v <;> decide
  · rw [SimpleGraph.signedDegree_allPositive]
    have hd : (SimpleGraph.pathGraph 2).degree v = 1 := by fin_cases v <;> decide
    simp [hd]

/-- `A`-spectrum of `(P₂, +)`: `{-1, 1}`. -/
theorem matrixSpectrum_signedAdjMatrix_pathTwo :
    matrixSpectrum ((SimpleGraph.pathGraph 2).signedAdjMatrix
      (SimpleGraph.allPositiveSignature (SimpleGraph.pathGraph 2)) ℝ) = {-1, 1} := by
  have hchar : ((SimpleGraph.pathGraph 2).signedAdjMatrix
      (SimpleGraph.allPositiveSignature (SimpleGraph.pathGraph 2)) ℝ).charpoly =
      (Polynomial.X + 1) * (Polynomial.X - 1) := by
    rw [charpoly_fin_two]
    have h01 : (SimpleGraph.pathGraph 2).Adj 0 1 := by decide
    have h10 : (SimpleGraph.pathGraph 2).Adj 1 0 := by decide
    simp [SimpleGraph.signedAdjMatrix_apply, h01, h10]
    ring
  rw [matrixSpectrum_def, hchar]
  have h1 : (Polynomial.X + 1 : ℝ[X]) ≠ 0 := by
    simpa [sub_neg_eq_add] using Polynomial.X_sub_C_ne_zero (-1 : ℝ)
  have h2 : (Polynomial.X - 1 : ℝ[X]) ≠ 0 := by
    simpa [Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℝ)
  rw [Polynomial.roots_mul (mul_ne_zero h1 h2)]
  have r1 : (Polynomial.X + 1 : ℝ[X]).roots = {-1} := by
    simpa [sub_neg_eq_add] using Polynomial.roots_X_sub_C (-1 : ℝ)
  have r2 : (Polynomial.X - 1 : ℝ[X]).roots = {1} := by
    simpa [Polynomial.C_1] using Polynomial.roots_X_sub_C (1 : ℝ)
  rw [r1, r2]
  rfl

/-- `Q`-spectrum of `(P₂, +)`: `{0, 2}`. -/
theorem matrixSpectrum_signedSignlessLapMatrix_pathTwo :
    matrixSpectrum ((SimpleGraph.pathGraph 2).signedSignlessLapMatrix
      (SimpleGraph.allPositiveSignature (SimpleGraph.pathGraph 2)) ℝ) = {0, 2} := by
  have hchar : ((SimpleGraph.pathGraph 2).signedSignlessLapMatrix
      (SimpleGraph.allPositiveSignature (SimpleGraph.pathGraph 2)) ℝ).charpoly =
      Polynomial.X * (Polynomial.X - 2) := by
    rw [charpoly_fin_two]
    have hdeg (v : Fin 2) : (SimpleGraph.pathGraph 2).degree v = 1 := by fin_cases v <;> decide
    have h01 : (SimpleGraph.pathGraph 2).Adj 0 1 := by decide
    have h10 : (SimpleGraph.pathGraph 2).Adj 1 0 := by decide
    simp [SimpleGraph.signedSignlessLapMatrix_apply_eq,
      SimpleGraph.signedSignlessLapMatrix_apply_ne, hdeg, h01, h10]
    ring
  rw [matrixSpectrum_def, hchar]
  have h1 : (Polynomial.X : ℝ[X]) ≠ 0 := Polynomial.X_ne_zero
  have h2 : (Polynomial.X - 2 : ℝ[X]) ≠ 0 := by
    simpa [Polynomial.C_ofNat] using Polynomial.X_sub_C_ne_zero (2 : ℝ)
  rw [Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X]
  have r2 : (Polynomial.X - 2 : ℝ[X]).roots = {2} := by
    simpa [Polynomial.C_ofNat] using Polynomial.roots_X_sub_C (2 : ℝ)
  rw [r2]
  rfl

/-- `L`-spectrum of `(P₂, +)`: `{0, 2}`. -/
theorem matrixSpectrum_signedLapMatrix_pathTwo :
    matrixSpectrum ((SimpleGraph.pathGraph 2).signedLapMatrix
      (SimpleGraph.allPositiveSignature (SimpleGraph.pathGraph 2)) ℝ) = {0, 2} := by
  have hchar : ((SimpleGraph.pathGraph 2).signedLapMatrix
      (SimpleGraph.allPositiveSignature (SimpleGraph.pathGraph 2)) ℝ).charpoly =
      Polynomial.X * (Polynomial.X - 2) := by
    rw [charpoly_fin_two]
    have hdeg (v : Fin 2) : (SimpleGraph.pathGraph 2).degree v = 1 := by fin_cases v <;> decide
    have h01 : (SimpleGraph.pathGraph 2).Adj 0 1 := by decide
    have h10 : (SimpleGraph.pathGraph 2).Adj 1 0 := by decide
    simp [SimpleGraph.signedLapMatrix_apply_eq,
      SimpleGraph.signedLapMatrix_apply_ne, hdeg, h01, h10]
    ring
  rw [matrixSpectrum_def, hchar]
  have h1 : (Polynomial.X : ℝ[X]) ≠ 0 := Polynomial.X_ne_zero
  have h2 : (Polynomial.X - 2 : ℝ[X]) ≠ 0 := by
    simpa [Polynomial.C_ofNat] using Polynomial.X_sub_C_ne_zero (2 : ℝ)
  rw [Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X]
  have r2 : (Polynomial.X - 2 : ℝ[X]).roots = {2} := by
    simpa [Polynomial.C_ofNat] using Polynomial.roots_X_sub_C (2 : ℝ)
  rw [r2]
  rfl

/-- Mapping a function over `hM.eigenvalues₀` agrees with mapping over `matrixSpectrum M`. -/
theorem map_eigenvalues₀_eq_map_matrixSpectrum {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    Finset.univ.val.map (fun i ↦ f (hM.eigenvalues₀ i)) = (matrixSpectrum M).map f := by
  rw [matrixSpectrum_eq_map_eigenvalues₀ hM, Multiset.map_map]
  rfl

/-- Filtering and mapping over `hM.eigenvalues₀` agrees with filtering and mapping over
`matrixSpectrum M`. -/
theorem filter_eigenvalues₀_map_eq_filter_matrixSpectrum {V : Type*} [Fintype V]
    [DecidableEq V] {M : Matrix V V ℝ} (hM : M.IsHermitian) (p : ℝ → Prop) [DecidablePred p]
    (f : ℝ → ℝ) :
    (Finset.univ.filter fun j ↦ p (hM.eigenvalues₀ j)).val.map (fun j ↦ f (hM.eigenvalues₀ j)) =
      ((matrixSpectrum M).filter p).map f := by
  rw [matrixSpectrum_eq_map_eigenvalues₀ hM, Multiset.filter_map, Multiset.map_map]
  rfl

/-- Filtering over `hM.eigenvalues₀` agrees with filtering over `matrixSpectrum M`. -/
theorem filter_eigenvalues₀_eq_filter_matrixSpectrum {V : Type*} [Fintype V]
    [DecidableEq V] {M : Matrix V V ℝ} (hM : M.IsHermitian) (p : ℝ → Prop) [DecidablePred p] :
    (Finset.univ.filter fun j ↦ p (hM.eigenvalues₀ j)).val.map hM.eigenvalues₀ =
      (matrixSpectrum M).filter p := by
  simpa using filter_eigenvalues₀_map_eq_filter_matrixSpectrum hM p id

/-- Multiplicity of `m` in `hM.eigenvalues₀` equals `(matrixSpectrum M).count m`. -/
theorem count_eigenvalues₀_eq_count_matrixSpectrum {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) (m : ℝ) :
    (Finset.univ.filter fun j ↦ hM.eigenvalues₀ j = m).card = (matrixSpectrum M).count m := by
  rw [matrixSpectrum_eq_map_eigenvalues₀ hM, Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  simp_rw [eq_comm]

private lemma sqrt_twelve : Real.sqrt 12 = 2 * Real.sqrt 3 := by
  rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

private lemma sqrt_forty_eight : Real.sqrt 48 = 4 * Real.sqrt 3 := by
  rw [show (48 : ℝ) = 4 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

/-- Exact `A`-spectrum multiset of `(C₃, +, +1) * (P₂, +, +1)`:
`{-1, -1, -1, √3, √3, -√3, -√3, (3 + √33)/2, (3 - √33)/2}`. -/
theorem example_A_spectrum :
    matrixSpectrum
        ((nbhdCoronaGraph (SimpleGraph.cycleGraph 3) (SimpleGraph.pathGraph 2)).signedAdjMatrix
          (nbhdCoronaSig (SimpleGraph.cycleGraph 3) (SimpleGraph.pathGraph 2)
            (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3))
            (SimpleGraph.allPositiveSignature (SimpleGraph.pathGraph 2))
            (SimpleGraph.canonicalMark
              (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3)))
            (SimpleGraph.canonicalMark
              (SimpleGraph.allPositiveSignature (SimpleGraph.pathGraph 2)))) ℝ) =
      {-1, -1, -1, Real.sqrt 3, Real.sqrt 3, -Real.sqrt 3, -Real.sqrt 3,
        (3 + Real.sqrt 33) / 2, (3 - Real.sqrt 33) / 2} := by
  have hμ₁ : IsMarkConsistent (SimpleGraph.cycleGraph 3)
      (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3))
      (SimpleGraph.canonicalMark (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3))) :=
    fun _ _ _ ↦ by simp [SimpleGraph.canonicalMark_allPositive]
  have hspec := matrixSpectrum_signedAdjMatrix_nbhdCorona_of_isCoRegular_canonical hμ₁
    isCoRegular_pathTwo
  dsimp only at hspec
  rw [hspec]
  simp only [Int.cast_one]
  have hM₁ := (SimpleGraph.cycleGraph 3).isHermitian_signedAdjMatrix
    (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3)) ℝ
  have hM₂ := (SimpleGraph.pathGraph 2).isHermitian_signedAdjMatrix
    (SimpleGraph.allPositiveSignature (SimpleGraph.pathGraph 2)) ℝ
  rw [count_eigenvalues₀_eq_count_matrixSpectrum hM₂, matrixSpectrum_signedAdjMatrix_pathTwo]
  have hc : (({-1, 1} : Multiset ℝ).count 1) = 1 := by
    simp [show (-1 : ℝ) ≠ 1 by norm_num]
  have hf := filter_eigenvalues₀_eq_filter_matrixSpectrum hM₂ (· ≠ 1)
  rw [hc, hf, matrixSpectrum_signedAdjMatrix_pathTwo,
    map_eigenvalues₀_eq_map_matrixSpectrum hM₁,
    map_eigenvalues₀_eq_map_matrixSpectrum hM₁,
    matrixSpectrum_signedAdjMatrix_cycleThree]
  have hfil : (({-1, 1} : Multiset ℝ).filter (· ≠ 1)) = {-1} := by
    simp [Multiset.filter_singleton, show (-1 : ℝ) ≠ 1 by norm_num]
  have hp1 : adjCoRegularEigenRootPlus 1 2 (-1) = Real.sqrt 3 := by
    rw [adjCoRegularEigenRootPlus_def]
    norm_num [sqrt_twelve]
  have hm1 : adjCoRegularEigenRootMinus 1 2 (-1) = -Real.sqrt 3 := by
    rw [adjCoRegularEigenRootMinus_def]
    norm_num [sqrt_twelve]
    ring
  have hp2 : adjCoRegularEigenRootPlus 1 2 2 = (3 + Real.sqrt 33) / 2 := by
    rw [adjCoRegularEigenRootPlus_def]
    norm_num
  have hm2 : adjCoRegularEigenRootMinus 1 2 2 = (3 - Real.sqrt 33) / 2 := by
    rw [adjCoRegularEigenRootMinus_def]
    norm_num
  rw [hfil]
  simp only [Nat.sub_self, mul_zero, Multiset.replicate_zero, zero_add, Fintype.card_fin,
    Multiset.nsmul_singleton, Multiset.replicate_succ, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.map_singleton, hp1, hp2, hm1, hm2]
  simp only [← Multiset.singleton_add]
  ac_rfl

/-- Exact `Q`-spectrum multiset of `(C₃, +, +1) * (P₂, +, +1)`:
`{2, 2, 2, 3, 3, 6, 6, 6 + 2√3, 6 - 2√3}`. -/
theorem example_Q_spectrum :
    matrixSpectrum
        ((nbhdCoronaGraph (SimpleGraph.cycleGraph 3)
            (SimpleGraph.pathGraph 2)).signedSignlessLapMatrix
          (nbhdCoronaSig (SimpleGraph.cycleGraph 3) (SimpleGraph.pathGraph 2)
            (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3))
            (SimpleGraph.allPositiveSignature (SimpleGraph.pathGraph 2))
            (SimpleGraph.canonicalMark
              (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3)))
            (SimpleGraph.canonicalMark
              (SimpleGraph.allPositiveSignature (SimpleGraph.pathGraph 2)))) ℝ) =
      {2, 2, 2, 3, 3, 6, 6, 6 + 2 * Real.sqrt 3, 6 - 2 * Real.sqrt 3} := by
  have hreg : (SimpleGraph.cycleGraph 3).IsRegularOfDegree 2 := fun v ↦ by fin_cases v <;> decide
  have hμ₁ : IsMarkConsistent (SimpleGraph.cycleGraph 3)
      (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3))
      (SimpleGraph.canonicalMark (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3))) :=
    fun _ _ _ ↦ by simp [SimpleGraph.canonicalMark_allPositive]
  have hspec := matrixSpectrum_signedSignlessLapMatrix_nbhdCorona_of_isCoRegular_canonical hreg hμ₁
    isCoRegular_pathTwo
  dsimp only at hspec
  rw [hspec]
  simp only [Int.cast_one, Nat.cast_one, Nat.cast_ofNat]
  rw [show (2 : ℝ) + 1 + 1 = 4 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num]
  have hM₁ := (SimpleGraph.cycleGraph 3).isHermitian_signedSignlessLapMatrix
    (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3)) ℝ
  have hM₂ := (SimpleGraph.pathGraph 2).isHermitian_signedSignlessLapMatrix
    (SimpleGraph.allPositiveSignature (SimpleGraph.pathGraph 2)) ℝ
  rw [matrixSpectrum_signedSignlessLapMatrix_pathTwo]
  have hc : (({0, 2} : Multiset ℝ).count 2) = 1 := by
    simp [show (0 : ℝ) ≠ 2 by norm_num]
  have hf := filter_eigenvalues₀_map_eq_filter_matrixSpectrum hM₂ (· ≠ 2) (· + (2 : ℝ))
  rw [hc, hf, matrixSpectrum_signedSignlessLapMatrix_pathTwo,
    map_eigenvalues₀_eq_map_matrixSpectrum hM₁,
    map_eigenvalues₀_eq_map_matrixSpectrum hM₁,
    matrixSpectrum_signedSignlessLapMatrix_cycleThree]
  have hfil : (({0, 2} : Multiset ℝ).filter (· ≠ 2)) = {0} := by
    simp [Multiset.filter_singleton, show (0 : ℝ) ≠ 2 by norm_num]
  have hp1 : qlCoRegularEigenRootPlus 2 (1 + 1) 2 1 = 6 := by
    rw [qlCoRegularEigenRootPlus_def]
    norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hm1 : qlCoRegularEigenRootMinus 2 (1 + 1) 2 1 = 3 := by
    rw [qlCoRegularEigenRootMinus_def]
    norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hp4 : qlCoRegularEigenRootPlus 2 (1 + 1) 2 4 = 6 + 2 * Real.sqrt 3 := by
    rw [qlCoRegularEigenRootPlus_def]
    norm_num [sqrt_forty_eight]
    ring
  have hm4 : qlCoRegularEigenRootMinus 2 (1 + 1) 2 4 = 6 - 2 * Real.sqrt 3 := by
    rw [qlCoRegularEigenRootMinus_def]
    norm_num [sqrt_forty_eight]
    ring
  rw [hfil]
  simp only [Nat.sub_self, mul_zero, Multiset.replicate_zero, zero_add, Fintype.card_fin,
    Multiset.map_singleton, Multiset.nsmul_singleton, Multiset.replicate_succ,
    Multiset.insert_eq_cons, Multiset.map_cons, hp1, hp4, hm1, hm4]
  simp only [← Multiset.singleton_add]
  ac_rfl

/-- Exact `L`-spectrum multiset of `(C₃, +, +1) * (P₂, +, +1)`:
`{4, 4, 4, 0, 6, (9 + √33)/2, (9 + √33)/2, (9 - √33)/2, (9 - √33)/2}`. -/
theorem example_L_spectrum :
    matrixSpectrum
        ((nbhdCoronaGraph (SimpleGraph.cycleGraph 3) (SimpleGraph.pathGraph 2)).signedLapMatrix
          (nbhdCoronaSig (SimpleGraph.cycleGraph 3) (SimpleGraph.pathGraph 2)
            (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3))
            (SimpleGraph.allPositiveSignature (SimpleGraph.pathGraph 2))
            (SimpleGraph.canonicalMark
              (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3)))
            (SimpleGraph.canonicalMark
              (SimpleGraph.allPositiveSignature (SimpleGraph.pathGraph 2)))) ℝ) =
      {4, 4, 4, 0, 6, (9 + Real.sqrt 33) / 2, (9 + Real.sqrt 33) / 2,
        (9 - Real.sqrt 33) / 2, (9 - Real.sqrt 33) / 2} := by
  have hreg : (SimpleGraph.cycleGraph 3).IsRegularOfDegree 2 := fun v ↦ by fin_cases v <;> decide
  have hμ₁ : IsMarkConsistent (SimpleGraph.cycleGraph 3)
      (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3))
      (SimpleGraph.canonicalMark (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3))) :=
    fun _ _ _ ↦ by simp [SimpleGraph.canonicalMark_allPositive]
  have hspec := matrixSpectrum_signedLapMatrix_nbhdCorona_of_isCoRegular_canonical hreg hμ₁
    isCoRegular_pathTwo
  dsimp only at hspec
  rw [hspec]
  simp only [Int.cast_one, Nat.cast_one, Nat.cast_ofNat]
  rw [show (2 : ℝ) + 1 - 1 = 2 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num]
  have hM₁ := (SimpleGraph.cycleGraph 3).isHermitian_signedLapMatrix
    (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3)) ℝ
  have hM₂ := (SimpleGraph.pathGraph 2).isHermitian_signedLapMatrix
    (SimpleGraph.allPositiveSignature (SimpleGraph.pathGraph 2)) ℝ
  rw [matrixSpectrum_signedLapMatrix_pathTwo]
  have hc : (({0, 2} : Multiset ℝ).count 0) = 1 := by simp
  have hf := filter_eigenvalues₀_map_eq_filter_matrixSpectrum hM₂ (· ≠ 0) (· + (2 : ℝ))
  rw [hc, hf, matrixSpectrum_signedLapMatrix_pathTwo,
    map_eigenvalues₀_eq_map_matrixSpectrum hM₁,
    map_eigenvalues₀_eq_map_matrixSpectrum hM₁,
    matrixSpectrum_signedLapMatrix_cycleThree]
  have hfil : (({0, 2} : Multiset ℝ).filter (· ≠ 0)) = {2} := by
    simp [Multiset.filter_singleton]
  have hp0 : qlCoRegularEigenRootPlus 2 (1 - 1) 2 0 = 6 := by
    rw [qlCoRegularEigenRootPlus_def]
    norm_num
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hm0 : qlCoRegularEigenRootMinus 2 (1 - 1) 2 0 = 0 := by
    rw [qlCoRegularEigenRootMinus_def]
    norm_num
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hp3 : qlCoRegularEigenRootPlus 2 (1 - 1) 2 3 = (9 + Real.sqrt 33) / 2 := by
    rw [qlCoRegularEigenRootPlus_def]
    norm_num
  have hm3 : qlCoRegularEigenRootMinus 2 (1 - 1) 2 3 = (9 - Real.sqrt 33) / 2 := by
    rw [qlCoRegularEigenRootMinus_def]
    norm_num
  rw [hfil]
  simp only [Nat.sub_self, mul_zero, Multiset.replicate_zero, zero_add, Fintype.card_fin,
    Multiset.map_singleton, Multiset.nsmul_singleton, Multiset.replicate_succ,
    Multiset.insert_eq_cons, Multiset.map_cons, hp0, hp3, hm0, hm3,
    show (2 : ℝ) + 2 = 4 by norm_num]
  simp only [← Multiset.singleton_add]
  ac_rfl

end PaperExampleC3P2

end Papers.arxiv_2310_12814
