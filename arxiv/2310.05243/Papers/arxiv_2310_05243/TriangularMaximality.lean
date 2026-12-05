module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: D. Efimov, M. Sydorov, K. Sysak,
"On maximality of some solvable and locally nilpotent subalgebras of the Lie algebra W_n(K)",
arXiv:2310.05243 (v1), https://arxiv.org/abs/2310.05243v1. Original paper copyright (c) 2023
D. Efimov, M. Sydorov, K. Sysak, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Papers.arxiv_2310_05243.TriangularProperties

/-!
# Maximality of the Triangular Locally Nilpotent Subalgebra of Polynomial Derivations

Repaired commutator formulas for Equation `(1)`, concrete counterexamples over
$\mathbb{C}[x_1, x_2]$ to the literal printed right-hand side of Equation `(1)`, and Theorem 1
proving that $u_n(K)$ is a maximal locally nilpotent Lie subalgebra of
$W_n(K) = \mathrm{Der}_K(K[x_1, \dots, x_n])$ over every characteristic-zero field $K$,
following Section 2 of Efimov, Sydorov, and Sysak (`arXiv:2310.05243v1`).

## Main declarations

- **Repaired Equation `(1)` identities and counterexamples over $\mathbb{C}[x_1, x_2]$**:
  `Papers.arxiv_2310_05243.lie_X_smul_pderiv_upperLinear`,
  `Papers.arxiv_2310_05243.lie_lie_X_smul_pderiv_upperLinear`,
  `Papers.arxiv_2310_05243.eq2_expansion_counterexample_complex`,
  `Papers.arxiv_2310_05243.eq2_double_commutator_counterexample_complex`.
- **Maximality of $u_n(K)$ among locally nilpotent Lie subalgebras (Theorem 1)**:
  `Papers.arxiv_2310_05243.maximal_isLocallyNilpotent_triangularSubalgebra`,
  `Papers.arxiv_2310_05243.instNontrivialTriangularSubalgebra`,
  `Papers.arxiv_2310_05243.triangularSubalgebra_complex_three_witness`.

## Source correspondence

- `\label{eq2}` (Section 2, Equation `(1)` and lines 163–168):
  `Papers.arxiv_2310_05243.lie_X_smul_pderiv_upperLinear`,
  `Papers.arxiv_2310_05243.lie_lie_X_smul_pderiv_upperLinear`,
  `Papers.arxiv_2310_05243.eq2_expansion_counterexample_complex`,
  `Papers.arxiv_2310_05243.eq2_double_commutator_counterexample_complex`.
- `\label{th1}` (Section 2, Theorem 1):
  `Papers.arxiv_2310_05243.maximal_isLocallyNilpotent_triangularSubalgebra`,
  `Papers.arxiv_2310_05243.instNontrivialTriangularSubalgebra`,
  `Papers.arxiv_2310_05243.triangularSubalgebra_complex_three_witness`.

## Formalization Notes

- **Section 2, Equation `(1)` (`\label{eq2}`, `main.tex` lines 163–168 of `arXiv:2310.05243v1`)**:
  For $D = \sum_{a=1}^n \sum_{b=a}^n \lambda_{a,b} x_b \partial_a$ and $i < j$, Equation `(1)`
  writes the subtracted sum in $[x_i \partial_j, D]$ as
  $-(\lambda_{1,i} x_i + \dots + \lambda_{j,i} x_i)\partial_j$ rather than
  $-\sum_{b=i}^n \lambda_{i,b} x_b \partial_j$, and line 168 states
  $[[x_i \partial_j, D], x_i \partial_j] = \lambda_{i,j} x_i \partial_j$ rather than
  $2 \lambda_{i,j} x_i \partial_j$ (omitting the second $+\lambda_{i,j} x_i \partial_j$ term coming
  from $-[\lambda_{i,j} x_j \partial_j, x_i \partial_j]$). Both statements are disproved on
  $\mathbb{C}[x_1, x_2]$ at $D = x_2 \partial_1$ by
  `Papers.arxiv_2310_05243.eq2_expansion_counterexample_complex` and
  `Papers.arxiv_2310_05243.eq2_double_commutator_counterexample_complex`, and repaired in
  general by `Papers.arxiv_2310_05243.lie_X_smul_pderiv_upperLinear` and
  `Papers.arxiv_2310_05243.lie_lie_X_smul_pderiv_upperLinear`. Because $\mathrm{char}(K) = 0$,
  $2 \lambda_{i,j} \ne 0 \iff \lambda_{i,j} \ne 0$, so Theorem 1 holds unchanged.
-/

public section

namespace Papers.arxiv_2310_05243

open MvPolynomial
open scoped Nat

/-! ### 1. Repaired Equation `(1)` identity and counterexamples over `ℂ[x_1, x_2]` -/

private theorem lie_pderiv_pderiv {σ R : Type*} [CommRing R] (i j : σ) :
    ⁅(pderiv i : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)),
      (pderiv j : Derivation R (MvPolynomial σ R) (MvPolynomial σ R))⁆ = 0 :=
  derivation_ext fun k ↦ by
    rw [Derivation.commutator_apply, zero_apply, sub_eq_zero]
    exact pderiv_comm i j (X k)

private theorem lie_X_smul_pderiv_X_smul_pderiv {σ R : Type*} [CommRing R] [DecidableEq σ]
    (i j a b : σ) :
    ⁅((X i : MvPolynomial σ R) • pderiv (R := R) j :
        Derivation R (MvPolynomial σ R) (MvPolynomial σ R)),
      ((X b : MvPolynomial σ R) • pderiv (R := R) a :
        Derivation R (MvPolynomial σ R) (MvPolynomial σ R))⁆ =
      (if j = b then ((X i : MvPolynomial σ R) • pderiv (R := R) a) else 0) -
        (if a = i then ((X b : MvPolynomial σ R) • pderiv (R := R) j) else 0) := by
  rw [lie_smul_smul_of_lie_eq_zero _ _ (lie_pderiv_pderiv j a)]
  congr 1
  · by_cases hjb : j = b
    · subst hjb; simp
    · rw [pderiv_X_of_ne (Ne.symm hjb), mul_zero, zero_smul, ite_eq_right hjb]
  · by_cases hai : a = i
    · subst hai; simp
    · rw [pderiv_X_of_ne (Ne.symm hai), mul_zero, zero_smul, ite_eq_right hai]

/-- Repaired commutator expansion for an upper-triangular linear derivation
`D = ∑ a, ∑ b, Λ a b • (X b • pderiv a)` with `Λ a b = 0` whenever `b < a`:
`⁅X i • pderiv j, D⁆` equals
`(∑ a ≤ j, Λ a j • (X i • pderiv a)) - (∑ b ≥ i, Λ i b • (X b • pderiv j))`. -/
theorem lie_X_smul_pderiv_upperLinear {n : ℕ} {K : Type*} [CommRing K] (i j : Fin n)
    {Λ : Fin n → Fin n → K} (hΛ : ∀ a b : Fin n, b < a → Λ a b = 0) :
    ⁅((X i : MvPolynomial (Fin n) K) • pderiv j :
        Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)),
      ∑ a : Fin n, ∑ b : Fin n, Λ a b • ((X b : MvPolynomial (Fin n) K) • pderiv a :
        Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))⁆ =
      (∑ a ∈ Finset.univ.filter (· ≤ j),
        Λ a j • ((X i : MvPolynomial (Fin n) K) • pderiv a :
          Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))) -
      (∑ b ∈ Finset.univ.filter (i ≤ ·),
        Λ i b • ((X b : MvPolynomial (Fin n) K) • pderiv j :
          Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))) := by
  simp_rw [lie_sum, lie_smul, lie_X_smul_pderiv_X_smul_pderiv, smul_sub, Finset.sum_sub_distrib]
  congr 1
  · have hinner : ∀ a : Fin n,
        (∑ b : Fin n, Λ a b •
          (if j = b then ((X i : MvPolynomial (Fin n) K) • pderiv (R := K) a :
            Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) else 0)) =
          Λ a j • ((X i : MvPolynomial (Fin n) K) • pderiv (R := K) a :
            Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) := fun a ↦ by
      rw [Finset.sum_eq_single j]
      · rw [ite_eq_left rfl]
      · intro b _ hbj; rw [ite_eq_right (Ne.symm hbj), smul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp_rw [hinner]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ j)]
    have hrest :
        (∑ a ∈ Finset.univ.filter (fun x : Fin n ↦ ¬ x ≤ j),
          Λ a j • ((X i : MvPolynomial (Fin n) K) • pderiv (R := K) a :
            Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        rw [hΛ a j (lt_of_not_ge (Finset.mem_filter.mp ha).2), zero_smul]
    rw [hrest, add_zero]
  · rw [Finset.sum_comm]
    have hinner : ∀ b : Fin n,
        (∑ a : Fin n, Λ a b •
          (if a = i then ((X b : MvPolynomial (Fin n) K) • pderiv (R := K) j :
            Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) else 0)) =
          Λ i b • ((X b : MvPolynomial (Fin n) K) • pderiv (R := K) j :
            Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) := fun b ↦ by
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left rfl]
      · intro a _ hai; rw [ite_eq_right hai, smul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (i ≤ ·)]
    have hrest :
        (∑ b ∈ Finset.univ.filter (fun x : Fin n ↦ ¬ i ≤ x),
          Λ i b • ((X b : MvPolynomial (Fin n) K) • pderiv (R := K) j :
            Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by
        rw [hΛ i b (lt_of_not_ge (Finset.mem_filter.mp hb).2), zero_smul]
    rw [hrest, add_zero]

/-- Repaired double-commutator identity for `i < j` and an upper-triangular linear derivation
`D = ∑ a, ∑ b, Λ a b • (X b • pderiv a)` with `Λ a b = 0` whenever `b < a`:
`⁅⁅X i • pderiv j, D⁆, X i • pderiv j⁆ = (2 * Λ i j) • (X i • pderiv j)`. -/
theorem lie_lie_X_smul_pderiv_upperLinear {n : ℕ} {K : Type*} [CommRing K] {i j : Fin n}
    (hij : i < j) {Λ : Fin n → Fin n → K} (hΛ : ∀ a b : Fin n, b < a → Λ a b = 0) :
    ⁅⁅((X i : MvPolynomial (Fin n) K) • pderiv j :
          Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)),
        ∑ a : Fin n, ∑ b : Fin n, Λ a b • ((X b : MvPolynomial (Fin n) K) • pderiv a :
          Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))⁆,
      ((X i : MvPolynomial (Fin n) K) • pderiv j :
        Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))⁆ =
      (2 * Λ i j) • ((X i : MvPolynomial (Fin n) K) • pderiv j :
        Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) := by
  let W := Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)
  have hne : j ≠ i := (Fin.ne_of_lt hij).symm
  rw [lie_X_smul_pderiv_upperLinear i j hΛ, sub_lie, sum_lie, sum_lie]
  have hsum1 :
      (∑ a ∈ Finset.univ.filter (· ≤ j),
        ⁅Λ a j • ((X i : MvPolynomial (Fin n) K) • pderiv a : W),
          ((X i : MvPolynomial (Fin n) K) • pderiv j : W)⁆) =
        Λ i j • ((X i : MvPolynomial (Fin n) K) • pderiv j : W) := by
    rw [Finset.sum_eq_single i]
    · rw [smul_lie, lie_X_smul_pderiv_X_smul_pderiv]; simp [hne]
    · intro a _ hai; rw [smul_lie, lie_X_smul_pderiv_X_smul_pderiv]; simp [hai, hne]
    · intro hi; simp [le_of_lt hij] at hi
  have hsum2 :
      (∑ b ∈ Finset.univ.filter (i ≤ ·),
        ⁅Λ i b • ((X b : MvPolynomial (Fin n) K) • pderiv j : W),
          ((X i : MvPolynomial (Fin n) K) • pderiv j : W)⁆) =
        -(Λ i j • ((X i : MvPolynomial (Fin n) K) • pderiv j : W)) := by
    rw [Finset.sum_eq_single j]
    · rw [smul_lie, lie_X_smul_pderiv_X_smul_pderiv]; simp [hne]
    · intro b _ hbj; rw [smul_lie, lie_X_smul_pderiv_X_smul_pderiv]; simp [Ne.symm hbj, hne]
    · intro hj; simp [le_of_lt hij] at hj
  rw [hsum1, hsum2, sub_neg_eq_add, two_mul, add_smul]

/-- Concrete counterexample over `ℂ[X_0, X_1]` to the literal printed expansion in Equation `(1)`
at `n = 2`, `i = 0`, `j = 1`, and `D = X_1 ∂_0 ∉ triangularSubalgebra 2 ℂ`:
`⁅X_0 ∂_1, X_1 ∂_0⁆ = X_0 ∂_0 - X_1 ∂_1`, which differs from the literal printed expression
`X_0 ∂_0`. -/
theorem eq2_expansion_counterexample_complex :
    ((X 1 : MvPolynomial (Fin 2) ℂ) • pderiv (R := ℂ) (0 : Fin 2)) ∉ triangularSubalgebra 2 ℂ ∧
    ⁅((X 0 : MvPolynomial (Fin 2) ℂ) • pderiv (R := ℂ) (1 : Fin 2)),
      ((X 1 : MvPolynomial (Fin 2) ℂ) • pderiv (R := ℂ) (0 : Fin 2))⁆ =
      ((X 0 : MvPolynomial (Fin 2) ℂ) • pderiv (R := ℂ) (0 : Fin 2)) -
        ((X 1 : MvPolynomial (Fin 2) ℂ) • pderiv (R := ℂ) (1 : Fin 2)) ∧
    ⁅((X 0 : MvPolynomial (Fin 2) ℂ) • pderiv (R := ℂ) (1 : Fin 2)),
      ((X 1 : MvPolynomial (Fin 2) ℂ) • pderiv (R := ℂ) (0 : Fin 2))⁆ ≠
      ((X 0 : MvPolynomial (Fin 2) ℂ) • pderiv (R := ℂ) (0 : Fin 2)) := by
  let W₂ := Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ)
  have hnot : ((X 1 : MvPolynomial (Fin 2) ℂ) • pderiv 0 : W₂) ∉ triangularSubalgebra 2 ℂ := by
    intro hmem
    have h0 := (mem_triangularSubalgebra_iff _).mp hmem 0
    rw [smul_apply, pderiv_X_self, smul_eq_mul, mul_one, X_mem_supported] at h0
    exact Nat.not_lt_zero _ h0
  have hlie :
      ⁅((X 0 : MvPolynomial (Fin 2) ℂ) • pderiv 1 : W₂),
        ((X 1 : MvPolynomial (Fin 2) ℂ) • pderiv 0 : W₂)⁆ =
        ((X 0 : MvPolynomial (Fin 2) ℂ) • pderiv 0 : W₂) -
          ((X 1 : MvPolynomial (Fin 2) ℂ) • pderiv 1 : W₂) := by
    rw [lie_X_smul_pderiv_X_smul_pderiv]; simp
  refine ⟨hnot, hlie, ?_⟩
  rw [hlie]; intro heq
  have hval := DFunLike.congr_fun heq (X 1)
  simp only [sub_apply, smul_apply,
    pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
    pderiv_X_self, smul_eq_mul, mul_zero, mul_one, zero_sub, neg_eq_zero] at hval
  exact X_ne_zero 1 hval

/-- Concrete counterexample over `ℂ[X_0, X_1]` showing that the double commutator
`⁅⁅X_0 ∂_1, X_1 ∂_0⁆, X_0 ∂_1⁆` equals `2 • (X_0 ∂_1)` rather than `1 • (X_0 ∂_1)`. -/
theorem eq2_double_commutator_counterexample_complex :
    ⁅⁅((X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) • pderiv (R := ℂ) (1 : Fin 2)),
      ((X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) • pderiv (R := ℂ) (0 : Fin 2))⁆,
      ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) • pderiv (R := ℂ) (1 : Fin 2))⁆ =
      (2 : ℂ) • ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) • pderiv (R := ℂ) (1 : Fin 2)) ∧
    ⁅⁅((X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) • pderiv (R := ℂ) (1 : Fin 2)),
      ((X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) • pderiv (R := ℂ) (0 : Fin 2))⁆,
      ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) • pderiv (R := ℂ) (1 : Fin 2))⁆ ≠
      (1 : ℂ) • ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) • pderiv (R := ℂ) (1 : Fin 2)) := by
  let W₂ := Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ)
  have hdbl :
      ⁅⁅((X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) • pderiv (1 : Fin 2) : W₂),
        ((X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) • pderiv (0 : Fin 2) : W₂)⁆,
        ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) • pderiv (1 : Fin 2) : W₂)⁆ =
        (2 : ℂ) • ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) • pderiv (1 : Fin 2) : W₂) := by
    rw [eq2_expansion_counterexample_complex.2.1, sub_lie, lie_X_smul_pderiv_X_smul_pderiv,
      lie_X_smul_pderiv_X_smul_pderiv]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp [h10, two_smul]
  refine ⟨hdbl, ?_⟩
  rw [hdbl]; intro heq
  have hval := DFunLike.congr_fun heq (X 1)
  simp only [smul_apply, pderiv_X_self, smul_eq_mul, mul_one, one_smul] at hval
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) ℂ ↦ p.coeff (Finsupp.single 0 1)) hval
  rw [coeff_smul, coeff_X, ite_eq_left rfl, smul_eq_mul, mul_one] at hcoeff
  norm_num at hcoeff

/-! ### 2. Maximality of $u_n(K)$ among locally nilpotent Lie subalgebras (Theorem 1) -/

private theorem X_smul_pderiv_ne_zero {n : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    (i j : Fin n) :
    ((X i : MvPolynomial (Fin n) K) • pderiv j :
      Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) ≠ 0 := by
  intro h0
  have hval := DFunLike.congr_fun h0 (X j)
  rw [smul_apply, pderiv_X_self, smul_eq_mul, mul_one, zero_apply] at hval
  exact X_ne_zero i hval

private theorem pderiv_ne_zero {n : ℕ} {K : Type*} [CommRing K] [Nontrivial K] (i : Fin n) :
    (pderiv i : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) ≠ 0 := by
  intro h0
  have hval := DFunLike.congr_fun h0 (X i)
  rw [pderiv_X_self, zero_apply] at hval
  exact one_ne_zero hval

private theorem false_of_lie_eq_smul_mem {n : ℕ} {K : Type*} [Field K]
    {S : LieSubalgebra K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))}
    [LieAlgebra.IsLocallyNilpotent S]
    {x y : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)} {c : K}
    (hx : x ∈ S) (hy : y ∈ S) (hy0 : y ≠ 0) (hc : c ≠ 0) (hlie : ⁅x, y⁆ = c • y) :
    False := by
  have hsub : ⁅(⟨x, hx⟩ : S), ⟨y, hy⟩⁆ = c • (⟨y, hy⟩ : S) := Subtype.ext hlie
  exact hy0 (congrArg Subtype.val (LieAlgebra.eq_zero_of_lie_eq_smul hsub hc))

private theorem lie_diag_X_smul_pderiv {n : ℕ} {K : Type*} [CommRing K] (μ : Fin n → K)
    {i j : Fin n} (hij : i ≠ j) :
    ⁅(∑ k : Fin n, μ k • ((X k : MvPolynomial (Fin n) K) • pderiv k :
        Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))),
      ((X i : MvPolynomial (Fin n) K) • pderiv j :
        Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))⁆ =
      (μ i - μ j) • ((X i : MvPolynomial (Fin n) K) • pderiv j :
        Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) := by
  let W := Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)
  rw [sum_lie, sub_smul]
  have hterm : ∀ k : Fin n,
      ⁅μ k • ((X k : MvPolynomial (Fin n) K) • pderiv k : W),
        ((X i : MvPolynomial (Fin n) K) • pderiv j : W)⁆ =
        (if k = i then μ i • ((X i : MvPolynomial (Fin n) K) • pderiv j : W) else 0) -
        (if k = j then μ j • ((X i : MvPolynomial (Fin n) K) • pderiv j : W) else 0) := by
    intro k
    rw [smul_lie, lie_X_smul_pderiv_X_smul_pderiv, smul_sub]
    congr 1
    · by_cases hki : k = i
      · subst hki; simp
      · simp [hki]
    · by_cases hkj : k = j
      · subst hkj; simp
      · simp [Ne.symm hkj, hkj]
  simp_rw [hterm, Finset.sum_sub_distrib]
  congr 1 <;> simp

private theorem lie_euler_pderiv {n : ℕ} {K : Type*} [CommRing K] (μ : K) (i : Fin n) :
    ⁅(∑ k : Fin n, μ • ((X k : MvPolynomial (Fin n) K) • pderiv k :
        Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))),
      (pderiv i : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))⁆ =
      (-μ) • (pderiv i : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) := by
  refine derivation_ext fun m ↦ ?_
  let E : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K) :=
    ∑ k : Fin n, μ • ((X k : MvPolynomial (Fin n) K) • pderiv k)
  have hE_X : E (X m) = μ • X m := by
    have hcoe :=
      LinearMap.congr_fun
        (Derivation.coe_sum_linearMap Finset.univ fun k : Fin n ↦
          μ • ((X k : MvPolynomial (Fin n) K) • pderiv k :
            Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)))
        (X m)
    simp only [Derivation.coeFn_coe, LinearMap.sum_apply, smul_apply] at hcoe
    change E (X m) = _
    rw [hcoe, Finset.sum_eq_single m]
    · rw [pderiv_X_self, smul_eq_mul, mul_one]
    · intro k _ hkm; rw [pderiv_X_of_ne (Ne.symm hkm), smul_zero, smul_zero]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  change ⁅E, (pderiv i : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))⁆ (X m) = _
  rw [Derivation.commutator_apply, hE_X, Derivation.map_smul, smul_apply, neg_smul]
  have hEp : E (pderiv i (X m)) = 0 := by
    by_cases him : i = m
    · subst him; rw [pderiv_X_self, Derivation.map_one_eq_zero]
    · rw [pderiv_X_of_ne (Ne.symm him), map_zero]
  rw [hEp, zero_sub]

/-- Over any characteristic-zero field `K` and `n : ℕ`, `triangularSubalgebra n K` is a maximal
locally nilpotent `K`-Lie subalgebra of polynomial derivations on `K[X_0, ..., X_{n-1}]`. -/
theorem maximal_isLocallyNilpotent_triangularSubalgebra (n : ℕ) (K : Type*) [Field K]
    [CharZero K] :
    Maximal
      (fun S : LieSubalgebra K (Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) ↦
        LieAlgebra.IsLocallyNilpotent S)
      (triangularSubalgebra n K) := by
  rw [maximal_iff_forall_gt]
  refine ⟨inferInstance, fun S hS hln ↦ ?_⟩
  obtain ⟨Λ, hΛ, hDS, hDnot⟩ := exists_upperLinear_mem_diff_triangularSubalgebra hS
  let D : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K) :=
    ∑ i : Fin n, ∑ j : Fin n, Λ i j • ((X j : MvPolynomial (Fin n) K) • pderiv i)
  have hdiag : ∀ i j : Fin n, i ≠ j → Λ i j = 0 := by
    intro i j hij_ne
    rcases lt_trichotomy i j with hij | rfl | hji
    · by_contra hΛij
      let E : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K) :=
        (X i : MvPolynomial (Fin n) K) • pderiv j
      have hES : E ∈ S := hS.le (X_smul_pderiv_mem_triangularSubalgebra K hij)
      have hEDS : ⁅E, D⁆ ∈ S := S.lie_mem hES hDS
      have hlie := lie_lie_X_smul_pderiv_upperLinear hij hΛ
      have hc : (2 : K) * Λ i j ≠ 0 := mul_ne_zero two_ne_zero hΛij
      exact false_of_lie_eq_smul_mem hEDS hES (X_smul_pderiv_ne_zero i j) hc hlie
    · exact absurd rfl hij_ne
    · exact hΛ i j hji
  have hD_eq_diag : D = ∑ i : Fin n, Λ i i • ((X i : MvPolynomial (Fin n) K) • pderiv i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · intro j _ hji; rw [hdiag i j (Ne.symm hji), zero_smul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, Λ i₀ i₀ ≠ 0 := by
    by_contra! hzero
    have hD0 : D = 0 := hD_eq_diag.trans (Finset.sum_eq_zero fun i _ ↦ by rw [hzero i, zero_smul])
    change D ∉ triangularSubalgebra n K at hDnot
    exact hDnot (hD0 ▸ (triangularSubalgebra n K).zero_mem)
  have hconst : ∀ j : Fin n, Λ j j = Λ i₀ i₀ := fun j ↦ by
    by_contra hne_val
    rcases lt_trichotomy i₀ j with hlt | rfl | hgt
    · let E : Derivation K (MvPolynomial (Fin n) K) _ := (X i₀ : MvPolynomial (Fin n) K) • pderiv j
      have hES : E ∈ S := hS.le (X_smul_pderiv_mem_triangularSubalgebra K hlt)
      have hlie : ⁅D, E⁆ = (Λ i₀ i₀ - Λ j j) • E :=
        hD_eq_diag ▸ lie_diag_X_smul_pderiv (fun k ↦ Λ k k) (Fin.ne_of_lt hlt)
      exact false_of_lie_eq_smul_mem hDS hES (X_smul_pderiv_ne_zero i₀ j)
        (sub_ne_zero.mpr (Ne.symm hne_val)) hlie
    · exact hne_val rfl
    · let E : Derivation K (MvPolynomial (Fin n) K) _ := (X j : MvPolynomial (Fin n) K) • pderiv i₀
      have hES : E ∈ S := hS.le (X_smul_pderiv_mem_triangularSubalgebra K hgt)
      have hlie : ⁅D, E⁆ = (Λ j j - Λ i₀ i₀) • E :=
        hD_eq_diag ▸ lie_diag_X_smul_pderiv (fun k ↦ Λ k k) (Fin.ne_of_lt hgt)
      exact false_of_lie_eq_smul_mem hDS hES (X_smul_pderiv_ne_zero j i₀)
        (sub_ne_zero.mpr hne_val) hlie
  have hD_euler : D = ∑ k : Fin n, Λ i₀ i₀ • ((X k : MvPolynomial (Fin n) K) • pderiv k) :=
    hD_eq_diag.trans (Finset.sum_congr rfl fun k _ ↦ by rw [hconst k])
  have hpS : (pderiv i₀ : Derivation K (MvPolynomial (Fin n) K) _) ∈ S :=
    hS.le (pderiv_mem_triangularSubalgebra K i₀)
  have hlie_euler : ⁅D, (pderiv i₀ : Derivation K _ _)⁆ = (-Λ i₀ i₀) • pderiv i₀ := by
    rw [hD_euler]; exact lie_euler_pderiv (Λ i₀ i₀) i₀
  exact false_of_lie_eq_smul_mem hDS hpS (pderiv_ne_zero i₀) (neg_ne_zero.mpr hi₀) hlie_euler

/-- Over any nontrivial commutative ring `R` and `n : ℕ` with `[NeZero n]`, the triangular Lie
subalgebra `triangularSubalgebra n R` is nontrivial. -/
instance instNontrivialTriangularSubalgebra {n : ℕ} [NeZero n] (R : Type*) [CommRing R]
    [Nontrivial R] : Nontrivial (triangularSubalgebra n R) := by
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  refine ⟨⟨⟨pderiv i₀, pderiv_mem_triangularSubalgebra R i₀⟩, 0, fun h ↦ ?_⟩⟩
  exact pderiv_ne_zero i₀ (congrArg Subtype.val h)

/-- Concrete intended-domain non-vacuity witness over the algebraically closed characteristic-zero
field `ℂ` in `n = 3` variables: `triangularSubalgebra 3 ℂ` is nontrivial, non-abelian,
non-nilpotent, and maximal among locally nilpotent `ℂ`-Lie subalgebras of polynomial derivations on
`ℂ[X_0, X_1, X_2]`. -/
theorem triangularSubalgebra_complex_three_witness :
    IsAlgClosed ℂ ∧
    Nontrivial (triangularSubalgebra 3 ℂ) ∧
    ¬ IsLieAbelian (triangularSubalgebra 3 ℂ) ∧
    ¬ LieRing.IsNilpotent (triangularSubalgebra 3 ℂ) ∧
    Maximal
      (fun S : LieSubalgebra ℂ (Derivation ℂ (MvPolynomial (Fin 3) ℂ) (MvPolynomial (Fin 3) ℂ)) ↦
        LieAlgebra.IsLocallyNilpotent S)
      (triangularSubalgebra 3 ℂ) := by
  have hnot_nil : ¬ LieRing.IsNilpotent (triangularSubalgebra 3 ℂ) :=
    not_isNilpotent_triangularSubalgebra (by decide : 2 ≤ 3) ℂ
  have hnot_ab : ¬ IsLieAbelian (triangularSubalgebra 3 ℂ) := fun _ ↦
    hnot_nil inferInstance
  exact ⟨Complex.isAlgClosed, inferInstance, hnot_ab, hnot_nil,
    maximal_isLocallyNilpotent_triangularSubalgebra 3 ℂ⟩

end Papers.arxiv_2310_05243
