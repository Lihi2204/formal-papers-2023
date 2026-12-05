module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Zig-zag-matrix algebras
   and solvable quasi-Hermitian quantum models", arXiv:2307.03439 (v1),
   https://arxiv.org/abs/2307.03439, DOI: https://doi.org/10.1088/1751-8121/ace8d5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03439.Defs
public import Papers.arxiv_2307_03439.ZigZagAlgebra
public import Papers.arxiv_2307_03439.Eigenvectors
public import PaperLib.LinearAlgebra.Matrix.PseudoHermitian
public import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Order

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pentadiagonal Metric Factorization, Quasi-Hermiticity, Completeness, and Dyson Maps

Formalization of Sections 1 and 3 of Miloslav Znojil, *"Zig-zag-matrix algebras and solvable
quasi-Hermitian quantum models"* (`arXiv:2307.03439v1`, `main.tex`),
building on `Defs`, `ZigZagAlgebra`, and `Eigenvectors`:

1. **Ketket outer-product factorization**: $\Theta(\vec{w}, \vec{q}) =
   H^{(TZZM)}(\vec{1}, \vec{q})\,\mathrm{diag}(\vec{w})\,H^{(TZZM)}(\vec{1}, \vec{q})^T$ in
   finite and infinite dimension.
2. **Hermiticity, inversion, and positive definiteness**: Real/complex Hermiticity, closed-form
   inverses `metricThetaInv`, `infMetricThetaInvRcfMatrix`, and `infMetricThetaInvColFinite`,
   positive definiteness over $\mathbb{R}$ and $\mathbb{C}$, and quadratic-form positivity on
   `ℕ →₀ ℝ`.
3. **Quasi-Hermiticity and completeness**: Intertwining $H^{(TZZM)}(\vec{a}, \vec{c})\,\Theta =
   \Theta\,H^{(ZZM)}(\vec{a}, \vec{c})$ at `tzzEigenParam a c`, real/complex quasi-Hermiticity,
   and completeness of the three-component metric when `a` is injective.
4. **Dyson map reconstruction and unitary gauge**: $\Omega = \mathrm{diag}(\vec{\kappa})\,
   H^{(TZZM)}(\vec{1}, \vec{q})^T$, $\Omega^T \Omega = \Theta(\vec{\kappa}^2, \vec{q})$,
   similarity diagonalization $\Omega H \Omega^{-1} = \mathrm{diag}(\vec{a})$, and
   orthogonal/unitary gauge invariance $(\mathcal{U}\Omega)^\dagger (\mathcal{U}\Omega) = \Theta$.
5. **Intended-domain non-vacuity witnesses**: Explicit $M = 3$ real, $M = 4$ complex, and
   infinite-dimensional non-Hermitian zig-zag witnesses.

## Main declarations

* `metricTheta_apply_eq_sum`, `metricTheta_eq_mul_diagonal_mul_transpose`,
  `metricTheta_kappaSq_apply_eq_sum`, `metricTheta_kappaSq_eq_mul_diagonal_mul_transpose`,
  `infMetricTheta_apply_eq_finsum`, `infMetricThetaRcfMatrix_eq_mul_diag_mul_transpose`,
  `infMetricThetaColFinite_eq_mul_diag_mul_zigZag`, `metricTheta_isHermitian`,
  `metricTheta_complex_isHermitian`, `metricThetaInv`, `metricThetaInv_def`,
  `metricThetaInv_apply`, `metricTheta_mul_inv`, `inv_mul_metricTheta`, `isUnit_metricTheta`,
  `metricTheta_inv_eq`, `metricTheta_posDef`, `metricTheta_posDef_iff`,
  `metricTheta_kappaSq_posDef`, `metricTheta_complex_posDef`, `infMetricThetaInvRcfMatrix`,
  `infMetricThetaInvRcfMatrix_def`, `infMetricThetaInvRcfMatrix_entry`,
  `infMetricThetaRcfMatrix_mul_inv`, `infMetricThetaInvRcfMatrix_mul`,
  `isUnit_infMetricThetaRcfMatrix`, `infMetricThetaInvColFinite`,
  `infMetricThetaInvColFinite_def`, `infMetricThetaInvColFinite_apply`,
  `infMetricThetaColFinite_mul_inv`, `infMetricThetaInvColFinite_mul`,
  `isUnit_infMetricThetaColFinite`, `infMetricTheta_quadratic_eq_finsum`,
  `infMetricTheta_quadratic_pos`, `transZigZagMatrix_mul_metricTheta`,
  `zigZagMatrix_isQuasiHermitianWith`, `zigZagMatrix_isQuasiHermitian`,
  `zigZagMatrix_isPseudoHermitianWith`, `zigZagMatrix_isWeaklyPseudoHermitianWith`,
  `zigZagMatrix_isQuasiHermitianWith_kappaSq`, `zigZagMatrix_complex_isQuasiHermitianWith`,
  `zigZagMatrix_complex_isQuasiHermitian`, `tzzEigenMatrixInv_mul_metricTheta_mul_transpose`,
  `eq_metricTheta_of_intertwining`, `eq_metricTheta_of_isQuasiHermitianWith`,
  `infTransZigZagRcfMatrix_mul_infMetricThetaRcfMatrix`,
  `infTransZigZagColFinite_mul_infMetricThetaColFinite`,
  `eq_infMetricThetaRcfMatrix_of_intertwining`, `dysonMap`, `dysonMap_def`, `dysonMap_apply`,
  `dysonMap_eq_diagonal_mul_zigZagMatrix`, `dysonMapInv`, `dysonMapInv_def`,
  `dysonMapInv_apply`, `dysonMap_mul_inv`, `inv_mul_dysonMap`, `isUnit_dysonMap`,
  `dysonMap_inv_eq`, `dysonMap_transpose_mul_self`, `dysonMap_conjTranspose_mul_self`,
  `dysonMap_conj_zigZagMatrix`, `dysonMap_conj_zigZagMatrix_isHermitian`,
  `zigZagMatrix_eq_dysonMap_inv_conj`, `dysonMap_orthogonal_gauge`, `dysonMap_unitary_gauge`,
  `witness_fin3_nonHermitian_quasiHermitian`,
  `witness_fin4_complex_nonHermitian_quasiHermitian`, `witness_inf_nonHermitian_intertwining`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.03439v1`): Section 1
(`\label{jednolit}`, Eqs. (1)–(3)) and Section 3 (`\label{odkap}`,
Eq. (14); `\label{Tdefzz}`, Eq. (15); Lemma 3, Eqs. (16)–(17); Theorem 4,
Eqs. (18)–(23); Dyson map and unitary gauge, lines 722–747).

## Formalization Notes

* In `main.tex` (`arXiv:2307.03439v1`), Eq. (17)
  omits the alternating sign factor present in `tzzEigenParam`, and Theorem 4
  requires $a_k \neq a_{k+1}$ for existence and `Function.Injective a` for completeness of
  `metricTheta`. Explicit counterexamples are formalized in `Papers.arxiv_2307_03439.Errata`.
-/

@[expose] public section

namespace Matrix
export PaperLib.Matrix (IsWeaklyPseudoHermitianWith IsWeaklyPseudoHermitian
  IsPseudoHermitianWith IsPseudoHermitian IsQuasiHermitianWith IsQuasiHermitian)
end Matrix

namespace Papers.arxiv_2307_03439

open scoped Matrix ComplexOrder

/-! ### Private algebraic and support helpers -/

section Helpers

private lemma three_mul_inv_eq_one {R : Type*} [Monoid R] {A A' D D' B B' : R}
    (hA : A * A' = 1) (hD : D * D' = 1) (hB : B * B' = 1) :
    (A * D * B) * (B' * D' * A') = 1 := by
  calc
    (A * D * B) * (B' * D' * A') = A * D * (B * B') * D' * A' := by simp only [mul_assoc]
    _ = A * (D * D') * A' := by rw [hB, mul_one]; simp only [mul_assoc]
    _ = 1 := by rw [hD, mul_one, hA]

private lemma two_mul_inv_eq_one {R : Type*} [Monoid R] {A A' B B' : R}
    (hA : A * A' = 1) (hB : B * B' = 1) : (A * B) * (B' * A') = 1 := by
  calc
    (A * B) * (B' * A') = A * (B * B') * A' := by simp only [mul_assoc]
    _ = 1 := by rw [hB, mul_one, hA]

private lemma conj_diag_intertwine {R : Type*} [Semigroup R] {H H' W WT D Dw : R}
    (hW : H * W = W * D) (hWT : WT * H' = D * WT) (hcomm : D * Dw = Dw * D) :
    H * (W * Dw * WT) = (W * Dw * WT) * H' := by
  calc
    H * (W * Dw * WT) = (H * W) * Dw * WT := by simp only [mul_assoc]
    _ = W * (D * Dw) * WT := by rw [hW]; simp only [mul_assoc]
    _ = W * (Dw * D) * WT := by rw [hcomm]
    _ = W * Dw * (D * WT) := by simp only [mul_assoc]
    _ = W * Dw * (WT * H') := by rw [hWT]
    _ = (W * Dw * WT) * H' := by simp only [mul_assoc]

private lemma conj_commutes_diag {R : Type*} [Monoid R]
    {H H' W W_inv WT W_invT D Θ : R}
    (hWW : W * W_inv = 1) (hW_invW : W_inv * W = 1) (hWT : W_invT * WT = 1)
    (hW : H * W = W * D) (hH_WT : H' * W_invT = W_invT * D) (hΘ : H * Θ = Θ * H') :
    D * (W_inv * Θ * W_invT) = (W_inv * Θ * W_invT) * D ∧
      Θ = W * (W_inv * Θ * W_invT) * WT := by
  have hW_inv_H : W_inv * H = D * W_inv := by
    calc
      W_inv * H = (W_inv * H) * (W * W_inv) := by rw [hWW, mul_one]
      _ = W_inv * (H * W) * W_inv := by simp only [mul_assoc]
      _ = (W_inv * W) * D * W_inv := by rw [hW]; simp only [mul_assoc]
      _ = D * W_inv := by rw [hW_invW, one_mul]
  refine ⟨?_, ?_⟩
  · calc
      D * (W_inv * Θ * W_invT) = (D * W_inv) * Θ * W_invT := by simp only [mul_assoc]
      _ = W_inv * (H * Θ) * W_invT := by rw [← hW_inv_H]; simp only [mul_assoc]
      _ = W_inv * Θ * (H' * W_invT) := by rw [hΘ]; simp only [mul_assoc]
      _ = (W_inv * Θ * W_invT) * D := by rw [hH_WT]; simp only [mul_assoc]
  · calc
      Θ = (W * W_inv) * Θ * (W_invT * WT) := by rw [hWW, hWT, one_mul, mul_one]
      _ = W * (W_inv * Θ * W_invT) * WT := by simp only [mul_assoc]

private lemma mul_diagonal_apply' {m n : Type*} [Fintype n] [DecidableEq n] {R : Type*}
    [Semiring R] (A : Matrix m n R) (d : n → R) (i : m) (j : n) :
    (A * Matrix.diagonal d) i j = A i j * d j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [hkj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma diagonal_mul_apply' {m n : Type*} [Fintype m] [DecidableEq m] {R : Type*}
    [Semiring R] (d : m → R) (A : Matrix m n R) (i : m) (j : n) :
    (Matrix.diagonal d * A) i j = d i * A i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [Ne.symm hki]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma diagonal_mul_diagonal' {n : Type*} [Fintype n] [DecidableEq n] {R : Type*}
    [Semiring R] (d₁ d₂ : n → R) :
    Matrix.diagonal d₁ * Matrix.diagonal d₂ = Matrix.diagonal fun i ↦ d₁ i * d₂ i := by
  ext i j; rw [mul_diagonal_apply', Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hij : i = j <;> simp [hij]

private lemma diagonal_one' {n : Type*} [DecidableEq n] {R : Type*} [Zero R] [One R] :
    Matrix.diagonal (fun _ : n ↦ (1 : R)) = 1 := by
  ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]

private lemma diagonal_mul_inv_eq_one {n : Type*} [Fintype n] [DecidableEq n] {K : Type*}
    [DivisionRing K] (w : n → K) (hw : ∀ i, w i ≠ 0) :
    Matrix.diagonal w * Matrix.diagonal (fun i ↦ (w i)⁻¹) = 1 := by
  rw [diagonal_mul_diagonal', ← diagonal_one']
  exact congrArg Matrix.diagonal (funext fun i ↦ mul_inv_cancel₀ (hw i))

private lemma diagonal_inv_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n] {K : Type*}
    [DivisionRing K] (w : n → K) (hw : ∀ i, w i ≠ 0) :
    Matrix.diagonal (fun i ↦ (w i)⁻¹) * Matrix.diagonal w = 1 := by
  rw [diagonal_mul_diagonal', ← diagonal_one']
  exact congrArg Matrix.diagonal (funext fun i ↦ inv_mul_cancel₀ (hw i))

@[simp]
private lemma infThetaDiagRcfMatrix_entry' {R : Type*} [Zero R] (w : ℕ → R) :
    (infThetaDiagRcfMatrix w).entry = infThetaDiag w := rfl

private lemma infThetaDiagRcfMatrix_transpose {R : Type*} [Zero R] (w : ℕ → R) :
    (infThetaDiagRcfMatrix w).transpose = infThetaDiagRcfMatrix w := by
  ext i j
  rw [Matrix.RcfMatrix.entry_transpose, infThetaDiagRcfMatrix_entry',
    infThetaDiag_apply, infThetaDiag_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

private lemma infThetaDiagRcfMatrix_mul_infThetaDiagRcfMatrix {R : Type*}
    [NonUnitalSemiring R] (d₁ d₂ : ℕ → R) :
    infThetaDiagRcfMatrix d₁ * infThetaDiagRcfMatrix d₂ =
      infThetaDiagRcfMatrix fun n ↦ d₁ n * d₂ n := by
  ext i j
  rw [Matrix.RcfMatrix.entry_mul_eq_sum_of_subset (F := {i}) fun z hz ↦ by
    rw [Finset.mem_singleton]; by_contra hzi
    exact hz (by rw [infThetaDiagRcfMatrix_entry', infThetaDiag_apply,
      ite_eq_right (Ne.symm hzi), zero_mul])]
  rw [Finset.sum_singleton, infThetaDiagRcfMatrix_entry', infThetaDiagRcfMatrix_entry',
    infThetaDiagRcfMatrix_entry', infThetaDiag_apply, infThetaDiag_apply, infThetaDiag_apply]
  by_cases hij : i = j <;> simp [hij]

private lemma infThetaDiagRcfMatrix_one {R : Type*} [Zero R] [One R] :
    infThetaDiagRcfMatrix (fun _ : ℕ ↦ (1 : R)) = 1 := by
  classical
  ext i j
  rw [infThetaDiagRcfMatrix_entry', infThetaDiag_apply, Matrix.RcfMatrix.entry_one]

private lemma infZigZagRcfMatrix_one_mul_neg {R : Type*} [Ring R] (q : ℕ → R) :
    infZigZagRcfMatrix (1 : ℕ → R) q * infZigZagRcfMatrix 1 (-q) = 1 := by
  rw [infZigZagRcfMatrix_mul]
  have hd : (fun n : ℕ ↦ (1 : ℕ → R) n * (1 : ℕ → R) n) = 1 := funext fun _ ↦ mul_one 1
  have ho : infZigZagMulOffDiag (1 : ℕ → R) 1 q (-q) = 0 := by
    ext k; rw [infZigZagMulOffDiag_apply]; split_ifs <;> simp
  rw [hd, ho, infZigZagRcfMatrix_one_zero]

private lemma infZigZagRcfMatrix_neg_mul_one {R : Type*} [Ring R] (q : ℕ → R) :
    infZigZagRcfMatrix (1 : ℕ → R) (-q) * infZigZagRcfMatrix 1 q = 1 := by
  simpa using infZigZagRcfMatrix_one_mul_neg (-q)

private lemma rcfMatrix_transpose_mul {X A : Type*} [CommSemiring A]
    (M N : Matrix.RcfMatrix X A) :
    (M * N).transpose = N.transpose * M.transpose := by
  ext i j
  rw [Matrix.RcfMatrix.entry_transpose, Matrix.RcfMatrix.entry_mul_eq_finsum,
    Matrix.RcfMatrix.entry_mul_eq_finsum]
  refine finsum_congr fun z ↦ ?_
  rw [Matrix.RcfMatrix.entry_transpose, Matrix.RcfMatrix.entry_transpose, mul_comm]

private lemma infTransZigZagRcfMatrix_one_mul_neg {R : Type*} [CommRing R] (q : ℕ → R) :
    infTransZigZagRcfMatrix (1 : ℕ → R) q * infTransZigZagRcfMatrix 1 (-q) = 1 := by
  have h := congrArg Matrix.RcfMatrix.transpose (infZigZagRcfMatrix_neg_mul_one (R := R) q)
  rwa [rcfMatrix_transpose_mul, infZigZagRcfMatrix_transpose, infZigZagRcfMatrix_transpose,
    Matrix.RcfMatrix.transpose_one] at h

private lemma infTransZigZagRcfMatrix_neg_mul_one {R : Type*} [CommRing R] (q : ℕ → R) :
    infTransZigZagRcfMatrix (1 : ℕ → R) (-q) * infTransZigZagRcfMatrix 1 q = 1 := by
  simpa using infTransZigZagRcfMatrix_one_mul_neg (-q)

private lemma matrix_map_ofReal_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum]

private lemma matrix_map_ofReal_conjTranspose {m n : Type*} (A : Matrix m n ℝ) :
    (A.map Complex.ofReal)ᴴ = Aᵀ.map Complex.ofReal := by
  ext i j; simp [Matrix.conjTranspose_apply]

private lemma transZigZagMatrix_one_map_ofReal {M : ℕ} (q : Fin (M - 1) → ℝ) :
    (transZigZagMatrix (1 : Fin M → ℝ) q).map Complex.ofReal =
      transZigZagMatrix (1 : Fin M → ℂ) (Complex.ofReal ∘ q) := by
  rw [transZigZagMatrix_map (1 : Fin M → ℝ) q Complex.ofReal Complex.ofReal_zero]; congr 1

private lemma metricTheta_map_ofReal {M : ℕ} (w : Fin M → ℝ) (q : Fin (M - 1) → ℝ) :
    (metricTheta w q).map Complex.ofReal =
      metricTheta (Complex.ofReal ∘ w) (Complex.ofReal ∘ q) :=
  metricTheta_map w q (algebraMap ℝ ℂ)

private lemma isUnit_transZigZagMatrix_one {M : ℕ} {R : Type*} [CommRing R]
    (q : Fin (M - 1) → R) : IsUnit (transZigZagMatrix (1 : Fin M → R) q) :=
  ⟨⟨transZigZagMatrix 1 q, transZigZagMatrix 1 (-q),
    transZigZagMatrix_one_mul_neg q, transZigZagMatrix_neg_mul_one q⟩, rfl⟩

private lemma isUnit_zigZagMatrix_one {M : ℕ} {R : Type*} [Ring R]
    (q : Fin (M - 1) → R) : IsUnit (zigZagMatrix (1 : Fin M → R) q) :=
  ⟨⟨zigZagMatrix 1 q, zigZagMatrix 1 (-q),
    zigZagMatrix_one_mul_neg q, zigZagMatrix_neg_mul_one q⟩, rfl⟩

private lemma adj_ne_of_injective_fin {M : ℕ} {α : Type*} {a : Fin M → α}
    (ha_inj : Function.Injective a) (k : Fin (M - 1)) :
    a ⟨k.val, by omega⟩ ≠ a ⟨k.val + 1, by omega⟩ := by
  intro hk; have hval := congrArg Fin.val (ha_inj hk); dsimp at hval; omega

end Helpers

/-! ### 1. Outer-product / ketket factorization of the pentadiagonal metric -/

section OuterProductFactorization

private lemma sum_fin_eq_of_adj {M : ℕ} {R : Type*} [AddCommMonoid R] (i : Fin M) (f : Fin M → R)
    (hf : ∀ n : Fin M, n ≠ i → n.val + 1 ≠ i.val → i.val + 1 ≠ n.val → f n = 0) :
    ∑ n : Fin M, f n =
      f i + (if h0 : 0 < i.val then f ⟨i.val - 1, by omega⟩ else 0) +
        (if h1 : i.val + 1 < M then f ⟨i.val + 1, h1⟩ else 0) := by
  classical
  let S₀ : Finset (Fin M) := Finset.univ.filter fun n : Fin M ↦ n.val + 1 = i.val
  let S₁ : Finset (Fin M) := Finset.univ.filter fun n : Fin M ↦ i.val + 1 = n.val
  have hi_not : i ∉ S₀ ∪ S₁ := by simp [S₀, S₁]
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]; intro x hx0 hx1
    simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx0 hx1; omega
  have hsum : ∑ n : Fin M, f n = ∑ n ∈ insert i (S₀ ∪ S₁), f n := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun n _ hn ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_union, S₀, S₁, Finset.mem_filter, Finset.mem_univ,
      true_and, not_or] at hn; exact hf n hn.1 hn.2.1 hn.2.2
  have hsum₀ : (∑ n ∈ S₀, f n) = if h0 : 0 < i.val then f ⟨i.val - 1, by omega⟩ else 0 := by
    by_cases h0 : 0 < i.val
    · rw [dite_eq_left h0, Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
      · intro n hn hne; simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hn
        exact (hne (Fin.ext (by simp; omega))).elim
      · intro hnot; simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hnot; omega
    · rw [dite_eq_right h0, Finset.sum_eq_zero]; intro n hn
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hn; omega
  have hsum₁ : (∑ n ∈ S₁, f n) = if h1 : i.val + 1 < M then f ⟨i.val + 1, h1⟩ else 0 := by
    by_cases h1 : i.val + 1 < M
    · rw [dite_eq_left h1, Finset.sum_eq_single ⟨i.val + 1, h1⟩]
      · intro n hn hne; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hn
        exact (hne (Fin.ext (by simp; omega))).elim
      · intro hnot; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        exact (hnot trivial).elim
    · rw [dite_eq_right h1, Finset.sum_eq_zero]; intro n hn
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hn; omega
  rw [hsum, Finset.sum_insert hi_not, Finset.sum_union hdisj, hsum₀, hsum₁]; abel

private lemma metricTheta_apply_eq_sum_of_odd {M : ℕ} {R : Type*} [CommSemiring R]
    (w : Fin M → R) (q : Fin (M - 1) → R) {i : Fin M} (hi : Odd i.val) (j : Fin M) :
    metricTheta w q i j =
      ∑ n : Fin M, w n * transZigZagMatrix 1 q i n * transZigZagMatrix 1 q j n := by
  rw [Finset.sum_eq_single i]
  · rw [transZigZagMatrix_diag, Pi.one_apply, mul_one]
    by_cases hij : i = j
    · subst hij; rw [metricTheta_diag_of_odd w q hi, transZigZagMatrix_diag, Pi.one_apply, mul_one]
    · have hp : thetaPentadiag w q i j = 0 := by
        rw [thetaPentadiag_apply, ite_eq_right hij,
          dite_eq_right (fun h ↦ Nat.not_even_iff_odd.mpr hi h.1),
          dite_eq_right (fun h ↦ by grind)]
      rw [metricTheta_apply, thetaDiag_apply, ite_eq_right hij, zero_add, hp, add_zero,
        thetaTridiag_apply]
      by_cases hsup : i.val + 1 = j.val
      · rw [dite_eq_left hsup, ite_eq_right (Nat.not_even_iff_odd.mpr hi),
          transZigZagMatrix_subdiag_of_even 1 q (by grind) hsup, mul_comm]
      · rw [dite_eq_right hsup]
        by_cases hsub : j.val + 1 = i.val
        · rw [dite_eq_left hsub, ite_eq_left (by grind),
            transZigZagMatrix_supdiag_of_even 1 q (by grind) hsub, mul_comm]
        · rw [dite_eq_right hsub, transZigZagMatrix_apply_ite, ite_eq_right (Ne.symm hij),
            dite_eq_right (fun h ↦ hsub h.2), dite_eq_right (fun h ↦ hsup h.2), mul_zero]
  · intro n _ hni; rw [transZigZagMatrix_of_odd_row 1 q hi (Ne.symm hni), mul_zero, zero_mul]
  · intro hi_mem; exact False.elim (hi_mem (Finset.mem_univ i))

private lemma metricTheta_apply_eq_sum_of_even_even_le {M : ℕ} {R : Type*} [CommSemiring R]
    (w : Fin M → R) (q : Fin (M - 1) → R) {i j : Fin M}
    (hi : Even i.val) (hj : Even j.val) (hij_le : i.val ≤ j.val) :
    metricTheta w q i j =
      ∑ n : Fin M, w n * transZigZagMatrix 1 q i n * transZigZagMatrix 1 q j n := by
  by_cases hfar : i.val + 2 < j.val
  · rw [metricTheta_of_two_lt_dist w q (Or.inl hfar)]
    refine (Finset.sum_eq_zero fun n _ ↦ ?_).symm
    by_cases hni : i.val + 1 < n.val ∨ n.val + 1 < i.val
    · rw [transZigZagMatrix_of_one_lt_dist 1 q hni, mul_zero, zero_mul]
    · have hnj : j.val + 1 < n.val ∨ n.val + 1 < j.val := by omega
      rw [transZigZagMatrix_of_one_lt_dist 1 q hnj, mul_zero]
  · rw [sum_fin_eq_of_adj i _ fun n hni hsub hsup ↦ ?_]
    · by_cases hij : i = j
      · subst hij
        rw [metricTheta_diag_of_even w q hi, transZigZagMatrix_diag, Pi.one_apply, mul_one, mul_one]
        by_cases h0 : 0 < i.val <;> by_cases h1 : i.val + 1 < M
        · rw [dite_eq_left h0, dite_eq_left h0, dite_eq_left h1, dite_eq_left h1,
            transZigZagMatrix_subdiag_of_even 1 q hi (Nat.sub_add_cancel h0),
            transZigZagMatrix_supdiag_of_even 1 q hi rfl]; ring
        · rw [dite_eq_left h0, dite_eq_left h0, dite_eq_right h1, dite_eq_right h1,
            transZigZagMatrix_subdiag_of_even 1 q hi (Nat.sub_add_cancel h0)]; ring
        · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_left h1, dite_eq_left h1,
            transZigZagMatrix_supdiag_of_even 1 q hi rfl]; ring
        · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right h1, dite_eq_right h1]; ring
      · have hsup2 : i.val + 2 = j.val := by grind
        have h1 : i.val + 1 < M := by omega
        have h0_zero :
            (if h0 : 0 < i.val then
              w ⟨i.val - 1, by omega⟩ * transZigZagMatrix 1 q i ⟨i.val - 1, by omega⟩ *
                transZigZagMatrix 1 q j ⟨i.val - 1, by omega⟩
            else 0) = 0 := by
          split_ifs with h0
          · have hlt : (⟨i.val - 1, by omega⟩ : Fin M).val + 1 < j.val := by simp; omega
            rw [transZigZagMatrix_of_one_lt_dist 1 q (Or.inr hlt), mul_zero]
          · rfl
        have hsub1 : (⟨i.val + 1, h1⟩ : Fin M).val + 1 = j.val := by simp; omega
        rw [transZigZagMatrix_of_even_col 1 q hi (Ne.symm hij), mul_zero, zero_add,
          h0_zero, zero_add, dite_eq_left h1, metricTheta_supdiag2_of_even w q hi hsup2,
          transZigZagMatrix_supdiag_of_even 1 q hi rfl,
          transZigZagMatrix_subdiag_of_even 1 q hj hsub1]
        ring
    · have hW : transZigZagMatrix (1 : Fin M → R) q i n = 0 := by
        rw [transZigZagMatrix_apply_ite]; split_ifs <;> first | rfl | exfalso; grind
      rw [hW, mul_zero, zero_mul]

/-- Entrywise ketket outer-product expansion of `metricTheta w q`. -/
theorem metricTheta_apply_eq_sum {M : ℕ} {R : Type*} [CommSemiring R]
    (w : Fin M → R) (q : Fin (M - 1) → R) (i j : Fin M) :
    metricTheta w q i j =
      ∑ n : Fin M, w n * transZigZagMatrix 1 q i n * transZigZagMatrix 1 q j n := by
  rcases Nat.even_or_odd i.val with hi | hi
  · rcases Nat.even_or_odd j.val with hj | hj
    · rcases le_or_gt i.val j.val with hij | hij
      · exact metricTheta_apply_eq_sum_of_even_even_le w q hi hj hij
      · rw [← metricTheta_transpose w q, Matrix.transpose_apply,
          metricTheta_apply_eq_sum_of_even_even_le w q hj hi (Nat.le_of_lt hij)]
        exact Finset.sum_congr rfl fun n _ ↦ mul_right_comm _ _ _
    · rw [← metricTheta_transpose w q, Matrix.transpose_apply,
        metricTheta_apply_eq_sum_of_odd w q hj i]
      exact Finset.sum_congr rfl fun n _ ↦ mul_right_comm _ _ _
  · exact metricTheta_apply_eq_sum_of_odd w q hi j

/-- Matrix outer-product factorization
$\Theta(\vec{w}, \vec{q}) = H^{(TZZM)}(\vec{1}, \vec{q})\,\mathrm{diag}(\vec{w})\,
H^{(TZZM)}(\vec{1}, \vec{q})^T$. -/
theorem metricTheta_eq_mul_diagonal_mul_transpose {M : ℕ} {R : Type*} [CommSemiring R]
    (w : Fin M → R) (q : Fin (M - 1) → R) :
    metricTheta w q =
      transZigZagMatrix 1 q * Matrix.diagonal w * (transZigZagMatrix 1 q)ᵀ := by
  ext i j
  rw [metricTheta_apply_eq_sum w q i j, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_diagonal_apply', Matrix.transpose_apply]; ring

/-- Entrywise ketket outer-product expansion of `metricTheta (kappaSq κ) q`. -/
theorem metricTheta_kappaSq_apply_eq_sum {M : ℕ} {R : Type*} [CommSemiring R]
    (κ : Fin M → R) (q : Fin (M - 1) → R) (i j : Fin M) :
    metricTheta (kappaSq κ) q i j =
      ∑ n : Fin M, kappaSq κ n * transZigZagMatrix 1 q i n * transZigZagMatrix 1 q j n :=
  metricTheta_apply_eq_sum (kappaSq κ) q i j

/-- Matrix outer-product factorization of `metricTheta (kappaSq κ) q`. -/
theorem metricTheta_kappaSq_eq_mul_diagonal_mul_transpose {M : ℕ} {R : Type*} [CommSemiring R]
    (κ : Fin M → R) (q : Fin (M - 1) → R) :
    metricTheta (kappaSq κ) q =
      transZigZagMatrix 1 q * Matrix.diagonal (kappaSq κ) * (transZigZagMatrix 1 q)ᵀ :=
  metricTheta_eq_mul_diagonal_mul_transpose (kappaSq κ) q

private lemma finsum_nat_eq_of_adj {R : Type*} [AddCommMonoid R] (i : ℕ) (f : ℕ → R)
    (hf : ∀ n : ℕ, n ≠ i → n + 1 ≠ i → i + 1 ≠ n → f n = 0) :
    (∑ᶠ n : ℕ, f n) = f i + (if 0 < i then f (i - 1) else 0) + f (i + 1) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [finsum_eq_sum_of_support_subset _ (s := ({0, 1} : Finset ℕ))]
    · rw [Finset.sum_pair (by decide), ite_eq_right (lt_irrefl 0), add_zero]
    · intro n hn; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      by_contra hnot; push Not at hnot; apply hn; exact hf n hnot.1 (by omega) (Ne.symm hnot.2)
  · rw [finsum_eq_sum_of_support_subset _ (s := ({i - 1, i, i + 1} : Finset ℕ))]
    · rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
        Finset.sum_singleton, ite_eq_left hi]; abel
    · intro n hn; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      by_contra hnot; push Not at hnot; apply hn; exact hf n hnot.2.1 (by omega) (Ne.symm hnot.2.2)

private lemma infMetricTheta_diag_of_odd {R : Type*} [Semiring R]
    (w q : ℕ → R) {i : ℕ} (hi : Odd i) : infMetricTheta w q i i = w i := by
  rw [infMetricTheta_apply, infThetaDiag_apply, ite_eq_left rfl, infThetaTridiag_diag,
    infThetaPentadiag_apply, ite_eq_left rfl, ite_eq_right (Nat.not_even_iff_odd.mpr hi),
    add_zero, add_zero]

private lemma infMetricTheta_diag_of_even {R : Type*} [Semiring R]
    (w q : ℕ → R) {i : ℕ} (hi : Even i) :
    infMetricTheta w q i i =
      w i + ((if 0 < i then q (i - 1) ^ 2 * w (i - 1) else 0) + q i ^ 2 * w (i + 1)) := by
  rw [infMetricTheta_apply, infThetaDiag_apply, ite_eq_left rfl, infThetaTridiag_diag,
    add_zero, infThetaPentadiag_apply, ite_eq_left rfl, ite_eq_left hi]

private lemma infMetricTheta_supdiag2_of_even {R : Type*} [Semiring R]
    (w q : ℕ → R) {i j : ℕ} (hi : Even i) (hij : i + 2 = j) :
    infMetricTheta w q i j = q i * w (i + 1) * q (i + 1) := by
  have hne : i ≠ j := by omega
  rw [infMetricTheta_apply, infThetaDiag_apply, ite_eq_right hne, zero_add,
    infThetaTridiag_apply, ite_eq_right (by omega), ite_eq_right (by omega), zero_add,
    infThetaPentadiag_apply, ite_eq_right hne, ite_eq_left ⟨hi, hij⟩]

private lemma infMetricTheta_of_two_lt_dist {R : Type*} [Semiring R]
    (w q : ℕ → R) {i j : ℕ} (h : i + 2 < j ∨ j + 2 < i) :
    infMetricTheta w q i j = 0 := by
  have hne : i ≠ j := by omega
  rw [infMetricTheta_apply, infThetaDiag_apply, ite_eq_right hne, zero_add,
    infThetaTridiag_apply, ite_eq_right (by omega), ite_eq_right (by omega), zero_add,
    infThetaPentadiag_apply, ite_eq_right hne, ite_eq_right (fun h1 ↦ by omega),
    ite_eq_right (fun h2 ↦ by omega)]

private lemma infMetricTheta_apply_eq_finsum_of_odd {R : Type*} [CommSemiring R]
    (w q : ℕ → R) {i : ℕ} (hi : Odd i) (j : ℕ) :
    infMetricTheta w q i j =
      ∑ᶠ n : ℕ, w n * infTransZigZagMatrix 1 q i n * infTransZigZagMatrix 1 q j n := by
  rw [finsum_eq_single _ i]
  · rw [infTransZigZagMatrix_diag, Pi.one_apply, mul_one]
    by_cases hij : i = j
    · subst hij
      rw [infMetricTheta_diag_of_odd w q hi, infTransZigZagMatrix_diag, Pi.one_apply, mul_one]
    · have hp : infThetaPentadiag w q i j = 0 := by
        rw [infThetaPentadiag_apply, ite_eq_right hij,
          ite_eq_right (fun h ↦ Nat.not_even_iff_odd.mpr hi h.1),
          ite_eq_right (fun h ↦ by grind)]
      rw [infMetricTheta_apply, infThetaDiag_apply, ite_eq_right hij, zero_add, hp, add_zero,
        infThetaTridiag_apply]
      by_cases hsup : i + 1 = j
      · rw [ite_eq_left hsup, ite_eq_right (Nat.not_even_iff_odd.mpr hi),
          infTransZigZagMatrix_subdiag_of_even 1 q (by grind) hsup, mul_comm]
      · rw [ite_eq_right hsup]
        by_cases hsub : j + 1 = i
        · rw [ite_eq_left hsub, ite_eq_left (by grind),
            infTransZigZagMatrix_supdiag_of_even 1 q (by grind) hsub, mul_comm]
        · rw [ite_eq_right hsub, infTransZigZagMatrix_apply_ite, ite_eq_right (Ne.symm hij),
            ite_eq_right (fun h ↦ hsub h.2), ite_eq_right (fun h ↦ hsup h.2), mul_zero]
  · intro n hni; rw [infTransZigZagMatrix_of_odd_row 1 q hi (Ne.symm hni), mul_zero, zero_mul]

private lemma infMetricTheta_apply_eq_finsum_of_even_even_le {R : Type*} [CommSemiring R]
    (w q : ℕ → R) {i j : ℕ} (hi : Even i) (hj : Even j) (hij_le : i ≤ j) :
    infMetricTheta w q i j =
      ∑ᶠ n : ℕ, w n * infTransZigZagMatrix 1 q i n * infTransZigZagMatrix 1 q j n := by
  by_cases hfar : i + 2 < j
  · rw [infMetricTheta_of_two_lt_dist w q (Or.inl hfar)]
    refine (finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_).symm
    by_cases hni : i + 1 < n ∨ n + 1 < i
    · rw [infTransZigZagMatrix_of_one_lt_dist 1 q hni, mul_zero, zero_mul]
    · have hnj : j + 1 < n ∨ n + 1 < j := by omega
      rw [infTransZigZagMatrix_of_one_lt_dist 1 q hnj, mul_zero]
  · rw [finsum_nat_eq_of_adj i _ fun n hni hsub hsup ↦ ?_]
    · by_cases hij : i = j
      · subst hij
        rw [infMetricTheta_diag_of_even w q hi, infTransZigZagMatrix_diag, Pi.one_apply,
          mul_one, mul_one, infTransZigZagMatrix_supdiag_of_even 1 q hi rfl]
        by_cases h0 : 0 < i
        · rw [ite_eq_left h0, ite_eq_left h0,
            infTransZigZagMatrix_subdiag_of_even 1 q hi (Nat.sub_add_cancel h0)]; ring
        · rw [ite_eq_right h0, ite_eq_right h0]; ring
      · have hsup2 : i + 2 = j := by grind
        have h0_zero :
            (if 0 < i then
              w (i - 1) * infTransZigZagMatrix 1 q i (i - 1) *
                infTransZigZagMatrix 1 q j (i - 1)
            else 0) = 0 := by
          split_ifs with h0
          · have hlt : (i - 1) + 1 < j := by omega
            rw [infTransZigZagMatrix_of_one_lt_dist 1 q (Or.inr hlt), mul_zero]
          · rfl
        rw [infTransZigZagMatrix_of_even_col 1 q hi (Ne.symm hij), mul_zero, zero_add,
          h0_zero, zero_add, infMetricTheta_supdiag2_of_even w q hi hsup2,
          infTransZigZagMatrix_supdiag_of_even 1 q hi rfl,
          infTransZigZagMatrix_subdiag_of_even 1 q hj hsup2]
        ring
    · have hW : infTransZigZagMatrix (1 : ℕ → R) q i n = 0 := by
        rw [infTransZigZagMatrix_apply_ite]; split_ifs <;> first | rfl | exfalso; grind
      rw [hW, mul_zero, zero_mul]

/-- Entrywise ketket outer-product expansion of `infMetricTheta w q`. -/
theorem infMetricTheta_apply_eq_finsum {R : Type*} [CommSemiring R]
    (w q : ℕ → R) (i j : ℕ) :
    infMetricTheta w q i j =
      ∑ᶠ n : ℕ, w n * infTransZigZagMatrix 1 q i n * infTransZigZagMatrix 1 q j n := by
  rcases Nat.even_or_odd i with hi | hi
  · rcases Nat.even_or_odd j with hj | hj
    · rcases le_or_gt i j with hij | hij
      · exact infMetricTheta_apply_eq_finsum_of_even_even_le w q hi hj hij
      · rw [← infMetricTheta_transpose w q, Matrix.transpose_apply,
          infMetricTheta_apply_eq_finsum_of_even_even_le w q hj hi (Nat.le_of_lt hij)]
        exact finsum_congr fun n ↦ mul_right_comm _ _ _
    · rw [← infMetricTheta_transpose w q, Matrix.transpose_apply,
        infMetricTheta_apply_eq_finsum_of_odd w q hj i]
      exact finsum_congr fun n ↦ mul_right_comm _ _ _
  · exact infMetricTheta_apply_eq_finsum_of_odd w q hi j

/-- Infinite-dimensional outer-product factorization in `Matrix.RcfMatrix ℕ R`. -/
theorem infMetricThetaRcfMatrix_eq_mul_diag_mul_transpose {R : Type*} [CommSemiring R]
    (w q : ℕ → R) :
    infMetricThetaRcfMatrix w q =
      infTransZigZagRcfMatrix 1 q * infThetaDiagRcfMatrix w *
        (infTransZigZagRcfMatrix 1 q).transpose := by
  ext i j
  rw [infMetricThetaRcfMatrix_entry, infMetricTheta_apply_eq_finsum w q i j,
    Matrix.RcfMatrix.entry_mul_eq_finsum]
  refine finsum_congr fun n ↦ ?_
  rw [Matrix.RcfMatrix.entry_mul_eq_sum_of_subset (F := {n}) fun z hz ↦ by
    rw [Finset.mem_singleton]; by_contra hzn
    exact hz (by rw [infThetaDiagRcfMatrix_entry', infThetaDiag_apply,
      ite_eq_right hzn, mul_zero])]
  rw [Finset.sum_singleton, infTransZigZagRcfMatrix_entry, infThetaDiagRcfMatrix_entry',
    infThetaDiag_apply, ite_eq_left rfl, Matrix.RcfMatrix.entry_transpose,
    infTransZigZagRcfMatrix_entry]
  ring

/-- Infinite-dimensional outer-product factorization in `Matrix.ColFinite ℕ R`. -/
theorem infMetricThetaColFinite_eq_mul_diag_mul_zigZag {R : Type*} [CommRing R]
    (w q : ℕ → R) :
    infMetricThetaColFinite w q =
      infTransZigZagColFinite 1 q * Matrix.ColFinite.diagonal w * infZigZagColFinite 1 q := by
  ext i j
  rw [infMetricThetaColFinite_apply, infMetricTheta_apply_eq_finsum w q i j,
    Matrix.ColFinite.mul_apply]
  refine finsum_congr fun n ↦ ?_
  rw [Matrix.ColFinite.mul_diagonal_apply, infTransZigZagColFinite_apply,
    infZigZagColFinite_apply, ← infTransZigZagMatrix_apply]
  ring

end OuterProductFactorization

/-! ### 2. Hermiticity, explicit inversion, and positive definiteness -/

section HermiticityInversionPosDef

/-- Over `ℝ`, the pentadiagonal metric `metricTheta w q` is Hermitian (real symmetric). -/
theorem metricTheta_isHermitian {M : ℕ} (w : Fin M → ℝ) (q : Fin (M - 1) → ℝ) :
    (metricTheta w q).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (metricTheta_transpose w q)

/-- For real parameters `w` and `q`, `(metricTheta w q).map Complex.ofReal` is Hermitian. -/
theorem metricTheta_complex_isHermitian {M : ℕ} (w : Fin M → ℝ) (q : Fin (M - 1) → ℝ) :
    ((metricTheta w q).map Complex.ofReal).IsHermitian :=
  (metricTheta_isHermitian w q).map Complex.ofReal fun _ ↦ by simp

/-- Closed-form matrix inverse of `metricTheta w q` when every weight `w n` is nonzero. -/
def metricThetaInv {M : ℕ} {K : Type*} [DivisionRing K]
    (w : Fin M → K) (q : Fin (M - 1) → K) : Matrix (Fin M) (Fin M) K :=
  zigZagMatrix 1 (-q) * Matrix.diagonal (fun n ↦ (w n)⁻¹) * transZigZagMatrix 1 (-q)

/-- Defining formula for `metricThetaInv`. -/
theorem metricThetaInv_def {M : ℕ} {K : Type*} [DivisionRing K]
    (w : Fin M → K) (q : Fin (M - 1) → K) :
    metricThetaInv w q =
      zigZagMatrix 1 (-q) * Matrix.diagonal (fun n ↦ (w n)⁻¹) * transZigZagMatrix 1 (-q) := rfl

/-- Entrywise evaluation of `metricThetaInv`. -/
@[simp, grind =] theorem metricThetaInv_apply {M : ℕ} {K : Type*} [DivisionRing K]
    (w : Fin M → K) (q : Fin (M - 1) → K) (i j : Fin M) :
    metricThetaInv w q i j =
      (zigZagMatrix 1 (-q) * Matrix.diagonal (fun n ↦ (w n)⁻¹) * transZigZagMatrix 1 (-q)) i j :=
  rfl

/-- Right-inverse identity `metricTheta w q * metricThetaInv w q = 1`. -/
theorem metricTheta_mul_inv {M : ℕ} {K : Type*} [Field K]
    (w : Fin M → K) (q : Fin (M - 1) → K) (hw : ∀ n : Fin M, w n ≠ 0) :
    metricTheta w q * metricThetaInv w q = 1 := by
  rw [metricTheta_eq_mul_diagonal_mul_transpose w q, metricThetaInv_def,
    transZigZagMatrix_transpose]
  exact three_mul_inv_eq_one (transZigZagMatrix_one_mul_neg q) (diagonal_mul_inv_eq_one w hw)
    (zigZagMatrix_one_mul_neg q)

/-- Left-inverse identity `metricThetaInv w q * metricTheta w q = 1`. -/
theorem inv_mul_metricTheta {M : ℕ} {K : Type*} [Field K]
    (w : Fin M → K) (q : Fin (M - 1) → K) (hw : ∀ n : Fin M, w n ≠ 0) :
    metricThetaInv w q * metricTheta w q = 1 := by
  rw [metricTheta_eq_mul_diagonal_mul_transpose w q, metricThetaInv_def,
    transZigZagMatrix_transpose]
  exact three_mul_inv_eq_one (zigZagMatrix_neg_mul_one q) (diagonal_inv_mul_eq_one w hw)
    (transZigZagMatrix_neg_mul_one q)

/-- Over a field, `metricTheta w q` is invertible whenever all weights `w n` are nonzero. -/
theorem isUnit_metricTheta {M : ℕ} {K : Type*} [Field K]
    (w : Fin M → K) (q : Fin (M - 1) → K) (hw : ∀ n : Fin M, w n ≠ 0) :
    IsUnit (metricTheta w q) :=
  ⟨⟨metricTheta w q, metricThetaInv w q,
    metricTheta_mul_inv w q hw, inv_mul_metricTheta w q hw⟩, rfl⟩

/-- Explicit nonsingular inverse formula `(metricTheta w q)⁻¹ = metricThetaInv w q`. -/
theorem metricTheta_inv_eq {M : ℕ} {K : Type*} [Field K]
    (w : Fin M → K) (q : Fin (M - 1) → K) (hw : ∀ n : Fin M, w n ≠ 0) :
    (metricTheta w q)⁻¹ = metricThetaInv w q :=
  Matrix.inv_eq_right_inv (metricTheta_mul_inv w q hw)

/-- Over `ℝ`, `metricTheta w q` is positive definite when every weight `w n` is positive. -/
theorem metricTheta_posDef {M : ℕ} (w : Fin M → ℝ) (q : Fin (M - 1) → ℝ)
    (hw : ∀ n : Fin M, 0 < w n) : (metricTheta w q).PosDef := by
  rw [metricTheta_eq_mul_diagonal_mul_transpose w q,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff (isUnit_transZigZagMatrix_one q)).mpr
    (Matrix.PosDef.diagonal hw)

/-- Over `ℝ`, `metricTheta w q` is positive definite iff every weight `w n` is positive. -/
theorem metricTheta_posDef_iff {M : ℕ} (w : Fin M → ℝ) (q : Fin (M - 1) → ℝ) :
    (metricTheta w q).PosDef ↔ ∀ n : Fin M, 0 < w n := by
  refine ⟨fun h n ↦ ?_, metricTheta_posDef w q⟩
  let W := transZigZagMatrix (1 : Fin M → ℝ) (-q)
  have hstar : star Wᵀ = W := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose]
  have hunit : IsUnit Wᵀ := by
    rw [transZigZagMatrix_transpose]; exact isUnit_zigZagMatrix_one (-q)
  have hconj : (star Wᵀ * metricTheta w q * Wᵀ).PosDef :=
    (Matrix.IsUnit.posDef_star_left_conjugate_iff hunit).mpr h
  have heq : star Wᵀ * metricTheta w q * Wᵀ = Matrix.diagonal w := by
    rw [hstar, metricTheta_eq_mul_diagonal_mul_transpose w q, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, transZigZagMatrix_neg_mul_one q, Matrix.one_mul, Matrix.mul_assoc,
      ← Matrix.transpose_mul, transZigZagMatrix_neg_mul_one q, Matrix.transpose_one,
      Matrix.mul_one]
  rw [heq] at hconj; simpa using hconj.diag_pos (i := n)

/-- Over `ℝ`, `metricTheta (kappaSq κ) q` is positive definite when every `κ n` is nonzero. -/
theorem metricTheta_kappaSq_posDef {M : ℕ} (κ : Fin M → ℝ) (q : Fin (M - 1) → ℝ)
    (hκ : ∀ n : Fin M, κ n ≠ 0) : (metricTheta (kappaSq κ) q).PosDef :=
  metricTheta_posDef (kappaSq κ) q fun n ↦ sq_pos_of_ne_zero (hκ n)

/-- Over `ℂ`, `(metricTheta w q).map Complex.ofReal` is positive definite when `w` and `q` are
real and every weight `w n` is strictly positive. -/
theorem metricTheta_complex_posDef {M : ℕ} (w : Fin M → ℝ) (q : Fin (M - 1) → ℝ)
    (hw : ∀ n : Fin M, 0 < w n) : ((metricTheta w q).map Complex.ofReal).PosDef := by
  let wC : Fin M → ℂ := Complex.ofReal ∘ w
  let qC : Fin (M - 1) → ℂ := Complex.ofReal ∘ q
  have hstar : star (transZigZagMatrix 1 qC) = (transZigZagMatrix 1 qC)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, ← transZigZagMatrix_one_map_ofReal q,
      matrix_map_ofReal_conjTranspose, Matrix.transpose_map]
  rw [metricTheta_map_ofReal w q, metricTheta_eq_mul_diagonal_mul_transpose wC qC, ← hstar]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff (isUnit_transZigZagMatrix_one qC)).mpr
    (Matrix.PosDef.diagonal fun n ↦ Complex.zero_lt_real.mpr (hw n))

/-- Closed-form inverse of `infMetricThetaRcfMatrix w q` in `Matrix.RcfMatrix ℕ K`. -/
noncomputable def infMetricThetaInvRcfMatrix {K : Type*} [DivisionRing K] (w q : ℕ → K) :
    Matrix.RcfMatrix ℕ K :=
  infZigZagRcfMatrix 1 (-q) * infThetaDiagRcfMatrix (fun n ↦ (w n)⁻¹) *
    infTransZigZagRcfMatrix 1 (-q)

/-- Defining formula for `infMetricThetaInvRcfMatrix`. -/
theorem infMetricThetaInvRcfMatrix_def {K : Type*} [DivisionRing K] (w q : ℕ → K) :
    infMetricThetaInvRcfMatrix w q =
      infZigZagRcfMatrix 1 (-q) * infThetaDiagRcfMatrix (fun n ↦ (w n)⁻¹) *
        infTransZigZagRcfMatrix 1 (-q) := rfl

/-- Entry evaluation of `infMetricThetaInvRcfMatrix`. -/
@[simp, grind =] theorem infMetricThetaInvRcfMatrix_entry {K : Type*} [DivisionRing K]
    (w q : ℕ → K) :
    (infMetricThetaInvRcfMatrix w q).entry =
      (infZigZagRcfMatrix 1 (-q) * infThetaDiagRcfMatrix (fun n ↦ (w n)⁻¹) *
        infTransZigZagRcfMatrix 1 (-q)).entry := rfl

private lemma infThetaDiagRcfMatrix_mul_inv {K : Type*} [Field K]
    (w : ℕ → K) (hw : ∀ n : ℕ, w n ≠ 0) :
    infThetaDiagRcfMatrix w * infThetaDiagRcfMatrix (fun n ↦ (w n)⁻¹) = 1 := by
  rw [infThetaDiagRcfMatrix_mul_infThetaDiagRcfMatrix, ← infThetaDiagRcfMatrix_one]
  exact congrArg infThetaDiagRcfMatrix (funext fun n ↦ mul_inv_cancel₀ (hw n))

private lemma infThetaDiagRcfMatrix_inv_mul {K : Type*} [Field K]
    (w : ℕ → K) (hw : ∀ n : ℕ, w n ≠ 0) :
    infThetaDiagRcfMatrix (fun n ↦ (w n)⁻¹) * infThetaDiagRcfMatrix w = 1 := by
  rw [infThetaDiagRcfMatrix_mul_infThetaDiagRcfMatrix, ← infThetaDiagRcfMatrix_one]
  exact congrArg infThetaDiagRcfMatrix (funext fun n ↦ inv_mul_cancel₀ (hw n))

/-- Right-inverse identity `infMetricThetaRcfMatrix w q * infMetricThetaInvRcfMatrix w q = 1`. -/
theorem infMetricThetaRcfMatrix_mul_inv {K : Type*} [Field K]
    (w q : ℕ → K) (hw : ∀ n : ℕ, w n ≠ 0) :
    infMetricThetaRcfMatrix w q * infMetricThetaInvRcfMatrix w q = 1 := by
  rw [infMetricThetaRcfMatrix_eq_mul_diag_mul_transpose w q, infMetricThetaInvRcfMatrix_def,
    infTransZigZagRcfMatrix_transpose]
  exact three_mul_inv_eq_one (infTransZigZagRcfMatrix_one_mul_neg q)
    (infThetaDiagRcfMatrix_mul_inv w hw) (infZigZagRcfMatrix_one_mul_neg q)

/-- Left-inverse identity `infMetricThetaInvRcfMatrix w q * infMetricThetaRcfMatrix w q = 1`. -/
theorem infMetricThetaInvRcfMatrix_mul {K : Type*} [Field K]
    (w q : ℕ → K) (hw : ∀ n : ℕ, w n ≠ 0) :
    infMetricThetaInvRcfMatrix w q * infMetricThetaRcfMatrix w q = 1 := by
  rw [infMetricThetaRcfMatrix_eq_mul_diag_mul_transpose w q, infMetricThetaInvRcfMatrix_def,
    infTransZigZagRcfMatrix_transpose]
  exact three_mul_inv_eq_one (infZigZagRcfMatrix_neg_mul_one q)
    (infThetaDiagRcfMatrix_inv_mul w hw) (infTransZigZagRcfMatrix_neg_mul_one q)

/-- Over a field, `infMetricThetaRcfMatrix w q` is a unit when all weights `w n` are nonzero. -/
theorem isUnit_infMetricThetaRcfMatrix {K : Type*} [Field K]
    (w q : ℕ → K) (hw : ∀ n : ℕ, w n ≠ 0) :
    IsUnit (infMetricThetaRcfMatrix w q) :=
  ⟨⟨infMetricThetaRcfMatrix w q, infMetricThetaInvRcfMatrix w q,
    infMetricThetaRcfMatrix_mul_inv w q hw, infMetricThetaInvRcfMatrix_mul w q hw⟩, rfl⟩

/-- Closed-form inverse of `infMetricThetaColFinite w q` in `Matrix.ColFinite ℕ K`. -/
noncomputable def infMetricThetaInvColFinite {K : Type*} [Field K] (w q : ℕ → K) :
    Matrix.ColFinite ℕ K :=
  infZigZagColFinite 1 (-q) * Matrix.ColFinite.diagonal (fun n ↦ (w n)⁻¹) *
    infTransZigZagColFinite 1 (-q)

/-- Defining formula for `infMetricThetaInvColFinite`. -/
theorem infMetricThetaInvColFinite_def {K : Type*} [Field K] (w q : ℕ → K) :
    infMetricThetaInvColFinite w q =
      infZigZagColFinite 1 (-q) * Matrix.ColFinite.diagonal (fun n ↦ (w n)⁻¹) *
        infTransZigZagColFinite 1 (-q) := rfl

/-- Entry evaluation of `infMetricThetaInvColFinite`. -/
@[simp, grind =] theorem infMetricThetaInvColFinite_apply {K : Type*} [Field K]
    (w q : ℕ → K) (i j : ℕ) :
    infMetricThetaInvColFinite w q i j =
      (infZigZagColFinite 1 (-q) * Matrix.ColFinite.diagonal (fun n ↦ (w n)⁻¹) *
        infTransZigZagColFinite 1 (-q)) i j := rfl

private lemma colFinite_diagonal_mul_diagonal {K : Type*} [Ring K] (d₁ d₂ : ℕ → K) :
    Matrix.ColFinite.diagonal d₁ * Matrix.ColFinite.diagonal d₂ =
      Matrix.ColFinite.diagonal fun n ↦ d₁ n * d₂ n := by
  ext i j; rw [Matrix.ColFinite.mul_diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.ColFinite.diagonal_apply_ne _ hij]

private lemma colFinite_diagonal_mul_inv {K : Type*} [Field K]
    (w : ℕ → K) (hw : ∀ n : ℕ, w n ≠ 0) :
    Matrix.ColFinite.diagonal w * Matrix.ColFinite.diagonal (fun n ↦ (w n)⁻¹) = 1 := by
  rw [colFinite_diagonal_mul_diagonal, Matrix.ColFinite.one_def]
  exact congrArg Matrix.ColFinite.diagonal (funext fun n ↦ mul_inv_cancel₀ (hw n))

private lemma colFinite_diagonal_inv_mul {K : Type*} [Field K]
    (w : ℕ → K) (hw : ∀ n : ℕ, w n ≠ 0) :
    Matrix.ColFinite.diagonal (fun n ↦ (w n)⁻¹) * Matrix.ColFinite.diagonal w = 1 := by
  rw [colFinite_diagonal_mul_diagonal, Matrix.ColFinite.one_def]
  exact congrArg Matrix.ColFinite.diagonal (funext fun n ↦ inv_mul_cancel₀ (hw n))

/-- Right-inverse identity `infMetricThetaColFinite w q * infMetricThetaInvColFinite w q = 1`. -/
theorem infMetricThetaColFinite_mul_inv {K : Type*} [Field K]
    (w q : ℕ → K) (hw : ∀ n : ℕ, w n ≠ 0) :
    infMetricThetaColFinite w q * infMetricThetaInvColFinite w q = 1 := by
  rw [infMetricThetaColFinite_eq_mul_diag_mul_zigZag w q, infMetricThetaInvColFinite_def]
  exact three_mul_inv_eq_one (infTransZigZagColFinite_one_mul_neg q)
    (colFinite_diagonal_mul_inv w hw) (infZigZagColFinite_one_mul_neg q)

/-- Left-inverse identity `infMetricThetaInvColFinite w q * infMetricThetaColFinite w q = 1`. -/
theorem infMetricThetaInvColFinite_mul {K : Type*} [Field K]
    (w q : ℕ → K) (hw : ∀ n : ℕ, w n ≠ 0) :
    infMetricThetaInvColFinite w q * infMetricThetaColFinite w q = 1 := by
  rw [infMetricThetaColFinite_eq_mul_diag_mul_zigZag w q, infMetricThetaInvColFinite_def]
  exact three_mul_inv_eq_one (infZigZagColFinite_neg_mul_one q)
    (colFinite_diagonal_inv_mul w hw) (infTransZigZagColFinite_neg_mul_one q)

/-- Over a field, `infMetricThetaColFinite w q` is a unit when all weights `w n` are nonzero. -/
theorem isUnit_infMetricThetaColFinite {K : Type*} [Field K]
    (w q : ℕ → K) (hw : ∀ n : ℕ, w n ≠ 0) :
    IsUnit (infMetricThetaColFinite w q) :=
  ⟨⟨infMetricThetaColFinite w q, infMetricThetaInvColFinite w q,
    infMetricThetaColFinite_mul_inv w q hw, infMetricThetaInvColFinite_mul w q hw⟩, rfl⟩

private lemma inf_ketket_vec_props {R : Type*} [CommRing R] (w q : ℕ → R) (v : ℕ →₀ R) :
    let S : Finset ℕ := v.support.biUnion fun i ↦ ({i - 1, i, i + 1} : Finset ℕ)
    (∀ n : ℕ, (∑ᶠ i : ℕ, infTransZigZagMatrix 1 q i n * v i) =
      ∑ i ∈ v.support, infTransZigZagMatrix 1 q i n * v i) ∧
    (∀ n : ℕ, n ∉ S → (∑ᶠ i : ℕ, infTransZigZagMatrix 1 q i n * v i) = 0) ∧
    ((∑ᶠ n : ℕ, w n * (∑ᶠ i : ℕ, infTransZigZagMatrix 1 q i n * v i) ^ 2) =
      ∑ n ∈ S, w n * (∑ᶠ i : ℕ, infTransZigZagMatrix 1 q i n * v i) ^ 2) := by
  intro S
  have hu_sum : ∀ n : ℕ, (∑ᶠ i : ℕ, infTransZigZagMatrix 1 q i n * v i) =
      ∑ i ∈ v.support, infTransZigZagMatrix 1 q i n * v i := by
    intro n; refine finsum_eq_sum_of_support_subset _ (s := v.support) fun i hi ↦ ?_
    rw [Finset.mem_coe, Finsupp.mem_support_iff]; intro hvi; apply hi
    change infTransZigZagMatrix 1 q i n * v i = 0; rw [hvi, mul_zero]
  have hu_zero : ∀ n : ℕ, n ∉ S → (∑ᶠ i : ℕ, infTransZigZagMatrix 1 q i n * v i) = 0 := by
    intro n hn; rw [hu_sum n]; refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hni : n ∉ ({i - 1, i, i + 1} : Finset ℕ) :=
      fun hmem ↦ hn (Finset.mem_biUnion.mpr ⟨i, hi, hmem⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
    have hW : infTransZigZagMatrix (1 : ℕ → R) q i n = 0 := by
      rw [infTransZigZagMatrix_apply_ite]; split_ifs <;> first | rfl | exfalso; grind
    rw [hW, zero_mul]
  have hRHS : (∑ᶠ n : ℕ, w n * (∑ᶠ i : ℕ, infTransZigZagMatrix 1 q i n * v i) ^ 2) =
      ∑ n ∈ S, w n * (∑ᶠ i : ℕ, infTransZigZagMatrix 1 q i n * v i) ^ 2 := by
    refine finsum_eq_sum_of_support_subset _ (s := S) fun n hn ↦ ?_
    rw [Finset.mem_coe]; by_contra hnS; apply hn
    change w n * (∑ᶠ i : ℕ, infTransZigZagMatrix 1 q i n * v i) ^ 2 = 0
    rw [hu_zero n hnS]; ring
  exact ⟨hu_sum, hu_zero, hRHS⟩

/-- Quadratic-form factorization of `infMetricTheta w q` on finitely supported vectors
`v : ℕ →₀ R`:
$\sum_i v_i \sum_j \Theta_{ij} v_j = \sum_n w_n \left(\sum_i H^{(TZZM)}(\vec{1}, \vec{q})_{in}
v_i\right)^2$. -/
theorem infMetricTheta_quadratic_eq_finsum {R : Type*} [CommRing R]
    (w q : ℕ → R) (v : ℕ →₀ R) :
    (∑ᶠ i : ℕ, v i * (∑ᶠ j : ℕ, infMetricTheta w q i j * v j)) =
      ∑ᶠ n : ℕ, w n * (∑ᶠ i : ℕ, infTransZigZagMatrix 1 q i n * v i) ^ 2 := by
  let S : Finset ℕ := v.support.biUnion fun i ↦ ({i - 1, i, i + 1} : Finset ℕ)
  let u : ℕ → R := fun n ↦ ∑ᶠ i : ℕ, infTransZigZagMatrix 1 q i n * v i
  obtain ⟨hu_sum, _, hRHS⟩ := inf_ketket_vec_props w q v
  have hLHS :
      (∑ᶠ i : ℕ, v i * (∑ᶠ j : ℕ, infMetricTheta w q i j * v j)) =
        ∑ i ∈ v.support, v i * (∑ j ∈ v.support, infMetricTheta w q i j * v j) := by
    rw [finsum_eq_sum_of_support_subset _ (s := v.support)]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [finsum_eq_sum_of_support_subset _ (s := v.support)]
      intro j hj; rw [Finset.mem_coe, Finsupp.mem_support_iff]
      intro hvj; apply hj; change infMetricTheta w q i j * v j = 0; rw [hvj, mul_zero]
    · intro i hi; rw [Finset.mem_coe, Finsupp.mem_support_iff]
      intro hvi; apply hi; change v i * _ = 0; rw [hvi, zero_mul]
  rw [hLHS, hRHS]
  have hinner :
      ∀ i ∈ v.support,
        (∑ j ∈ v.support, infMetricTheta w q i j * v j) =
          ∑ n ∈ S, w n * infTransZigZagMatrix 1 q i n * u n := by
    intro i hi
    have hθ : ∀ j : ℕ, infMetricTheta w q i j =
        ∑ n ∈ S, w n * infTransZigZagMatrix 1 q i n * infTransZigZagMatrix 1 q j n := by
      intro j; rw [infMetricTheta_apply_eq_finsum w q i j]
      refine finsum_eq_sum_of_support_subset _ (s := S) fun n hn ↦ ?_
      rw [Finset.mem_coe]; by_contra hnS; apply hn
      have hni : n ∉ ({i - 1, i, i + 1} : Finset ℕ) :=
        fun hmem ↦ hnS (Finset.mem_biUnion.mpr ⟨i, hi, hmem⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
      have hW : infTransZigZagMatrix (1 : ℕ → R) q i n = 0 := by
        rw [infTransZigZagMatrix_apply_ite]; split_ifs <;> first | rfl | exfalso; grind
      change w n * infTransZigZagMatrix 1 q i n * infTransZigZagMatrix 1 q j n = 0
      rw [hW, mul_zero, zero_mul]
    calc
      (∑ j ∈ v.support, infMetricTheta w q i j * v j)
        = ∑ j ∈ v.support, ∑ n ∈ S,
            w n * infTransZigZagMatrix 1 q i n * (infTransZigZagMatrix 1 q j n * v j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hθ j, Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ ↦ mul_assoc _ _ _
      _ = ∑ n ∈ S, w n * infTransZigZagMatrix 1 q i n * u n := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ ↦ ?_
            dsimp only [u]; rw [← Finset.mul_sum, ← hu_sum n]
  calc
    (∑ i ∈ v.support, v i * (∑ j ∈ v.support, infMetricTheta w q i j * v j))
      = ∑ i ∈ v.support, ∑ n ∈ S, w n * (infTransZigZagMatrix 1 q i n * v i) * u n := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hinner i hi, Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
    _ = ∑ n ∈ S, w n * (u n) ^ 2 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ ↦ ?_
          have hpull : (∑ i ∈ v.support, w n * (infTransZigZagMatrix 1 q i n * v i) * u n) =
              (w n * ∑ i ∈ v.support, infTransZigZagMatrix 1 q i n * v i) * u n := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
          dsimp only [u]; rw [hpull, ← hu_sum n, mul_assoc, sq]

/-- Over `ℝ`, if all weights `w n` are strictly positive, then the quadratic form of
`infMetricTheta w q` is strictly positive on every nonzero finitely supported vector
`v : ℕ →₀ ℝ`. -/
theorem infMetricTheta_quadratic_pos (w q : ℕ → ℝ) (hw : ∀ n : ℕ, 0 < w n)
    {v : ℕ →₀ ℝ} (hv : v ≠ 0) :
    0 < ∑ᶠ i : ℕ, v i * (∑ᶠ j : ℕ, infMetricTheta w q i j * v j) := by
  rw [infMetricTheta_quadratic_eq_finsum w q v]
  let S : Finset ℕ := v.support.biUnion fun i ↦ ({i - 1, i, i + 1} : Finset ℕ)
  let u : ℕ → ℝ := fun n ↦ ∑ᶠ i : ℕ, infTransZigZagMatrix 1 q i n * v i
  obtain ⟨hu_sum, hu_zero, hRHS⟩ := inf_ketket_vec_props w q v
  change 0 < ∑ᶠ n : ℕ, w n * (u n) ^ 2
  rw [hRHS]
  have hu_ne : ∃ n₀ ∈ S, u n₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hu_all : ∀ n : ℕ, u n = 0 := fun n ↦
      if hnS : n ∈ S then hall n hnS else hu_zero n hnS
    apply hv; ext k; rw [Finsupp.zero_apply]
    let T : Finset ℕ := S ∪ ({k - 1, k, k + 1} : Finset ℕ)
    have hzero : (∑ n ∈ T, infZigZagMatrix 1 (-q) k n * u n) = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by rw [hu_all n, mul_zero]
    have hrecover : (∑ n ∈ T, infZigZagMatrix 1 (-q) k n * u n) = v k := by
      calc
        (∑ n ∈ T, infZigZagMatrix 1 (-q) k n * u n)
          = ∑ n ∈ T, ∑ i ∈ v.support,
              (infZigZagMatrix 1 (-q) k n * infZigZagMatrix 1 q n i) * v i := by
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              dsimp only [u]; rw [hu_sum n, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm
        _ = ∑ i ∈ v.support, (1 : Matrix.ColFinite ℕ ℝ) k i * v i := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [← Finset.sum_mul, ← infZigZagColFinite_neg_mul_one q,
                Matrix.ColFinite.mul_apply_eq_sum_finset _ _ k i (s := T)]
              · rfl
              · intro n hn
                apply Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩))
                simpa using infZigZagMatrix_col_support_subset (1 : ℕ → ℝ) q i hn
        _ = v k := by
              by_cases hk : k ∈ v.support
              · rw [Finset.sum_eq_single k]
                · simp
                · intro i _ hik; rw [Matrix.ColFinite.one_apply_ne (Ne.symm hik), zero_mul]
                · intro hk'; exact False.elim (hk' hk)
              · rw [Finsupp.notMem_support_iff.mp hk]; refine Finset.sum_eq_zero fun i hi ↦ ?_
                rw [Matrix.ColFinite.one_apply_ne (fun h : k = i ↦ hk (h ▸ hi)), zero_mul]
    exact hrecover.symm.trans hzero
  obtain ⟨n₀, hn₀S, hn₀⟩ := hu_ne
  exact Finset.sum_pos' (fun n _ ↦ mul_nonneg (hw n).le (sq_nonneg _))
    ⟨n₀, hn₀S, mul_pos (hw n₀) (sq_pos_of_ne_zero hn₀)⟩

end HermiticityInversionPosDef

/-! ### 3. Quasi-Hermiticity and completeness of the three-component metric -/

section QuasiHermiticityAndCompleteness

/-- Algebraic intertwining identity
$H^{(TZZM)}(\vec{a}, \vec{c})\,\Theta(\vec{w}, \vec{q}^{(T)}) =
\Theta(\vec{w}, \vec{q}^{(T)})\,H^{(ZZM)}(\vec{a}, \vec{c})$
over any field when adjacent diagonal entries of `a` are distinct. -/
theorem transZigZagMatrix_mul_metricTheta {M : ℕ} {K : Type*} [Field K]
    (a : Fin M → K) (c : Fin (M - 1) → K) (w : Fin M → K)
    (ha : ∀ k : Fin (M - 1), a ⟨k.val, by omega⟩ ≠ a ⟨k.val + 1, by omega⟩) :
    transZigZagMatrix a c * metricTheta w (tzzEigenParam a c) =
      metricTheta w (tzzEigenParam a c) * zigZagMatrix a c := by
  let q := tzzEigenParam a c
  let W := transZigZagMatrix (1 : Fin M → K) q
  have hW : transZigZagMatrix a c * W = W * Matrix.diagonal a := by
    simpa only [W, q, ← tzzEigenMatrix_def] using transZigZagMatrix_mul_tzzEigenMatrix a c ha
  have hWT : Wᵀ * zigZagMatrix a c = Matrix.diagonal a * Wᵀ := by
    have htr := congrArg Matrix.transpose hW
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, transZigZagMatrix_transpose,
      Matrix.diagonal_transpose] at htr
  have hdiag : Matrix.diagonal a * Matrix.diagonal w = Matrix.diagonal w * Matrix.diagonal a := by
    rw [diagonal_mul_diagonal', diagonal_mul_diagonal']
    exact congrArg Matrix.diagonal (funext fun i ↦ mul_comm _ _)
  rw [metricTheta_eq_mul_diagonal_mul_transpose w q]
  exact conj_diag_intertwine hW hWT hdiag

/-- Over `ℝ`, `zigZagMatrix a c` is quasi-Hermitian with respect to
`metricTheta w (tzzEigenParam a c)` when adjacent diagonal entries are distinct and `w > 0`. -/
theorem zigZagMatrix_isQuasiHermitianWith {M : ℕ}
    (a : Fin M → ℝ) (c : Fin (M - 1) → ℝ) (w : Fin M → ℝ)
    (ha : ∀ k : Fin (M - 1), a ⟨k.val, by omega⟩ ≠ a ⟨k.val + 1, by omega⟩)
    (hw : ∀ n : Fin M, 0 < w n) :
    (zigZagMatrix a c).IsQuasiHermitianWith (metricTheta w (tzzEigenParam a c)) := by
  rw [PaperLib.Matrix.isQuasiHermitianWith_iff_conjTranspose_mul_eq]
  refine ⟨metricTheta_posDef w (tzzEigenParam a c) hw,
    isUnit_metricTheta w (tzzEigenParam a c) (fun n ↦ (hw n).ne'), ?_⟩
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, zigZagMatrix_transpose]
  exact transZigZagMatrix_mul_metricTheta a c w ha

/-- Over `ℝ`, `zigZagMatrix a c` is quasi-Hermitian when adjacent diagonal entries are distinct. -/
theorem zigZagMatrix_isQuasiHermitian {M : ℕ}
    (a : Fin M → ℝ) (c : Fin (M - 1) → ℝ)
    (ha : ∀ k : Fin (M - 1), a ⟨k.val, by omega⟩ ≠ a ⟨k.val + 1, by omega⟩) :
    (zigZagMatrix a c).IsQuasiHermitian :=
  ⟨metricTheta (fun _ ↦ 1) (tzzEigenParam a c),
    zigZagMatrix_isQuasiHermitianWith a c (fun _ ↦ 1) ha fun _ ↦ zero_lt_one⟩

/-- Over `ℝ`, `zigZagMatrix a c` is pseudo-Hermitian with respect to
`metricTheta w (tzzEigenParam a c)` when adjacent diagonal entries are distinct and `w ≠ 0`. -/
theorem zigZagMatrix_isPseudoHermitianWith {M : ℕ}
    (a : Fin M → ℝ) (c : Fin (M - 1) → ℝ) (w : Fin M → ℝ)
    (ha : ∀ k : Fin (M - 1), a ⟨k.val, by omega⟩ ≠ a ⟨k.val + 1, by omega⟩)
    (hw : ∀ n : Fin M, w n ≠ 0) :
    (zigZagMatrix a c).IsPseudoHermitianWith (metricTheta w (tzzEigenParam a c)) := by
  rw [PaperLib.Matrix.isPseudoHermitianWith_iff_conjTranspose_mul_eq]
  refine ⟨metricTheta_isHermitian w (tzzEigenParam a c),
    isUnit_metricTheta w (tzzEigenParam a c) hw, ?_⟩
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, zigZagMatrix_transpose]
  exact transZigZagMatrix_mul_metricTheta a c w ha

/-- Over `ℝ`, `zigZagMatrix a c` is weakly pseudo-Hermitian with respect to
`metricTheta w (tzzEigenParam a c)` when adjacent diagonal entries are distinct and `w ≠ 0`. -/
theorem zigZagMatrix_isWeaklyPseudoHermitianWith {M : ℕ}
    (a : Fin M → ℝ) (c : Fin (M - 1) → ℝ) (w : Fin M → ℝ)
    (ha : ∀ k : Fin (M - 1), a ⟨k.val, by omega⟩ ≠ a ⟨k.val + 1, by omega⟩)
    (hw : ∀ n : Fin M, w n ≠ 0) :
    (zigZagMatrix a c).IsWeaklyPseudoHermitianWith (metricTheta w (tzzEigenParam a c)) :=
  (zigZagMatrix_isPseudoHermitianWith a c w ha hw).isWeaklyPseudoHermitianWith

/-- Over `ℝ`, `zigZagMatrix a c` is quasi-Hermitian with respect to
`metricTheta (kappaSq κ) (tzzEigenParam a c)` when adjacent diagonal entries are distinct and
all `κ n` are nonzero. -/
theorem zigZagMatrix_isQuasiHermitianWith_kappaSq {M : ℕ}
    (a : Fin M → ℝ) (c : Fin (M - 1) → ℝ) (κ : Fin M → ℝ)
    (ha : ∀ k : Fin (M - 1), a ⟨k.val, by omega⟩ ≠ a ⟨k.val + 1, by omega⟩)
    (hκ : ∀ n : Fin M, κ n ≠ 0) :
    (zigZagMatrix a c).IsQuasiHermitianWith (metricTheta (kappaSq κ) (tzzEigenParam a c)) :=
  zigZagMatrix_isQuasiHermitianWith a c (kappaSq κ) ha fun n ↦ sq_pos_of_ne_zero (hκ n)

/-- Over `ℂ`, `(zigZagMatrix a c).map Complex.ofReal` is quasi-Hermitian with respect to
`(metricTheta w (tzzEigenParam a c)).map Complex.ofReal` for real `a, c, w` with distinct
adjacent diagonal entries and positive weights. -/
theorem zigZagMatrix_complex_isQuasiHermitianWith {M : ℕ}
    (a : Fin M → ℝ) (c : Fin (M - 1) → ℝ) (w : Fin M → ℝ)
    (ha : ∀ k : Fin (M - 1), a ⟨k.val, by omega⟩ ≠ a ⟨k.val + 1, by omega⟩)
    (hw : ∀ n : Fin M, 0 < w n) :
    ((zigZagMatrix a c).map Complex.ofReal).IsQuasiHermitianWith
      ((metricTheta w (tzzEigenParam a c)).map Complex.ofReal) := by
  have hunit : IsUnit ((metricTheta w (tzzEigenParam a c)).map Complex.ofReal) := by
    rw [metricTheta_map_ofReal]
    exact isUnit_metricTheta _ _ fun n ↦ Complex.ofReal_ne_zero.mpr (hw n).ne'
  rw [PaperLib.Matrix.isQuasiHermitianWith_iff_conjTranspose_mul_eq]
  refine ⟨metricTheta_complex_posDef w (tzzEigenParam a c) hw, hunit, ?_⟩
  rw [matrix_map_ofReal_conjTranspose, zigZagMatrix_transpose, ← matrix_map_ofReal_mul,
    ← matrix_map_ofReal_mul, transZigZagMatrix_mul_metricTheta a c w ha]

/-- Over `ℂ`, `(zigZagMatrix a c).map Complex.ofReal` is quasi-Hermitian for any real parameters
`a, c` with distinct adjacent diagonal entries. -/
theorem zigZagMatrix_complex_isQuasiHermitian {M : ℕ}
    (a : Fin M → ℝ) (c : Fin (M - 1) → ℝ)
    (ha : ∀ k : Fin (M - 1), a ⟨k.val, by omega⟩ ≠ a ⟨k.val + 1, by omega⟩) :
    ((zigZagMatrix a c).map Complex.ofReal).IsQuasiHermitian :=
  ⟨(metricTheta (fun _ ↦ 1) (tzzEigenParam a c)).map Complex.ofReal,
    zigZagMatrix_complex_isQuasiHermitianWith a c (fun _ ↦ 1) ha fun _ ↦ zero_lt_one⟩

/-- Congruence diagonalization of `metricTheta w (tzzEigenParam a c)` by `tzzEigenMatrixInv a c`. -/
theorem tzzEigenMatrixInv_mul_metricTheta_mul_transpose {M : ℕ} {K : Type*} [Field K]
    (a : Fin M → K) (c : Fin (M - 1) → K) (w : Fin M → K) :
    tzzEigenMatrixInv a c * metricTheta w (tzzEigenParam a c) * (tzzEigenMatrixInv a c)ᵀ =
      Matrix.diagonal w := by
  rw [metricTheta_eq_mul_diagonal_mul_transpose w (tzzEigenParam a c), ← tzzEigenMatrix_def]
  calc
    tzzEigenMatrixInv a c * (tzzEigenMatrix a c * Matrix.diagonal w * (tzzEigenMatrix a c)ᵀ) *
        (tzzEigenMatrixInv a c)ᵀ
      = (tzzEigenMatrixInv a c * tzzEigenMatrix a c) * Matrix.diagonal w *
          (tzzEigenMatrixInv a c * tzzEigenMatrix a c)ᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal w := by
          rw [tzzEigenMatrixInv_mul a c, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- **Algebraic completeness of the three-component metric**: over any field `K`, if the
diagonal parameters `a : Fin M → K` are pairwise distinct (`Function.Injective a`) and
`Θ : Matrix (Fin M) (Fin M) K` satisfies `(zigZagMatrix a c)ᵀ * Θ = Θ * zigZagMatrix a c`,
then `Θ = metricTheta w (tzzEigenParam a c)` for a unique weight vector `w : Fin M → K`. -/
theorem eq_metricTheta_of_intertwining {M : ℕ} {K : Type*} [Field K]
    (a : Fin M → K) (c : Fin (M - 1) → K) (ha_inj : Function.Injective a)
    {Θ : Matrix (Fin M) (Fin M) K} (hΘ : (zigZagMatrix a c)ᵀ * Θ = Θ * zigZagMatrix a c) :
    ∃! w : Fin M → K, Θ = metricTheta w (tzzEigenParam a c) := by
  let W := tzzEigenMatrix a c
  let W_inv := tzzEigenMatrixInv a c
  let D := W_inv * Θ * W_invᵀ
  have hW : transZigZagMatrix a c * W = W * Matrix.diagonal a :=
    transZigZagMatrix_mul_tzzEigenMatrix a c (adj_ne_of_injective_fin ha_inj)
  have hWT : W_invᵀ * Wᵀ = 1 := by
    rw [← Matrix.transpose_mul, tzzEigenMatrix_mul_inv a c, Matrix.transpose_one]
  have hH_WT : zigZagMatrix a c * W_invᵀ = W_invᵀ * Matrix.diagonal a := by
    have hW_inv_H : W_inv * transZigZagMatrix a c = Matrix.diagonal a * W_inv := by
      rw [← Matrix.mul_one (W_inv * transZigZagMatrix a c), ← tzzEigenMatrix_mul_inv a c,
        ← Matrix.mul_assoc, Matrix.mul_assoc W_inv, hW, ← Matrix.mul_assoc,
        tzzEigenMatrixInv_mul a c, Matrix.one_mul]
    have htr := congrArg Matrix.transpose hW_inv_H
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, transZigZagMatrix_transpose,
      Matrix.diagonal_transpose] at htr
  have hΘ' : transZigZagMatrix a c * Θ = Θ * zigZagMatrix a c := by rwa [← zigZagMatrix_transpose]
  obtain ⟨hD_comm, hΘ_decomp⟩ := conj_commutes_diag
    (tzzEigenMatrix_mul_inv a c) (tzzEigenMatrixInv_mul a c) hWT hW hH_WT hΘ'
  have hD_diag : D = Matrix.diagonal fun n ↦ D n n := by
    ext i j; rw [Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right hij]
      have hij_entry := congrFun (congrFun hD_comm i) j
      rw [diagonal_mul_apply', mul_diagonal_apply'] at hij_entry
      have hsub : (a i - a j) * D i j = 0 := by linear_combination hij_entry
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr fun h ↦ hij (ha_inj h))
  have hΘ_eq : Θ = metricTheta (fun n ↦ D n n) (tzzEigenParam a c) := by
    rw [metricTheta_eq_mul_diagonal_mul_transpose _ (tzzEigenParam a c),
      ← tzzEigenMatrix_def, ← hD_diag]
    exact hΘ_decomp
  refine ⟨fun n ↦ D n n, hΘ_eq, fun w' hw' ↦ ?_⟩
  ext n
  have hconj := tzzEigenMatrixInv_mul_metricTheta_mul_transpose a c w'
  rw [← hw'] at hconj
  change D = Matrix.diagonal w' at hconj
  simpa [Matrix.diagonal_apply] using (congrFun (congrFun hconj n) n).symm

/-- **Completeness of `metricTheta` for quasi-Hermitian zig-zag matrices**: over `ℝ`, if the
diagonal parameters `a : Fin M → ℝ` are pairwise distinct (`Function.Injective a`) and
`(zigZagMatrix a c).IsQuasiHermitianWith Θ`, then `Θ = metricTheta w (tzzEigenParam a c)` for a
unique weight vector `w : Fin M → ℝ`, and every weight `w n` is strictly positive. -/
theorem eq_metricTheta_of_isQuasiHermitianWith {M : ℕ}
    (a : Fin M → ℝ) (c : Fin (M - 1) → ℝ) (ha_inj : Function.Injective a)
    {Θ : Matrix (Fin M) (Fin M) ℝ} (hΘ : (zigZagMatrix a c).IsQuasiHermitianWith Θ) :
    ∃! w : Fin M → ℝ, Θ = metricTheta w (tzzEigenParam a c) ∧ ∀ n : Fin M, 0 < w n := by
  have hinter : (zigZagMatrix a c)ᵀ * Θ = Θ * zigZagMatrix a c := by
    have h := hΘ.conjTranspose_mul_eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨w, hw_eq, hw_uniq⟩ := eq_metricTheta_of_intertwining a c ha_inj hinter
  have hw_pos : ∀ n : Fin M, 0 < w n := by
    apply (metricTheta_posDef_iff w (tzzEigenParam a c)).mp; rw [← hw_eq]; exact hΘ.posDef_metric
  exact ⟨w, ⟨hw_eq, hw_pos⟩, fun w' ⟨hw'_eq, _⟩ ↦ hw_uniq w' hw'_eq⟩

/-- Infinite-dimensional intertwining identity in `Matrix.RcfMatrix ℕ K` when adjacent
diagonal entries of `a` are distinct. -/
theorem infTransZigZagRcfMatrix_mul_infMetricThetaRcfMatrix {K : Type*} [Field K]
    (a c w : ℕ → K) (ha : ∀ k : ℕ, a k ≠ a (k + 1)) :
    infTransZigZagRcfMatrix a c * infMetricThetaRcfMatrix w (infTzzEigenParam a c) =
      infMetricThetaRcfMatrix w (infTzzEigenParam a c) * infZigZagRcfMatrix a c := by
  let q := infTzzEigenParam a c
  let W := infTransZigZagRcfMatrix (1 : ℕ → K) q
  have hW : infTransZigZagRcfMatrix a c * W = W * infThetaDiagRcfMatrix a :=
    infTransZigZagRcfMatrix_mul_infTzzEigenRcfMatrix a c ha
  have hWT : W.transpose * infZigZagRcfMatrix a c = infThetaDiagRcfMatrix a * W.transpose := by
    have htr := congrArg Matrix.RcfMatrix.transpose hW
    rwa [rcfMatrix_transpose_mul, rcfMatrix_transpose_mul, infTransZigZagRcfMatrix_transpose,
      infThetaDiagRcfMatrix_transpose] at htr
  have hdiag : infThetaDiagRcfMatrix a * infThetaDiagRcfMatrix w =
      infThetaDiagRcfMatrix w * infThetaDiagRcfMatrix a := by
    rw [infThetaDiagRcfMatrix_mul_infThetaDiagRcfMatrix,
      infThetaDiagRcfMatrix_mul_infThetaDiagRcfMatrix]
    exact congrArg infThetaDiagRcfMatrix (funext fun n ↦ mul_comm _ _)
  rw [infMetricThetaRcfMatrix_eq_mul_diag_mul_transpose w q]
  exact conj_diag_intertwine hW hWT hdiag

/-- Infinite-dimensional intertwining identity in `Matrix.ColFinite ℕ K` when adjacent
diagonal entries of `a` are distinct. -/
theorem infTransZigZagColFinite_mul_infMetricThetaColFinite {K : Type*} [Field K]
    (a c w : ℕ → K) (ha : ∀ k : ℕ, a k ≠ a (k + 1)) :
    infTransZigZagColFinite a c * infMetricThetaColFinite w (infTzzEigenParam a c) =
      infMetricThetaColFinite w (infTzzEigenParam a c) * infZigZagColFinite a c := by
  ext i j
  have hij := congrArg (fun M : Matrix.RcfMatrix ℕ K ↦ M.entry i j)
    (infTransZigZagRcfMatrix_mul_infMetricThetaRcfMatrix a c w ha)
  simpa only [Matrix.RcfMatrix.entry_mul_eq_finsum, Matrix.ColFinite.mul_apply,
    infTransZigZagColFinite_apply, infTransZigZagRcfMatrix_entry,
    infMetricThetaColFinite_apply, infMetricThetaRcfMatrix_entry,
    infZigZagColFinite_apply, infZigZagRcfMatrix_entry] using hij

/-- **Infinite-dimensional metric completeness**: over any field `K`, if `a : ℕ → K` is
injective and `Θ : Matrix.RcfMatrix ℕ K` satisfies
`(infZigZagRcfMatrix a c).transpose * Θ = Θ * infZigZagRcfMatrix a c`, then
`Θ = infMetricThetaRcfMatrix w (infTzzEigenParam a c)` for a unique sequence `w : ℕ → K`. -/
theorem eq_infMetricThetaRcfMatrix_of_intertwining {K : Type*} [Field K]
    (a c : ℕ → K) (ha_inj : Function.Injective a) {Θ : Matrix.RcfMatrix ℕ K}
    (hΘ : (infZigZagRcfMatrix a c).transpose * Θ = Θ * infZigZagRcfMatrix a c) :
    ∃! w : ℕ → K, Θ = infMetricThetaRcfMatrix w (infTzzEigenParam a c) := by
  have ha : ∀ k : ℕ, a k ≠ a (k + 1) :=
    fun k hk ↦ Nat.ne_of_lt (Nat.lt_succ_self k) (ha_inj hk)
  let q := infTzzEigenParam a c
  let W := infTransZigZagRcfMatrix (1 : ℕ → K) q
  let W_inv := infTransZigZagRcfMatrix (1 : ℕ → K) (-q)
  let D := W_inv * Θ * W_inv.transpose
  have hWW : W * W_inv = 1 := infTransZigZagRcfMatrix_one_mul_neg q
  have hW_invW : W_inv * W = 1 := infTransZigZagRcfMatrix_neg_mul_one q
  have hWT : W_inv.transpose * W.transpose = 1 := by
    rw [← rcfMatrix_transpose_mul, hWW, Matrix.RcfMatrix.transpose_one]
  have hW : infTransZigZagRcfMatrix a c * W = W * infThetaDiagRcfMatrix a :=
    infTransZigZagRcfMatrix_mul_infTzzEigenRcfMatrix a c ha
  have hH_WT :
      infZigZagRcfMatrix a c * W_inv.transpose = W_inv.transpose * infThetaDiagRcfMatrix a := by
    have hW_inv_H : W_inv * infTransZigZagRcfMatrix a c = infThetaDiagRcfMatrix a * W_inv := by
      rw [← mul_one (W_inv * infTransZigZagRcfMatrix a c), ← hWW, ← mul_assoc,
        mul_assoc W_inv, hW, ← mul_assoc, hW_invW, one_mul]
    have htr := congrArg Matrix.RcfMatrix.transpose hW_inv_H
    rwa [rcfMatrix_transpose_mul, rcfMatrix_transpose_mul, infTransZigZagRcfMatrix_transpose,
      infThetaDiagRcfMatrix_transpose] at htr
  have hΘ' : infTransZigZagRcfMatrix a c * Θ = Θ * infZigZagRcfMatrix a c := by
    rwa [← infZigZagRcfMatrix_transpose]
  obtain ⟨hD_comm, hΘ_decomp⟩ := conj_commutes_diag hWW hW_invW hWT hW hH_WT hΘ'
  have hD_diag : D = infThetaDiagRcfMatrix fun n ↦ D.entry n n := by
    ext i j; rw [infThetaDiagRcfMatrix_entry', infThetaDiag_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right hij]
      have hij_entry := congrArg (fun M : Matrix.RcfMatrix ℕ K ↦ M.entry i j) hD_comm
      rw [Matrix.RcfMatrix.entry_mul_eq_sum_of_subset (F := {i}) fun z hz ↦ by
        rw [Finset.mem_singleton]; by_contra hzi
        exact hz (by rw [infThetaDiagRcfMatrix_entry', infThetaDiag_apply,
          ite_eq_right (Ne.symm hzi), zero_mul])] at hij_entry
      rw [Matrix.RcfMatrix.entry_mul_eq_sum_of_subset (F := {j}) fun z hz ↦ by
        rw [Finset.mem_singleton]; by_contra hzj
        exact hz (by rw [infThetaDiagRcfMatrix_entry', infThetaDiag_apply,
          ite_eq_right hzj, mul_zero])] at hij_entry
      simp only [Finset.sum_singleton, infThetaDiagRcfMatrix_entry', infThetaDiag_apply,
        ↓reduceIte] at hij_entry
      have hsub : (a i - a j) * D.entry i j = 0 := by linear_combination hij_entry
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr fun h ↦ hij (ha_inj h))
  have hΘ_eq : Θ = infMetricThetaRcfMatrix (fun n ↦ D.entry n n) q := by
    rw [infMetricThetaRcfMatrix_eq_mul_diag_mul_transpose _ q, ← hD_diag]; exact hΘ_decomp
  refine ⟨fun n ↦ D.entry n n, hΘ_eq, fun w' hw' ↦ ?_⟩
  ext n
  have hWT' : W.transpose * W_inv.transpose = 1 := by
    rw [← rcfMatrix_transpose_mul, hW_invW, Matrix.RcfMatrix.transpose_one]
  have hconj : W_inv * Θ * W_inv.transpose = infThetaDiagRcfMatrix w' := by
    rw [hw', infMetricThetaRcfMatrix_eq_mul_diag_mul_transpose w' q]
    change W_inv * (W * infThetaDiagRcfMatrix w' * W.transpose) * W_inv.transpose = _
    simp only [mul_assoc]
    rw [hWT', mul_one, ← mul_assoc, hW_invW, one_mul]
  change D = infThetaDiagRcfMatrix w' at hconj
  have hnn := congrArg (fun M : Matrix.RcfMatrix ℕ K ↦ M.entry n n) hconj
  simpa [infThetaDiagRcfMatrix_entry', infThetaDiag_apply] using hnn.symm

end QuasiHermiticityAndCompleteness

/-! ### 4. Dyson map reconstruction and unitary-gauge invariance -/

section DysonMapReconstruction

/-- Explicit Dyson map $\Omega = \mathrm{diag}(\vec{\kappa})\,H^{(TZZM)}(\vec{1}, \vec{q})^T$
factorizing $\Theta(\vec{\kappa}^2, \vec{q}) = \Omega^T \Omega$. -/
def dysonMap {M : ℕ} {R : Type*} [Semiring R] (κ : Fin M → R) (q : Fin (M - 1) → R) :
    Matrix (Fin M) (Fin M) R :=
  Matrix.diagonal κ * (transZigZagMatrix 1 q)ᵀ

/-- Defining formula for `dysonMap`. -/
theorem dysonMap_def {M : ℕ} {R : Type*} [Semiring R] (κ : Fin M → R) (q : Fin (M - 1) → R) :
    dysonMap κ q = Matrix.diagonal κ * (transZigZagMatrix 1 q)ᵀ := rfl

/-- Entrywise evaluation of `dysonMap`. -/
@[simp, grind =] theorem dysonMap_apply {M : ℕ} {R : Type*} [Semiring R]
    (κ : Fin M → R) (q : Fin (M - 1) → R) (i j : Fin M) :
    dysonMap κ q i j = (Matrix.diagonal κ * (transZigZagMatrix 1 q)ᵀ) i j := rfl

/-- `dysonMap κ q` equals `Matrix.diagonal κ * zigZagMatrix 1 q`. -/
theorem dysonMap_eq_diagonal_mul_zigZagMatrix {M : ℕ} {R : Type*} [Semiring R]
    (κ : Fin M → R) (q : Fin (M - 1) → R) :
    dysonMap κ q = Matrix.diagonal κ * zigZagMatrix 1 q := by
  rw [dysonMap_def, transZigZagMatrix_transpose]

/-- Explicit matrix inverse of `dysonMap κ q` when every `κ n` is nonzero. -/
def dysonMapInv {M : ℕ} {K : Type*} [DivisionRing K]
    (κ : Fin M → K) (q : Fin (M - 1) → K) : Matrix (Fin M) (Fin M) K :=
  zigZagMatrix 1 (-q) * Matrix.diagonal (fun n ↦ (κ n)⁻¹)

/-- Defining formula for `dysonMapInv`. -/
theorem dysonMapInv_def {M : ℕ} {K : Type*} [DivisionRing K]
    (κ : Fin M → K) (q : Fin (M - 1) → K) :
    dysonMapInv κ q = zigZagMatrix 1 (-q) * Matrix.diagonal (fun n ↦ (κ n)⁻¹) := rfl

/-- Entrywise evaluation of `dysonMapInv`. -/
@[simp, grind =] theorem dysonMapInv_apply {M : ℕ} {K : Type*} [DivisionRing K]
    (κ : Fin M → K) (q : Fin (M - 1) → K) (i j : Fin M) :
    dysonMapInv κ q i j = (zigZagMatrix 1 (-q) * Matrix.diagonal (fun n ↦ (κ n)⁻¹)) i j := rfl

/-- Right-inverse identity `dysonMap κ q * dysonMapInv κ q = 1` when every `κ n` is nonzero. -/
theorem dysonMap_mul_inv {M : ℕ} {K : Type*} [Field K]
    (κ : Fin M → K) (q : Fin (M - 1) → K) (hκ : ∀ n : Fin M, κ n ≠ 0) :
    dysonMap κ q * dysonMapInv κ q = 1 := by
  rw [dysonMap_eq_diagonal_mul_zigZagMatrix κ q, dysonMapInv_def]
  exact two_mul_inv_eq_one (diagonal_mul_inv_eq_one κ hκ) (zigZagMatrix_one_mul_neg q)

/-- Left-inverse identity `dysonMapInv κ q * dysonMap κ q = 1` when every `κ n` is nonzero. -/
theorem inv_mul_dysonMap {M : ℕ} {K : Type*} [Field K]
    (κ : Fin M → K) (q : Fin (M - 1) → K) (hκ : ∀ n : Fin M, κ n ≠ 0) :
    dysonMapInv κ q * dysonMap κ q = 1 := by
  rw [dysonMap_eq_diagonal_mul_zigZagMatrix κ q, dysonMapInv_def]
  exact two_mul_inv_eq_one (zigZagMatrix_neg_mul_one q) (diagonal_inv_mul_eq_one κ hκ)

/-- Over a field, `dysonMap κ q` is invertible whenever every `κ n` is nonzero. -/
theorem isUnit_dysonMap {M : ℕ} {K : Type*} [Field K]
    (κ : Fin M → K) (q : Fin (M - 1) → K) (hκ : ∀ n : Fin M, κ n ≠ 0) :
    IsUnit (dysonMap κ q) :=
  ⟨⟨dysonMap κ q, dysonMapInv κ q, dysonMap_mul_inv κ q hκ, inv_mul_dysonMap κ q hκ⟩, rfl⟩

/-- Explicit nonsingular inverse formula `(dysonMap κ q)⁻¹ = dysonMapInv κ q`. -/
theorem dysonMap_inv_eq {M : ℕ} {K : Type*} [Field K]
    (κ : Fin M → K) (q : Fin (M - 1) → K) (hκ : ∀ n : Fin M, κ n ≠ 0) :
    (dysonMap κ q)⁻¹ = dysonMapInv κ q :=
  Matrix.inv_eq_right_inv (dysonMap_mul_inv κ q hκ)

/-- Dyson factorization $\Omega^T \Omega = \Theta(\vec{\kappa}^2, \vec{q})$ over any commutative
semiring. -/
theorem dysonMap_transpose_mul_self {M : ℕ} {R : Type*} [CommSemiring R]
    (κ : Fin M → R) (q : Fin (M - 1) → R) :
    (dysonMap κ q)ᵀ * dysonMap κ q = metricTheta (kappaSq κ) q := by
  rw [dysonMap_def, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    metricTheta_eq_mul_diagonal_mul_transpose (kappaSq κ) q, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.diagonal κ), diagonal_mul_diagonal']
  have hsq : (fun n ↦ κ n * κ n) = kappaSq κ := funext fun n ↦ (sq (κ n)).symm
  rw [hsq, Matrix.mul_assoc]

/-- Over `ℝ`, `(dysonMap κ q)ᴴ * dysonMap κ q = metricTheta (kappaSq κ) q`. -/
theorem dysonMap_conjTranspose_mul_self {M : ℕ} (κ : Fin M → ℝ) (q : Fin (M - 1) → ℝ) :
    (dysonMap κ q)ᴴ * dysonMap κ q = metricTheta (kappaSq κ) q := by
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact dysonMap_transpose_mul_self κ q

/-- Dyson similarity transformation $\mathfrak{h} = \Omega H \Omega^{-1} = \mathrm{diag}(\vec{a})$
diagonalizing `zigZagMatrix a c`. -/
theorem dysonMap_conj_zigZagMatrix {M : ℕ} {K : Type*} [Field K]
    (a : Fin M → K) (c : Fin (M - 1) → K) (κ : Fin M → K)
    (ha : ∀ k : Fin (M - 1), a ⟨k.val, by omega⟩ ≠ a ⟨k.val + 1, by omega⟩)
    (hκ : ∀ n : Fin M, κ n ≠ 0) :
    dysonMap κ (tzzEigenParam a c) * zigZagMatrix a c * (dysonMap κ (tzzEigenParam a c))⁻¹ =
      Matrix.diagonal a := by
  let q := tzzEigenParam a c
  have hW : transZigZagMatrix a c * transZigZagMatrix 1 q =
      transZigZagMatrix 1 q * Matrix.diagonal a := by
    simpa only [q, ← tzzEigenMatrix_def] using transZigZagMatrix_mul_tzzEigenMatrix a c ha
  have hcomm : zigZagMatrix 1 q * zigZagMatrix a c = Matrix.diagonal a * zigZagMatrix 1 q := by
    have htr := congrArg Matrix.transpose hW
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, transZigZagMatrix_transpose,
      transZigZagMatrix_transpose, Matrix.diagonal_transpose] at htr
  rw [dysonMap_inv_eq κ q hκ, dysonMap_eq_diagonal_mul_zigZagMatrix κ q, dysonMapInv_def]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (zigZagMatrix 1 q), hcomm, Matrix.mul_assoc,
    ← Matrix.mul_assoc (zigZagMatrix 1 q), zigZagMatrix_one_mul_neg q, Matrix.one_mul,
    ← Matrix.mul_assoc, diagonal_mul_diagonal', diagonal_mul_diagonal']
  refine congrArg Matrix.diagonal (funext fun n ↦ ?_)
  have hn : κ n ≠ 0 := hκ n
  field_simp

/-- Over `ℝ`, the Dyson-reconstructed partner Hamiltonian
$\mathfrak{h} = \Omega H \Omega^{-1}$ is Hermitian. -/
theorem dysonMap_conj_zigZagMatrix_isHermitian {M : ℕ}
    (a : Fin M → ℝ) (c : Fin (M - 1) → ℝ) (κ : Fin M → ℝ)
    (ha : ∀ k : Fin (M - 1), a ⟨k.val, by omega⟩ ≠ a ⟨k.val + 1, by omega⟩)
    (hκ : ∀ n : Fin M, κ n ≠ 0) :
    (dysonMap κ (tzzEigenParam a c) * zigZagMatrix a c *
      (dysonMap κ (tzzEigenParam a c))⁻¹).IsHermitian := by
  rw [dysonMap_conj_zigZagMatrix a c κ ha hκ]; exact Matrix.isHermitian_diagonal a

/-- Dyson preconditioning reconstruction $H = \Omega^{-1} \mathrm{diag}(\vec{a}) \Omega$. -/
theorem zigZagMatrix_eq_dysonMap_inv_conj {M : ℕ} {K : Type*} [Field K]
    (a : Fin M → K) (c : Fin (M - 1) → K) (κ : Fin M → K)
    (ha : ∀ k : Fin (M - 1), a ⟨k.val, by omega⟩ ≠ a ⟨k.val + 1, by omega⟩)
    (hκ : ∀ n : Fin M, κ n ≠ 0) :
    zigZagMatrix a c =
      (dysonMap κ (tzzEigenParam a c))⁻¹ * Matrix.diagonal a * dysonMap κ (tzzEigenParam a c) := by
  let Ω := dysonMap κ (tzzEigenParam a c)
  have hinv_mul : Ω⁻¹ * Ω = 1 := by
    rw [dysonMap_inv_eq κ (tzzEigenParam a c) hκ]; exact inv_mul_dysonMap κ (tzzEigenParam a c) hκ
  change zigZagMatrix a c = Ω⁻¹ * Matrix.diagonal a * Ω
  rw [← dysonMap_conj_zigZagMatrix a c κ ha hκ]
  change zigZagMatrix a c = Ω⁻¹ * (Ω * zigZagMatrix a c * Ω⁻¹) * Ω
  simp only [Matrix.mul_assoc]
  rw [hinv_mul, Matrix.mul_one, ← Matrix.mul_assoc, hinv_mul, Matrix.one_mul]

/-- Orthogonal gauge invariance of the Dyson factorization when `Uᵀ * U = 1`. -/
theorem dysonMap_orthogonal_gauge {M : ℕ} {R : Type*} [CommSemiring R]
    (κ : Fin M → R) (q : Fin (M - 1) → R)
    (U : Matrix (Fin M) (Fin M) R) (hU : Uᵀ * U = 1) :
    (U * dysonMap κ q)ᵀ * (U * dysonMap κ q) = metricTheta (kappaSq κ) q := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul,
    dysonMap_transpose_mul_self κ q]

/-- Unitary gauge invariance over `ℂ` when `Uᴴ * U = 1`. -/
theorem dysonMap_unitary_gauge {M : ℕ} (κ : Fin M → ℝ) (q : Fin (M - 1) → ℝ)
    (U : Matrix (Fin M) (Fin M) ℂ) (hU : Uᴴ * U = 1) :
    (U * (dysonMap κ q).map Complex.ofReal)ᴴ * (U * (dysonMap κ q).map Complex.ofReal) =
      (metricTheta (kappaSq κ) q).map Complex.ofReal := by
  let ΩC := (dysonMap κ q).map Complex.ofReal
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul,
    matrix_map_ofReal_conjTranspose, ← matrix_map_ofReal_mul, dysonMap_transpose_mul_self κ q]

end DysonMapReconstruction

/-! ### 5. Intended-domain non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Concrete $M = 3$ real intended-domain witness: for $\vec{a} = (1, 2, 3)$, $\vec{c} = (1, 1)$,
and $\vec{w} = (1, 1, 1)$, `zigZagMatrix a c` is non-Hermitian yet quasi-Hermitian with respect
to `metricTheta w (tzzEigenParam a c)`. -/
theorem witness_fin3_nonHermitian_quasiHermitian :
    let a : Fin 3 → ℝ := ![1, 2, 3]
    let c : Fin 2 → ℝ := ![1, 1]
    let w : Fin 3 → ℝ := ![1, 1, 1]
    let H := zigZagMatrix a c
    Function.Injective a ∧ (∀ n : Fin 3, 0 < w n) ∧ ¬ H.IsHermitian ∧
      H.IsQuasiHermitianWith (metricTheta w (tzzEigenParam a c)) ∧ H.IsQuasiHermitian := by
  intro a c w H
  have ha_inj : Function.Injective a := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢
  have hw : ∀ n : Fin 3, 0 < w n := by intro n; fin_cases n <;> simp [w]
  have hnotHerm : ¬ H.IsHermitian := by
    intro hherm
    have h01 := congrFun (congrFun hherm.eq 0) 1
    have h10 : zigZagMatrix a c 1 0 = c 0 := zigZagMatrix_subdiag_of_odd a c (by decide) rfl
    have h01' : zigZagMatrix a c 0 1 = 0 := zigZagMatrix_of_even_row a c (by decide) (by decide)
    change star (zigZagMatrix a c 1 0) = zigZagMatrix a c 0 1 at h01
    rw [star_trivial, h10, h01'] at h01; simp [c] at h01
  have hqh : H.IsQuasiHermitianWith (metricTheta w (tzzEigenParam a c)) :=
    zigZagMatrix_isQuasiHermitianWith a c w (adj_ne_of_injective_fin ha_inj) hw
  exact ⟨ha_inj, hw, hnotHerm, hqh, hqh.isQuasiHermitian⟩

/-- Concrete $M = 4$ complex intended-domain witness: for real $\vec{a} = (1, 2, 3, 4)$,
$\vec{c} = (1, 1, 1)$, and $\vec{w} = (1, 2, 1, 2)$, the complexified zig-zag matrix is
non-Hermitian yet quasi-Hermitian with respect to the complexified pentadiagonal metric. -/
theorem witness_fin4_complex_nonHermitian_quasiHermitian :
    let a : Fin 4 → ℝ := ![1, 2, 3, 4]
    let c : Fin 3 → ℝ := ![1, 1, 1]
    let w : Fin 4 → ℝ := ![1, 2, 1, 2]
    let HC := (zigZagMatrix a c).map Complex.ofReal
    Function.Injective a ∧ (∀ n : Fin 4, 0 < w n) ∧ ¬ HC.IsHermitian ∧
      HC.IsQuasiHermitianWith ((metricTheta w (tzzEigenParam a c)).map Complex.ofReal) ∧
      HC.IsQuasiHermitian := by
  intro a c w HC
  have ha_inj : Function.Injective a := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢
  have hw : ∀ n : Fin 4, 0 < w n := by intro n; fin_cases n <;> simp [w]
  have hnotHerm : ¬ HC.IsHermitian := by
    intro hherm
    have h01 := congrFun (congrFun hherm.eq 0) 1
    have h10 : zigZagMatrix a c 1 0 = c 0 := zigZagMatrix_subdiag_of_odd a c (by decide) rfl
    have h01' : zigZagMatrix a c 0 1 = 0 := zigZagMatrix_of_even_row a c (by decide) (by decide)
    change star (Complex.ofReal (zigZagMatrix a c 1 0)) = Complex.ofReal (zigZagMatrix a c 0 1)
      at h01
    rw [h10, h01'] at h01; simp [c] at h01
  have hqh : HC.IsQuasiHermitianWith ((metricTheta w (tzzEigenParam a c)).map Complex.ofReal) :=
    zigZagMatrix_complex_isQuasiHermitianWith a c w (adj_ne_of_injective_fin ha_inj) hw
  exact ⟨ha_inj, hw, hnotHerm, hqh, hqh.isQuasiHermitian⟩

/-- Concrete infinite-dimensional ($M = \infty$, indexed by `ℕ`) real intended-domain witness: for
$a_n = n + 1$, $c_n = 1$, and $w_n = 1$, `infZigZagMatrix a c` is non-symmetric and intertwines
with `infMetricThetaColFinite w (infTzzEigenParam a c)`. -/
theorem witness_inf_nonHermitian_intertwining :
    let a : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    let c : ℕ → ℝ := fun _ ↦ 1
    let w : ℕ → ℝ := fun _ ↦ 1
    Function.Injective a ∧ (∀ n : ℕ, 0 < w n) ∧
      infZigZagMatrix a c ≠ (infZigZagMatrix a c)ᵀ ∧
      infTransZigZagColFinite a c * infMetricThetaColFinite w (infTzzEigenParam a c) =
        infMetricThetaColFinite w (infTzzEigenParam a c) * infZigZagColFinite a c := by
  intro a c w
  have ha_inj : Function.Injective a := fun m n hmn ↦ Nat.cast_injective (add_right_cancel hmn)
  have ha : ∀ k : ℕ, a k ≠ a (k + 1) := fun k hk ↦ Nat.ne_of_lt (Nat.lt_succ_self k) (ha_inj hk)
  have hw : ∀ n : ℕ, 0 < w n := fun _ ↦ zero_lt_one
  have hnotSymm : infZigZagMatrix a c ≠ (infZigZagMatrix a c)ᵀ := by
    intro hsymm
    have h01 := congrFun (congrFun hsymm 0) 1
    have h10 : infZigZagMatrix a c 1 0 = c 0 := infZigZagMatrix_subdiag_of_odd a c (by decide) rfl
    have h01' : infZigZagMatrix a c 0 1 = 0 :=
      infZigZagMatrix_of_even_row a c (by decide) (by decide)
    rw [Matrix.transpose_apply, h10, h01'] at h01; norm_num [c] at h01
  exact ⟨ha_inj, hw, hnotSymm, infTransZigZagColFinite_mul_infMetricThetaColFinite a c w ha⟩

end NonVacuityWitnesses

end Papers.arxiv_2307_03439
