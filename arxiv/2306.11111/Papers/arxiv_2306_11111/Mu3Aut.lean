module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakhtiyor Yusupov, "Local automorphisms of
   $p$-filiform Leibniz algebras", arXiv:2306.11111, https://arxiv.org/abs/2306.11111. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11111.Mu3
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Automorphism Group of the $(2k+1)$-Filiform Leibniz Algebra $\mu_3$

Matrix characterization, parameter equivalence, and dimension formula for the automorphisms of
the $(m + 2k)$-dimensional naturally graded non-Lie $(2k + 1)$-filiform right Leibniz algebra
$\mu_3$ ($m = n - 2k \ge 5$).

## Main declarations

- `Papers.arxiv_2306_11111.Mu3.AutParam`: canonical product parameter space
  `(a, β, b₁, b₂, c, d₁, d₂)` for automorphisms of `Mu3 K m k`.
- `Papers.arxiv_2306_11111.Mu3.autMatrix`,
  `Papers.arxiv_2306_11111.Mu3.autLinearMap`, `Papers.arxiv_2306_11111.Mu3.autEquiv`:
  block matrix, linear endomorphism, and right Leibniz algebra automorphism induced by
  `(a, β, b₁, b₂, c, d₁, d₂)`.
- `Papers.arxiv_2306_11111.Mu3.exists_autMatrix_of_equiv`,
  `Papers.arxiv_2306_11111.Mu3.exists_equiv_iff_exists_autMatrix`,
  `Papers.arxiv_2306_11111.Mu3.autParamEquiv`: corrected Proposition 3 classification of all
  automorphisms of `Mu3 K m k`.
- `Papers.arxiv_2306_11111.Mu3.finrank_autParam`: Remark 3.4 dimension formula
  `(m + 2 * k) + 2 * k ^ 2 + 2 * k + 1` for `AutParam K m k`.
- `Papers.arxiv_2306_11111.Mu3.prop3_literal_exponent_counterexample`: explicit
  counterexample on `Mu3 ℚ 5 0` showing that the printed exponent `a₁ ^ (j - 3)` in Proposition 3
  disagrees with the true exponent `a₁ ^ (i - 2)` at `(Sum.inl 4, Sum.inl 2)`.

## Source correspondence

- `main.tex` (`arXiv:2306.11111`), Section 3, Proposition 3
  (`\label{prop3}`, lines 392--413) and Remark 3.4 (`\label{remsec 1.4.1}`, lines 419--427).

## Formalization Notes

- In Proposition 3 (line 403 of `main.tex`), the double sum in
  $\varphi_{1,1}$ prints $a_1^{j-3} a_{j-i+2} e_{j,i}$, whereas the true entry is
  $a_1^{i-2} a_{j-i+2} e_{j,i}$ (demonstrated by `prop3_literal_exponent_counterexample` on
  `Mu3 ℚ 5 0`). As in `Mu3.lean`, $\mu_3$ has $m = n - 2k \ge 5$ basis vectors $e_i$ and
  $2k$ basis vectors $f_j$.
-/

public section

universe u

namespace Papers.arxiv_2306_11111

namespace Mu3

open RightLeibnizAlgebra

/-- Parameter space `(a, β, b₁, b₂, c, d₁, d₂)` for automorphisms of `Mu3 K m k`, realized on
canonical Mathlib product, function, and matrix types. -/
abbrev AutParam (K : Type u) (m k : ℕ) : Type u :=
  (Fin m → K) × K × (Fin (2 * k) → K) × (Fin k → K) × (Fin k → K) ×
    Matrix (Fin k) (Fin k) K × Matrix (Fin k) (Fin k) K

section RingTheory

variable {R : Type u} {m k : ℕ} [CommRing R] [Fact (5 ≤ m)]

/-- Block automorphism matrix `autMatrix a β b₁ b₂ c d₁ d₂` on `Fin m ⊕ Fin (2 * k)`
corresponding to Proposition 3 of `arXiv:2306.11111` with the corrected exponent `i - 1`
(1-indexed `i' - 2`) in the lower-triangular part of `φ₁₁`. -/
def autMatrix (a : Fin m → R) (β : R) (b₁ : Fin (2 * k) → R) (b₂ c : Fin k → R)
    (d₁ d₂ : Matrix (Fin k) (Fin k) R) :
    Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R :=
  Matrix.fromBlocks
    (Matrix.of fun j i ↦
      if hi0 : i.1 = 0 then a j
      else if hi1 : i.1 = 1 then
        if j.1 = 0 then 0 else if j.1 = 1 then
          a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ +
            a ⟨1, by have : 5 ≤ m := Fact.out; omega⟩
        else if j.1 < m - 1 then a j else β
      else if hjlt : j.1 < i.1 then 0
      else if hjeq : j.1 = i.1 then
        a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ ^ (i.1 - 1) *
          (a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ +
            a ⟨1, by have : 5 ≤ m := Fact.out; omega⟩)
      else a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ ^ (i.1 - 1) *
        a ⟨j.1 - i.1 + 1, by have : 5 ≤ m := Fact.out; omega⟩)
    (Matrix.of fun j s ↦
      if h : j.1 = m - 1 ∧ s.1 < k then c ⟨s.1, h.2⟩ else 0)
    (Matrix.of fun r i ↦
      if i.1 = 0 then b₁ r
      else if h : i.1 = 1 ∧ k ≤ r.1 then b₂ ⟨r.1 - k, by omega⟩
      else if h : i.1 = 2 ∧ k ≤ r.1 then
        (a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ +
          a ⟨1, by have : 5 ≤ m := Fact.out; omega⟩) * b₁ ⟨r.1 - k, by omega⟩
      else 0)
    (Matrix.of fun r s ↦
      if hr : r.1 < k then
        if hs : s.1 < k then d₁ ⟨r.1, hr⟩ ⟨s.1, hs⟩ else 0
      else if hs : s.1 < k then d₂ ⟨r.1 - k, by omega⟩ ⟨s.1, hs⟩
      else (a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ +
        a ⟨1, by have : 5 ≤ m := Fact.out; omega⟩) *
        d₁ ⟨r.1 - k, by omega⟩ ⟨s.1 - k, by omega⟩)

@[simp] theorem toBlocks₁₁_autMatrix (a : Fin m → R) (β : R) (b₁ : Fin (2 * k) → R)
    (b₂ c : Fin k → R) (d₁ d₂ : Matrix (Fin k) (Fin k) R) :
    (autMatrix a β b₁ b₂ c d₁ d₂).toBlocks₁₁ =
      Matrix.of fun j i ↦
        if hi0 : i.1 = 0 then a j
        else if hi1 : i.1 = 1 then
          if j.1 = 0 then 0 else if j.1 = 1 then
            a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ +
              a ⟨1, by have : 5 ≤ m := Fact.out; omega⟩
          else if j.1 < m - 1 then a j else β
        else if hjlt : j.1 < i.1 then 0
        else if hjeq : j.1 = i.1 then
          a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ ^ (i.1 - 1) *
            (a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ +
              a ⟨1, by have : 5 ≤ m := Fact.out; omega⟩)
        else a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ ^ (i.1 - 1) *
          a ⟨j.1 - i.1 + 1, by have : 5 ≤ m := Fact.out; omega⟩ := by
  exact Matrix.toBlocks_fromBlocks₁₁ _ _ _ _

@[simp] theorem toBlocks₁₂_autMatrix (a : Fin m → R) (β : R) (b₁ : Fin (2 * k) → R)
    (b₂ c : Fin k → R) (d₁ d₂ : Matrix (Fin k) (Fin k) R) :
    (autMatrix a β b₁ b₂ c d₁ d₂).toBlocks₁₂ =
      Matrix.of fun j s ↦
        if h : j.1 = m - 1 ∧ s.1 < k then c ⟨s.1, h.2⟩ else 0 := by
  exact Matrix.toBlocks_fromBlocks₁₂ _ _ _ _

@[simp] theorem toBlocks₂₁_autMatrix (a : Fin m → R) (β : R) (b₁ : Fin (2 * k) → R)
    (b₂ c : Fin k → R) (d₁ d₂ : Matrix (Fin k) (Fin k) R) :
    (autMatrix a β b₁ b₂ c d₁ d₂).toBlocks₂₁ =
      Matrix.of fun r i ↦
        if i.1 = 0 then b₁ r
        else if h : i.1 = 1 ∧ k ≤ r.1 then b₂ ⟨r.1 - k, by omega⟩
        else if h : i.1 = 2 ∧ k ≤ r.1 then
          (a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ +
            a ⟨1, by have : 5 ≤ m := Fact.out; omega⟩) * b₁ ⟨r.1 - k, by omega⟩
        else 0 := by
  exact Matrix.toBlocks_fromBlocks₂₁ _ _ _ _

@[simp] theorem toBlocks₂₂_autMatrix (a : Fin m → R) (β : R) (b₁ : Fin (2 * k) → R)
    (b₂ c : Fin k → R) (d₁ d₂ : Matrix (Fin k) (Fin k) R) :
    (autMatrix a β b₁ b₂ c d₁ d₂).toBlocks₂₂ =
      Matrix.of fun r s ↦
        if hr : r.1 < k then
          if hs : s.1 < k then d₁ ⟨r.1, hr⟩ ⟨s.1, hs⟩ else 0
        else if hs : s.1 < k then d₂ ⟨r.1 - k, by omega⟩ ⟨s.1, hs⟩
        else (a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ +
          a ⟨1, by have : 5 ≤ m := Fact.out; omega⟩) *
          d₁ ⟨r.1 - k, by omega⟩ ⟨s.1 - k, by omega⟩ := by
  exact Matrix.toBlocks_fromBlocks₂₂ _ _ _ _

@[simp] theorem autMatrix_inl_inl (a : Fin m → R) (β : R) (b₁ : Fin (2 * k) → R)
    (b₂ c : Fin k → R) (d₁ d₂ : Matrix (Fin k) (Fin k) R) (j i : Fin m) :
    autMatrix a β b₁ b₂ c d₁ d₂ (Sum.inl j) (Sum.inl i) =
      if hi0 : i.1 = 0 then a j
      else if hi1 : i.1 = 1 then
        if j.1 = 0 then 0 else if j.1 = 1 then
          a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ +
            a ⟨1, by have : 5 ≤ m := Fact.out; omega⟩
        else if j.1 < m - 1 then a j else β
      else if hjlt : j.1 < i.1 then 0
      else if hjeq : j.1 = i.1 then
        a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ ^ (i.1 - 1) *
          (a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ +
            a ⟨1, by have : 5 ≤ m := Fact.out; omega⟩)
      else a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ ^ (i.1 - 1) *
        a ⟨j.1 - i.1 + 1, by have : 5 ≤ m := Fact.out; omega⟩ := by rfl

@[simp] theorem autMatrix_inl_inr (a : Fin m → R) (β : R) (b₁ : Fin (2 * k) → R)
    (b₂ c : Fin k → R) (d₁ d₂ : Matrix (Fin k) (Fin k) R) (j : Fin m) (s : Fin (2 * k)) :
    autMatrix a β b₁ b₂ c d₁ d₂ (Sum.inl j) (Sum.inr s) =
      if h : j.1 = m - 1 ∧ s.1 < k then c ⟨s.1, h.2⟩ else 0 := by rfl

@[simp] theorem autMatrix_inr_inl (a : Fin m → R) (β : R) (b₁ : Fin (2 * k) → R)
    (b₂ c : Fin k → R) (d₁ d₂ : Matrix (Fin k) (Fin k) R) (r : Fin (2 * k)) (i : Fin m) :
    autMatrix a β b₁ b₂ c d₁ d₂ (Sum.inr r) (Sum.inl i) =
      if i.1 = 0 then b₁ r
      else if h : i.1 = 1 ∧ k ≤ r.1 then b₂ ⟨r.1 - k, by omega⟩
      else if h : i.1 = 2 ∧ k ≤ r.1 then
        (a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ +
          a ⟨1, by have : 5 ≤ m := Fact.out; omega⟩) * b₁ ⟨r.1 - k, by omega⟩
      else 0 := by rfl

@[simp] theorem autMatrix_inr_inr (a : Fin m → R) (β : R) (b₁ : Fin (2 * k) → R)
    (b₂ c : Fin k → R) (d₁ d₂ : Matrix (Fin k) (Fin k) R) (r s : Fin (2 * k)) :
    autMatrix a β b₁ b₂ c d₁ d₂ (Sum.inr r) (Sum.inr s) =
      if hr : r.1 < k then
        if hs : s.1 < k then d₁ ⟨r.1, hr⟩ ⟨s.1, hs⟩ else 0
      else if hs : s.1 < k then d₂ ⟨r.1 - k, by omega⟩ ⟨s.1, hs⟩
      else (a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ +
        a ⟨1, by have : 5 ≤ m := Fact.out; omega⟩) *
        d₁ ⟨r.1 - k, by omega⟩ ⟨s.1 - k, by omega⟩ := by rfl

/-- Definitional block decomposition of `autMatrix`. -/
theorem autMatrix_def (a : Fin m → R) (β : R) (b₁ : Fin (2 * k) → R) (b₂ c : Fin k → R)
    (d₁ d₂ : Matrix (Fin k) (Fin k) R) :
    autMatrix a β b₁ b₂ c d₁ d₂ =
      Matrix.fromBlocks (autMatrix a β b₁ b₂ c d₁ d₂).toBlocks₁₁
        (autMatrix a β b₁ b₂ c d₁ d₂).toBlocks₁₂ (autMatrix a β b₁ b₂ c d₁ d₂).toBlocks₂₁
        (autMatrix a β b₁ b₂ c d₁ d₂).toBlocks₂₂ := by
  exact (Matrix.fromBlocks_toBlocks _).symm

/-- Parameter injectivity of `autMatrix`: every component of `(a, β, b₁, b₂, c, d₁, d₂)` is
uniquely determined by the matrix entries. -/
theorem autMatrix_injective {a a' : Fin m → R} {β β' : R} {b₁ b₁' : Fin (2 * k) → R}
    {b₂ b₂' c c' : Fin k → R} {d₁ d₁' d₂ d₂' : Matrix (Fin k) (Fin k) R}
    (h : autMatrix a β b₁ b₂ c d₁ d₂ = autMatrix a' β' b₁' b₂' c' d₁' d₂') :
    a = a' ∧ β = β' ∧ b₁ = b₁' ∧ b₂ = b₂' ∧ c = c' ∧ d₁ = d₁' ∧ d₂ = d₂' := by
  have hm : 5 ≤ m := Fact.out
  refine ⟨funext fun j ↦ ?_, ?_, funext fun r ↦ ?_, funext fun r ↦ ?_, funext fun s ↦ ?_,
    ?_, ?_⟩
  · simpa using congrFun (congrFun h (Sum.inl j)) (Sum.inl ⟨0, by omega⟩)
  · have h1 := congrFun (congrFun h (Sum.inl ⟨m - 1, by omega⟩)) (Sum.inl ⟨1, by omega⟩)
    simpa [show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega, show ¬ (m - 1 < m - 1) by omega]
      using h1
  · simpa using congrFun (congrFun h (Sum.inr r)) (Sum.inl ⟨0, by omega⟩)
  · have h1 := congrFun (congrFun h (Sum.inr ⟨k + r.1, by omega⟩)) (Sum.inl ⟨1, by omega⟩)
    simpa [show (1 : ℕ) = 1 ∧ k ≤ k + r.1 from ⟨rfl, by omega⟩] using h1
  · have hs := congrFun (congrFun h (Sum.inl ⟨m - 1, by omega⟩)) (Sum.inr ⟨s.1, by omega⟩)
    simpa [show m - 1 = m - 1 ∧ s.1 < k from ⟨rfl, s.2⟩] using hs
  · ext r s
    simpa [r.2, s.2] using
      congrFun (congrFun h (Sum.inr ⟨r.1, by omega⟩)) (Sum.inr ⟨s.1, by omega⟩)
  · ext r s
    have hrs := congrFun (congrFun h (Sum.inr ⟨k + r.1, by omega⟩)) (Sum.inr ⟨s.1, by omega⟩)
    simpa [show ¬ k + r.1 < k by omega, s.2] using hrs

/-- The `R`-linear endomorphism of `Mu3 R m k` associated to `(a, β, b₁, b₂, c, d₁, d₂)`. -/
def autLinearMap (a : Fin m → R) (β : R) (b₁ : Fin (2 * k) → R) (b₂ c : Fin k → R)
    (d₁ d₂ : Matrix (Fin k) (Fin k) R) : Mu3 R m k →ₗ[R] Mu3 R m k where
  toFun x :=
    { e := fun j ↦
        ∑ i : Fin m, autMatrix a β b₁ b₂ c d₁ d₂ (Sum.inl j) (Sum.inl i) * x.e i +
          ∑ s : Fin (2 * k), autMatrix a β b₁ b₂ c d₁ d₂ (Sum.inl j) (Sum.inr s) * x.f s
      f := fun r ↦
        ∑ i : Fin m, autMatrix a β b₁ b₂ c d₁ d₂ (Sum.inr r) (Sum.inl i) * x.e i +
          ∑ s : Fin (2 * k), autMatrix a β b₁ b₂ c d₁ d₂ (Sum.inr r) (Sum.inr s) * x.f s }
  map_add' x y := by
    ext j <;> simp [mul_add, Finset.sum_add_distrib] <;> ring
  map_smul' c₀ x := by
    ext j <;>
      simp only [smul_e, smul_f, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add,
        Finset.mul_sum] <;>
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem autLinearMap_e (a : Fin m → R) (β : R) (b₁ : Fin (2 * k) → R)
    (b₂ c : Fin k → R) (d₁ d₂ : Matrix (Fin k) (Fin k) R) (x : Mu3 R m k) (j : Fin m) :
    (autLinearMap a β b₁ b₂ c d₁ d₂ x).e j =
      ∑ i : Fin m, autMatrix a β b₁ b₂ c d₁ d₂ (Sum.inl j) (Sum.inl i) * x.e i +
        ∑ s : Fin (2 * k), autMatrix a β b₁ b₂ c d₁ d₂ (Sum.inl j) (Sum.inr s) * x.f s := by
  rfl

@[simp] theorem autLinearMap_f (a : Fin m → R) (β : R) (b₁ : Fin (2 * k) → R)
    (b₂ c : Fin k → R) (d₁ d₂ : Matrix (Fin k) (Fin k) R) (x : Mu3 R m k)
    (r : Fin (2 * k)) :
    (autLinearMap a β b₁ b₂ c d₁ d₂ x).f r =
      ∑ i : Fin m, autMatrix a β b₁ b₂ c d₁ d₂ (Sum.inr r) (Sum.inl i) * x.e i +
        ∑ s : Fin (2 * k), autMatrix a β b₁ b₂ c d₁ d₂ (Sum.inr r) (Sum.inr s) * x.f s := by
  rfl

@[simp] theorem autLinearMap_eVec (a : Fin m → R) (β : R) (b₁ : Fin (2 * k) → R)
    (b₂ c : Fin k → R) (d₁ d₂ : Matrix (Fin k) (Fin k) R) (i : Fin m) :
    autLinearMap a β b₁ b₂ c d₁ d₂ (eVec i) =
      { e := fun j ↦ autMatrix a β b₁ b₂ c d₁ d₂ (Sum.inl j) (Sum.inl i)
        f := fun r ↦ autMatrix a β b₁ b₂ c d₁ d₂ (Sum.inr r) (Sum.inl i) } := by
  ext j <;> simp [Pi.single_apply]

@[simp] theorem autLinearMap_fVec (a : Fin m → R) (β : R) (b₁ : Fin (2 * k) → R)
    (b₂ c : Fin k → R) (d₁ d₂ : Matrix (Fin k) (Fin k) R) (s : Fin (2 * k)) :
    autLinearMap a β b₁ b₂ c d₁ d₂ (fVec s) =
      { e := fun j ↦ autMatrix a β b₁ b₂ c d₁ d₂ (Sum.inl j) (Sum.inr s)
        f := fun r ↦ autMatrix a β b₁ b₂ c d₁ d₂ (Sum.inr r) (Sum.inr s) } := by
  ext j <;> simp [Pi.single_apply]

@[simp] theorem toMatrix_autLinearMap (a : Fin m → R) (β : R) (b₁ : Fin (2 * k) → R)
    (b₂ c : Fin k → R) (d₁ d₂ : Matrix (Fin k) (Fin k) R) :
    LinearMap.toMatrix (basis (R := R) (m := m) (k := k))
        (basis (R := R) (m := m) (k := k)) (autLinearMap a β b₁ b₂ c d₁ d₂) =
      autMatrix a β b₁ b₂ c d₁ d₂ := by
  ext r c₀; cases r <;> cases c₀ <;> simp [LinearMap.toMatrix_apply]

private theorem autMatrix_inl_inl_eq_zero_of_lt (a : Fin m → R) (β : R) (b₁ : Fin (2 * k) → R)
    (b₂ c : Fin k → R) (d₁ d₂ : Matrix (Fin k) (Fin k) R) {j i : Fin m} (hji : j.1 < i.1) :
    autMatrix a β b₁ b₂ c d₁ d₂ (Sum.inl j) (Sum.inl i) = 0 := by
  simp only [autMatrix_inl_inl]
  by_cases hi0 : i.1 = 0
  · omega
  · by_cases hi1 : i.1 = 1
    · simp [hi1, show j.1 = 0 by omega]
    · simp [hi0, hi1, hji]

private theorem autMatrix_inr_inl_eq_zero_of_lt (a : Fin m → R) (β : R) (b₁ : Fin (2 * k) → R)
    (b₂ c : Fin k → R) (d₁ d₂ : Matrix (Fin k) (Fin k) R) {r : Fin (2 * k)} (hr : r.1 < k)
    {i : Fin m} (hi : 1 ≤ i.1) :
    autMatrix a β b₁ b₂ c d₁ d₂ (Sum.inr r) (Sum.inl i) = 0 := by
  simp [autMatrix_inr_inl, show i.1 ≠ 0 by omega, show ¬ (i.1 = 1 ∧ k ≤ r.1) by omega,
    show ¬ (i.1 = 2 ∧ k ≤ r.1) by omega]

private theorem lie_eq_zero_of_right {x y : Mu3 R m k}
    (hy0 : y.e ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ = 0)
    (hyf : ∀ r : Fin (2 * k), r.1 < k → y.f r = 0) :
    ⁅x, y⁆ = 0 := by
  ext t
  · simp [bracket_e, hy0]
  · simp only [bracket_f, zero_f, Pi.zero_apply]
    split_ifs with hrk
    · rw [hyf ⟨t.1 - k, by omega⟩ (by simp; omega), mul_zero]
    · rfl

private theorem lie_eq_zero_of_left {x y : Mu3 R m k}
    (hx : ∀ t : Fin m, t.1 < m - 1 → x.e t = 0) :
    ⁅x, y⁆ = 0 := by
  have hm : 5 ≤ m := Fact.out
  ext t
  · simp only [bracket_e, zero_e, Pi.zero_apply]
    split_ifs <;>
      simp [hx ⟨t.1 - 1, by have := t.2; omega⟩ (by have := t.2; dsimp; omega),
        hx ⟨0, by omega⟩ (by dsimp; omega)]
  · simp only [bracket_f, zero_f, Pi.zero_apply]
    split_ifs <;>
      simp [hx ⟨0, by omega⟩ (by dsimp; omega), hx ⟨1, by omega⟩ (by dsimp; omega)]

private theorem autLinearMap_eOne_lie_eq_eZero (a : Fin m → R) (β : R) (b₁ : Fin (2 * k) → R)
    (b₂ c : Fin k → R) (d₁ d₂ : Matrix (Fin k) (Fin k) R) (y : Mu3 R m k) :
    let hm : 5 ≤ m := Fact.out
    ⁅autLinearMap a β b₁ b₂ c d₁ d₂ (eVec ⟨1, by omega⟩), y⁆ =
      ⁅autLinearMap a β b₁ b₂ c d₁ d₂ (eVec ⟨0, by omega⟩), y⁆ := by
  have hm : 5 ≤ m := Fact.out
  ext t
  · simp only [autLinearMap_eVec, bracket_e, autMatrix_inl_inl]
    by_cases ht2 : 2 ≤ t.1
    · by_cases hteq : t.1 = 2
      · simp [hteq]; ring
      · simp [ht2, hteq, show t.1 - 1 ≠ 0 by omega, show t.1 - 1 ≠ 1 by omega,
          show t.1 - 1 < m - 1 by omega]
    · simp [ht2]
  · simp only [autLinearMap_eVec, bracket_f, autMatrix_inl_inl]
    split_ifs <;> simp

private theorem autLinearMap_eVec_map_lie_eVec (a : Fin m → R) (β : R) (b₁ : Fin (2 * k) → R)
    (b₂ c : Fin k → R) (d₁ d₂ : Matrix (Fin k) (Fin k) R) (i j : Fin m) :
    autLinearMap a β b₁ b₂ c d₁ d₂ ⁅eVec (R := R) (m := m) (k := k) i, eVec j⁆ =
      ⁅autLinearMap a β b₁ b₂ c d₁ d₂ (eVec i), autLinearMap a β b₁ b₂ c d₁ d₂ (eVec j)⁆ := by
  have hm : 5 ≤ m := Fact.out
  by_cases hj0 : j.1 = 0
  · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]
    have h00 : autLinearMap a β b₁ b₂ c d₁ d₂
        ⁅eVec (R := R) (m := m) (k := k) ⟨0, by omega⟩, eVec ⟨0, by omega⟩⁆ =
        ⁅autLinearMap a β b₁ b₂ c d₁ d₂ (eVec ⟨0, by omega⟩),
          autLinearMap a β b₁ b₂ c d₁ d₂ (eVec ⟨0, by omega⟩)⁆ := by
      rw [bracket_eZero_eZero]
      ext t
      · simp only [autLinearMap_eVec, bracket_e, autMatrix_inl_inl]
        by_cases ht2 : t.1 < 2
        · rcases (by omega : t.1 = 0 ∨ t.1 = 1) with h | h <;> simp [h]
        · by_cases hteq : t.1 = 2
          · simp [hteq]; ring
          · simp [ht2, hteq, show 2 ≤ t.1 by omega, show t.1 - 2 + 1 = t.1 - 1 by omega]; ring
      · simp only [autLinearMap_eVec, bracket_f, autMatrix_inr_inl, autMatrix_inl_inl]
        by_cases hrk : k ≤ t.1
        · simp [hrk]
        · simp [hrk]
    by_cases hi0 : i.1 = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; exact h00
    · by_cases hi1 : i.1 = 1
      · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1,
          bracket_eVec_eZero (R := R) (i := 1) le_rfl (by omega),
          autLinearMap_eOne_lie_eq_eZero, ← h00, bracket_eZero_eZero]
      · by_cases him : i.1 + 1 < m
        · rw [show i = ⟨i.1, i.2⟩ from rfl,
            bracket_eVec_eZero (R := R) (i := i.1) (by omega) him]
          ext t
          · by_cases hlt : t.1 < i.1 + 1
            · simp only [autLinearMap_eVec]
              rw [autMatrix_inl_inl_eq_zero_of_lt a β b₁ b₂ c d₁ d₂ (by dsimp; exact hlt)]
              simp only [bracket_e]
              split_ifs
              · rw [autMatrix_inl_inl_eq_zero_of_lt a β b₁ b₂ c d₁ d₂
                    (by have := t.2; simp; omega),
                  autMatrix_inl_inl_eq_zero_of_lt a β b₁ b₂ c d₁ d₂ (by simp; omega),
                  add_zero, zero_mul]
              · rw [autMatrix_inl_inl_eq_zero_of_lt a β b₁ b₂ c d₁ d₂
                    (by have := t.2; simp; omega),
                  add_zero, zero_mul]
              · rfl
            · simp only [autLinearMap_eVec, bracket_e, autMatrix_inl_inl, dite_true]
              rw [dite_eq_left (show 2 ≤ t.1 by omega), ite_eq_right (show t.1 ≠ 2 by omega),
                dite_eq_right (show ¬ i.1 + 1 = 0 by omega),
                dite_eq_right (show ¬ i.1 + 1 = 1 by omega), dite_eq_right hlt,
                dite_eq_right (show ¬ i.1 = 0 by omega),
                dite_eq_right (show ¬ i.1 = 1 by omega),
                dite_eq_right (show ¬ t.1 - 1 < i.1 by omega)]
              by_cases heq : t.1 = i.1 + 1
              · rw [dite_eq_left heq, dite_eq_left (show t.1 - 1 = i.1 by omega)]
                simp only [add_zero, show i.1 + 1 - 1 = (i.1 - 1) + 1 by omega, pow_succ]; ring
              · rw [dite_eq_right heq, dite_eq_right (show t.1 - 1 ≠ i.1 by omega)]
                simp only [add_zero, show i.1 + 1 - 1 = (i.1 - 1) + 1 by omega,
                  show t.1 - 1 - i.1 + 1 = t.1 - (i.1 + 1) + 1 by omega, pow_succ]; ring
          · simp only [autLinearMap_eVec, bracket_f, autMatrix_inr_inl]
            rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega)]
            split_ifs
            · rw [autMatrix_inl_inl_eq_zero_of_lt a β b₁ b₂ c d₁ d₂ (by simp; omega),
                autMatrix_inl_inl_eq_zero_of_lt a β b₁ b₂ c d₁ d₂ (by simp; omega),
                add_zero, zero_mul]
            · rfl
        · have hbr0 : ⁅eVec (R := R) (m := m) (k := k) i,
              (eVec ⟨0, by omega⟩ : Mu3 R m k)⁆ = 0 := by
            ext t
            · simp only [bracket_e, eVec_e, Pi.single_apply, Fin.ext_iff, zero_e, Pi.zero_apply]
              split_ifs <;> simp_all; omega
            · simp [bracket_f]
          rw [hbr0, map_zero]; symm
          exact lie_eq_zero_of_left fun t ht ↦ by
            simp only [autLinearMap_eVec]
            exact autMatrix_inl_inl_eq_zero_of_lt a β b₁ b₂ c d₁ d₂ (by have := i.2; omega)
  · have hbr0 : ⁅eVec (R := R) (m := m) (k := k) i, (eVec j : Mu3 R m k)⁆ = 0 := by
      ext t <;> simp [bracket_e, bracket_f, eVec_e, Fin.ext_iff, Ne.symm hj0]
    rw [hbr0, map_zero]; symm
    refine lie_eq_zero_of_right ?_ fun r hr ↦ ?_
    · simp only [autLinearMap_eVec]
      exact autMatrix_inl_inl_eq_zero_of_lt a β b₁ b₂ c d₁ d₂ (by simp; omega)
    · simp only [autLinearMap_eVec]
      exact autMatrix_inr_inl_eq_zero_of_lt a β b₁ b₂ c d₁ d₂ hr (by omega)

private theorem autLinearMap_eVec_map_lie_fVec (a : Fin m → R) (β : R) (b₁ : Fin (2 * k) → R)
    (b₂ c : Fin k → R) (d₁ d₂ : Matrix (Fin k) (Fin k) R) (i : Fin m) (s : Fin (2 * k)) :
    autLinearMap a β b₁ b₂ c d₁ d₂ ⁅eVec (R := R) (m := m) (k := k) i, fVec s⁆ =
      ⁅autLinearMap a β b₁ b₂ c d₁ d₂ (eVec i), autLinearMap a β b₁ b₂ c d₁ d₂ (fVec s)⁆ := by
  have hm : 5 ≤ m := Fact.out
  by_cases hi01 : i.1 = 0 ∨ i.1 = 1
  · by_cases hsk : s.1 < k
    · have h0s : autLinearMap a β b₁ b₂ c d₁ d₂
          ⁅eVec (R := R) (m := m) (k := k) ⟨0, by omega⟩, fVec s⁆ =
          ⁅autLinearMap a β b₁ b₂ c d₁ d₂ (eVec ⟨0, by omega⟩),
            autLinearMap a β b₁ b₂ c d₁ d₂ (fVec s)⁆ := by
        rw [show s = ⟨s.1, s.2⟩ from rfl, bracket_eZero_fVec (R := R) hsk]
        ext t
        · simp [bracket_e, show (0 : ℕ) ≠ m - 1 by omega]
        · by_cases htk : t.1 < k
          · simp [bracket_f, htk, show ¬ k ≤ t.1 by omega]
          · simp [bracket_f, htk, show k ≤ t.1 by omega,
              show t.1 - k < k by have := t.2; omega, hsk]
      rcases hi01 with hi0 | hi1
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; exact h0s
      · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1,
          show s = ⟨s.1, s.2⟩ from rfl, bracket_eOne_fVec (R := R) hsk,
          autLinearMap_eOne_lie_eq_eZero, ← h0s, bracket_eZero_fVec (R := R) hsk]
    · have hbr : ⁅eVec (R := R) (m := m) (k := k) i, (fVec s : Mu3 R m k)⁆ = 0 := by
        ext t
        · simp [bracket_e]
        · simp only [bracket_f, fVec_f, Pi.single_apply, Fin.ext_iff, zero_f, Pi.zero_apply]
          split_ifs <;> simp_all; omega
      rw [hbr, map_zero]; symm
      refine lie_eq_zero_of_right ?_ fun r hr ↦ ?_
      · simp [dite_eq_right (show ¬ ((0 : ℕ) = m - 1 ∧ s.1 < k) by omega)]
      · simp [dite_eq_left hr, dite_eq_right hsk]
  · have hbr : ⁅eVec (R := R) (m := m) (k := k) i, (fVec s : Mu3 R m k)⁆ = 0 := by
      ext t
      · simp [bracket_e]
      · simp [bracket_f, Pi.single_apply, Fin.ext_iff, show (0 : ℕ) ≠ i.1 by omega,
          show (1 : ℕ) ≠ i.1 by omega]
    rw [hbr, map_zero]; symm
    ext t
    · simp [bracket_e, dite_eq_right (show ¬ ((0 : ℕ) = m - 1 ∧ s.1 < k) by omega)]
    · simp only [autLinearMap_eVec, autLinearMap_fVec, bracket_f, zero_f, Pi.zero_apply]
      split_ifs
      · rw [autMatrix_inl_inl_eq_zero_of_lt a β b₁ b₂ c d₁ d₂ (by simp; omega),
          autMatrix_inl_inl_eq_zero_of_lt a β b₁ b₂ c d₁ d₂ (by simp; omega), add_zero, zero_mul]
      · rfl

/-- For every parameter tuple `(a, β, b₁, b₂, c, d₁, d₂)` over any commutative ring `R`,
`autLinearMap a β b₁ b₂ c d₁ d₂` preserves the right Leibniz bracket on `Mu3 R m k`. -/
theorem autLinearMap_map_lie (a : Fin m → R) (β : R) (b₁ : Fin (2 * k) → R)
    (b₂ c : Fin k → R) (d₁ d₂ : Matrix (Fin k) (Fin k) R) (x y : Mu3 R m k) :
    autLinearMap a β b₁ b₂ c d₁ d₂ ⁅x, y⁆ =
      ⁅autLinearMap a β b₁ b₂ c d₁ d₂ x, autLinearMap a β b₁ b₂ c d₁ d₂ y⁆ := by
  have hm : 5 ≤ m := Fact.out
  let Φ := autLinearMap a β b₁ b₂ c d₁ d₂
  let B := basis (R := R) (m := m) (k := k)
  have hbasis : ∀ u : Fin m ⊕ Fin (2 * k), ∀ v : Mu3 R m k, Φ ⁅B u, v⁆ = ⁅Φ (B u), Φ v⁆ :=
    fun u v ↦ by
      let L₁ : Mu3 R m k →ₗ[R] Mu3 R m k :=
        { toFun := fun z ↦ Φ ⁅B u, z⁆
          map_add' := fun z₁ z₂ ↦ by rw [RightLeibnizRing.lie_add, map_add]
          map_smul' := fun r z ↦ by
            rw [RightLeibnizAlgebra.lie_smul, map_smul, RingHom.id_apply] }
      let L₂ : Mu3 R m k →ₗ[R] Mu3 R m k :=
        { toFun := fun z ↦ ⁅Φ (B u), Φ z⁆
          map_add' := fun z₁ z₂ ↦ by rw [map_add, RightLeibnizRing.lie_add]
          map_smul' := fun r z ↦ by
            rw [map_smul, RightLeibnizAlgebra.lie_smul, RingHom.id_apply] }
      exact LinearMap.congr_fun (B.ext (f₁ := L₁) (f₂ := L₂) fun w ↦ by
        change Φ ⁅B u, B w⁆ = ⁅Φ (B u), Φ (B w)⁆
        cases u with
        | inl i => cases w with
          | inl j =>
            simp only [B, basis_inl]; exact autLinearMap_eVec_map_lie_eVec a β b₁ b₂ c d₁ d₂ i j
          | inr s =>
            simp only [B, basis_inl, basis_inr]
            exact autLinearMap_eVec_map_lie_fVec a β b₁ b₂ c d₁ d₂ i s
        | inr r =>
          simp only [B, basis_inr]
          have hbr : ⁅fVec (R := R) (m := m) (k := k) r, B w⁆ = 0 := by ext t <;> simp
          rw [hbr, map_zero]; symm
          exact lie_eq_zero_of_left fun t ht ↦ by
            simp only [Φ, autLinearMap_fVec, autMatrix_inl_inr]
            exact dite_eq_right fun h ↦ absurd h.1 (by omega)) v
  let M₁ : Mu3 R m k →ₗ[R] Mu3 R m k :=
    { toFun := fun u ↦ Φ ⁅u, y⁆
      map_add' := fun u₁ u₂ ↦ by rw [RightLeibnizRing.add_lie, map_add]
      map_smul' := fun r u ↦ by rw [RightLeibnizAlgebra.smul_lie, map_smul, RingHom.id_apply] }
  let M₂ : Mu3 R m k →ₗ[R] Mu3 R m k :=
    { toFun := fun u ↦ ⁅Φ u, Φ y⁆
      map_add' := fun u₁ u₂ ↦ by rw [map_add, RightLeibnizRing.add_lie]
      map_smul' := fun r u ↦ by rw [map_smul, RightLeibnizAlgebra.smul_lie, RingHom.id_apply] }
  exact LinearMap.congr_fun (B.ext (f₁ := M₁) (f₂ := M₂) fun u ↦ hbasis u y) x

end RingTheory

section FieldTheory

variable {K : Type u} {m k : ℕ} [Field K] [Fact (5 ≤ m)]

private theorem sum_fin_two_mul {α : Type*} [AddCommMonoid α] (k : ℕ) (g : Fin (2 * k) → α) :
    ∑ s : Fin (2 * k), g s =
      ∑ s : Fin k, g ⟨s.1, by omega⟩ + ∑ s : Fin k, g ⟨k + s.1, by omega⟩ := by
  rw [← Equiv.sum_comp (finCongr (by omega : k + k = 2 * k)) g, Fin.sum_univ_add]
  rfl

/-- Over any field `K`, `autLinearMap a β b₁ b₂ c d₁ d₂` is bijective whenever `a 0 ≠ 0`,
`a 0 + a 1 ≠ 0`, and `IsUnit d₁`. -/
theorem autLinearMap_bijective {a : Fin m → K} {β : K} {b₁ : Fin (2 * k) → K}
    {b₂ c : Fin k → K} {d₁ d₂ : Matrix (Fin k) (Fin k) K}
    (ha0 : a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ ≠ 0)
    (ha01 : a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ +
      a ⟨1, by have : 5 ≤ m := Fact.out; omega⟩ ≠ 0)
    (hd₁ : IsUnit d₁) :
    Function.Bijective (autLinearMap a β b₁ b₂ c d₁ d₂) := by
  have hm : 5 ≤ m := Fact.out
  suffices hinj : Function.Injective (autLinearMap a β b₁ b₂ c d₁ d₂) from
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  have he_lt : ∀ j : ℕ, j < m - 1 → ∀ (hj : j < m), x.e ⟨j, hj⟩ = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hjm hj
      have hj_eq := congrFun (congrArg Mu3.e hx) ⟨j, hj⟩
      have hs1 : ∑ i : Fin m, autMatrix a β b₁ b₂ c d₁ d₂ (Sum.inl ⟨j, hj⟩) (Sum.inl i) *
          x.e i = autMatrix a β b₁ b₂ c d₁ d₂ (Sum.inl ⟨j, hj⟩) (Sum.inl ⟨j, hj⟩) *
          x.e ⟨j, hj⟩ := by
        refine Finset.sum_eq_single (⟨j, hj⟩ : Fin m) (fun i _ hi ↦ ?_) (by simp)
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
        · rw [show x.e i = 0 by simpa using ih i.1 hlt (by omega) i.2, mul_zero]
        · rw [autMatrix_inl_inl_eq_zero_of_lt a β b₁ b₂ c d₁ d₂ hgt, zero_mul]
      have hs2 : ∑ s : Fin (2 * k),
          autMatrix a β b₁ b₂ c d₁ d₂ (Sum.inl ⟨j, hj⟩) (Sum.inr s) * x.f s = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by
          simp [dite_eq_right (show ¬ (j = m - 1 ∧ s.1 < k) by omega)]
      rw [autLinearMap_e, hs1, hs2, add_zero, zero_e, Pi.zero_apply] at hj_eq
      refine (mul_eq_zero.mp hj_eq).resolve_left ?_
      simp only [autMatrix_inl_inl]
      by_cases hj0 : j = 0
      · simpa [hj0] using ha0
      · by_cases hj1 : j = 1
        · simpa [hj1] using ha01
        · simp only [hj0, hj1, dite_false, lt_irrefl, dite_true]
          exact mul_ne_zero (pow_ne_zero _ ha0) ha01
  obtain ⟨d₁_inv, hd₁_inv⟩ := hd₁.exists_left_inv
  have hinv : ∀ w : Fin k → K, Matrix.mulVec d₁ w = 0 → w = 0 := fun w h ↦ by
    simpa [Matrix.mulVec_mulVec, hd₁_inv] using congrArg (Matrix.mulVec d₁_inv) h
  have hf_low : ∀ r : Fin k, x.f ⟨r.1, by omega⟩ = 0 := fun r ↦ congrFun (hinv _ <| by
    ext i
    have hi := congrFun (congrArg Mu3.f hx) ⟨i.1, by omega⟩
    have hs1 : ∑ t : Fin m, autMatrix a β b₁ b₂ c d₁ d₂
        (Sum.inr ⟨i.1, by omega⟩) (Sum.inl t) * x.e t = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by
        by_cases ht0 : t.1 = 0
        · rw [show t = ⟨0, by omega⟩ from Fin.ext ht0, he_lt 0 (by omega) (by omega), mul_zero]
        · rw [autMatrix_inr_inl_eq_zero_of_lt a β b₁ b₂ c d₁ d₂ i.2 (by omega), zero_mul]
    have hzero : (∑ s : Fin k, autMatrix a β b₁ b₂ c d₁ d₂
        (Sum.inr ⟨i.1, by omega⟩) (Sum.inr ⟨k + s.1, by omega⟩) *
        x.f ⟨k + s.1, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by simp [i.2, show ¬ k + s.1 < k by omega]
    rw [autLinearMap_f, hs1, zero_add, sum_fin_two_mul, hzero, add_zero, zero_f,
      Pi.zero_apply] at hi
    change Matrix.mulVec d₁ (fun s ↦ x.f ⟨s.1, by omega⟩) i = 0
    rw [Matrix.mulVec, dotProduct]
    exact (Finset.sum_congr rfl fun s _ ↦ by simp [i.2, s.2]).trans hi) r
  have he_last : x.e ⟨m - 1, by omega⟩ = 0 := by
    have hm1 := congrFun (congrArg Mu3.e hx) ⟨m - 1, by omega⟩
    have hs1 : ∑ i : Fin m, autMatrix a β b₁ b₂ c d₁ d₂
        (Sum.inl ⟨m - 1, by omega⟩) (Sum.inl i) * x.e i =
        a ⟨0, by omega⟩ ^ (m - 1 - 1) * (a ⟨0, by omega⟩ + a ⟨1, by omega⟩) *
          x.e ⟨m - 1, by omega⟩ := by
      refine (Finset.sum_eq_single (⟨m - 1, by omega⟩ : Fin m) (fun i _ hi ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
      · have him : i.1 < m - 1 := by
          have := i.2; have hne : i.1 ≠ m - 1 := fun h ↦ hi (Fin.ext h); omega
        rw [show x.e i = 0 by simpa using he_lt i.1 him i.2, mul_zero]
      · simp [show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega]
    have hs2 : ∑ s : Fin (2 * k), autMatrix a β b₁ b₂ c d₁ d₂
        (Sum.inl ⟨m - 1, by omega⟩) (Sum.inr s) * x.f s = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by
        by_cases hsk : s.1 < k
        · rw [show x.f s = 0 by simpa using hf_low ⟨s.1, hsk⟩, mul_zero]
        · simp [hsk]
    rw [autLinearMap_e, hs1, hs2, add_zero, zero_e, Pi.zero_apply] at hm1
    exact (mul_eq_zero.mp hm1).resolve_left (mul_ne_zero (pow_ne_zero _ ha0) ha01)
  have he_all : ∀ i : Fin m, x.e i = 0 := fun i ↦ by
    by_cases him : i.1 < m - 1
    · simpa using he_lt i.1 him i.2
    · rw [show i = ⟨m - 1, by omega⟩ from Fin.ext (show i.1 = m - 1 by have := i.2; omega)]
      exact he_last
  have hf_high : ∀ r : Fin k, x.f ⟨k + r.1, by omega⟩ = 0 := fun r ↦ congrFun (hinv _ <| by
    ext i
    have hi := congrFun (congrArg Mu3.f hx) ⟨k + i.1, by omega⟩
    have hs1 : ∑ t : Fin m, autMatrix a β b₁ b₂ c d₁ d₂
        (Sum.inr ⟨k + i.1, by omega⟩) (Sum.inl t) * x.e t = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by rw [he_all t, mul_zero]
    have hs2 : ∑ s : Fin (2 * k), autMatrix a β b₁ b₂ c d₁ d₂
        (Sum.inr ⟨k + i.1, by omega⟩) (Sum.inr s) * x.f s =
        (a ⟨0, by omega⟩ + a ⟨1, by omega⟩) *
          Matrix.mulVec d₁ (fun s ↦ x.f ⟨k + s.1, by omega⟩) i := by
      rw [sum_fin_two_mul, Finset.sum_eq_zero (fun s _ ↦ by rw [hf_low s, mul_zero]),
        zero_add, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [autMatrix_inr_inr]
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      simp [mul_assoc]
    rw [autLinearMap_f, hs1, zero_add, hs2, zero_f, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left ha01) r
  ext t
  · exact he_all t
  · by_cases htk : t.1 < k
    · simpa using hf_low ⟨t.1, htk⟩
    · simpa [show k + (t.1 - k) = t.1 by omega] using hf_high ⟨t.1 - k, by omega⟩

/-- Right Leibniz algebra automorphism of `Mu3 K m k` determined by `(a, β, b₁, b₂, c, d₁, d₂)`
under `a 0 ≠ 0`, `a 0 + a 1 ≠ 0`, and `IsUnit d₁`. -/
noncomputable def autEquiv (a : Fin m → K) (β : K) (b₁ : Fin (2 * k) → K) (b₂ c : Fin k → K)
    (d₁ d₂ : Matrix (Fin k) (Fin k) K)
    (ha0 : a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ ≠ 0)
    (ha01 : a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ +
      a ⟨1, by have : 5 ≤ m := Fact.out; omega⟩ ≠ 0)
    (hd₁ : IsUnit d₁) :
    RightLeibnizEquiv K (Mu3 K m k) (Mu3 K m k) :=
  RightLeibnizEquiv.ofBijective
    ⟨autLinearMap a β b₁ b₂ c d₁ d₂, autLinearMap_map_lie a β b₁ b₂ c d₁ d₂⟩
    (autLinearMap_bijective ha0 ha01 hd₁)

@[simp] theorem autEquiv_apply (a : Fin m → K) (β : K) (b₁ : Fin (2 * k) → K) (b₂ c : Fin k → K)
    (d₁ d₂ : Matrix (Fin k) (Fin k) K)
    (ha0 : a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ ≠ 0)
    (ha01 : a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ +
      a ⟨1, by have : 5 ≤ m := Fact.out; omega⟩ ≠ 0)
    (hd₁ : IsUnit d₁) (x : Mu3 K m k) :
    autEquiv a β b₁ b₂ c d₁ d₂ ha0 ha01 hd₁ x = autLinearMap a β b₁ b₂ c d₁ d₂ x := by
  rfl

@[simp] theorem toLinearMap_autEquiv (a : Fin m → K) (β : K) (b₁ : Fin (2 * k) → K)
    (b₂ c : Fin k → K) (d₁ d₂ : Matrix (Fin k) (Fin k) K)
    (ha0 : a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ ≠ 0)
    (ha01 : a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ +
      a ⟨1, by have : 5 ≤ m := Fact.out; omega⟩ ≠ 0)
    (hd₁ : IsUnit d₁) :
    (autEquiv a β b₁ b₂ c d₁ d₂ ha0 ha01 hd₁ : Mu3 K m k ≃ₗ[K] Mu3 K m k).toLinearMap =
      autLinearMap a β b₁ b₂ c d₁ d₂ := by
  rfl

private def extractParam (φ : RightLeibnizEquiv K (Mu3 K m k) (Mu3 K m k)) :
    AutParam K m k :=
  have hm : 5 ≤ m := Fact.out
  (fun j ↦ (φ (eVec ⟨0, by omega⟩)).e j,
   (φ (eVec ⟨1, by omega⟩)).e ⟨m - 1, by omega⟩,
   fun r ↦ (φ (eVec ⟨0, by omega⟩)).f r,
   fun r ↦ (φ (eVec ⟨1, by omega⟩)).f ⟨k + r.1, by omega⟩,
   fun s ↦ (φ (fVec ⟨s.1, by omega⟩)).e ⟨m - 1, by omega⟩,
   Matrix.of fun r s ↦ (φ (fVec ⟨s.1, by omega⟩)).f ⟨r.1, by omega⟩,
   Matrix.of fun r s ↦ (φ (fVec ⟨s.1, by omega⟩)).f ⟨k + r.1, by omega⟩)

private theorem equiv_eq_autLinearMap (φ : RightLeibnizEquiv K (Mu3 K m k) (Mu3 K m k)) :
    let p := extractParam φ
    p.1 ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ ≠ 0 ∧
      p.1 ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ +
        p.1 ⟨1, by have : 5 ≤ m := Fact.out; omega⟩ ≠ 0 ∧
      IsUnit p.2.2.2.2.2.1 ∧
      (φ : Mu3 K m k ≃ₗ[K] Mu3 K m k).toLinearMap =
        autLinearMap p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 := by
  have hm : 5 ≤ m := Fact.out
  dsimp only [extractParam]
  let a : Fin m → K := fun j ↦ (φ (eVec ⟨0, by omega⟩)).e j
  let β : K := (φ (eVec ⟨1, by omega⟩)).e ⟨m - 1, by omega⟩
  let b₁ : Fin (2 * k) → K := fun r ↦ (φ (eVec ⟨0, by omega⟩)).f r
  let b₂ : Fin k → K := fun r ↦ (φ (eVec ⟨1, by omega⟩)).f ⟨k + r.1, by omega⟩
  let c : Fin k → K := fun s ↦ (φ (fVec ⟨s.1, by omega⟩)).e ⟨m - 1, by omega⟩
  let d₁ : Matrix (Fin k) (Fin k) K := Matrix.of fun r s ↦
    (φ (fVec ⟨s.1, by omega⟩)).f ⟨r.1, by omega⟩
  let d₂ : Matrix (Fin k) (Fin k) K := Matrix.of fun r s ↦
    (φ (fVec ⟨s.1, by omega⟩)).f ⟨k + r.1, by omega⟩
  change a ⟨0, by omega⟩ ≠ 0 ∧ a ⟨0, by omega⟩ + a ⟨1, by omega⟩ ≠ 0 ∧ IsUnit d₁ ∧
    (φ : Mu3 K m k ≃ₗ[K] Mu3 K m k).toLinearMap = autLinearMap a β b₁ b₂ c d₁ d₂
  have hsurj_right : ∀ u : Mu3 K m k, (∀ w : Mu3 K m k, ⁅w, u⁆ = 0) →
      ∀ z : Mu3 K m k, ⁅z, φ u⁆ = 0 := fun u hu z ↦ by
    obtain ⟨w, hw⟩ := φ.toLinearEquiv.surjective z
    rw [← hw]; exact (φ.map_lie w u).symm.trans (by rw [hu w, map_zero])
  have hsurj_left : ∀ u : Mu3 K m k, (∀ w : Mu3 K m k, ⁅u, w⁆ = 0) →
      ∀ z : Mu3 K m k, ⁅φ u, z⁆ = 0 := fun u hu z ↦ by
    obtain ⟨w, hw⟩ := φ.toLinearEquiv.surjective z
    rw [← hw]; exact (φ.map_lie u w).symm.trans (by rw [hu w, map_zero])
  have hright_e1 : ∀ z : Mu3 K m k, ⁅z, φ (eVec ⟨1, by omega⟩)⁆ = 0 :=
    hsurj_right _ fun w ↦ by ext t <;> simp [Fin.ext_iff]
  have he1_e0 : (φ (eVec ⟨1, by omega⟩)).e ⟨0, by omega⟩ = 0 := by
    simpa [bracket_e, Fin.ext_iff] using
      congrFun (congrArg Mu3.e (hright_e1 (eVec ⟨0, by omega⟩))) ⟨2, by omega⟩
  have he1_f_low : ∀ r : Fin (2 * k), r.1 < k → (φ (eVec ⟨1, by omega⟩)).f r = 0 := fun r hr ↦ by
    simpa [bracket_f, Fin.ext_iff] using
      congrFun (congrArg Mu3.f (hright_e1 (eVec ⟨0, by omega⟩))) ⟨k + r.1, by omega⟩
  have hleft_diff : ∀ z : Mu3 K m k, ⁅φ (eVec ⟨1, by omega⟩) - φ (eVec ⟨0, by omega⟩), z⁆ = 0 :=
    fun z ↦ by
      rw [← map_sub]
      exact hsurj_left _ (fun w ↦ by
        ext t <;> simp [bracket_e, bracket_f, Pi.single_apply, Fin.ext_iff];
          split_ifs <;> simp_all; omega) z
  have he1_e1 : (φ (eVec ⟨1, by omega⟩)).e ⟨1, by omega⟩ =
      a ⟨0, by omega⟩ + a ⟨1, by omega⟩ := by
    have h2 := congrFun (congrArg Mu3.e (hleft_diff (eVec ⟨0, by omega⟩))) ⟨2, by omega⟩
    simp only [bracket_e, sub_e, Pi.sub_apply, eVec_e, Pi.single_apply, zero_e,
      Pi.zero_apply, show (2 : ℕ) ≤ 2 by omega, dite_true, ite_true,
      show 2 - 1 = 1 by rfl, he1_e0] at h2
    exact sub_eq_zero.mp (by rw [← h2]; simp [a]; ring)
  have he1_e_mid : ∀ j : Fin m, 2 ≤ j.1 → j.1 < m - 1 → (φ (eVec ⟨1, by omega⟩)).e j = a j := by
    intro j hj2 hjm
    have hsucc := congrFun (congrArg Mu3.e (hleft_diff (eVec ⟨0, by omega⟩))) ⟨j.1 + 1, by omega⟩
    simp only [bracket_e, sub_e, Pi.sub_apply, eVec_e, Pi.single_apply, zero_e,
      Pi.zero_apply, show 2 ≤ j.1 + 1 by omega, dite_true, show j.1 + 1 ≠ 2 by omega, ite_false,
      add_zero, show j.1 + 1 - 1 = j.1 by omega] at hsucc
    exact sub_eq_zero.mp (by simpa [a] using hsucc)
  let Φ := autLinearMap a β b₁ b₂ c d₁ d₂
  have he0 : φ (eVec ⟨0, by omega⟩) = Φ (eVec ⟨0, by omega⟩) := by
    rw [autLinearMap_eVec]; ext j <;> simp [a, b₁]
  have he1 : φ (eVec ⟨1, by omega⟩) = Φ (eVec ⟨1, by omega⟩) := by
    rw [autLinearMap_eVec]; ext j
    · simp only [autMatrix_inl_inl]
      by_cases hj0 : j.1 = 0
      · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]; simpa using he1_e0
      · by_cases hj1 : j.1 = 1
        · rw [show j = ⟨1, by omega⟩ from Fin.ext hj1]; simpa using he1_e1
        · by_cases hjm : j.1 < m - 1
          · simp [hj0, hj1, hjm, he1_e_mid j (by omega) hjm]
          · rw [show j = ⟨m - 1, by omega⟩ from Fin.ext (show j.1 = m - 1 by have := j.2; omega)]
            simp [show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega, β]
    · simp only [autMatrix_inr_inl]
      by_cases hjk : k ≤ j.1
      · rw [ite_eq_right (by simp), dite_eq_left (by simp [hjk])]
        simpa [b₂] using congrArg (fun x ↦ (φ (eVec ⟨1, by omega⟩)).f x)
          (Fin.ext (show j.1 = k + (j.1 - k) by have := j.2; omega))
      · rw [ite_eq_right (by simp), dite_eq_right (fun h ↦ hjk h.2),
          dite_eq_right (fun h ↦ hjk h.2)]
        exact he1_f_low j (Nat.not_le.mp hjk)
  have he_all : ∀ n : ℕ, (hn : n < m) → φ (eVec ⟨n, hn⟩) = Φ (eVec ⟨n, hn⟩) := by
    intro n
    induction n with
    | zero => intro _; exact he0
    | succ n ih =>
      intro hn
      by_cases hn0 : n = 0
      · subst hn0; exact he1
      · rw [← bracket_eVec_eZero (R := K) (m := m) (k := k) (i := n) (by omega) hn,
          φ.map_lie, ih (by omega), he0]
        exact (autLinearMap_map_lie a β b₁ b₂ c d₁ d₂ _ _).symm
  have ha0 : a ⟨0, by omega⟩ ≠ 0 := fun ha0_eq ↦ by
    have hΦ3 : Φ (eVec ⟨3, by omega⟩) = 0 := by
      rw [autLinearMap_eVec]; ext j
      · simp only [autMatrix_inl_inl, zero_e, Pi.zero_apply]
        rw [dite_eq_right (by simp), dite_eq_right (by simp)]
        split_ifs <;> simp [ha0_eq]
      · simp [autMatrix_inr_inl]
    have hc := congrFun (congrArg Mu3.e
      (φ.injective ((he_all 3 (by omega)).trans hΦ3 |>.trans (map_zero φ).symm))) ⟨3, by omega⟩
    simp [eVec_e] at hc
  have ha01 : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ ≠ 0 := fun ha01_eq ↦ by
    have hΦm1 : Φ (eVec ⟨m - 1, by omega⟩) = 0 := by
      rw [autLinearMap_eVec]; ext j
      · by_cases hjm : j.1 < m - 1
        · exact autMatrix_inl_inl_eq_zero_of_lt a β b₁ b₂ c d₁ d₂ (by simpa using hjm)
        · simp [autMatrix_inl_inl, show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega,
            show j.1 = m - 1 by have := j.2; omega, ha01_eq]
      · simp [autMatrix_inr_inl, show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega,
          show m - 1 ≠ 2 by omega]
    have hc := congrFun (congrArg Mu3.e
      (φ.injective ((he_all (m - 1) (by omega)).trans hΦm1 |>.trans (map_zero φ).symm)))
      ⟨m - 1, by omega⟩
    simp [eVec_e] at hc
  have hfs_left : ∀ s : Fin k, ∀ z : Mu3 K m k, ⁅φ (fVec ⟨s.1, by omega⟩), z⁆ = 0 :=
    fun s ↦ hsurj_left _ fun w ↦ by ext t <;> simp
  have hf_upper_left : ∀ s : Fin k, ∀ z : Mu3 K m k,
      ⁅φ (fVec ⟨k + s.1, by omega⟩), z⁆ = 0 := fun s ↦ hsurj_left _ fun w ↦ by ext t <;> simp
  have hfs_e0 : ∀ s : Fin k, (φ (fVec ⟨s.1, by omega⟩)).e ⟨0, by omega⟩ = 0 := by
    intro s
    have h3 := congrFun (congrArg Mu3.e (hf_upper_left s (eVec ⟨0, by omega⟩))) ⟨3, by omega⟩
    have hfks2 : (φ (fVec ⟨k + s.1, by omega⟩)).e ⟨2, by omega⟩ = 0 := by
      simpa [bracket_e, eVec_e, Pi.single_apply] using h3
    rw [← bracket_eZero_fVec (R := K) s.2, φ.map_lie, bracket_e] at hfks2
    simp only [show (2 : ℕ) ≤ 2 by omega, dite_true, ite_true] at hfks2
    have hprod : (a ⟨1, by omega⟩ + a ⟨0, by omega⟩) *
        (φ (fVec ⟨s.1, by omega⟩)).e ⟨0, by omega⟩ = 0 := by simpa [a] using hfks2
    exact (mul_eq_zero.mp hprod).resolve_left (by rw [add_comm]; exact ha01)
  have hfs_e_mid : ∀ s : Fin k, ∀ j : Fin m, j.1 < m - 1 →
      (φ (fVec ⟨s.1, by omega⟩)).e j = 0 := by
    intro s j hjm
    by_cases hj0 : j.1 = 0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]; exact hfs_e0 s
    · by_cases hj1 : j.1 = 1
      · have h2 := congrFun (congrArg Mu3.e (hfs_left s (eVec ⟨0, by omega⟩))) ⟨2, by omega⟩
        simp only [bracket_e, eVec_e, Pi.single_apply, zero_e, Pi.zero_apply,
          show (2 : ℕ) ≤ 2 by omega, dite_true, ite_true, show 2 - 1 = 1 by rfl,
          hfs_e0 s, add_zero, mul_one] at h2
        rw [show j = ⟨1, by omega⟩ from Fin.ext hj1]; exact h2
      · have hsucc := congrFun (congrArg Mu3.e (hfs_left s (eVec ⟨0, by omega⟩)))
          ⟨j.1 + 1, by omega⟩
        simpa [bracket_e, eVec_e, Pi.single_apply, show 2 ≤ j.1 + 1 by omega,
          show j.1 + 1 ≠ 2 by omega] using hsucc
  have hf_lt : ∀ s : Fin k, φ (fVec ⟨s.1, by omega⟩) = Φ (fVec ⟨s.1, by omega⟩) := by
    intro s; rw [autLinearMap_fVec]; ext j
    · simp only [autMatrix_inl_inr]
      by_cases hjm : j.1 = m - 1
      · rw [show j = ⟨m - 1, by omega⟩ from Fin.ext hjm, dite_eq_left ⟨rfl, s.2⟩]
      · rw [dite_eq_right (by omega)]; exact hfs_e_mid s j (by omega)
    · simp only [autMatrix_inr_inr]
      by_cases hjk : j.1 < k
      · simp [hjk, s.2, d₁]
      · rw [dite_eq_right hjk, dite_eq_left s.2]
        simpa [d₂] using congrArg (fun x ↦ (φ (fVec ⟨s.1, by omega⟩)).f x)
          (Fin.ext (show j.1 = k + (j.1 - k) by omega))
  have hf_all : ∀ s : Fin (2 * k), φ (fVec s) = Φ (fVec s) := fun s ↦ by
    by_cases hsk : s.1 < k
    · exact hf_lt ⟨s.1, hsk⟩
    · have hs2 : s.1 < 2 * k := s.2
      have hs_eq : (fVec s : Mu3 K m k) =
          ⁅(eVec ⟨0, by omega⟩ : Mu3 K m k), fVec ⟨s.1 - k, by omega⟩⁆ := by
        rw [bracket_eZero_fVec (R := K) (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
      rw [hs_eq, φ.map_lie, he0, hf_lt ⟨s.1 - k, by omega⟩]
      exact (autLinearMap_map_lie a β b₁ b₂ c d₁ d₂ _ _).symm
  have hmap_eq : (φ : Mu3 K m k ≃ₗ[K] Mu3 K m k).toLinearMap = Φ :=
    (basis (R := K) (m := m) (k := k)).ext fun s ↦ match s with
      | Sum.inl i => by simp only [basis_inl]; exact he_all i.1 i.2
      | Sum.inr s => by simp only [basis_inr]; exact hf_all s
  have hd₁ : IsUnit d₁ := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    by_contra hdet
    obtain ⟨v, hv_nz, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let x : Mu3 K m k := ∑ s : Fin k, v s • fVec ⟨s.1, by omega⟩
    have hx0 : (φ x).e ⟨0, by omega⟩ = 0 := by
      simp only [x, map_sum, map_smul, sum_e, smul_e, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun s _ ↦ by rw [hfs_e0 s, mul_zero]
    have hxf : ∀ r : Fin (2 * k), r.1 < k → (φ x).f r = 0 := fun r hr ↦ by
      simp only [x, map_sum, map_smul, sum_f, smul_f, Pi.smul_apply, smul_eq_mul]
      simpa [Matrix.mulVec, dotProduct, d₁, mul_comm] using congrFun hmul ⟨r.1, hr⟩
    have hxe : ⁅(eVec ⟨0, by omega⟩ : Mu3 K m k), x⁆ = 0 := φ.injective <|
      (φ.map_lie _ _).trans (lie_eq_zero_of_right hx0 hxf) |>.trans (map_zero φ).symm
    refine hv_nz (funext fun s ↦ ?_)
    have hs := congrFun (congrArg Mu3.f hxe) ⟨k + s.1, by omega⟩
    simp only [bracket_f, eVec_e, Pi.single_apply, zero_f, Pi.zero_apply,
      show k + s.1 - k = s.1 by omega, x, sum_f, smul_f, Pi.smul_apply, smul_eq_mul, fVec_f] at hs
    simpa [← Fin.ext_iff] using hs
  exact ⟨ha0, ha01, hd₁, hmap_eq⟩

/-- Corrected Proposition 3: every automorphism of `Mu3 K m k` has matrix
`autMatrix a β b₁ b₂ c d₁ d₂` in the canonical basis with `a 0 ≠ 0`, `a 0 + a 1 ≠ 0`, and
`IsUnit d₁`. -/
theorem exists_autMatrix_of_equiv (φ : RightLeibnizEquiv K (Mu3 K m k) (Mu3 K m k)) :
    ∃ (a : Fin m → K) (β : K) (b₁ : Fin (2 * k) → K) (b₂ c : Fin k → K)
      (d₁ d₂ : Matrix (Fin k) (Fin k) K),
      a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ ≠ 0 ∧
        a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ +
          a ⟨1, by have : 5 ≤ m := Fact.out; omega⟩ ≠ 0 ∧
        IsUnit d₁ ∧
        LinearMap.toMatrix (basis (R := K) (m := m) (k := k))
            (basis (R := K) (m := m) (k := k))
            (φ : Mu3 K m k ≃ₗ[K] Mu3 K m k).toLinearMap =
          autMatrix a β b₁ b₂ c d₁ d₂ := by
  let p := extractParam φ
  obtain ⟨ha0, ha01, hd₁, hmap⟩ := equiv_eq_autLinearMap φ
  refine ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2,
    ha0, ha01, hd₁, ?_⟩
  rw [hmap, toMatrix_autLinearMap]

/-- Characterization of right Leibniz automorphisms of `Mu3 K m k` among all `K`-linear
endomorphisms: `f` is the underlying linear map of an automorphism if and only if its matrix in
`Mu3.basis` equals `autMatrix a β b₁ b₂ c d₁ d₂` with `a 0 ≠ 0`, `a 0 + a 1 ≠ 0`, and
`IsUnit d₁`. -/
theorem exists_equiv_iff_exists_autMatrix (f : Mu3 K m k →ₗ[K] Mu3 K m k) :
    (∃ φ : RightLeibnizEquiv K (Mu3 K m k) (Mu3 K m k),
        (φ : Mu3 K m k ≃ₗ[K] Mu3 K m k).toLinearMap = f) ↔
      ∃ (a : Fin m → K) (β : K) (b₁ : Fin (2 * k) → K) (b₂ c : Fin k → K)
        (d₁ d₂ : Matrix (Fin k) (Fin k) K),
        a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ ≠ 0 ∧
          a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ +
            a ⟨1, by have : 5 ≤ m := Fact.out; omega⟩ ≠ 0 ∧
          IsUnit d₁ ∧
          LinearMap.toMatrix (basis (R := K) (m := m) (k := k))
              (basis (R := K) (m := m) (k := k)) f =
            autMatrix a β b₁ b₂ c d₁ d₂ := by
  constructor
  · rintro ⟨φ, rfl⟩; exact exists_autMatrix_of_equiv φ
  · rintro ⟨a, β, b₁, b₂, c, d₁, d₂, ha0, ha01, hd₁, hmat⟩
    refine ⟨autEquiv a β b₁ b₂ c d₁ d₂ ha0 ha01 hd₁, ?_⟩
    apply (LinearMap.toMatrix (basis (R := K) (m := m) (k := k))
      (basis (R := K) (m := m) (k := k))).injective
    rw [toLinearMap_autEquiv, toMatrix_autLinearMap, hmat]

/-- Explicit bijection between valid parameter tuples in `AutParam K m k` and the automorphism
group `RightLeibnizEquiv K (Mu3 K m k) (Mu3 K m k)`. -/
noncomputable def autParamEquiv :
    {p : AutParam K m k //
      p.1 ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ ≠ 0 ∧
        p.1 ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ +
          p.1 ⟨1, by have : 5 ≤ m := Fact.out; omega⟩ ≠ 0 ∧
        IsUnit p.2.2.2.2.2.1} ≃
      RightLeibnizEquiv K (Mu3 K m k) (Mu3 K m k) where
  toFun p :=
    autEquiv p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2.1
      p.1.2.2.2.2.2.2 p.2.1 p.2.2.1 p.2.2.2
  invFun φ :=
    have h := equiv_eq_autLinearMap φ
    ⟨extractParam φ, h.1, h.2.1, h.2.2.1⟩
  left_inv p := by
    have hm : 5 ≤ m := Fact.out
    rcases p with ⟨⟨a, β, b₁, b₂, c, d₁, d₂⟩, hp⟩
    refine Subtype.ext ?_
    dsimp only [extractParam]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_
      (Prod.ext ?_ (Prod.ext ?_ ?_)))))
    · ext j; simp [autLinearMap_eVec]
    · simp [autLinearMap_eVec, show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega]
    · ext r; simp [autLinearMap_eVec]
    · ext r; simp [autLinearMap_eVec, show k ≤ k + r.1 by omega]
    · ext s; simp [autLinearMap_fVec]
    · ext r s; simp [autLinearMap_fVec]
    · ext r s; simp [autLinearMap_fVec]
  right_inv φ := by
    have h := equiv_eq_autLinearMap φ
    exact RightLeibnizEquiv.ext fun x ↦ LinearMap.congr_fun h.2.2.2.symm x

@[simp] theorem autParamEquiv_apply
    (p : {p : AutParam K m k //
      p.1 ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ ≠ 0 ∧
        p.1 ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ +
          p.1 ⟨1, by have : 5 ≤ m := Fact.out; omega⟩ ≠ 0 ∧
        IsUnit p.2.2.2.2.2.1}) :
    autParamEquiv p =
      autEquiv p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2.1
        p.1.2.2.2.2.2.2 p.2.1 p.2.2.1 p.2.2.2 := by
  rfl

end FieldTheory

section DimensionAndCounterexample

/-- Remark 3.4 for $\mu_3$: the parameter space `AutParam K m k`
has dimension `(m + 2 * k) + 2 * k ^ 2 + 2 * k + 1` (written `n + 2k² + 2k + 1` with
`n = m + 2k`). -/
theorem finrank_autParam (K : Type u) [Field K] (m k : ℕ) :
    Module.finrank K (AutParam K m k) = (m + 2 * k) + 2 * k ^ 2 + 2 * k + 1 := by
  simp only [AutParam, Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
    Module.finrank_matrix, Fintype.card_fin]
  ring

/-- Counterexample to the literal exponent printed in Proposition 3 of
`arXiv:2306.11111` (line 403 of `main.tex`): on `Mu3 ℚ m k` (`5 ≤ m`), the
automorphism `φ` with `a 0 = 2`, `a 3 = 1`, and other `a j = 0` has `(Sum.inl 4, Sum.inl 2)`
matrix entry `a 0 ^ (2 - 1) * a 3 = 2`, whereas the literal printed `a_1^{j'-3} a_{j'-i'+2}` at
1-indexed `(j', i') = (5, 3)` (`a 0 ^ (4 - 2) * a 3`) equals `4 ≠ 2`. -/
theorem prop3_literal_exponent_counterexample {m k : ℕ} [Fact (5 ≤ m)] :
    ∃ (φ : RightLeibnizEquiv ℚ (Mu3 ℚ m k) (Mu3 ℚ m k)) (a : Fin m → ℚ),
      (∀ j : Fin m, (φ (eVec ⟨0, by have : 5 ≤ m := Fact.out; omega⟩)).e j = a j) ∧
      LinearMap.toMatrix (basis (R := ℚ) (m := m) (k := k))
          (basis (R := ℚ) (m := m) (k := k))
          (φ : Mu3 ℚ m k ≃ₗ[ℚ] Mu3 ℚ m k).toLinearMap
          (Sum.inl ⟨4, by have : 5 ≤ m := Fact.out; omega⟩)
          (Sum.inl ⟨2, by have : 5 ≤ m := Fact.out; omega⟩) = 2 ∧
      a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ ^ (4 - 2) *
          a ⟨3, by have : 5 ≤ m := Fact.out; omega⟩ = 4 ∧
      LinearMap.toMatrix (basis (R := ℚ) (m := m) (k := k))
          (basis (R := ℚ) (m := m) (k := k))
          (φ : Mu3 ℚ m k ≃ₗ[ℚ] Mu3 ℚ m k).toLinearMap
          (Sum.inl ⟨4, by have : 5 ≤ m := Fact.out; omega⟩)
          (Sum.inl ⟨2, by have : 5 ≤ m := Fact.out; omega⟩) ≠
        a ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ ^ (4 - 2) *
          a ⟨3, by have : 5 ≤ m := Fact.out; omega⟩ := by
  have hm : 5 ≤ m := Fact.out
  let a : Fin m → ℚ := fun i ↦ if i.1 = 0 then 2 else if i.1 = 3 then 1 else 0
  have ha0 : a ⟨0, by omega⟩ ≠ 0 := by norm_num [a]
  have ha01 : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ ≠ 0 := by norm_num [a]
  have hd₁ : IsUnit (1 : Matrix (Fin k) (Fin k) ℚ) := isUnit_one
  let φ := autEquiv a 0 0 0 0 1 1 ha0 ha01 hd₁
  refine ⟨φ, a, fun j ↦ ?_, ?_, ?_, ?_⟩
  · simp only [φ, autEquiv_apply, autLinearMap_eVec]
    rw [autMatrix_inl_inl]
    simp
  · rw [toLinearMap_autEquiv, toMatrix_autLinearMap]
    norm_num [a]
  · norm_num [a]
  · rw [toLinearMap_autEquiv, toMatrix_autLinearMap]
    norm_num [a]

end DimensionAndCounterexample

end Mu3

end Papers.arxiv_2306_11111
