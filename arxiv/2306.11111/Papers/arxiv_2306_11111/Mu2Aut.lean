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

public import Papers.arxiv_2306_11111.Mu2
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Automorphism Group and Dimension of $\mu_2$

Explicit block-matrix characterization of automorphisms of the $(m + 2k)$-dimensional right
Leibniz algebra $\mu_2$ ($p = 2k$, $k \ge 1$, $m = n - 2k \ge 4$), bijective parameterization
by the open locus inside `AutParam K m k`, and computation of $\dim \mathrm{Aut}(\mu_2)$.

## Main declarations

- `Papers.arxiv_2306_11111.Mu2.AutParam`: canonical product parameter space of dimension
  $(m + 2k) + 2k^2$ for automorphisms of `Mu2`.
- `Papers.arxiv_2306_11111.Mu2.topBlock`, `Papers.arxiv_2306_11111.Mu2.botRightBlock`,
  `Papers.arxiv_2306_11111.Mu2.autMatrix`: block matrix form of automorphisms of `Mu2`.
- `Papers.arxiv_2306_11111.Mu2.autLinearMap`,
  `Papers.arxiv_2306_11111.Mu2.autLinearMap_map_lie`,
  `Papers.arxiv_2306_11111.Mu2.autLinearMap_bijective`,
  `Papers.arxiv_2306_11111.Mu2.autEquiv`: bracket preservation, invertibility, and bundled
  automorphism construction.
- `Papers.arxiv_2306_11111.Mu2.exists_autMatrix_of_equiv`,
  `Papers.arxiv_2306_11111.Mu2.toMatrix_equiv_iff`,
  `Papers.arxiv_2306_11111.Mu2.autParamEquiv`: full characterization of
  `RightLeibnizEquiv K (Mu2 K m k) (Mu2 K m k)` and canonical bijection with the invertible
  locus of `AutParam K m k`.
- `Papers.arxiv_2306_11111.Mu2.finrank_autParam`,
  `Papers.arxiv_2306_11111.Mu2.finrank_autParam_ne_source`: proof that
  $\dim \mathrm{Aut}(\mu_2) = n + 2k^2$ ($n = m + 2k$) and refutation of the source formula
  $n + 2k^2 + 1$.

## Source correspondence

- `main.tex` (`arXiv:2306.11111`), Proposition 2 (`\label{prop2}`,
  lines 363--386) and Remark 3.4 (`\label{remsec 1.4.1}`, lines 419--427).

## Formalization Notes

- Proposition 2 prints $D_{1,2}$ for $\varphi_{1,2}$ and includes a stray
  $\mathbb{E} \in M_{k,k}$.
- Remark 3.4 states $\dim \mathrm{Aut}(\mu_2) = n + 2k^2 + 1$; the true
  dimension is $n + 2k^2$ ($n = m + 2k$), because the $(1, 1)$ entry $d_{1,1} = a_1 + b_1$ of
  $\varphi_{2,2}^{(1)}$ is already determined by $a_1$ and $b_1$.
-/

public section

universe u

namespace Papers.arxiv_2306_11111

namespace Mu2

open scoped Matrix

/-- Canonical product parameter space `(a, b, c, d₁, d₂)` for automorphisms of `Mu2 K m k`,
with `(k - 1) * k` free entries in `d₁` corresponding to rows `1..k - 1` of `φ₂,₂⁽¹⁾`. -/
abbrev AutParam (K : Type u) (m k : ℕ) : Type u :=
  (Fin m → K) × (Fin (2 * k) → K) × (Fin k → K) ×
    Matrix (Fin (k - 1)) (Fin k) K × Matrix (Fin k) (Fin k) K

section MatrixDef

variable {R : Type u} {m k : ℕ} [CommRing R] [Fact (4 ≤ m)] [Fact (1 ≤ k)]

private theorem four_le_m : 4 ≤ m := Fact.out
private theorem one_le_k : 1 ≤ k := Fact.out

/-- Top-left $k \times k$ subblock $\varphi_{2,2}^{(1)}$ of an automorphism matrix of `Mu2`. -/
def topBlock (a : Fin m → R) (b : Fin (2 * k) → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) : Matrix (Fin k) (Fin k) R :=
  have hm := four_le_m (m := m)
  have hk := one_le_k (k := k)
  Matrix.of fun r s ↦
    if hr : r.1 = 0 then
      if s.1 = 0 then a ⟨0, by omega⟩ + b ⟨0, by omega⟩ else 0
    else d₁ ⟨r.1 - 1, by omega⟩ s

/-- Definitional formula for `topBlock`. -/
theorem topBlock_def (a : Fin m → R) (b : Fin (2 * k) → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) :
    topBlock a b d₁ = Matrix.of fun r s ↦
      if hr : r.1 = 0 then
        if s.1 = 0 then a ⟨0, by have := four_le_m (m := m); omega⟩ +
          b ⟨0, by have := one_le_k (k := k); omega⟩ else 0
      else d₁ ⟨r.1 - 1, by have := one_le_k (k := k); omega⟩ s := by rfl

/-- Entrywise evaluation of `topBlock`. -/
theorem topBlock_apply (a : Fin m → R) (b : Fin (2 * k) → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) (r s : Fin k) :
    topBlock a b d₁ r s =
      if hr : r.1 = 0 then
        if s.1 = 0 then a ⟨0, by have := four_le_m (m := m); omega⟩ +
          b ⟨0, by have := one_le_k (k := k); omega⟩ else 0
      else d₁ ⟨r.1 - 1, by have := one_le_k (k := k); omega⟩ s := by rfl

@[simp] theorem topBlock_zero_zero (a : Fin m → R) (b : Fin (2 * k) → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) :
    topBlock a b d₁ ⟨0, by have := one_le_k (k := k); omega⟩
      ⟨0, by have := one_le_k (k := k); omega⟩ =
      a ⟨0, by have := four_le_m (m := m); omega⟩ +
        b ⟨0, by have := one_le_k (k := k); omega⟩ := by
  simp [topBlock_apply]

@[simp] theorem topBlock_zero_of_pos (a : Fin m → R) (b : Fin (2 * k) → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) {s : Fin k} (hs : 0 < s.1) :
    topBlock a b d₁ ⟨0, by have := one_le_k (k := k); omega⟩ s = 0 := by
  simp [topBlock_apply, Nat.ne_of_gt hs]

@[simp] theorem topBlock_of_pos (a : Fin m → R) (b : Fin (2 * k) → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) {r : Fin k} (hr : 0 < r.1) (s : Fin k) :
    topBlock a b d₁ r s =
      d₁ ⟨r.1 - 1, by have := one_le_k (k := k); omega⟩ s := by
  simp [topBlock_apply, Nat.ne_of_gt hr]

/-- Bottom-right $k \times k$ subblock $\varphi_{2,2}^{(3)}$ of an automorphism matrix of
`Mu2`. -/
def botRightBlock (a : Fin m → R) (b : Fin (2 * k) → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) : Matrix (Fin k) (Fin k) R :=
  have hm := four_le_m (m := m)
  have hk := one_le_k (k := k)
  Matrix.of fun r s ↦
    if s.1 = 0 then a ⟨0, by omega⟩ * (topBlock a b d₁ r s - b ⟨r.1, by omega⟩)
    else a ⟨0, by omega⟩ * topBlock a b d₁ r s

/-- Definitional formula for `botRightBlock`. -/
theorem botRightBlock_def (a : Fin m → R) (b : Fin (2 * k) → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) :
    botRightBlock a b d₁ = Matrix.of fun r s ↦
      if s.1 = 0 then
        a ⟨0, by have := four_le_m (m := m); omega⟩ *
          (topBlock a b d₁ r s - b ⟨r.1, by have := one_le_k (k := k); omega⟩)
      else a ⟨0, by have := four_le_m (m := m); omega⟩ * topBlock a b d₁ r s := by rfl

/-- Entrywise evaluation of `botRightBlock`. -/
theorem botRightBlock_apply (a : Fin m → R) (b : Fin (2 * k) → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) (r s : Fin k) :
    botRightBlock a b d₁ r s =
      if s.1 = 0 then
        a ⟨0, by have := four_le_m (m := m); omega⟩ *
          (topBlock a b d₁ r s - b ⟨r.1, by have := one_le_k (k := k); omega⟩)
      else a ⟨0, by have := four_le_m (m := m); omega⟩ * topBlock a b d₁ r s := by rfl

@[simp] theorem botRightBlock_colZero (a : Fin m → R) (b : Fin (2 * k) → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) (r : Fin k) :
    botRightBlock a b d₁ r ⟨0, by have := one_le_k (k := k); omega⟩ =
      a ⟨0, by have := four_le_m (m := m); omega⟩ *
        (topBlock a b d₁ r ⟨0, by have := one_le_k (k := k); omega⟩ -
          b ⟨r.1, by have := one_le_k (k := k); omega⟩) := by
  simp [botRightBlock_apply]

@[simp] theorem botRightBlock_of_colPos (a : Fin m → R) (b : Fin (2 * k) → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) (r : Fin k) {s : Fin k} (hs : 0 < s.1) :
    botRightBlock a b d₁ r s =
      a ⟨0, by have := four_le_m (m := m); omega⟩ * topBlock a b d₁ r s := by
  simp [botRightBlock_apply, Nat.ne_of_gt hs]

/-- Block matrix associated to `(a, b, c, d₁, d₂)` in the canonical basis `Mu2.basis`. -/
def autMatrix (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) (d₂ : Matrix (Fin k) (Fin k) R) :
    Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R :=
  have hm := four_le_m (m := m)
  have hk := one_le_k (k := k)
  Matrix.fromBlocks
    (Matrix.of fun j i ↦
      if i.1 ≤ j.1 then
        (a ⟨0, by omega⟩ + b ⟨0, by omega⟩) ^ i.1 * a ⟨j.1 - i.1, by omega⟩
      else 0)
    (Matrix.of fun j s ↦
      if h : j.1 = m - 1 ∧ s.1 < k then c ⟨s.1, h.2⟩ else 0)
    (Matrix.of fun r i ↦
      if i.1 = 0 then b r
      else if h : i.1 = 1 ∧ k ≤ r.1 then a ⟨0, by omega⟩ * b ⟨r.1 - k, by omega⟩
      else 0)
    (Matrix.of fun r s ↦
      if hr : r.1 < k then
        if hs : s.1 < k then topBlock a b d₁ ⟨r.1, hr⟩ ⟨s.1, hs⟩ else 0
      else if hs : s.1 < k then d₂ ⟨r.1 - k, by omega⟩ ⟨s.1, hs⟩
      else botRightBlock a b d₁ ⟨r.1 - k, by omega⟩ ⟨s.1 - k, by omega⟩)

/-- Definitional block form of `autMatrix`. -/
theorem autMatrix_def (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) (d₂ : Matrix (Fin k) (Fin k) R) :
    autMatrix a b c d₁ d₂ =
      Matrix.fromBlocks
        (Matrix.of fun j i ↦
          if i.1 ≤ j.1 then
            (a ⟨0, by have := four_le_m (m := m); omega⟩ +
              b ⟨0, by have := one_le_k (k := k); omega⟩) ^ i.1 *
              a ⟨j.1 - i.1, by omega⟩
          else 0)
        (Matrix.of fun j s ↦
          if h : j.1 = m - 1 ∧ s.1 < k then c ⟨s.1, h.2⟩ else 0)
        (Matrix.of fun r i ↦
          if i.1 = 0 then b r
          else if h : i.1 = 1 ∧ k ≤ r.1 then
            a ⟨0, by have := four_le_m (m := m); omega⟩ *
              b ⟨r.1 - k, by have := one_le_k (k := k); omega⟩
          else 0)
        (Matrix.of fun r s ↦
          if hr : r.1 < k then
            if hs : s.1 < k then topBlock a b d₁ ⟨r.1, hr⟩ ⟨s.1, hs⟩ else 0
          else if hs : s.1 < k then
            d₂ ⟨r.1 - k, by have := one_le_k (k := k); omega⟩ ⟨s.1, hs⟩
          else
            botRightBlock a b d₁ ⟨r.1 - k, by have := one_le_k (k := k); omega⟩
              ⟨s.1 - k, by have := one_le_k (k := k); omega⟩) := by rfl

@[simp] theorem autMatrix_toBlocks₁₁ (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) (d₂ : Matrix (Fin k) (Fin k) R) (j i : Fin m) :
    (autMatrix a b c d₁ d₂).toBlocks₁₁ j i =
      if i.1 ≤ j.1 then
        (a ⟨0, by have := four_le_m (m := m); omega⟩ +
          b ⟨0, by have := one_le_k (k := k); omega⟩) ^ i.1 * a ⟨j.1 - i.1, by omega⟩
      else 0 := by rfl

@[simp] theorem autMatrix_toBlocks₁₂ (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) (d₂ : Matrix (Fin k) (Fin k) R)
    (j : Fin m) (s : Fin (2 * k)) :
    (autMatrix a b c d₁ d₂).toBlocks₁₂ j s =
      if h : j.1 = m - 1 ∧ s.1 < k then c ⟨s.1, h.2⟩ else 0 := by rfl

@[simp] theorem autMatrix_toBlocks₂₁ (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) (d₂ : Matrix (Fin k) (Fin k) R)
    (r : Fin (2 * k)) (i : Fin m) :
    (autMatrix a b c d₁ d₂).toBlocks₂₁ r i =
      if i.1 = 0 then b r
      else if h : i.1 = 1 ∧ k ≤ r.1 then
        a ⟨0, by have := four_le_m (m := m); omega⟩ *
          b ⟨r.1 - k, by have := one_le_k (k := k); omega⟩
      else 0 := by rfl

@[simp] theorem autMatrix_toBlocks₂₂ (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) (d₂ : Matrix (Fin k) (Fin k) R)
    (r s : Fin (2 * k)) :
    (autMatrix a b c d₁ d₂).toBlocks₂₂ r s =
      if hr : r.1 < k then
        if hs : s.1 < k then topBlock a b d₁ ⟨r.1, hr⟩ ⟨s.1, hs⟩ else 0
      else if hs : s.1 < k then
        d₂ ⟨r.1 - k, by have := one_le_k (k := k); omega⟩ ⟨s.1, hs⟩
      else
        botRightBlock a b d₁ ⟨r.1 - k, by have := one_le_k (k := k); omega⟩
          ⟨s.1 - k, by have := one_le_k (k := k); omega⟩ := by rfl

@[simp] theorem autMatrix_inl_inl (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) (d₂ : Matrix (Fin k) (Fin k) R) (j i : Fin m) :
    autMatrix a b c d₁ d₂ (Sum.inl j) (Sum.inl i) =
      if i.1 ≤ j.1 then
        (a ⟨0, by have := four_le_m (m := m); omega⟩ +
          b ⟨0, by have := one_le_k (k := k); omega⟩) ^ i.1 * a ⟨j.1 - i.1, by omega⟩
      else 0 := by rfl

@[simp] theorem autMatrix_inl_inr (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) (d₂ : Matrix (Fin k) (Fin k) R)
    (j : Fin m) (s : Fin (2 * k)) :
    autMatrix a b c d₁ d₂ (Sum.inl j) (Sum.inr s) =
      if h : j.1 = m - 1 ∧ s.1 < k then c ⟨s.1, h.2⟩ else 0 := by rfl

@[simp] theorem autMatrix_inr_inl (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) (d₂ : Matrix (Fin k) (Fin k) R)
    (r : Fin (2 * k)) (i : Fin m) :
    autMatrix a b c d₁ d₂ (Sum.inr r) (Sum.inl i) =
      if i.1 = 0 then b r
      else if h : i.1 = 1 ∧ k ≤ r.1 then
        a ⟨0, by have := four_le_m (m := m); omega⟩ *
          b ⟨r.1 - k, by have := one_le_k (k := k); omega⟩
      else 0 := by rfl

@[simp] theorem autMatrix_inr_inr (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) (d₂ : Matrix (Fin k) (Fin k) R)
    (r s : Fin (2 * k)) :
    autMatrix a b c d₁ d₂ (Sum.inr r) (Sum.inr s) =
      if hr : r.1 < k then
        if hs : s.1 < k then topBlock a b d₁ ⟨r.1, hr⟩ ⟨s.1, hs⟩ else 0
      else if hs : s.1 < k then
        d₂ ⟨r.1 - k, by have := one_le_k (k := k); omega⟩ ⟨s.1, hs⟩
      else
        botRightBlock a b d₁ ⟨r.1 - k, by have := one_le_k (k := k); omega⟩
          ⟨s.1 - k, by have := one_le_k (k := k); omega⟩ := by rfl

private theorem autMatrix_inj {a a' : Fin m → R} {b b' : Fin (2 * k) → R} {c c' : Fin k → R}
    {d₁ d₁' : Matrix (Fin (k - 1)) (Fin k) R} {d₂ d₂' : Matrix (Fin k) (Fin k) R}
    (h : autMatrix a b c d₁ d₂ = autMatrix a' b' c' d₁' d₂') :
    a = a' ∧ b = b' ∧ c = c' ∧ d₁ = d₁' ∧ d₂ = d₂' := by
  have hm := four_le_m (m := m)
  have hk := one_le_k (k := k)
  refine ⟨funext fun j ↦ ?_, funext fun r ↦ ?_, funext fun s ↦ ?_, ?_, ?_⟩
  · simpa [autMatrix_inl_inl] using
      congrFun (congrFun h (Sum.inl j)) (Sum.inl ⟨0, by omega⟩)
  · simpa [autMatrix_inr_inl] using
      congrFun (congrFun h (Sum.inr r)) (Sum.inl ⟨0, by omega⟩)
  · simpa [autMatrix_inl_inr, s.2] using
      congrFun (congrFun h (Sum.inl ⟨m - 1, by omega⟩)) (Sum.inr ⟨s.1, by omega⟩)
  · ext r s
    have h0 := congrFun (congrFun h (Sum.inr ⟨r.1 + 1, by omega⟩)) (Sum.inr ⟨s.1, by omega⟩)
    have hrk : r.1 + 1 < k := by omega
    have hrpos : 0 < (⟨r.1 + 1, hrk⟩ : Fin k).1 := by simp
    simpa [autMatrix_inr_inr, hrk, s.2, hrpos] using h0
  · ext r s
    have h0 := congrFun (congrFun h (Sum.inr ⟨k + r.1, by omega⟩)) (Sum.inr ⟨s.1, by omega⟩)
    have hrk : ¬ k + r.1 < k := by omega
    simpa [autMatrix_inr_inr, hrk, s.2] using h0

end MatrixDef

section SumHelpers

private theorem sum_mul_pi_single_lt {S : Type*} [Semiring S] {k : ℕ}
    (g : Fin k → S) (s : Fin (2 * k)) :
    (∑ t : Fin k, g t * Pi.single (M := fun _ : Fin (2 * k) ↦ S) s 1 ⟨t.1, by omega⟩) =
      if hs : s.1 < k then g ⟨s.1, hs⟩ else 0 := by
  by_cases hs : s.1 < k
  · simp only [hs, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨s.1, hs⟩]
    · simp
    · intro t _ ht
      have hne : (⟨t.1, by omega⟩ : Fin (2 * k)) ≠ s := fun h ↦
        ht (Fin.ext (by have hval : t.1 = s.1 := congrArg Fin.val h; exact hval))
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · simp only [hs, ↓reduceDIte]
    exact Finset.sum_eq_zero fun t _ ↦ by
      have hne : (⟨t.1, by omega⟩ : Fin (2 * k)) ≠ s := fun h ↦
        hs (by have hval : t.1 = s.1 := congrArg Fin.val h; rw [← hval]; exact t.2)
      simp [hne]

private theorem sum_mul_pi_single_add {S : Type*} [Semiring S] {k : ℕ}
    (g : Fin k → S) (s : Fin (2 * k)) :
    (∑ t : Fin k, g t * Pi.single (M := fun _ : Fin (2 * k) ↦ S) s 1 ⟨k + t.1, by omega⟩) =
      if hs : k ≤ s.1 then g ⟨s.1 - k, by omega⟩ else 0 := by
  by_cases hs : k ≤ s.1
  · simp only [hs, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨s.1 - k, by omega⟩]
    · have heq : (⟨k + (s.1 - k), by omega⟩ : Fin (2 * k)) = s := Fin.ext (by simp; omega)
      simp [heq]
    · intro t _ ht
      have hne : (⟨k + t.1, by omega⟩ : Fin (2 * k)) ≠ s := fun h ↦
        ht (Fin.ext (show t.1 = s.1 - k by
          have hval : k + t.1 = s.1 := congrArg Fin.val h; omega))
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · simp only [hs, ↓reduceDIte]
    exact Finset.sum_eq_zero fun t _ ↦ by
      have hne : (⟨k + t.1, by omega⟩ : Fin (2 * k)) ≠ s := fun h ↦
        hs (by have hval : k + t.1 = s.1 := congrArg Fin.val h; omega)
      simp [hne]

private theorem sum_fin_succ_sub {S : Type*} [AddCommMonoid S] {k : ℕ} (hk : 1 ≤ k)
    (g : Fin k → S) :
    (∑ s : Fin k, g s) = g ⟨0, hk⟩ + ∑ s : Fin (k - 1), g ⟨s.1 + 1, by omega⟩ := by
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  subst hk'
  rw [Fin.sum_univ_succ]
  congr 1

end SumHelpers

section LinearMapDef

variable {R : Type u} {m k : ℕ} [CommRing R] [Fact (4 ≤ m)] [Fact (1 ≤ k)]

/-- Explicit `R`-linear endomorphism of `Mu2 R m k` associated to `(a, b, c, d₁, d₂)`. -/
def autLinearMap (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) (d₂ : Matrix (Fin k) (Fin k) R) :
    Mu2 R m k →ₗ[R] Mu2 R m k where
  toFun x :=
    have hm := four_le_m (m := m)
    have hk := one_le_k (k := k)
    { e := fun j ↦
        (∑ i : Fin m,
          (if i.1 ≤ j.1 then
            (a ⟨0, by omega⟩ + b ⟨0, by omega⟩) ^ i.1 * a ⟨j.1 - i.1, by omega⟩
          else 0) * x.e i) +
        (if j.1 = m - 1 then ∑ s : Fin k, c s * x.f ⟨s.1, by omega⟩ else 0)
      f := fun r ↦
        if hr : r.1 < k then
          b r * x.e ⟨0, by omega⟩ +
            ∑ s : Fin k, topBlock a b d₁ ⟨r.1, hr⟩ s * x.f ⟨s.1, by omega⟩
        else
          b r * x.e ⟨0, by omega⟩ +
            a ⟨0, by omega⟩ * b ⟨r.1 - k, by omega⟩ * x.e ⟨1, by omega⟩ +
            (∑ s : Fin k, d₂ ⟨r.1 - k, by omega⟩ s * x.f ⟨s.1, by omega⟩) +
            ∑ s : Fin k, botRightBlock a b d₁ ⟨r.1 - k, by omega⟩ s * x.f ⟨k + s.1, by omega⟩ }
  map_add' x y := by
    ext t
    · simp only [add_e, add_f, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      split_ifs <;> ring
    · simp only [add_f, add_e, Pi.add_apply]
      split_ifs <;> simp only [mul_add, Finset.sum_add_distrib] <;> ring
  map_smul' α x := by
    ext t
    · simp only [RingHom.id_apply, smul_e, smul_f, Pi.smul_apply, smul_eq_mul, mul_add]
      split_ifs <;> simp only [Finset.mul_sum, mul_zero, add_zero]
      · congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp only [RingHom.id_apply, smul_f, smul_e, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp only [mul_add, Finset.mul_sum]
      · congr 1 <;> [ring; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      · congr 1 <;> [congr 1 <;> [congr 1 <;> ring;
          exact Finset.sum_congr rfl fun _ _ ↦ by ring];
          exact Finset.sum_congr rfl fun _ _ ↦ by ring]

@[simp] theorem autLinearMap_e (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) (d₂ : Matrix (Fin k) (Fin k) R)
    (x : Mu2 R m k) (j : Fin m) :
    (autLinearMap a b c d₁ d₂ x).e j =
      (∑ i : Fin m,
        (if i.1 ≤ j.1 then
          (a ⟨0, by have := four_le_m (m := m); omega⟩ +
            b ⟨0, by have := one_le_k (k := k); omega⟩) ^ i.1 *
            a ⟨j.1 - i.1, by omega⟩
        else 0) * x.e i) +
      (if j.1 = m - 1 then
        ∑ s : Fin k, c s * x.f ⟨s.1, by have := one_le_k (k := k); omega⟩
      else 0) := by rfl

@[simp] theorem autLinearMap_f (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) (d₂ : Matrix (Fin k) (Fin k) R)
    (x : Mu2 R m k) (r : Fin (2 * k)) :
    (autLinearMap a b c d₁ d₂ x).f r =
      if hr : r.1 < k then
        b r * x.e ⟨0, by have := four_le_m (m := m); omega⟩ +
          ∑ s : Fin k, topBlock a b d₁ ⟨r.1, hr⟩ s *
            x.f ⟨s.1, by have := one_le_k (k := k); omega⟩
      else
        b r * x.e ⟨0, by have := four_le_m (m := m); omega⟩ +
          a ⟨0, by have := four_le_m (m := m); omega⟩ *
            b ⟨r.1 - k, by have := one_le_k (k := k); omega⟩ *
            x.e ⟨1, by have := four_le_m (m := m); omega⟩ +
          (∑ s : Fin k, d₂ ⟨r.1 - k, by have := one_le_k (k := k); omega⟩ s *
            x.f ⟨s.1, by have := one_le_k (k := k); omega⟩) +
          ∑ s : Fin k,
            botRightBlock a b d₁ ⟨r.1 - k, by have := one_le_k (k := k); omega⟩ s *
              x.f ⟨k + s.1, by omega⟩ := by rfl

/-- Action of `autLinearMap` on the filiform basis vectors `eVec i`. -/
theorem autLinearMap_eVec (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) (d₂ : Matrix (Fin k) (Fin k) R) (i : Fin m) :
    autLinearMap a b c d₁ d₂ (eVec i) =
      { e := fun j ↦
          if i.1 ≤ j.1 then
            (a ⟨0, by have := four_le_m (m := m); omega⟩ +
              b ⟨0, by have := one_le_k (k := k); omega⟩) ^ i.1 * a ⟨j.1 - i.1, by omega⟩
          else 0
        f := fun r ↦
          if i.1 = 0 then b r
          else if h : i.1 = 1 ∧ k ≤ r.1 then
            a ⟨0, by have := four_le_m (m := m); omega⟩ *
              b ⟨r.1 - k, by have := one_le_k (k := k); omega⟩
          else 0 } := by
  have hm := four_le_m (m := m)
  have hk := one_le_k (k := k)
  refine Mu2.ext (funext fun j ↦ ?_) (funext fun r ↦ ?_)
  · simp [Pi.single_apply]
  · simp only [autLinearMap_f, eVec_e, eVec_f, Pi.single_apply, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero]
    split_ifs with hr hi0 hi1 <;> simp_all [Fin.ext_iff]; omega

/-- Action of `autLinearMap` on the tail basis vectors `fVec s`. -/
theorem autLinearMap_fVec (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) (d₂ : Matrix (Fin k) (Fin k) R) (s : Fin (2 * k)) :
    autLinearMap a b c d₁ d₂ (fVec s) =
      { e := fun j ↦ if h : j.1 = m - 1 ∧ s.1 < k then c ⟨s.1, h.2⟩ else 0
        f := fun r ↦
          if hr : r.1 < k then
            if hs : s.1 < k then topBlock a b d₁ ⟨r.1, hr⟩ ⟨s.1, hs⟩ else 0
          else if hs : s.1 < k then
            d₂ ⟨r.1 - k, by have := one_le_k (k := k); omega⟩ ⟨s.1, hs⟩
          else
            botRightBlock a b d₁ ⟨r.1 - k, by have := one_le_k (k := k); omega⟩
              ⟨s.1 - k, by have := one_le_k (k := k); omega⟩ } := by
  have hm := four_le_m (m := m)
  have hk := one_le_k (k := k)
  refine Mu2.ext (funext fun j ↦ ?_) (funext fun r ↦ ?_)
  · simp only [autLinearMap_e, fVec_e, fVec_f, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add, sum_mul_pi_single_lt]
    by_cases hj : j.1 = m - 1 <;> by_cases hs : s.1 < k <;> simp [hj, hs]
  · simp only [autLinearMap_f, fVec_e, fVec_f, Pi.zero_apply, mul_zero, zero_add]
    by_cases hr : r.1 < k
    · simp only [hr, ↓reduceDIte]
      rw [sum_mul_pi_single_lt (fun x ↦ topBlock a b d₁ ⟨r.1, hr⟩ x) s]
    · simp only [hr, ↓reduceDIte]
      rw [sum_mul_pi_single_lt (fun x ↦ d₂ ⟨r.1 - k, by omega⟩ x) s,
        sum_mul_pi_single_add (fun x ↦ botRightBlock a b d₁ ⟨r.1 - k, by omega⟩ x) s]
      by_cases hs : s.1 < k
      · simp [hs, show ¬ k ≤ s.1 by omega]
      · simp [hs, show k ≤ s.1 by omega]

/-- The matrix of `autLinearMap a b c d₁ d₂` in the canonical basis `Mu2.basis` is
`autMatrix a b c d₁ d₂`. -/
@[simp] theorem toMatrix_autLinearMap (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) (d₂ : Matrix (Fin k) (Fin k) R) :
    LinearMap.toMatrix (basis (R := R) (m := m) (k := k))
        (basis (R := R) (m := m) (k := k)) (autLinearMap a b c d₁ d₂) =
      autMatrix a b c d₁ d₂ := by
  ext u v
  rw [LinearMap.toMatrix_apply]
  cases u <;> cases v <;> simp [autLinearMap_eVec, autLinearMap_fVec]

private theorem autLinearMap_e_zero (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) (d₂ : Matrix (Fin k) (Fin k) R) (x : Mu2 R m k) :
    (autLinearMap a b c d₁ d₂ x).e ⟨0, by have := four_le_m (m := m); omega⟩ =
      a ⟨0, by have := four_le_m (m := m); omega⟩ *
        x.e ⟨0, by have := four_le_m (m := m); omega⟩ := by
  have hm := four_le_m (m := m)
  rw [autLinearMap_e, ite_eq_right (by dsimp; omega), add_zero]
  rw [Finset.sum_eq_single ⟨0, by omega⟩
    (fun i _ hi ↦ by have hne : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hne])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

private theorem autLinearMap_f_zero (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) (d₂ : Matrix (Fin k) (Fin k) R) (x : Mu2 R m k) :
    (autLinearMap a b c d₁ d₂ x).f ⟨0, by have := one_le_k (k := k); omega⟩ =
      b ⟨0, by have := one_le_k (k := k); omega⟩ *
        x.e ⟨0, by have := four_le_m (m := m); omega⟩ +
      (a ⟨0, by have := four_le_m (m := m); omega⟩ +
        b ⟨0, by have := one_le_k (k := k); omega⟩) *
        x.f ⟨0, by have := one_le_k (k := k); omega⟩ := by
  have hm := four_le_m (m := m)
  have hk := one_le_k (k := k)
  simp only [autLinearMap_f, show (⟨0, by omega⟩ : Fin (2 * k)).1 < k by simp; omega, ↓reduceDIte]
  rw [Finset.sum_eq_single ⟨0, hk⟩
    (fun s _ hs ↦ by
      have hpos : 0 < s.1 := Nat.pos_of_ne_zero fun h ↦ hs (Fin.ext h)
      rw [topBlock_zero_of_pos _ _ _ hpos, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [topBlock_zero_zero]

/-- For any parameter tuple `(a, b, c, d₁, d₂)`, `autLinearMap a b c d₁ d₂` preserves the
right Leibniz bracket of `Mu2 R m k`. -/
theorem autLinearMap_map_lie (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) R) (d₂ : Matrix (Fin k) (Fin k) R)
    (x y : Mu2 R m k) :
    autLinearMap a b c d₁ d₂ ⁅x, y⁆ =
      ⁅autLinearMap a b c d₁ d₂ x, autLinearMap a b c d₁ d₂ y⁆ := by
  have hm := four_le_m (m := m)
  have hk := one_le_k (k := k)
  set α := a ⟨0, by omega⟩
  set β := a ⟨0, by omega⟩ + b ⟨0, by omega⟩
  have hzero :
      (autLinearMap a b c d₁ d₂ y).e ⟨0, by omega⟩ +
        (autLinearMap a b c d₁ d₂ y).f ⟨0, by omega⟩ =
      β * (y.e ⟨0, by omega⟩ + y.f ⟨0, by omega⟩) := by
    rw [autLinearMap_e_zero, autLinearMap_f_zero]
    change α * y.e ⟨0, by omega⟩ +
      (b ⟨0, by omega⟩ * y.e ⟨0, by omega⟩ + β * y.f ⟨0, by omega⟩) = _
    simp only [β, α]; ring
  ext t
  · by_cases ht0 : 0 < t.1
    · rw [autLinearMap_e, bracket_e, dite_eq_left ht0, hzero]
      have hf0 : (if t.1 = m - 1 then
          ∑ s : Fin k, c s * ⁅x, y⁆.f ⟨s.1, by omega⟩ else 0) = 0 := by
        split_ifs
        · apply Finset.sum_eq_zero; intro s _
          rw [bracket_f, dite_eq_right (by dsimp; omega), mul_zero]
        · rfl
      rw [hf0, add_zero, autLinearMap_e, ite_eq_right (by dsimp; omega), add_zero]
      obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      subst hm'
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have hz0 : (if (0 : Fin (m' + 1)).1 ≤ t.1 then
            (a ⟨0, by omega⟩ + b ⟨0, by omega⟩) ^ (0 : Fin (m' + 1)).1 *
              a ⟨t.1 - (0 : Fin (m' + 1)).1, by omega⟩ else 0) *
          ⁅x, y⁆.e 0 = 0 := by
        have : ⁅x, y⁆.e 0 = 0 := by rw [bracket_e, dite_eq_right (by dsimp; omega)]
        rw [this, mul_zero]
      have hlast : (if (Fin.last m').1 ≤ t.1 - 1 then
            (a ⟨0, by omega⟩ + b ⟨0, by omega⟩) ^ (Fin.last m').1 *
              a ⟨t.1 - 1 - (Fin.last m').1, by omega⟩ else 0) *
          x.e (Fin.last m') = 0 := by
        rw [ite_eq_right (by simp; omega), zero_mul]
      rw [hz0, zero_add, hlast, add_zero, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hb : ⁅x, y⁆.e i.succ =
          x.e ⟨i.1, by omega⟩ * (y.e ⟨0, by omega⟩ + y.f ⟨0, by omega⟩) := by
        rw [bracket_e, dite_eq_left (by simp)]; rfl
      rw [hb]
      by_cases hi : i.1 ≤ t.1 - 1
      · rw [ite_eq_left (by simp; omega), ite_eq_left (by simp [hi])]
        have hidx : (⟨t.1 - i.succ.1, by omega⟩ : Fin (m' + 1)) =
            ⟨t.1 - 1 - i.castSucc.1, by omega⟩ := Fin.ext (by simp; omega)
        change β ^ (i.1 + 1) * a ⟨t.1 - i.succ.1, by omega⟩ * _ =
          β ^ i.1 * a ⟨t.1 - 1 - i.castSucc.1, by omega⟩ * x.e ⟨i.1, by omega⟩ * _
        rw [hidx, pow_succ]; ring
      · rw [ite_eq_right (by simp; omega), ite_eq_right (by simp [hi]),
          zero_mul, zero_mul, zero_mul]
    · have ht_eq : t = ⟨0, by omega⟩ := Fin.ext (Nat.eq_zero_of_not_pos ht0)
      rw [bracket_e, dite_eq_right ht0, ht_eq, autLinearMap_e_zero,
        bracket_e, dite_eq_right (by dsimp; omega), mul_zero]
  · by_cases htk : k ≤ t.1
    · rw [bracket_f, dite_eq_left htk, autLinearMap_e_zero, autLinearMap_f,
        dite_eq_right (by omega)]
      have he0 : ⁅x, y⁆.e ⟨0, by omega⟩ = 0 := by
        rw [bracket_e, dite_eq_right (by dsimp; omega)]
      have he1 : ⁅x, y⁆.e ⟨1, by omega⟩ =
          x.e ⟨0, by omega⟩ * (y.e ⟨0, by omega⟩ + y.f ⟨0, by omega⟩) := by
        rw [bracket_e, dite_eq_left (by dsimp; omega)]; rfl
      have hlow : (∑ s : Fin k, d₂ ⟨t.1 - k, by omega⟩ s * ⁅x, y⁆.f ⟨s.1, by omega⟩) = 0 := by
        apply Finset.sum_eq_zero; intro s _
        rw [bracket_f, dite_eq_right (by dsimp; omega), mul_zero]
      rw [he0, mul_zero, zero_add, he1, hlow, add_zero]
      have hbr_f : ∀ s : Fin k,
          botRightBlock a b d₁ ⟨t.1 - k, by omega⟩ s * ⁅x, y⁆.f ⟨k + s.1, by omega⟩ =
          α * x.e ⟨0, by omega⟩ * (topBlock a b d₁ ⟨t.1 - k, by omega⟩ s * y.f ⟨s.1, by omega⟩) -
            if s = ⟨0, hk⟩ then
              α * b ⟨t.1 - k, by omega⟩ * x.e ⟨0, by omega⟩ * y.f ⟨0, by omega⟩
            else 0 := fun s ↦ by
        have hfx : ⁅x, y⁆.f ⟨k + s.1, by omega⟩ = x.e ⟨0, by omega⟩ * y.f ⟨s.1, by omega⟩ := by
          rw [bracket_f, dite_eq_left (by dsimp; omega)]
          exact congrArg (fun z ↦ x.e ⟨0, by omega⟩ * y.f z) (Fin.ext (by simp))
        rw [hfx]
        by_cases hs0 : s = ⟨0, hk⟩
        · subst hs0; rw [botRightBlock_colZero]; simp only [↓reduceIte]
          change α * (topBlock a b d₁ ⟨t.1 - k, by omega⟩ ⟨0, hk⟩ - b ⟨t.1 - k, by omega⟩) *
              (x.e ⟨0, by omega⟩ * y.f ⟨0, by omega⟩) = _
          ring
        · have hspos : 0 < s.1 := Nat.pos_of_ne_zero fun h ↦ hs0 (Fin.ext h)
          rw [botRightBlock_of_colPos _ _ _ _ hspos, ite_eq_right hs0, sub_zero]
          change α * topBlock a b d₁ ⟨t.1 - k, by omega⟩ s *
              (x.e ⟨0, by omega⟩ * y.f ⟨s.1, by omega⟩) = _
          ring
      rw [Finset.sum_congr rfl (fun s _ ↦ hbr_f s), Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
      rw [autLinearMap_f, dite_eq_left (by dsimp; omega)]
      change α * b ⟨t.1 - k, by omega⟩ *
            (x.e ⟨0, by omega⟩ * (y.e ⟨0, by omega⟩ + y.f ⟨0, by omega⟩)) + _ =
        α * x.e ⟨0, by omega⟩ *
          (b ⟨t.1 - k, by omega⟩ * y.e ⟨0, by omega⟩ +
            ∑ s : Fin k, topBlock a b d₁ ⟨t.1 - k, by omega⟩ s * y.f ⟨s.1, by omega⟩)
      ring
    · rw [bracket_f, dite_eq_right htk, autLinearMap_f, dite_eq_left (by omega)]
      have he0 : ⁅x, y⁆.e ⟨0, by omega⟩ = 0 := by
        rw [bracket_e, dite_eq_right (by dsimp; omega)]
      have hlow : (∑ s : Fin k,
          topBlock a b d₁ ⟨t.1, by omega⟩ s * ⁅x, y⁆.f ⟨s.1, by omega⟩) = 0 := by
        apply Finset.sum_eq_zero; intro s _
        rw [bracket_f, dite_eq_right (by dsimp; omega), mul_zero]
      rw [he0, mul_zero, hlow, add_zero]

end LinearMapDef

section FieldAut

variable {K : Type u} {m k : ℕ} [Field K] [Fact (4 ≤ m)] [Fact (1 ≤ k)]

/-- Over a field `K`, `autLinearMap a b c d₁ d₂` is bijective when `a 0 ≠ 0`,
`a 0 + b 0 ≠ 0`, and the `(k - 1) × (k - 1)` minor `d₁(_, _ + 1)` is invertible. -/
theorem autLinearMap_bijective (a : Fin m → K) (b : Fin (2 * k) → K) (c : Fin k → K)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) K) (d₂ : Matrix (Fin k) (Fin k) K)
    (ha : a ⟨0, by have := four_le_m (m := m); omega⟩ ≠ 0)
    (hab : a ⟨0, by have := four_le_m (m := m); omega⟩ +
      b ⟨0, by have := one_le_k (k := k); omega⟩ ≠ 0)
    (hd : IsUnit (Matrix.of fun r s : Fin (k - 1) ↦
      d₁ r ⟨s.1 + 1, by have := one_le_k (k := k); omega⟩)) :
    Function.Bijective (autLinearMap a b c d₁ d₂) := by
  have hm := four_le_m (m := m)
  have hk := one_le_k (k := k)
  let D : Matrix (Fin (k - 1)) (Fin (k - 1)) K :=
    Matrix.of fun r s ↦ d₁ r ⟨s.1 + 1, by omega⟩
  obtain ⟨u, hu⟩ := hd
  have hinj : Function.Injective (autLinearMap a b c d₁ d₂) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hxe_lt : ∀ t : ℕ, (ht : t < m - 1) → x.e ⟨t, by omega⟩ = 0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht
        have he := congrFun (congrArg Mu2.e hx) ⟨t, by omega⟩
        rw [autLinearMap_e, zero_e, Pi.zero_apply, ite_eq_right (by dsimp; omega), add_zero] at he
        rw [Finset.sum_eq_single ⟨t, by omega⟩
          (fun i _ hi ↦ by
            by_cases hle : i.1 ≤ (⟨t, by omega⟩ : Fin m).1
            · rw [show x.e i = 0 from ih i.1 (Nat.lt_of_le_of_ne hle fun h ↦ hi (Fin.ext h))
                (by omega), mul_zero]
            · rw [ite_eq_right hle, zero_mul])
          (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left le_rfl] at he
        simp only [Nat.sub_self, mul_eq_zero, pow_eq_zero_iff'] at he
        rcases he with ((⟨h0, _⟩ | ha0) | hxe)
        · exact absurd h0 hab
        · exact absurd ha0 ha
        · exact hxe
    have hxe0 : x.e ⟨0, by omega⟩ = 0 := hxe_lt 0 (by omega)
    have hxe1 : x.e ⟨1, by omega⟩ = 0 := hxe_lt 1 (by omega)
    have hxf0 : x.f ⟨0, by omega⟩ = 0 := by
      have hf0 := congrFun (congrArg Mu2.f hx) ⟨0, by omega⟩
      rw [autLinearMap_f_zero, hxe0, mul_zero, zero_add, zero_f, Pi.zero_apply,
        mul_eq_zero] at hf0
      exact hf0.resolve_left hab
    let v₁ : Fin (k - 1) → K := fun s ↦ x.f ⟨s.1 + 1, by omega⟩
    have hv₁_mul : D *ᵥ v₁ = 0 := by
      ext r
      have hfr := congrFun (congrArg Mu2.f hx) ⟨r.1 + 1, by omega⟩
      rw [autLinearMap_f, dite_eq_left (by dsimp; omega), hxe0, mul_zero, zero_add,
        zero_f, Pi.zero_apply,
        sum_fin_succ_sub hk (fun s ↦ topBlock a b d₁ ⟨r.1 + 1, by omega⟩ s *
          x.f ⟨s.1, by omega⟩)] at hfr
      have h0 : x.f ⟨(⟨0, hk⟩ : Fin k).1, by omega⟩ = 0 := hxf0
      rw [h0, mul_zero, zero_add] at hfr
      have hsum : (∑ s : Fin (k - 1),
          topBlock a b d₁ ⟨r.1 + 1, by omega⟩ ⟨s.1 + 1, by omega⟩ * v₁ s) = (D *ᵥ v₁) r := by
        simp only [Matrix.mulVec, dotProduct, D, Matrix.of_apply]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [topBlock_of_pos _ _ _ (by dsimp; omega)]
        rw [show (⟨(⟨r.1 + 1, by have := r.2; omega⟩ : Fin k).1 - 1,
            by have := r.2; omega⟩ : Fin (k - 1)) = r from Fin.ext (by simp)]
      rwa [← hsum]
    have hv₁ : v₁ = 0 := by
      have hinv := congrArg ((↑u⁻¹ : Matrix (Fin (k - 1)) (Fin (k - 1)) K) *ᵥ ·) hv₁_mul
      simpa [D, ← hu, Matrix.mulVec_mulVec] using hinv
    have hxf_lt : ∀ s : Fin k, x.f ⟨s.1, by omega⟩ = 0 := fun s ↦ by
      by_cases hs0 : s.1 = 0
      · exact (congrArg x.f (Fin.ext hs0)).trans hxf0
      · exact (congrArg x.f (Fin.ext (by dsimp; omega))).trans (congrFun hv₁ ⟨s.1 - 1, by omega⟩)
    have hxe_last : x.e ⟨m - 1, by omega⟩ = 0 := by
      have hm1 := congrFun (congrArg Mu2.e hx) ⟨m - 1, by omega⟩
      have hcsum : (∑ s : Fin k, c s * x.f ⟨s.1, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by rw [hxf_lt s, mul_zero]
      rw [autLinearMap_e, zero_e, Pi.zero_apply, ite_eq_left rfl, hcsum, add_zero] at hm1
      rw [Finset.sum_eq_single ⟨m - 1, by omega⟩
        (fun i _ hi ↦ by
          have hlt : i.1 < m - 1 := Nat.lt_of_le_of_ne (by omega) fun h ↦ hi (Fin.ext h)
          rw [show x.e i = 0 from hxe_lt i.1 hlt, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left le_rfl] at hm1
      simp only [Nat.sub_self, mul_eq_zero, pow_eq_zero_iff'] at hm1
      rcases hm1 with ((⟨h0, _⟩ | ha0) | hxe)
      · exact absurd h0 hab
      · exact absurd ha0 ha
      · exact hxe
    have hxe_all : ∀ i : Fin m, x.e i = 0 := fun i ↦
      if hi : i.1 < m - 1 then hxe_lt i.1 hi
      else (congrArg x.e (Fin.ext (by dsimp; omega))).trans hxe_last
    have hxfk : x.f ⟨k, by omega⟩ = 0 := by
      have hfk := congrFun (congrArg Mu2.f hx) ⟨k, by omega⟩
      have hlow : (∑ s : Fin k, d₂ ⟨(⟨k, by omega⟩ : Fin (2 * k)).1 - k, by omega⟩ s *
          x.f ⟨s.1, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by rw [hxf_lt s, mul_zero]
      rw [autLinearMap_f, dite_eq_right (by dsimp; omega), hxe0, hxe1] at hfk
      simp only [mul_zero, zero_add, hlow, add_zero, zero_f, Pi.zero_apply] at hfk
      rw [sum_fin_succ_sub hk (fun s ↦
        botRightBlock a b d₁ ⟨(⟨k, by omega⟩ : Fin (2 * k)).1 - k, by omega⟩ s *
          x.f ⟨k + s.1, by omega⟩)] at hfk
      have hk0 : (⟨(⟨k, by omega⟩ : Fin (2 * k)).1 - k, by omega⟩ : Fin k) = ⟨0, hk⟩ :=
        Fin.ext (by simp)
      have htail : (∑ s : Fin (k - 1),
          botRightBlock a b d₁ ⟨(⟨k, by omega⟩ : Fin (2 * k)).1 - k, by omega⟩
            ⟨s.1 + 1, by omega⟩ * x.f ⟨k + (s.1 + 1), by omega⟩) = 0 := by
        apply Finset.sum_eq_zero; intro s _
        rw [hk0, botRightBlock_of_colPos _ _ _ _ (by dsimp; omega),
          topBlock_zero_of_pos _ _ _ (by dsimp; omega), mul_zero, zero_mul]
      rw [htail, add_zero, hk0, botRightBlock_colZero, topBlock_zero_zero,
        add_sub_cancel_right] at hfk
      simp only [Nat.add_zero, mul_eq_zero] at hfk
      rcases hfk with (h0 | h0) | hval
      · exact absurd h0 ha
      · exact absurd h0 ha
      · exact hval
    let v₂ : Fin (k - 1) → K := fun s ↦ x.f ⟨k + s.1 + 1, by omega⟩
    have hv₂_mul : D *ᵥ v₂ = 0 := by
      ext r
      have hfr := congrFun (congrArg Mu2.f hx) ⟨k + r.1 + 1, by omega⟩
      have hlow : (∑ s : Fin k,
          d₂ ⟨(⟨k + r.1 + 1, by omega⟩ : Fin (2 * k)).1 - k, by omega⟩ s *
            x.f ⟨s.1, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by rw [hxf_lt s, mul_zero]
      rw [autLinearMap_f, dite_eq_right (by dsimp; omega), hxe0, hxe1] at hfr
      simp only [mul_zero, zero_add, hlow, add_zero, zero_f, Pi.zero_apply] at hfr
      rw [sum_fin_succ_sub hk (fun s ↦
        botRightBlock a b d₁ ⟨(⟨k + r.1 + 1, by omega⟩ : Fin (2 * k)).1 - k, by omega⟩ s *
          x.f ⟨k + s.1, by omega⟩)] at hfr
      have h0 : x.f ⟨k + (⟨0, hk⟩ : Fin k).1, by omega⟩ = 0 := by
        simpa [Nat.add_zero] using hxfk
      rw [h0, mul_zero, zero_add] at hfr
      have hsum : (∑ s : Fin (k - 1),
          botRightBlock a b d₁ ⟨(⟨k + r.1 + 1, by omega⟩ : Fin (2 * k)).1 - k, by omega⟩
            ⟨s.1 + 1, by omega⟩ * x.f ⟨k + (s.1 + 1), by omega⟩) =
          a ⟨0, by omega⟩ * (D *ᵥ v₂) r := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, D, Matrix.of_apply, v₂]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [botRightBlock_of_colPos _ _ _ _ (by dsimp; omega),
          topBlock_of_pos _ _ _ (by dsimp; omega)]
        have hr_eq : (⟨(⟨k + r.1 + 1, by omega⟩ : Fin (2 * k)).1 - k - 1, by dsimp; omega⟩ :
            Fin (k - 1)) = r := Fin.ext (by simp; omega)
        have hf_eq : (⟨k + (s.1 + 1), by omega⟩ : Fin (2 * k)) = ⟨k + s.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hr_eq, hf_eq]; ring
      rw [hsum, mul_eq_zero] at hfr
      exact hfr.resolve_left ha
    have hv₂ : v₂ = 0 := by
      have hinv := congrArg ((↑u⁻¹ : Matrix (Fin (k - 1)) (Fin (k - 1)) K) *ᵥ ·) hv₂_mul
      simpa [D, ← hu, Matrix.mulVec_mulVec] using hinv
    have hxf_ge : ∀ s : Fin k, x.f ⟨k + s.1, by omega⟩ = 0 := fun s ↦ by
      by_cases hs0 : s.1 = 0
      · exact (congrArg x.f (Fin.ext (by dsimp; omega))).trans hxfk
      · exact (congrArg x.f (Fin.ext (by dsimp; omega))).trans
          (congrFun hv₂ ⟨s.1 - 1, by omega⟩)
    ext t
    · exact hxe_all t
    · by_cases htk : t.1 < k
      · exact hxf_lt ⟨t.1, htk⟩
      · exact (congrArg x.f (Fin.ext (by dsimp; omega))).trans (hxf_ge ⟨t.1 - k, by omega⟩)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Automorphism of `Mu2 K m k` constructed from `(a, b, c, d₁, d₂)` satisfying the
nondegeneracy conditions. -/
noncomputable def autEquiv (a : Fin m → K) (b : Fin (2 * k) → K) (c : Fin k → K)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) K) (d₂ : Matrix (Fin k) (Fin k) K)
    (ha : a ⟨0, by have := four_le_m (m := m); omega⟩ ≠ 0)
    (hab : a ⟨0, by have := four_le_m (m := m); omega⟩ +
      b ⟨0, by have := one_le_k (k := k); omega⟩ ≠ 0)
    (hd : IsUnit (Matrix.of fun r s : Fin (k - 1) ↦
      d₁ r ⟨s.1 + 1, by have := one_le_k (k := k); omega⟩)) :
    RightLeibnizEquiv K (Mu2 K m k) (Mu2 K m k) :=
  RightLeibnizEquiv.ofBijective
    ⟨autLinearMap a b c d₁ d₂, autLinearMap_map_lie a b c d₁ d₂⟩
    (autLinearMap_bijective a b c d₁ d₂ ha hab hd)

@[simp] theorem autEquiv_apply (a : Fin m → K) (b : Fin (2 * k) → K) (c : Fin k → K)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) K) (d₂ : Matrix (Fin k) (Fin k) K)
    (ha : a ⟨0, by have := four_le_m (m := m); omega⟩ ≠ 0)
    (hab : a ⟨0, by have := four_le_m (m := m); omega⟩ +
      b ⟨0, by have := one_le_k (k := k); omega⟩ ≠ 0)
    (hd : IsUnit (Matrix.of fun r s : Fin (k - 1) ↦
      d₁ r ⟨s.1 + 1, by have := one_le_k (k := k); omega⟩))
    (x : Mu2 K m k) :
    autEquiv a b c d₁ d₂ ha hab hd x = autLinearMap a b c d₁ d₂ x := by rfl

@[simp] theorem toLinearMap_autEquiv (a : Fin m → K) (b : Fin (2 * k) → K) (c : Fin k → K)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) K) (d₂ : Matrix (Fin k) (Fin k) K)
    (ha : a ⟨0, by have := four_le_m (m := m); omega⟩ ≠ 0)
    (hab : a ⟨0, by have := four_le_m (m := m); omega⟩ +
      b ⟨0, by have := one_le_k (k := k); omega⟩ ≠ 0)
    (hd : IsUnit (Matrix.of fun r s : Fin (k - 1) ↦
      d₁ r ⟨s.1 + 1, by have := one_le_k (k := k); omega⟩)) :
    ((autEquiv a b c d₁ d₂ ha hab hd : Mu2 K m k ≃ₗ[K] Mu2 K m k) :
        Mu2 K m k →ₗ[K] Mu2 K m k) =
      autLinearMap a b c d₁ d₂ :=
  LinearMap.ext fun x ↦ autEquiv_apply a b c d₁ d₂ ha hab hd x

/-- Matrix of `autEquiv a b c d₁ d₂ ha hab hd` in the canonical basis `Mu2.basis`. -/
theorem toMatrix_autEquiv (a : Fin m → K) (b : Fin (2 * k) → K) (c : Fin k → K)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) K) (d₂ : Matrix (Fin k) (Fin k) K)
    (ha : a ⟨0, by have := four_le_m (m := m); omega⟩ ≠ 0)
    (hab : a ⟨0, by have := four_le_m (m := m); omega⟩ +
      b ⟨0, by have := one_le_k (k := k); omega⟩ ≠ 0)
    (hd : IsUnit (Matrix.of fun r s : Fin (k - 1) ↦
      d₁ r ⟨s.1 + 1, by have := one_le_k (k := k); omega⟩)) :
    LinearMap.toMatrix (basis (R := K) (m := m) (k := k))
        (basis (R := K) (m := m) (k := k))
        ((autEquiv a b c d₁ d₂ ha hab hd : Mu2 K m k ≃ₗ[K] Mu2 K m k) :
          Mu2 K m k →ₗ[K] Mu2 K m k) =
      autMatrix a b c d₁ d₂ := by
  rw [toLinearMap_autEquiv, toMatrix_autLinearMap]

private theorem equiv_params_spec (φ : RightLeibnizEquiv K (Mu2 K m k) (Mu2 K m k)) :
    (φ (eVec ⟨0, by have := four_le_m (m := m); omega⟩)).e
        ⟨0, by have := four_le_m (m := m); omega⟩ ≠ 0 ∧
      ((φ (eVec ⟨0, by have := four_le_m (m := m); omega⟩)).e
          ⟨0, by have := four_le_m (m := m); omega⟩ +
        (φ (eVec ⟨0, by have := four_le_m (m := m); omega⟩)).f
          ⟨0, by have := one_le_k (k := k); omega⟩ ≠ 0) ∧
      IsUnit (Matrix.of fun r s : Fin (k - 1) ↦
        (φ (fVec ⟨s.1 + 1, by have := one_le_k (k := k); omega⟩)).f
          ⟨r.1 + 1, by have := one_le_k (k := k); omega⟩) ∧
      ((φ : Mu2 K m k ≃ₗ[K] Mu2 K m k) : Mu2 K m k →ₗ[K] Mu2 K m k) =
        autLinearMap
          (fun j ↦ (φ (eVec ⟨0, by have := four_le_m (m := m); omega⟩)).e j)
          (fun r ↦ (φ (eVec ⟨0, by have := four_le_m (m := m); omega⟩)).f r)
          (fun s ↦ (φ (fVec ⟨s.1, by have := one_le_k (k := k); omega⟩)).e
            ⟨m - 1, by have := four_le_m (m := m); omega⟩)
          (Matrix.of fun r s ↦
            (φ (fVec ⟨s.1, by have := one_le_k (k := k); omega⟩)).f
              ⟨r.1 + 1, by have := one_le_k (k := k); omega⟩)
          (Matrix.of fun r s ↦
            (φ (fVec ⟨s.1, by have := one_le_k (k := k); omega⟩)).f ⟨k + r.1, by omega⟩) := by
  have hm := four_le_m (m := m)
  have hk := one_le_k (k := k)
  let a : Fin m → K := fun j ↦ (φ (eVec ⟨0, by omega⟩)).e j
  let b : Fin (2 * k) → K := fun r ↦ (φ (eVec ⟨0, by omega⟩)).f r
  let c : Fin k → K := fun s ↦ (φ (fVec ⟨s.1, by omega⟩)).e ⟨m - 1, by omega⟩
  let d₁ : Matrix (Fin (k - 1)) (Fin k) K :=
    Matrix.of fun r s ↦ (φ (fVec ⟨s.1, by omega⟩)).f ⟨r.1 + 1, by omega⟩
  let d₂ : Matrix (Fin k) (Fin k) K :=
    Matrix.of fun r s ↦ (φ (fVec ⟨s.1, by omega⟩)).f ⟨k + r.1, by omega⟩
  have he0 : φ (eVec ⟨0, by omega⟩) = autLinearMap a b c d₁ d₂ (eVec ⟨0, by omega⟩) := by
    rw [autLinearMap_eVec]; ext j <;> simp [a, b]
  have he_all : ∀ i : ℕ, (hi : i < m) →
      φ (eVec ⟨i, hi⟩) = autLinearMap a b c d₁ d₂ (eVec ⟨i, hi⟩) := by
    intro i
    induction i with
    | zero => intro _; exact he0
    | succ i ih =>
      intro hi
      rw [(bracket_eVec_eZero (R := K) (m := m) (k := k) hi).symm,
        φ.map_lie, ih (by omega), he0, ← autLinearMap_map_lie]
  have hab : a ⟨0, by omega⟩ + b ⟨0, by omega⟩ ≠ 0 := by
    intro h0
    have he2 : φ (eVec ⟨2, by omega⟩) = 0 := by
      rw [he_all 2 (by omega), autLinearMap_eVec]
      ext t <;> simp [h0]
    have hcontra := congrFun (congrArg Mu2.e (φ.injective (he2.trans (map_zero φ).symm)))
      ⟨2, by omega⟩
    simp at hcontra
  have ha0 : a ⟨0, by omega⟩ ≠ 0 := by
    intro h0
    have hem : φ (eVec ⟨m - 1, by omega⟩) = 0 := by
      rw [he_all (m - 1) (by omega), autLinearMap_eVec]
      ext t
      · simp only [zero_e, Pi.zero_apply]
        split_ifs with ht
        · have ht_eq : t.1 = m - 1 := by have := t.2; omega
          have hidx : (⟨t.1 - (m - 1), by omega⟩ : Fin m) = ⟨0, by omega⟩ :=
            Fin.ext (by simp [ht_eq])
          rw [hidx, h0, mul_zero]
        · rfl
      · simp [show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega]
    have hcontra := congrFun (congrArg Mu2.e (φ.injective (hem.trans (map_zero φ).symm)))
      ⟨m - 1, by omega⟩
    simp at hcontra
  have hf_lt : ∀ s : Fin k,
      φ (fVec ⟨s.1, by omega⟩) = autLinearMap a b c d₁ d₂ (fVec ⟨s.1, by omega⟩) := by
    intro s
    have hfe0 : (⁅fVec (R := K) (m := m) (k := k) ⟨s.1, by omega⟩,
        eVec (R := K) (m := m) (k := k) ⟨0, by omega⟩⁆ : Mu2 K m k) = 0 := by
      ext t <;> simp
    have hlie0 := congrArg φ hfe0
    rw [φ.map_lie, map_zero] at hlie0
    have hfe_zero : ∀ j : Fin m, j.1 < m - 1 → (φ (fVec ⟨s.1, by omega⟩)).e j = 0 := by
      intro j hj
      have hc := congrFun (congrArg Mu2.e hlie0) ⟨j.1 + 1, by omega⟩
      rw [bracket_e, dite_eq_left (by simp), zero_e, Pi.zero_apply,
        show (⟨j.1 + 1 - 1, by omega⟩ : Fin m) = j from Fin.ext (by simp),
        mul_eq_zero] at hc
      exact hc.resolve_right hab
    have hfs0 : (φ (fVec ⟨s.1, by omega⟩)).e ⟨0, by omega⟩ = 0 :=
      hfe_zero ⟨0, by omega⟩ (by dsimp; omega)
    have he11 : (φ (eVec ⟨1, by omega⟩)).e ⟨1, by omega⟩ =
        (a ⟨0, by omega⟩ + b ⟨0, by omega⟩) * a ⟨0, by omega⟩ := by
      rw [he_all 1 (by omega), autLinearMap_eVec]; simp [a, b]
    have hprod_ne : (φ (eVec ⟨1, by omega⟩)).e ⟨1, by omega⟩ ≠ 0 := by
      rw [he11]; exact mul_ne_zero hab ha0
    have hff0 : (φ (fVec ⟨s.1, by omega⟩)).f ⟨0, by omega⟩ =
        if s.1 = 0 then a ⟨0, by omega⟩ + b ⟨0, by omega⟩ else 0 := by
      by_cases hs0 : s.1 = 0
      · have hs_eq : (⟨s.1, by omega⟩ : Fin (2 * k)) = ⟨0, by omega⟩ := Fin.ext hs0
        have hmap := congrArg φ (bracket_eVec_fZero_of_pos (R := K) (m := m) (k := k)
          (i := 1) (by omega) (by omega))
        rw [φ.map_lie, he_all 2 (by omega), autLinearMap_eVec] at hmap
        have he2 := congrFun (congrArg Mu2.e hmap) ⟨2, by omega⟩
        rw [bracket_e, dite_eq_left (by dsimp; omega),
          show (φ (fVec ⟨0, by omega⟩)).e ⟨0, by omega⟩ = 0 from hs_eq ▸ hfs0, zero_add,
          show (⟨2 - 1, by omega⟩ : Fin m) = ⟨1, by omega⟩ from Fin.ext (by simp)] at he2
        simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_two] at he2
        have heq : (φ (eVec ⟨1, by omega⟩)).e ⟨1, by omega⟩ *
            (φ (fVec ⟨0, by omega⟩)).f ⟨0, by omega⟩ =
            (φ (eVec ⟨1, by omega⟩)).e ⟨1, by omega⟩ * (a ⟨0, by omega⟩ + b ⟨0, by omega⟩) := by
          rw [he2, he11]; ring
        rw [ite_eq_left hs0, hs_eq]
        exact mul_left_cancel₀ hprod_ne heq
      · have hbr : (⁅eVec (R := K) (m := m) (k := k) ⟨1, by omega⟩,
            fVec (R := K) (m := m) (k := k) ⟨s.1, by omega⟩⁆ : Mu2 K m k) = 0 := by
          ext t <;> simp [Ne.symm hs0]
        have hmap := congrArg φ hbr
        rw [φ.map_lie, map_zero] at hmap
        have he2 := congrFun (congrArg Mu2.e hmap) ⟨2, by omega⟩
        rw [bracket_e, dite_eq_left (by dsimp; omega), hfs0, zero_add, zero_e, Pi.zero_apply,
          show (⟨2 - 1, by omega⟩ : Fin m) = ⟨1, by omega⟩ from Fin.ext (by simp),
          mul_eq_zero] at he2
        rw [ite_eq_right hs0]
        exact he2.resolve_left hprod_ne
    rw [autLinearMap_fVec]
    ext t
    · by_cases htm : t.1 = m - 1
      · rw [show t = ⟨m - 1, by omega⟩ from Fin.ext htm]; simp [c, s.2]
      · simp [hfe_zero t (by have := t.2; omega), htm, s.2]
    · by_cases htk : t.1 < k
      · simp only [htk, ↓reduceDIte, s.2]
        by_cases ht0 : t.1 = 0
        · have ht_k : (⟨t.1, htk⟩ : Fin k) = ⟨0, hk⟩ := Fin.ext ht0
          have ht_2k : t = ⟨0, by omega⟩ := Fin.ext ht0
          rw [ht_k]; clear ht_k
          rw [ht_2k, hff0]
          by_cases hs0 : s.1 = 0
          · rw [ite_eq_left hs0, show (⟨s.1, s.2⟩ : Fin k) = ⟨0, hk⟩ from Fin.ext hs0,
              topBlock_zero_zero]
          · rw [ite_eq_right hs0, topBlock_zero_of_pos _ _ _ (Nat.pos_of_ne_zero hs0)]
        · rw [topBlock_of_pos _ _ _ (show 0 < (⟨t.1, htk⟩ : Fin k).1 by dsimp; omega)]
          simp [d₁, show t.1 - 1 + 1 = t.1 by omega]
      · simp [htk, s.2, d₂, show k + (t.1 - k) = t.1 by omega]
  have hf_all : ∀ s : Fin (2 * k),
      φ (fVec s) = autLinearMap a b c d₁ d₂ (fVec s) := by
    intro s
    by_cases hsk : s.1 < k
    · exact hf_lt ⟨s.1, hsk⟩
    · by_cases hsk0 : s.1 = k
      · have hk2 : k < 2 * k := by omega
        have hs_eq : fVec (R := K) (m := m) (k := k) s =
            ⁅eVec (R := K) (m := m) (k := k) ⟨0, by omega⟩,
              fVec (R := K) (m := m) (k := k) ⟨0, by omega⟩⁆ -
            eVec ⟨1, by omega⟩ := by
          have hs_val : s = ⟨k, hk2⟩ := Fin.ext hsk0
          exact (congrArg fVec hs_val).trans (by rw [bracket_eZero_fZero]; abel)
        rw [hs_eq, map_sub, φ.map_lie, he0, he_all 1 (by omega), hf_lt ⟨0, hk⟩,
          ← autLinearMap_map_lie, ← map_sub]
      · have hs_eq : fVec (R := K) (m := m) (k := k) s =
            ⁅eVec (R := K) (m := m) (k := k) ⟨0, by omega⟩,
              fVec (R := K) (m := m) (k := k) ⟨s.1 - k, by omega⟩⁆ := by
          rw [bracket_eZero_fVec_of_pos (R := K) (m := m) (k := k)
            (by omega) (by omega)]
          congr 1; exact Fin.ext (by simp; omega)
        rw [hs_eq, φ.map_lie, he0, hf_lt ⟨s.1 - k, by omega⟩, ← autLinearMap_map_lie]
  have hlin : ((φ : Mu2 K m k ≃ₗ[K] Mu2 K m k) : Mu2 K m k →ₗ[K] Mu2 K m k) =
      autLinearMap a b c d₁ d₂ := by
    apply (basis (R := K) (m := m) (k := k)).ext
    rintro (i | s)
    · simp only [basis_inl, LinearEquiv.coe_coe, RightLeibnizEquiv.coe_toLinearEquiv]
      exact he_all i.1 i.2
    · simp only [basis_inr, LinearEquiv.coe_coe, RightLeibnizEquiv.coe_toLinearEquiv]
      exact hf_all s
  have hd : IsUnit (Matrix.of fun r s : Fin (k - 1) ↦ d₁ r ⟨s.1 + 1, by omega⟩) := by
    let D : Matrix (Fin (k - 1)) (Fin (k - 1)) K :=
      Matrix.of fun r s ↦ d₁ r ⟨s.1 + 1, by omega⟩
    change IsUnit D
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro v₁ v₂ hv
    have hv_sub : D *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
    let y : Mu2 K m k := ∑ s : Fin (k - 1), (v₁ s - v₂ s) • fVec ⟨k + s.1 + 1, by omega⟩
    have hy0 : φ y = 0 := by
      change ((φ : Mu2 K m k ≃ₗ[K] Mu2 K m k) : Mu2 K m k →ₗ[K] Mu2 K m k) y = 0
      rw [hlin, map_sum]
      ext t
      · simp only [sum_e, zero_e, Pi.zero_apply]
        exact Finset.sum_eq_zero fun s _ ↦ by
          simp [autLinearMap_fVec, show ¬ k + s.1 + 1 < k by omega]
      · simp only [sum_f, zero_f, Pi.zero_apply]
        by_cases htk : t.1 < k
        · exact Finset.sum_eq_zero fun s _ ↦ by
            simp [autLinearMap_fVec, htk, show ¬ k + s.1 + 1 < k by omega]
        · have hnot : ∀ s : Fin (k - 1),
              ¬ (⟨k + s.1 + 1, by omega⟩ : Fin (2 * k)).1 < k := fun s ↦ by simp; omega
          by_cases htk0 : t.1 = k
          · exact Finset.sum_eq_zero fun s _ ↦ by
              simp only [map_smul, smul_f, Pi.smul_apply, smul_eq_mul, autLinearMap_fVec,
                htk, hnot s, ↓reduceDIte]
              have h0 : (⟨t.1 - k, by omega⟩ : Fin k) = ⟨0, hk⟩ := Fin.ext (by simp [htk0])
              have hspos : 0 < (⟨k + s.1 + 1 - k, by omega⟩ : Fin k).1 := by simp
              rw [h0, botRightBlock_of_colPos _ _ _ _ hspos,
                topBlock_zero_of_pos _ _ _ hspos, mul_zero, mul_zero]
          · have hdot := congrFun hv_sub ⟨t.1 - k - 1, by omega⟩
            simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Pi.sub_apply, D,
              Matrix.of_apply] at hdot
            simp_rw [map_smul, smul_f, Pi.smul_apply, smul_eq_mul]
            calc
              (∑ s : Fin (k - 1), (v₁ s - v₂ s) *
                  (autLinearMap a b c d₁ d₂ (fVec ⟨k + s.1 + 1, by omega⟩)).f t) =
                a ⟨0, by omega⟩ * ∑ s : Fin (k - 1),
                  d₁ ⟨t.1 - k - 1, by omega⟩ ⟨s.1 + 1, by omega⟩ * (v₁ s - v₂ s) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                simp only [autLinearMap_fVec, htk, hnot s, ↓reduceDIte]
                have hspos : 0 < (⟨k + s.1 + 1 - k, by omega⟩ : Fin k).1 := by simp
                rw [botRightBlock_of_colPos _ _ _ _ hspos,
                  topBlock_of_pos _ _ _ (by dsimp; omega)]
                have hs_eq : (⟨(⟨k + s.1 + 1, by omega⟩ : Fin (2 * k)).1 - k, by omega⟩ :
                    Fin k) = ⟨s.1 + 1, by omega⟩ := Fin.ext (by simp; omega)
                rw [hs_eq]; ring
              _ = a ⟨0, by omega⟩ * 0 := by rw [hdot]
              _ = 0 := mul_zero _
    have hy_zero : y = 0 := φ.injective (hy0.trans (map_zero φ).symm)
    ext s
    have hcoord := congrFun (congrArg Mu2.f hy_zero) ⟨k + s.1 + 1, by omega⟩
    rw [sum_f, zero_f, Pi.zero_apply, Finset.sum_eq_single s] at hcoord
    · simp only [smul_f, fVec_f, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
        at hcoord
      exact sub_eq_zero.mp hcoord
    · intro t _ ht
      have hne : (⟨k + t.1 + 1, by omega⟩ : Fin (2 * k)) ≠ ⟨k + s.1 + 1, by omega⟩ := fun h ↦
        ht (Fin.ext (by have hval : k + t.1 + 1 = k + s.1 + 1 := congrArg Fin.val h; omega))
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  exact ⟨ha0, hab, hd, hlin⟩

/-- Proposition 2: every automorphism of `Mu2 K m k` has matrix
`autMatrix a b c d₁ d₂` with `a 0 ≠ 0`, `a 0 + b 0 ≠ 0`, and `IsUnit d₁(_, _ + 1)`. -/
theorem exists_autMatrix_of_equiv (φ : RightLeibnizEquiv K (Mu2 K m k) (Mu2 K m k)) :
    ∃ (a : Fin m → K) (b : Fin (2 * k) → K) (c : Fin k → K)
      (d₁ : Matrix (Fin (k - 1)) (Fin k) K) (d₂ : Matrix (Fin k) (Fin k) K),
      a ⟨0, by have := four_le_m (m := m); omega⟩ ≠ 0 ∧
      a ⟨0, by have := four_le_m (m := m); omega⟩ +
        b ⟨0, by have := one_le_k (k := k); omega⟩ ≠ 0 ∧
      IsUnit (Matrix.of fun r s : Fin (k - 1) ↦
        d₁ r ⟨s.1 + 1, by have := one_le_k (k := k); omega⟩) ∧
      LinearMap.toMatrix (basis (R := K) (m := m) (k := k))
          (basis (R := K) (m := m) (k := k))
          ((φ : Mu2 K m k ≃ₗ[K] Mu2 K m k) : Mu2 K m k →ₗ[K] Mu2 K m k) =
        autMatrix a b c d₁ d₂ := by
  obtain ⟨ha0, hab, hd, hlin⟩ := equiv_params_spec φ
  exact ⟨_, _, _, _, _, ha0, hab, hd, by rw [hlin, toMatrix_autLinearMap]⟩

/-- Exact characterization of matrices of automorphisms of `Mu2 K m k` in the canonical basis
`Mu2.basis`. -/
theorem toMatrix_equiv_iff
    (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) K) :
    (∃ φ : RightLeibnizEquiv K (Mu2 K m k) (Mu2 K m k),
      LinearMap.toMatrix (basis (R := K) (m := m) (k := k))
        (basis (R := K) (m := m) (k := k))
        ((φ : Mu2 K m k ≃ₗ[K] Mu2 K m k) : Mu2 K m k →ₗ[K] Mu2 K m k) = M) ↔
      ∃ (a : Fin m → K) (b : Fin (2 * k) → K) (c : Fin k → K)
        (d₁ : Matrix (Fin (k - 1)) (Fin k) K) (d₂ : Matrix (Fin k) (Fin k) K),
        a ⟨0, by have := four_le_m (m := m); omega⟩ ≠ 0 ∧
        a ⟨0, by have := four_le_m (m := m); omega⟩ +
          b ⟨0, by have := one_le_k (k := k); omega⟩ ≠ 0 ∧
        IsUnit (Matrix.of fun r s : Fin (k - 1) ↦
          d₁ r ⟨s.1 + 1, by have := one_le_k (k := k); omega⟩) ∧
        M = autMatrix a b c d₁ d₂ := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact exists_autMatrix_of_equiv φ
  · rintro ⟨a, b, c, d₁, d₂, ha, hab, hd, rfl⟩
    exact ⟨autEquiv a b c d₁ d₂ ha hab hd, toMatrix_autEquiv a b c d₁ d₂ ha hab hd⟩

/-- Canonical bijection between the invertible locus of `AutParam K m k` and the
automorphism group `RightLeibnizEquiv K (Mu2 K m k) (Mu2 K m k)` of `Mu2 K m k`. -/
noncomputable def autParamEquiv :
    {p : AutParam K m k //
      p.1 ⟨0, by have := four_le_m (m := m); omega⟩ ≠ 0 ∧
      p.1 ⟨0, by have := four_le_m (m := m); omega⟩ +
        p.2.1 ⟨0, by have := one_le_k (k := k); omega⟩ ≠ 0 ∧
      IsUnit (Matrix.of fun r s : Fin (k - 1) ↦
        p.2.2.2.1 r ⟨s.1 + 1, by have := one_le_k (k := k); omega⟩)} ≃
      RightLeibnizEquiv K (Mu2 K m k) (Mu2 K m k) where
  toFun p := autEquiv p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2.1 p.2.2.1 p.2.2.2
  invFun φ :=
    have hm := four_le_m (m := m)
    have hk := one_le_k (k := k)
    ⟨(fun j ↦ (φ (eVec ⟨0, by omega⟩)).e j,
      fun r ↦ (φ (eVec ⟨0, by omega⟩)).f r,
      fun s ↦ (φ (fVec ⟨s.1, by omega⟩)).e ⟨m - 1, by omega⟩,
      Matrix.of fun r s ↦ (φ (fVec ⟨s.1, by omega⟩)).f ⟨r.1 + 1, by omega⟩,
      Matrix.of fun r s ↦ (φ (fVec ⟨s.1, by omega⟩)).f ⟨k + r.1, by omega⟩),
     (equiv_params_spec φ).1, (equiv_params_spec φ).2.1, (equiv_params_spec φ).2.2.1⟩
  left_inv p := by
    have hm := four_le_m (m := m)
    have hk := one_le_k (k := k)
    rcases p with ⟨⟨a, b, c, d₁, d₂⟩, ha, hab, hd⟩
    have hmat : autMatrix
        (fun j ↦ (autEquiv a b c d₁ d₂ ha hab hd (eVec ⟨0, by omega⟩)).e j)
        (fun r ↦ (autEquiv a b c d₁ d₂ ha hab hd (eVec ⟨0, by omega⟩)).f r)
        (fun s ↦ (autEquiv a b c d₁ d₂ ha hab hd (fVec ⟨s.1, by omega⟩)).e ⟨m - 1, by omega⟩)
        (Matrix.of fun r s ↦
          (autEquiv a b c d₁ d₂ ha hab hd (fVec ⟨s.1, by omega⟩)).f ⟨r.1 + 1, by omega⟩)
        (Matrix.of fun r s ↦
          (autEquiv a b c d₁ d₂ ha hab hd (fVec ⟨s.1, by omega⟩)).f ⟨k + r.1, by omega⟩) =
        autMatrix a b c d₁ d₂ := by
      have h1 := (equiv_params_spec (autEquiv a b c d₁ d₂ ha hab hd)).2.2.2
      have h2 := congrArg (LinearMap.toMatrix (basis (R := K) (m := m) (k := k))
        (basis (R := K) (m := m) (k := k))) h1
      simpa [toMatrix_autEquiv] using h2.symm
    obtain ⟨ha', hb', hc', hd₁', hd₂'⟩ := autMatrix_inj hmat
    exact Subtype.ext (Prod.ext ha' (Prod.ext hb' (Prod.ext hc' (Prod.ext hd₁' hd₂'))))
  right_inv φ := by
    apply RightLeibnizEquiv.ext
    intro x
    simp only [autEquiv_apply]
    exact (LinearMap.congr_fun (equiv_params_spec φ).2.2.2 x).symm

@[simp] theorem autParamEquiv_apply
    (p : {p : AutParam K m k //
      p.1 ⟨0, by have := four_le_m (m := m); omega⟩ ≠ 0 ∧
      p.1 ⟨0, by have := four_le_m (m := m); omega⟩ +
        p.2.1 ⟨0, by have := one_le_k (k := k); omega⟩ ≠ 0 ∧
      IsUnit (Matrix.of fun r s : Fin (k - 1) ↦
        p.2.2.2.1 r ⟨s.1 + 1, by have := one_le_k (k := k); omega⟩)})
    (x : Mu2 K m k) :
    autParamEquiv p x = autLinearMap p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 x := by rfl

end FieldAut

section Dimension

/-- Dimension of the parameter space `AutParam K m k` of `Aut(μ₂)`:
`Module.finrank K (AutParam K m k) = (m + 2 * k) + 2 * k ^ 2`. -/
theorem finrank_autParam (K : Type u) [Field K] (m k : ℕ) [Fact (1 ≤ k)] :
    Module.finrank K (AutParam K m k) = (m + 2 * k) + 2 * k ^ 2 := by
  have hk : 1 ≤ k := Fact.out
  simp only [AutParam, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one]
  have hsq : (k - 1) * k + k = k * k := by
    calc
      (k - 1) * k + k = (k - 1) * k + 1 * k := by rw [one_mul]
      _ = (k - 1 + 1) * k := (add_mul (k - 1) 1 k).symm
      _ = k * k := by rw [Nat.sub_add_cancel hk]
  calc
    m + (2 * k + (k + ((k - 1) * k + k * k)))
        = m + 2 * k + (((k - 1) * k + k) + k * k) := by omega
    _ = m + 2 * k + (k * k + k * k) := by rw [hsq]
    _ = (m + 2 * k) + 2 * k ^ 2 := by ring

/-- Remark 3.4 of the source paper prints `dim Aut(μ₂) = n + 2k² + 1` (`n = m + 2k`), which
differs from the true dimension `(m + 2 * k) + 2 * k ^ 2`. -/
theorem finrank_autParam_ne_source (K : Type u) [Field K] (m k : ℕ) [Fact (1 ≤ k)] :
    Module.finrank K (AutParam K m k) ≠ (m + 2 * k) + 2 * k ^ 2 + 1 := by
  rw [finrank_autParam K m k]
  omega

end Dimension

end Mu2

end Papers.arxiv_2306_11111
