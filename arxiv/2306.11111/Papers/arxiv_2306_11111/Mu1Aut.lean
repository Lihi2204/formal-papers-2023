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

public import Papers.arxiv_2306_11111.Mu1
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Automorphisms of the Naturally Graded Non-Lie $(2k)$-Filiform Leibniz Algebra $\mu_1$

Explicit block-matrix and linear-map parametrization of the automorphism group of
$\mu_1$ ($p = 2k$, $m = n - 2k \ge 4$), proof that every such matrix preserves the bracket and is
invertible when $a_0 \neq 0$ and $\det d_1 \neq 0$, converse characterization of all
`RightLeibnizEquiv K (Mu1 K m k) (Mu1 K m k)`, bijection with the parameter locus, and dimension
of the parameter space.

## Main declarations

- `Papers.arxiv_2306_11111.Mu1.AutParam`: parameter space `(a, b, c, d₁, d₂)` for
  automorphisms of `Mu1 K m k`.
- `Papers.arxiv_2306_11111.Mu1.autMatrix`: block matrix associated to `(a, b, c, d₁, d₂)`.
- `Papers.arxiv_2306_11111.Mu1.autLinearMap`: linear endomorphism of `Mu1 R m k` realizing
  `autMatrix a b c d₁ d₂`.
- `Papers.arxiv_2306_11111.Mu1.autLinearMap_map_lie`,
  `Papers.arxiv_2306_11111.Mu1.autLinearMap_bijective`,
  `Papers.arxiv_2306_11111.Mu1.autEquiv`: bracket preservation, bijectivity, and bundled
  automorphism for `a 0 ≠ 0` and `IsUnit d₁`.
- `Papers.arxiv_2306_11111.Mu1.autMatrix_of_equiv`,
  `Papers.arxiv_2306_11111.Mu1.exists_autMatrix_of_equiv`,
  `Papers.arxiv_2306_11111.Mu1.toMatrix_autEquiv_iff`: full characterization of automorphisms of
  `Mu1 K m k` in matrix form.
- `Papers.arxiv_2306_11111.Mu1.autParamEquiv`,
  `Papers.arxiv_2306_11111.Mu1.finrank_autParam`: equivalence between valid parameters and
  `RightLeibnizEquiv K (Mu1 K m k) (Mu1 K m k)`, and parameter space dimension.

## Source correspondence

- `main.tex` (`arXiv:2306.11111`):
  - Proposition 1 (`\label{prop1}`, lines 268--293): `autMatrix`, `autEquiv`,
    `exists_autMatrix_of_equiv`, `toMatrix_autEquiv_iff`.
  - Remark 3.4 (`\label{remsec 1.4.1}`, lines 419--427) for $\mu_1$: `finrank_autParam`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2306_11111

namespace Mu1

open scoped Matrix

/-- Parameter space `(a, b, c, d₁, d₂)` for automorphisms of `Mu1 K m k`. -/
abbrev AutParam (K : Type u) (m k : ℕ) : Type u :=
  (Fin m → K) × (Fin (2 * k) → K) × (Fin k → K) ×
    Matrix (Fin k) (Fin k) K × Matrix (Fin k) (Fin k) K

section RingOps

variable {R : Type u} {m k : ℕ} [CommRing R] [Fact (4 ≤ m)]

private theorem four_le_m : 4 ≤ m := Fact.out

private theorem sum_fin_shift {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 0 < n)
    (g : Fin n → M) (h0 : g ⟨0, hn⟩ = 0) :
    (∑ i : Fin n, g i) =
      ∑ j : Fin n, if hj : j.1 + 1 < n then g ⟨j.1 + 1, hj⟩ else 0 := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Fin.sum_univ_succ, show g 0 = g ⟨0, hn⟩ from rfl, h0, zero_add, Fin.sum_univ_castSucc]
  simp [Fin.succ]

private theorem sum_mul_pi_single_lt {S : Type*} [Semiring S] {k : ℕ}
    (g : Fin k → S) (s : Fin (2 * k)) :
    (∑ t : Fin k, g t * Pi.single (M := fun _ : Fin (2 * k) ↦ S) s 1 ⟨t.1, by omega⟩) =
      if hs : s.1 < k then g ⟨s.1, hs⟩ else 0 := by
  by_cases hs : s.1 < k <;> simp only [hs, ↓reduceDIte]
  · rw [Finset.sum_eq_single ⟨s.1, hs⟩]
    · simp
    · intro t _ ht
      simp [show (⟨t.1, by omega⟩ : Fin (2 * k)) ≠ s from
        fun h ↦ ht (Fin.ext (show t.1 = s.1 from congrArg Fin.val h))]
    · simp
  · exact Finset.sum_eq_zero fun t _ ↦ by
      simp [show (⟨t.1, by omega⟩ : Fin (2 * k)) ≠ s from fun h ↦
        hs (by have hv : t.1 = s.1 := congrArg Fin.val h; rw [← hv]; exact t.2)]

private theorem sum_mul_pi_single_add {S : Type*} [Semiring S] {k : ℕ}
    (g : Fin k → S) (s : Fin (2 * k)) :
    (∑ t : Fin k, g t * Pi.single (M := fun _ : Fin (2 * k) ↦ S) s 1 ⟨k + t.1, by omega⟩) =
      if hs : k ≤ s.1 then g ⟨s.1 - k, by omega⟩ else 0 := by
  by_cases hs : k ≤ s.1 <;> simp only [hs, ↓reduceDIte]
  · rw [Finset.sum_eq_single ⟨s.1 - k, by omega⟩]
    · simp [show (⟨k + (s.1 - k), by omega⟩ : Fin (2 * k)) = s from Fin.ext (by simp; omega)]
    · intro t _ ht
      simp [show (⟨k + t.1, by omega⟩ : Fin (2 * k)) ≠ s from fun h ↦
        ht (Fin.ext (show t.1 = s.1 - k by have hv : k + t.1 = s.1 := congrArg Fin.val h; omega))]
    · simp
  · exact Finset.sum_eq_zero fun t _ ↦ by
      simp [show (⟨k + t.1, by omega⟩ : Fin (2 * k)) ≠ s from fun h ↦
        hs (by have hv : k + t.1 = s.1 := congrArg Fin.val h; omega)]

/-- Block matrix of an endomorphism of `Mu1 R m k` for parameters `(a, b, c, d₁, d₂)`. -/
def autMatrix (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ d₂ : Matrix (Fin k) (Fin k) R) :
    Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R :=
  Matrix.fromBlocks
    (Matrix.of fun j i ↦
      if i.1 ≤ j.1 then
        a ⟨0, by have := four_le_m (m := m); omega⟩ ^ i.1 * a ⟨j.1 - i.1, by omega⟩
      else 0)
    (Matrix.of fun j s ↦ if h : j.1 = m - 1 ∧ s.1 < k then c ⟨s.1, h.2⟩ else 0)
    (Matrix.of fun r i ↦
      if i.1 = 0 then b r
      else if h : i.1 = 1 ∧ k ≤ r.1 then
        a ⟨0, by have := four_le_m (m := m); omega⟩ * b ⟨r.1 - k, by omega⟩
      else 0)
    (Matrix.of fun r s ↦
      if hr : r.1 < k then
        if hs : s.1 < k then d₁ ⟨r.1, hr⟩ ⟨s.1, hs⟩ else 0
      else if hs : s.1 < k then d₂ ⟨r.1 - k, by omega⟩ ⟨s.1, hs⟩
      else
        a ⟨0, by have := four_le_m (m := m); omega⟩ *
          d₁ ⟨r.1 - k, by omega⟩ ⟨s.1 - k, by omega⟩)

/-- Definitional block characterization of `autMatrix`. -/
theorem autMatrix_def (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ d₂ : Matrix (Fin k) (Fin k) R) :
    autMatrix a b c d₁ d₂ =
      Matrix.fromBlocks
        (Matrix.of fun j i ↦
          if i.1 ≤ j.1 then
            a ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ ^ i.1 * a ⟨j.1 - i.1, by omega⟩
          else 0)
        (Matrix.of fun j s ↦ if h : j.1 = m - 1 ∧ s.1 < k then c ⟨s.1, h.2⟩ else 0)
        (Matrix.of fun r i ↦
          if i.1 = 0 then b r
          else if h : i.1 = 1 ∧ k ≤ r.1 then
            a ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ * b ⟨r.1 - k, by omega⟩
          else 0)
        (Matrix.of fun r s ↦
          if hr : r.1 < k then
            if hs : s.1 < k then d₁ ⟨r.1, hr⟩ ⟨s.1, hs⟩ else 0
          else if hs : s.1 < k then d₂ ⟨r.1 - k, by omega⟩ ⟨s.1, hs⟩
          else
            a ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ *
              d₁ ⟨r.1 - k, by omega⟩ ⟨s.1 - k, by omega⟩) := by unfold autMatrix; rfl

@[simp] theorem autMatrix_toBlocks₁₁ (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ d₂ : Matrix (Fin k) (Fin k) R) (j i : Fin m) :
    (autMatrix a b c d₁ d₂).toBlocks₁₁ j i =
      if i.1 ≤ j.1 then
        a ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ ^ i.1 * a ⟨j.1 - i.1, by omega⟩
      else 0 := by unfold autMatrix; rfl

@[simp] theorem autMatrix_toBlocks₁₂ (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ d₂ : Matrix (Fin k) (Fin k) R) (j : Fin m) (s : Fin (2 * k)) :
    (autMatrix a b c d₁ d₂).toBlocks₁₂ j s =
      if h : j.1 = m - 1 ∧ s.1 < k then c ⟨s.1, h.2⟩ else 0 := by unfold autMatrix; rfl

@[simp] theorem autMatrix_toBlocks₂₁ (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ d₂ : Matrix (Fin k) (Fin k) R) (r : Fin (2 * k)) (i : Fin m) :
    (autMatrix a b c d₁ d₂).toBlocks₂₁ r i =
      if i.1 = 0 then b r
      else if h : i.1 = 1 ∧ k ≤ r.1 then
        a ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ * b ⟨r.1 - k, by omega⟩
      else 0 := by unfold autMatrix; rfl

@[simp] theorem autMatrix_toBlocks₂₂ (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ d₂ : Matrix (Fin k) (Fin k) R) (r s : Fin (2 * k)) :
    (autMatrix a b c d₁ d₂).toBlocks₂₂ r s =
      if hr : r.1 < k then
        if hs : s.1 < k then d₁ ⟨r.1, hr⟩ ⟨s.1, hs⟩ else 0
      else if hs : s.1 < k then d₂ ⟨r.1 - k, by omega⟩ ⟨s.1, hs⟩
      else
        a ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ *
          d₁ ⟨r.1 - k, by omega⟩ ⟨s.1 - k, by omega⟩ := by unfold autMatrix; rfl

@[simp] theorem autMatrix_inl_inl (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ d₂ : Matrix (Fin k) (Fin k) R) (j i : Fin m) :
    autMatrix a b c d₁ d₂ (Sum.inl j) (Sum.inl i) =
      if i.1 ≤ j.1 then
        a ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ ^ i.1 * a ⟨j.1 - i.1, by omega⟩
      else 0 := by unfold autMatrix; rfl

@[simp] theorem autMatrix_inl_inr (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ d₂ : Matrix (Fin k) (Fin k) R) (j : Fin m) (s : Fin (2 * k)) :
    autMatrix a b c d₁ d₂ (Sum.inl j) (Sum.inr s) =
      if h : j.1 = m - 1 ∧ s.1 < k then c ⟨s.1, h.2⟩ else 0 := by unfold autMatrix; rfl

@[simp] theorem autMatrix_inr_inl (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ d₂ : Matrix (Fin k) (Fin k) R) (r : Fin (2 * k)) (i : Fin m) :
    autMatrix a b c d₁ d₂ (Sum.inr r) (Sum.inl i) =
      if i.1 = 0 then b r
      else if h : i.1 = 1 ∧ k ≤ r.1 then
        a ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ * b ⟨r.1 - k, by omega⟩
      else 0 := by unfold autMatrix; rfl

@[simp] theorem autMatrix_inr_inr (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ d₂ : Matrix (Fin k) (Fin k) R) (r s : Fin (2 * k)) :
    autMatrix a b c d₁ d₂ (Sum.inr r) (Sum.inr s) =
      if hr : r.1 < k then
        if hs : s.1 < k then d₁ ⟨r.1, hr⟩ ⟨s.1, hs⟩ else 0
      else if hs : s.1 < k then d₂ ⟨r.1 - k, by omega⟩ ⟨s.1, hs⟩
      else
        a ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ *
          d₁ ⟨r.1 - k, by omega⟩ ⟨s.1 - k, by omega⟩ := by unfold autMatrix; rfl

/-- Injectivity of the parameter-to-matrix assignment `autMatrix`. -/
theorem autMatrix_inj {a a' : Fin m → R} {b b' : Fin (2 * k) → R} {c c' : Fin k → R}
    {d₁ d₁' d₂ d₂' : Matrix (Fin k) (Fin k) R}
    (h : autMatrix a b c d₁ d₂ = autMatrix a' b' c' d₁' d₂') :
    a = a' ∧ b = b' ∧ c = c' ∧ d₁ = d₁' ∧ d₂ = d₂' := by
  have hm := four_le_m (m := m)
  refine ⟨funext fun j ↦ ?_, funext fun r ↦ ?_, funext fun s ↦ ?_, ?_, ?_⟩
  · simpa [autMatrix_inl_inl] using congrFun (congrFun h (Sum.inl j)) (Sum.inl ⟨0, by omega⟩)
  · simpa [autMatrix_inr_inl] using congrFun (congrFun h (Sum.inr r)) (Sum.inl ⟨0, by omega⟩)
  · simpa [autMatrix_inl_inr, s.2] using
      congrFun (congrFun h (Sum.inl ⟨m - 1, by omega⟩)) (Sum.inr ⟨s.1, by omega⟩)
  · ext r s
    simpa [autMatrix_inr_inr, r.2, s.2] using
      congrFun (congrFun h (Sum.inr ⟨r.1, by omega⟩)) (Sum.inr ⟨s.1, by omega⟩)
  · ext r s
    have hrk : ¬ k + r.1 < k := by omega
    simpa [autMatrix_inr_inr, hrk, s.2] using
      congrFun (congrFun h (Sum.inr ⟨k + r.1, by omega⟩)) (Sum.inr ⟨s.1, by omega⟩)

/-- The `R`-linear endomorphism of `Mu1 R m k` associated to parameters `(a, b, c, d₁, d₂)`. -/
def autLinearMap (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ d₂ : Matrix (Fin k) (Fin k) R) : Mu1 R m k →ₗ[R] Mu1 R m k where
  toFun x :=
    { e := fun j ↦
        (∑ i : Fin m,
          (if i.1 ≤ j.1 then
            a ⟨0, by have := four_le_m (m := m); omega⟩ ^ i.1 * a ⟨j.1 - i.1, by omega⟩
          else 0) * x.e i) +
        if j.1 = m - 1 then ∑ s : Fin k, c s * x.f ⟨s.1, by omega⟩ else 0
      f := fun r ↦
        if hr : r.1 < k then
          b r * x.e ⟨0, by have := four_le_m (m := m); omega⟩ +
            ∑ s : Fin k, d₁ ⟨r.1, hr⟩ s * x.f ⟨s.1, by omega⟩
        else
          b r * x.e ⟨0, by have := four_le_m (m := m); omega⟩ +
            a ⟨0, by have := four_le_m (m := m); omega⟩ * b ⟨r.1 - k, by omega⟩ *
              x.e ⟨1, by have := four_le_m (m := m); omega⟩ +
            ∑ s : Fin k, d₂ ⟨r.1 - k, by omega⟩ s * x.f ⟨s.1, by omega⟩ +
            ∑ s : Fin k,
              (a ⟨0, by have := four_le_m (m := m); omega⟩ * d₁ ⟨r.1 - k, by omega⟩ s) *
                x.f ⟨k + s.1, by omega⟩ }
  map_add' x y := by
    ext j
    · simp only [add_e, add_f, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      split_ifs <;> ring
    · simp only [add_e, add_f, Pi.add_apply]
      split_ifs <;> simp only [mul_add, Finset.sum_add_distrib] <;> ring
  map_smul' r₀ x := by
    ext j
    · simp only [RingHom.id_apply, smul_e, smul_f, Pi.smul_apply, smul_eq_mul, mul_add]
      split_ifs <;> simp only [Finset.mul_sum, mul_zero, add_zero]
      · congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp only [RingHom.id_apply, smul_e, smul_f, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp only [mul_add, Finset.mul_sum]
      · congr 1 <;> [ring; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      · congr 1 <;> [congr 1 <;> [congr 1 <;> ring;
          exact Finset.sum_congr rfl fun _ _ ↦ by ring];
          exact Finset.sum_congr rfl fun _ _ ↦ by ring]

/-- Coordinate formula for `autLinearMap` on a general element of `Mu1 R m k`. -/
theorem autLinearMap_apply (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ d₂ : Matrix (Fin k) (Fin k) R) (x : Mu1 R m k) :
    autLinearMap a b c d₁ d₂ x =
      { e := fun j ↦
          (∑ i : Fin m,
            (if i.1 ≤ j.1 then
              a ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ ^ i.1 * a ⟨j.1 - i.1, by omega⟩
            else 0) * x.e i) +
          if j.1 = m - 1 then ∑ s : Fin k, c s * x.f ⟨s.1, by omega⟩ else 0
        f := fun r ↦
          if hr : r.1 < k then
            b r * x.e ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ +
              ∑ s : Fin k, d₁ ⟨r.1, hr⟩ s * x.f ⟨s.1, by omega⟩
          else
            b r * x.e ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ +
              a ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ * b ⟨r.1 - k, by omega⟩ *
                x.e ⟨1, by have : 4 ≤ m := Fact.out; omega⟩ +
              ∑ s : Fin k, d₂ ⟨r.1 - k, by omega⟩ s * x.f ⟨s.1, by omega⟩ +
              ∑ s : Fin k,
                (a ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ * d₁ ⟨r.1 - k, by omega⟩ s) *
                  x.f ⟨k + s.1, by omega⟩ } := by
  unfold autLinearMap; rfl

@[simp] theorem autLinearMap_e (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ d₂ : Matrix (Fin k) (Fin k) R) (x : Mu1 R m k) (j : Fin m) :
    (autLinearMap a b c d₁ d₂ x).e j =
      (∑ i : Fin m,
        (if i.1 ≤ j.1 then
          a ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ ^ i.1 * a ⟨j.1 - i.1, by omega⟩
        else 0) * x.e i) +
      if j.1 = m - 1 then ∑ s : Fin k, c s * x.f ⟨s.1, by omega⟩ else 0 := by
  unfold autLinearMap; rfl

@[simp] theorem autLinearMap_f (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ d₂ : Matrix (Fin k) (Fin k) R) (x : Mu1 R m k) (r : Fin (2 * k)) :
    (autLinearMap a b c d₁ d₂ x).f r =
      if hr : r.1 < k then
        b r * x.e ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ +
          ∑ s : Fin k, d₁ ⟨r.1, hr⟩ s * x.f ⟨s.1, by omega⟩
      else
        b r * x.e ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ +
          a ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ * b ⟨r.1 - k, by omega⟩ *
            x.e ⟨1, by have : 4 ≤ m := Fact.out; omega⟩ +
          ∑ s : Fin k, d₂ ⟨r.1 - k, by omega⟩ s * x.f ⟨s.1, by omega⟩ +
          ∑ s : Fin k,
            (a ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ * d₁ ⟨r.1 - k, by omega⟩ s) *
              x.f ⟨k + s.1, by omega⟩ := by
  unfold autLinearMap; rfl

/-- Action of `autLinearMap` on the filiform basis vector `eVec i`. -/
theorem autLinearMap_eVec (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ d₂ : Matrix (Fin k) (Fin k) R) (i : Fin m) :
    autLinearMap a b c d₁ d₂ (eVec i) =
      { e := fun j ↦
          if i.1 ≤ j.1 then
            a ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ ^ i.1 * a ⟨j.1 - i.1, by omega⟩
          else 0
        f := fun r ↦
          if i.1 = 0 then b r
          else if h : i.1 = 1 ∧ k ≤ r.1 then
            a ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ * b ⟨r.1 - k, by omega⟩
          else 0 } := by
  have hm := four_le_m (m := m)
  refine Mu1.ext (funext fun j ↦ ?_) (funext fun r ↦ ?_)
  · simp [Pi.single_apply]
  · simp only [autLinearMap_f, eVec_e, eVec_f, Pi.single_apply, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero]
    split_ifs with hr hi0 hi1 <;> simp_all [Fin.ext_iff]; omega

/-- Action of `autLinearMap` on the tail basis vector `fVec s`. -/
theorem autLinearMap_fVec (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ d₂ : Matrix (Fin k) (Fin k) R) (s : Fin (2 * k)) :
    autLinearMap a b c d₁ d₂ (fVec s) =
      { e := fun j ↦ if h : j.1 = m - 1 ∧ s.1 < k then c ⟨s.1, h.2⟩ else 0
        f := fun r ↦
          if hr : r.1 < k then
            if hs : s.1 < k then d₁ ⟨r.1, hr⟩ ⟨s.1, hs⟩ else 0
          else if hs : s.1 < k then d₂ ⟨r.1 - k, by omega⟩ ⟨s.1, hs⟩
          else
            a ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ *
              d₁ ⟨r.1 - k, by omega⟩ ⟨s.1 - k, by omega⟩ } := by
  have hm := four_le_m (m := m)
  refine Mu1.ext (funext fun j ↦ ?_) (funext fun r ↦ ?_)
  · simp only [autLinearMap_e, fVec_e, fVec_f, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add, sum_mul_pi_single_lt]
    by_cases hj : j.1 = m - 1 <;> by_cases hs : s.1 < k <;> simp [hj, hs]
  · simp only [autLinearMap_f, fVec_e, fVec_f, Pi.zero_apply, mul_zero, zero_add,
      sum_mul_pi_single_lt, sum_mul_pi_single_add]
    by_cases hr : r.1 < k <;> by_cases hs : s.1 < k <;> simp [hr, hs]
    simp [show k ≤ s.1 by omega]

@[simp] theorem toMatrix_autLinearMap (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ d₂ : Matrix (Fin k) (Fin k) R) :
    LinearMap.toMatrix Mu1.basis Mu1.basis (autLinearMap a b c d₁ d₂) =
      autMatrix a b c d₁ d₂ := by
  ext u v
  rw [LinearMap.toMatrix_apply]
  cases u <;> cases v <;> simp [autLinearMap_eVec, autLinearMap_fVec]

/-- For every choice of parameters, `autLinearMap` preserves the right Leibniz bracket. -/
theorem autLinearMap_map_lie (a : Fin m → R) (b : Fin (2 * k) → R) (c : Fin k → R)
    (d₁ d₂ : Matrix (Fin k) (Fin k) R) (x y : Mu1 R m k) :
    autLinearMap a b c d₁ d₂ ⁅x, y⁆ =
      ⁅autLinearMap a b c d₁ d₂ x, autLinearMap a b c d₁ d₂ y⁆ := by
  have hm := four_le_m (m := m)
  have he0 : ∀ z : Mu1 R m k,
      (autLinearMap a b c d₁ d₂ z).e ⟨0, by omega⟩ = a ⟨0, by omega⟩ * z.e ⟨0, by omega⟩ :=
    fun z ↦ by
      rw [autLinearMap_e, ite_eq_right_iff.mpr (fun h ↦ by simp at h; omega), add_zero,
        Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro i _ hi; simp [show ¬ i.1 ≤ 0 from fun h ↦ hi (Fin.ext (by simp; omega))]
      · simp
  refine Mu1.ext (funext fun t ↦ ?_) (funext fun r ↦ ?_)
  · have hc0 : (if t.1 = m - 1 then ∑ s : Fin k, c s * ⁅x, y⁆.f ⟨s.1, by omega⟩ else 0) = 0 := by
      split_ifs
      · exact Finset.sum_eq_zero fun s _ ↦ by simp
      · rfl
    rw [autLinearMap_e, hc0, add_zero, bracket_e]
    by_cases ht0 : 0 < t.1
    · simp only [ht0, ↓reduceDIte]
      have htm : (⟨t.1 - 1, by omega⟩ : Fin m).1 ≠ m - 1 := by simp; omega
      rw [autLinearMap_e, ite_eq_right_iff.mpr (fun h ↦ absurd h htm), add_zero, he0 y,
        sum_fin_shift (by omega : 0 < m) _ (by simp), Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.1 + 1 < m
      · simp only [hj, ↓reduceDIte, bracket_e, show 0 < (⟨j.1 + 1, hj⟩ : Fin m).1 by simp]
        by_cases hjt : j.1 ≤ t.1 - 1
        · simp only [hjt, ↓reduceIte, show (⟨j.1 + 1, hj⟩ : Fin m).1 ≤ t.1 by simp; omega]
          rw [show (⟨t.1 - (⟨j.1 + 1, hj⟩ : Fin m).1, by omega⟩ : Fin m) =
              ⟨t.1 - 1 - j.1, by omega⟩ from Fin.ext (by simp; omega),
            show (⟨(⟨j.1 + 1, hj⟩ : Fin m).1 - 1, by omega⟩ : Fin m) = j from Fin.ext (by simp),
            pow_succ]
          ring
        · simp [hjt, show ¬ (⟨j.1 + 1, hj⟩ : Fin m).1 ≤ t.1 by simp; omega]
      · simp [hj, show ¬ j.1 ≤ t.1 - 1 by omega]
    · simp only [ht0, ↓reduceDIte]
      exact Finset.sum_eq_zero fun i _ ↦ by
        by_cases hi0 : i.1 ≤ t.1
        · rw [show i = ⟨0, by omega⟩ from Fin.ext (show i.1 = 0 by omega)]; simp
        · simp [hi0]
  · rw [autLinearMap_f, bracket_f]
    by_cases hrk : r.1 < k
    · simp only [hrk, ↓reduceDIte, show ¬ k ≤ r.1 by omega, bracket_e, lt_self_iff_false,
        mul_zero, zero_add]
      exact Finset.sum_eq_zero fun s _ ↦ by simp
    · simp only [hrk, ↓reduceDIte, show k ≤ r.1 by omega, he0 x, autLinearMap_f,
        show (⟨r.1 - k, by omega⟩ : Fin (2 * k)).1 < k by simp; omega,
        bracket_e, lt_self_iff_false, mul_zero, zero_add, show (0 : ℕ) < 1 by omega, bracket_f]
      have hs0 : (∑ s : Fin k, d₂ ⟨r.1 - k, by omega⟩ s *
          ⁅x, y⁆.f ⟨s.1, by have := s.2; omega⟩) = 0 := Finset.sum_eq_zero fun s _ ↦ by simp
      simp only [bracket_f] at hs0
      rw [hs0, add_zero, mul_add, Finset.mul_sum]
      congr 1
      · rw [show (⟨(⟨1, by omega⟩ : Fin m).1 - 1, by omega⟩ : Fin m) = ⟨0, by omega⟩ from
          Fin.ext (by simp)]
        ring
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [show k ≤ (⟨k + s.1, by have := s.2; omega⟩ : Fin (2 * k)).1 by simp,
          ↓reduceDIte]
        rw [show (⟨(⟨k + s.1, by have := s.2; omega⟩ : Fin (2 * k)).1 - k, by omega⟩ :
            Fin (2 * k)) = ⟨s.1, by have := s.2; omega⟩ from Fin.ext (by simp)]
        ring

end RingOps

section Field

variable {K : Type u} {m k : ℕ} [Field K] [Fact (4 ≤ m)]

/-- When `a 0 ≠ 0` and `IsUnit d₁`, `autLinearMap a b c d₁ d₂` is injective. -/
theorem autLinearMap_injective (a : Fin m → K) (b : Fin (2 * k) → K) (c : Fin k → K)
    (d₁ d₂ : Matrix (Fin k) (Fin k) K)
    (ha0 : a ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ ≠ 0)
    (hd₁ : IsUnit d₁) :
    Function.Injective (autLinearMap a b c d₁ d₂) := by
  have hm : 4 ≤ m := Fact.out
  have hmul_zero : ∀ v : Fin k → K, d₁ *ᵥ v = 0 → v = 0 := fun v hv ↦ by
    obtain ⟨u, hu⟩ := hd₁
    simpa [← hu, Matrix.mulVec_mulVec] using congrArg ((↑u⁻¹ : Matrix (Fin k) (Fin k) K) *ᵥ ·) hv
  rw [injective_iff_map_eq_zero]
  intro x hx
  have he_lt : ∀ j : ℕ, (hj : j < m - 1) → x.e ⟨j, by omega⟩ = 0 := fun j ↦ by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hj_eq := congrFun (congrArg Mu1.e hx) ⟨j, by omega⟩
      rw [autLinearMap_e, zero_e, Pi.zero_apply,
        ite_eq_right_iff.mpr (fun h ↦ by simp at h; omega), add_zero,
        Finset.sum_eq_single ⟨j, by omega⟩] at hj_eq
      · simp only [le_refl, ↓reduceIte, Nat.sub_self] at hj_eq
        exact (mul_eq_zero.mp hj_eq).resolve_left (mul_ne_zero (pow_ne_zero j ha0) ha0)
      · intro i _ hi
        by_cases hij : i.1 ≤ j
        · have hi_val := ih i.1 (lt_of_le_of_ne hij (fun heq ↦ hi (Fin.ext heq))) (by omega)
          rw [show (⟨i.1, by omega⟩ : Fin m) = i from Fin.ext rfl] at hi_val
          rw [hi_val, mul_zero]
        · simp [hij]
      · simp
  have hv₁ : (fun s : Fin k ↦ x.f ⟨s.1, by omega⟩) = 0 := hmul_zero _ <| by
    ext r
    have hr_eq := congrFun (congrArg Mu1.f hx) ⟨r.1, by omega⟩
    rw [autLinearMap_f, dite_eq_left (by simp [r.2]), zero_f, Pi.zero_apply,
      he_lt 0 (by omega), mul_zero, zero_add] at hr_eq
    simpa [Matrix.mulVec, dotProduct] using hr_eq
  have hf_lt : ∀ s : Fin k, x.f ⟨s.1, by omega⟩ = 0 := fun s ↦ congrFun hv₁ s
  have he_last : x.e ⟨m - 1, by omega⟩ = 0 := by
    have hm_eq := congrFun (congrArg Mu1.e hx) ⟨m - 1, by omega⟩
    simp only [autLinearMap_e, zero_e, Pi.zero_apply, ↓reduceIte] at hm_eq
    have hsum_c : (∑ s : Fin k, c s * x.f ⟨s.1, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by rw [hf_lt s, mul_zero]
    rw [hsum_c, add_zero, Finset.sum_eq_single ⟨m - 1, by omega⟩] at hm_eq
    · simp only [le_refl, ↓reduceIte, Nat.sub_self] at hm_eq
      exact (mul_eq_zero.mp hm_eq).resolve_left (mul_ne_zero (pow_ne_zero (m - 1) ha0) ha0)
    · intro i _ hi
      have hi_val := he_lt i.1
        (by have := i.2; have : i.1 ≠ m - 1 := fun h ↦ hi (Fin.ext h); omega)
      rw [show (⟨i.1, by omega⟩ : Fin m) = i from Fin.ext rfl] at hi_val
      rw [hi_val, mul_zero]
    · simp
  have he_all : ∀ i : Fin m, x.e i = 0 := fun i ↦ by
    by_cases him : i.1 < m - 1
    · exact he_lt i.1 him
    · rw [show i = ⟨m - 1, by omega⟩ from
        Fin.ext (show i.1 = m - 1 by have := i.2; omega), he_last]
  have hv₂ : (fun s : Fin k ↦ x.f ⟨k + s.1, by omega⟩) = 0 := hmul_zero _ <| by
    ext r
    rw [Pi.zero_apply]
    have hr_eq := congrFun (congrArg Mu1.f hx) ⟨k + r.1, by omega⟩
    rw [autLinearMap_f, dite_eq_right (show ¬ (⟨k + r.1, by omega⟩ : Fin (2 * k)).1 < k by simp),
      zero_f, Pi.zero_apply, he_all ⟨0, by omega⟩, he_all ⟨1, by omega⟩,
      mul_zero, mul_zero, zero_add, zero_add,
      show (⟨(⟨k + r.1, by omega⟩ : Fin (2 * k)).1 - k, by omega⟩ : Fin k) = r from
        Fin.ext (by simp)] at hr_eq
    have hd2_zero : (∑ s : Fin k, d₂ r s * x.f ⟨s.1, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by rw [hf_lt s, mul_zero]
    simp only [hd2_zero, zero_add] at hr_eq
    have hmul : a ⟨0, by omega⟩ * (d₁ *ᵥ fun s : Fin k ↦ x.f ⟨k + s.1, by omega⟩) r = 0 := by
      rw [← hr_eq]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    exact (mul_eq_zero.mp hmul).resolve_left ha0
  ext t
  · exact he_all t
  · by_cases htk : t.1 < k
    · exact hf_lt ⟨t.1, htk⟩
    · simpa [show (⟨k + (t.1 - k), by omega⟩ : Fin (2 * k)) = t from Fin.ext (by simp; omega)]
        using congrFun hv₂ ⟨t.1 - k, by omega⟩

/-- When `a 0 ≠ 0` and `IsUnit d₁`, `autLinearMap a b c d₁ d₂` is bijective. -/
theorem autLinearMap_bijective (a : Fin m → K) (b : Fin (2 * k) → K) (c : Fin k → K)
    (d₁ d₂ : Matrix (Fin k) (Fin k) K)
    (ha0 : a ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ ≠ 0)
    (hd₁ : IsUnit d₁) :
    Function.Bijective (autLinearMap a b c d₁ d₂) :=
  have hinj := autLinearMap_injective a b c d₁ d₂ ha0 hd₁
  ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Right Leibniz automorphism of `Mu1 K m k` constructed from parameters `(a, b, c, d₁, d₂)`
with `a 0 ≠ 0` and `IsUnit d₁`. -/
noncomputable def autEquiv (a : Fin m → K) (b : Fin (2 * k) → K) (c : Fin k → K)
    (d₁ d₂ : Matrix (Fin k) (Fin k) K)
    (ha0 : a ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ ≠ 0)
    (hd₁ : IsUnit d₁) :
    RightLeibnizEquiv K (Mu1 K m k) (Mu1 K m k) :=
  RightLeibnizEquiv.ofBijective
    ⟨autLinearMap a b c d₁ d₂, autLinearMap_map_lie a b c d₁ d₂⟩
    (autLinearMap_bijective a b c d₁ d₂ ha0 hd₁)

@[simp] theorem autEquiv_apply (a : Fin m → K) (b : Fin (2 * k) → K) (c : Fin k → K)
    (d₁ d₂ : Matrix (Fin k) (Fin k) K)
    (ha0 : a ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ ≠ 0)
    (hd₁ : IsUnit d₁) (x : Mu1 K m k) :
    autEquiv a b c d₁ d₂ ha0 hd₁ x = autLinearMap a b c d₁ d₂ x := by unfold autEquiv; rfl

@[simp] theorem toLinearMap_autEquiv (a : Fin m → K) (b : Fin (2 * k) → K) (c : Fin k → K)
    (d₁ d₂ : Matrix (Fin k) (Fin k) K)
    (ha0 : a ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ ≠ 0)
    (hd₁ : IsUnit d₁) :
    (autEquiv a b c d₁ d₂ ha0 hd₁ : Mu1 K m k →ₗ[K] Mu1 K m k) =
      autLinearMap a b c d₁ d₂ :=
  LinearMap.ext fun x ↦ autEquiv_apply a b c d₁ d₂ ha0 hd₁ x

/-- Matrix of `autEquiv a b c d₁ d₂ ha0 hd₁` in the canonical basis `Mu1.basis`. -/
theorem toMatrix_autEquiv (a : Fin m → K) (b : Fin (2 * k) → K) (c : Fin k → K)
    (d₁ d₂ : Matrix (Fin k) (Fin k) K)
    (ha0 : a ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ ≠ 0)
    (hd₁ : IsUnit d₁) :
    LinearMap.toMatrix Mu1.basis Mu1.basis
        (autEquiv a b c d₁ d₂ ha0 hd₁ : Mu1 K m k →ₗ[K] Mu1 K m k) =
      autMatrix a b c d₁ d₂ := by
  rw [toLinearMap_autEquiv, toMatrix_autLinearMap]

private theorem equiv_params_spec (φ : RightLeibnizEquiv K (Mu1 K m k) (Mu1 K m k)) :
    (φ (eVec ⟨0, by have : 4 ≤ m := Fact.out; omega⟩)).e
        ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ ≠ 0 ∧
      IsUnit (Matrix.of fun r s : Fin k ↦
        (φ (fVec ⟨s.1, by omega⟩)).f ⟨r.1, by omega⟩) ∧
      (φ : Mu1 K m k →ₗ[K] Mu1 K m k) = autLinearMap
        (fun j ↦ (φ (eVec ⟨0, by have : 4 ≤ m := Fact.out; omega⟩)).e j)
        (fun r ↦ (φ (eVec ⟨0, by have : 4 ≤ m := Fact.out; omega⟩)).f r)
        (fun s ↦ (φ (fVec ⟨s.1, by omega⟩)).e
          ⟨m - 1, by have : 4 ≤ m := Fact.out; omega⟩)
        (Matrix.of fun r s ↦ (φ (fVec ⟨s.1, by omega⟩)).f ⟨r.1, by omega⟩)
        (Matrix.of fun r s ↦ (φ (fVec ⟨s.1, by omega⟩)).f ⟨k + r.1, by omega⟩) := by
  have hm : 4 ≤ m := Fact.out
  let a : Fin m → K := fun j ↦ (φ (eVec ⟨0, by omega⟩)).e j
  let b : Fin (2 * k) → K := fun r ↦ (φ (eVec ⟨0, by omega⟩)).f r
  let c : Fin k → K := fun s ↦ (φ (fVec ⟨s.1, by omega⟩)).e ⟨m - 1, by omega⟩
  let d₁ : Matrix (Fin k) (Fin k) K :=
    Matrix.of fun r s ↦ (φ (fVec ⟨s.1, by omega⟩)).f ⟨r.1, by omega⟩
  let d₂ : Matrix (Fin k) (Fin k) K :=
    Matrix.of fun r s ↦ (φ (fVec ⟨s.1, by omega⟩)).f ⟨k + r.1, by omega⟩
  have ha0 : a ⟨0, by omega⟩ ≠ 0 := fun h0 ↦ by
    have h1 : φ (eVec (R := K) (m := m) (k := k) ⟨1, by omega⟩) = 0 := by
      rw [(bracket_eVec_eZero (R := K) (m := m) (k := k) (i := 0) (by omega)).symm, φ.map_lie]
      ext t <;> simp only [bracket_e, bracket_f, zero_e, zero_f, Pi.zero_apply] <;> split_ifs
      · change _ * a ⟨0, by omega⟩ = 0; rw [h0, mul_zero]
      · rfl
      · change a ⟨0, by omega⟩ * _ = 0; rw [h0, zero_mul]
      · rfl
    have hc := congrFun (congrArg Mu1.e (φ.injective (h1.trans (map_zero φ).symm))) ⟨1, by omega⟩
    simp at hc
  have he0 : φ (eVec ⟨0, by omega⟩) = autLinearMap a b c d₁ d₂ (eVec ⟨0, by omega⟩) := by
    rw [autLinearMap_eVec]; ext j <;> simp [a, b]
  have he_all : ∀ n : ℕ, (hn : n < m) →
      φ (eVec ⟨n, hn⟩) = autLinearMap a b c d₁ d₂ (eVec ⟨n, hn⟩) := fun n ↦ by
    induction n with
    | zero => intro _; exact he0
    | succ n ih =>
      intro hn
      rw [(bracket_eVec_eZero (R := K) (m := m) (k := k) (i := n) hn).symm,
        φ.map_lie, ih (by omega), he0, ← autLinearMap_map_lie]
  have hf_lt : ∀ s : Fin k,
      φ (fVec ⟨s.1, by omega⟩) = autLinearMap a b c d₁ d₂ (fVec ⟨s.1, by omega⟩) := fun s ↦ by
    have hfe0 : (⁅fVec (R := K) (m := m) (k := k) ⟨s.1, by have := s.2; omega⟩,
        eVec (R := K) (m := m) (k := k) ⟨0, by omega⟩⁆ : Mu1 K m k) = 0 := by ext t <;> simp
    have hlie0 : ⁅φ (fVec ⟨s.1, by omega⟩), φ (eVec ⟨0, by omega⟩)⁆ = 0 := by
      rw [← φ.map_lie, hfe0, map_zero]
    have hfe_zero : ∀ j : Fin m, j.1 < m - 1 → (φ (fVec ⟨s.1, by omega⟩)).e j = 0 := fun j _ ↦ by
      have hcoord := congrFun (congrArg Mu1.e hlie0) ⟨j.1 + 1, by omega⟩
      rw [bracket_e, dite_eq_left (by simp), zero_e, Pi.zero_apply,
        show (⟨(⟨j.1 + 1, by omega⟩ : Fin m).1 - 1, by omega⟩ : Fin m) = j from
          Fin.ext (by simp)] at hcoord
      exact (mul_eq_zero.mp hcoord).resolve_right ha0
    rw [autLinearMap_fVec]
    ext t
    · by_cases htm : t.1 = m - 1
      · rw [show t = ⟨m - 1, by omega⟩ from Fin.ext htm]; simp [c, s.2]
      · simp [hfe_zero t (by have := t.2; omega), htm]
    · by_cases htk : t.1 < k
      · simp [htk, s.2, d₁]
      · simp only [htk, ↓reduceDIte, s.2, d₂, Matrix.of_apply]
        rw [show (⟨k + (t.1 - k), by omega⟩ : Fin (2 * k)) = t from Fin.ext (by simp; omega)]
  have hf_all : ∀ s : Fin (2 * k), φ (fVec s) = autLinearMap a b c d₁ d₂ (fVec s) := fun s ↦ by
    by_cases hsk : s.1 < k
    · exact hf_lt ⟨s.1, hsk⟩
    · have hs_eq : fVec (R := K) (m := m) (k := k) s =
          ⁅eVec (R := K) (m := m) (k := k) ⟨0, by omega⟩,
            fVec (R := K) (m := m) (k := k) ⟨s.1 - k, by have := s.2; omega⟩⁆ := by
        rw [bracket_eZero_fVec (R := K) (m := m) (k := k) (j := s.1 - k) (by have := s.2; omega)]
        congr 1; exact Fin.ext (by simp; omega)
      rw [hs_eq, φ.map_lie, he0, hf_lt ⟨s.1 - k, by have := s.2; omega⟩, ← autLinearMap_map_lie]
  have hlin : (φ : Mu1 K m k →ₗ[K] Mu1 K m k) = autLinearMap a b c d₁ d₂ :=
    Mu1.basis.ext fun u ↦ match u with
      | Sum.inl i => by simp only [basis_inl]; exact he_all i.1 i.2
      | Sum.inr s => by simp only [basis_inr]; exact hf_all s
  have hd₁ : IsUnit d₁ := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro v₁ v₂ hv
    have hv_sub : d₁ *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
    let y : Mu1 K m k := ∑ s : Fin k, (v₁ s - v₂ s) • fVec ⟨k + s.1, by omega⟩
    have hy0 : φ y = 0 := by
      change (φ : Mu1 K m k →ₗ[K] Mu1 K m k) y = 0
      rw [hlin, map_sum]
      ext t
      · simp only [sum_e, zero_e, Pi.zero_apply, map_smul]
        exact Finset.sum_eq_zero fun s _ ↦ by
          simp [autLinearMap_fVec, show ¬ (⟨k + s.1, by omega⟩ : Fin (2 * k)).1 < k by simp]
      · simp only [sum_f, zero_f, Pi.zero_apply, map_smul]
        by_cases htk : t.1 < k
        · exact Finset.sum_eq_zero fun s _ ↦ by
            simp [autLinearMap_fVec, htk,
              show ¬ (⟨k + s.1, by omega⟩ : Fin (2 * k)).1 < k by simp]
        · have hdot := congrFun hv_sub ⟨t.1 - k, by have := t.2; omega⟩
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Pi.sub_apply] at hdot
          calc
            (∑ s : Fin k, ((v₁ s - v₂ s) •
                autLinearMap a b c d₁ d₂ (fVec ⟨k + s.1, by omega⟩)).f t) =
              a ⟨0, by omega⟩ *
                ∑ s : Fin k, d₁ ⟨t.1 - k, by have := t.2; omega⟩ s * (v₁ s - v₂ s) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                simp only [smul_f, Pi.smul_apply, smul_eq_mul, autLinearMap_fVec, htk,
                  show ¬ (⟨k + s.1, by omega⟩ : Fin (2 * k)).1 < k by simp, ↓reduceDIte]
                rw [show (⟨(⟨k + s.1, by omega⟩ : Fin (2 * k)).1 - k, by omega⟩ : Fin k) = s from
                  Fin.ext (by simp)]
                ring
            _ = a ⟨0, by omega⟩ * 0 := by rw [hdot]
            _ = 0 := mul_zero _
    have hy_zero : y = 0 := φ.injective (hy0.trans (map_zero φ).symm)
    ext s
    have hcoord := congrFun (congrArg Mu1.f hy_zero) ⟨k + s.1, by omega⟩
    rw [sum_f, zero_f, Pi.zero_apply, Finset.sum_eq_single s] at hcoord
    · simp only [smul_f, fVec_f, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hcoord
      exact sub_eq_zero.mp hcoord
    · intro t _ ht
      simp [show (⟨k + t.1, by omega⟩ : Fin (2 * k)) ≠ ⟨k + s.1, by omega⟩ from
        fun h ↦ ht (Fin.ext (by have hv : k + t.1 = k + s.1 := congrArg Fin.val h; omega))]
    · simp
  exact ⟨ha0, hd₁, hlin⟩

/-- Explicit block-matrix representation of any right Leibniz automorphism of `Mu1 K m k`. -/
theorem autMatrix_of_equiv (φ : RightLeibnizEquiv K (Mu1 K m k) (Mu1 K m k)) :
    LinearMap.toMatrix Mu1.basis Mu1.basis (φ : Mu1 K m k →ₗ[K] Mu1 K m k) =
      autMatrix
        (fun j ↦ (φ (eVec ⟨0, by have : 4 ≤ m := Fact.out; omega⟩)).e j)
        (fun r ↦ (φ (eVec ⟨0, by have : 4 ≤ m := Fact.out; omega⟩)).f r)
        (fun s ↦ (φ (fVec ⟨s.1, by omega⟩)).e ⟨m - 1, by have : 4 ≤ m := Fact.out; omega⟩)
        (Matrix.of fun r s ↦ (φ (fVec ⟨s.1, by omega⟩)).f ⟨r.1, by omega⟩)
        (Matrix.of fun r s ↦ (φ (fVec ⟨s.1, by omega⟩)).f ⟨k + r.1, by omega⟩) := by
  obtain ⟨_, _, hlin⟩ := equiv_params_spec φ
  rw [hlin, toMatrix_autLinearMap]

/-- Every automorphism of `Mu1 K m k` has matrix `autMatrix a b c d₁ d₂` with
`a 0 ≠ 0` and `IsUnit d₁`. -/
theorem exists_autMatrix_of_equiv (φ : RightLeibnizEquiv K (Mu1 K m k) (Mu1 K m k)) :
    ∃ a b c d₁ d₂,
      a ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ ≠ 0 ∧ IsUnit d₁ ∧
        LinearMap.toMatrix Mu1.basis Mu1.basis (φ : Mu1 K m k →ₗ[K] Mu1 K m k) =
          autMatrix a b c d₁ d₂ := by
  obtain ⟨ha0, hd₁, hlin⟩ := equiv_params_spec φ
  exact ⟨_, _, _, _, _, ha0, hd₁, by rw [hlin, toMatrix_autLinearMap]⟩

/-- Full characterization of matrices of automorphisms of `Mu1 K m k`. -/
theorem toMatrix_autEquiv_iff
    (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) K) :
    (∃ φ : RightLeibnizEquiv K (Mu1 K m k) (Mu1 K m k),
        LinearMap.toMatrix Mu1.basis Mu1.basis (φ : Mu1 K m k →ₗ[K] Mu1 K m k) = M) ↔
      ∃ a b c d₁ d₂,
        a ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ ≠ 0 ∧ IsUnit d₁ ∧
          M = autMatrix a b c d₁ d₂ := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨a, b, c, d₁, d₂, ha0, hd₁, hM⟩ ↦ ?_⟩
  · obtain ⟨a, b, c, d₁, d₂, ha0, hd₁, hmat⟩ := exists_autMatrix_of_equiv φ
    exact ⟨a, b, c, d₁, d₂, ha0, hd₁, hφ.symm.trans hmat⟩
  · exact ⟨autEquiv a b c d₁ d₂ ha0 hd₁, by rw [toMatrix_autEquiv, hM]⟩

/-- Equivalence between valid parameters `(a, b, c, d₁, d₂)` (`a 0 ≠ 0`, `IsUnit d₁`) and
automorphisms of `Mu1 K m k`. -/
noncomputable def autParamEquiv :
    {p : AutParam K m k //
        p.1 ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ ≠ 0 ∧ IsUnit p.2.2.2.1} ≃
      RightLeibnizEquiv K (Mu1 K m k) (Mu1 K m k) where
  toFun p := autEquiv p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2.1 p.2.2
  invFun φ :=
    ⟨((fun j ↦ (φ (eVec ⟨0, by have : 4 ≤ m := Fact.out; omega⟩)).e j),
      (fun r ↦ (φ (eVec ⟨0, by have : 4 ≤ m := Fact.out; omega⟩)).f r),
      (fun s ↦ (φ (fVec ⟨s.1, by omega⟩)).e ⟨m - 1, by have : 4 ≤ m := Fact.out; omega⟩),
      (Matrix.of fun r s ↦ (φ (fVec ⟨s.1, by omega⟩)).f ⟨r.1, by omega⟩),
      (Matrix.of fun r s ↦ (φ (fVec ⟨s.1, by omega⟩)).f ⟨k + r.1, by omega⟩)),
     (equiv_params_spec φ).1, (equiv_params_spec φ).2.1⟩
  left_inv p := by
    rcases p with ⟨⟨a, b, c, d₁, d₂⟩, ha0, hd₁⟩
    ext <;> simp [autLinearMap_eVec, autLinearMap_fVec]
  right_inv φ := RightLeibnizEquiv.ext fun x ↦ by
    simp only [autEquiv_apply]
    exact (LinearMap.congr_fun (equiv_params_spec φ).2.2 x).symm

@[simp] theorem autParamEquiv_apply
    (p : {p : AutParam K m k //
      p.1 ⟨0, by have : 4 ≤ m := Fact.out; omega⟩ ≠ 0 ∧ IsUnit p.2.2.2.1}) :
    autParamEquiv p = autEquiv p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2.1 p.2.2 := by
  unfold autParamEquiv; rfl

@[simp] theorem autParamEquiv_symm_apply
    (φ : RightLeibnizEquiv K (Mu1 K m k) (Mu1 K m k)) :
    (autParamEquiv.symm φ).1 =
      ((fun j ↦ (φ (eVec ⟨0, by have : 4 ≤ m := Fact.out; omega⟩)).e j),
       (fun r ↦ (φ (eVec ⟨0, by have : 4 ≤ m := Fact.out; omega⟩)).f r),
       (fun s ↦ (φ (fVec ⟨s.1, by omega⟩)).e ⟨m - 1, by have : 4 ≤ m := Fact.out; omega⟩),
       (Matrix.of fun r s ↦ (φ (fVec ⟨s.1, by omega⟩)).f ⟨r.1, by omega⟩),
       (Matrix.of fun r s ↦ (φ (fVec ⟨s.1, by omega⟩)).f ⟨k + r.1, by omega⟩)) := by
  unfold autParamEquiv; rfl

end Field

section Dim

variable {K : Type u} {m k : ℕ} [Field K]

/-- Dimension of the automorphism parameter space `AutParam K m k` of `Mu1 K m k`. -/
theorem finrank_autParam :
    Module.finrank K (AutParam K m k) = (m + 2 * k) + 2 * k ^ 2 + k := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_pi, Module.finrank_pi, Module.finrank_pi, Module.finrank_matrix]
  simp only [Fintype.card_fin, Module.finrank_self]
  ring

end Dim

end Mu1

end Papers.arxiv_2306_11111
