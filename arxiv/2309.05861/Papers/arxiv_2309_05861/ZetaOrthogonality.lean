module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eun Hye Lee, Ramin Takloo-Bighash, "A two
   variable zeta function associated to the space of binary forms of degree $d$",
   arXiv:2309.05861, https://arxiv.org/abs/2309.05861. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Papers.arxiv_2309_05861.LocalZeta
public import Papers.arxiv_2309_05861.ZetaTwoVar
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Zeta Variants, Exact Kronecker Euler Product, and Character Orthogonality

This module formalizes the zeta-series variants $\zeta_{A, B}$, $\tilde\zeta_{A, B}$, and
$\zeta_{A, B}^I$, the exact Euler product identity for $Z_{n, A, B}(s)$ with the full
dyadic and odd-prime correction factor `corrCoeff`, and the Dirichlet-character orthogonality and
Möbius square-free factorization leading to the double-series representation in Section 2 of Eun
Hye Lee and Ramin Takloo-Bighash, *A two variable zeta function associated to the space of binary
forms of degree $d$* (`arXiv:2309.05861v1`), in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2309_05861.zetaCoprimeFilter`, `Papers.arxiv_2309_05861.zetaCoprime`,
  `Papers.arxiv_2309_05861.zetaTilde`, `Papers.arxiv_2309_05861.zetaSubset`,
  `Papers.arxiv_2309_05861.zetaTwoVar_eq_sum_divisors_zetaCoprimeFilter`,
  `Papers.arxiv_2309_05861.zetaCoprime_eq_zetaTilde_add_sum_subset`,
  `Papers.arxiv_2309_05861.zetaCoprimeFilter_eq_sum_subset`.
* `Papers.arxiv_2309_05861.corrCoeff`, `Papers.arxiv_2309_05861.corrCoeff_congr`,
  `Papers.arxiv_2309_05861.analyticOnNhd_corrCoeff`,
  `Papers.arxiv_2309_05861.dirichletZetaN_eq_mul_LFunction`,
  `Papers.arxiv_2309_05861.erratum_line346_euler_witness`.
* `Papers.arxiv_2309_05861.indicator_modEq_eq_sum_dirichletCharacter`,
  `Papers.arxiv_2309_05861.jacobiDirichletChar`, `Papers.arxiv_2309_05861.twistChar`,
  `Papers.arxiv_2309_05861.tsum_squarefree_dirichletChar_mul_jacobiSym`,
  `Papers.arxiv_2309_05861.zetaCoprimeFilter_eq_sum_double_tsum`,
  `Papers.arxiv_2309_05861.zetaTilde_eq_sum_double_tsum`.

## Source correspondence

* Zeta variants and inclusion--exclusion (lines 134–140, 354–401): `zetaCoprimeFilter`,
  `zetaCoprime`, `zetaTilde`, `zetaSubset`, `zetaTwoVar_eq_sum_divisors_zetaCoprimeFilter`,
  `zetaCoprime_eq_zetaTilde_add_sum_subset`, `zetaCoprimeFilter_eq_sum_subset`.
* Euler product of $Z_{n, A, B}(s)$ (lines 344–353): `dyadicCorr`, `bOddCorr`, `aCoeffOdd`,
  `corrCoeff`, `dirichletZetaN_eq_mul_LFunction`, `erratum_line346_euler_witness`.
* Character orthogonality and $k$--$n$ swap (lines 358–379):
  `indicator_modEq_eq_sum_dirichletCharacter`, `jacobiDirichletChar`, `twistChar`,
  `tsum_squarefree_dirichletChar_mul_jacobiSym`, `zetaCoprimeFilter_eq_sum_double_tsum`,
  `zetaTilde_eq_sum_double_tsum`.

## Formalization Notes

* Line 346 (`arXiv:2309.05861v1`): the product identity writes
  $a_{n, A, B}(s_1)\, L_{2AB}((-nB/\cdot), s_1)$, omitting $(1 + p^{-s_1})^{-1}$ for odd primes
  $p \mid B$ and the $p = 2$ Euler factor $(1 - (-nB/2) 2^{-s_1})^{-1}$ when $2 \nmid B$ (or
  $(1 + 2^{-s_1})^{-1}$ when $2 \mid B$). At $A = 1, B = 1, n = 1, s_1 = 2$, removing the
  $p = 2$ factor $(1 - (-1/2) 2^{-2})^{-1} = 4/3$ scales the right-hand side by
  `aCoeff 1 1 1 2 = 3/4` instead of `corrCoeff 1 1 1 2 = 1` (changing the $p = 2$ factor from
  $5/4$ to $15/16$, witnessed by `erratum_line346_euler_witness`). `corrCoeff` supplies the exact
  factor matching `TauCeti.kroneckerChar ℂ (-4 * n * B)`.
-/

@[expose] public section

namespace Papers.arxiv_2309_05861

open Complex Filter Finset
open scoped Topology

/-! ### 1. Zeta Series Variants, Iterated Expansions, and Inclusion--Exclusion -/

/-- Filtered coprime zeta series $\zeta_{A, B}^{(D)}(s_1, s_2)$ summing
$C_{A, B}(m, n) / (m^{s_1} n^{s_2})$ over positive integers $m$ coprime to $\lvert B \rvert$ and
positive odd square-free $n$ coprime to $D$. -/
noncomputable def zetaCoprimeFilter (A B : ℤ) (D : ℕ) (s₁ s₂ : ℂ) : ℂ :=
  ∑' p : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } ×
      { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n ∧ Nat.Coprime n D },
    (countQuadCongruence A B p.1.1 p.2.1 : ℂ) / ((p.1.1 : ℂ) ^ s₁ * (p.2.1 : ℂ) ^ s₂)

/-- Definitional unfolding of `zetaCoprimeFilter`. -/
theorem zetaCoprimeFilter_def (A B : ℤ) (D : ℕ) (s₁ s₂ : ℂ) : zetaCoprimeFilter A B D s₁ s₂ =
    ∑' p : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } ×
        { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n ∧ Nat.Coprime n D },
      (countQuadCongruence A B p.1.1 p.2.1 : ℂ) / ((p.1.1 : ℂ) ^ s₁ * (p.2.1 : ℂ) ^ s₂) := rfl

/-- The coprime zeta series $\zeta_{A, B}(s_1, s_2)$ summing
$C_{A, B}(m, n) / (m^{s_1} n^{s_2})$ over positive $m$ coprime to $\lvert B \rvert$ and positive
odd square-free $n$. -/
noncomputable def zetaCoprime (A B : ℤ) (s₁ s₂ : ℂ) : ℂ :=
  ∑' p : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } × { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n },
    (countQuadCongruence A B p.1.1 p.2.1 : ℂ) / ((p.1.1 : ℂ) ^ s₁ * (p.2.1 : ℂ) ^ s₂)

/-- Definitional unfolding of `zetaCoprime`. -/
theorem zetaCoprime_def (A B : ℤ) (s₁ s₂ : ℂ) : zetaCoprime A B s₁ s₂ =
    ∑' p : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } × { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n },
      (countQuadCongruence A B p.1.1 p.2.1 : ℂ) / ((p.1.1 : ℂ) ^ s₁ * (p.2.1 : ℂ) ^ s₂) := rfl

/-- `zetaCoprime A B s₁ s₂` coincides with `zetaCoprimeFilter A B 1 s₁ s₂`. -/
theorem zetaCoprime_eq_zetaCoprimeFilter_one (A B : ℤ) (s₁ s₂ : ℂ) :
    zetaCoprime A B s₁ s₂ = zetaCoprimeFilter A B 1 s₁ s₂ := by
  let e : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } × { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n } ≃
      { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } ×
        { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n ∧ Nat.Coprime n 1 } :=
    Equiv.prodCongr (Equiv.refl _)
      { toFun := fun n ↦ ⟨n.1, n.2.1, n.2.2.1, n.2.2.2, Nat.coprime_one_right n.1⟩
        invFun := fun n ↦ ⟨n.1, n.2.1, n.2.2.1, n.2.2.2.1⟩, left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [zetaCoprime_def, zetaCoprimeFilter_def, ← e.tsum_eq]; rfl

/-- The reduced zeta series $\tilde\zeta_{A, B}(s_1, s_2)$ summing over positive $m$ coprime to
$\lvert B \rvert$ and positive square-free $n$ coprime to $2 \lvert A \rvert$. -/
noncomputable def zetaTilde (A B : ℤ) (s₁ s₂ : ℂ) : ℂ :=
  ∑' p : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } ×
      { n : ℕ // 0 < n ∧ Squarefree n ∧ Nat.Coprime n (2 * A.natAbs) },
    (countQuadCongruence A B p.1.1 p.2.1 : ℂ) / ((p.1.1 : ℂ) ^ s₁ * (p.2.1 : ℂ) ^ s₂)

/-- Definitional unfolding of `zetaTilde`. -/
theorem zetaTilde_def (A B : ℤ) (s₁ s₂ : ℂ) : zetaTilde A B s₁ s₂ =
    ∑' p : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } ×
        { n : ℕ // 0 < n ∧ Squarefree n ∧ Nat.Coprime n (2 * A.natAbs) },
      (countQuadCongruence A B p.1.1 p.2.1 : ℂ) / ((p.1.1 : ℂ) ^ s₁ * (p.2.1 : ℂ) ^ s₂) := rfl

private lemma odd_of_coprime_two_mul {n k : ℕ} (h : Nat.Coprime n (2 * k)) : Odd n :=
  Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp (Nat.prime_two.coprime_iff_not_dvd.mp
    (h.coprime_dvd_right (dvd_mul_right 2 k)).symm))

/-- Since `Nat.Coprime n (2 * A.natAbs)` implies `Odd n`, `zetaTilde` equals
`zetaCoprimeFilter A B (2 * A.natAbs)`. -/
theorem zetaTilde_eq_zetaCoprimeFilter (A B : ℤ) (s₁ s₂ : ℂ) :
    zetaTilde A B s₁ s₂ = zetaCoprimeFilter A B (2 * A.natAbs) s₁ s₂ := by
  let e : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } ×
        { n : ℕ // 0 < n ∧ Squarefree n ∧ Nat.Coprime n (2 * A.natAbs) } ≃
      { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } ×
        { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n ∧ Nat.Coprime n (2 * A.natAbs) } :=
    Equiv.prodCongr (Equiv.refl _)
      { toFun := fun n ↦ ⟨n.1, n.2.1, odd_of_coprime_two_mul n.2.2.2, n.2.2.1, n.2.2.2⟩
        invFun := fun n ↦ ⟨n.1, n.2.1, n.2.2.2.1, n.2.2.2.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [zetaTilde_def, zetaCoprimeFilter_def, ← e.tsum_eq]; rfl

/-- Odd prime factors dividing $\lvert A \rvert$ with exact multiplicity $1$. -/
def oddSqfPrimes (A : ℤ) : Finset ℕ :=
  A.natAbs.primeFactors.filter (fun p ↦ p ≠ 2 ∧ A.natAbs.factorization p = 1)

/-- Definitional unfolding of `oddSqfPrimes`. -/
theorem oddSqfPrimes_def (A : ℤ) : oddSqfPrimes A =
    A.natAbs.primeFactors.filter (fun p ↦ p ≠ 2 ∧ A.natAbs.factorization p = 1) := rfl

/-- Odd prime factors dividing $\lvert A \rvert$ with multiplicity at least $2$. -/
def oddSqfulPrimes (A : ℤ) : Finset ℕ :=
  A.natAbs.primeFactors.filter (fun p ↦ p ≠ 2 ∧ 2 ≤ A.natAbs.factorization p)

/-- Definitional unfolding of `oddSqfulPrimes`. -/
theorem oddSqfulPrimes_def (A : ℤ) : oddSqfulPrimes A =
    A.natAbs.primeFactors.filter (fun p ↦ p ≠ 2 ∧ 2 ≤ A.natAbs.factorization p) := rfl

/-- Radical of the odd squarefull part of $\lvert A \rvert$: the product of all primes in
`oddSqfulPrimes A`. -/
def oddSqfulRad (A : ℤ) : ℕ := ∏ p ∈ oddSqfulPrimes A, p

/-- Definitional unfolding of `oddSqfulRad`. -/
theorem oddSqfulRad_def (A : ℤ) : oddSqfulRad A = ∏ p ∈ oddSqfulPrimes A, p := rfl

/-- Inclusion--exclusion subseries $\zeta_{A, B}^I(s_1, s_2)$ restricting to odd square-free $n$
coprime to `oddSqfulRad A` and divisible by every prime $q \in I$. -/
noncomputable def zetaSubset (A B : ℤ) (I : Finset ℕ) (s₁ s₂ : ℂ) : ℂ :=
  ∑' p : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } ×
      { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n ∧ Nat.Coprime n (oddSqfulRad A) ∧ ∀ q ∈ I, q ∣ n },
    (countQuadCongruence A B p.1.1 p.2.1 : ℂ) / ((p.1.1 : ℂ) ^ s₁ * (p.2.1 : ℂ) ^ s₂)

/-- Definitional unfolding of `zetaSubset`. -/
theorem zetaSubset_def (A B : ℤ) (I : Finset ℕ) (s₁ s₂ : ℂ) : zetaSubset A B I s₁ s₂ =
    ∑' p : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } ×
        { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n ∧ Nat.Coprime n (oddSqfulRad A) ∧ ∀ q ∈ I, q ∣ n },
      (countQuadCongruence A B p.1.1 p.2.1 : ℂ) / ((p.1.1 : ℂ) ^ s₁ * (p.2.1 : ℂ) ^ s₂) := rfl

/-! #### Summability and `dirichletZetaN` iterated series expansions -/

private lemma summable_norm_of_sub_prod (M N : Type) (mval : M → ℕ) (nval : N → ℕ)
    (hm_pos : ∀ m, 0 < mval m) (hn_pos : ∀ n, 0 < nval n) (hn_odd : ∀ n, Odd (nval n))
    (hn_sq : ∀ n, Squarefree (nval n)) (hm_inj : Function.Injective mval)
    (hn_inj : Function.Injective nval) {A B : ℤ} {s₁ s₂ : ℂ} (hA : 0 < A) (hAB : IsCoprime A B)
    (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) : Summable fun p : M × N ↦
      ‖(countQuadCongruence A B (mval p.1) (nval p.2) : ℂ) /
          ((mval p.1 : ℂ) ^ s₁ * (nval p.2 : ℂ) ^ s₂)‖ := by
  let inj : M × N → { m : ℕ // 0 < m } × { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n } :=
    fun p ↦ (⟨mval p.1, hm_pos p.1⟩, ⟨nval p.2, hn_pos p.2, hn_odd p.2, hn_sq p.2⟩)
  have hinj : Function.Injective inj := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext (hm_inj (congrArg (fun q ↦ q.1.1) h)) (hn_inj (congrArg (fun q ↦ q.2.1) h))
  exact ((summable_norm_countQuadCongruence_div hA hAB hs₁ hs₂).comp_injective hinj).congr
    fun _ ↦ rfl

/-- Absolute summability of `zetaCoprimeFilter` on `1 < s₁.re ∧ 1 < s₂.re`. -/
theorem summable_norm_zetaCoprimeFilter {A B : ℤ} {D : ℕ} {s₁ s₂ : ℂ} (hA : 0 < A)
    (hAB : IsCoprime A B) (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) : Summable fun p : { m : ℕ //
      0 < m ∧ Nat.Coprime m B.natAbs } ×
        { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n ∧ Nat.Coprime n D } ↦
      ‖(countQuadCongruence A B p.1.1 p.2.1 : ℂ) / ((p.1.1 : ℂ) ^ s₁ * (p.2.1 : ℂ) ^ s₂)‖ :=
  summable_norm_of_sub_prod _ _ Subtype.val Subtype.val (fun m ↦ m.2.1) (fun n ↦ n.2.1)
    (fun n ↦ n.2.2.1) (fun n ↦ n.2.2.2.1) Subtype.val_injective Subtype.val_injective hA hAB hs₁ hs₂

/-- Summability of `zetaCoprimeFilter` on `1 < s₁.re ∧ 1 < s₂.re`. -/
theorem summable_zetaCoprimeFilter {A B : ℤ} {D : ℕ} {s₁ s₂ : ℂ} (hA : 0 < A)
    (hAB : IsCoprime A B) (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) : Summable fun p : { m : ℕ //
      0 < m ∧ Nat.Coprime m B.natAbs } ×
        { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n ∧ Nat.Coprime n D } ↦
      (countQuadCongruence A B p.1.1 p.2.1 : ℂ) / ((p.1.1 : ℂ) ^ s₁ * (p.2.1 : ℂ) ^ s₂) :=
  (summable_norm_zetaCoprimeFilter hA hAB hs₁ hs₂).of_norm

/-- Absolute summability of `zetaCoprime` on `1 < s₁.re ∧ 1 < s₂.re`. -/
theorem summable_norm_zetaCoprime {A B : ℤ} {s₁ s₂ : ℂ} (hA : 0 < A) (hAB : IsCoprime A B)
    (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) : Summable fun p : { m : ℕ //
      0 < m ∧ Nat.Coprime m B.natAbs } × { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n } ↦
      ‖(countQuadCongruence A B p.1.1 p.2.1 : ℂ) / ((p.1.1 : ℂ) ^ s₁ * (p.2.1 : ℂ) ^ s₂)‖ :=
  summable_norm_of_sub_prod _ _ Subtype.val Subtype.val (fun m ↦ m.2.1) (fun n ↦ n.2.1)
    (fun n ↦ n.2.2.1) (fun n ↦ n.2.2.2) Subtype.val_injective Subtype.val_injective hA hAB hs₁ hs₂

/-- Summability of `zetaCoprime` on `1 < s₁.re ∧ 1 < s₂.re`. -/
theorem summable_zetaCoprime {A B : ℤ} {s₁ s₂ : ℂ} (hA : 0 < A) (hAB : IsCoprime A B)
    (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) : Summable fun p : { m : ℕ //
      0 < m ∧ Nat.Coprime m B.natAbs } × { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n } ↦
      (countQuadCongruence A B p.1.1 p.2.1 : ℂ) / ((p.1.1 : ℂ) ^ s₁ * (p.2.1 : ℂ) ^ s₂) :=
  (summable_norm_zetaCoprime hA hAB hs₁ hs₂).of_norm

/-- Absolute summability of `zetaTilde` on `1 < s₁.re ∧ 1 < s₂.re`. -/
theorem summable_norm_zetaTilde {A B : ℤ} {s₁ s₂ : ℂ} (hA : 0 < A) (hAB : IsCoprime A B)
    (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) : Summable fun p : { m : ℕ //
      0 < m ∧ Nat.Coprime m B.natAbs } ×
        { n : ℕ // 0 < n ∧ Squarefree n ∧ Nat.Coprime n (2 * A.natAbs) } ↦
      ‖(countQuadCongruence A B p.1.1 p.2.1 : ℂ) / ((p.1.1 : ℂ) ^ s₁ * (p.2.1 : ℂ) ^ s₂)‖ :=
  summable_norm_of_sub_prod _ _ Subtype.val Subtype.val (fun m ↦ m.2.1) (fun n ↦ n.2.1)
    (fun n ↦ odd_of_coprime_two_mul n.2.2.2) (fun n ↦ n.2.2.1)
    Subtype.val_injective Subtype.val_injective hA hAB hs₁ hs₂

/-- Summability of `zetaTilde` on `1 < s₁.re ∧ 1 < s₂.re`. -/
theorem summable_zetaTilde {A B : ℤ} {s₁ s₂ : ℂ}
    (hA : 0 < A) (hAB : IsCoprime A B) (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    Summable fun p : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } ×
        { n : ℕ // 0 < n ∧ Squarefree n ∧ Nat.Coprime n (2 * A.natAbs) } ↦
      (countQuadCongruence A B p.1.1 p.2.1 : ℂ) / ((p.1.1 : ℂ) ^ s₁ * (p.2.1 : ℂ) ^ s₂) :=
  (summable_norm_zetaTilde hA hAB hs₁ hs₂).of_norm

/-- Absolute summability of `zetaSubset` on `1 < s₁.re ∧ 1 < s₂.re`. -/
theorem summable_norm_zetaSubset {A B : ℤ} (I : Finset ℕ) {s₁ s₂ : ℂ}
    (hA : 0 < A) (hAB : IsCoprime A B) (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    Summable fun p : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } ×
        { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n ∧ Nat.Coprime n (oddSqfulRad A) ∧ ∀ q ∈ I, q ∣ n } ↦
      ‖(countQuadCongruence A B p.1.1 p.2.1 : ℂ) / ((p.1.1 : ℂ) ^ s₁ * (p.2.1 : ℂ) ^ s₂)‖ :=
  summable_norm_of_sub_prod _ _ Subtype.val Subtype.val (fun m ↦ m.2.1) (fun n ↦ n.2.1)
    (fun n ↦ n.2.2.1) (fun n ↦ n.2.2.2.1) Subtype.val_injective Subtype.val_injective hA hAB hs₁ hs₂

/-- Summability of `zetaSubset` on `1 < s₁.re ∧ 1 < s₂.re`. -/
theorem summable_zetaSubset {A B : ℤ} (I : Finset ℕ) {s₁ s₂ : ℂ}
    (hA : 0 < A) (hAB : IsCoprime A B) (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    Summable fun p : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } ×
        { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n ∧ Nat.Coprime n (oddSqfulRad A) ∧ ∀ q ∈ I, q ∣ n } ↦
      (countQuadCongruence A B p.1.1 p.2.1 : ℂ) / ((p.1.1 : ℂ) ^ s₁ * (p.2.1 : ℂ) ^ s₂) :=
  (summable_norm_zetaSubset I hA hAB hs₁ hs₂).of_norm

private lemma nat_coprime_of_isCoprime {A B : ℤ} (hAB : IsCoprime A B) :
    Nat.Coprime A.natAbs B.natAbs := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd] at hAB; exact Nat.coprime_iff_gcd_eq_one.mpr hAB

private lemma fiber_tsum_eq_dirichletZetaN (N : Type) {A B : ℤ} (val : N → ℕ)
    (hA : 0 < A) (hAB : IsCoprime A B) (s₁ s₂ : ℂ) (n : N) :
    (∑' p : (Prod.snd : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } × N → N) ⁻¹' {n},
        (countQuadCongruence A B p.1.1.1 (val p.1.2) : ℂ) /
          ((p.1.1.1 : ℂ) ^ s₁ * (val p.1.2 : ℂ) ^ s₂)) =
      dirichletZetaN (val n) A B s₁ / (val n : ℂ) ^ s₂ := by
  let e : (Prod.snd : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } × N → N) ⁻¹' {n} ≃
      { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } :=
    { toFun := fun p ↦ p.1.1, invFun := fun m ↦ ⟨(m, n), rfl⟩
      left_inv := fun ⟨⟨_, _⟩, hy⟩ ↦ by cases hy; rfl, right_inv := fun _ ↦ rfl }
  rw [← e.symm.tsum_eq]
  change (∑' m : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs },
      (countQuadCongruence A B m.1 (val n) : ℂ) / ((m.1 : ℂ) ^ s₁ * (val n : ℂ) ^ s₂)) = _
  rw [tsum_congr (fun _ ↦ show (countQuadCongruence A B _ (val n) : ℂ) /
      ((_ : ℂ) ^ s₁ * (val n : ℂ) ^ s₂) =
      ((countQuadCongruence A B _ (val n) : ℂ) / (_ : ℂ) ^ s₁) / (val n : ℂ) ^ s₂ by ring),
    tsum_div_const, ← dirichletZetaN_eq_tsum_countQuadCongruence hA (nat_coprime_of_isCoprime hAB)]

private lemma tsum_prod_eq_tsum_dirichletZetaN (N : Type) {A B : ℤ} (val : N → ℕ)
    (hA : 0 < A) (hAB : IsCoprime A B) (s₁ s₂ : ℂ)
    (hsum : Summable fun p : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } × N ↦
      (countQuadCongruence A B p.1.1 (val p.2) : ℂ) / ((p.1.1 : ℂ) ^ s₁ * (val p.2 : ℂ) ^ s₂)) :
    (∑' p : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs } × N, (countQuadCongruence A B p.1.1
        (val p.2) : ℂ) / ((p.1.1 : ℂ) ^ s₁ * (val p.2 : ℂ) ^ s₂)) =
      ∑' n : N, dirichletZetaN (val n) A B s₁ / (val n : ℂ) ^ s₂ :=
  (hsum.hasSum.tsum_fiberwise Prod.snd).tsum_eq.symm.trans <|
    tsum_congr fun n ↦ fiber_tsum_eq_dirichletZetaN N val hA hAB s₁ s₂ n

/-- Iterated Dirichlet-series expansion of `zetaCoprimeFilter` in terms of `dirichletZetaN`. -/
theorem zetaCoprimeFilter_eq_tsum_dirichletZetaN {A B : ℤ} {D : ℕ} {s₁ s₂ : ℂ}
    (hA : 0 < A) (hAB : IsCoprime A B) (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    zetaCoprimeFilter A B D s₁ s₂ = ∑' n : { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n ∧
        Nat.Coprime n D }, dirichletZetaN n.1 A B s₁ / (n.1 : ℂ) ^ s₂ :=
  tsum_prod_eq_tsum_dirichletZetaN _ Subtype.val hA hAB s₁ s₂
    (summable_zetaCoprimeFilter hA hAB hs₁ hs₂)

/-- Iterated Dirichlet-series expansion of `zetaCoprime` in terms of `dirichletZetaN`. -/
theorem zetaCoprime_eq_tsum_dirichletZetaN {A B : ℤ} {s₁ s₂ : ℂ}
    (hA : 0 < A) (hAB : IsCoprime A B) (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    zetaCoprime A B s₁ s₂ =
      ∑' n : { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n },
        dirichletZetaN n.1 A B s₁ / (n.1 : ℂ) ^ s₂ :=
  tsum_prod_eq_tsum_dirichletZetaN _ Subtype.val hA hAB s₁ s₂ (summable_zetaCoprime hA hAB hs₁ hs₂)

/-- Iterated Dirichlet-series expansion of `zetaTilde` in terms of `dirichletZetaN`. -/
theorem zetaTilde_eq_tsum_dirichletZetaN {A B : ℤ} {s₁ s₂ : ℂ}
    (hA : 0 < A) (hAB : IsCoprime A B) (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    zetaTilde A B s₁ s₂ =
      ∑' n : { n : ℕ // 0 < n ∧ Squarefree n ∧ Nat.Coprime n (2 * A.natAbs) },
        dirichletZetaN n.1 A B s₁ / (n.1 : ℂ) ^ s₂ :=
  tsum_prod_eq_tsum_dirichletZetaN _ Subtype.val hA hAB s₁ s₂ (summable_zetaTilde hA hAB hs₁ hs₂)

/-- Iterated Dirichlet-series expansion of `zetaSubset` in terms of `dirichletZetaN`. -/
theorem zetaSubset_eq_tsum_dirichletZetaN {A B : ℤ} (I : Finset ℕ) {s₁ s₂ : ℂ}
    (hA : 0 < A) (hAB : IsCoprime A B) (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    zetaSubset A B I s₁ s₂ = ∑' n : { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n ∧
        Nat.Coprime n (oddSqfulRad A) ∧ ∀ q ∈ I, q ∣ n },
        dirichletZetaN n.1 A B s₁ / (n.1 : ℂ) ^ s₂ :=
  tsum_prod_eq_tsum_dirichletZetaN _ Subtype.val hA hAB s₁ s₂ (summable_zetaSubset I hA hAB hs₁ hs₂)

/-- Link between `zetaTwoVar` and `zetaCoprimeFilter`: for `0 < A`, `B ≠ 0`, `IsCoprime A B`,
`1 < s₁.re`, and `1 < s₂.re`, `Z_{A, B}(s₁, s₂)` decomposes over odd square-free `δ ∣ B` into
`δ^(1 - s₁ - s₂) * zetaCoprimeFilter A (B / δ) δ s₁ s₂`. -/
theorem zetaTwoVar_eq_sum_divisors_zetaCoprimeFilter {A B : ℤ} (hA : 0 < A) (hB : B ≠ 0)
    (hAB : IsCoprime A B) {s₁ s₂ : ℂ} (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    zetaTwoVar A B s₁ s₂ =
      ∑ δ ∈ B.natAbs.divisors,
        if Odd δ ∧ Squarefree δ then
          (δ : ℂ) ^ (1 - s₁ - s₂) * zetaCoprimeFilter A (B / (δ : ℤ)) δ s₁ s₂
        else 0 :=
  zetaTwoVar_eq_sum_divisors hA hB hAB hs₁ hs₂

/-! #### Vanishing on the odd squarefull part and inclusion--exclusion -/

private lemma oddSqfPrimes_prime {A p : ℕ} (hp : p ∈ oddSqfPrimes A) : p.Prime :=
  Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

private lemma oddSqfulPrimes_prime {A p : ℕ} (hp : p ∈ oddSqfulPrimes A) : p.Prime :=
  Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

private lemma dvd_oddSqfulRad_iff {A : ℤ} {p : ℕ} (hp : p.Prime) :
    p ∣ oddSqfulRad A ↔ p ∈ oddSqfulPrimes A := by
  rw [oddSqfulRad_def]; refine ⟨fun hdvd ↦ ?_, fun hmem ↦ Finset.dvd_prod_of_mem id hmem⟩
  obtain ⟨q, hq, hqp⟩ := hp.prime.dvd_finsetProd_iff id |>.mp hdvd
  rwa [(Nat.prime_dvd_prime_iff_eq hp (oddSqfulPrimes_prime hq)).mp hqp]

private lemma oddSqfulRad_dvd_natAbs {A : ℤ} : oddSqfulRad A ∣ A.natAbs :=
  oddSqfulRad_def A ▸ Finset.prod_primes_dvd A.natAbs (fun _ hp ↦ (oddSqfulPrimes_prime hp).prime)
    fun _ hp ↦ Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1

private lemma odd_prod_oddSqfPrimes {A : ℤ} {I : Finset ℕ} (hI : I ⊆ oddSqfPrimes A) :
    Odd (∏ q ∈ I, q) :=
  Finset.prod_induction _ (fun k ↦ Odd k) (fun _ _ ha hb ↦ ha.mul hb) odd_one fun _ hq ↦
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hI hq)).1).odd_of_ne_two
      (Finset.mem_filter.mp (hI hq)).2.1

private lemma squarefree_prod_oddSqfPrimes {A : ℤ} {I : Finset ℕ} (hI : I ⊆ oddSqfPrimes A) :
    Squarefree (∏ q ∈ I, q) := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert q s hqs ih =>
    have hs_sub := Finset.Subset.trans (Finset.subset_insert q s) hI
    have hq_prime := oddSqfPrimes_prime (hI (Finset.mem_insert_self q s))
    rw [Finset.prod_insert hqs, Nat.squarefree_mul_iff]
    refine ⟨Nat.Coprime.prod_right fun r hrs ↦ hq_prime.coprime_iff_not_dvd.mpr fun hd ↦ hqs <|
      (Nat.prime_dvd_prime_iff_eq hq_prime (oddSqfPrimes_prime (hs_sub hrs))).mp hd ▸ hrs,
      hq_prime.squarefree, ih hs_sub⟩

private lemma prod_oddSqfPrimes_coprime_oddSqfulRad {A : ℤ} {I : Finset ℕ}
    (hI : I ⊆ oddSqfPrimes A) : Nat.Coprime (∏ q ∈ I, q) (oddSqfulRad A) :=
  Nat.Coprime.prod_left fun q hq ↦ (oddSqfPrimes_prime (hI hq)).coprime_iff_not_dvd.mpr fun hd ↦ by
    have h1 := (Finset.mem_filter.mp (hI hq)).2.2
    have h2 := (Finset.mem_filter.mp ((dvd_oddSqfulRad_iff (oddSqfPrimes_prime (hI hq))).mp hd)).2.2
    omega

/-- If `n` shares a factor with `oddSqfulRad A` (for odd square-free `n > 0` and `0 < A`,
`IsCoprime A B`), then `dirichletZetaN n A B s₁ = 0`. -/
theorem dirichletZetaN_eq_zero_of_dvd_oddSqfulRad {n : ℕ} {A B : ℤ} {s₁ : ℂ}
    (hA : 0 < A) (hAB : IsCoprime A B) (hn_sq : Squarefree n)
    (hnot : ¬ Nat.Coprime n (oddSqfulRad A)) : dirichletZetaN n A B s₁ = 0 := by
  obtain ⟨p, hp, hpn, hp_rad⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
  have hp_mem := Finset.mem_filter.mp ((dvd_oddSqfulRad_iff hp).mp hp_rad)
  have hpA := Nat.dvd_of_mem_primeFactors hp_mem.1
  have hAB_nat := nat_coprime_of_isCoprime hAB
  have hpB : ¬ p ∣ B.natAbs := fun hB ↦ hp.not_dvd_one (hAB_nat.gcd_eq_one ▸ Nat.dvd_gcd hpA hB)
  have hA_ne := Int.natAbs_ne_zero.mpr hA.ne'
  have hp2n : ¬ p ^ 2 ∣ n := fun h ↦
    hp.not_dvd_one (Nat.dvd_one.mpr (Nat.isUnit_iff.mp (hn_sq p (by simpa only [sq] using h))))
  rw [dirichletZetaN_eq_tsum_countQuadCongruence hA hAB_nat]
  have hzero : ∀ m : { m : ℕ // 0 < m ∧ Nat.Coprime m B.natAbs },
      (countQuadCongruence A B m.1 n : ℂ) / (m.1 : ℂ) ^ s₁ = 0 := fun m ↦ by
    have hfac : 2 ≤ (m.1 * A.natAbs).factorization p := by
      rw [Nat.factorization_mul m.2.1.ne' hA_ne, Finsupp.add_apply]; have := hp_mem.2.2; omega
    have hc0 : countQuadCongruence A B m.1 n = 0 := by
      rw [countQuadCongruence_eq_prod_primeFactors_local (n := n) m.2.2 hAB_nat hA m.2.1]
      refine Finset.prod_eq_zero (Nat.mem_primeFactors.mpr
        ⟨hp, dvd_mul_of_dvd_right hpA m.1, mul_ne_zero m.2.1.ne' hA_ne⟩) ?_
      rw [countSqMod_prime_pow_neg_oddModInv_of_exact_dvd hp (dvd_pow_self p (by omega))
        (pow_pos hp.pos _) (by
          rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast,
            ← Nat.coprime_iff_gcd_eq_one]; exact ((hp.coprime_iff_not_dvd.mpr hpB).pow_left _).symm)
        hpn hp2n (by omega), ite_eq_right (by omega)]
    simp [hc0]
  simp [hzero]

private lemma summable_dirichletZetaN_div_of_sub (N : Type) (val : N → ℕ)
    (hinj : Function.Injective val) (hodd : ∀ x, Odd (val x)) (hsq : ∀ x, Squarefree (val x))
    (hpos : ∀ x, 0 < val x) {A B : ℤ} {s₁ s₂ : ℂ} (hA : 0 < A) (hAB : IsCoprime A B)
    (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    Summable fun n : N ↦ dirichletZetaN (val n) A B s₁ / (val n : ℂ) ^ s₂ :=
  ((summable_norm_of_sub_prod _ N Subtype.val val (fun m ↦ m.2.1) hpos hodd hsq
    Subtype.val_injective hinj hA hAB hs₁ hs₂).of_norm.hasSum.tsum_fiberwise
    Prod.snd).summable.congr fun n ↦ fiber_tsum_eq_dirichletZetaN N val hA hAB s₁ s₂ n

private lemma coprime_two_mul_abs_iff_filter_empty {A : ℤ} (hA : A ≠ 0) {n : ℕ}
    (hn_odd : Odd n) (hn_ful : Nat.Coprime n (oddSqfulRad A)) :
    (oddSqfPrimes A).filter (· ∣ n) = ∅ ↔ Nat.Coprime n (2 * A.natAbs) := by
  have hA_ne := Int.natAbs_ne_zero.mpr hA
  refine ⟨fun hempty ↦ Nat.coprime_of_dvd fun p hp hpn hp2A ↦ ?_, fun hcop ↦ ?_⟩
  · rcases hp.dvd_mul.mp hp2A with hp2 | hpA
    · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2] at hpn
      exact absurd (even_iff_two_dvd.mpr hpn) (Nat.not_even_iff_odd.mpr hn_odd)
    · by_cases hp2 : p = 2
      · subst hp2; exact absurd (even_iff_two_dvd.mpr hpn) (Nat.not_even_iff_odd.mpr hn_odd)
      · have hp_mem := Nat.mem_primeFactors.mpr ⟨hp, hpA, hA_ne⟩
        have hfac_pos := hp.factorization_pos_of_dvd hA_ne hpA
        by_cases h1 : A.natAbs.factorization p = 1
        · have hin : p ∈ (oddSqfPrimes A).filter (· ∣ n) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp_mem, hp2, h1⟩, hpn⟩
          rw [hempty] at hin; simp at hin
        · exact hp.not_dvd_one (hn_ful.gcd_eq_one ▸ Nat.dvd_gcd hpn
            ((dvd_oddSqfulRad_iff hp).mpr (Finset.mem_filter.mpr ⟨hp_mem, hp2, by omega⟩)))
  · rw [Finset.eq_empty_iff_forall_notMem]; intro q hq
    have hq1 := Finset.mem_filter.mp hq; have hq_mem := Finset.mem_filter.mp hq1.1
    exact (Nat.prime_of_mem_primeFactors hq_mem.1).not_dvd_one (hcop.gcd_eq_one ▸
      Nat.dvd_gcd hq1.2 (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq_mem.1) 2))

private lemma tsum_subtype_eq_tsum_ite_of_equiv {α β : Type} (P : α → Prop) [DecidablePred P]
    (F : ℕ → ℂ) (valA : α → ℕ) (valB : β → ℕ) (toA : β → α) (invB : ∀ x, P x → β)
    (hP : ∀ y, P (toA y)) (hl : ∀ y, invB (toA y) (hP y) = y)
    (hr : ∀ x (hx : P x), toA (invB x hx) = x) (hval : ∀ y, valA (toA y) = valB y) :
    (∑' y : β, F (valB y)) = ∑' x : α, (if P x then F (valA x) else 0) := by
  let e : β ≃ { x : α // x ∈ ({ z : α | P z } : Set α) } :=
    { toFun := fun y ↦ ⟨toA y, hP y⟩, invFun := fun x ↦ invB x.1 x.2
      left_inv := hl, right_inv := fun x ↦ Subtype.ext (hr x.1 x.2) }
  rw [← tsum_subtype_eq_of_support_subset (s := { x : α | P x }) (fun x hx ↦ by
    by_contra hnot; exact hx (ite_eq_right hnot)), ← e.tsum_eq]
  exact tsum_congr fun y ↦ by dsimp [e]; rw [ite_eq_left (hP y), hval y]

private lemma tsum_drop_oddSqfulRad (M : Type) (val : M → ℕ) (hsq : ∀ x, Squarefree (val x))
    {A B : ℤ} {s₁ s₂ : ℂ} (hA : 0 < A) (hAB : IsCoprime A B)
    (N : Type) (toM : N → M) (invN : ∀ x : M, Nat.Coprime (val x) (oddSqfulRad A) → N)
    (hP : ∀ y : N, Nat.Coprime (val (toM y)) (oddSqfulRad A))
    (hl : ∀ y : N, invN (toM y) (hP y) = y) (hr : ∀ x hx, toM (invN x hx) = x) :
    (∑' x : M, dirichletZetaN (val x) A B s₁ / (val x : ℂ) ^ s₂) =
      ∑' y : N, dirichletZetaN (val (toM y)) A B s₁ / (val (toM y) : ℂ) ^ s₂ := by
  let e : N ≃ { x : M // x ∈ ({ z : M | Nat.Coprime (val z) (oddSqfulRad A) } : Set M) } :=
    { toFun := fun y ↦ ⟨toM y, hP y⟩, invFun := fun x ↦ invN x.1 x.2
      left_inv := hl, right_inv := fun x ↦ Subtype.ext (hr x.1 x.2) }
  rw [← tsum_subtype_eq_of_support_subset (s := { x : M | Nat.Coprime (val x) (oddSqfulRad A) })
    (f := fun x : M ↦ dirichletZetaN (val x) A B s₁ / (val x : ℂ) ^ s₂) (fun x hx ↦ by
      by_contra hnot; exact hx (by
        dsimp only; rw [dirichletZetaN_eq_zero_of_dvd_oddSqfulRad hA hAB (hsq x) hnot, zero_div])),
    ← e.tsum_eq]; rfl

/-- Inclusion--exclusion decomposition:
`zetaCoprime A B s₁ s₂ = zetaTilde A B s₁ s₂ + ∑ I ≠ ∅, (-1)^(#I + 1) * zetaSubset A B I s₁ s₂`. -/
theorem zetaCoprime_eq_zetaTilde_add_sum_subset {A B : ℤ} {s₁ s₂ : ℂ}
    (hA : 0 < A) (hAB : IsCoprime A B) (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    zetaCoprime A B s₁ s₂ =
      zetaTilde A B s₁ s₂ +
        ∑ I ∈ (oddSqfPrimes A).powerset.erase ∅,
          (-1 : ℂ) ^ (I.card + 1) * zetaSubset A B I s₁ s₂ := by
  classical
  let N_rad := { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n ∧ Nat.Coprime n (oddSqfulRad A) }
  let F : ℕ → ℂ := fun n ↦ dirichletZetaN n A B s₁ / (n : ℂ) ^ s₂
  have hf_sum : Summable fun n : N_rad ↦ F n.1 := summable_dirichletZetaN_div_of_sub N_rad
    Subtype.val Subtype.val_injective (fun n ↦ n.2.2.1) (fun n ↦ n.2.2.2.1) (fun n ↦ n.2.1)
    hA hAB hs₁ hs₂
  have hcop_eq : zetaCoprime A B s₁ s₂ = ∑' n : N_rad, F n.1 :=
    (zetaCoprime_eq_tsum_dirichletZetaN hA hAB hs₁ hs₂).trans <| tsum_drop_oddSqfulRad
      { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n } Subtype.val (fun n ↦ n.2.2.2) hA hAB N_rad
      (fun n ↦ ⟨n.1, n.2.1, n.2.2.1, n.2.2.2.1⟩) (fun x hx ↦ ⟨x.1, x.2.1, x.2.2.1, x.2.2.2, hx⟩)
      (fun n ↦ n.2.2.2.2) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  have htilde_eq : zetaTilde A B s₁ s₂ =
      ∑' n : N_rad, (if Nat.Coprime n.1 (2 * A.natAbs) then F n.1 else 0) :=
    (zetaTilde_eq_tsum_dirichletZetaN hA hAB hs₁ hs₂).trans <| tsum_subtype_eq_tsum_ite_of_equiv
      (fun n : N_rad ↦ Nat.Coprime n.1 (2 * A.natAbs)) F Subtype.val Subtype.val
      (fun n ↦ ⟨n.1, n.2.1, odd_of_coprime_two_mul n.2.2.2, n.2.2.1,
        n.2.2.2.coprime_dvd_right (oddSqfulRad_dvd_natAbs.trans (dvd_mul_left _ 2))⟩)
      (fun n hn ↦ ⟨n.1, n.2.1, n.2.2.2.1, hn⟩) (fun n ↦ n.2.2.2)
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
  have hsubset_eq : ∀ I : Finset ℕ, zetaSubset A B I s₁ s₂ =
      ∑' n : N_rad, (if ∀ q ∈ I, q ∣ n.1 then F n.1 else 0) := fun I ↦
    (zetaSubset_eq_tsum_dirichletZetaN I hA hAB hs₁ hs₂).trans <|
      tsum_subtype_eq_tsum_ite_of_equiv (fun n : N_rad ↦ ∀ q ∈ I, q ∣ n.1) F Subtype.val
        Subtype.val (fun n ↦ ⟨n.1, n.2.1, n.2.2.1, n.2.2.2.1, n.2.2.2.2.1⟩)
        (fun n hn ↦ ⟨n.1, n.2.1, n.2.2.1, n.2.2.2.1, n.2.2.2.2, hn⟩)
        (fun n ↦ n.2.2.2.2.2) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
  have hpointwise : ∀ n : N_rad, (∑ I ∈ (oddSqfPrimes A).powerset,
        (-1 : ℂ) ^ I.card * (if ∀ q ∈ I, q ∣ n.1 then F n.1 else 0)) =
      if Nat.Coprime n.1 (2 * A.natAbs) then F n.1 else 0 := fun n ↦ by
    let S := (oddSqfPrimes A).filter (· ∣ n.1)
    have hsum_filt : (∑ I ∈ (oddSqfPrimes A).powerset,
          (-1 : ℂ) ^ I.card * (if ∀ q ∈ I, q ∣ n.1 then F n.1 else 0)) =
        (∑ I ∈ S.powerset, (-1 : ℂ) ^ I.card) * F n.1 := by
      rw [Finset.sum_mul, ← Finset.sum_subset (Finset.powerset_mono.mpr
        (Finset.filter_subset (· ∣ n.1) _)) (fun I hI1 hI2 ↦ by rw [ite_eq_right (fun hall ↦
          hI2 (Finset.mem_powerset.mpr fun q hq ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mp hI1 hq, hall q hq⟩)), mul_zero])]
      exact Finset.sum_congr rfl fun I hI ↦ by
        rw [ite_eq_left (fun q hq ↦ (Finset.mem_filter.mp (Finset.mem_powerset.mp hI hq)).2)]
    have halt : (∑ I ∈ S.powerset, (-1 : ℂ) ^ I.card) = if S = ∅ then 1 else 0 := by
      have hC := congrArg (Int.cast : ℤ → ℂ) (Finset.sum_powerset_neg_one_pow_card (x := S))
      push_cast at hC; simpa using hC
    rw [hsum_filt, halt]
    by_cases hS : S = ∅
    · rw [ite_eq_left hS, one_mul,
        ite_eq_left ((coprime_two_mul_abs_iff_filter_empty hA.ne' n.2.2.1 n.2.2.2.2).mp hS)]
    · rw [ite_eq_right hS, zero_mul, ite_eq_right fun h ↦
        hS ((coprime_two_mul_abs_iff_filter_empty hA.ne' n.2.2.1 n.2.2.2.2).mpr h)]
  let termI : Finset ℕ → N_rad → ℂ := fun I n ↦
    (-1 : ℂ) ^ I.card * (if ∀ q ∈ I, q ∣ n.1 then F n.1 else 0)
  have htsum_eq : (∑ I ∈ (oddSqfPrimes A).powerset, (-1 : ℂ) ^ I.card * zetaSubset A B I s₁ s₂) =
      zetaTilde A B s₁ s₂ := by
    rw [htilde_eq, Finset.sum_congr rfl fun I _ ↦ by rw [hsubset_eq I, ← tsum_mul_left],
      (Summable.tsum_finsetSum (f := termI) fun I _ ↦ ((hf_sum.norm.of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) (g := fun n ↦ ‖termI I n‖)) fun n ↦ by
          dsimp only [termI]; rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          split_ifs <;> simp).of_norm).symm]
    exact tsum_congr hpointwise
  rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr (Finset.empty_subset _) :
      ∅ ∈ (oddSqfPrimes A).powerset), Finset.card_empty, pow_zero, one_mul,
    show zetaSubset A B ∅ s₁ s₂ = zetaCoprime A B s₁ s₂ by
      rw [hsubset_eq ∅, hcop_eq]; exact tsum_congr fun n ↦ by simp] at htsum_eq
  rw [eq_sub_of_add_eq htsum_eq, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1; exact Finset.sum_congr rfl fun I _ ↦ by rw [pow_succ]; ring

/-- Partition of `zetaCoprimeFilter A B D s₁ s₂` over subsets `I ∈ (oddSqfPrimes A).powerset`,
factoring `n = (∏ q ∈ I, q) * n'` with `Nat.Coprime n' (2 * A.natAbs * D)`. -/
theorem zetaCoprimeFilter_eq_sum_subset {A B : ℤ} {D : ℕ} {s₁ s₂ : ℂ}
    (hA : 0 < A) (hAB : IsCoprime A B) (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    zetaCoprimeFilter A B D s₁ s₂ =
      ∑ I ∈ (oddSqfPrimes A).powerset,
        if Nat.Coprime (∏ q ∈ I, q) D then
          ∑' n' : { n' : ℕ // 0 < n' ∧ Squarefree n' ∧ Nat.Coprime n' (2 * A.natAbs * D) },
            dirichletZetaN ((∏ q ∈ I, q) * n'.1) A B s₁ /
              (((∏ q ∈ I, q) * n'.1 : ℕ) : ℂ) ^ s₂
        else 0 := by
  classical
  let N_filt := { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n ∧ Nat.Coprime n D ∧
    Nat.Coprime n (oddSqfulRad A) }
  have hf_sum : Summable fun n : N_filt ↦ dirichletZetaN n.1 A B s₁ / (n.1 : ℂ) ^ s₂ :=
    summable_dirichletZetaN_div_of_sub N_filt Subtype.val Subtype.val_injective (fun n ↦ n.2.2.1)
      (fun n ↦ n.2.2.2.1) (fun n ↦ n.2.1) hA hAB hs₁ hs₂
  have hfilt_eq : zetaCoprimeFilter A B D s₁ s₂ =
      ∑' n : N_filt, dirichletZetaN n.1 A B s₁ / (n.1 : ℂ) ^ s₂ :=
    (zetaCoprimeFilter_eq_tsum_dirichletZetaN hA hAB hs₁ hs₂).trans <| tsum_drop_oddSqfulRad
      { n : ℕ // 0 < n ∧ Odd n ∧ Squarefree n ∧ Nat.Coprime n D } Subtype.val (fun n ↦ n.2.2.2.1)
      hA hAB N_filt (fun n ↦ ⟨n.1, n.2.1, n.2.2.1, n.2.2.2.1, n.2.2.2.2.1⟩)
      (fun x hx ↦ ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, hx⟩) (fun n ↦ n.2.2.2.2.2)
      (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  let fibMap : N_filt → (oddSqfPrimes A).powerset := fun n ↦
    ⟨(oddSqfPrimes A).filter (· ∣ n.1), Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  rw [hfilt_eq, ← (hf_sum.hasSum.tsum_fiberwise fibMap).tsum_eq, tsum_fintype,
    ← Finset.sum_coe_sort (oddSqfPrimes A).powerset]
  refine Finset.sum_congr rfl fun ⟨I, hI⟩ _ ↦ ?_
  have hI_sub := Finset.mem_powerset.mp hI
  set t := ∏ q ∈ I, q
  have ht_pos : 0 < t := Finset.prod_pos fun q hq ↦ (oddSqfPrimes_prime (hI_sub hq)).pos
  by_cases htD : Nat.Coprime t D
  · rw [ite_eq_left htD]
    let Fib := fibMap ⁻¹' {⟨I, hI⟩}
    let N' := { n' : ℕ // 0 < n' ∧ Squarefree n' ∧ Nat.Coprime n' (2 * A.natAbs * D) }
    have hto_spec : ∀ n : Fib, (t ∣ n.1.1) ∧ (0 < n.1.1 / t) ∧ Squarefree (n.1.1 / t) ∧
        Nat.Coprime (n.1.1 / t) (2 * A.natAbs * D) := fun ⟨n, hn_fib⟩ ↦ by
      have hI_eq : (oddSqfPrimes A).filter (· ∣ n.1) = I :=
        congrArg Subtype.val (Set.mem_singleton_iff.mp hn_fib)
      have ht_dvd : t ∣ n.1 := Finset.prod_primes_dvd n.1
        (fun q hq ↦ (oddSqfPrimes_prime (hI_sub hq)).prime)
        fun q hq ↦ (Finset.mem_filter.mp (hI_eq.symm ▸ hq :
          q ∈ (oddSqfPrimes A).filter (· ∣ n.1))).2
      have hn_eq : t * (n.1 / t) = n.1 := Nat.mul_div_cancel' ht_dvd
      refine ⟨ht_dvd, Nat.div_pos (Nat.le_of_dvd n.2.1 ht_dvd) ht_pos,
        (Nat.squarefree_mul_iff.mp (hn_eq.symm ▸ n.2.2.2.1)).2.2,
        Nat.coprime_of_dvd fun p hp hp_n' hp_2AD ↦ ?_⟩
      have hp_n : p ∣ n.1 := hp_n'.trans (Nat.div_dvd_of_dvd ht_dvd)
      rcases hp.dvd_mul.mp hp_2AD with (hp_2A | hpD)
      · rcases hp.dvd_mul.mp hp_2A with (hp2 | hpA)
        · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2] at hp_n
          exact absurd (even_iff_two_dvd.mpr hp_n) (Nat.not_even_iff_odd.mpr n.2.2.1)
        · by_cases hp2 : p = 2
          · subst hp2; exact absurd (even_iff_two_dvd.mpr hp_n) (Nat.not_even_iff_odd.mpr n.2.2.1)
          · have hp_mem := Nat.mem_primeFactors.mpr ⟨hp, hpA, Int.natAbs_ne_zero.mpr hA.ne'⟩
            have hfac_pos := hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr hA.ne') hpA
            by_cases h1 : A.natAbs.factorization p = 1
            · exact hp.not_dvd_one (Nat.dvd_one.mpr (Nat.isUnit_iff.mp (n.2.2.2.1 p
                (by simpa [sq] using (hn_eq ▸ sq p ▸ Nat.mul_dvd_mul (Finset.dvd_prod_of_mem id
                  (hI_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp_mem, hp2, h1⟩,
                    hp_n⟩)) hp_n' : p ^ 2 ∣ n.1)))))
            · exact hp.not_dvd_one (n.2.2.2.2.2.gcd_eq_one ▸ Nat.dvd_gcd hp_n
                ((dvd_oddSqfulRad_iff hp).mpr (Finset.mem_filter.mpr ⟨hp_mem, hp2, by omega⟩)))
      · exact hp.not_dvd_one (n.2.2.2.2.1.gcd_eq_one ▸ Nat.dvd_gcd hp_n hpD)
    have hinv_spec : ∀ n' : N', 0 < t * n'.1 ∧ Odd (t * n'.1) ∧ Squarefree (t * n'.1) ∧
        Nat.Coprime (t * n'.1) D ∧ Nat.Coprime (t * n'.1) (oddSqfulRad A) ∧
        (oddSqfPrimes A).filter (· ∣ t * n'.1) = I := fun n' ↦ by
      refine ⟨Nat.mul_pos ht_pos n'.2.1, (odd_prod_oddSqfPrimes hI_sub).mul (odd_of_coprime_two_mul
        (n'.2.2.2.coprime_dvd_right (dvd_mul_right (2 * A.natAbs) D))),
        Nat.squarefree_mul_iff.mpr ⟨Nat.Coprime.prod_left fun q hq ↦
          n'.2.2.2.symm.coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
            (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (hI_sub hq)).1) 2) D),
          squarefree_prod_oddSqfPrimes hI_sub, n'.2.2.1⟩,
        htD.mul_left (n'.2.2.2.coprime_dvd_right (dvd_mul_left D (2 * A.natAbs))),
        (prod_oddSqfPrimes_coprime_oddSqfulRad hI_sub).mul_left (n'.2.2.2.coprime_dvd_right
          (oddSqfulRad_dvd_natAbs.trans ((dvd_mul_left A.natAbs 2).trans (dvd_mul_right _ D)))),
        Finset.ext fun q ↦ ⟨fun h ↦ ?_, fun hqI ↦ Finset.mem_filter.mpr
          ⟨hI_sub hqI, dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id hqI) n'.1⟩⟩⟩
      rcases Finset.mem_filter.mp h with ⟨hq_sqf, hq_dvd⟩
      have hq_prime := oddSqfPrimes_prime hq_sqf
      rcases hq_prime.dvd_mul.mp hq_dvd with hq_t | hq_n'
      · obtain ⟨r, hrI, hqr⟩ := hq_prime.prime.dvd_finsetProd_iff id |>.mp hq_t
        rwa [(Nat.prime_dvd_prime_iff_eq hq_prime (oddSqfPrimes_prime (hI_sub hrI))).mp hqr]
      · exact False.elim (hq_prime.not_dvd_one (n'.2.2.2.gcd_eq_one ▸ Nat.dvd_gcd hq_n'
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
            (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq_sqf).1) 2) D)))
    let e : Fib ≃ N' :=
      { toFun := fun n ↦ ⟨n.1.1 / t, (hto_spec n).2.1, (hto_spec n).2.2.1, (hto_spec n).2.2.2⟩
        invFun := fun n' ↦ let hs := hinv_spec n'
          ⟨⟨t * n'.1, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩,
            Set.mem_singleton_iff.mpr (Subtype.ext hs.2.2.2.2.2)⟩
        left_inv := fun n ↦ Subtype.ext (Subtype.ext (Nat.mul_div_cancel' (hto_spec n).1))
        right_inv := fun n' ↦ Subtype.ext (Nat.mul_div_cancel_left n'.1 ht_pos) }
    rw [← e.symm.tsum_eq]; rfl
  · rw [ite_eq_right htD]
    let _ : IsEmpty (fibMap ⁻¹' {⟨I, hI⟩}) := ⟨fun ⟨n, hn_fib⟩ ↦ htD <| by
      have hI_eq : (oddSqfPrimes A).filter (· ∣ n.1) = I :=
        congrArg Subtype.val (Set.mem_singleton_iff.mp hn_fib)
      exact Nat.Coprime.prod_left fun q hq ↦ n.2.2.2.2.1.coprime_dvd_left
        (Finset.mem_filter.mp (hI_eq.symm ▸ hq : q ∈ (oddSqfPrimes A).filter (· ∣ n.1))).2⟩
    exact tsum_empty

/-- Specialized subset partition of `zetaCoprimeFilter A B D s₁ s₂` when
`Nat.Coprime A.natAbs D` (such as for `D = δ` dividing `B` when `IsCoprime A B`). -/
theorem zetaCoprimeFilter_eq_sum_subset_of_coprime {A B : ℤ} {D : ℕ} {s₁ s₂ : ℂ}
    (hA : 0 < A) (hAB : IsCoprime A B) (hAD : Nat.Coprime A.natAbs D)
    (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    zetaCoprimeFilter A B D s₁ s₂ =
      ∑ I ∈ (oddSqfPrimes A).powerset,
        ∑' n' : { n' : ℕ // 0 < n' ∧ Squarefree n' ∧ Nat.Coprime n' (2 * A.natAbs * D) },
          dirichletZetaN ((∏ q ∈ I, q) * n'.1) A B s₁ /
            (((∏ q ∈ I, q) * n'.1 : ℕ) : ℂ) ^ s₂ := by
  rw [zetaCoprimeFilter_eq_sum_subset hA hAB hs₁ hs₂]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  rw [ite_eq_left (Nat.Coprime.prod_left fun q hq ↦ hAD.coprime_dvd_left
    (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_powerset.mp hI hq)).1))]

/-! ### 2. Exact Euler Product for `dirichletZetaN` via `kroneckerChar` and `corrCoeff` -/

/-- Dyadic correction factor at $p = 2$: `(1 + 2^(-s))⁻¹` when `2 ∣ |B|`, and
`gammaFactor n A B 2 (2^(-s)) * (1 - 2^(-s) * (-nB/2))⁻¹` when `2 ∤ |B|`. -/
noncomputable def dyadicCorr (n : ℕ) (A B : ℤ) (s : ℂ) : ℂ :=
  if 2 ∣ B.natAbs then (1 + (2 : ℂ) ^ (-s))⁻¹ else gammaFactor n A B 2 ((2 : ℂ) ^ (-s)) *
    (1 - (2 : ℂ) ^ (-s) * (TauCeti.kroneckerSym (-((n : ℤ) * B)) 2 : ℂ))⁻¹

/-- Definitional unfolding of `dyadicCorr`. -/
theorem dyadicCorr_def (n : ℕ) (A B : ℤ) (s : ℂ) : dyadicCorr n A B s = if 2 ∣ B.natAbs then
    (1 + (2 : ℂ) ^ (-s))⁻¹ else gammaFactor n A B 2 ((2 : ℂ) ^ (-s)) *
      (1 - (2 : ℂ) ^ (-s) * (TauCeti.kroneckerSym (-((n : ℤ) * B)) 2 : ℂ))⁻¹ := rfl

/-- Odd prime correction product over $p \mid |B|$, $p \ne 2$: $\prod (1 + p^{-s})^{-1}$. -/
noncomputable def bOddCorr (B : ℤ) (s : ℂ) : ℂ :=
  ∏ p ∈ B.natAbs.primeFactors.filter (· ≠ 2), (1 + (p : ℂ) ^ (-s))⁻¹

/-- Definitional unfolding of `bOddCorr`. -/
theorem bOddCorr_def (B : ℤ) (s : ℂ) :
    bOddCorr B s = ∏ p ∈ B.natAbs.primeFactors.filter (· ≠ 2), (1 + (p : ℂ) ^ (-s))⁻¹ := rfl

/-- Odd prime gamma-factor product over $p \mid |A|$, $p \ne 2$. -/
noncomputable def aCoeffOdd (n : ℕ) (A B : ℤ) (s : ℂ) : ℂ :=
  ∏ p ∈ A.natAbs.primeFactors.filter (· ≠ 2), gammaFactor n A B p ((p : ℂ) ^ (-s))

/-- Definitional unfolding of `aCoeffOdd`. -/
theorem aCoeffOdd_def (n : ℕ) (A B : ℤ) (s : ℂ) : aCoeffOdd n A B s =
    ∏ p ∈ A.natAbs.primeFactors.filter (· ≠ 2), gammaFactor n A B p ((p : ℂ) ^ (-s)) := rfl

/-- Exact Euler-product correction factor
`corrCoeff n A B s = dyadicCorr n A B s * bOddCorr B s * aCoeffOdd n A B s`. -/
noncomputable def corrCoeff (n : ℕ) (A B : ℤ) (s : ℂ) : ℂ :=
  dyadicCorr n A B s * bOddCorr B s * aCoeffOdd n A B s

/-- Definitional unfolding of `corrCoeff`. -/
theorem corrCoeff_def (n : ℕ) (A B : ℤ) (s : ℂ) :
    corrCoeff n A B s = dyadicCorr n A B s * bOddCorr B s * aCoeffOdd n A B s := rfl

/-- Periodicity of `corrCoeff n A B s` in `n` modulo `8 * |A|`. -/
theorem corrCoeff_congr {n₁ n₂ : ℕ} {A B : ℤ} {s : ℂ} (hn : n₁ ≡ n₂ [MOD 8 * A.natAbs]) :
    corrCoeff n₁ A B s = corrCoeff n₂ A B s := by
  rw [corrCoeff_def, corrCoeff_def, show aCoeffOdd n₁ A B s = aCoeffOdd n₂ A B s from
    Finset.prod_congr rfl fun _ _ ↦ gammaFactor_congr hn]
  congr 2; rw [dyadicCorr_def, dyadicCorr_def]; split_ifs
  · rfl
  · have hz8 : (n₁ : ZMod 8) = (n₂ : ZMod 8) := (ZMod.natCast_eq_natCast_iff n₁ n₂ 8).mpr <| by
      by_cases hA0 : A = 0
      · rw [hA0, Int.natAbs_zero, mul_zero, Nat.modEq_zero_iff] at hn; subst hn; rfl
      · exact hn.of_dvd (dvd_mul_right 8 A.natAbs)
    have hkron2 : TauCeti.kroneckerSym (-((n₁ : ℤ) * B)) 2 =
        TauCeti.kroneckerSym (-((n₂ : ℤ) * B)) 2 := by
      rw [TauCeti.kroneckerSym_two_right, TauCeti.kroneckerSym_two_right]
      exact congrArg (fun z : ZMod 8 ↦ ZMod.χ₈ z) (by push_cast; rw [hz8])
    rw [gammaFactor_congr hn, hkron2]

/-- Congruence form of `corrCoeff_congr` for `j : ZMod (8 * |A|)`: if `A ≠ 0` and
`(n : ZMod (8 * |A|)) = j`, then `corrCoeff n A B s = corrCoeff j.val A B s`. -/
theorem corrCoeff_congr_zmod {n : ℕ} {A B : ℤ} (hA : A ≠ 0) (j : ZMod (8 * A.natAbs)) (s : ℂ)
    (hn : (n : ZMod (8 * A.natAbs)) = j) : corrCoeff n A B s = corrCoeff j.val A B s :=
  have _ : NeZero (8 * A.natAbs) := ⟨mul_ne_zero (by decide) (Int.natAbs_ne_zero.mpr hA)⟩
  corrCoeff_congr (by rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, hn])

private lemma norm_prime_cpow_neg_lt_one_re_pos {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

private lemma differentiableOn_prime_cpow_neg {p : ℕ} (hp : p.Prime) :
    DifferentiableOn ℂ (fun s : ℂ ↦ (p : ℂ) ^ (-s)) {s : ℂ | 0 < s.re} :=
  ((differentiable_id.neg).const_cpow (Or.inl (Nat.cast_ne_zero.mpr hp.ne_zero))).differentiableOn

private lemma one_add_prime_cpow_neg_ne_zero {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 + (p : ℂ) ^ (-s) ≠ 0 := fun h ↦ lt_irrefl (1 : ℝ) <| by
  have hnorm := norm_prime_cpow_neg_lt_one_re_pos hp hs
  rwa [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hnorm

private lemma one_sub_prime_cpow_neg_sq_ne_zero {p : ℕ} (hp : p.Prime) {s : ℂ}
    (hs : 0 < s.re) : 1 - ((p : ℂ) ^ (-s)) ^ 2 ≠ 0 := fun h ↦ by
  have hnorm := norm_prime_cpow_neg_lt_one_re_pos hp hs
  have hsq : ‖((p : ℂ) ^ (-s)) ^ 2‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
  rw [norm_pow] at hsq; nlinarith [norm_nonneg ((p : ℂ) ^ (-s))]

private lemma differentiableOn_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    {U : Set ℂ} (hf : ∀ i ∈ S, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun s ↦ ∏ i ∈ S, f i s) U := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiableOn_const 1
  | insert a t hat ih => exact ((hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr (fun _ _ ↦ Finset.prod_insert hat)

private lemma differentiableOn_gammaFactor (n : ℕ) (A B : ℤ) {p : ℕ} (hp : p.Prime) :
    DifferentiableOn ℂ (fun s : ℂ ↦ gammaFactor n A B p ((p : ℂ) ^ (-s))) {s : ℂ | 0 < s.re} := by
  have hx := differentiableOn_prime_cpow_neg hp
  have h1x : DifferentiableOn ℂ (fun s : ℂ ↦ 1 + (p : ℂ) ^ (-s)) {s : ℂ | 0 < s.re} :=
    (differentiableOn_const 1).add hx
  have h1x_ne : ∀ s ∈ {s : ℂ | 0 < s.re}, 1 + (p : ℂ) ^ (-s) ≠ 0 :=
    fun _ hs ↦ one_add_prime_cpow_neg_ne_zero hp hs
  simp only [gammaFactor_def]; split_ifs <;> try exact differentiableOn_const _
  · exact (((differentiableOn_const 2).mul (hx.pow 2)).sub hx).add (differentiableOn_const 1)
  · exact ((differentiableOn_const 1).add hx).add ((differentiableOn_const 2).mul (hx.pow 2))
  · exact (differentiableOn_const 1).sub ((differentiableOn_const _).mul hx)
  · exact (((differentiableOn_const 1).add hx).add
      ((differentiableOn_const 2).mul (hx.pow 2))).div h1x h1x_ne
  · exact (differentiableOn_const 1).add ((differentiableOn_const 2).mul hx)
  · exact ((differentiableOn_const 1).sub ((differentiableOn_const _).mul hx)).div h1x h1x_ne
  · exact (differentiableOn_const 4).div h1x h1x_ne
  · exact h1x.inv h1x_ne
  · exact (differentiableOn_const 2).div h1x h1x_ne
  · exact ((differentiableOn_const 1).sub (hx.pow 2)).inv
      fun _ hs ↦ one_sub_prime_cpow_neg_sq_ne_zero hp hs

/-- Holomorphy (`AnalyticOnNhd`) of `corrCoeff n A B` on `{s : ℂ | 0 < s.re}`. -/
theorem analyticOnNhd_corrCoeff (n : ℕ) (A B : ℤ) :
    AnalyticOnNhd ℂ (corrCoeff n A B) {s : ℂ | 0 < s.re} := by
  let U : Set ℂ := {s : ℂ | 0 < s.re}
  have hdy : DifferentiableOn ℂ (dyadicCorr n A B) U := by
    change DifferentiableOn ℂ (fun s ↦ if 2 ∣ B.natAbs then (1 + (2 : ℂ) ^ (-s))⁻¹ else
      gammaFactor n A B 2 ((2 : ℂ) ^ (-s)) *
        (1 - (2 : ℂ) ^ (-s) * (TauCeti.kroneckerSym (-((n : ℤ) * B)) 2 : ℂ))⁻¹) U
    split_ifs
    · exact ((differentiableOn_const 1).add (differentiableOn_prime_cpow_neg Nat.prime_two)).inv
        fun _ hs ↦ one_add_prime_cpow_neg_ne_zero Nat.prime_two hs
    · refine (differentiableOn_gammaFactor n A B Nat.prime_two).mul (((differentiableOn_const 1).sub
        ((differentiableOn_prime_cpow_neg Nat.prime_two).mul (differentiableOn_const _))).inv
          fun s hs h0 ↦ ?_)
      have hkron : ‖(TauCeti.kroneckerSym (-((n : ℤ) * B)) 2 : ℂ)‖ ≤ 1 := by
        rcases TauCeti.kroneckerSym_trichotomy (-((n : ℤ) * B)) 2 with h | h | h <;> simp [h]
      have hlt := (mul_le_of_le_one_right (norm_nonneg _) hkron).trans_lt
        (norm_prime_cpow_neg_lt_one_re_pos Nat.prime_two hs)
      have h0' :
          1 - ((2 : ℕ) : ℂ) ^ (-s) * (TauCeti.kroneckerSym (-((n : ℤ) * B)) 2 : ℂ) = 0 := h0
      rw [← norm_mul, ← sub_eq_zero.mp h0', norm_one] at hlt; exact lt_irrefl 1 hlt
  exact (((hdy.mul (differentiableOn_finset_prod _ _ fun p hp ↦
    let hp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    ((differentiableOn_const 1).add (differentiableOn_prime_cpow_neg hp')).inv fun _ hs ↦
      one_add_prime_cpow_neg_ne_zero hp' hs)).mul (differentiableOn_finset_prod _ _ fun p hp ↦
        differentiableOn_gammaFactor n A B (Nat.prime_of_mem_primeFactors
          (Finset.mem_filter.mp hp).1)))).analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_re)

private lemma hasProd_mul_finite_support_primes {c u : Nat.Primes → ℂ} {L : ℂ}
    (hu : HasProd u L) (S : Finset Nat.Primes) (hc : ∀ p, p ∉ S → c p = 1) :
    HasProd (fun p ↦ c p * u p) ((∏ p ∈ S, c p) * L) := by
  refine (tendsto_const_nhds.mul hu).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop S] with T hST
  rw [Finset.prod_mul_distrib, Finset.prod_subset hST fun p _ hpS ↦ hc p hpS]

private lemma cpow_neg_two_mul_local (z s : ℂ) : z ^ (-2 * s) = (z ^ (-s)) ^ 2 := by
  rw [show (-2 * s : ℂ) = ((2 : ℕ) : ℂ) * (-s) by push_cast; ring, Complex.cpow_nat_mul]

private lemma prod_natPrimes_filter_eq (m : ℕ) (g : ℕ → ℂ) :
    (∏ p ∈ (m.primeFactors.filter (· ≠ 2)).subtype Nat.Prime, g p.1) =
      ∏ p ∈ m.primeFactors.filter (· ≠ 2), g p :=
  Finset.prod_bij (fun (p : Nat.Primes) _ ↦ (p : ℕ)) (fun _ hp ↦ Finset.mem_subtype.mp hp)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun q hq ↦ ⟨⟨q, Nat.prime_of_mem_primeFactors
      (Finset.mem_filter.mp hq).1⟩, Finset.mem_subtype.mpr hq, rfl⟩) (fun _ _ ↦ rfl)

private noncomputable def eulerCorrFun (n : ℕ) (A B : ℤ) (s : ℂ) (p : Nat.Primes) : ℂ :=
  if p.1 = 2 then dyadicCorr n A B s
  else if p.1 ∣ B.natAbs then (1 + (p.1 : ℂ) ^ (-s))⁻¹
  else if p.1 ∣ A.natAbs then gammaFactor n A B p.1 ((p.1 : ℂ) ^ (-s)) else 1

private lemma dirichletZetaN_euler_factor_eq {n : ℕ} {A B : ℤ} {s : ℂ} (hA : 0 < A)
    (hn_odd : Odd n) (hn_sq : Squarefree n) (hs : 1 < s.re) (ψ_val : Nat.Primes → ℂ)
    (hψ_val : ∀ p : Nat.Primes, ψ_val p = (TauCeti.kroneckerSym (-4 * (n : ℤ) * B) (p : ℕ) : ℂ))
    (p : Nat.Primes) :
    (if ¬ (p : ℕ) ∣ B.natAbs then localZetaPrime n A B (p : ℕ) s else 1) =
      eulerCorrFun n A B s p * ((1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹ * (1 - ((p : ℕ) : ℂ) ^ (-2 * s)) *
        (1 - ψ_val p * ((p : ℕ) : ℂ) ^ (-s))⁻¹) := by
  have hspos : 0 < s.re := by linarith
  have h1x : 1 - ((p : ℕ) : ℂ) ^ (-s) ≠ 0 := fun h0 ↦ lt_irrefl (1 : ℝ) <| by
    have hlt := norm_prime_cpow_neg_lt_one_re_pos p.2 hspos
    rwa [sub_eq_zero.mp h0 |>.symm, norm_one] at hlt
  have h1ax := one_add_prime_cpow_neg_ne_zero p.2 hspos
  by_cases hp2 : p.1 = 2
  · have hψ2 : ψ_val p = 0 := by
      rw [hψ_val p, hp2, Nat.cast_ofNat, TauCeti.kroneckerSym_eq_zero_iff.mpr fun h1 ↦ by
        have hd : 2 ∣ (-4 * (n : ℤ) * B).gcd 2 := by
          rw [Int.gcd_def]; exact Nat.dvd_gcd (Int.natCast_dvd.mp
            (⟨-2 * (n : ℤ) * B, by ring⟩ : ((2 : ℕ) : ℤ) ∣ -4 * (n : ℤ) * B)) dvd_rfl
        rw [h1] at hd; omega, Int.cast_zero]
    rw [eulerCorrFun, ite_eq_left hp2, hψ2, zero_mul, sub_zero, inv_one, mul_one, dyadicCorr_def,
      hp2]
    have h12 : 1 - (2 : ℂ) ^ (-s) ≠ 0 := by simpa [hp2] using h1x
    have h1a2 : 1 + (2 : ℂ) ^ (-s) ≠ 0 := by simpa [hp2] using h1ax
    by_cases h2B : 2 ∣ B.natAbs
    · rw [ite_eq_right (not_not.mpr h2B), ite_eq_left h2B, Nat.cast_ofNat,
        cpow_neg_two_mul_local 2 s]; field_simp [h12, h1a2]; ring
    · rw [ite_eq_left h2B, ite_eq_right h2B,
        localZetaPrime_eq_gammaFactor Nat.prime_two h2B hA hn_odd hn_sq hs, Nat.cast_ofNat]
      field_simp [h12]; norm_num
  · have hψ_odd : ψ_val p = (TauCeti.kroneckerSym (-((n : ℤ) * B)) (p : ℕ) : ℂ) := by
      rw [hψ_val p]; congr 1
      rw [show -4 * (n : ℤ) * B = (-((n : ℤ) * B)) * 2 ^ 2 by ring,
        TauCeti.kroneckerSym_mul_sq (by norm_num) (by
          rw [Int.gcd_eq_natAbs_gcd_natAbs, show (2 : ℤ).natAbs = 2 from rfl, Int.natAbs_natCast,
            ← Nat.coprime_iff_gcd_eq_one]
          exact (p.2.coprime_iff_not_dvd.mpr fun h ↦
            hp2 ((Nat.prime_dvd_prime_iff_eq p.2 Nat.prime_two).mp h)).symm)]
    by_cases hpB : (p : ℕ) ∣ B.natAbs
    · have hψ0 : ψ_val p = 0 := by
        rw [hψ_odd, TauCeti.kroneckerSym_eq_zero_iff.mpr fun h1 ↦ by
          have hd : (p : ℕ) ∣ (-((n : ℤ) * B)).gcd (p : ℕ) := by
            rw [Int.gcd_def]; exact Nat.dvd_gcd (Int.natCast_dvd.mp
              (dvd_neg.mpr (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hpB) n))) dvd_rfl
          rw [h1] at hd; exact p.2.ne_one (Nat.dvd_one.mp hd), Int.cast_zero]
      rw [ite_eq_right (not_not.mpr hpB), hψ0, zero_mul, sub_zero, inv_one, mul_one,
        eulerCorrFun, ite_eq_right hp2, ite_eq_left hpB, cpow_neg_two_mul_local (p : ℕ) s]
      field_simp [h1x, h1ax]; ring
    · rw [ite_eq_left hpB, hψ_odd, localZetaPrime_eq_gammaFactor p.2 hpB hA hn_odd hn_sq hs,
        eulerCorrFun, ite_eq_right hp2, ite_eq_right hpB]
      by_cases hpA : (p : ℕ) ∣ A.natAbs
      · rw [ite_eq_left hpA]; ring
      · rw [ite_eq_right hpA, (gammaFactor_eq_one_of_not_dvd fun h ↦ (p.2.dvd_mul.mp h).elim
          (fun h2 ↦ hp2 ((Nat.prime_dvd_prime_iff_eq p.2 Nat.prime_two).mp h2)) hpA).symm]
        ring

private lemma dirichletZetaN_hasProd_lhs {n : ℕ} {A B : ℤ} {s : ℂ} (hA : 0 < A)
    (hAB : IsCoprime A B) (hn : 0 < n) (hn_odd : Odd n) (hn_sq : Squarefree n) (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦
        if ¬ (p : ℕ) ∣ B.natAbs then localZetaPrime n A B (p : ℕ) s else 1)
      (dirichletZetaN n A B s) := by
  let e : { p : Nat.Primes // ¬ (p : ℕ) ∣ B.natAbs } ≃ { p : ℕ // p.Prime ∧ ¬ p ∣ B.natAbs } :=
    { toFun := fun p ↦ ⟨(p.1 : ℕ), p.1.2, p.2⟩, invFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have he : HasProd (fun p : { p : Nat.Primes // ¬ (p : ℕ) ∣ B.natAbs } ↦
      localZetaPrime n A B (p.1 : ℕ) s) (dirichletZetaN n A B s) :=
    e.hasProd_iff.mpr (dirichletZetaN_eq_tprod hA hAB hn hn_odd hn_sq hs)
  refine ((hasProd_subtype_iff_mulIndicator (s := { p : Nat.Primes | ¬ (p : ℕ) ∣ B.natAbs })
    (f := fun p : Nat.Primes ↦ localZetaPrime n A B (p : ℕ) s)).mp he).congr_fun fun p ↦ ?_
  by_cases hp : (p : ℕ) ∣ B.natAbs <;> simp [hp]

private lemma dirichletZetaN_hasProd_rhs {n : ℕ} {A B : ℤ} {s : ℂ} (hA : 0 < A) (hB : B ≠ 0)
    (hAB : IsCoprime A B) (hs : 1 < s.re) {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) :
    HasProd (fun p : Nat.Primes ↦ eulerCorrFun n A B s p * ((1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹ *
        (1 - ((p : ℕ) : ℂ) ^ (-2 * s)) * (1 - ψ (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s))⁻¹))
      ((riemannZeta s / riemannZeta (2 * s)) * corrCoeff n A B s * ψ.LFunction s) := by
  have hs2 : 1 < (2 * s).re := by simp; linarith
  have hζ₂_inv : HasProd (fun p : Nat.Primes ↦ 1 - ((p : ℕ) : ℂ) ^ (-2 * s))
      (riemannZeta (2 * s))⁻¹ := ((Tendsto.inv₀ (riemannZeta_eulerProduct_hasProd hs2)
        (riemannZeta_ne_zero_of_one_lt_re hs2)).congr fun S ↦ by
      rw [Finset.prod_inv_distrib, inv_inv]
      exact Finset.prod_congr rfl fun p _ ↦ by rw [show -(2 * s) = -2 * s by ring])
  have h12 : HasProd (fun p : Nat.Primes ↦ (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹ *
      (1 - ((p : ℕ) : ℂ) ^ (-2 * s))) (riemannZeta s * (riemannZeta (2 * s))⁻¹) := by
    simpa only [HasProd, Finset.prod_mul_distrib] using
      (riemannZeta_eulerProduct_hasProd hs).mul hζ₂_inv
  have hu_base : HasProd (fun p : Nat.Primes ↦ (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹ *
      (1 - ((p : ℕ) : ℂ) ^ (-2 * s)) * (1 - ψ (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s))⁻¹)
      ((riemannZeta s / riemannZeta (2 * s)) * ψ.LFunction s) := by
    rw [div_eq_mul_inv]; simpa only [HasProd, Finset.prod_mul_distrib] using h12.mul
      (DirichletCharacter.LFunction_eq_LSeries ψ hs ▸
        DirichletCharacter.LSeries_eulerProduct_hasProd ψ hs)
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  let SB : Finset Nat.Primes := (B.natAbs.primeFactors.filter (· ≠ 2)).subtype Nat.Prime
  let SA : Finset Nat.Primes := (A.natAbs.primeFactors.filter (· ≠ 2)).subtype Nat.Prime
  have hdisj : Disjoint SB SA := Finset.disjoint_left.mpr fun p hpB hpA ↦
    p.2.not_dvd_one ((nat_coprime_of_isCoprime hAB).gcd_eq_one ▸ Nat.dvd_gcd
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_subtype.mp hpA)).1)
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_subtype.mp hpB)).1))
  have hp2_SB : p2 ∉ SB := fun h ↦ (Finset.mem_filter.mp (Finset.mem_subtype.mp h)).2 rfl
  have hp2_SA : p2 ∉ SA := fun h ↦ (Finset.mem_filter.mp (Finset.mem_subtype.mp h)).2 rfl
  have hu := hasProd_mul_finite_support_primes (c := eulerCorrFun n A B s) hu_base
    (insert p2 (SB ∪ SA)) fun p hpS ↦ by
    have h1 : p.1 ≠ 2 := fun h ↦ hpS (Finset.mem_insert.mpr (Or.inl (Subtype.ext h)))
    have h2 : ¬ p.1 ∣ B.natAbs := fun h ↦ hpS (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_subtype.mpr (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨p.2, h, Int.natAbs_ne_zero.mpr hB⟩, h1⟩))))
    have h3 : ¬ p.1 ∣ A.natAbs := fun h ↦ hpS (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_subtype.mpr (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨p.2, h, Int.natAbs_ne_zero.mpr hA.ne'⟩, h1⟩))))
    dsimp only [eulerCorrFun]; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
  have hc_prod : ∏ p ∈ insert p2 (SB ∪ SA), eulerCorrFun n A B s p = corrCoeff n A B s := by
    rw [Finset.prod_insert (fun h ↦ (Finset.mem_union.mp h).elim hp2_SB hp2_SA),
      Finset.prod_union hdisj, show eulerCorrFun n A B s p2 = dyadicCorr n A B s by
        dsimp only [eulerCorrFun]; rw [ite_eq_left rfl],
      show ∏ p ∈ SB, eulerCorrFun n A B s p = bOddCorr B s from (Finset.prod_congr rfl fun p hp ↦
        by have hm := Finset.mem_filter.mp (Finset.mem_subtype.mp hp); dsimp only [eulerCorrFun]
           rw [ite_eq_right hm.2, ite_eq_left (Nat.dvd_of_mem_primeFactors hm.1)]).trans
        (bOddCorr_def B s ▸ prod_natPrimes_filter_eq B.natAbs _),
      show ∏ p ∈ SA, eulerCorrFun n A B s p = aCoeffOdd n A B s from (Finset.prod_congr rfl
        fun p hp ↦ by have hm := Finset.mem_filter.mp (Finset.mem_subtype.mp hp)
                      have hnb := Finset.disjoint_right.mp hdisj hp; dsimp only [eulerCorrFun]
                      rw [ite_eq_right hm.2, ite_eq_right fun hB_dvd ↦ hnb
                        (Finset.mem_subtype.mpr (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
                          ⟨p.2, hB_dvd, Int.natAbs_ne_zero.mpr hB⟩, hm.2⟩)),
                        ite_eq_left (Nat.dvd_of_mem_primeFactors hm.1)]).trans
        (aCoeffOdd_def n A B s ▸ prod_natPrimes_filter_eq A.natAbs _), corrCoeff_def, mul_assoc]
  rwa [hc_prod, show corrCoeff n A B s * ((riemannZeta s / riemannZeta (2 * s)) * ψ.LFunction s) =
    (riemannZeta s / riemannZeta (2 * s)) * corrCoeff n A B s * ψ.LFunction s by ring] at hu

/-- Exact Euler product factorization for `dirichletZetaN`: for `0 < A`, `B ≠ 0`, `IsCoprime A B`,
`0 < n`, `Odd n`, `Squarefree n`, and `1 < s.re`,
`dirichletZetaN n A B s = (riemannZeta s / riemannZeta (2 * s)) * corrCoeff n A B s *
  (TauCeti.kroneckerChar ℂ (-4 * (n : ℤ) * B) h4D h4D0).LFunction s`. -/
theorem dirichletZetaN_eq_mul_LFunction {n : ℕ} {A B : ℤ} {s : ℂ} (hA : 0 < A) (hB : B ≠ 0)
    (hAB : IsCoprime A B) (hn : 0 < n) (hn_odd : Odd n) (hn_sq : Squarefree n) (hs : 1 < s.re)
    (h4D : -4 * (n : ℤ) * B ≡ 0 [ZMOD 4] ∨ -4 * (n : ℤ) * B ≡ 1 [ZMOD 4] :=
      Or.inl (Int.modEq_zero_iff_dvd.mpr ⟨-((n : ℤ) * B), by ring⟩))
    (h4D0 : -4 * (n : ℤ) * B ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Int.natCast_ne_zero.mpr hn.ne')) hB) :
    dirichletZetaN n A B s =
      (riemannZeta s / riemannZeta (2 * s)) * corrCoeff n A B s *
        @DirichletCharacter.LFunction (-4 * (n : ℤ) * B).natAbs
          ⟨Int.natAbs_ne_zero.mpr h4D0⟩
          (TauCeti.kroneckerChar ℂ (-4 * (n : ℤ) * B) h4D h4D0) s := by
  let _ : NeZero (-4 * (n : ℤ) * B).natAbs := ⟨Int.natAbs_ne_zero.mpr h4D0⟩
  let ψ := TauCeti.kroneckerChar ℂ (-4 * (n : ℤ) * B) h4D h4D0
  exact (dirichletZetaN_hasProd_lhs hA hAB hn hn_odd hn_sq hs).unique
    ((dirichletZetaN_hasProd_rhs hA hB hAB hs ψ).congr_fun
      (dirichletZetaN_euler_factor_eq hA hn_odd hn_sq hs (fun p ↦ ψ (p : ℕ))
        (fun p ↦ TauCeti.kroneckerChar_natCast h4D h4D0 (p : ℕ))))

/-- Explicit witness at $A = 1, B = 1, n = 1, s = 2$ showing that omitting the $p = 2$ Euler
factor and odd-$B$ correction from `dirichletZetaN_eq_mul_LFunction` yields a strictly different
value: `dirichletZetaN 1 1 1 2 ≠ (riemannZeta 2 / riemannZeta 4) * aCoeff 1 1 1 2 *
(TauCeti.kroneckerChar ℂ (-4) ...).LFunction 2`. -/
theorem erratum_line346_euler_witness
    (h4D : (-4 : ℤ) ≡ 0 [ZMOD 4] ∨ (-4 : ℤ) ≡ 1 [ZMOD 4] := Or.inl rfl)
    (h4D0 : (-4 : ℤ) ≠ 0 := by decide) :
    dirichletZetaN 1 1 1 2 ≠
      (riemannZeta 2 / riemannZeta 4) * aCoeff 1 1 1 2 *
        @DirichletCharacter.LFunction (-4 : ℤ).natAbs ⟨by decide⟩
          (TauCeti.kroneckerChar ℂ (-4) h4D h4D0) 2 := by
  let _ : NeZero (-4 : ℤ).natAbs := ⟨by decide⟩
  let ψ := TauCeti.kroneckerChar ℂ (-4) h4D h4D0
  have hL_eq : dirichletZetaN 1 1 1 2 = (riemannZeta 2 / riemannZeta 4) * corrCoeff 1 1 1 2 *
      ψ.LFunction 2 := by
    have h := dirichletZetaN_eq_mul_LFunction (n := 1) (A := 1) (B := 1) (s := 2)
      one_pos one_ne_zero isCoprime_one_left one_pos odd_one squarefree_one (by norm_num)
    rw [show (2 : ℂ) * 2 = 4 by norm_num] at h; convert h <;> norm_num
  have hx : ((2 : ℂ) ^ (-2 : ℂ)) = (1 / 4 : ℂ) := by
    rw [show (-2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]; norm_num
  have hk : TauCeti.kroneckerSym (-(((1 : ℕ) : ℤ) * (1 : ℤ))) 2 = 1 :=
    (TauCeti.kroneckerSym_two_right _).trans (by decide)
  have hg : gammaFactor 1 1 1 2 ((2 : ℂ) ^ (-2 : ℂ)) = 3 / 4 := by
    rw [hx, gammaFactor_def, ite_eq_right (by decide), ite_eq_left rfl]; dsimp only
    rw [ite_eq_left (by simp), ite_eq_right (by decide), ite_eq_right (by decide), hk]; norm_num
  rw [hL_eq, show corrCoeff 1 1 1 2 = 1 by
      rw [corrCoeff_def, dyadicCorr_def, ite_eq_right (by decide : ¬ 2 ∣ (1 : ℤ).natAbs), hg,
        hk, hx, bOddCorr_def, aCoeffOdd_def]; simp; norm_num,
    show aCoeff 1 1 1 2 = 3 / 4 by rw [aCoeff_def, Int.natAbs_one, mul_one,
      Nat.prime_two.primeFactors, Finset.prod_singleton, Nat.cast_ofNat, hg]]
  intro heq; exact (mul_left_cancel₀ (div_ne_zero (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
    (riemannZeta_ne_zero_of_one_lt_re (by norm_num))) (mul_right_cancel₀ (by
      rw [DirichletCharacter.LFunction_eq_LSeries ψ (by norm_num),
        ← DirichletCharacter.LSeries_eq_exp_LSeries ψ (by norm_num)]; exact Complex.exp_ne_zero _)
      heq) |> fun h ↦ by norm_num at h)

/-! ### 3. Character Orthogonality, $k$--$n$ Swap, and Square-Free Factorization -/

/-- Orthogonality indicator on `(ZMod M)ˣ` via `DirichletCharacter.sum_char_inv_mul_char_eq`. -/
theorem indicator_modEq_eq_sum_dirichletCharacter (M : ℕ) [NeZero M] (j : ZMod M)
    (hj : IsUnit j) (n : ℕ) : (if (n : ZMod M) = j then (1 : ℂ) else 0) =
      (M.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ M, (χ j)⁻¹ * χ n := by
  have hinv : ∀ χ : DirichletCharacter ℂ M, (χ j)⁻¹ = χ j⁻¹ := fun χ ↦ (eq_inv_of_mul_eq_one_left
    (by rw [← map_mul, (ZMod.inv_mul_eq_one_of_isUnit hj j).mpr rfl, map_one])).symm
  simp_rw [hinv, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hj]
  have htot : (M.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos M)).ne'
  by_cases h : (n : ZMod M) = j <;> simp [h, inv_mul_cancel₀ htot, Ne.symm]

/-- Odd-index expansion of `L(s₁, (-4 t n B / ·))` splitting `t`, `B`, and `n` Jacobi symbols. -/
theorem LFunction_kroneckerChar_mul_eq_tsum_odd {t n : ℕ} {B : ℤ} {s₁ : ℂ}
    (ht : 0 < t) (hn : 0 < n) (hB : B ≠ 0) (hs₁ : 1 < s₁.re)
    (h4D : -4 * ((t * n : ℕ) : ℤ) * B ≡ 0 [ZMOD 4] ∨ -4 * ((t * n : ℕ) : ℤ) * B ≡ 1 [ZMOD 4] :=
      Or.inl (Int.modEq_zero_iff_dvd.mpr ⟨-(((t * n : ℕ) : ℤ) * B), by ring⟩))
    (h4D0 : -4 * ((t * n : ℕ) : ℤ) * B ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Int.natCast_ne_zero.mpr (mul_pos ht hn).ne')) hB) :
    @DirichletCharacter.LFunction (-4 * ((t * n : ℕ) : ℤ) * B).natAbs
        ⟨Int.natAbs_ne_zero.mpr h4D0⟩
        (TauCeti.kroneckerChar ℂ (-4 * ((t * n : ℕ) : ℤ) * B) h4D h4D0) s₁ =
      ∑' k : { k : ℕ // Odd k },
        (jacobiSym (-(t : ℤ) * B) k.1 : ℂ) * (jacobiSym (n : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁ := by
  let _ : NeZero (-4 * ((t * n : ℕ) : ℤ) * B).natAbs := ⟨Int.natAbs_ne_zero.mpr h4D0⟩
  let ψ := TauCeti.kroneckerChar ℂ (-4 * ((t * n : ℕ) : ℤ) * B) h4D h4D0
  rw [DirichletCharacter.LFunction_eq_LSeries ψ hs₁, LSeries,
    ← tsum_subtype_eq_of_support_subset (s := { k : ℕ | Odd k }) fun k hk ↦ by
      by_contra hodd; apply hk
      rcases eq_or_ne k 0 with rfl | hk0
      · exact LSeries.term_zero _ _
      · obtain ⟨q, hq⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)
        have hg : (-4 * ((t * n : ℕ) : ℤ) * B).gcd k ≠ 1 := fun h1 ↦ by
          have hd : 2 ∣ (-4 * ((t * n : ℕ) : ℤ) * B).gcd k := by
            rw [Int.gcd_def]; exact Nat.dvd_gcd (Int.natCast_dvd.mp (⟨-(((t * n : ℕ) : ℤ) * B * 2),
              by ring⟩ : ((2 : ℕ) : ℤ) ∣ -4 * ((t * n : ℕ) : ℤ) * B)) (⟨q, hq⟩ : 2 ∣ k)
          rw [h1] at hd; omega
        rw [LSeries.term_of_ne_zero hk0, TauCeti.kroneckerChar_natCast h4D h4D0 k,
          TauCeti.kroneckerSym_eq_zero_iff.mpr hg, Int.cast_zero, zero_div]]
  refine tsum_congr fun k ↦ ?_
  have hcop2k : (2 : ℤ).gcd (k.1 : ℤ) = 1 := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs, show (2 : ℤ).natAbs = 2 from rfl, Int.natAbs_natCast,
      ← Nat.coprime_iff_gcd_eq_one]; exact Nat.coprime_two_left.mpr k.2
  rw [LSeries.term_of_ne_zero k.2.pos.ne', TauCeti.kroneckerChar_natCast h4D h4D0 k.1,
    show -4 * ((t * n : ℕ) : ℤ) * B = (-(t : ℤ) * B * (n : ℤ)) * 2 ^ 2 by push_cast; ring,
    TauCeti.kroneckerSym_mul_sq (by norm_num) hcop2k, TauCeti.kroneckerSym_eq_jacobiSym _ k.2,
    jacobiSym.mul_left, Int.cast_mul]

/-- The Jacobi symbol `n ↦ (n / k)` as a Dirichlet character modulo odd `k`. -/
noncomputable def jacobiDirichletChar (k : ℕ) (hk : Odd k) : DirichletCharacter ℂ k :=
  have _ : NeZero k := ⟨hk.pos.ne'⟩
  { toFun := fun x ↦ (jacobiSym (x.val : ℤ) k : ℂ)
    map_one' := by
      by_cases hk1 : k = 1
      · subst hk1; simp
      · have _ : Fact (1 < k) := ⟨lt_of_le_of_ne hk.pos (Ne.symm hk1)⟩
        simp [ZMod.val_one, jacobiSym.one_left]
    map_mul' := fun x y ↦ by
      rw [ZMod.val_mul, Int.natCast_mod, Int.natCast_mul,
        ← jacobiSym.mod_left ((x.val : ℤ) * (y.val : ℤ)) k, jacobiSym.mul_left, Int.cast_mul]
    map_nonunit' := fun x hx ↦ by
      have hg : (x.val : ℤ).gcd k ≠ 1 := by
        rw [Int.gcd_natCast_natCast]; rwa [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime] at hx
      rw [jacobiSym.eq_zero_iff_not_coprime.mpr hg, Int.cast_zero] }

/-- Evaluation of `jacobiDirichletChar k hk` on natural numbers. -/
@[simp] theorem jacobiDirichletChar_natCast (k : ℕ) (hk : Odd k) (n : ℕ) :
    jacobiDirichletChar k hk n = (jacobiSym (n : ℤ) k : ℂ) :=
  have _ : NeZero k := ⟨hk.pos.ne'⟩
  by rw [jacobiDirichletChar]; change (jacobiSym ((n : ZMod k).val : ℤ) k : ℂ) = _
     rw [ZMod.val_natCast, Int.natCast_mod, ← jacobiSym.mod_left (n : ℤ) k]

/-- Twisting a Dirichlet character `χ` mod `M` by `jacobiDirichletChar k hk` mod `M * k`. -/
noncomputable def twistChar {M : ℕ} (χ : DirichletCharacter ℂ M) (k : ℕ) (hk : Odd k) :
    DirichletCharacter ℂ (M * k) :=
  χ.changeLevel (dvd_mul_right M k) * (jacobiDirichletChar k hk).changeLevel (dvd_mul_left k M)

/-- For all `n : ℕ`, `twistChar χ k hk n = χ n * (jacobiSym (n : ℤ) k : ℂ)`. -/
@[simp] theorem twistChar_natCast {M : ℕ} (χ : DirichletCharacter ℂ M) {k : ℕ}
    (hk : Odd k) (n : ℕ) : twistChar χ k hk n = χ n * (jacobiSym (n : ℤ) k : ℂ) := by
  have _ : NeZero k := ⟨hk.pos.ne'⟩
  by_cases hcop : Nat.Coprime n (M * k)
  · have hcop_int : IsCoprime (n : ℤ) ((M * k : ℕ) : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]; exact hcop
    rw [twistChar, MulChar.mul_apply, ← Int.cast_natCast n,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' _ (dvd_mul_right M k) hcop_int,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' _ (dvd_mul_left k M) hcop_int]
    simp only [Int.cast_natCast, jacobiDirichletChar_natCast]
  · have hnc_int : ¬ IsCoprime (n : ℤ) ((M * k : ℕ) : ℤ) := fun h ↦ by
      have h' := Int.isCoprime_iff_nat_coprime.mp h; rw [Int.natAbs_natCast] at h'; exact hcop h'
    rw [show twistChar χ k hk (n : ZMod (M * k)) = 0 from by
      simpa only [Int.cast_natCast] using
        ((twistChar χ k hk).apply_eq_zero_iff (n : ℤ)).mpr hnc_int]
    rcases not_and_or.mp (mt (fun (h : Nat.Coprime n M ∧ Nat.Coprime n k) ↦
        h.1.mul_right h.2) hcop) with hM | hk_nc
    · have hM' : ¬ IsCoprime (n : ℤ) M := fun h ↦
        hM (by simpa using Int.isCoprime_iff_nat_coprime.mp h)
      rw [show χ (n : ZMod M) = 0 from by
        simpa only [Int.cast_natCast] using (χ.apply_eq_zero_iff (n : ℤ)).mpr hM', zero_mul]
    · rw [jacobiSym.eq_zero_iff_not_coprime.mpr (by rwa [Int.gcd_natCast_natCast]),
        Int.cast_zero, mul_zero]

private lemma norm_kron_term_le {a b : ℤ} {k : ℕ} (hk : 0 < k) {s : ℂ} :
    ‖(jacobiSym a k : ℂ) * (jacobiSym b k : ℂ) / (k : ℂ) ^ s‖ ≤ (k : ℝ) ^ (-s.re) := by
  have hle : ∀ z : ℤ, ‖(jacobiSym z k : ℂ)‖ ≤ 1 := fun z ↦ by
    rcases jacobiSym.trichotomy z k with h | h | h <;> simp [h]
  have hmul_le : ‖(jacobiSym a k : ℂ)‖ * ‖(jacobiSym b k : ℂ)‖ ≤ 1 := by
    simpa only [one_mul] using mul_le_mul (hle a) (hle b) (norm_nonneg _) zero_le_one
  rw [norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos hk, Real.rpow_neg (Nat.cast_nonneg k),
    div_eq_mul_inv]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hmul_le
    (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg k) _))

/-- Square-free Euler product factorization for an arbitrary Dirichlet character `η` on
`1 < s.re`: `∑' n square-free, η n / n ^ s = L(s, η) / L(2s, η ^ 2)`. -/
theorem tsum_dirichletChar_div_eq_LFunction_div {N : ℕ} [NeZero N] (η : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    (∑' n : { n : ℕ // 0 < n ∧ Squarefree n }, η n / (n : ℂ) ^ s) =
      η.LFunction s / (η ^ 2).LFunction (2 * s) := by
  let f : ℕ → ℂ := fun n ↦ if 0 < n ∧ Squarefree n then η n / (n : ℂ) ^ s else 0
  have hf_sub : (∑' n : ℕ, f n) = ∑' n : { n : ℕ // 0 < n ∧ Squarefree n }, η n / (n : ℂ) ^ s :=
    (tsum_subtype_eq_of_support_subset (s := { n : ℕ | 0 < n ∧ Squarefree n }) fun n hn ↦ by
      by_contra h; exact hn (by dsimp [f]; rw [ite_eq_right (by simpa using h)])).symm.trans
      (tsum_congr fun n ↦ ite_eq_left n.2)
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := fun {m n} hmn ↦ by
    by_cases hm : 0 < m ∧ Squarefree m <;> by_cases hn : 0 < n ∧ Squarefree n
    · simp only [f, ite_eq_left (⟨Nat.mul_pos hm.1 hn.1, Nat.squarefree_mul_iff.mpr
        ⟨hmn, hm.2, hn.2⟩⟩ : 0 < m * n ∧ Squarefree (m * n)), ite_eq_left hm, ite_eq_left hn,
        Nat.cast_mul, map_mul]
      rw [← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n,
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)]; ring
    · simp only [f, ite_eq_right (fun h : 0 < m * n ∧ Squarefree (m * n) ↦ hn
        ⟨Nat.pos_of_mul_pos_left h.1, (Nat.squarefree_mul_iff.mp h.2).2.2⟩), ite_eq_right hn,
        mul_zero]
    all_goals simp only [f, ite_eq_right (fun h : 0 < m * n ∧ Squarefree (m * n) ↦ hm
      ⟨Nat.pos_of_mul_pos_right h.1, (Nat.squarefree_mul_iff.mp h.2).2.1⟩), ite_eq_right hm,
      zero_mul]
  have hsum : Summable (fun n ↦ ‖f n‖) :=
    (Real.summable_nat_rpow_inv.mpr hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      dsimp only [f]; split_ifs with hn
      · rw [norm_div, Complex.norm_natCast_cpow_of_pos hn.1, div_eq_mul_inv]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (η.norm_le_one n)
          (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      · rw [norm_zero]; positivity
  have hep' : HasProd (fun p : Nat.Primes ↦ 1 + η p * ((p : ℕ) : ℂ) ^ (-s)) (∑' n : ℕ, f n) := by
    refine (EulerProduct.eulerProduct_hasProd (by simp [f]) hmul hsum (by simp [f])).congr_fun
      fun p ↦ ?_
    have h0_fin : ∑' e : ℕ, f (p.1 ^ e) = ∑ e ∈ Finset.range 2, f (p.1 ^ e) :=
      tsum_eq_sum fun e he ↦ ite_eq_right fun h ↦ p.2.not_isUnit
        (h.2 p.1 (sq p.1 ▸ pow_dvd_pow p.1 (Nat.le_of_not_lt (Finset.mem_range.not.mp he))))
    rw [h0_fin, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
      show f 1 = 1 by simp [f]]; simp only [f, ite_eq_left (⟨p.2.pos, p.2.squarefree⟩ :
        0 < p.1 ∧ Squarefree p.1), div_eq_mul_inv, ← Complex.cpow_neg]
  have hs2 : 1 < (2 * s).re := by simp; linarith
  have hL₁ := DirichletCharacter.LFunction_eq_LSeries η hs ▸
    DirichletCharacter.LSeries_eulerProduct_hasProd η hs
  have hL₂_ne : (η ^ 2).LFunction (2 * s) ≠ 0 := by
    rw [DirichletCharacter.LFunction_eq_LSeries _ hs2,
      ← DirichletCharacter.LSeries_eq_exp_LSeries _ hs2]; exact Complex.exp_ne_zero _
  have hL₂_inv : HasProd (fun p : Nat.Primes ↦ 1 - (η p) ^ 2 * ((p : ℕ) : ℂ) ^ (-2 * s))
      ((η ^ 2).LFunction (2 * s))⁻¹ :=
    (Tendsto.inv₀ (DirichletCharacter.LFunction_eq_LSeries (η ^ 2) hs2 ▸
      DirichletCharacter.LSeries_eulerProduct_hasProd (η ^ 2) hs2) hL₂_ne).congr fun S ↦ by
      rw [Finset.prod_inv_distrib, inv_inv]
      exact Finset.prod_congr rfl fun p _ ↦ by
        simp only [pow_two, MulChar.mul_apply, show -(2 * s) = -2 * s by ring]
  have h12 : HasProd (fun p : Nat.Primes ↦ (1 - η p * ((p : ℕ) : ℂ) ^ (-s))⁻¹ *
      (1 - (η p) ^ 2 * ((p : ℕ) : ℂ) ^ (-2 * s))) (η.LFunction s * ((η ^ 2).LFunction (2 * s))⁻¹) :=
    by simpa only [HasProd, Finset.prod_mul_distrib] using hL₁.mul hL₂_inv
  have hrhs : HasProd (fun p : Nat.Primes ↦ 1 + η p * ((p : ℕ) : ℂ) ^ (-s))
      (η.LFunction s / (η ^ 2).LFunction (2 * s)) := by
    rw [div_eq_mul_inv]; refine h12.congr_fun fun p ↦ ?_
    have h1x : 1 - η p * ((p : ℕ) : ℂ) ^ (-s) ≠ 0 := fun h0 ↦ lt_irrefl (1 : ℝ) <| by
      have hnorm : ‖η p * ((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos p.2.pos, Complex.neg_re]
        exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (η.norm_le_one p.1)).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg
          (by exact_mod_cast p.2.one_lt) (by linarith))
      rwa [← sub_eq_zero.mp h0, norm_one] at hnorm
    rw [cpow_neg_two_mul_local (p : ℕ) s]; field_simp [h1x]; ring
  exact hf_sub.symm.trans (hep'.unique hrhs)

/-- Square-free Euler-product evaluation of `∑' n square-free, χ n * (n / k) / n ^ s`. -/
theorem tsum_squarefree_dirichletChar_mul_jacobiSym {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) {k : ℕ} (hk : Odd k) {s : ℂ} (hs : 1 < s.re) :
    (∑' n : { n : ℕ // 0 < n ∧ Squarefree n },
        χ n.1 * (jacobiSym (n.1 : ℤ) k : ℂ) / (n.1 : ℂ) ^ s) =
      @DirichletCharacter.LFunction (M * k) ⟨mul_ne_zero (NeZero.ne M) hk.pos.ne'⟩
          (twistChar χ k hk) s /
        @DirichletCharacter.LFunction (M * k) ⟨mul_ne_zero (NeZero.ne M) hk.pos.ne'⟩
          ((twistChar χ k hk) ^ 2) (2 * s) :=
  have _ : NeZero (M * k) := ⟨mul_ne_zero (NeZero.ne M) hk.pos.ne'⟩
  (tsum_congr fun n ↦ by rw [← twistChar_natCast χ hk]).trans
    (tsum_dirichletChar_div_eq_LFunction_div (twistChar χ k hk) hs)

/-- Character-orthogonality unit-fiber weight
`φ(M)⁻¹ ∑_{j ∈ (ZMod M)ˣ} χ(j)⁻¹ corrCoeff (t * j.val) A B s₁`. -/
noncomputable def unitFiberCharWeight (A B : ℤ) (M t : ℕ)
    (χ : DirichletCharacter ℂ M) (s₁ : ℂ) : ℂ :=
  if hM : 0 < M then have _ : NeZero M := ⟨hM.ne'⟩
    (M.totient : ℂ)⁻¹ * ∑ j : (ZMod M)ˣ, (χ j.1)⁻¹ * corrCoeff (t * j.1.val) A B s₁ else 0

/-- Definitional unfolding of `unitFiberCharWeight`. -/
theorem unitFiberCharWeight_def (A B : ℤ) (M t : ℕ) [NeZero M]
    (χ : DirichletCharacter ℂ M) (s₁ : ℂ) :
    unitFiberCharWeight A B M t χ s₁ =
      (M.totient : ℂ)⁻¹ * ∑ j : (ZMod M)ˣ, (χ j.1)⁻¹ * corrCoeff (t * j.1.val) A B s₁ :=
  dite_eq_left (NeZero.pos M)

private noncomputable def kronL (t n : ℕ) (B : ℤ) (s : ℂ) : ℂ :=
  if h : 0 < t ∧ 0 < n ∧ B ≠ 0 then
    @DirichletCharacter.LFunction (-4 * ((t * n : ℕ) : ℤ) * B).natAbs
      ⟨Int.natAbs_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num)
        (Int.natCast_ne_zero.mpr (mul_pos h.1 h.2.1).ne')) h.2.2)⟩
      (TauCeti.kroneckerChar ℂ (-4 * ((t * n : ℕ) : ℤ) * B) (Or.inl (Int.modEq_zero_iff_dvd.mpr
        ⟨-(((t * n : ℕ) : ℤ) * B), by ring⟩)) (mul_ne_zero (mul_ne_zero (by norm_num)
          (Int.natCast_ne_zero.mpr (mul_pos h.1 h.2.1).ne')) h.2.2)) s else 0

private lemma coprime_two_mul_iff_coprime_eight_mul (k n : ℕ) :
    Nat.Coprime n (2 * k) ↔ Nat.Coprime n (8 * k) := by
  conv_rhs => rw [show 8 * k = 4 * (2 * k) by ring, Nat.coprime_mul_iff_right,
    show (4 : ℕ) = 2 ^ 2 by decide, Nat.coprime_pow_right_iff (by decide : 0 < 2)]
  exact ⟨fun h ↦ ⟨h.coprime_dvd_right (dvd_mul_right 2 k), h⟩, fun h ↦ h.2⟩

private lemma zeta_step1_squarefree_coprime {A B : ℤ} {t K M : ℕ} {s₁ s₂ : ℂ}
    (hA : 0 < A) (hB : B ≠ 0) (hAB : IsCoprime A B) (ht : 0 < t) (ht_odd : Odd t)
    (ht_sq : Squarefree t) (h8AM : 8 * A.natAbs ∣ M)
    (hcop_iff : ∀ n', Nat.Coprime n' K ↔ Nat.Coprime n' M)
    (ht_cop : ∀ n', Nat.Coprime n' K → Nat.Coprime t n') (hs₁ : 1 < s₁.re) :
    (∑' n' : { n' : ℕ // 0 < n' ∧ Squarefree n' ∧ Nat.Coprime n' K },
        dirichletZetaN (t * n'.1) A B s₁ / ((t * n'.1 : ℕ) : ℂ) ^ s₂) =
      (riemannZeta s₁ / riemannZeta (2 * s₁)) * (t : ℂ) ^ (-s₂) *
        ∑' n' : { n' : ℕ // 0 < n' ∧ Squarefree n' }, if Nat.Coprime n'.1 K then
          corrCoeff (t * n'.1) A B s₁ * kronL t n'.1 B s₁ / (n'.1 : ℂ) ^ s₂ else 0 := by
  let F : ℕ → ℂ := fun n' ↦ corrCoeff (t * n') A B s₁ * kronL t n' B s₁ / (n' : ℂ) ^ s₂
  have hsplit : ∀ n' : { n' : ℕ // 0 < n' ∧ Squarefree n' ∧ Nat.Coprime n' K },
      dirichletZetaN (t * n'.1) A B s₁ / ((t * n'.1 : ℕ) : ℂ) ^ s₂ =
        ((riemannZeta s₁ / riemannZeta (2 * s₁)) * (t : ℂ) ^ (-s₂)) * F n'.1 := fun n' ↦ by
    have hn'_odd := Nat.coprime_two_right.mp (((hcop_iff n'.1).mp n'.2.2.2).coprime_dvd_right
      (dvd_trans ⟨4 * A.natAbs, by ring⟩ h8AM))
    rw [dirichletZetaN_eq_mul_LFunction hA hB hAB (mul_pos ht n'.2.1) (ht_odd.mul hn'_odd)
      (Nat.squarefree_mul_iff.mpr ⟨ht_cop n'.1 n'.2.2.2, ht_sq, n'.2.2.1⟩) hs₁]
    simp only [F, kronL, dite_eq_left (⟨ht, n'.2.1, hB⟩ : 0 < t ∧ 0 < n'.1 ∧ B ≠ 0), Nat.cast_mul]
    rw [← Complex.ofReal_natCast t, ← Complex.ofReal_natCast n'.1,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg t) (Nat.cast_nonneg n'.1),
      Complex.cpow_neg]; ring
  rw [tsum_congr hsplit, tsum_mul_left]; congr 1
  exact tsum_subtype_eq_tsum_ite_of_equiv (fun n' : { n' : ℕ // 0 < n' ∧ Squarefree n' } ↦
      Nat.Coprime n'.1 K) F Subtype.val Subtype.val (fun n' ↦ ⟨n'.1, n'.2.1, n'.2.2.1⟩)
    (fun n' hn' ↦ ⟨n'.1, n'.2.1, n'.2.2, hn'⟩) (fun n' ↦ n'.2.2.2) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl)

private lemma zeta_step2_char_fiber {A B : ℤ} {t K M : ℕ} [NeZero M] {s₁ s₂ : ℂ}
    (hB : B ≠ 0) (ht : 0 < t) (h8AM : 8 * A.natAbs ∣ M)
    (hcop_iff : ∀ n', Nat.Coprime n' K ↔ Nat.Coprime n' M) (hs₁ : 1 < s₁.re)
    (n' : { n' : ℕ // 0 < n' ∧ Squarefree n' }) :
    (if Nat.Coprime n'.1 K then
        corrCoeff (t * n'.1) A B s₁ * kronL t n'.1 B s₁ / (n'.1 : ℂ) ^ s₂ else 0) =
      ∑ χ : DirichletCharacter ℂ M, unitFiberCharWeight A B M t χ s₁ *
        (χ n'.1 * (∑' k : { k : ℕ // Odd k }, (jacobiSym (-(t : ℤ) * B) k.1 : ℂ) *
          (jacobiSym (n'.1 : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁) / (n'.1 : ℂ) ^ s₂) := by
  have hfib : (if Nat.Coprime n'.1 K then corrCoeff (t * n'.1) A B s₁ else 0) =
      ∑ j : (ZMod M)ˣ,
        (if (n'.1 : ZMod M) = j.1 then (1 : ℂ) else 0) * corrCoeff (t * j.1.val) A B s₁ := by
    by_cases hcop : Nat.Coprime n'.1 K
    · have hu := (ZMod.isUnit_iff_coprime n'.1 M).mpr ((hcop_iff n'.1).mp hcop)
      rw [ite_eq_left hcop, Finset.sum_eq_single_of_mem hu.unit (Finset.mem_univ _)]
      · rw [ite_eq_left (IsUnit.unit_spec hu).symm, one_mul]
        exact corrCoeff_congr ((((ZMod.natCast_eq_natCast_iff _ _ M).mp
          (by rw [ZMod.natCast_zmod_val, IsUnit.unit_spec])).of_dvd h8AM).mul_left t)
      · intro _ _ hj
        rw [ite_eq_right (fun h ↦ hj (Units.ext (h.symm.trans (IsUnit.unit_spec hu)))), zero_mul]
    · have hnu : ¬ IsUnit (n'.1 : ZMod M) := fun hu ↦
        hcop ((hcop_iff n'.1).mpr ((ZMod.isUnit_iff_coprime n'.1 M).mp hu))
      rw [ite_eq_right hcop]; exact (Finset.sum_eq_zero fun j _ ↦ by
        rw [ite_eq_right (fun h ↦ hnu (by rw [h]; exact j.isUnit)), zero_mul]).symm
  rw [show (if Nat.Coprime n'.1 K then corrCoeff (t * n'.1) A B s₁ * kronL t n'.1 B s₁ /
      (n'.1 : ℂ) ^ s₂ else 0) = (if Nat.Coprime n'.1 K then corrCoeff (t * n'.1) A B s₁ else 0) *
      (kronL t n'.1 B s₁ / (n'.1 : ℂ) ^ s₂) by split_ifs <;> ring, hfib,
    show kronL t n'.1 B s₁ = ∑' k : { k : ℕ // Odd k }, (jacobiSym (-(t : ℤ) * B) k.1 : ℂ) *
      (jacobiSym (n'.1 : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁ by
        simp only [kronL, dite_eq_left (⟨ht, n'.2.1, hB⟩ : 0 < t ∧ 0 < n'.1 ∧ B ≠ 0)]
        exact LFunction_kroneckerChar_mul_eq_tsum_odd ht n'.2.1 hB hs₁]
  simp_rw [indicator_modEq_eq_sum_dirichletCharacter M _ (Units.isUnit _) n'.1,
    Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [unitFiberCharWeight_def, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma summable_odd_rpow {s : ℂ} (hs : 1 < s.re) :
    Summable fun k : { k : ℕ // Odd k } ↦ (k.1 : ℝ) ^ (-s.re) :=
  ((Real.summable_nat_rpow_inv.mpr hs).comp_injective Subtype.val_injective).congr
    fun k ↦ by simp [Real.rpow_neg (Nat.cast_nonneg k.1)]

private lemma zeta_step3_comm_chi (M : ℕ) (t : ℕ) (B : ℤ) {s₁ s₂ : ℂ}
    (W : DirichletCharacter ℂ M → ℂ) (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    (∑' n' : { n' : ℕ // 0 < n' ∧ Squarefree n' }, ∑ χ : DirichletCharacter ℂ M, W χ *
        (χ n'.1 * (∑' k : { k : ℕ // Odd k }, (jacobiSym (-(t : ℤ) * B) k.1 : ℂ) *
          (jacobiSym (n'.1 : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁) / (n'.1 : ℂ) ^ s₂)) =
      ∑ χ : DirichletCharacter ℂ M, W χ * ∑' n' : { n' : ℕ // 0 < n' ∧ Squarefree n' },
        χ n'.1 * (∑' k : { k : ℕ // Odd k }, (jacobiSym (-(t : ℤ) * B) k.1 : ℂ) *
          (jacobiSym (n'.1 : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁) / (n'.1 : ℂ) ^ s₂ := by
  have h1 := summable_odd_rpow hs₁
  have h2 := (Real.summable_nat_rpow_inv.mpr hs₂).comp_injective
    (Subtype.val_injective : Function.Injective (Subtype.val :
      { n' : ℕ // 0 < n' ∧ Squarefree n' } → ℕ))
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, ∀ n' : { n' : ℕ // 0 < n' ∧ Squarefree n' },
      ‖∑' k : { k : ℕ // Odd k }, (jacobiSym (-(t : ℤ) * B) k.1 : ℂ) *
        (jacobiSym (n'.1 : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁‖ ≤ C₁ :=
    ⟨∑' k : { k : ℕ // Odd k }, (k.1 : ℝ) ^ (-s₁.re), fun n' ↦
      have hk := h1.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k : { k : ℕ // Odd k } ↦
        (norm_kron_term_le k.2.pos : ‖(jacobiSym (-(t : ℤ) * B) k.1 : ℂ) *
          (jacobiSym (n'.1 : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁‖ ≤ _)
      (norm_tsum_le_tsum_norm hk).trans (hk.tsum_le_tsum (fun k ↦ norm_kron_term_le k.2.pos) h1)⟩
  have hsum_chi : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ M)),
      Summable fun n' : { n' : ℕ // 0 < n' ∧ Squarefree n' } ↦ W χ * (χ n'.1 *
        (∑' k : { k : ℕ // Odd k }, (jacobiSym (-(t : ℤ) * B) k.1 : ℂ) *
          (jacobiSym (n'.1 : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁) / (n'.1 : ℂ) ^ s₂) := fun χ _ ↦ by
    refine (((h2.mul_left C₁).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n' ↦ ?_).of_norm).mul_left
      (W χ)
    rw [norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos n'.2.1, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    simpa only [one_mul] using mul_le_mul (χ.norm_le_one (n'.1 : ZMod M)) (hC₁ n')
      (norm_nonneg _) zero_le_one
  rw [Summable.tsum_finsetSum hsum_chi]; exact Finset.sum_congr rfl fun χ _ ↦ tsum_mul_left

private lemma summable_prod_twist_term (M : ℕ) (t : ℕ) (B : ℤ) {s₁ s₂ : ℂ}
    (χ : DirichletCharacter ℂ M) (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    Summable (Function.uncurry fun (k : { k : ℕ // Odd k })
        (n' : { n' : ℕ // 0 < n' ∧ Squarefree n' }) ↦
      χ n'.1 * ((jacobiSym (-(t : ℤ) * B) k.1 : ℂ) * (jacobiSym (n'.1 : ℤ) k.1 : ℂ) /
        (k.1 : ℂ) ^ s₁) / (n'.1 : ℂ) ^ s₂) := by
  have hmul := (summable_odd_rpow hs₁).mul_of_nonneg ((Real.summable_nat_rpow_inv.mpr
    hs₂).comp_injective (Subtype.val_injective : Function.Injective (Subtype.val :
      { n' : ℕ // 0 < n' ∧ Squarefree n' } → ℕ)))
    (fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg k.1) _)
    fun n' ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n'.1) _)
  refine (hmul.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_).of_norm
  dsimp only [Function.uncurry]; rw [norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos p.2.2.1,
    div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  simpa only [one_mul] using mul_le_mul (χ.norm_le_one (p.2.1 : ZMod M))
    (norm_kron_term_le p.1.2.pos) (norm_nonneg _) zero_le_one

private lemma zeta_step3_swap_k_n (M : ℕ) [NeZero M] (t : ℕ) (B : ℤ) {s₁ s₂ : ℂ}
    (χ : DirichletCharacter ℂ M) (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    (∑' n' : { n' : ℕ // 0 < n' ∧ Squarefree n' }, χ n'.1 * (∑' k : { k : ℕ // Odd k },
        (jacobiSym (-(t : ℤ) * B) k.1 : ℂ) * (jacobiSym (n'.1 : ℤ) k.1 : ℂ) /
          (k.1 : ℂ) ^ s₁) / (n'.1 : ℂ) ^ s₂) =
      ∑' k : { k : ℕ // Odd k }, ((jacobiSym (-(t : ℤ) * B) k.1 : ℂ) / (k.1 : ℂ) ^ s₁) *
        (@DirichletCharacter.LFunction (M * k.1) ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩
            (twistChar χ k.1 k.2) s₂ /
          @DirichletCharacter.LFunction (M * k.1) ⟨mul_ne_zero (NeZero.ne M) k.2.pos.ne'⟩
            ((twistChar χ k.1 k.2) ^ 2) (2 * s₂)) := by
  have hinner : ∀ n' : { n' : ℕ // 0 < n' ∧ Squarefree n' }, χ n'.1 *
      (∑' k : { k : ℕ // Odd k }, (jacobiSym (-(t : ℤ) * B) k.1 : ℂ) *
        (jacobiSym (n'.1 : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁) / (n'.1 : ℂ) ^ s₂ =
      ∑' k : { k : ℕ // Odd k }, χ n'.1 * ((jacobiSym (-(t : ℤ) * B) k.1 : ℂ) *
        (jacobiSym (n'.1 : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁) / (n'.1 : ℂ) ^ s₂ :=
    fun _ ↦ by rw [← tsum_mul_left, ← tsum_div_const]
  rw [tsum_congr hinner, Summable.tsum_comm (summable_prod_twist_term M t B χ hs₁ hs₂)]
  refine tsum_congr fun k ↦ ?_
  have hfac : ∀ n' : { n' : ℕ // 0 < n' ∧ Squarefree n' }, χ n'.1 * ((jacobiSym (-(t : ℤ) * B)
      k.1 : ℂ) * (jacobiSym (n'.1 : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁) / (n'.1 : ℂ) ^ s₂ =
      ((jacobiSym (-(t : ℤ) * B) k.1 : ℂ) / (k.1 : ℂ) ^ s₁) * (χ n'.1 *
        (jacobiSym (n'.1 : ℤ) k.1 : ℂ) / (n'.1 : ℂ) ^ s₂) := fun _ ↦ by ring
  rw [tsum_congr hfac, tsum_mul_left, tsum_squarefree_dirichletChar_mul_jacobiSym χ k.2 hs₂]

/-- Master double-series decomposition for `zetaCoprimeFilter A B D s₁ s₂`:
when `0 < A`, `B ≠ 0`, `IsCoprime A B`, `0 < D`, `Nat.Coprime A.natAbs D`, `1 < s₁.re`, and
`1 < s₂.re`, `zetaCoprimeFilter` expands as a finite linear combination over `I ⊆ oddSqfPrimes A`
and Dirichlet characters `χ` modulo `8 * |A| * D` of products of `unitFiberCharWeight` and
`k`-series of ratios `(twistChar χ k).LFunction s₂ / ((twistChar χ k) ^ 2).LFunction (2 * s₂)`. -/
theorem zetaCoprimeFilter_eq_sum_double_tsum {A B : ℤ} {D : ℕ} {s₁ s₂ : ℂ}
    (hA : 0 < A) (hB : B ≠ 0) (hAB : IsCoprime A B) (hD : 0 < D)
    (hAD : Nat.Coprime A.natAbs D) (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    zetaCoprimeFilter A B D s₁ s₂ =
      (riemannZeta s₁ / riemannZeta (2 * s₁)) *
        ∑ I ∈ (oddSqfPrimes A).powerset,
          (∏ q ∈ I, (q : ℂ)) ^ (-s₂) *
            ∑ χ : DirichletCharacter ℂ (8 * A.natAbs * D),
              unitFiberCharWeight A B (8 * A.natAbs * D) (∏ q ∈ I, q) χ s₁ *
                ∑' k : { k : ℕ // Odd k },
                  ((jacobiSym (-((∏ q ∈ I, q : ℕ) : ℤ) * B) k.1 : ℂ) / (k.1 : ℂ) ^ s₁) *
                    (@DirichletCharacter.LFunction (8 * A.natAbs * D * k.1)
                        ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide)
                          (Int.natAbs_ne_zero.mpr hA.ne')) hD.ne') k.2.pos.ne'⟩
                        (twistChar χ k.1 k.2) s₂ /
                      @DirichletCharacter.LFunction (8 * A.natAbs * D * k.1)
                        ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide)
                          (Int.natAbs_ne_zero.mpr hA.ne')) hD.ne') k.2.pos.ne'⟩
                        ((twistChar χ k.1 k.2) ^ 2) (2 * s₂)) := by
  rw [zetaCoprimeFilter_eq_sum_subset_of_coprime hA hAB hAD hs₁ hs₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  have hI_sub := Finset.mem_powerset.mp hI
  have _ : NeZero (8 * A.natAbs * D) :=
    ⟨mul_ne_zero (mul_ne_zero (by decide) (Int.natAbs_ne_zero.mpr hA.ne')) hD.ne'⟩
  have hcop_iff : ∀ n', Nat.Coprime n' (2 * A.natAbs * D) ↔ Nat.Coprime n' (8 * A.natAbs * D) :=
    fun n' ↦ by
      rw [show 2 * A.natAbs * D = 2 * (A.natAbs * D) by ring,
        show 8 * A.natAbs * D = 8 * (A.natAbs * D) by ring]
      exact coprime_two_mul_iff_coprime_eight_mul _ n'
  rw [zeta_step1_squarefree_coprime hA hB hAB (Finset.prod_pos fun q hq ↦
      (oddSqfPrimes_prime (hI_sub hq)).pos) (odd_prod_oddSqfPrimes hI_sub)
      (squarefree_prod_oddSqfPrimes hI_sub) (dvd_mul_right _ D) hcop_iff (fun n' hn' ↦
        Nat.Coprime.prod_left fun q hq ↦ hn'.symm.coprime_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors
            (Finset.mem_filter.mp (hI_sub hq)).1) 2) D)) hs₁, mul_assoc,
    show ((∏ q ∈ I, q : ℕ) : ℂ) ^ (-s₂) = (∏ q ∈ I, (q : ℂ)) ^ (-s₂) by push_cast; rfl]
  congr 2
  simp_rw [zeta_step2_char_fiber hB (Finset.prod_pos fun q hq ↦
    (oddSqfPrimes_prime (hI_sub hq)).pos) (dvd_mul_right _ D) hcop_iff hs₁]
  rw [zeta_step3_comm_chi (8 * A.natAbs * D) (∏ q ∈ I, q) B _ hs₁ hs₂]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_; congr 1
  exact zeta_step3_swap_k_n (8 * A.natAbs * D) (∏ q ∈ I, q) B χ hs₁ hs₂

/-- Master double-series decomposition for `zetaTilde A B s₁ s₂`:
when `0 < A`, `B ≠ 0`, `IsCoprime A B`, `1 < s₁.re`, and `1 < s₂.re`, `zetaTilde` expands as
`riemannZeta s₁ / riemannZeta (2 * s₁)` times a finite sum over `χ : DirichletCharacter ℂ (8 * |A|)`
of `unitFiberCharWeight` times the `k`-series of `(twistChar χ k).LFunction s₂ /
((twistChar χ k) ^ 2).LFunction (2 * s₂)`. -/
theorem zetaTilde_eq_sum_double_tsum {A B : ℤ} {s₁ s₂ : ℂ} (hA : 0 < A) (hB : B ≠ 0)
    (hAB : IsCoprime A B) (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) : zetaTilde A B s₁ s₂ =
      (riemannZeta s₁ / riemannZeta (2 * s₁)) *
        ∑ χ : DirichletCharacter ℂ (8 * A.natAbs),
          unitFiberCharWeight A B (8 * A.natAbs) 1 χ s₁ * ∑' k : { k : ℕ // Odd k },
            ((jacobiSym (-B) k.1 : ℂ) / (k.1 : ℂ) ^ s₁) * (@DirichletCharacter.LFunction
                (8 * A.natAbs * k.1) ⟨mul_ne_zero (mul_ne_zero (by decide)
                  (Int.natAbs_ne_zero.mpr hA.ne')) k.2.pos.ne'⟩ (twistChar χ k.1 k.2) s₂ /
              @DirichletCharacter.LFunction (8 * A.natAbs * k.1) ⟨mul_ne_zero (mul_ne_zero
                (by decide) (Int.natAbs_ne_zero.mpr hA.ne')) k.2.pos.ne'⟩
                ((twistChar χ k.1 k.2) ^ 2) (2 * s₂)) := by
  have _ : NeZero (8 * A.natAbs) := ⟨mul_ne_zero (by decide) (Int.natAbs_ne_zero.mpr hA.ne')⟩
  rw [zetaTilde_eq_tsum_dirichletZetaN hA hAB hs₁ hs₂,
    show (∑' n : { n : ℕ // 0 < n ∧ Squarefree n ∧ Nat.Coprime n (2 * A.natAbs) },
      dirichletZetaN n.1 A B s₁ / (n.1 : ℂ) ^ s₂) =
      ∑' n : { n : ℕ // 0 < n ∧ Squarefree n ∧ Nat.Coprime n (2 * A.natAbs) },
        dirichletZetaN (1 * n.1) A B s₁ / ((1 * n.1 : ℕ) : ℂ) ^ s₂ by simp,
    zeta_step1_squarefree_coprime hA hB hAB one_pos odd_one squarefree_one dvd_rfl
      (coprime_two_mul_iff_coprime_eight_mul A.natAbs) (fun n' _ ↦ Nat.coprime_one_left n') hs₁]
  simp only [Nat.cast_one, Complex.one_cpow, mul_one]; congr 1
  simp_rw [zeta_step2_char_fiber hB one_pos dvd_rfl
    (coprime_two_mul_iff_coprime_eight_mul A.natAbs) hs₁]
  rw [zeta_step3_comm_chi (8 * A.natAbs) 1 B _ hs₁ hs₂]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_; congr 1
  simpa only [Nat.cast_one, neg_mul, one_mul] using
    zeta_step3_swap_k_n (8 * A.natAbs) 1 B χ hs₁ hs₂

end Papers.arxiv_2309_05861
