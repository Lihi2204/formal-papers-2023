module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Doliwa, "B\"{a}cklund transformations
   as integrable discretization. The geometric approach", arXiv:2308.15959 (v3),
   https://arxiv.org/abs/2308.15959v3, DOI: https://doi.org/10.46298/ocnmp.12215. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.LatticePotential
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Projectivization.Collinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete BKP and Hirota Systems

This module formalizes the multidimensional discrete Moutard system, its cubic compatibility
relations, its $\tau$-function parametrization and equivalence with Miwa's discrete BKP equation,
as well as the Desargues linear system in homogeneous coordinates of projective space, its
compatibility conditions, $\tau$-function parametrization, and equivalence with Hirota's discrete
KP equation.

## Main declarations

* `Papers.arxiv_2308_15959.IsDiscreteMoutardSystem`,
  `Papers.arxiv_2308_15959.isDiscreteMoutardSystem_def`,
  `Papers.arxiv_2308_15959.isDiscreteMoutardSystem_iff`
* `Papers.arxiv_2308_15959.discreteMoutardSystem_antisymm`,
  `Papers.arxiv_2308_15959.discreteMoutardSystem_compatibility`
* `Papers.arxiv_2308_15959.exists_tau_of_discreteMoutardCompatibility`,
  `Papers.arxiv_2308_15959.discreteMoutardCompatibility_of_tau`,
  `Papers.arxiv_2308_15959.exists_tau_iff_discreteMoutardCompatibility`,
  `Papers.arxiv_2308_15959.miwaBKP_iff_discreteMoutardCompatibility`
* `Papers.arxiv_2308_15959.IsDesarguesLinearSystem`,
  `Papers.arxiv_2308_15959.isDesarguesLinearSystem_def`,
  `Papers.arxiv_2308_15959.isDesarguesLinearSystem_iff`
* `Papers.arxiv_2308_15959.collinear_of_isDesarguesLinearSystem`,
  `Papers.arxiv_2308_15959.collinear_affineChart_of_isDesarguesLinearSystem`,
  `Papers.arxiv_2308_15959.not_linearIndependent_of_isDesarguesLinearSystem`
* `Papers.arxiv_2308_15959.desarguesLinearSystem_antisymm`,
  `Papers.arxiv_2308_15959.desarguesLinearSystem_cyclic_sum`,
  `Papers.arxiv_2308_15959.desarguesLinearSystem_compatibility`
* `Papers.arxiv_2308_15959.exists_tau_of_desarguesCompatibility`,
  `Papers.arxiv_2308_15959.desarguesCompatibility_of_tau`,
  `Papers.arxiv_2308_15959.exists_tau_iff_desarguesCompatibility`,
  `Papers.arxiv_2308_15959.hirotaKP_iff_desarguesCompatibility`
* `Papers.arxiv_2308_15959.moutardWitnessNuFin3`, `Papers.arxiv_2308_15959.moutardWitnessFFin3`,
  `Papers.arxiv_2308_15959.moutardWitnessTauFin3`,
  `Papers.arxiv_2308_15959.moutardWitnessFin3_valid`,
  `Papers.arxiv_2308_15959.desarguesWitnessPsiFin3`,
  `Papers.arxiv_2308_15959.desarguesWitnessUFin3`,
  `Papers.arxiv_2308_15959.desarguesWitnessTauFin3`,
  `Papers.arxiv_2308_15959.desarguesWitnessFin3_valid`,
  `Papers.arxiv_2308_15959.not_collinear_unnormalized_desarguesWitnessFin3`

## Source correspondence

* `OCNMP_Special_1_Doliwa.tex` (`arXiv:2308.15959v3`):
  - Section 2.4, `\label{eq:Mout-N}`: `IsDiscreteMoutardSystem`, `discreteMoutardSystem_antisymm`.
  - Section 2.4, `\label{eq:nonl-BQL-f}`: `discreteMoutardSystem_compatibility`.
  - Section 2.4, `\label{eq:tau}`: `exists_tau_of_discreteMoutardCompatibility`,
    `discreteMoutardCompatibility_of_tau`, `exists_tau_iff_discreteMoutardCompatibility`.
  - Section 2.4, `\label{eq:BKP-nlin}`: `miwaBKP_iff_discreteMoutardCompatibility`.
  - Section 5, `\label{eq:lin-Hir}`: `IsDesarguesLinearSystem`,
    `collinear_of_isDesarguesLinearSystem`, `collinear_affineChart_of_isDesarguesLinearSystem`,
    `not_linearIndependent_of_isDesarguesLinearSystem`.
  - Section 5, Eq. (5.2) (unlabelled): `desarguesLinearSystem_antisymm`,
    `desarguesLinearSystem_cyclic_sum`, `desarguesLinearSystem_compatibility`.
  - Section 5, Eq. (5.3) (unlabelled): `exists_tau_of_desarguesCompatibility`,
    `desarguesCompatibility_of_tau`, `exists_tau_iff_desarguesCompatibility`.
  - Section 5, `\label{eq:Hirota}`: `hirotaKP_iff_desarguesCompatibility`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_15959

open LatticePotential

section Helpers

private lemma eq_zero_of_linearIndependent_three {K V : Type*} [Ring K] [AddCommGroup V]
    [Module K V] {v₀ v₁ v₂ : V} (hli : LinearIndependent K ![v₀, v₁, v₂])
    {c₀ c₁ c₂ : K} (hsum : c₀ • v₀ + c₁ • v₁ + c₂ • v₂ = 0) : c₀ = 0 := by
  have h := Fintype.linearIndependent_iff.mp hli ![c₀, c₁, c₂]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h
  exact h hsum 0

private lemma eq_snd_zero_of_linearIndependent_two {K V : Type*} [Ring K] [AddCommGroup V]
    [Module K V] {v₀ v₁ : V} (hli : LinearIndependent K ![v₀, v₁])
    {c₀ c₁ : K} (hsum : c₀ • v₀ + c₁ • v₁ = 0) : c₁ = 0 := by
  have h := Fintype.linearIndependent_iff.mp hli ![c₀, c₁]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact h hsum 1

private lemma latticeShift_comm3_left {N : ℕ} (n : Fin N → ℤ) (i j k : Fin N) :
    latticeShift (latticeShift (latticeShift n j) i) k =
      latticeShift (latticeShift (latticeShift n i) j) k := by
  rw [latticeShift_comm n j i]

private lemma latticeShift_comm3_right {N : ℕ} (n : Fin N → ℤ) (i j k : Fin N) :
    latticeShift (latticeShift (latticeShift n k) i) j =
      latticeShift (latticeShift (latticeShift n i) j) k := by
  rw [latticeShift_comm n k i, latticeShift_comm (latticeShift n i) k j]

private def orientSign {K : Type*} [Field K] {N : ℕ} (i j : Fin N) : K :=
  if i < j then 1 else -1

private lemma orientSign_ne_zero {K : Type*} [Field K] {N : ℕ} (i j : Fin N) :
    orientSign (K := K) i j ≠ 0 := by
  dsimp only [orientSign]; split_ifs <;> norm_num

private lemma orientSign_swap {K : Type*} [Field K] {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    orientSign (K := K) j i = -orientSign (K := K) i j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp [orientSign, hlt, asymm hlt]
  · exact absurd rfl hij
  · simp [orientSign, hgt, asymm hgt]

private lemma orientSign_eq_one_of_lt {K : Type*} [Field K] {N : ℕ} {i j : Fin N}
    (hij : i < j) : orientSign (K := K) i j = 1 := by
  simp [orientSign, hij]

end Helpers

section DiscreteMoutard

/-- Discrete Moutard system in $N$ lattice variables: a map `ν : (Fin N → ℤ) → V` and coefficient
array `f : Fin N → Fin N → (Fin N → ℤ) → K` satisfying
`ν (latticeShift (latticeShift n i) j) - ν n =`
`f i j n • (ν (latticeShift n i) - ν (latticeShift n j))` for all `i ≠ j` and `n : Fin N → ℤ`. -/
def IsDiscreteMoutardSystem {K V : Type*} [Ring K] [AddCommGroup V] [Module K V] {N : ℕ}
    (ν : (Fin N → ℤ) → V) (f : Fin N → Fin N → (Fin N → ℤ) → K) : Prop :=
  ∀ i j : Fin N, ∀ n : Fin N → ℤ, i ≠ j →
    ν (latticeShift (latticeShift n i) j) - ν n =
      f i j n • (ν (latticeShift n i) - ν (latticeShift n j))

/-- Definitional characterization of `IsDiscreteMoutardSystem`. -/
theorem isDiscreteMoutardSystem_def {K V : Type*} [Ring K] [AddCommGroup V] [Module K V] {N : ℕ}
    (ν : (Fin N → ℤ) → V) (f : Fin N → Fin N → (Fin N → ℤ) → K) :
    IsDiscreteMoutardSystem ν f ↔
      ∀ i j : Fin N, ∀ n : Fin N → ℤ, i ≠ j →
        ν (latticeShift (latticeShift n i) j) - ν n =
          f i j n • (ν (latticeShift n i) - ν (latticeShift n j)) :=
  Iff.rfl

@[simp, grind =]
theorem isDiscreteMoutardSystem_iff {K V : Type*} [Ring K] [AddCommGroup V] [Module K V] {N : ℕ}
    (ν : (Fin N → ℤ) → V) (f : Fin N → Fin N → (Fin N → ℤ) → K) :
    IsDiscreteMoutardSystem ν f ↔
      ∀ i j : Fin N, ∀ n : Fin N → ℤ, i ≠ j →
        ν (latticeShift (latticeShift n i) j) - ν n =
          f i j n • (ν (latticeShift n i) - ν (latticeShift n j)) :=
  Iff.rfl

/-- Antisymmetry of the Moutard coefficients: if `(ν, f)` is a discrete Moutard system over a
field `K` and `ν (latticeShift n i) ≠ ν (latticeShift n j)`, then `f j i n = -f i j n`. -/
theorem discreteMoutardSystem_antisymm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {N : ℕ} {ν : (Fin N → ℤ) → V} {f : Fin N → Fin N → (Fin N → ℤ) → K}
    (hM : IsDiscreteMoutardSystem ν f) {i j : Fin N} {n : Fin N → ℤ}
    (hne : ν (latticeShift n i) ≠ ν (latticeShift n j)) :
    f j i n = -f i j n := by
  have hij : i ≠ j := fun h ↦ hne (h ▸ rfl)
  have h1 := hM i j n hij
  have h2 := hM j i n hij.symm
  rw [latticeShift_comm n j i] at h2
  have h2' : f j i n • (ν (latticeShift n i) - ν (latticeShift n j)) =
      -(ν (latticeShift (latticeShift n i) j) - ν n) := by
    rw [← neg_sub (ν (latticeShift n j)) (ν (latticeShift n i)), smul_neg, ← h2]
  have hsmul : (f j i n + f i j n) • (ν (latticeShift n i) - ν (latticeShift n j)) = 0 := by
    rw [add_smul, h2', ← h1, neg_add_cancel]
  rcases smul_eq_zero.mp hsmul with hzero | hvec
  · exact eq_neg_of_add_eq_zero_left hzero
  · exact absurd (sub_eq_zero.mp hvec) hne

private lemma moutard_three_way {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {v₀ v₁ v₂ w₀₁ w₀₂ w₁₂ : V} (w : V) {a₀₁ a₀₂ a₁₂ b₀₁ b₀₂ b₁₂ : K}
    (hli : LinearIndependent K ![v₀, v₁, v₂])
    (h01 : w₀₁ = a₀₁ • (v₀ - v₁)) (h02 : w₀₂ = a₀₂ • (v₀ - v₂)) (h12 : w₁₂ = a₁₂ • (v₁ - v₂))
    (hw0 : w - v₀ = b₁₂ • (w₀₁ - w₀₂))
    (hw1 : w - v₁ = b₀₂ • (w₀₁ - w₁₂))
    (hw2 : w - v₂ = b₀₁ • (w₀₂ - w₁₂)) :
    1 + b₁₂ * (a₀₁ - a₀₂) = b₀₂ * a₀₁ ∧ b₀₂ * a₀₁ = b₀₁ * a₀₂ := by
  subst h01 h02 h12
  have h12' : (1 + b₁₂ * (a₀₁ - a₀₂) - b₀₂ * a₀₁) • v₀ +
      (b₀₂ * (a₀₁ + a₁₂) - b₁₂ * a₀₁ - 1) • v₁ +
      (b₁₂ * a₀₂ - b₀₂ * a₁₂) • v₂ = 0 := by
    have hzero : (w - v₀) - (w - v₁) - (v₁ - v₀) = 0 := by abel
    rw [hw0, hw1] at hzero
    rw [← hzero]; module
  have h23' : (b₀₂ * a₀₁ - b₀₁ * a₀₂) • v₀ +
      (1 - b₀₂ * (a₀₁ + a₁₂) + b₀₁ * a₁₂) • v₁ +
      (b₀₂ * a₁₂ - b₀₁ * (a₁₂ - a₀₂) - 1) • v₂ = 0 := by
    have hzero : (w - v₁) - (w - v₂) - (v₂ - v₁) = 0 := by abel
    rw [hw1, hw2] at hzero
    rw [← hzero]; module
  exact ⟨sub_eq_zero.mp (eq_zero_of_linearIndependent_three hli h12'),
    sub_eq_zero.mp (eq_zero_of_linearIndependent_three hli h23')⟩

/-- Cubic compatibility equations for a discrete Moutard system `(ν, f)` when
`ν (latticeShift n i)`, `ν (latticeShift n j)`, and `ν (latticeShift n k)` are linearly
independent for distinct `i, j, k`:
`1 + f j k (latticeShift n i) * (f i j n - f i k n) = f i k (latticeShift n j) * f i j n` and
`f i k (latticeShift n j) * f i j n = f i j (latticeShift n k) * f i k n`. -/
theorem discreteMoutardSystem_compatibility {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {N : ℕ} {ν : (Fin N → ℤ) → V} {f : Fin N → Fin N → (Fin N → ℤ) → K}
    (hM : IsDiscreteMoutardSystem ν f) {i j k : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {n : Fin N → ℤ}
    (hli : LinearIndependent K
      ![ν (latticeShift n i), ν (latticeShift n j), ν (latticeShift n k)]) :
    1 + f j k (latticeShift n i) * (f i j n - f i k n) = f i k (latticeShift n j) * f i j n ∧
      f i k (latticeShift n j) * f i j n = f i j (latticeShift n k) * f i k n := by
  have h_ik_j := hM i k (latticeShift n j) hik
  have h_ij_k := hM i j (latticeShift n k) hij
  rw [latticeShift_comm3_left, latticeShift_comm n j i] at h_ik_j
  rw [latticeShift_comm3_right, latticeShift_comm n k i, latticeShift_comm n k j] at h_ij_k
  refine moutard_three_way (ν (latticeShift (latticeShift (latticeShift n i) j) k)) hli
    (hM i j n hij) (hM i k n hik) (hM j k n hjk) ?_ ?_ ?_
  · rw [sub_sub_sub_cancel_right _ _ (ν n)]; exact hM j k (latticeShift n i) hjk
  · rw [sub_sub_sub_cancel_right _ _ (ν n)]; exact h_ik_j
  · rw [sub_sub_sub_cancel_right _ _ (ν n)]; exact h_ij_k

private def moutardSymmetricCocycle {K : Type*} [Field K] {N : ℕ}
    (f : Fin N → Fin N → (Fin N → ℤ) → K) : Fin N → Fin N → (Fin N → ℤ) → K :=
  fun i j n ↦ orientSign i j * (f i j n)⁻¹

private lemma moutardSymmetricCocycle_ne_zero {K : Type*} [Field K] {N : ℕ}
    {f : Fin N → Fin N → (Fin N → ℤ) → K} (hne : ∀ i j n, i ≠ j → f i j n ≠ 0) :
    ∀ i j n, i ≠ j → moutardSymmetricCocycle f i j n ≠ 0 :=
  fun i j n hij ↦ mul_ne_zero (orientSign_ne_zero i j) (inv_ne_zero (hne i j n hij))

private lemma moutardSymmetricCocycle_symm {K : Type*} [Field K] {N : ℕ}
    {f : Fin N → Fin N → (Fin N → ℤ) → K} (hanti : ∀ i j n, i ≠ j → f j i n = -f i j n) :
    ∀ i j n, i ≠ j → moutardSymmetricCocycle f i j n = moutardSymmetricCocycle f j i n := by
  intro i j n hij
  dsimp only [moutardSymmetricCocycle]
  rw [hanti i j n hij, orientSign_swap hij, inv_neg, neg_mul_neg]

private lemma moutardSymmetricCocycle_cocycle {K : Type*} [Field K] {N : ℕ}
    {f : Fin N → Fin N → (Fin N → ℤ) → K}
    (hcocycle : ∀ i j k n, i ≠ j → j ≠ k → i ≠ k →
      f i k (latticeShift n j) * f i j n = f i j (latticeShift n k) * f i k n) :
    ∀ i j k n, i ≠ j → j ≠ k → i ≠ k →
      moutardSymmetricCocycle f i j (latticeShift n k) * moutardSymmetricCocycle f i k n =
        moutardSymmetricCocycle f i k (latticeShift n j) * moutardSymmetricCocycle f i j n := by
  intro i j k n hij hjk hik
  dsimp only [moutardSymmetricCocycle]
  rw [mul_mul_mul_comm, ← mul_inv, ← hcocycle i j k n hij hjk hik, mul_inv,
    mul_comm (orientSign (K := K) i j), mul_mul_mul_comm]

/-- Existence of a nowhere-zero $\tau$-function for a compatible antisymmetric discrete Moutard
coefficient family `f`: if `f i j n ≠ 0` and `f j i n = -f i j n` for `i ≠ j`, and
`f i k (latticeShift n j) * f i j n = f i j (latticeShift n k) * f i k n` for distinct `i, j, k`,
then there exists `τ : (Fin N → ℤ) → K` with `∀ n, τ n ≠ 0`, `τ 0 = 1`, and
`f i j n = (τ (latticeShift n i) * τ (latticeShift n j)) /`
`(τ n * τ (latticeShift (latticeShift n i) j))` for all `i < j`. -/
theorem exists_tau_of_discreteMoutardCompatibility {K : Type*} [Field K] {N : ℕ}
    (f : Fin N → Fin N → (Fin N → ℤ) → K)
    (hne : ∀ i j n, i ≠ j → f i j n ≠ 0)
    (hanti : ∀ i j n, i ≠ j → f j i n = -f i j n)
    (hcocycle : ∀ i j k n, i ≠ j → j ≠ k → i ≠ k →
      f i k (latticeShift n j) * f i j n = f i j (latticeShift n k) * f i k n) :
    ∃ τ : (Fin N → ℤ) → K,
      (∀ n, τ n ≠ 0) ∧ τ 0 = 1 ∧
        ∀ i j n, i < j →
          f i j n = (τ (latticeShift n i) * τ (latticeShift n j)) /
            (τ n * τ (latticeShift (latticeShift n i) j)) := by
  obtain ⟨τ, hτne, hτ0, hτ⟩ := exists_nonzero_tau_of_symmetric_cocycle
    (moutardSymmetricCocycle f) (moutardSymmetricCocycle_ne_zero hne)
    (moutardSymmetricCocycle_symm hanti) (moutardSymmetricCocycle_cocycle hcocycle)
  refine ⟨τ, hτne, hτ0, fun i j n hij ↦ ?_⟩
  have hg := hτ i j n (ne_of_lt hij)
  dsimp only [moutardSymmetricCocycle] at hg
  rw [orientSign_eq_one_of_lt hij, one_mul] at hg
  have hinv := congrArg Inv.inv hg
  rwa [inv_inv, inv_div, mul_comm (τ (latticeShift (latticeShift n i) j)) (τ n)] at hinv

/-- Converse $\tau$-parametrization for discrete Moutard systems: any antisymmetric array `f`
defined for `i < j` by
`f i j n = (τ (latticeShift n i) * τ (latticeShift n j)) /`
`(τ n * τ (latticeShift (latticeShift n i) j))` with `τ` nowhere zero is everywhere nonzero off
the diagonal and satisfies the $3$-index multiplicative compatibility relation. -/
theorem discreteMoutardCompatibility_of_tau {K : Type*} [Field K] {N : ℕ}
    {τ : (Fin N → ℤ) → K} (hτ : ∀ n, τ n ≠ 0)
    (f : Fin N → Fin N → (Fin N → ℤ) → K)
    (hf_lt : ∀ i j n, i < j →
      f i j n = (τ (latticeShift n i) * τ (latticeShift n j)) /
        (τ n * τ (latticeShift (latticeShift n i) j)))
    (hf_anti : ∀ i j n, i ≠ j → f j i n = -f i j n) :
    (∀ i j n, i ≠ j → f i j n ≠ 0) ∧
      (∀ i j n, i ≠ j → f j i n = -f i j n) ∧
      ∀ i j k n, i ≠ j → j ≠ k → i ≠ k →
        f i k (latticeShift n j) * f i j n = f i j (latticeShift n k) * f i k n := by
  have hf_all : ∀ i j n, i ≠ j →
      f i j n = orientSign i j * ((τ (latticeShift n i) * τ (latticeShift n j)) /
        (τ n * τ (latticeShift (latticeShift n i) j))) := by
    intro i j n hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [orientSign_eq_one_of_lt hlt, one_mul, hf_lt i j n hlt]
    · exact absurd rfl hij
    · have hs : orientSign (K := K) i j = -1 := by simp [orientSign, asymm hgt]
      rw [← neg_neg (f i j n), ← hf_anti i j n hij, hf_lt j i n hgt, hs,
        latticeShift_comm n j i, mul_comm (τ (latticeShift n j)) (τ (latticeShift n i)),
        neg_one_mul]
  refine ⟨fun i j n hij ↦ by
      rw [hf_all i j n hij]
      exact mul_ne_zero (orientSign_ne_zero i j)
        (div_ne_zero (mul_ne_zero (hτ _) (hτ _)) (mul_ne_zero (hτ _) (hτ _))),
    hf_anti, fun i j k n hij hjk hik ↦ ?_⟩
  rw [hf_all i k (latticeShift n j) hik, hf_all i j n hij,
    hf_all i j (latticeShift n k) hij, hf_all i k n hik,
    latticeShift_comm3_left n i j k, latticeShift_comm3_right n i j k,
    latticeShift_comm n j i, latticeShift_comm n k i, latticeShift_comm n k j]
  field_simp [hτ _]

/-- Equivalence between nonvanishing antisymmetric $3$-index cocycle compatibility and
parametrization by a normalized nowhere-zero $\tau$-function for discrete Moutard systems. -/
theorem exists_tau_iff_discreteMoutardCompatibility {K : Type*} [Field K] {N : ℕ}
    (f : Fin N → Fin N → (Fin N → ℤ) → K) :
    (∃ τ : (Fin N → ℤ) → K,
      (∀ n, τ n ≠ 0) ∧ τ 0 = 1 ∧
        (∀ i j n, i < j →
          f i j n = (τ (latticeShift n i) * τ (latticeShift n j)) /
            (τ n * τ (latticeShift (latticeShift n i) j))) ∧
        (∀ i j n, i ≠ j → f j i n = -f i j n)) ↔
      (∀ i j n, i ≠ j → f i j n ≠ 0) ∧
        (∀ i j n, i ≠ j → f j i n = -f i j n) ∧
        ∀ i j k n, i ≠ j → j ≠ k → i ≠ k →
          f i k (latticeShift n j) * f i j n = f i j (latticeShift n k) * f i k n := by
  refine ⟨fun ⟨τ, hτne, _, hf_lt, hf_anti⟩ ↦
      discreteMoutardCompatibility_of_tau hτne f hf_lt hf_anti, fun ⟨hne, hanti, hcocycle⟩ ↦ ?_⟩
  obtain ⟨τ, hτne, hτ0, hτ⟩ := exists_tau_of_discreteMoutardCompatibility f hne hanti hcocycle
  exact ⟨τ, hτne, hτ0, hτ, hanti⟩

/-- Equivalence between Miwa's discrete BKP equation and the nonlinear discrete Moutard
compatibility equation under the $\tau$-parametrization for `i < j < k`. -/
theorem miwaBKP_iff_discreteMoutardCompatibility {K : Type*} [Field K] {N : ℕ}
    {τ : (Fin N → ℤ) → K} (hτ : ∀ n, τ n ≠ 0)
    {f : Fin N → Fin N → (Fin N → ℤ) → K}
    (hf : ∀ i j n, i < j →
      f i j n = (τ (latticeShift n i) * τ (latticeShift n j)) /
        (τ n * τ (latticeShift (latticeShift n i) j)))
    {i j k : Fin N} (hij : i < j) (hjk : j < k) (n : Fin N → ℤ) :
    τ n * τ (latticeShift (latticeShift (latticeShift n i) j) k) =
        τ (latticeShift (latticeShift n i) j) * τ (latticeShift n k) -
          τ (latticeShift (latticeShift n i) k) * τ (latticeShift n j) +
          τ (latticeShift (latticeShift n j) k) * τ (latticeShift n i) ↔
      1 + f j k (latticeShift n i) * (f i j n - f i k n) =
        f i k (latticeShift n j) * f i j n := by
  have hik : i < k := lt_trans hij hjk
  rw [hf j k (latticeShift n i) hjk, hf i j n hij, hf i k n hik, hf i k (latticeShift n j) hik,
    latticeShift_comm3_left n i j k, latticeShift_comm n j i, ← sub_eq_zero]
  conv_rhs => rw [← sub_eq_zero]
  have h0 := hτ n
  have hijk := hτ (latticeShift (latticeShift (latticeShift n i) j) k)
  have hrat :
      1 + (τ (latticeShift (latticeShift n i) j) * τ (latticeShift (latticeShift n i) k)) /
            (τ (latticeShift n i) * τ (latticeShift (latticeShift (latticeShift n i) j) k)) *
          ((τ (latticeShift n i) * τ (latticeShift n j)) /
              (τ n * τ (latticeShift (latticeShift n i) j)) -
            (τ (latticeShift n i) * τ (latticeShift n k)) /
              (τ n * τ (latticeShift (latticeShift n i) k))) -
        (τ (latticeShift (latticeShift n i) j) * τ (latticeShift (latticeShift n j) k)) /
            (τ (latticeShift n j) * τ (latticeShift (latticeShift (latticeShift n i) j) k)) *
          ((τ (latticeShift n i) * τ (latticeShift n j)) /
            (τ n * τ (latticeShift (latticeShift n i) j))) =
      (τ n * τ (latticeShift (latticeShift (latticeShift n i) j) k) -
        (τ (latticeShift (latticeShift n i) j) * τ (latticeShift n k) -
          τ (latticeShift (latticeShift n i) k) * τ (latticeShift n j) +
          τ (latticeShift (latticeShift n j) k) * τ (latticeShift n i))) /
        (τ n * τ (latticeShift (latticeShift (latticeShift n i) j) k)) := by
    field_simp [h0, hτ (latticeShift n i), hτ (latticeShift n j),
      hτ (latticeShift (latticeShift n i) j), hτ (latticeShift (latticeShift n i) k), hijk]
    ring
  rw [hrat, div_eq_zero_iff, or_iff_left (mul_ne_zero h0 hijk)]

end DiscreteMoutard

section DesarguesLinear

/-- Desargues linear system in $N$ lattice variables: a map `ψ : (Fin N → ℤ) → V` (homogeneous
coordinates in `V`) and coefficient array `u : Fin N → Fin N → (Fin N → ℤ) → K` satisfying
`ψ (latticeShift n i) - ψ (latticeShift n j) = u i j n • ψ n` for all `i ≠ j` and all
`n : Fin N → ℤ`. -/
def IsDesarguesLinearSystem {K V : Type*} [Ring K] [AddCommGroup V] [Module K V] {N : ℕ}
    (ψ : (Fin N → ℤ) → V) (u : Fin N → Fin N → (Fin N → ℤ) → K) : Prop :=
  ∀ i j : Fin N, ∀ n : Fin N → ℤ, i ≠ j →
    ψ (latticeShift n i) - ψ (latticeShift n j) = u i j n • ψ n

/-- Definitional characterization of `IsDesarguesLinearSystem`. -/
theorem isDesarguesLinearSystem_def {K V : Type*} [Ring K] [AddCommGroup V] [Module K V] {N : ℕ}
    (ψ : (Fin N → ℤ) → V) (u : Fin N → Fin N → (Fin N → ℤ) → K) :
    IsDesarguesLinearSystem ψ u ↔
      ∀ i j : Fin N, ∀ n : Fin N → ℤ, i ≠ j →
        ψ (latticeShift n i) - ψ (latticeShift n j) = u i j n • ψ n :=
  Iff.rfl

@[simp, grind =]
theorem isDesarguesLinearSystem_iff {K V : Type*} [Ring K] [AddCommGroup V] [Module K V] {N : ℕ}
    (ψ : (Fin N → ℤ) → V) (u : Fin N → Fin N → (Fin N → ℤ) → K) :
    IsDesarguesLinearSystem ψ u ↔
      ∀ i j : Fin N, ∀ n : Fin N → ℤ, i ≠ j →
        ψ (latticeShift n i) - ψ (latticeShift n j) = u i j n • ψ n :=
  Iff.rfl

/-- Projective collinearity of the three points `[ψ (latticeShift n i)]`, `[ψ (latticeShift n j)]`,
and `[ψ n]` in `Projectivization K V` for any Desargues linear system `(ψ, u)`. -/
theorem collinear_of_isDesarguesLinearSystem {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {N : ℕ} {ψ : (Fin N → ℤ) → V} {u : Fin N → Fin N → (Fin N → ℤ) → K}
    (hD : IsDesarguesLinearSystem ψ u) {i j : Fin N} (hij : i ≠ j) {n : Fin N → ℤ}
    (hi : ψ (latticeShift n i) ≠ 0) (hj : ψ (latticeShift n j) ≠ 0) (hn : ψ n ≠ 0) :
    Projectivization.IsCollinear
      ({Projectivization.mk K (ψ (latticeShift n i)) hi,
        Projectivization.mk K (ψ (latticeShift n j)) hj,
        Projectivization.mk K (ψ n) hn} : Set (Projectivization K V)) := by
  classical
  let M : Submodule K V := Submodule.span K (Set.range ![ψ (latticeShift n j), ψ n])
  refine ⟨M.projectivization, ?_, ?_, fun x hx ↦ ?_⟩
  · rw [Projectivization.Subspace.submodule.apply_symm_apply]
    exact Module.Finite.span_of_finite K (Set.finite_range _)
  · rw [Projectivization.Subspace.submodule.apply_symm_apply]
    have hle : (Set.range ![ψ (latticeShift n j), ψ n]).toFinset.card ≤ 2 := by
      rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)
    exact (finrank_span_le_card (Set.range ![ψ (latticeShift n j), ψ n])).trans hle
  · rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;>
      simp only [SetLike.mem_coe, Submodule.mk_mem_projectivization_iff]
    · rw [eq_add_of_sub_eq' (hD i j n hij)]
      exact Submodule.add_mem M (Submodule.subset_span ⟨0, rfl⟩)
        (Submodule.smul_mem M _ (Submodule.subset_span ⟨1, rfl⟩))
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩

/-- Affine collinearity in an affine chart `φ⁻¹(1)` of the normalized points
`(φ (ψ (latticeShift n i)))⁻¹ • ψ (latticeShift n i)`,
`(φ (ψ (latticeShift n j)))⁻¹ • ψ (latticeShift n j)`, and `(φ (ψ n))⁻¹ • ψ n`
for any Desargues linear system `(ψ, u)` and linear functional `φ : V →ₗ[K] K` nonvanishing on
the three homogeneous coordinate vectors. -/
theorem collinear_affineChart_of_isDesarguesLinearSystem {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {N : ℕ} {ψ : (Fin N → ℤ) → V} {u : Fin N → Fin N → (Fin N → ℤ) → K}
    (hD : IsDesarguesLinearSystem ψ u) {i j : Fin N} (hij : i ≠ j) {n : Fin N → ℤ}
    (φ : V →ₗ[K] K)
    (hi : φ (ψ (latticeShift n i)) ≠ 0)
    (hj : φ (ψ (latticeShift n j)) ≠ 0)
    (hn : φ (ψ n) ≠ 0) :
    Collinear K
      ({(φ (ψ (latticeShift n i)))⁻¹ • ψ (latticeShift n i),
        (φ (ψ (latticeShift n j)))⁻¹ • ψ (latticeShift n j),
        (φ (ψ n))⁻¹ • ψ n} : Set V) := by
  set α := φ (ψ (latticeShift n i))
  set β := φ (ψ (latticeShift n j))
  set γ := φ (ψ n)
  rw [collinear_iff_of_mem (p₀ := γ⁻¹ • ψ n) (by simp)]
  refine ⟨β⁻¹ • ψ (latticeShift n j) - γ⁻¹ • ψ n, fun p hp ↦ ?_⟩
  rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · refine ⟨β / α, ?_⟩
    have hsub := hD i j n hij
    have hφ : α - β = u i j n * γ := by
      simpa [map_sub, map_smul, smul_eq_mul, α, β, γ] using congrArg φ hsub
    have hc1 : (β / α) * β⁻¹ = α⁻¹ := by field_simp [α, β]
    have hc2 : α⁻¹ * u i j n = (β / α) * (-γ⁻¹) + γ⁻¹ := by
      rw [eq_div_of_mul_eq hn hφ.symm]; field_simp [α, β, γ]; ring
    rw [vadd_eq_add, eq_add_of_sub_eq' hsub, smul_add, smul_smul,
      smul_sub, smul_smul, smul_smul, hc1, sub_eq_add_neg, add_assoc]
    congr 1; rw [← neg_smul, ← add_smul, ← mul_neg, ← hc2]
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

/-- Linear dependence of `ψ (latticeShift n i)`, `ψ (latticeShift n j)`, and `ψ n` in `V`
for any Desargues linear system `(ψ, u)`. -/
theorem not_linearIndependent_of_isDesarguesLinearSystem {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {N : ℕ} {ψ : (Fin N → ℤ) → V} {u : Fin N → Fin N → (Fin N → ℤ) → K}
    (hD : IsDesarguesLinearSystem ψ u) {i j : Fin N} (hij : i ≠ j) (n : Fin N → ℤ) :
    ¬ LinearIndependent K ![ψ (latticeShift n i), ψ (latticeShift n j), ψ n] := by
  intro hli
  have hsum : (1 : K) • ψ (latticeShift n i) + (-1 : K) • ψ (latticeShift n j) +
      (-u i j n) • ψ n = 0 := by
    rw [one_smul, neg_one_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, hD i j n hij,
      sub_self]
  exact one_ne_zero (eq_zero_of_linearIndependent_three hli hsum)

/-- Antisymmetry `u j i n + u i j n = 0` for a Desargues linear system `(ψ, u)` at a site `n`
where `ψ n ≠ 0`. -/
theorem desarguesLinearSystem_antisymm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {N : ℕ} {ψ : (Fin N → ℤ) → V} {u : Fin N → Fin N → (Fin N → ℤ) → K}
    (hD : IsDesarguesLinearSystem ψ u) {i j : Fin N} (hij : i ≠ j) {n : Fin N → ℤ}
    (hn : ψ n ≠ 0) :
    u j i n + u i j n = 0 := by
  have hsum : (u j i n + u i j n) • ψ n = 0 := by
    rw [add_smul, ← hD j i n hij.symm, ← hD i j n hij]; abel
  exact (smul_eq_zero.mp hsum).resolve_right hn

/-- Cyclic additive compatibility `u i j n + u j k n + u k i n = 0` for a Desargues linear
system `(ψ, u)` at a site `n` where `ψ n ≠ 0`. -/
theorem desarguesLinearSystem_cyclic_sum {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {N : ℕ} {ψ : (Fin N → ℤ) → V} {u : Fin N → Fin N → (Fin N → ℤ) → K}
    (hD : IsDesarguesLinearSystem ψ u) {i j k : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {n : Fin N → ℤ} (hn : ψ n ≠ 0) :
    u i j n + u j k n + u k i n = 0 := by
  have hsum : (u i j n + u j k n + u k i n) • ψ n = 0 := by
    rw [add_smul, add_smul, ← hD i j n hij, ← hD j k n hjk, ← hD k i n hik.symm]; abel
  exact (smul_eq_zero.mp hsum).resolve_right hn

/-- Compatibility conditions for a Desargues linear system `(ψ, u)` for distinct `i, j, k` when
`ψ (latticeShift n i)` and `ψ n` are linearly independent:
`u j i n + u i j n = 0`, `u i j n + u j k n + u k i n = 0`, and
`u i j n * u i k (latticeShift n j) = u i k n * u i j (latticeShift n k)`. -/
theorem desarguesLinearSystem_compatibility {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {N : ℕ} {ψ : (Fin N → ℤ) → V} {u : Fin N → Fin N → (Fin N → ℤ) → K}
    (hD : IsDesarguesLinearSystem ψ u) {i j k : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {n : Fin N → ℤ} (hli : LinearIndependent K ![ψ (latticeShift n i), ψ n]) :
    u j i n + u i j n = 0 ∧
      u i j n + u j k n + u k i n = 0 ∧
      u i j n * u i k (latticeShift n j) = u i k n * u i j (latticeShift n k) := by
  have hn : ψ n ≠ 0 := by simpa using hli.ne_zero 1
  refine ⟨desarguesLinearSystem_antisymm hD hij hn,
    desarguesLinearSystem_cyclic_sum hD hij hjk hik hn, ?_⟩
  have hik_j := hD i k (latticeShift n j) hik
  have hij_k := hD i j (latticeShift n k) hij
  have hjk_i := hD j k (latticeShift n i) hjk
  rw [latticeShift_comm n j i] at hik_j
  rw [latticeShift_comm n k i, latticeShift_comm n k j] at hij_k
  have hj_eq : ψ (latticeShift n j) = ψ (latticeShift n i) - u i j n • ψ n := by
    rw [← hD i j n hij]; abel
  have hk_eq : ψ (latticeShift n k) = ψ (latticeShift n i) - u i k n • ψ n := by
    rw [← hD i k n hik]; abel
  have hzero :
      (ψ (latticeShift (latticeShift n i) j) - ψ (latticeShift (latticeShift n j) k)) -
        (ψ (latticeShift (latticeShift n i) k) - ψ (latticeShift (latticeShift n j) k)) -
        (ψ (latticeShift (latticeShift n i) j) - ψ (latticeShift (latticeShift n i) k)) = 0 := by
    abel
  rw [hik_j, hij_k, hjk_i, hj_eq, hk_eq] at hzero
  have hcomb :
      (u i k (latticeShift n j) - u i j (latticeShift n k) - u j k (latticeShift n i)) •
          ψ (latticeShift n i) +
        (u i k n * u i j (latticeShift n k) - u i j n * u i k (latticeShift n j)) • ψ n = 0 := by
    rw [← hzero]; module
  exact (sub_eq_zero.mp (eq_snd_zero_of_linearIndependent_two hli hcomb)).symm

private def desarguesSymmetricCocycle {K : Type*} [Field K] {N : ℕ}
    (u : Fin N → Fin N → (Fin N → ℤ) → K) : Fin N → Fin N → (Fin N → ℤ) → K :=
  fun i j n ↦ orientSign i j * u i j n

private lemma desarguesSymmetricCocycle_ne_zero {K : Type*} [Field K] {N : ℕ}
    {u : Fin N → Fin N → (Fin N → ℤ) → K} (hne : ∀ i j n, i ≠ j → u i j n ≠ 0) :
    ∀ i j n, i ≠ j → desarguesSymmetricCocycle u i j n ≠ 0 :=
  fun i j n hij ↦ mul_ne_zero (orientSign_ne_zero i j) (hne i j n hij)

private lemma desarguesSymmetricCocycle_symm {K : Type*} [Field K] {N : ℕ}
    {u : Fin N → Fin N → (Fin N → ℤ) → K} (hanti : ∀ i j n, i ≠ j → u j i n + u i j n = 0) :
    ∀ i j n, i ≠ j →
      desarguesSymmetricCocycle u i j n = desarguesSymmetricCocycle u j i n := by
  intro i j n hij
  dsimp only [desarguesSymmetricCocycle]
  rw [eq_neg_of_add_eq_zero_left (hanti i j n hij), orientSign_swap hij, neg_mul_neg]

private lemma desarguesSymmetricCocycle_cocycle {K : Type*} [Field K] {N : ℕ}
    {u : Fin N → Fin N → (Fin N → ℤ) → K}
    (hcocycle : ∀ i j k n, i ≠ j → j ≠ k → i ≠ k →
      u i j n * u i k (latticeShift n j) = u i k n * u i j (latticeShift n k)) :
    ∀ i j k n, i ≠ j → j ≠ k → i ≠ k →
      desarguesSymmetricCocycle u i j (latticeShift n k) * desarguesSymmetricCocycle u i k n =
        desarguesSymmetricCocycle u i k (latticeShift n j) * desarguesSymmetricCocycle u i j n := by
  intro i j k n hij hjk hik
  dsimp only [desarguesSymmetricCocycle]
  rw [mul_mul_mul_comm, mul_comm (u i j (latticeShift n k)), ← hcocycle i j k n hij hjk hik]
  ring

/-- Existence of a nowhere-zero $\tau$-function for a compatible antisymmetric Desargues
coefficient family `u`: if `u i j n ≠ 0` and `u j i n + u i j n = 0` for `i ≠ j`, and
`u i j n * u i k (latticeShift n j) = u i k n * u i j (latticeShift n k)` for distinct `i, j, k`,
then there exists `τ : (Fin N → ℤ) → K` with `∀ n, τ n ≠ 0`, `τ 0 = 1`, and
`u i j n = (τ (latticeShift (latticeShift n i) j) * τ n) /`
`(τ (latticeShift n i) * τ (latticeShift n j))` for all `i < j`. -/
theorem exists_tau_of_desarguesCompatibility {K : Type*} [Field K] {N : ℕ}
    (u : Fin N → Fin N → (Fin N → ℤ) → K)
    (hne : ∀ i j n, i ≠ j → u i j n ≠ 0)
    (hanti : ∀ i j n, i ≠ j → u j i n + u i j n = 0)
    (hcocycle : ∀ i j k n, i ≠ j → j ≠ k → i ≠ k →
      u i j n * u i k (latticeShift n j) = u i k n * u i j (latticeShift n k)) :
    ∃ τ : (Fin N → ℤ) → K,
      (∀ n, τ n ≠ 0) ∧ τ 0 = 1 ∧
        ∀ i j n, i < j →
          u i j n = (τ (latticeShift (latticeShift n i) j) * τ n) /
            (τ (latticeShift n i) * τ (latticeShift n j)) := by
  obtain ⟨τ, hτne, hτ0, hτ⟩ := exists_nonzero_tau_of_symmetric_cocycle
    (desarguesSymmetricCocycle u) (desarguesSymmetricCocycle_ne_zero hne)
    (desarguesSymmetricCocycle_symm hanti) (desarguesSymmetricCocycle_cocycle hcocycle)
  refine ⟨τ, hτne, hτ0, fun i j n hij ↦ ?_⟩
  have hg := hτ i j n (ne_of_lt hij)
  dsimp only [desarguesSymmetricCocycle] at hg
  rwa [orientSign_eq_one_of_lt hij, one_mul] at hg

/-- Converse $\tau$-parametrization for Desargues systems: any antisymmetric array `u` defined
for `i < j` by
`u i j n = (τ (latticeShift (latticeShift n i) j) * τ n) /`
`(τ (latticeShift n i) * τ (latticeShift n j))` with `τ` nowhere zero is everywhere nonzero off
the diagonal and satisfies the $3$-index multiplicative compatibility relation. -/
theorem desarguesCompatibility_of_tau {K : Type*} [Field K] {N : ℕ}
    {τ : (Fin N → ℤ) → K} (hτ : ∀ n, τ n ≠ 0)
    (u : Fin N → Fin N → (Fin N → ℤ) → K)
    (hu_lt : ∀ i j n, i < j →
      u i j n = (τ (latticeShift (latticeShift n i) j) * τ n) /
        (τ (latticeShift n i) * τ (latticeShift n j)))
    (hu_anti : ∀ i j n, i ≠ j → u j i n + u i j n = 0) :
    (∀ i j n, i ≠ j → u i j n ≠ 0) ∧
      (∀ i j n, i ≠ j → u j i n + u i j n = 0) ∧
      ∀ i j k n, i ≠ j → j ≠ k → i ≠ k →
        u i j n * u i k (latticeShift n j) = u i k n * u i j (latticeShift n k) := by
  have hu_all : ∀ i j n, i ≠ j →
      u i j n = orientSign i j * ((τ (latticeShift (latticeShift n i) j) * τ n) /
        (τ (latticeShift n i) * τ (latticeShift n j))) := by
    intro i j n hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [orientSign_eq_one_of_lt hlt, one_mul, hu_lt i j n hlt]
    · exact absurd rfl hij
    · have hs : orientSign (K := K) i j = -1 := by simp [orientSign, asymm hgt]
      have hneg : u i j n = -u j i n := eq_neg_of_add_eq_zero_left (hu_anti j i n hij.symm)
      rw [hneg, hu_lt j i n hgt, hs, latticeShift_comm n j i,
        mul_comm (τ (latticeShift n j)) (τ (latticeShift n i)), neg_one_mul]
  refine ⟨fun i j n hij ↦ by
      rw [hu_all i j n hij]
      exact mul_ne_zero (orientSign_ne_zero i j)
        (div_ne_zero (mul_ne_zero (hτ _) (hτ _)) (mul_ne_zero (hτ _) (hτ _))),
    hu_anti, fun i j k n hij hjk hik ↦ ?_⟩
  rw [hu_all i j n hij, hu_all i k (latticeShift n j) hik,
    hu_all i k n hik, hu_all i j (latticeShift n k) hij,
    latticeShift_comm3_left n i j k, latticeShift_comm3_right n i j k,
    latticeShift_comm n j i, latticeShift_comm n k i, latticeShift_comm n k j]
  field_simp [hτ _]

/-- Equivalence between nonvanishing antisymmetric $3$-index cocycle compatibility and
parametrization by a normalized nowhere-zero $\tau$-function for Desargues systems. -/
theorem exists_tau_iff_desarguesCompatibility {K : Type*} [Field K] {N : ℕ}
    (u : Fin N → Fin N → (Fin N → ℤ) → K) :
    (∃ τ : (Fin N → ℤ) → K,
      (∀ n, τ n ≠ 0) ∧ τ 0 = 1 ∧
        (∀ i j n, i < j →
          u i j n = (τ (latticeShift (latticeShift n i) j) * τ n) /
            (τ (latticeShift n i) * τ (latticeShift n j))) ∧
        (∀ i j n, i ≠ j → u j i n + u i j n = 0)) ↔
      (∀ i j n, i ≠ j → u i j n ≠ 0) ∧
        (∀ i j n, i ≠ j → u j i n + u i j n = 0) ∧
        ∀ i j k n, i ≠ j → j ≠ k → i ≠ k →
          u i j n * u i k (latticeShift n j) = u i k n * u i j (latticeShift n k) := by
  refine ⟨fun ⟨τ, hτne, _, hu_lt, hu_anti⟩ ↦
      desarguesCompatibility_of_tau hτne u hu_lt hu_anti, fun ⟨hne, hanti, hcocycle⟩ ↦ ?_⟩
  obtain ⟨τ, hτne, hτ0, hτ⟩ := exists_tau_of_desarguesCompatibility u hne hanti hcocycle
  exact ⟨τ, hτne, hτ0, hτ, hanti⟩

/-- Equivalence between Hirota's discrete KP equation and the cyclic additive compatibility
condition `u i j n + u j k n + u k i n = 0` under the Desargues $\tau$-parametrization for
`i < j < k`. -/
theorem hirotaKP_iff_desarguesCompatibility {K : Type*} [Field K] {N : ℕ}
    {τ : (Fin N → ℤ) → K} (hτ : ∀ n, τ n ≠ 0)
    {u : Fin N → Fin N → (Fin N → ℤ) → K}
    (hu_lt : ∀ i j n, i < j →
      u i j n = (τ (latticeShift (latticeShift n i) j) * τ n) /
        (τ (latticeShift n i) * τ (latticeShift n j)))
    (hu_anti : ∀ i j n, i ≠ j → u j i n + u i j n = 0)
    {i j k : Fin N} (hij : i < j) (hjk : j < k) (n : Fin N → ℤ) :
    τ (latticeShift n i) * τ (latticeShift (latticeShift n j) k) -
        τ (latticeShift n j) * τ (latticeShift (latticeShift n i) k) +
        τ (latticeShift n k) * τ (latticeShift (latticeShift n i) j) = 0 ↔
      u i j n + u j k n + u k i n = 0 := by
  have hik : i < k := lt_trans hij hjk
  rw [eq_neg_of_add_eq_zero_left (hu_anti i k n (ne_of_lt hik)),
    hu_lt i j n hij, hu_lt j k n hjk, hu_lt i k n hik]
  have h0 := hτ n
  have hi := hτ (latticeShift n i)
  have hj := hτ (latticeShift n j)
  have hk := hτ (latticeShift n k)
  have hcomb :
      (τ (latticeShift (latticeShift n i) j) * τ n) /
          (τ (latticeShift n i) * τ (latticeShift n j)) +
        (τ (latticeShift (latticeShift n j) k) * τ n) /
          (τ (latticeShift n j) * τ (latticeShift n k)) +
        -((τ (latticeShift (latticeShift n i) k) * τ n) /
          (τ (latticeShift n i) * τ (latticeShift n k))) =
      τ n * (τ (latticeShift n i) * τ (latticeShift (latticeShift n j) k) -
        τ (latticeShift n j) * τ (latticeShift (latticeShift n i) k) +
        τ (latticeShift n k) * τ (latticeShift (latticeShift n i) j)) /
        (τ (latticeShift n i) * τ (latticeShift n j) * τ (latticeShift n k)) := by
    field_simp [hi, hj, hk]; ring
  rw [hcomb, div_eq_zero_iff, or_iff_left (mul_ne_zero (mul_ne_zero hi hj) hk),
    mul_eq_zero, or_iff_right h0]

end DesarguesLinear

section Witnesses

/-- Non-constant $\tau$-function on `Fin 3 → ℤ` over `ℚ` satisfying Miwa's discrete BKP equation:
`τ n = 2 ^ (n 0 * n 1) * (5 / 7) ^ (n 0 * n 2) * 3 ^ (n 1 * n 2)`. -/
def moutardWitnessTauFin3 (n : Fin 3 → ℤ) : ℚ :=
  (2 : ℚ) ^ (n 0 * n 1) * (5 / 7 : ℚ) ^ (n 0 * n 2) * (3 : ℚ) ^ (n 1 * n 2)

/-- Antisymmetric discrete Moutard coefficient array on `Fin 3 → ℤ` associated with
`moutardWitnessTauFin3`. -/
def moutardWitnessFFin3 (i j : Fin 3) (_ : Fin 3 → ℤ) : ℚ :=
  ![![0, 1 / 2, 7 / 5], ![-1 / 2, 0, 1 / 3], ![-7 / 5, -1 / 3, 0]] i j

/-- Non-degenerate vector-valued discrete Moutard map `ν : (Fin 3 → ℤ) → ℚ × ℚ × ℚ`
satisfying `IsDiscreteMoutardSystem moutardWitnessNuFin3 moutardWitnessFFin3` with linearly
independent shifted vectors at `0`. -/
def moutardWitnessNuFin3 (n : Fin 3 → ℤ) : ℚ × ℚ × ℚ :=
  (1,
   (2 : ℚ) ^ n 0 * (4 / 5 : ℚ) ^ n 1 * (19 / 17 : ℚ) ^ n 2,
   (3 : ℚ) ^ n 0 * (5 / 7 : ℚ) ^ n 1 * (13 / 11 : ℚ) ^ n 2)

private lemma moutardWitnessTauFin3_ne_zero (n : Fin 3 → ℤ) :
    moutardWitnessTauFin3 n ≠ 0 := by
  dsimp only [moutardWitnessTauFin3]
  exact mul_ne_zero
    (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num)))
    (zpow_ne_zero _ (by norm_num))

private lemma moutardWitnessNuFin3_shift (n : Fin 3 → ℤ) (i : Fin 3) :
    moutardWitnessNuFin3 (latticeShift n i) =
      (1, ![2, 4 / 5, 19 / 17] i * (moutardWitnessNuFin3 n).2.1,
          ![3, 5 / 7, 13 / 11] i * (moutardWitnessNuFin3 n).2.2) := by
  fin_cases i <;> ext <;> simp [moutardWitnessNuFin3, zpow_add_one₀] <;> ring

private lemma moutardWitnessTauFin3_shift (n : Fin 3 → ℤ) (i : Fin 3) :
    moutardWitnessTauFin3 (latticeShift n i) =
      moutardWitnessTauFin3 n *
        ![(2 : ℚ) ^ n 1 * (5 / 7 : ℚ) ^ n 2,
          (2 : ℚ) ^ n 0 * (3 : ℚ) ^ n 2,
          (5 / 7 : ℚ) ^ n 0 * (3 : ℚ) ^ n 1] i := by
  fin_cases i <;> simp [moutardWitnessTauFin3, add_mul, mul_add,
    zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
    zpow_add₀ (by norm_num : (5 / 7 : ℚ) ≠ 0),
    zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0)] <;> ring

/-- Non-vacuity witness for the discrete Moutard system and Miwa's discrete BKP equation on
`Fin 3 → ℤ` over `ℚ`. -/
theorem moutardWitnessFin3_valid :
    IsDiscreteMoutardSystem moutardWitnessNuFin3 moutardWitnessFFin3 ∧
      LinearIndependent ℚ
        ![moutardWitnessNuFin3 (latticeShift 0 0),
          moutardWitnessNuFin3 (latticeShift 0 1),
          moutardWitnessNuFin3 (latticeShift 0 2)] ∧
      (∀ n, moutardWitnessTauFin3 n ≠ 0) ∧
      (∀ i j n, i < j →
        moutardWitnessFFin3 i j n =
          (moutardWitnessTauFin3 (latticeShift n i) * moutardWitnessTauFin3 (latticeShift n j)) /
            (moutardWitnessTauFin3 n *
              moutardWitnessTauFin3 (latticeShift (latticeShift n i) j))) ∧
      (∀ n,
        moutardWitnessTauFin3 n *
            moutardWitnessTauFin3 (latticeShift (latticeShift (latticeShift n 0) 1) 2) =
          moutardWitnessTauFin3 (latticeShift (latticeShift n 0) 1) *
              moutardWitnessTauFin3 (latticeShift n 2) -
            moutardWitnessTauFin3 (latticeShift (latticeShift n 0) 2) *
              moutardWitnessTauFin3 (latticeShift n 1) +
            moutardWitnessTauFin3 (latticeShift (latticeShift n 1) 2) *
              moutardWitnessTauFin3 (latticeShift n 0)) := by
  refine ⟨?_, ?_, moutardWitnessTauFin3_ne_zero, ?_, ?_⟩
  · intro i j n hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (rw [moutardWitnessNuFin3_shift, moutardWitnessNuFin3_shift, moutardWitnessNuFin3_shift]
         dsimp [moutardWitnessFFin3, moutardWitnessNuFin3]
         ext <;> ring)
  · rw [Fintype.linearIndependent_iff]
    intro g hg r
    have hg' :
        g 0 • ((1 : ℚ), (2 : ℚ), (3 : ℚ)) +
          g 1 • ((1 : ℚ), (4 / 5 : ℚ), (5 / 7 : ℚ)) +
          g 2 • ((1 : ℚ), (19 / 17 : ℚ), (13 / 11 : ℚ)) = 0 := by
      simpa [Fin.sum_univ_three, moutardWitnessNuFin3_shift, moutardWitnessNuFin3] using hg
    have h0 : g 0 + g 1 + g 2 = 0 := by simpa using congrArg Prod.fst hg'
    have h1 : g 0 * 2 + g 1 * (4 / 5) + g 2 * (19 / 17) = 0 := by
      simpa using congrArg (fun p : ℚ × ℚ × ℚ ↦ p.2.1) hg'
    have h2 : g 0 * 3 + g 1 * (5 / 7) + g 2 * (13 / 11) = 0 := by
      simpa using congrArg (fun p : ℚ × ℚ × ℚ ↦ p.2.2) hg'
    have hg0 : g 0 = 0 := by linarith
    have hg1 : g 1 = 0 := by linarith
    have hg2 : g 2 = 0 := by linarith
    fin_cases r
    · exact hg0
    · exact hg1
    · exact hg2
  · intro i j n hij
    have hne := moutardWitnessTauFin3_ne_zero
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | (simp [moutardWitnessFFin3, moutardWitnessTauFin3_shift, zpow_add_one₀]
         field_simp [hne n])
  · intro n
    simp [moutardWitnessTauFin3_shift, zpow_add_one₀]
    ring

/-- Non-constant $\tau$-function on `Fin 3 → ℤ` over `ℚ` satisfying Hirota's discrete KP equation:
`τ n = 2 ^ (n 0 * n 2)`. -/
def desarguesWitnessTauFin3 (n : Fin 3 → ℤ) : ℚ :=
  (2 : ℚ) ^ (n 0 * n 2)

/-- Antisymmetric Desargues coefficient array on `Fin 3 → ℤ` associated with
`desarguesWitnessTauFin3`. -/
def desarguesWitnessUFin3 (i j : Fin 3) (_ : Fin 3 → ℤ) : ℚ :=
  ![![0, 1, 2], ![-1, 0, 1], ![-2, -1, 0]] i j

/-- Homogeneous-coordinate Desargues map `ψ : (Fin 3 → ℤ) → ℚ × ℚ × ℚ` satisfying
`IsDesarguesLinearSystem desarguesWitnessPsiFin3 desarguesWitnessUFin3`. -/
def desarguesWitnessPsiFin3 (n : Fin 3 → ℤ) : ℚ × ℚ × ℚ :=
  ((3 : ℚ) ^ n 0 * (2 : ℚ) ^ n 1,
   (4 : ℚ) ^ n 0 * (3 : ℚ) ^ n 1 * (2 : ℚ) ^ n 2,
   (5 : ℚ) ^ n 0 * (4 : ℚ) ^ n 1 * (3 : ℚ) ^ n 2)

private lemma desarguesWitnessPsiFin3_shift (n : Fin 3 → ℤ) (i : Fin 3) :
    desarguesWitnessPsiFin3 (latticeShift n i) =
      (![3, 2, 1] i * (desarguesWitnessPsiFin3 n).1,
       ![4, 3, 2] i * (desarguesWitnessPsiFin3 n).2.1,
       ![5, 4, 3] i * (desarguesWitnessPsiFin3 n).2.2) := by
  fin_cases i <;> ext <;> simp [desarguesWitnessPsiFin3, zpow_add_one₀] <;> ring

private lemma desarguesWitnessTauFin3_shift (n : Fin 3 → ℤ) (i : Fin 3) :
    desarguesWitnessTauFin3 (latticeShift n i) =
      desarguesWitnessTauFin3 n * ![(2 : ℚ) ^ n 2, 1, (2 : ℚ) ^ n 0] i := by
  fin_cases i <;> simp [desarguesWitnessTauFin3, add_mul, mul_add,
    zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]

/-- Non-vacuity witness for the Desargues linear system and Hirota's discrete KP equation on
`Fin 3 → ℤ` over `ℚ`. -/
theorem desarguesWitnessFin3_valid :
    IsDesarguesLinearSystem desarguesWitnessPsiFin3 desarguesWitnessUFin3 ∧
      (∀ n, LinearIndependent ℚ ![desarguesWitnessPsiFin3 (latticeShift n 0),
        desarguesWitnessPsiFin3 n]) ∧
      (∀ n, desarguesWitnessTauFin3 n ≠ 0) ∧
      (∀ i j n, i < j →
        desarguesWitnessUFin3 i j n =
          (desarguesWitnessTauFin3 (latticeShift (latticeShift n i) j) *
            desarguesWitnessTauFin3 n) /
            (desarguesWitnessTauFin3 (latticeShift n i) *
              desarguesWitnessTauFin3 (latticeShift n j))) ∧
      (∀ n,
        desarguesWitnessTauFin3 (latticeShift n 0) *
            desarguesWitnessTauFin3 (latticeShift (latticeShift n 1) 2) -
          desarguesWitnessTauFin3 (latticeShift n 1) *
            desarguesWitnessTauFin3 (latticeShift (latticeShift n 0) 2) +
          desarguesWitnessTauFin3 (latticeShift n 2) *
            desarguesWitnessTauFin3 (latticeShift (latticeShift n 0) 1) = 0) := by
  have hne : ∀ n, desarguesWitnessTauFin3 n ≠ 0 := fun n ↦ zpow_ne_zero _ (by norm_num)
  refine ⟨?_, ?_, hne, ?_, ?_⟩
  · intro i j n hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (rw [desarguesWitnessPsiFin3_shift, desarguesWitnessPsiFin3_shift]
         dsimp [desarguesWitnessUFin3, desarguesWitnessPsiFin3]
         ext <;> ring)
  · intro n
    rw [Fintype.linearIndependent_iff]
    intro g hg r
    have hg' := hg
    rw [desarguesWitnessPsiFin3_shift] at hg'
    have hfst : g 0 * (3 * ((3 : ℚ) ^ n 0 * (2 : ℚ) ^ n 1)) +
        g 1 * ((3 : ℚ) ^ n 0 * (2 : ℚ) ^ n 1) = 0 := by
      simpa [Fin.sum_univ_two, desarguesWitnessPsiFin3] using congrArg Prod.fst hg'
    have hsnd : g 0 * (4 * ((4 : ℚ) ^ n 0 * (3 : ℚ) ^ n 1 * (2 : ℚ) ^ n 2)) +
        g 1 * ((4 : ℚ) ^ n 0 * (3 : ℚ) ^ n 1 * (2 : ℚ) ^ n 2) = 0 := by
      simpa [Fin.sum_univ_two, desarguesWitnessPsiFin3] using
        congrArg (fun p : ℚ × ℚ × ℚ ↦ p.2.1) hg'
    have hpx : (3 : ℚ) ^ n 0 * (2 : ℚ) ^ n 1 ≠ 0 :=
      mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num))
    have hpy : (4 : ℚ) ^ n 0 * (3 : ℚ) ^ n 1 * (2 : ℚ) ^ n 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ (by norm_num)))
        (zpow_ne_zero _ (by norm_num))
    have hx : (3 * g 0 + g 1) * ((3 : ℚ) ^ n 0 * (2 : ℚ) ^ n 1) = 0 := by rw [← hfst]; ring
    have hy : (4 * g 0 + g 1) * ((4 : ℚ) ^ n 0 * (3 : ℚ) ^ n 1 * (2 : ℚ) ^ n 2) = 0 := by
      rw [← hsnd]; ring
    have hx0 : 3 * g 0 + g 1 = 0 := (mul_eq_zero.mp hx).resolve_right hpx
    have hy0 : 4 * g 0 + g 1 = 0 := (mul_eq_zero.mp hy).resolve_right hpy
    have hg0 : g 0 = 0 := by linarith
    have hg1 : g 1 = 0 := by linarith
    fin_cases r
    · exact hg0
    · exact hg1
  · intro i j n hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | (simp [desarguesWitnessUFin3, desarguesWitnessTauFin3_shift, zpow_add_one₀]
         field_simp [hne n])
  · intro n
    simp [desarguesWitnessTauFin3_shift, zpow_add_one₀]
    ring

/-- Negative benchmark showing that homogeneous-coordinate vectors of a Desargues linear system
need not be affinely collinear in the ambient vector space `V` prior to projectivization or
affine-chart normalization. -/
theorem not_collinear_unnormalized_desarguesWitnessFin3 :
    ¬ Collinear ℚ
      ({desarguesWitnessPsiFin3 (latticeShift 0 0),
        desarguesWitnessPsiFin3 (latticeShift 0 1),
        desarguesWitnessPsiFin3 0} : Set (ℚ × ℚ × ℚ)) := by
  rw [collinear_iff_of_mem (p₀ := desarguesWitnessPsiFin3 0) (by simp)]
  rintro ⟨v, hv⟩
  obtain ⟨r₁, hr₁⟩ := hv (desarguesWitnessPsiFin3 (latticeShift 0 0)) (by simp)
  obtain ⟨r₂, hr₂⟩ := hv (desarguesWitnessPsiFin3 (latticeShift 0 1)) (by simp)
  have h0 : desarguesWitnessPsiFin3 0 = (1, 1, 1) := by simp [desarguesWitnessPsiFin3]
  have hs0 : desarguesWitnessPsiFin3 (latticeShift 0 0) = (3, 4, 5) := by
    simp [desarguesWitnessPsiFin3_shift, h0]
  have hs1 : desarguesWitnessPsiFin3 (latticeShift 0 1) = (2, 3, 4) := by
    simp [desarguesWitnessPsiFin3_shift, h0]
  rw [hs0, h0, vadd_eq_add] at hr₁
  rw [hs1, h0, vadd_eq_add] at hr₂
  have hx1 : (3 : ℚ) = r₁ * v.1 + 1 := congrArg Prod.fst hr₁
  have hy1 : (4 : ℚ) = r₁ * v.2.1 + 1 := congrArg (fun p : ℚ × ℚ × ℚ ↦ p.2.1) hr₁
  have hx2 : (2 : ℚ) = r₂ * v.1 + 1 := congrArg Prod.fst hr₂
  have hy2 : (3 : ℚ) = r₂ * v.2.1 + 1 := congrArg (fun p : ℚ × ℚ × ℚ ↦ p.2.1) hr₂
  have hdet : (r₁ * v.1) * (r₂ * v.2.1) = (r₁ * v.2.1) * (r₂ * v.1) := by ring
  have h1 : r₁ * v.1 = 2 := by linarith
  have h2 : r₁ * v.2.1 = 3 := by linarith
  have h3 : r₂ * v.1 = 1 := by linarith
  have h4 : r₂ * v.2.1 = 2 := by linarith
  rw [h1, h4, h2, h3] at hdet
  norm_num at hdet

end Witnesses

end Papers.arxiv_2308_15959
