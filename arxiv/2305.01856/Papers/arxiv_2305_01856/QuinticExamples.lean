module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhawesh Mishra, "Prime Power Residue and
   Linear Coverings of Vector Space over $\mathbb{F}_{q}$", arXiv:2305.01856,
   https://arxiv.org/abs/2305.01856, DOI: https://doi.org/10.1016/j.ffa.2023.102199. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01856.MainTheorem

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2305_01856.CubicExamples

/-!
# Quintic Power-Residue Set Families via Hyperplane Coverings

This module formalizes the concrete quintic (`q = 5`) family of finite integer sets constructed
from a linear hyperplane covering of `Fin 3 → ZMod 5`, together with its multiplicative scaling
family of cardinality `4095` and the concrete instantiation at `(p₁, p₂, p₃) = (2, 3, 7)`.

## Main declarations

* `Papers.arxiv_2305_01856.quinticBaseTuple`, `Papers.arxiv_2305_01856.quinticBaseSet`,
  `Papers.arxiv_2305_01856.quinticExponentMatrix`,
  `Papers.arxiv_2305_01856.isLinearCovering_quinticExponentMatrix`,
  `Papers.arxiv_2305_01856.card_quinticBaseSet`,
  `Papers.arxiv_2305_01856.ne_zero_of_mem_quinticBaseSet`,
  `Papers.arxiv_2305_01856.exactPrimePowDvd_quinticBaseTuple`,
  `Papers.arxiv_2305_01856.not_isPower_of_mem_quinticBaseSet`,
  `Papers.arxiv_2305_01856.powFreePrimeFactors_quinticBaseSet`,
  `Papers.arxiv_2305_01856.containsPowModAlmostAllPrimes_quinticBaseSet`,
  `Papers.arxiv_2305_01856.almostEveryPrime_quinticBaseSet`,
  `Papers.arxiv_2305_01856.containsPowModPrime_quinticBaseSet_of_ne`,
  `Papers.arxiv_2305_01856.containsPowModPrime_quinticBaseSet`: for pairwise distinct primes `p₁`,
  `p₂`, `p₃`, `quinticBaseSet p₁ p₂ p₃` has associated hyperplanes covering `Fin 3 → ZMod 5` and
  contains a fifth-power residue modulo every prime not dividing `5 * p₁ * p₂ * p₃` (hence modulo
  almost every prime).
* `Papers.arxiv_2305_01856.quinticScaledTuple`, `Papers.arxiv_2305_01856.quinticScaledSet`,
  `Papers.arxiv_2305_01856.quinticAdditionalSets`,
  `Papers.arxiv_2305_01856.injOn_quinticScaledSet`,
  `Papers.arxiv_2305_01856.card_quinticAdditionalSets`,
  `Papers.arxiv_2305_01856.quinticBaseSet_notMem_quinticAdditionalSets`,
  `Papers.arxiv_2305_01856.containsPowModAlmostAllPrimes_quinticScaledSet`,
  `Papers.arxiv_2305_01856.almostEveryPrime_quinticScaledSet`,
  `Papers.arxiv_2305_01856.biUnion_primeFactors_quinticScaledSet`,
  `Papers.arxiv_2305_01856.powFreePrimeFactors_quinticScaledSet`,
  `Papers.arxiv_2305_01856.associatedHyperplaneSet_quinticScaledTuple`,
  `Papers.arxiv_2305_01856.containsPowModAlmostAllPrimes_of_mem_quinticAdditionalSets`,
  `Papers.arxiv_2305_01856.almostEveryPrime_of_mem_quinticAdditionalSets`,
  `Papers.arxiv_2305_01856.biUnion_primeFactors_of_mem_quinticAdditionalSets`,
  `Papers.arxiv_2305_01856.powFreePrimeFactors_of_mem_quinticAdditionalSets`,
  `Papers.arxiv_2305_01856.associatedHyperplaneSet_of_mem_quinticAdditionalSets`: the
  `4 ^ 6 - 1 = 4095` additional six-element quintic residue sets obtained from
  `quinticBaseTuple p₁ p₂ p₃` by nowhere-zero exponent tuples `a ≠ fun _ ↦ 1` in `Fin 6 → ZMod 5`.
* `Papers.arxiv_2305_01856.quintic_example_two_three_seven`: concrete witness at
  `(p₁, p₂, p₃) = (2, 3, 7)`.

## Source correspondence

* `elsarticle-template-num.tex`:
  - Section 3.2, item 3 (lines 321–330): `quinticBaseTuple`, `quinticBaseSet`,
    `quinticExponentMatrix`, `isLinearCovering_quinticExponentMatrix`,
    `containsPowModAlmostAllPrimes_quinticBaseSet`, `containsPowModPrime_quinticBaseSet_of_ne`,
    `containsPowModPrime_quinticBaseSet`, `quintic_example_two_three_seven`.
  - Section 3.2, item 4 (lines 331–339): `quinticScaledTuple`, `quinticScaledSet`,
    `quinticAdditionalSets`, `injOn_quinticScaledSet`, `card_quinticAdditionalSets`,
    `containsPowModAlmostAllPrimes_quinticScaledSet`, `biUnion_primeFactors_quinticScaledSet`,
    `associatedHyperplaneSet_quinticScaledTuple`,
    `containsPowModAlmostAllPrimes_of_mem_quinticAdditionalSets`,
    `biUnion_primeFactors_of_mem_quinticAdditionalSets`,
    `associatedHyperplaneSet_of_mem_quinticAdditionalSets`.

## Formalization Notes

* Formalization notes:
  - In Section 3.2 (item 3, line 321), the text assumes $p_1, p_2, p_3 \neq 5$. All conclusions in
    items 3–4 hold for arbitrary pairwise distinct primes $p_1, p_2, p_3$ without assuming
    $p_i \neq 5$; the general theorems omit the unneeded $p_i \neq 5$ hypotheses, while
    `quintic_example_two_three_seven` instantiates primes satisfying $p_i \neq 5$.
  - In Section 3.2 (item 4, line 331), nonzero elements $a_j \in \mathbb{F}_5 \setminus \{0\}$ act
    as exponents via `ZMod.val` in $\{1, 2, 3, 4\}$, and restricting to $(a_j) \neq (1, \dots, 1)$
    excludes the base set itself, yielding $4^6 - 1 = 4095$ distinct additional sets by
    injectivity of $a \mapsto \{b_j^{a_j}\}$ on $(\mathbb{F}_5 \setminus \{0\})^6$.
-/

public section

open PaperLib

namespace Papers.arxiv_2305_01856

private lemma prime_triple {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (i : Fin 3) : (![p₁, p₂, p₃] i).Prime := by
  fin_cases i
  · exact hp₁
  · exact hp₂
  · exact hp₃

private lemma injective_triple {p₁ p₂ p₃ : ℕ} (hp₁₂ : p₁ ≠ p₂) (hp₁₃ : p₁ ≠ p₃)
    (hp₂₃ : p₂ ≠ p₃) : Function.Injective ![p₁, p₂, p₃] := by
  intro i₁ i₂ h
  fin_cases i₁ <;> fin_cases i₂
  · rfl
  · exact absurd h hp₁₂
  · exact absurd h hp₁₃
  · exact absurd h.symm hp₁₂
  · rfl
  · exact absurd h hp₂₃
  · exact absurd h.symm hp₁₃
  · exact absurd h.symm hp₂₃
  · rfl

private lemma prime_five : Nat.Prime 5 := by decide

/-! ### Quintic (`q = 5`) base family -/

/-- The six-tuple `![p₁, p₂ * p₃, p₁ * p₂ * p₃, p₁ ^ 2 * p₂ * p₃, p₁ ^ 3 * p₂ * p₃,
p₁ ^ 4 * p₂ * p₃]` of integers attached to `p₁, p₂, p₃ : ℕ`. -/
def quinticBaseTuple (p₁ p₂ p₃ : ℕ) : Fin 6 → ℤ :=
  ![(p₁ : ℤ), (p₂ : ℤ) * p₃, (p₁ : ℤ) * p₂ * p₃, (p₁ : ℤ) ^ 2 * p₂ * p₃,
    (p₁ : ℤ) ^ 3 * p₂ * p₃, (p₁ : ℤ) ^ 4 * p₂ * p₃]

/-- Explicit vector formula for `quinticBaseTuple`. -/
theorem quinticBaseTuple_def (p₁ p₂ p₃ : ℕ) :
    quinticBaseTuple p₁ p₂ p₃ =
      ![(p₁ : ℤ), (p₂ : ℤ) * p₃, (p₁ : ℤ) * p₂ * p₃, (p₁ : ℤ) ^ 2 * p₂ * p₃,
        (p₁ : ℤ) ^ 3 * p₂ * p₃, (p₁ : ℤ) ^ 4 * p₂ * p₃] := by rfl

@[simp, grind =]
theorem quinticBaseTuple_apply (p₁ p₂ p₃ : ℕ) (j : Fin 6) :
    quinticBaseTuple p₁ p₂ p₃ j =
      (![(p₁ : ℤ), (p₂ : ℤ) * p₃, (p₁ : ℤ) * p₂ * p₃, (p₁ : ℤ) ^ 2 * p₂ * p₃,
        (p₁ : ℤ) ^ 3 * p₂ * p₃, (p₁ : ℤ) ^ 4 * p₂ * p₃] : Fin 6 → ℤ) j := by rfl

/-- The finite set `{p₁, p₂ * p₃, p₁ * p₂ * p₃, p₁ ^ 2 * p₂ * p₃, p₁ ^ 3 * p₂ * p₃,
p₁ ^ 4 * p₂ * p₃}` as the image of `quinticBaseTuple p₁ p₂ p₃`. -/
def quinticBaseSet (p₁ p₂ p₃ : ℕ) : Finset ℤ :=
  Finset.univ.image (quinticBaseTuple p₁ p₂ p₃)

/-- Explicit `Finset.image` formula for `quinticBaseSet`. -/
theorem quinticBaseSet_def (p₁ p₂ p₃ : ℕ) :
    quinticBaseSet p₁ p₂ p₃ = Finset.univ.image (quinticBaseTuple p₁ p₂ p₃) := by rfl

@[simp, grind =]
theorem mem_quinticBaseSet_iff {p₁ p₂ p₃ : ℕ} {b : ℤ} :
    b ∈ quinticBaseSet p₁ p₂ p₃ ↔ ∃ j : Fin 6, quinticBaseTuple p₁ p₂ p₃ j = b := by
  simp [quinticBaseSet_def]

/-- Explicit six-element literal representation of `quinticBaseSet p₁ p₂ p₃`. -/
theorem quinticBaseSet_eq (p₁ p₂ p₃ : ℕ) :
    quinticBaseSet p₁ p₂ p₃ =
      {(p₁ : ℤ), (p₂ : ℤ) * p₃, (p₁ : ℤ) * p₂ * p₃, (p₁ : ℤ) ^ 2 * p₂ * p₃,
        (p₁ : ℤ) ^ 3 * p₂ * p₃, (p₁ : ℤ) ^ 4 * p₂ * p₃} := by
  ext b
  rw [mem_quinticBaseSet_iff]
  simp only [Fin.exists_fin_succ, Fin.isValue, Fin.exists_fin_zero, or_false,
    quinticBaseTuple_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.mem_insert,
    Finset.mem_singleton]
  tauto

/-- The `3 × 6` exponent matrix `![![1, 0, 1, 2, 3, 4], ![0, 1, 1, 1, 1, 1], ![0, 1, 1, 1, 1, 1]]`
of `quinticBaseTuple`. -/
def quinticExponentMatrix : Fin 3 → Fin 6 → ℕ :=
  ![![1, 0, 1, 2, 3, 4], ![0, 1, 1, 1, 1, 1], ![0, 1, 1, 1, 1, 1]]

/-- Explicit nested-tuple formula for `quinticExponentMatrix`. -/
theorem quinticExponentMatrix_def :
    quinticExponentMatrix =
      ![![1, 0, 1, 2, 3, 4], ![0, 1, 1, 1, 1, 1], ![0, 1, 1, 1, 1, 1]] := by rfl

@[simp, grind =]
theorem quinticExponentMatrix_apply (i : Fin 3) (j : Fin 6) :
    quinticExponentMatrix i j =
      (![![1, 0, 1, 2, 3, 4], ![0, 1, 1, 1, 1, 1],
        ![0, 1, 1, 1, 1, 1]] : Fin 3 → Fin 6 → ℕ) i j := by rfl

private lemma natAbs_quinticBaseTuple_eq_prod (p₁ p₂ p₃ : ℕ) (j : Fin 6) :
    (quinticBaseTuple p₁ p₂ p₃ j).natAbs =
      ∏ i : Fin 3, (![p₁, p₂, p₃] i) ^ quinticExponentMatrix i j := by
  fin_cases j <;> simp [Fin.prod_univ_three, Int.natAbs_mul, Int.natAbs_pow, mul_assoc]

/-- The six hyperplanes `x₁ = 0`, `x₂ + x₃ = 0`, `x₁ + x₂ + x₃ = 0`, `2 x₁ + x₂ + x₃ = 0`,
`3 x₁ + x₂ + x₃ = 0`, `4 x₁ + x₂ + x₃ = 0` associated with `quinticExponentMatrix` form a
linear covering of `Fin 3 → ZMod 5`. -/
theorem isLinearCovering_quinticExponentMatrix :
    Submodule.IsLinearCovering (associatedHyperplaneSet 5 quinticExponentMatrix) := by
  let _ : Fact (Nat.Prime 5) := ⟨prime_five⟩
  rw [Submodule.isLinearCovering_iff]
  refine ⟨fun H hH ↦ ?_, fun x ↦ ?_⟩
  · rcases mem_associatedHyperplaneSet_iff.mp hH with ⟨j, rfl⟩
    refine ZMod.coordHyperplane_ne_top_iff.mpr (Function.ne_iff.mpr ?_)
    fin_cases j
    · exact ⟨0, by decide⟩
    all_goals exact ⟨1, by decide⟩
  · have hex : ∃ j : Fin 6, ∑ i : Fin 3, (quinticExponentMatrix i j : ZMod 5) * x i = 0 := by
      by_cases hx0 : x 0 = 0
      · exact ⟨0, by simp [Fin.sum_univ_three, hx0]⟩
      · let u : ZMod 5 := -(x 1 + x 2) * (x 0)⁻¹
        let m : ℕ := u.val
        have hm_lt : m < 5 := ZMod.val_lt u
        have hx2 : x 2 = -(m : ZMod 5) * x 0 - x 1 := by
          have hu_cast : (m : ZMod 5) = -(x 1 + x 2) * (x 0)⁻¹ := ZMod.natCast_zmod_val u
          calc
            x 2 = -(-(x 1 + x 2) * (x 0)⁻¹ * x 0) - x 1 := by
              rw [inv_mul_cancel_right₀ hx0]; ring
            _ = -(m : ZMod 5) * x 0 - x 1 := by rw [← hu_cast]; ring
        rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with
          hm | hm | hm | hm | hm <;> rw [hm] at hx2
        · exact ⟨1, by rw [Fin.sum_univ_three, hx2]; simp⟩
        · exact ⟨2, by rw [Fin.sum_univ_three, hx2]; simp⟩
        · exact ⟨3, by rw [Fin.sum_univ_three, hx2]; simp⟩
        · exact ⟨4, by rw [Fin.sum_univ_three, hx2]; simp⟩
        · exact ⟨5, by rw [Fin.sum_univ_three, hx2]; simp⟩
    rcases hex with ⟨j, hj⟩
    exact ⟨ZMod.coordHyperplane (fun i ↦ (quinticExponentMatrix i j : ZMod 5)),
      mem_associatedHyperplaneSet_iff.mpr ⟨j, rfl⟩,
      ZMod.mem_coordHyperplane_iff.mpr hj⟩

private lemma natAbs_quinticBaseTuple_of_ne_zero (p₁ p₂ p₃ : ℕ) {j : Fin 6} (hj : j ≠ 0) :
    (quinticBaseTuple p₁ p₂ p₃ j).natAbs = p₁ ^ (j.val - 1) * (p₂ * p₃) := by
  fin_cases j
  · exact absurd rfl hj
  all_goals simp [Int.natAbs_mul, Int.natAbs_pow, mul_assoc]

/-- For primes `p₁`, `p₂`, `p₃`, the tuple `quinticBaseTuple p₁ p₂ p₃` is injective. -/
theorem quinticBaseTuple_injective {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) : Function.Injective (quinticBaseTuple p₁ p₂ p₃) := by
  have hp23 : 4 ≤ p₂ * p₃ := Nat.mul_le_mul hp₂.two_le hp₃.two_le
  have hnot_prod : p₁ ≠ p₂ * p₃ := by
    intro heq
    rcases (Nat.dvd_prime hp₁).mp ⟨p₃, heq⟩ with rfl | rfl
    · exact hp₂.ne_one rfl
    · have : 2 ≤ p₃ := hp₃.two_le
      nlinarith
  have hzero_ne : ∀ {j : Fin 6}, j ≠ 0 →
      (quinticBaseTuple p₁ p₂ p₃ 0).natAbs ≠ (quinticBaseTuple p₁ p₂ p₃ j).natAbs := by
    intro j hj heq
    rw [natAbs_quinticBaseTuple_of_ne_zero p₁ p₂ p₃ hj] at heq
    simp only [Fin.isValue, quinticBaseTuple_apply, Matrix.cons_val_zero,
      Int.natAbs_natCast] at heq
    by_cases hj1 : j = 1
    · subst hj1; exact hnot_prod (by simpa using heq)
    · have hj_ge : 2 ≤ j.val := by
        have := Fin.val_ne_zero_iff.mpr hj
        have : j.val ≠ 1 := fun hv ↦ hj1 (Fin.ext hv)
        omega
      have hpow_ge : p₁ ≤ p₁ ^ (j.val - 1) := le_self_pow₀ hp₁.one_lt.le (by omega)
      nlinarith [hp₁.two_le]
  intro j₁ j₂ h
  have habs := congrArg Int.natAbs h
  by_cases hj₁ : j₁ = 0
  · subst hj₁
    by_cases hj₂ : j₂ = 0
    · exact hj₂.symm
    · exact absurd habs (hzero_ne hj₂)
  · by_cases hj₂ : j₂ = 0
    · subst hj₂; exact absurd habs.symm (hzero_ne hj₁)
    · rw [natAbs_quinticBaseTuple_of_ne_zero p₁ p₂ p₃ hj₁,
        natAbs_quinticBaseTuple_of_ne_zero p₁ p₂ p₃ hj₂] at habs
      have hpow_eq : p₁ ^ (j₁.val - 1) = p₁ ^ (j₂.val - 1) :=
        Nat.mul_right_cancel (by omega : 0 < p₂ * p₃) habs
      have hexp := (Nat.pow_right_injective hp₁.two_le) hpow_eq
      have : 1 ≤ j₁.val := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_zero_iff.mpr hj₁)
      have : 1 ≤ j₂.val := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_zero_iff.mpr hj₂)
      exact Fin.ext (by omega)

/-- For primes `p₁`, `p₂`, `p₃`, `quinticBaseSet p₁ p₂ p₃` has cardinality `6`. -/
theorem card_quinticBaseSet {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) :
    (quinticBaseSet p₁ p₂ p₃).card = 6 := by
  rw [quinticBaseSet_def,
    Finset.card_image_of_injective _ (quinticBaseTuple_injective hp₁ hp₂ hp₃),
    Finset.card_univ, Fintype.card_fin]

private lemma quinticBaseTuple_ne_zero {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) (j : Fin 6) : quinticBaseTuple p₁ p₂ p₃ j ≠ 0 := by
  rw [← Int.natAbs_ne_zero, natAbs_quinticBaseTuple_eq_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
    pow_ne_zero _ (prime_triple hp₁ hp₂ hp₃ i).ne_zero

/-- For primes `p₁`, `p₂`, `p₃`, every element of `quinticBaseSet p₁ p₂ p₃` is nonzero. -/
theorem ne_zero_of_mem_quinticBaseSet {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) {b : ℤ} (hb : b ∈ quinticBaseSet p₁ p₂ p₃) : b ≠ 0 := by
  rcases mem_quinticBaseSet_iff.mp hb with ⟨j, rfl⟩
  exact quinticBaseTuple_ne_zero hp₁ hp₂ hp₃ j

/-- For pairwise distinct primes `p₁`, `p₂`, `p₃`, `quinticExponentMatrix i j` is the exact
power of `![p₁, p₂, p₃] i` dividing the `5`-free part of `|quinticBaseTuple p₁ p₂ p₃ j|`. -/
theorem exactPrimePowDvd_quinticBaseTuple {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) (hp₁₂ : p₁ ≠ p₂) (hp₁₃ : p₁ ≠ p₃) (hp₂₃ : p₂ ≠ p₃)
    (i : Fin 3) (j : Fin 6) :
    Int.ExactPrimePowDvd (![p₁, p₂, p₃] i) (quinticExponentMatrix i j)
      (Nat.powerFreePart 5 (quinticBaseTuple p₁ p₂ p₃ j).natAbs : ℤ) := by
  rw [natAbs_quinticBaseTuple_eq_prod]
  refine exactPrimePowDvd_powerFreePart_prod_prime_pow (q := 5)
    (μ := fun i' ↦ quinticExponentMatrix i' j) (prime_triple hp₁ hp₂ hp₃)
    (injective_triple hp₁₂ hp₁₃ hp₂₃) (fun i' ↦ ?_) i
  fin_cases i' <;> fin_cases j <;> decide

private lemma not_isPower_quinticBaseTuple {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) (hp₁₂ : p₁ ≠ p₂) (hp₁₃ : p₁ ≠ p₃) (hp₂₃ : p₂ ≠ p₃) (j : Fin 6) :
    ¬ Monoid.IsPower 5 (quinticBaseTuple p₁ p₂ p₃ j) := by
  have hodd : Odd 5 := ⟨2, rfl⟩
  have hb := quinticBaseTuple_ne_zero hp₁ hp₂ hp₃ j
  fin_cases j
  · exact not_isPower_of_exactPrimePowDvd hodd hb hp₁
      (exactPrimePowDvd_quinticBaseTuple hp₁ hp₂ hp₃ hp₁₂ hp₁₃ hp₂₃ 0 0) (by decide)
  · exact not_isPower_of_exactPrimePowDvd hodd hb hp₂
      (exactPrimePowDvd_quinticBaseTuple hp₁ hp₂ hp₃ hp₁₂ hp₁₃ hp₂₃ 1 1) (by decide)
  · exact not_isPower_of_exactPrimePowDvd hodd hb hp₂
      (exactPrimePowDvd_quinticBaseTuple hp₁ hp₂ hp₃ hp₁₂ hp₁₃ hp₂₃ 1 2) (by decide)
  · exact not_isPower_of_exactPrimePowDvd hodd hb hp₂
      (exactPrimePowDvd_quinticBaseTuple hp₁ hp₂ hp₃ hp₁₂ hp₁₃ hp₂₃ 1 3) (by decide)
  · exact not_isPower_of_exactPrimePowDvd hodd hb hp₂
      (exactPrimePowDvd_quinticBaseTuple hp₁ hp₂ hp₃ hp₁₂ hp₁₃ hp₂₃ 1 4) (by decide)
  · exact not_isPower_of_exactPrimePowDvd hodd hb hp₂
      (exactPrimePowDvd_quinticBaseTuple hp₁ hp₂ hp₃ hp₁₂ hp₁₃ hp₂₃ 1 5) (by decide)

/-- For pairwise distinct primes `p₁`, `p₂`, `p₃`, no element of `quinticBaseSet p₁ p₂ p₃` is a
perfect fifth power in `ℤ`. -/
theorem not_isPower_of_mem_quinticBaseSet {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) (hp₁₂ : p₁ ≠ p₂) (hp₁₃ : p₁ ≠ p₃) (hp₂₃ : p₂ ≠ p₃) {b : ℤ}
    (hb : b ∈ quinticBaseSet p₁ p₂ p₃) : ¬ Monoid.IsPower 5 b := by
  rcases mem_quinticBaseSet_iff.mp hb with ⟨j, rfl⟩
  exact not_isPower_quinticBaseTuple hp₁ hp₂ hp₃ hp₁₂ hp₁₃ hp₂₃ j

/-- For primes `p₁`, `p₂`, `p₃`, the primes dividing the `5`-free parts of elements of
`quinticBaseSet p₁ p₂ p₃` are precisely `{p₁, p₂, p₃}`. -/
theorem powFreePrimeFactors_quinticBaseSet {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) : powFreePrimeFactors 5 (quinticBaseSet p₁ p₂ p₃) = {p₁, p₂, p₃} := by
  ext r
  rw [mem_powFreePrimeFactors_iff]
  constructor
  · rintro ⟨b, hb, hr⟩
    have hr' : r ∈ b.natAbs.primeFactors := primeFactors_powerFreePart_subset hr
    rcases mem_quinticBaseSet_iff.mp hb with ⟨j, rfl⟩
    rw [natAbs_quinticBaseTuple_eq_prod,
      mem_primeFactors_prod_prime_pow_iff (prime_triple hp₁ hp₂ hp₃)] at hr'
    rcases hr' with ⟨i, rfl, -⟩
    fin_cases i <;> simp
  · intro hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    have hprod_ne : p₂ * p₃ ≠ 0 := mul_ne_zero hp₂.ne_zero hp₃.ne_zero
    have hpowFree_1 : Nat.powerFreePart 5 (p₂ * p₃) = p₂ * p₃ := by
      refine Nat.eq_of_factorization_eq (Nat.powerFreePart_ne_zero hprod_ne) hprod_ne fun q ↦ ?_
      rw [Nat.factorization_powerFreePart hprod_ne, Nat.factorization_mul hp₂.ne_zero hp₃.ne_zero,
        Finsupp.add_apply, hp₂.factorization, hp₃.factorization, Finsupp.single_apply,
        Finsupp.single_apply]
      split_ifs <;> decide
    rcases hr with hr | hr | hr <;> rw [hr]
    · refine ⟨(p₁ : ℤ), mem_quinticBaseSet_iff.mpr ⟨0, rfl⟩, ?_⟩
      rw [Int.natAbs_natCast, powerFreePart_eq_self_of_prime hp₁ (by decide), Nat.mem_primeFactors]
      exact ⟨hp₁, dvd_rfl, hp₁.ne_zero⟩
    · refine ⟨(p₂ : ℤ) * p₃, mem_quinticBaseSet_iff.mpr ⟨1, rfl⟩, ?_⟩
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, hpowFree_1, Nat.mem_primeFactors]
      exact ⟨hp₂, dvd_mul_right p₂ p₃, hprod_ne⟩
    · refine ⟨(p₂ : ℤ) * p₃, mem_quinticBaseSet_iff.mpr ⟨1, rfl⟩, ?_⟩
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, hpowFree_1, Nat.mem_primeFactors]
      exact ⟨hp₃, dvd_mul_left p₃ p₂, hprod_ne⟩

/-- For pairwise distinct primes `p₁`, `p₂`, `p₃`, `quinticBaseSet p₁ p₂ p₃` contains a
fifth-power residue modulo almost every prime. -/
theorem containsPowModAlmostAllPrimes_quinticBaseSet {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₁₂ : p₁ ≠ p₂) (hp₁₃ : p₁ ≠ p₃) (hp₂₃ : p₂ ≠ p₃) :
    ContainsPowModAlmostAllPrimes 5 (quinticBaseSet p₁ p₂ p₃) := by
  have hp_set : Finset.univ.image ![p₁, p₂, p₃] =
      powFreePrimeFactors 5 (Finset.univ.image (quinticBaseTuple p₁ p₂ p₃)) := by
    rw [← quinticBaseSet_def, powFreePrimeFactors_quinticBaseSet hp₁ hp₂ hp₃]
    ext r
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, Fin.isValue,
      Fin.exists_fin_zero, or_false, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  rw [quinticBaseSet_def,
    containsPowModAlmostAllPrimes_image_iff_isLinearCovering prime_five ⟨2, rfl⟩
      (quinticBaseTuple_ne_zero hp₁ hp₂ hp₃)
      (not_isPower_quinticBaseTuple hp₁ hp₂ hp₃ hp₁₂ hp₁₃ hp₂₃)
      (injective_triple hp₁₂ hp₁₃ hp₂₃) hp_set
      (exactPrimePowDvd_quinticBaseTuple hp₁ hp₂ hp₃ hp₁₂ hp₁₃ hp₂₃)]
  exact isLinearCovering_quinticExponentMatrix

/-- For pairwise distinct primes `p₁`, `p₂`, `p₃`, `quinticBaseSet p₁ p₂ p₃` satisfies
`Nat.ContainsPowerResidueAlmostEveryPrime 5`. -/
theorem almostEveryPrime_quinticBaseSet {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) (hp₁₂ : p₁ ≠ p₂) (hp₁₃ : p₁ ≠ p₃) (hp₂₃ : p₂ ≠ p₃) :
    Nat.ContainsPowerResidueAlmostEveryPrime 5 (quinticBaseSet p₁ p₂ p₃ : Set ℤ) :=
  (containsPowModAlmostAllPrimes_quinticBaseSet hp₁ hp₂ hp₃ hp₁₂ hp₁₃
    hp₂₃).containsPowerResidueAlmostEveryPrime

/-- For pairwise distinct primes `p₁`, `p₂`, `p₃` and any prime `p` distinct from `5`, `p₁`, `p₂`,
and `p₃`, `quinticBaseSet p₁ p₂ p₃` contains a fifth-power residue modulo `p`. -/
theorem containsPowModPrime_quinticBaseSet_of_ne {p₁ p₂ p₃ p : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₁₂ : p₁ ≠ p₂) (hp₁₃ : p₁ ≠ p₃) (hp₂₃ : p₂ ≠ p₃)
    (hp : p.Prime) (hp5 : p ≠ 5) (hpp₁ : p ≠ p₁) (hpp₂ : p ≠ p₂) (hpp₃ : p ≠ p₃) :
    ContainsPowModPrime 5 (quinticBaseSet p₁ p₂ p₃) p := by
  have hp_set : Finset.univ.image ![p₁, p₂, p₃] =
      powFreePrimeFactors 5 (Finset.univ.image (quinticBaseTuple p₁ p₂ p₃)) := by
    rw [← quinticBaseSet_def, powFreePrimeFactors_quinticBaseSet hp₁ hp₂ hp₃]
    ext r
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, Fin.isValue,
      Fin.exists_fin_zero, or_false, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  have hunram := (forall_unramified_image_iff_isLinearCovering prime_five ⟨2, rfl⟩
    (quinticBaseTuple_ne_zero hp₁ hp₂ hp₃)
    (not_isPower_quinticBaseTuple hp₁ hp₂ hp₃ hp₁₂ hp₁₃ hp₂₃)
    (injective_triple hp₁₂ hp₁₃ hp₂₃) hp_set
    (exactPrimePowDvd_quinticBaseTuple hp₁ hp₂ hp₃ hp₁₂ hp₁₃ hp₂₃)).mpr
    isLinearCovering_quinticExponentMatrix
  rw [quinticBaseSet_def]
  refine hunram p hp hp5 fun hdvd ↦ ?_
  rcases exists_dvd_natAbs_of_dvd_prod hp hdvd with ⟨j, hj⟩
  have hmem : p ∈ (quinticBaseTuple p₁ p₂ p₃ j).natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr
      ⟨hp, hj, Int.natAbs_ne_zero.mpr (quinticBaseTuple_ne_zero hp₁ hp₂ hp₃ j)⟩
  rw [natAbs_quinticBaseTuple_eq_prod,
    mem_primeFactors_prod_prime_pow_iff (prime_triple hp₁ hp₂ hp₃)] at hmem
  rcases hmem with ⟨i, hi, -⟩
  fin_cases i
  · exact hpp₁ hi.symm
  · exact hpp₂ hi.symm
  · exact hpp₃ hi.symm

/-- For pairwise distinct primes `p₁`, `p₂`, `p₃` and any prime `p` not dividing
`5 * p₁ * p₂ * p₃`, `quinticBaseSet p₁ p₂ p₃` contains a fifth-power residue modulo `p`. -/
theorem containsPowModPrime_quinticBaseSet {p₁ p₂ p₃ p : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) (hp₁₂ : p₁ ≠ p₂) (hp₁₃ : p₁ ≠ p₃) (hp₂₃ : p₂ ≠ p₃) (hp : p.Prime)
    (hndvd : ¬ p ∣ 5 * p₁ * p₂ * p₃) :
    ContainsPowModPrime 5 (quinticBaseSet p₁ p₂ p₃) p := by
  refine containsPowModPrime_quinticBaseSet_of_ne hp₁ hp₂ hp₃ hp₁₂ hp₁₃ hp₂₃ hp ?_ ?_ ?_ ?_
  · rintro rfl; exact hndvd ⟨p₁ * p₂ * p₃, by ring⟩
  · rintro rfl; exact hndvd ⟨5 * p₂ * p₃, by ring⟩
  · rintro rfl; exact hndvd ⟨5 * p₁ * p₃, by ring⟩
  · rintro rfl; exact hndvd ⟨5 * p₁ * p₂, by ring⟩

/-! ### Quintic (`q = 5`) scaled sets and the `4095` additional families -/

/-- Elementwise exponentiation `j ↦ (quinticBaseTuple p₁ p₂ p₃ j) ^ (a j).val` of
`quinticBaseTuple p₁ p₂ p₃` by a tuple `a : Fin 6 → ZMod 5`. -/
def quinticScaledTuple (p₁ p₂ p₃ : ℕ) (a : Fin 6 → ZMod 5) : Fin 6 → ℤ :=
  fun j ↦ (quinticBaseTuple p₁ p₂ p₃ j) ^ (a j).val

/-- Explicit function formula for `quinticScaledTuple`. -/
theorem quinticScaledTuple_def (p₁ p₂ p₃ : ℕ) (a : Fin 6 → ZMod 5) :
    quinticScaledTuple p₁ p₂ p₃ a = fun j ↦ (quinticBaseTuple p₁ p₂ p₃ j) ^ (a j).val := by rfl

@[simp, grind =]
theorem quinticScaledTuple_apply (p₁ p₂ p₃ : ℕ) (a : Fin 6 → ZMod 5) (j : Fin 6) :
    quinticScaledTuple p₁ p₂ p₃ a j = (quinticBaseTuple p₁ p₂ p₃ j) ^ (a j).val := by rfl

/-- Explicit entrywise formula for `quinticScaledTuple p₁ p₂ p₃ a`. -/
theorem quinticScaledTuple_eq (p₁ p₂ p₃ : ℕ) (a : Fin 6 → ZMod 5) :
    quinticScaledTuple p₁ p₂ p₃ a =
      ![(p₁ : ℤ) ^ (a 0).val,
        (p₂ : ℤ) ^ (a 1).val * (p₃ : ℤ) ^ (a 1).val,
        (p₁ : ℤ) ^ (a 2).val * (p₂ : ℤ) ^ (a 2).val * (p₃ : ℤ) ^ (a 2).val,
        (p₁ : ℤ) ^ (2 * (a 3).val) * (p₂ : ℤ) ^ (a 3).val * (p₃ : ℤ) ^ (a 3).val,
        (p₁ : ℤ) ^ (3 * (a 4).val) * (p₂ : ℤ) ^ (a 4).val * (p₃ : ℤ) ^ (a 4).val,
        (p₁ : ℤ) ^ (4 * (a 5).val) * (p₂ : ℤ) ^ (a 5).val * (p₃ : ℤ) ^ (a 5).val] := by
  ext j
  fin_cases j <;> simp [mul_pow, ← pow_mul]

/-- The finite set `{b_j ^ (a j).val | j : Fin 6}` obtained from
`quinticScaledTuple p₁ p₂ p₃ a`. -/
def quinticScaledSet (p₁ p₂ p₃ : ℕ) (a : Fin 6 → ZMod 5) : Finset ℤ :=
  Finset.univ.image (quinticScaledTuple p₁ p₂ p₃ a)

/-- Explicit `Finset.image` formula for `quinticScaledSet`. -/
theorem quinticScaledSet_def (p₁ p₂ p₃ : ℕ) (a : Fin 6 → ZMod 5) :
    quinticScaledSet p₁ p₂ p₃ a = Finset.univ.image (quinticScaledTuple p₁ p₂ p₃ a) := by rfl

@[simp, grind =]
theorem mem_quinticScaledSet_iff {p₁ p₂ p₃ : ℕ} {a : Fin 6 → ZMod 5} {b : ℤ} :
    b ∈ quinticScaledSet p₁ p₂ p₃ a ↔ ∃ j : Fin 6, quinticScaledTuple p₁ p₂ p₃ a j = b := by
  simp [quinticScaledSet_def]

/-- At the all-ones exponent tuple `fun _ ↦ 1`, `quinticScaledSet p₁ p₂ p₃` recovers
`quinticBaseSet p₁ p₂ p₃`. -/
theorem quinticScaledSet_const_one (p₁ p₂ p₃ : ℕ) :
    quinticScaledSet p₁ p₂ p₃ (fun _ ↦ 1) = quinticBaseSet p₁ p₂ p₃ := by
  have h1 : (1 : ZMod 5).val = 1 := rfl
  ext b; simp [h1]

/-- The finite collection of `4 ^ 6 - 1 = 4095` additional quintic residue sets obtained by scaling
`quinticBaseTuple p₁ p₂ p₃` by nowhere-zero exponent tuples `a : Fin 6 → ZMod 5` with
`a ≠ fun _ ↦ 1`. -/
def quinticAdditionalSets (p₁ p₂ p₃ : ℕ) : Finset (Finset ℤ) :=
  ((Finset.univ : Finset (Fin 6 → ZMod 5)).filter
    fun a ↦ (∀ j, a j ≠ 0) ∧ a ≠ fun _ ↦ 1).image (quinticScaledSet p₁ p₂ p₃)

/-- Explicit `Finset.image` formula for `quinticAdditionalSets`. -/
theorem quinticAdditionalSets_def (p₁ p₂ p₃ : ℕ) :
    quinticAdditionalSets p₁ p₂ p₃ =
      ((Finset.univ : Finset (Fin 6 → ZMod 5)).filter
        fun a ↦ (∀ j, a j ≠ 0) ∧ a ≠ fun _ ↦ 1).image (quinticScaledSet p₁ p₂ p₃) := by rfl

@[simp, grind =]
theorem mem_quinticAdditionalSets_iff {p₁ p₂ p₃ : ℕ} {B : Finset ℤ} :
    B ∈ quinticAdditionalSets p₁ p₂ p₃ ↔
      ∃ a : Fin 6 → ZMod 5,
        ((∀ j, a j ≠ 0) ∧ a ≠ fun _ ↦ 1) ∧ quinticScaledSet p₁ p₂ p₃ a = B := by
  simp [quinticAdditionalSets_def]

private lemma natAbs_quinticScaledTuple_eq_prod (p₁ p₂ p₃ : ℕ) (a : Fin 6 → ZMod 5) (j : Fin 6) :
    (quinticScaledTuple p₁ p₂ p₃ a j).natAbs =
      ∏ i : Fin 3, (![p₁, p₂, p₃] i) ^ (quinticExponentMatrix i j * (a j).val) := by
  rw [quinticScaledTuple_apply, Int.natAbs_pow, natAbs_quinticBaseTuple_eq_prod, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ ↦ (pow_mul _ _ _).symm

private lemma quinticExponentMatrix_row_one_of_ne_zero {j : Fin 6} (hj : j ≠ 0) :
    quinticExponentMatrix 1 j = 1 := by
  fin_cases j
  · exact absurd rfl hj
  all_goals rfl

private lemma quinticExponentMatrix_row_zero_of_ne_zero {j : Fin 6} (hj : j ≠ 0) :
    quinticExponentMatrix 0 j = j.val - 1 := by
  fin_cases j
  · exact absurd rfl hj
  all_goals rfl

private lemma quintic_index_and_val_eq_of_exp_eq {j j' : Fin 6} {m m' : ℕ}
    (hm : 1 ≤ m) (hm' : 1 ≤ m')
    (h₀ : quinticExponentMatrix 0 j' * m' = quinticExponentMatrix 0 j * m)
    (h₁ : quinticExponentMatrix 1 j' * m' = quinticExponentMatrix 1 j * m) :
    j' = j ∧ m' = m := by
  by_cases hj : j = 0
  · subst hj
    have hj' : j' = 0 := by
      by_contra hj'0
      rw [quinticExponentMatrix_row_one_of_ne_zero hj'0] at h₁
      simp only [Fin.isValue, quinticExponentMatrix_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, zero_mul, one_mul] at h₁
      omega
    subst hj'
    simp only [Fin.isValue, quinticExponentMatrix_apply, Matrix.cons_val_zero, one_mul] at h₀
    exact ⟨rfl, h₀⟩
  · have hj' : j' ≠ 0 := by
      rintro rfl
      rw [quinticExponentMatrix_row_one_of_ne_zero hj] at h₁
      simp only [Fin.isValue, quinticExponentMatrix_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, zero_mul, one_mul] at h₁
      omega
    rw [quinticExponentMatrix_row_one_of_ne_zero hj,
      quinticExponentMatrix_row_one_of_ne_zero hj', one_mul, one_mul] at h₁
    subst h₁
    have hrow₀ : quinticExponentMatrix 0 j' = quinticExponentMatrix 0 j :=
      Nat.mul_right_cancel (by omega : 0 < m') h₀
    rw [quinticExponentMatrix_row_zero_of_ne_zero hj,
      quinticExponentMatrix_row_zero_of_ne_zero hj'] at hrow₀
    have hj_pos : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_zero_iff.mpr hj)
    have hj'_pos : 1 ≤ j'.val := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_zero_iff.mpr hj')
    exact ⟨Fin.ext (by omega), rfl⟩

/-- For pairwise distinct primes `p₁`, `p₂`, `p₃` and a nowhere-zero exponent tuple
`a : Fin 6 → ZMod 5`, `quinticScaledTuple p₁ p₂ p₃ a` is injective. -/
theorem quinticScaledTuple_injective {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) (hp₁₂ : p₁ ≠ p₂) (hp₁₃ : p₁ ≠ p₃) (hp₂₃ : p₂ ≠ p₃)
    {a : Fin 6 → ZMod 5} (ha : ∀ j, a j ≠ 0) :
    Function.Injective (quinticScaledTuple p₁ p₂ p₃ a) := by
  have hp := prime_triple hp₁ hp₂ hp₃
  have hp_inj := injective_triple hp₁₂ hp₁₃ hp₂₃
  intro j₁ j₂ h
  have habs := congrArg Int.natAbs h
  have h₀ : quinticExponentMatrix 0 j₁ * (a j₁).val = quinticExponentMatrix 0 j₂ * (a j₂).val := by
    simpa only [natAbs_quinticScaledTuple_eq_prod,
      factorization_prod_prime_pow_apply hp hp_inj] using
      congrArg (fun n : ℕ ↦ n.factorization (![p₁, p₂, p₃] 0)) habs
  have h₁ : quinticExponentMatrix 1 j₁ * (a j₁).val = quinticExponentMatrix 1 j₂ * (a j₂).val := by
    simpa only [natAbs_quinticScaledTuple_eq_prod,
      factorization_prod_prime_pow_apply hp hp_inj] using
      congrArg (fun n : ℕ ↦ n.factorization (![p₁, p₂, p₃] 1)) habs
  exact (quintic_index_and_val_eq_of_exp_eq (val_pos_of_ne_zero (ha j₂))
    (val_pos_of_ne_zero (ha j₁)) h₀ h₁).1

/-- For pairwise distinct primes `p₁`, `p₂`, `p₃` and a nowhere-zero exponent tuple
`a : Fin 6 → ZMod 5`, `quinticScaledSet p₁ p₂ p₃ a` has cardinality `6`. -/
theorem card_quinticScaledSet {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (hp₁₂ : p₁ ≠ p₂) (hp₁₃ : p₁ ≠ p₃) (hp₂₃ : p₂ ≠ p₃) {a : Fin 6 → ZMod 5}
    (ha : ∀ j, a j ≠ 0) : (quinticScaledSet p₁ p₂ p₃ a).card = 6 := by
  rw [quinticScaledSet_def,
    Finset.card_image_of_injective _
      (quinticScaledTuple_injective hp₁ hp₂ hp₃ hp₁₂ hp₁₃ hp₂₃ ha),
    Finset.card_univ, Fintype.card_fin]

/-- For pairwise distinct primes `p₁`, `p₂`, `p₃`, the map `a ↦ quinticScaledSet p₁ p₂ p₃ a` is
injective on `{a : Fin 6 → ZMod 5 | ∀ j, a j ≠ 0}`. -/
theorem injOn_quinticScaledSet {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (hp₁₂ : p₁ ≠ p₂) (hp₁₃ : p₁ ≠ p₃) (hp₂₃ : p₂ ≠ p₃) :
    Set.InjOn (quinticScaledSet p₁ p₂ p₃) {a : Fin 6 → ZMod 5 | ∀ j, a j ≠ 0} := by
  have hp := prime_triple hp₁ hp₂ hp₃
  have hp_inj := injective_triple hp₁₂ hp₁₃ hp₂₃
  intro a₁ ha₁ a₂ ha₂ hset
  ext j
  rcases mem_quinticScaledSet_iff.mp (hset ▸ mem_quinticScaledSet_iff.mpr ⟨j, rfl⟩) with ⟨j', hj'⟩
  have habs := congrArg Int.natAbs hj'
  have h₀ : quinticExponentMatrix 0 j' * (a₂ j').val = quinticExponentMatrix 0 j * (a₁ j).val := by
    simpa only [natAbs_quinticScaledTuple_eq_prod,
      factorization_prod_prime_pow_apply hp hp_inj] using
      congrArg (fun n : ℕ ↦ n.factorization (![p₁, p₂, p₃] 0)) habs
  have h₁ : quinticExponentMatrix 1 j' * (a₂ j').val = quinticExponentMatrix 1 j * (a₁ j).val := by
    simpa only [natAbs_quinticScaledTuple_eq_prod,
      factorization_prod_prime_pow_apply hp hp_inj] using
      congrArg (fun n : ℕ ↦ n.factorization (![p₁, p₂, p₃] 1)) habs
  rcases quintic_index_and_val_eq_of_exp_eq (val_pos_of_ne_zero (ha₁ j))
    (val_pos_of_ne_zero (ha₂ j')) h₀ h₁ with ⟨rfl, hval⟩
  exact ZMod.val_injective 5 hval.symm

/-- For pairwise distinct primes `p₁`, `p₂`, `p₃`, there are `4 ^ 6 - 1 = 4095` additional quintic
residue sets in `quinticAdditionalSets p₁ p₂ p₃`. -/
theorem card_quinticAdditionalSets {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) (hp₁₂ : p₁ ≠ p₂) (hp₁₃ : p₁ ≠ p₃) (hp₂₃ : p₂ ≠ p₃) :
    (quinticAdditionalSets p₁ p₂ p₃).card = 4095 := by
  rw [quinticAdditionalSets_def, Finset.card_image_of_injOn]
  · rw [card_filter_ne_zero_and_ne_const_one (by decide : 1 < 5) 6]; norm_num
  · refine (injOn_quinticScaledSet hp₁ hp₂ hp₃ hp₁₂ hp₁₃ hp₂₃).mono fun a ha ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact ha.1

/-- For pairwise distinct primes `p₁`, `p₂`, `p₃`, the base set `quinticBaseSet p₁ p₂ p₃` does
not belong to `quinticAdditionalSets p₁ p₂ p₃`. -/
theorem quinticBaseSet_notMem_quinticAdditionalSets {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₁₂ : p₁ ≠ p₂) (hp₁₃ : p₁ ≠ p₃) (hp₂₃ : p₂ ≠ p₃) :
    quinticBaseSet p₁ p₂ p₃ ∉ quinticAdditionalSets p₁ p₂ p₃ := by
  rw [mem_quinticAdditionalSets_iff]
  rintro ⟨a, ⟨ha_nz, ha_ne⟩, hset⟩
  rw [← quinticScaledSet_const_one p₁ p₂ p₃] at hset
  exact ha_ne
    (injOn_quinticScaledSet hp₁ hp₂ hp₃ hp₁₂ hp₁₃ hp₂₃ ha_nz (fun _ ↦ by decide) hset)

/-- For pairwise distinct primes `p₁`, `p₂`, `p₃` and any nowhere-zero tuple `a : Fin 6 → ZMod 5`,
`quinticScaledSet p₁ p₂ p₃ a` contains a fifth-power residue modulo almost every prime. -/
theorem containsPowModAlmostAllPrimes_quinticScaledSet {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₁₂ : p₁ ≠ p₂) (hp₁₃ : p₁ ≠ p₃) (hp₂₃ : p₂ ≠ p₃)
    {a : Fin 6 → ZMod 5} (ha : ∀ j, a j ≠ 0) :
    ContainsPowModAlmostAllPrimes 5 (quinticScaledSet p₁ p₂ p₃ a) := by
  rw [quinticScaledSet_def, quinticScaledTuple_def,
    containsPowModAlmostAllPrimes_image_pow_val_iff prime_five ⟨2, rfl⟩
      (quinticBaseTuple p₁ p₂ p₃) ha,
    ← quinticBaseSet_def]
  exact containsPowModAlmostAllPrimes_quinticBaseSet hp₁ hp₂ hp₃ hp₁₂ hp₁₃ hp₂₃

/-- For pairwise distinct primes `p₁`, `p₂`, `p₃` and any nowhere-zero tuple `a : Fin 6 → ZMod 5`,
`quinticScaledSet p₁ p₂ p₃ a` satisfies `Nat.ContainsPowerResidueAlmostEveryPrime 5`. -/
theorem almostEveryPrime_quinticScaledSet {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) (hp₁₂ : p₁ ≠ p₂) (hp₁₃ : p₁ ≠ p₃) (hp₂₃ : p₂ ≠ p₃)
    {a : Fin 6 → ZMod 5} (ha : ∀ j, a j ≠ 0) :
    Nat.ContainsPowerResidueAlmostEveryPrime 5 (quinticScaledSet p₁ p₂ p₃ a : Set ℤ) :=
  (containsPowModAlmostAllPrimes_quinticScaledSet hp₁ hp₂ hp₃ hp₁₂ hp₁₃ hp₂₃
    ha).containsPowerResidueAlmostEveryPrime

/-- For primes `p₁`, `p₂`, `p₃` and any nowhere-zero tuple `a : Fin 6 → ZMod 5`, the prime divisors
of elements of `quinticScaledSet p₁ p₂ p₃ a` are precisely `{p₁, p₂, p₃}`. -/
theorem biUnion_primeFactors_quinticScaledSet {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) {a : Fin 6 → ZMod 5} (ha : ∀ j, a j ≠ 0) :
    (quinticScaledSet p₁ p₂ p₃ a).biUnion (fun b ↦ b.natAbs.primeFactors) = {p₁, p₂, p₃} := by
  ext r
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨b, hb, hr⟩
    rcases mem_quinticScaledSet_iff.mp hb with ⟨j, rfl⟩
    rw [natAbs_quinticScaledTuple_eq_prod,
      mem_primeFactors_prod_prime_pow_iff (prime_triple hp₁ hp₂ hp₃)] at hr
    rcases hr with ⟨i, rfl, -⟩
    fin_cases i <;> simp
  · intro hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    have hv₀ : (a 0).val ≠ 0 := by have := val_pos_of_ne_zero (ha 0); omega
    have hv₁ : (a 1).val ≠ 0 := by have := val_pos_of_ne_zero (ha 1); omega
    have hb₁_ne : ((p₂ * p₃) ^ (a 1).val : ℕ) ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero hp₂.ne_zero hp₃.ne_zero)
    rcases hr with hr | hr | hr <;> rw [hr]
    · refine ⟨quinticScaledTuple p₁ p₂ p₃ a 0, mem_quinticScaledSet_iff.mpr ⟨0, rfl⟩, ?_⟩
      simpa [Int.natAbs_pow] using
        Nat.mem_primeFactors.mpr ⟨hp₁, dvd_pow_self p₁ hv₀, pow_ne_zero _ hp₁.ne_zero⟩
    · refine ⟨quinticScaledTuple p₁ p₂ p₃ a 1, mem_quinticScaledSet_iff.mpr ⟨1, rfl⟩, ?_⟩
      simp only [Fin.isValue, quinticScaledTuple_apply, quinticBaseTuple_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast,
        Nat.mem_primeFactors]
      exact ⟨hp₂, dvd_trans (dvd_mul_right p₂ p₃) (dvd_pow_self _ hv₁), hb₁_ne⟩
    · refine ⟨quinticScaledTuple p₁ p₂ p₃ a 1, mem_quinticScaledSet_iff.mpr ⟨1, rfl⟩, ?_⟩
      simp only [Fin.isValue, quinticScaledTuple_apply, quinticBaseTuple_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast,
        Nat.mem_primeFactors]
      exact ⟨hp₃, dvd_trans (dvd_mul_left p₃ p₂) (dvd_pow_self _ hv₁), hb₁_ne⟩

/-- For primes `p₁`, `p₂`, `p₃` and any nowhere-zero tuple `a : Fin 6 → ZMod 5`, the primes
dividing the `5`-free parts of elements of `quinticScaledSet p₁ p₂ p₃ a` are precisely
`{p₁, p₂, p₃}`. -/
theorem powFreePrimeFactors_quinticScaledSet {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) {a : Fin 6 → ZMod 5} (ha : ∀ j, a j ≠ 0) :
    powFreePrimeFactors 5 (quinticScaledSet p₁ p₂ p₃ a) = {p₁, p₂, p₃} := by
  rw [quinticScaledSet_def, quinticScaledTuple_def,
    powFreePrimeFactors_image_pow_val prime_five (quinticBaseTuple p₁ p₂ p₃) ha,
    ← quinticBaseSet_def, powFreePrimeFactors_quinticBaseSet hp₁ hp₂ hp₃]

/-- For pairwise distinct primes `p₁`, `p₂`, `p₃` and any nowhere-zero tuple `a : Fin 6 → ZMod 5`,
the associated hyperplane set of `quinticScaledTuple p₁ p₂ p₃ a` over `ZMod 5` coincides with
`associatedHyperplaneSet 5 quinticExponentMatrix`. -/
theorem associatedHyperplaneSet_quinticScaledTuple {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₃ : p₃.Prime) (hp₁₂ : p₁ ≠ p₂) (hp₁₃ : p₁ ≠ p₃) (hp₂₃ : p₂ ≠ p₃)
    {a : Fin 6 → ZMod 5} (ha : ∀ j, a j ≠ 0) :
    associatedHyperplaneSet 5
        (fun i j ↦
          (Nat.powerFreePart 5 (quinticScaledTuple p₁ p₂ p₃ a j).natAbs).factorization
            (![p₁, p₂, p₃] i)) =
      associatedHyperplaneSet 5 quinticExponentMatrix := by
  have hp := prime_triple hp₁ hp₂ hp₃
  refine associatedHyperplaneSet_pow_val_eq prime_five (quinticBaseTuple_ne_zero hp₁ hp₂ hp₃) ha hp
    (exactPrimePowDvd_quinticBaseTuple hp₁ hp₂ hp₃ hp₁₂ hp₁₃ hp₂₃) fun i j ↦ ?_
  have hne : Nat.powerFreePart 5 (quinticBaseTuple p₁ p₂ p₃ j ^ (a j).val).natAbs ≠ 0 :=
    Nat.powerFreePart_ne_zero
      (Int.natAbs_ne_zero.mpr (pow_ne_zero _ (quinticBaseTuple_ne_zero hp₁ hp₂ hp₃ j)))
  rw [Int.exactPrimePowDvd_iff_factorization_eq (hp i) (Int.natCast_ne_zero.mpr hne),
    Int.natAbs_natCast, quinticScaledTuple_apply]

/-- Every set `B' ∈ quinticAdditionalSets p₁ p₂ p₃` (for pairwise distinct primes `p₁`, `p₂`,
`p₃`) contains a fifth-power residue modulo almost every prime. -/
theorem containsPowModAlmostAllPrimes_of_mem_quinticAdditionalSets {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₁₂ : p₁ ≠ p₂) (hp₁₃ : p₁ ≠ p₃) (hp₂₃ : p₂ ≠ p₃)
    {B' : Finset ℤ} (hB' : B' ∈ quinticAdditionalSets p₁ p₂ p₃) :
    ContainsPowModAlmostAllPrimes 5 B' := by
  rcases mem_quinticAdditionalSets_iff.mp hB' with ⟨a, ⟨ha, -⟩, rfl⟩
  exact containsPowModAlmostAllPrimes_quinticScaledSet hp₁ hp₂ hp₃ hp₁₂ hp₁₃ hp₂₃ ha

/-- Every set `B' ∈ quinticAdditionalSets p₁ p₂ p₃` (for pairwise distinct primes `p₁`, `p₂`,
`p₃`) satisfies `Nat.ContainsPowerResidueAlmostEveryPrime 5`. -/
theorem almostEveryPrime_of_mem_quinticAdditionalSets {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₁₂ : p₁ ≠ p₂) (hp₁₃ : p₁ ≠ p₃) (hp₂₃ : p₂ ≠ p₃)
    {B' : Finset ℤ} (hB' : B' ∈ quinticAdditionalSets p₁ p₂ p₃) :
    Nat.ContainsPowerResidueAlmostEveryPrime 5 (B' : Set ℤ) :=
  (containsPowModAlmostAllPrimes_of_mem_quinticAdditionalSets hp₁ hp₂ hp₃ hp₁₂ hp₁₃ hp₂₃
    hB').containsPowerResidueAlmostEveryPrime

/-- For primes `p₁`, `p₂`, `p₃`, the prime divisors of elements of any set
`B' ∈ quinticAdditionalSets p₁ p₂ p₃` are precisely `{p₁, p₂, p₃}`. -/
theorem biUnion_primeFactors_of_mem_quinticAdditionalSets {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) {B' : Finset ℤ}
    (hB' : B' ∈ quinticAdditionalSets p₁ p₂ p₃) :
    B'.biUnion (fun b ↦ b.natAbs.primeFactors) = {p₁, p₂, p₃} := by
  rcases mem_quinticAdditionalSets_iff.mp hB' with ⟨a, ⟨ha, -⟩, rfl⟩
  exact biUnion_primeFactors_quinticScaledSet hp₁ hp₂ hp₃ ha

/-- For primes `p₁`, `p₂`, `p₃`, the primes dividing the `5`-free parts of elements of any set
`B' ∈ quinticAdditionalSets p₁ p₂ p₃` are precisely `{p₁, p₂, p₃}`. -/
theorem powFreePrimeFactors_of_mem_quinticAdditionalSets {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) {B' : Finset ℤ}
    (hB' : B' ∈ quinticAdditionalSets p₁ p₂ p₃) :
    powFreePrimeFactors 5 B' = {p₁, p₂, p₃} := by
  rcases mem_quinticAdditionalSets_iff.mp hB' with ⟨a, ⟨ha, -⟩, rfl⟩
  exact powFreePrimeFactors_quinticScaledSet hp₁ hp₂ hp₃ ha

/-- Every set `B' ∈ quinticAdditionalSets p₁ p₂ p₃` (for pairwise distinct primes `p₁`, `p₂`,
`p₃`) has the same associated hyperplane covering
`associatedHyperplaneSet 5 quinticExponentMatrix` of `Fin 3 → ZMod 5` relative to
`![p₁, p₂, p₃]`. -/
theorem associatedHyperplaneSet_of_mem_quinticAdditionalSets {p₁ p₂ p₃ : ℕ} (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₁₂ : p₁ ≠ p₂) (hp₁₃ : p₁ ≠ p₃) (hp₂₃ : p₂ ≠ p₃)
    {B' : Finset ℤ} (hB' : B' ∈ quinticAdditionalSets p₁ p₂ p₃) :
    associatedHyperplaneSet 5
        (fun i (j : Fin B'.card) ↦
          (Nat.powerFreePart 5 (canonicalElemTuple B' j).natAbs).factorization (![p₁, p₂, p₃] i)) =
      associatedHyperplaneSet 5 quinticExponentMatrix := by
  rcases mem_quinticAdditionalSets_iff.mp hB' with ⟨a, ⟨ha, -⟩, rfl⟩
  rw [associatedHyperplaneSet_canonicalElemTuple_eq (quinticScaledSet_def p₁ p₂ p₃ a)
      ![p₁, p₂, p₃],
    associatedHyperplaneSet_quinticScaledTuple hp₁ hp₂ hp₃ hp₁₂ hp₁₃ hp₂₃ ha]

/-! ### Concrete quintic instantiation on primes different from `5` -/

/-- Concrete instantiation of the quintic (`q = 5`) construction at `(p₁, p₂, p₃) = (2, 3, 7)`:
`quinticBaseSet 2 3 7 = {2, 21, 42, 84, 168, 336}` satisfies all hypotheses of the
hyperplane-covering characterization (including `2, 3, 7 ≠ 5` and `k = 3 ≥ 2`), contains a
fifth-power residue modulo almost every prime (and modulo every prime not dividing `210`), and
yields `4095` additional quintic residue sets in `quinticAdditionalSets 2 3 7`. -/
theorem quintic_example_two_three_seven :
    quinticBaseSet 2 3 7 = ({2, 21, 42, 84, 168, 336} : Finset ℤ) ∧
      (Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 7 ∧ 2 ≠ 3 ∧ 2 ≠ 7 ∧ 3 ≠ 7 ∧
        2 ≠ 5 ∧ 3 ≠ 5 ∧ 7 ≠ 5) ∧
      (∀ b ∈ quinticBaseSet 2 3 7, b ≠ 0 ∧ ¬ Monoid.IsPower 5 b) ∧
      powFreePrimeFactors 5 (quinticBaseSet 2 3 7) = {2, 3, 7} ∧
      2 ≤ (powFreePrimeFactors 5 (quinticBaseSet 2 3 7)).card ∧
      ContainsPowModAlmostAllPrimes 5 (quinticBaseSet 2 3 7) ∧
      Nat.ContainsPowerResidueAlmostEveryPrime 5 (quinticBaseSet 2 3 7 : Set ℤ) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ 210 → ContainsPowModPrime 5 (quinticBaseSet 2 3 7) p) ∧
      (quinticAdditionalSets 2 3 7).card = 4095 := by
  have hp₂ : Nat.Prime 2 := Nat.prime_two
  have hp₃ : Nat.Prime 3 := Nat.prime_three
  have hp₇ : Nat.Prime 7 := by decide
  have h23 : 2 ≠ 3 := by decide
  have h27 : 2 ≠ 7 := by decide
  have h37 : 3 ≠ 7 := by decide
  have hset : quinticBaseSet 2 3 7 = ({2, 21, 42, 84, 168, 336} : Finset ℤ) := by
    rw [quinticBaseSet_eq]; norm_num
  have hpf : powFreePrimeFactors 5 (quinticBaseSet 2 3 7) = {2, 3, 7} :=
    powFreePrimeFactors_quinticBaseSet hp₂ hp₃ hp₇
  have hcov : ContainsPowModAlmostAllPrimes 5 (quinticBaseSet 2 3 7) :=
    containsPowModAlmostAllPrimes_quinticBaseSet hp₂ hp₃ hp₇ h23 h27 h37
  refine ⟨hset, ⟨hp₂, hp₃, hp₇, h23, h27, h37, by decide, by decide, by decide⟩, ?_, hpf, ?_,
    hcov, hcov.containsPowerResidueAlmostEveryPrime, ?_,
    card_quinticAdditionalSets hp₂ hp₃ hp₇ h23 h27 h37⟩
  · intro b hb
    exact ⟨ne_zero_of_mem_quinticBaseSet hp₂ hp₃ hp₇ hb,
      not_isPower_of_mem_quinticBaseSet hp₂ hp₃ hp₇ h23 h27 h37 hb⟩
  · rw [hpf]; decide
  · intro p hp hndvd
    exact containsPowModPrime_quinticBaseSet hp₂ hp₃ hp₇ h23 h27 h37 hp (by simpa using hndvd)

end Papers.arxiv_2305_01856
