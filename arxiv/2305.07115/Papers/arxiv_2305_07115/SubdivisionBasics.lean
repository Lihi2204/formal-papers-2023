module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rabia Hameed, Sidra Nosheen, "Relationship
   between the 2n-points binary and (3n-1)-points quaternary approximating subdivision schemes",
   arXiv:2305.07115 (v1), https://arxiv.org/abs/2305.07115. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# General `r`-ary and Dual `2n`-Point Binary Subdivision Schemes

This module formalizes the general univariate `r`-ary subdivision operator, its Laurent polynomial
symbol and affine-invariance condition, the dual `2n`-point binary approximating subdivision
operator, and the two-step four-rule reduction of the binary scheme.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) over arbitrary commutative semirings `R` and `R`-modules `M`.

## Main declarations

- `raryRule`, `raryStep`, `raryLaurent`, `IsAffineInvariantMask`: general univariate `r`-ary
  subdivision operator, Laurent polynomial symbol, and affine-invariance condition.
- `binaryStep`, `binaryStep_two_mul_sub_one`, `binaryStep_two_mul`, `binaryStep_two_mul_add_one`,
  `sum_beta_symm`, `binaryStep_zero`, `binaryStep_add`, `binaryStep_smul`, `binaryStep_const`,
  `binaryStep_shift`: dual `2n`-point binary approximating subdivision operator and its linearity,
  shift equivariance, and affine invariance.
- `binary_two_step_four_mul_sub_two`, `binary_two_step_four_mul_sub_one`,
  `binary_two_step_four_mul`, `binary_two_step_four_mul_add_one`, `binary_two_step_four_rules`:
  two-step four-rule expansion of `binaryStep`.

## Source correspondence

Formalizes Section 1 and Section 2 (through Lemma 2.1) of Rabia Hameed and Sidra Nosheen,
arXiv:2305.07115 (v1):

- Section 1 (`(\ref{GSS})`, convergence condition): `raryRule`, `raryStep`, `raryLaurent`,
  `IsAffineInvariantMask`.
- Section 2 (`(\ref{const1})`): `binaryStep`.
- Section 2, Lemma 2.1 (`\label{lem1}`, `(\ref{const6})`): `binary_two_step_four_rules`.

## Formalization Notes

None in the statements formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2305_07115

/-! ### Private Combinatorial Helpers -/

section PrivateHelpers

private lemma sum_Icc_invol {M : Type*} [AddCommMonoid M] (a b c : ℤ) (h : a + b = c)
    (f : ℤ → M) :
    ∑ x ∈ Finset.Icc a b, f x = ∑ x ∈ Finset.Icc a b, f (c - x) :=
  Finset.sum_nbij' (fun x ↦ c - x) (fun x ↦ c - x)
    (fun x hx ↦ by simp only [Finset.mem_Icc] at hx ⊢; omega)
    (fun x hx ↦ by simp only [Finset.mem_Icc] at hx ⊢; omega)
    (fun x _ ↦ by omega) (fun x _ ↦ by omega)
    (fun x _ ↦ by congr 1; omega)

end PrivateHelpers

/-! ### 1. General Univariate `r`-ary Subdivision Scheme -/

section GeneralRary

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The `η`-th congruence rule of a univariate `r`-ary subdivision scheme with finitely supported
refinement mask `β : ℤ →₀ R`, evaluated at control-point index `φ`. When `0 < r`, this equals
`∑_{j ∈ ℤ} β (r * j + η) • g (φ + j)`. -/
def raryRule (r : ℕ) (β : ℤ →₀ R) (g : ℤ → M) (φ η : ℤ) : M :=
  ∑ k ∈ β.support.filter (fun k ↦ k ≡ η [ZMOD (r : ℤ)]),
    β k • g (φ + (k - η) / (r : ℤ))

/-- Applied defining equation for `raryRule`. -/
theorem raryRule_def (r : ℕ) (β : ℤ →₀ R) (g : ℤ → M) (φ η : ℤ) :
    raryRule r β g φ η =
      ∑ k ∈ β.support.filter (fun k ↦ k ≡ η [ZMOD (r : ℤ)]),
        β k • g (φ + (k - η) / (r : ℤ)) := rfl

/-- Evaluating `raryRule` on the zero control polygon yields zero. -/
@[simp]
theorem raryRule_zero (r : ℕ) (β : ℤ →₀ R) (φ η : ℤ) :
    raryRule r β (0 : ℤ → M) φ η = 0 := by
  simp [raryRule]

/-- Additivity of `raryRule` in the control polygon. -/
theorem raryRule_add (r : ℕ) (β : ℤ →₀ R) (g₁ g₂ : ℤ → M) (φ η : ℤ) :
    raryRule r β (g₁ + g₂) φ η = raryRule r β g₁ φ η + raryRule r β g₂ φ η := by
  simp [raryRule, smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `raryRule` in the control polygon. -/
theorem raryRule_smul (r : ℕ) (β : ℤ →₀ R) (c : R) (g : ℤ → M) (φ η : ℤ) :
    raryRule r β (c • g) φ η = c • raryRule r β g φ η := by
  simp only [raryRule, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- For `0 < r`, `raryRule r β g φ η` equals the finite sum `∑ j ∈ S, β (r * j + η) • g (φ + j)`
over any finset `S` containing all indices `j` with `r * j + η ∈ β.support`. -/
theorem raryRule_eq_sum_of_subset {r : ℕ} (hr : 0 < r) (β : ℤ →₀ R) (g : ℤ → M) (φ η : ℤ)
    (S : Finset ℤ) (hS : ∀ j : ℤ, (r : ℤ) * j + η ∈ β.support → j ∈ S) :
    raryRule r β g φ η = ∑ j ∈ S, β ((r : ℤ) * j + η) • g (φ + j) := by
  have hr0 : (r : ℤ) ≠ 0 := by omega
  rw [← Finset.sum_filter_of_ne (p := fun j ↦ (r : ℤ) * j + η ∈ β.support)]
  · symm
    refine Finset.sum_nbij' (fun j ↦ (r : ℤ) * j + η) (fun k ↦ (k - η) / (r : ℤ))
      ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter] at hj ⊢
      refine ⟨hj.2, ?_⟩
      change ((r : ℤ) * j + η) % (r : ℤ) = η % (r : ℤ)
      rw [Int.mul_add_emod_self_left]
    · intro k hk
      simp only [Finset.mem_filter] at hk ⊢
      have hk_eq : (r : ℤ) * ((k - η) / (r : ℤ)) + η = k := by
        rw [Int.mul_ediv_cancel' (Int.ModEq.dvd hk.2.symm)]; ring
      exact ⟨hS _ (hk_eq.symm ▸ hk.1), hk_eq.symm ▸ hk.1⟩
    · intro j _
      rw [add_sub_cancel_right, Int.mul_ediv_cancel_left j hr0]
    · intro k hk
      simp only [Finset.mem_filter] at hk
      rw [Int.mul_ediv_cancel' (Int.ModEq.dvd hk.2.symm)]; ring
    · intro j _
      rw [add_sub_cancel_right, Int.mul_ediv_cancel_left j hr0]
  · intro j _ hne
    by_contra hnot
    rw [Finsupp.mem_support_iff, not_not] at hnot
    simp [hnot] at hne

/-- For `0 < r`, `raryRule r β g φ η` equals the infinite finitely-supported sum
`∑ᶠ j : ℤ, β (r * j + η) • g (φ + j)`. -/
theorem raryRule_eq_finsum {r : ℕ} (hr : 0 < r) (β : ℤ →₀ R) (g : ℤ → M) (φ η : ℤ) :
    raryRule r β g φ η = ∑ᶠ j : ℤ, β ((r : ℤ) * j + η) • g (φ + j) := by
  have hr0 : (r : ℤ) ≠ 0 := by omega
  let S : Finset ℤ := β.support.image (fun k ↦ (k - η) / (r : ℤ))
  have hS : ∀ j : ℤ, (r : ℤ) * j + η ∈ β.support → j ∈ S := fun j hj ↦
    Finset.mem_image.mpr ⟨(r : ℤ) * j + η, hj, by
      rw [add_sub_cancel_right, Int.mul_ediv_cancel_left j hr0]⟩
  rw [raryRule_eq_sum_of_subset hr β g φ η S hS]
  symm
  refine finsum_eq_sum_of_support_subset _ fun j hj ↦ Finset.mem_coe.mpr (hS j ?_)
  simp only [Function.mem_support, ne_eq] at hj
  rw [Finsupp.mem_support_iff]
  intro h0
  simp [h0] at hj

/-- One refinement step of a general univariate `r`-ary subdivision scheme with mask `β`,
evaluating `raryRule` at the Euclidean quotient `i / r` and remainder `i % r`. -/
def raryStep (r : ℕ) (β : ℤ →₀ R) (g : ℤ → M) (i : ℤ) : M :=
  raryRule r β g (i / (r : ℤ)) (i % (r : ℤ))

/-- Applied defining equation for `raryStep`. -/
theorem raryStep_def (r : ℕ) (β : ℤ →₀ R) (g : ℤ → M) (i : ℤ) :
    raryStep r β g i = raryRule r β g (i / (r : ℤ)) (i % (r : ℤ)) := rfl

/-- Evaluation of `raryStep` at `r * φ + η` for a canonical remainder `0 ≤ η < r`. -/
theorem raryStep_mul_add {r : ℕ} (hr : 0 < r) (β : ℤ →₀ R) (g : ℤ → M)
    (φ η : ℤ) (hη0 : 0 ≤ η) (hηr : η < r) :
    raryStep r β g ((r : ℤ) * φ + η) = raryRule r β g φ η := by
  have hr0 : (r : ℤ) ≠ 0 := by omega
  have hdiv : ((r : ℤ) * φ + η) / (r : ℤ) = φ := by
    rw [Int.mul_add_ediv_left _ _ hr0, Int.ediv_eq_zero_of_lt hη0 hηr, add_zero]
  have hmod : ((r : ℤ) * φ + η) % (r : ℤ) = η := by
    rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hη0 hηr]
  rw [raryStep_def, hdiv, hmod]

/-- Evaluating `raryStep` on the zero control polygon yields zero. -/
@[simp]
theorem raryStep_zero (r : ℕ) (β : ℤ →₀ R) :
    raryStep r β (0 : ℤ → M) = 0 := by
  funext i; simp [raryStep]

/-- Additivity of `raryStep` in the control polygon. -/
theorem raryStep_add (r : ℕ) (β : ℤ →₀ R) (g₁ g₂ : ℤ → M) :
    raryStep r β (g₁ + g₂) = raryStep r β g₁ + raryStep r β g₂ := by
  funext i; simp [raryStep, raryRule_add]

/-- Scalar homogeneity of `raryStep` in the control polygon. -/
theorem raryStep_smul (r : ℕ) (β : ℤ →₀ R) (c : R) (g : ℤ → M) :
    raryStep r β (c • g) = c • raryStep r β g := by
  funext i; simp [raryStep, raryRule_smul]

/-- The Laurent polynomial associated to a finitely supported refinement mask `β : ℤ →₀ R`. -/
noncomputable def raryLaurent (β : ℤ →₀ R) : LaurentPolynomial R :=
  ∑ k ∈ β.support, LaurentPolynomial.C (β k) * LaurentPolynomial.T k

/-- The `d`-th coefficient of `raryLaurent β` is `β d`. -/
@[simp]
theorem coeff_raryLaurent (β : ℤ →₀ R) (d : ℤ) :
    (raryLaurent β).coeff d = β d := by
  unfold raryLaurent
  rw [AddMonoidAlgebra.coeff_sum]
  have hsum : ∀ (S : Finset ℤ) (F : ℤ → ℤ →₀ R), (∑ i ∈ S, F i) d = ∑ i ∈ S, F i d := by
    intro S F
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finsupp.add_apply, Finset.sum_cons, ih]
  rw [hsum]
  have hterm : ∀ k : ℤ,
      (LaurentPolynomial.C (β k) * LaurentPolynomial.T k).coeff d =
        if k = d then β k else 0 := fun k ↦ by
    rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

/-- Necessary affine-invariance condition for a convergent `r`-ary subdivision mask: in every
congruence class modulo `r`, the mask coefficients sum to `1`. -/
def IsAffineInvariantMask (r : ℕ) (β : ℤ →₀ R) : Prop :=
  ∀ η : ℤ, ∑ k ∈ β.support.filter (fun k ↦ k ≡ η [ZMOD (r : ℤ)]), β k = 1

/-- Unfolding characterization of `IsAffineInvariantMask`. -/
theorem isAffineInvariantMask_iff (r : ℕ) (β : ℤ →₀ R) :
    IsAffineInvariantMask r β ↔
      ∀ η : ℤ, ∑ k ∈ β.support.filter (fun k ↦ k ≡ η [ZMOD (r : ℤ)]), β k = 1 :=
  Iff.rfl

/-- An affine-invariant `r`-ary mask fixes every constant sequence under `raryRule`. -/
theorem IsAffineInvariantMask.raryRule_const {r : ℕ} {β : ℤ →₀ R}
    (hβ : IsAffineInvariantMask r β) (c : M) (φ η : ℤ) :
    raryRule r β (fun _ ↦ c) φ η = c := by
  rw [raryRule_def, ← Finset.sum_smul, hβ η, one_smul]

/-- An affine-invariant `r`-ary mask fixes every constant sequence under `raryStep`. -/
theorem IsAffineInvariantMask.raryStep_const {r : ℕ} {β : ℤ →₀ R}
    (hβ : IsAffineInvariantMask r β) (c : M) (i : ℤ) :
    raryStep r β (fun _ ↦ c) i = c :=
  hβ.raryRule_const c (i / (r : ℤ)) (i % (r : ℤ))

/-- Equivalent sum-to-one characterization over any finset covering the `η`-th congruence slice. -/
theorem IsAffineInvariantMask.sum_eq_of_subset {r : ℕ} (hr : 0 < r) {β : ℤ →₀ R}
    (hβ : IsAffineInvariantMask r β) (η : ℤ) (S : Finset ℤ)
    (hS : ∀ j : ℤ, (r : ℤ) * j + η ∈ β.support → j ∈ S) :
    ∑ j ∈ S, β ((r : ℤ) * j + η) = 1 := by
  have h1 := raryRule_eq_sum_of_subset (M := R) hr β (fun _ ↦ (1 : R)) 0 η S hS
  have h2 := hβ.raryRule_const (M := R) (1 : R) 0 η
  simpa using h1.symm.trans h2

end GeneralRary

/-! ### 2. Dual `2n`-Point Binary Subdivision Scheme -/

section BinaryScheme

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- One refinement step of the dual `2n`-point binary approximating subdivision scheme with mask
`β : ℤ → R`. Even indices use reversed weights `β (2 - 2 * lam)` and odd indices use
`β (2 * lam)`. -/
def binaryStep (n : ℕ) (β : ℤ → R) (g : ℤ → M) (i : ℤ) : M :=
  if i % 2 = 0 then
    ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, β (2 - 2 * lam) • g (i / 2 + lam)
  else
    ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, β (2 * lam) • g ((i + 1) / 2 + lam - 1)

/-- Odd-index subdivision rule of `binaryStep` at `2 * φ - 1`. -/
@[simp]
theorem binaryStep_two_mul_sub_one (n : ℕ) (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    binaryStep n β g (2 * φ - 1) =
      ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, β (2 * lam) • g (φ + lam - 1) := by
  have hmod : (2 * φ - 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * φ - 1 + 1) / 2 = φ := by omega
  unfold binaryStep
  rw [ite_eq_right_iff.mpr (fun h ↦ (hmod h).elim), hdiv]

/-- Even-index subdivision rule of `binaryStep` at `2 * φ`. -/
@[simp]
theorem binaryStep_two_mul (n : ℕ) (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    binaryStep n β g (2 * φ) =
      ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, β (2 - 2 * lam) • g (φ + lam) := by
  have hmod : (2 * φ) % 2 = 0 := by omega
  have hdiv : (2 * φ) / 2 = φ := by omega
  unfold binaryStep
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hmod).elim), hdiv]

/-- Odd-index subdivision rule of `binaryStep` at `2 * φ + 1`. -/
@[simp]
theorem binaryStep_two_mul_add_one (n : ℕ) (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    binaryStep n β g (2 * φ + 1) =
      ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, β (2 * lam) • g (φ + lam) := by
  rw [show 2 * φ + 1 = 2 * (φ + 1) - 1 by ring, binaryStep_two_mul_sub_one]
  exact Finset.sum_congr rfl fun _ _ ↦ by congr 2; ring

/-- Symmetry of the reversed mask sum under the involution `lam ↦ 1 - lam` on `[-n + 1, n]`. -/
theorem sum_beta_symm (n : ℕ) (β : ℤ → R) :
    ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, β (2 - 2 * lam) =
      ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, β (2 * lam) := by
  rw [sum_Icc_invol (-(n : ℤ) + 1) n 1 (by ring)]
  exact Finset.sum_congr rfl fun _ _ ↦ by congr 1; ring

/-- Evaluating `binaryStep` on the zero sequence yields zero. -/
@[simp]
theorem binaryStep_zero (n : ℕ) (β : ℤ → R) :
    binaryStep n β (0 : ℤ → M) = 0 := by
  funext i; unfold binaryStep; split_ifs <;> simp

/-- Additivity of `binaryStep` in the control polygon. -/
theorem binaryStep_add (n : ℕ) (β : ℤ → R) (g₁ g₂ : ℤ → M) :
    binaryStep n β (g₁ + g₂) = binaryStep n β g₁ + binaryStep n β g₂ := by
  funext i
  simp only [Pi.add_apply, binaryStep]
  split_ifs <;> simp [smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `binaryStep` in the control polygon. -/
theorem binaryStep_smul (n : ℕ) (β : ℤ → R) (c : R) (g : ℤ → M) :
    binaryStep n β (c • g) = c • binaryStep n β g := by
  funext i
  simp only [Pi.smul_apply, binaryStep]
  split_ifs <;>
    · rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- A binary mask summing to `1` fixes every constant sequence under `binaryStep`. -/
theorem binaryStep_const (n : ℕ) (β : ℤ → R)
    (hβ : ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, β (2 * lam) = 1) (c : M) (i : ℤ) :
    binaryStep n β (fun _ ↦ c) i = c := by
  unfold binaryStep
  split_ifs
  · rw [← Finset.sum_smul, sum_beta_symm, hβ, one_smul]
  · rw [← Finset.sum_smul, hβ, one_smul]

/-- Shift equivariance of `binaryStep`: shifting inputs by `t` shifts outputs by `2 * t`. -/
theorem binaryStep_shift (n : ℕ) (β : ℤ → R) (g : ℤ → M) (t i : ℤ) :
    binaryStep n β (fun j ↦ g (j + t)) i = binaryStep n β g (i + 2 * t) := by
  unfold binaryStep
  rw [show (i + 2 * t) % 2 = i % 2 by omega]
  split_ifs
  · refine Finset.sum_congr rfl fun lam _ ↦ ?_
    dsimp only
    have harg : i / 2 + lam + t = (i + 2 * t) / 2 + lam := by
      have hdiv : (i + 2 * t) / 2 = i / 2 + t := Int.add_mul_ediv_left i t (by decide)
      omega
    rw [harg]
  · refine Finset.sum_congr rfl fun lam _ ↦ ?_
    dsimp only
    have harg : (i + 1) / 2 + lam - 1 + t = (i + 2 * t + 1) / 2 + lam - 1 := by
      have hdiv : (i + 2 * t + 1) / 2 = (i + 1) / 2 + t := by
        rw [show i + 2 * t + 1 = (i + 1) + 2 * t by ring]
        exact Int.add_mul_ediv_left (i + 1) t (by decide)
      omega
    rw [harg]

end BinaryScheme

/-! ### 3. Two-Step Four-Rule Reduction of the Binary Scheme -/

section TwoStepFourRules

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Two-step binary evaluation at `4 * φ - 2`. -/
theorem binary_two_step_four_mul_sub_two (n : ℕ) (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    binaryStep n β (binaryStep n β g) (4 * φ - 2) =
      ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n,
        β (2 - 2 * lam) • binaryStep n β g (2 * φ + lam - 1) := by
  rw [show 4 * φ - 2 = 2 * (2 * φ - 1) by ring, binaryStep_two_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by congr 2; ring

/-- Two-step binary evaluation at `4 * φ - 1`. -/
theorem binary_two_step_four_mul_sub_one (n : ℕ) (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    binaryStep n β (binaryStep n β g) (4 * φ - 1) =
      ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, β (2 * lam) • binaryStep n β g (2 * φ + lam - 1) := by
  rw [show 4 * φ - 1 = 2 * (2 * φ) - 1 by ring, binaryStep_two_mul_sub_one]

/-- Two-step binary evaluation at `4 * φ`. -/
theorem binary_two_step_four_mul (n : ℕ) (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    binaryStep n β (binaryStep n β g) (4 * φ) =
      ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, β (2 - 2 * lam) • binaryStep n β g (2 * φ + lam) := by
  rw [show 4 * φ = 2 * (2 * φ) by ring, binaryStep_two_mul]

/-- Two-step binary evaluation at `4 * φ + 1`. -/
theorem binary_two_step_four_mul_add_one (n : ℕ) (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    binaryStep n β (binaryStep n β g) (4 * φ + 1) =
      ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, β (2 * lam) • binaryStep n β g (2 * φ + lam) := by
  rw [show 4 * φ + 1 = 2 * (2 * φ + 1) - 1 by ring, binaryStep_two_mul_sub_one]
  exact Finset.sum_congr rfl fun _ _ ↦ by congr 2; ring

/-- Combined four-rule reduction of two steps of the `2n`-point binary subdivision scheme at
indices `4 * φ - 2`, `4 * φ - 1`, `4 * φ`, and `4 * φ + 1`. -/
theorem binary_two_step_four_rules (n : ℕ) (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    binaryStep n β (binaryStep n β g) (4 * φ - 2) =
        ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n,
          β (2 - 2 * lam) • binaryStep n β g (2 * φ + lam - 1) ∧
    binaryStep n β (binaryStep n β g) (4 * φ - 1) =
        ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n,
          β (2 * lam) • binaryStep n β g (2 * φ + lam - 1) ∧
    binaryStep n β (binaryStep n β g) (4 * φ) =
        ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n,
          β (2 - 2 * lam) • binaryStep n β g (2 * φ + lam) ∧
    binaryStep n β (binaryStep n β g) (4 * φ + 1) =
        ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n,
          β (2 * lam) • binaryStep n β g (2 * φ + lam) :=
  ⟨binary_two_step_four_mul_sub_two n β g φ,
   binary_two_step_four_mul_sub_one n β g φ,
   binary_two_step_four_mul n β g φ,
   binary_two_step_four_mul_add_one n β g φ⟩

end TwoStepFourRules

end Papers.arxiv_2305_07115
