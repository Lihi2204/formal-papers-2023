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

public import Papers.arxiv_2305_07115.SubdivisionBasics

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Odd-`n` Relaxed Quaternary Subdivision Scheme

This module formalizes the odd-`n` (`n = 2m + 1`) `(6m + 2)`-point relaxed quaternary
approximating subdivision scheme associated with a `(4m + 2)`-point dual binary approximating
scheme, together with its collapsed mask coefficients, palindrome reversal symmetries, compact
double-sum and linear-combination expansions, exact one-step and iterated equivalence with two
binary steps, affine-invariance transfer, linearity, and shift equivariance.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) over arbitrary commutative semirings `R` and `R`-modules `M`.

## Main declarations

- `quaternaryOddRuleM2`, `quaternaryOddRuleM1`, `quaternaryOddRule0`, `quaternaryOddRuleP1`,
  `quaternaryOddStep`: double-sum rules and refinement operator for `n = 2m + 1`.
- `oddQuaternaryCoeffA`, `oddQuaternaryCoeffB`: collapsed quaternary mask coefficients and
  single-sum/support/symmetry API.
- `thm_odd_1_compact`, `thm_odd_1_linear_combination`: compact double-sum and linear-combination
  characterizations of two `(4m + 2)`-point binary steps.
- `quaternaryOddStep_eq_binaryStep_comp`, `quaternaryOddStep_iterate_eq`,
  `oddQuaternary_mask_sum_one`: exact one-step and `k`-step equivalence with two binary steps and
  affine-invariance transfer.

## Source correspondence

Formalizes Section 2, Theorems 2.4 and 2.5 of Rabia Hameed and Sidra Nosheen, arXiv:2305.07115
(v1):

- Section 2, Theorem 2.4 (`\label{thm-odd-1}`, `(\ref{const75})`): `thm_odd_1_compact`,
  `thm_odd_1_linear_combination`.
- Section 2, Theorem 2.5 (`\label{thm-odd-2}`, `(\ref{const75a})`, `(\ref{const1a})`):
  `quaternaryOddStep`, `quaternaryOddStep_eq_binaryStep_comp`, `quaternaryOddStep_iterate_eq`,
  `oddQuaternary_mask_sum_one`.

## Formalization Notes

None in the statements formalized in this module. (In the expanded intermediate display of
Theorem 2.4's proof, the final two subscripts of `g_{4\varphi-1}` have a typographical sign
`g_{\varphi-3m}, g_{\varphi-3m+1}` in place of `g_{\varphi+3m}, g_{\varphi+3m+1}`; both the
theorem statement and the compact formula `(\ref{const75})` are exact.)
-/

@[expose] public section

namespace Papers.arxiv_2305_07115

/-! ### Private Combinatorial & Sum-Reindexing Helpers -/

section PrivateHelpers

private lemma sum_Icc_invol_odd {M : Type*} [AddCommMonoid M] (a b c : ℤ) (h : a + b = c)
    (f : ℤ → M) :
    ∑ x ∈ Finset.Icc a b, f x = ∑ x ∈ Finset.Icc a b, f (c - x) :=
  Finset.sum_nbij' (fun x ↦ c - x) (fun x ↦ c - x)
    (fun x hx ↦ by simp only [Finset.mem_Icc] at hx ⊢; omega)
    (fun x hx ↦ by simp only [Finset.mem_Icc] at hx ⊢; omega)
    (fun x _ ↦ by omega) (fun x _ ↦ by omega)
    (fun x _ ↦ by congr 1; omega)

private lemma sum_Icc_even_odd_odd {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℤ → M) :
    ∑ μ ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * m + 1), f μ =
      (∑ lam ∈ Finset.Icc (-(m : ℤ)) m, f (2 * lam)) +
      (∑ lam ∈ Finset.Icc (-(m : ℤ)) m, f (2 * lam + 1)) := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.Icc (-(2 * (m : ℤ))) (2 * m + 1))
    (p := fun μ : ℤ ↦ μ % 2 = 0)]
  congr 1
  · symm
    exact Finset.sum_nbij' (fun lam ↦ 2 * lam) (fun μ ↦ μ / 2)
      (fun lam hlam ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hlam ⊢; omega)
      (fun μ hμ ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hμ ⊢; omega)
      (fun lam _ ↦ by omega)
      (fun μ hμ ↦ by simp only [Finset.mem_filter] at hμ; omega)
      (fun _ _ ↦ rfl)
  · symm
    exact Finset.sum_nbij' (fun lam ↦ 2 * lam + 1) (fun μ ↦ (μ - 1) / 2)
      (fun lam hlam ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hlam ⊢; omega)
      (fun μ hμ ↦ by simp only [Finset.mem_filter, Finset.mem_Icc] at hμ ⊢; omega)
      (fun lam _ ↦ by omega)
      (fun μ hμ ↦ by simp only [Finset.mem_filter] at hμ; omega)
      (fun _ _ ↦ rfl)

private lemma double_sum_smul_collapse_odd {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (I J S : Finset ℤ) (c : ℤ → ℤ → R) (idx : ℤ → ℤ → ℤ) (h : ℤ → M)
    (hmem : ∀ i ∈ I, ∀ j ∈ J, idx i j ∈ S) :
    ∑ i ∈ I, ∑ j ∈ J, c i j • h (idx i j) =
      ∑ s ∈ S, (∑ i ∈ I, ∑ j ∈ J, if idx i j = s then c i j else 0) • h s := by
  calc
    ∑ i ∈ I, ∑ j ∈ J, c i j • h (idx i j)
        = ∑ i ∈ I, ∑ j ∈ J, ∑ s ∈ S, (if idx i j = s then c i j else 0) • h s := by
          refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
          have hite : ∀ s : ℤ,
              (if idx i j = s then c i j else 0) • h s =
                if idx i j = s then c i j • h s else 0 := fun s ↦ by
            split_ifs <;> simp
          simp [hite, Finset.sum_ite_eq, hmem i hi j hj]
    _ = ∑ i ∈ I, ∑ s ∈ S, ∑ j ∈ J, (if idx i j = s then c i j else 0) • h s :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ s ∈ S, ∑ i ∈ I, ∑ j ∈ J, (if idx i j = s then c i j else 0) • h s := Finset.sum_comm
    _ = ∑ s ∈ S, (∑ i ∈ I, ∑ j ∈ J, if idx i j = s then c i j else 0) • h s :=
          Finset.sum_congr rfl fun _ _ ↦ by simp_rw [Finset.sum_smul]

private lemma double_sum_add_collapse_odd {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (I J S : Finset ℤ) (c₁ c₂ : ℤ → ℤ → R) (idx₁ idx₂ : ℤ → ℤ → ℤ) (h : ℤ → M)
    (hm₁ : ∀ i ∈ I, ∀ j ∈ J, idx₁ i j ∈ S) (hm₂ : ∀ i ∈ I, ∀ j ∈ J, idx₂ i j ∈ S) :
    (∑ i ∈ I, ∑ j ∈ J, c₁ i j • h (idx₁ i j)) + (∑ i ∈ I, ∑ j ∈ J, c₂ i j • h (idx₂ i j)) =
      ∑ s ∈ S, ((∑ i ∈ I, ∑ j ∈ J, if idx₁ i j = s then c₁ i j else 0) +
                (∑ i ∈ I, ∑ j ∈ J, if idx₂ i j = s then c₂ i j else 0)) • h s := by
  rw [double_sum_smul_collapse_odd I J S c₁ idx₁ h hm₁,
    double_sum_smul_collapse_odd I J S c₂ idx₂ h hm₂, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ (add_smul _ _ _).symm

private lemma double_sum_same_idx_collapse_odd {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (I J S : Finset ℤ) (c₁ c₂ : ℤ → ℤ → R) (idx : ℤ → ℤ → ℤ) (h : ℤ → M)
    (hm : ∀ i ∈ I, ∀ j ∈ J, idx i j ∈ S) :
    (∑ i ∈ I, ∑ j ∈ J, c₁ i j • h (idx i j)) + (∑ i ∈ I, ∑ j ∈ J, c₂ i j • h (idx i j)) =
      ∑ s ∈ S, (∑ i ∈ I, ∑ j ∈ J, if idx i j = s then c₁ i j + c₂ i j else 0) • h s := by
  rw [← Finset.sum_add_distrib]
  have hrow : ∀ i ∈ I, (∑ j ∈ J, c₁ i j • h (idx i j)) + (∑ j ∈ J, c₂ i j • h (idx i j)) =
      ∑ j ∈ J, (c₁ i j + c₂ i j) • h (idx i j) := fun _ _ ↦ by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ (add_smul _ _ _).symm
  rw [Finset.sum_congr rfl hrow]
  exact double_sum_smul_collapse_odd I J S (fun i j ↦ c₁ i j + c₂ i j) idx h hm

end PrivateHelpers

/-! ### Odd-`n` (`n = 2m + 1`) Relaxed Quaternary Subdivision Scheme -/

section OddQuaternary

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Double-sum rule at `4 * φ - 2` of the `(6m + 2)`-point relaxed quaternary scheme induced by
a `(4m + 2)`-point binary mask `β`. -/
def quaternaryOddRuleM2 (m : ℕ) (β : ℤ → R) (g : ℤ → M) (φ : ℤ) : M :=
  (∑ lam ∈ Finset.Icc (-(m : ℤ)) m, ∑ a ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * m + 1),
    (β (2 - 4 * lam) * β (2 * a)) • g (φ + a + lam - 1)) +
  (∑ lam ∈ Finset.Icc (-(m : ℤ)) m, ∑ a ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * m + 1),
    (β (-4 * lam) * β (2 - 2 * a)) • g (φ + a + lam))

/-- Double-sum rule at `4 * φ - 1` of the `(6m + 2)`-point relaxed quaternary scheme induced by
a `(4m + 2)`-point binary mask `β`. -/
def quaternaryOddRuleM1 (m : ℕ) (β : ℤ → R) (g : ℤ → M) (φ : ℤ) : M :=
  (∑ lam ∈ Finset.Icc (-(m : ℤ)) m, ∑ a ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * m + 1),
    (β (4 * lam) * β (2 * a)) • g (φ + a + lam - 1)) +
  (∑ lam ∈ Finset.Icc (-(m : ℤ)) m, ∑ a ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * m + 1),
    (β (2 + 4 * lam) * β (2 - 2 * a)) • g (φ + a + lam))

/-- Double-sum rule at `4 * φ` of the `(6m + 2)`-point relaxed quaternary scheme induced by
a `(4m + 2)`-point binary mask `β`. -/
def quaternaryOddRule0 (m : ℕ) (β : ℤ → R) (g : ℤ → M) (φ : ℤ) : M :=
  (∑ lam ∈ Finset.Icc (-(m : ℤ)) m, ∑ a ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * m + 1),
    (β (2 - 4 * lam) * β (2 - 2 * a)) • g (φ + a + lam)) +
  (∑ lam ∈ Finset.Icc (-(m : ℤ)) m, ∑ a ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * m + 1),
    (β (-4 * lam) * β (2 * a)) • g (φ + a + lam))

/-- Double-sum rule at `4 * φ + 1` of the `(6m + 2)`-point relaxed quaternary scheme induced by
a `(4m + 2)`-point binary mask `β`. -/
def quaternaryOddRuleP1 (m : ℕ) (β : ℤ → R) (g : ℤ → M) (φ : ℤ) : M :=
  (∑ lam ∈ Finset.Icc (-(m : ℤ)) m, ∑ a ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * m + 1),
    (β (4 * lam) * β (2 - 2 * a)) • g (φ + a + lam)) +
  (∑ lam ∈ Finset.Icc (-(m : ℤ)) m, ∑ a ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * m + 1),
    (β (2 + 4 * lam) * β (2 * a)) • g (φ + a + lam))

/-- One refinement step of the `(6m + 2)`-point relaxed quaternary approximating subdivision scheme
associated with a `(4m + 2)`-point binary mask `β`. -/
def quaternaryOddStep (m : ℕ) (β : ℤ → R) (g : ℤ → M) (i : ℤ) : M :=
  if i % 4 = 0 then quaternaryOddRule0 m β g (i / 4)
  else if i % 4 = 1 then quaternaryOddRuleP1 m β g (i / 4)
  else if i % 4 = 2 then quaternaryOddRuleM2 m β g (i / 4 + 1)
  else quaternaryOddRuleM1 m β g (i / 4 + 1)

/-- Evaluation of `quaternaryOddStep` at `4 * φ - 2`. -/
@[simp]
theorem quaternaryOddStep_four_mul_sub_two (m : ℕ) (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    quaternaryOddStep m β g (4 * φ - 2) = quaternaryOddRuleM2 m β g φ := by
  have hmod : (4 * φ - 2) % 4 = 2 := by omega
  have hdiv : (4 * φ - 2) / 4 + 1 = φ := by omega
  simp [quaternaryOddStep, hmod, hdiv]

/-- Evaluation of `quaternaryOddStep` at `4 * φ - 1`. -/
@[simp]
theorem quaternaryOddStep_four_mul_sub_one (m : ℕ) (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    quaternaryOddStep m β g (4 * φ - 1) = quaternaryOddRuleM1 m β g φ := by
  have hmod : (4 * φ - 1) % 4 = 3 := by omega
  have hdiv : (4 * φ - 1) / 4 + 1 = φ := by omega
  simp [quaternaryOddStep, hmod, hdiv]

/-- Evaluation of `quaternaryOddStep` at `4 * φ`. -/
@[simp]
theorem quaternaryOddStep_four_mul_zero (m : ℕ) (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    quaternaryOddStep m β g (4 * φ) = quaternaryOddRule0 m β g φ := by
  have hmod : (4 * φ) % 4 = 0 := by omega
  have hdiv : (4 * φ) / 4 = φ := by omega
  simp [quaternaryOddStep, hmod, hdiv]

/-- Evaluation of `quaternaryOddStep` at `4 * φ + 1`. -/
@[simp]
theorem quaternaryOddStep_four_mul_add_one (m : ℕ) (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    quaternaryOddStep m β g (4 * φ + 1) = quaternaryOddRuleP1 m β g φ := by
  have hmod : (4 * φ + 1) % 4 = 1 := by omega
  have hdiv : (4 * φ + 1) / 4 = φ := by omega
  simp [quaternaryOddStep, hmod, hdiv]

/-- Collapsed mask coefficient of `g (φ + s)` in the `4 * φ - 2` rule of the `(6m + 2)`-point
relaxed quaternary scheme, supported on `s ∈ [-3m - 1, 3m + 1]`. -/
def oddQuaternaryCoeffA (m : ℕ) (β : ℤ → R) (s : ℤ) : R :=
  (∑ lam ∈ Finset.Icc (-(m : ℤ)) m, ∑ a ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * m + 1),
    if a + lam - 1 = s then β (2 - 4 * lam) * β (2 * a) else 0) +
  (∑ lam ∈ Finset.Icc (-(m : ℤ)) m, ∑ a ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * m + 1),
    if a + lam = s then β (-4 * lam) * β (2 - 2 * a) else 0)

/-- Collapsed mask coefficient of `g (φ + s)` in the `4 * φ` rule of the `(6m + 2)`-point
relaxed quaternary scheme, supported on `s ∈ [-3m, 3m + 1]`. -/
def oddQuaternaryCoeffB (m : ℕ) (β : ℤ → R) (s : ℤ) : R :=
  ∑ lam ∈ Finset.Icc (-(m : ℤ)) m, ∑ a ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * m + 1),
    if a + lam = s then β (2 - 4 * lam) * β (2 - 2 * a) + β (-4 * lam) * β (2 * a) else 0

/-- Applied defining equation for `oddQuaternaryCoeffA`. -/
theorem oddQuaternaryCoeffA_def (m : ℕ) (β : ℤ → R) (s : ℤ) :
    oddQuaternaryCoeffA m β s =
      (∑ lam ∈ Finset.Icc (-(m : ℤ)) m, ∑ a ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * m + 1),
        if a + lam - 1 = s then β (2 - 4 * lam) * β (2 * a) else 0) +
      (∑ lam ∈ Finset.Icc (-(m : ℤ)) m, ∑ a ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * m + 1),
        if a + lam = s then β (-4 * lam) * β (2 - 2 * a) else 0) := rfl

/-- Applied defining equation for `oddQuaternaryCoeffB`. -/
theorem oddQuaternaryCoeffB_def (m : ℕ) (β : ℤ → R) (s : ℤ) :
    oddQuaternaryCoeffB m β s =
      ∑ lam ∈ Finset.Icc (-(m : ℤ)) m, ∑ a ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * m + 1),
        if a + lam = s then
          β (2 - 4 * lam) * β (2 - 2 * a) + β (-4 * lam) * β (2 * a)
        else 0 := rfl

/-- Single-sum evaluation formula for `oddQuaternaryCoeffA`, eliminating the inner summations. -/
theorem oddQuaternaryCoeffA_eq_sum (m : ℕ) (β : ℤ → R) (s : ℤ) :
    oddQuaternaryCoeffA m β s =
      (∑ lam ∈ Finset.Icc (-(m : ℤ)) m,
        if -(2 * (m : ℤ)) ≤ s - lam + 1 ∧ s - lam + 1 ≤ 2 * m + 1 then
          β (2 - 4 * lam) * β (2 * (s - lam + 1))
        else 0) +
      (∑ lam ∈ Finset.Icc (-(m : ℤ)) m,
        if -(2 * (m : ℤ)) ≤ s - lam ∧ s - lam ≤ 2 * m + 1 then
          β (-4 * lam) * β (2 - 2 * (s - lam))
        else 0) := by
  unfold oddQuaternaryCoeffA
  congr 1
  · refine Finset.sum_congr rfl fun lam _ ↦ ?_
    have heq : ∀ a : ℤ, (a + lam - 1 = s) ↔ (a = s - lam + 1) := fun _ ↦ by omega
    simp_rw [heq, Finset.sum_ite_eq', Finset.mem_Icc]
  · refine Finset.sum_congr rfl fun lam _ ↦ ?_
    have heq : ∀ a : ℤ, (a + lam = s) ↔ (a = s - lam) := fun _ ↦ by omega
    simp_rw [heq, Finset.sum_ite_eq', Finset.mem_Icc]

/-- Single-sum evaluation formula for `oddQuaternaryCoeffB`, eliminating the inner summation. -/
theorem oddQuaternaryCoeffB_eq_sum (m : ℕ) (β : ℤ → R) (s : ℤ) :
    oddQuaternaryCoeffB m β s =
      ∑ lam ∈ Finset.Icc (-(m : ℤ)) m,
        if -(2 * (m : ℤ)) ≤ s - lam ∧ s - lam ≤ 2 * m + 1 then
          β (2 - 4 * lam) * β (2 - 2 * (s - lam)) + β (-4 * lam) * β (2 * (s - lam))
        else 0 := by
  unfold oddQuaternaryCoeffB
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  have heq : ∀ a : ℤ, (a + lam = s) ↔ (a = s - lam) := fun _ ↦ by omega
  simp_rw [heq, Finset.sum_ite_eq', Finset.mem_Icc]

/-- `oddQuaternaryCoeffA m β s` vanishes outside `[-3m - 1, 3m + 1]`. -/
theorem oddQuaternaryCoeffA_eq_zero_of_not_mem (m : ℕ) (β : ℤ → R) {s : ℤ}
    (hs : s ∉ Finset.Icc (-(3 * (m : ℤ)) - 1) (3 * m + 1)) :
    oddQuaternaryCoeffA m β s = 0 := by
  unfold oddQuaternaryCoeffA
  rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
  · intro lam hlam; refine Finset.sum_eq_zero fun a ha ↦ ?_
    simp only [Finset.mem_Icc] at hlam ha hs; exact ite_eq_right_iff.mpr (fun h ↦ by omega)
  · intro lam hlam; refine Finset.sum_eq_zero fun a ha ↦ ?_
    simp only [Finset.mem_Icc] at hlam ha hs; exact ite_eq_right_iff.mpr (fun h ↦ by omega)

/-- `oddQuaternaryCoeffB m β s` vanishes outside `[-3m, 3m + 1]`. -/
theorem oddQuaternaryCoeffB_eq_zero_of_not_mem (m : ℕ) (β : ℤ → R) {s : ℤ}
    (hs : s ∉ Finset.Icc (-(3 * (m : ℤ))) (3 * m + 1)) :
    oddQuaternaryCoeffB m β s = 0 := by
  unfold oddQuaternaryCoeffB
  refine Finset.sum_eq_zero fun lam hlam ↦ Finset.sum_eq_zero fun a ha ↦ ?_
  simp only [Finset.mem_Icc] at hlam ha hs
  exact ite_eq_right_iff.mpr (fun h ↦ by omega)

private lemma card_Icc_odd_A (m : ℕ) :
    (Finset.Icc (-(3 * (m : ℤ)) - 1) (3 * m + 1)).card = 6 * m + 3 := by
  rw [Int.card_Icc]; omega

private lemma card_Icc_odd_B (m : ℕ) :
    (Finset.Icc (-(3 * (m : ℤ))) (3 * m + 1)).card = 6 * m + 2 := by
  rw [Int.card_Icc]; omega

/-- Reversal symmetry of `oddQuaternaryCoeffA`: evaluating at `-s` matches the `4 * φ - 1` rule
coefficients. -/
theorem oddQuaternaryCoeffA_neg (m : ℕ) (β : ℤ → R) (s : ℤ) :
    oddQuaternaryCoeffA m β (-s) =
      (∑ lam ∈ Finset.Icc (-(m : ℤ)) m, ∑ a ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * m + 1),
        if a + lam - 1 = s then β (4 * lam) * β (2 * a) else 0) +
      (∑ lam ∈ Finset.Icc (-(m : ℤ)) m, ∑ a ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * m + 1),
        if a + lam = s then β (2 + 4 * lam) * β (2 - 2 * a) else 0) := by
  unfold oddQuaternaryCoeffA
  rw [add_comm]
  congr 1
  · rw [sum_Icc_invol_odd (-(m : ℤ)) m 0 (by ring)]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [sum_Icc_invol_odd (-(2 * (m : ℤ))) (2 * m + 1) 1 (by ring)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hc : (1 - a + (0 - lam) = -s) ↔ (a + lam - 1 = s) := by omega
    by_cases h : a + lam - 1 = s
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (hc.mpr h)).elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim),
        show -4 * (0 - lam) = 4 * lam by ring,
        show 2 - 2 * (1 - a) = 2 * a by ring]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ (h (hc.mp hp)).elim),
        ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]
  · rw [sum_Icc_invol_odd (-(m : ℤ)) m 0 (by ring)]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [sum_Icc_invol_odd (-(2 * (m : ℤ))) (2 * m + 1) 1 (by ring)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hc : (1 - a + (0 - lam) - 1 = -s) ↔ (a + lam = s) := by omega
    by_cases h : a + lam = s
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (hc.mpr h)).elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim),
        show 2 - 4 * (0 - lam) = 2 + 4 * lam by ring,
        show 2 * (1 - a) = 2 - 2 * a by ring]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ (h (hc.mp hp)).elim),
        ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]

/-- Reversal symmetry of `oddQuaternaryCoeffB`: evaluating at `1 - s` matches the `4 * φ + 1`
rule coefficients. -/
theorem oddQuaternaryCoeffB_one_sub (m : ℕ) (β : ℤ → R) (s : ℤ) :
    oddQuaternaryCoeffB m β (1 - s) =
      ∑ lam ∈ Finset.Icc (-(m : ℤ)) m, ∑ a ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * m + 1),
        if a + lam = s then β (4 * lam) * β (2 - 2 * a) + β (2 + 4 * lam) * β (2 * a) else 0 := by
  unfold oddQuaternaryCoeffB
  rw [sum_Icc_invol_odd (-(m : ℤ)) m 0 (by ring)]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [sum_Icc_invol_odd (-(2 * (m : ℤ))) (2 * m + 1) 1 (by ring)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hc : (1 - a + (0 - lam) = 1 - s) ↔ (a + lam = s) := by omega
  by_cases h : a + lam = s
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (hc.mpr h)).elim),
      ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim),
      show 2 - 4 * (0 - lam) = 2 + 4 * lam by ring,
      show 2 - 2 * (1 - a) = 2 * a by ring,
      show -4 * (0 - lam) = 4 * lam by ring,
      show 2 * (1 - a) = 2 - 2 * a by ring, add_comm]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ (h (hc.mp hp)).elim),
      ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]

/-- Compact double-sum form of two `(4m + 2)`-point binary steps at `4 * φ - 2`, `4 * φ - 1`,
`4 * φ`, and `4 * φ + 1`. -/
theorem thm_odd_1_compact (m : ℕ) (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    binaryStep (2 * m + 1) β (binaryStep (2 * m + 1) β g) (4 * φ - 2) =
        quaternaryOddRuleM2 m β g φ ∧
    binaryStep (2 * m + 1) β (binaryStep (2 * m + 1) β g) (4 * φ - 1) =
        quaternaryOddRuleM1 m β g φ ∧
    binaryStep (2 * m + 1) β (binaryStep (2 * m + 1) β g) (4 * φ) =
        quaternaryOddRule0 m β g φ ∧
    binaryStep (2 * m + 1) β (binaryStep (2 * m + 1) β g) (4 * φ + 1) =
        quaternaryOddRuleP1 m β g φ := by
  have hcast : (-((2 * m + 1 : ℕ) : ℤ) + 1) = -(2 * (m : ℤ)) := by push_cast; ring
  have hcast2 : ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [binary_two_step_four_mul_sub_two, hcast, hcast2, sum_Icc_even_odd_odd]
    unfold quaternaryOddRuleM2; congr 1
    · refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [show 2 * φ + 2 * lam - 1 = 2 * (φ + lam) - 1 by ring, binaryStep_two_mul_sub_one,
        hcast, hcast2, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [smul_smul]; congr 1
        · congr 1; congr 1; ring
        · congr 1; ring
    · refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [show 2 * φ + (2 * lam + 1) - 1 = 2 * (φ + lam) by ring, binaryStep_two_mul,
        hcast, hcast2, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [smul_smul]; congr 1
        · congr 1; congr 1; ring
        · congr 1; ring
  · rw [binary_two_step_four_mul_sub_one, hcast, hcast2, sum_Icc_even_odd_odd]
    unfold quaternaryOddRuleM1; congr 1
    · refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [show 2 * φ + 2 * lam - 1 = 2 * (φ + lam) - 1 by ring, binaryStep_two_mul_sub_one,
        hcast, hcast2, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [smul_smul]; congr 1
        · congr 1; congr 1; ring
        · congr 1; ring
    · refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [show 2 * φ + (2 * lam + 1) - 1 = 2 * (φ + lam) by ring, binaryStep_two_mul,
        hcast, hcast2, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [smul_smul]; congr 1
        · congr 1; congr 1; ring
        · congr 1; ring
  · rw [binary_two_step_four_mul, hcast, hcast2, sum_Icc_even_odd_odd]
    unfold quaternaryOddRule0; congr 1
    · refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [show 2 * φ + 2 * lam = 2 * (φ + lam) by ring, binaryStep_two_mul,
        hcast, hcast2, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [smul_smul]; congr 1
        · congr 1; congr 1; ring
        · congr 1; ring
    · refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [show 2 * φ + (2 * lam + 1) = 2 * (φ + lam + 1) - 1 by ring, binaryStep_two_mul_sub_one,
        hcast, hcast2, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [smul_smul]; congr 1
        · congr 1; congr 1; ring
        · congr 1; ring
  · rw [binary_two_step_four_mul_add_one, hcast, hcast2, sum_Icc_even_odd_odd]
    unfold quaternaryOddRuleP1; congr 1
    · refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [show 2 * φ + 2 * lam = 2 * (φ + lam) by ring, binaryStep_two_mul,
        hcast, hcast2, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [smul_smul]; congr 1
        · congr 1; congr 1; ring
        · congr 1; ring
    · refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [show 2 * φ + (2 * lam + 1) = 2 * (φ + lam + 1) - 1 by ring, binaryStep_two_mul_sub_one,
        hcast, hcast2, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [smul_smul]; congr 1
        · congr 1; congr 1; ring
        · congr 1; ring

/-- Linear-combination expansion of `quaternaryOddRuleM2` in terms of `oddQuaternaryCoeffA`. -/
theorem quaternaryOddRuleM2_eq_sum (m : ℕ) (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    quaternaryOddRuleM2 m β g φ =
      ∑ s ∈ Finset.Icc (-(3 * (m : ℤ)) - 1) (3 * m + 1),
        oddQuaternaryCoeffA m β s • g (φ + s) := by
  unfold quaternaryOddRuleM2
  have h1 : ∀ lam a : ℤ, φ + a + lam - 1 = φ + (a + lam - 1) := fun _ _ ↦ by ring
  have h2 : ∀ lam a : ℤ, φ + a + lam = φ + (a + lam) := fun _ _ ↦ by ring
  simp_rw [h1, h2]
  exact double_sum_add_collapse_odd _ _ (Finset.Icc (-(3 * (m : ℤ)) - 1) (3 * m + 1))
    (fun lam a ↦ β (2 - 4 * lam) * β (2 * a)) (fun lam a ↦ β (-4 * lam) * β (2 - 2 * a))
    (fun lam a ↦ a + lam - 1) (fun lam a ↦ a + lam) (fun s ↦ g (φ + s))
    (fun _ hlam _ ha ↦ by simp only [Finset.mem_Icc] at hlam ha ⊢; omega)
    (fun _ hlam _ ha ↦ by simp only [Finset.mem_Icc] at hlam ha ⊢; omega)

/-- Linear-combination expansion of `quaternaryOddRuleM1` in terms of reversed
`oddQuaternaryCoeffA`. -/
theorem quaternaryOddRuleM1_eq_sum (m : ℕ) (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    quaternaryOddRuleM1 m β g φ =
      ∑ s ∈ Finset.Icc (-(3 * (m : ℤ)) - 1) (3 * m + 1),
        oddQuaternaryCoeffA m β (-s) • g (φ + s) := by
  unfold quaternaryOddRuleM1
  have h1 : ∀ lam a : ℤ, φ + a + lam - 1 = φ + (a + lam - 1) := fun _ _ ↦ by ring
  have h2 : ∀ lam a : ℤ, φ + a + lam = φ + (a + lam) := fun _ _ ↦ by ring
  simp_rw [h1, h2]
  rw [double_sum_add_collapse_odd _ _ (Finset.Icc (-(3 * (m : ℤ)) - 1) (3 * m + 1))
    (fun lam a ↦ β (4 * lam) * β (2 * a)) (fun lam a ↦ β (2 + 4 * lam) * β (2 - 2 * a))
    (fun lam a ↦ a + lam - 1) (fun lam a ↦ a + lam) (fun s ↦ g (φ + s))
    (fun _ hlam _ ha ↦ by simp only [Finset.mem_Icc] at hlam ha ⊢; omega)
    (fun _ hlam _ ha ↦ by simp only [Finset.mem_Icc] at hlam ha ⊢; omega)]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [oddQuaternaryCoeffA_neg]

/-- Linear-combination expansion of `quaternaryOddRule0` in terms of `oddQuaternaryCoeffB`. -/
theorem quaternaryOddRule0_eq_sum (m : ℕ) (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    quaternaryOddRule0 m β g φ =
      ∑ s ∈ Finset.Icc (-(3 * (m : ℤ))) (3 * m + 1),
        oddQuaternaryCoeffB m β s • g (φ + s) := by
  unfold quaternaryOddRule0
  simp_rw [add_assoc φ]
  exact double_sum_same_idx_collapse_odd _ _ (Finset.Icc (-(3 * (m : ℤ))) (3 * m + 1))
    (fun lam a ↦ β (2 - 4 * lam) * β (2 - 2 * a)) (fun lam a ↦ β (-4 * lam) * β (2 * a))
    (fun lam a ↦ a + lam) (fun s ↦ g (φ + s))
    (fun _ hlam _ ha ↦ by simp only [Finset.mem_Icc] at hlam ha ⊢; omega)

/-- Linear-combination expansion of `quaternaryOddRuleP1` in terms of reversed
`oddQuaternaryCoeffB`. -/
theorem quaternaryOddRuleP1_eq_sum (m : ℕ) (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    quaternaryOddRuleP1 m β g φ =
      ∑ s ∈ Finset.Icc (-(3 * (m : ℤ))) (3 * m + 1),
        oddQuaternaryCoeffB m β (1 - s) • g (φ + s) := by
  unfold quaternaryOddRuleP1
  simp_rw [add_assoc φ]
  rw [double_sum_same_idx_collapse_odd _ _ (Finset.Icc (-(3 * (m : ℤ))) (3 * m + 1))
    (fun lam a ↦ β (4 * lam) * β (2 - 2 * a)) (fun lam a ↦ β (2 + 4 * lam) * β (2 * a))
    (fun lam a ↦ a + lam) (fun s ↦ g (φ + s))
    (fun _ hlam _ ha ↦ by simp only [Finset.mem_Icc] at hlam ha ⊢; omega)]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [oddQuaternaryCoeffB_one_sub]

/-- Explicit `(6m + 3)`-point and `(6m + 2)`-point linear-combination expressions for two steps of
the `(4m + 2)`-point binary subdivision scheme, together with exact palindrome reversal symmetry. -/
theorem thm_odd_1_linear_combination (m : ℕ) (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    binaryStep (2 * m + 1) β (binaryStep (2 * m + 1) β g) (4 * φ - 2) =
        ∑ s ∈ Finset.Icc (-(3 * (m : ℤ)) - 1) (3 * m + 1),
          oddQuaternaryCoeffA m β s • g (φ + s) ∧
    binaryStep (2 * m + 1) β (binaryStep (2 * m + 1) β g) (4 * φ - 1) =
        ∑ s ∈ Finset.Icc (-(3 * (m : ℤ)) - 1) (3 * m + 1),
          oddQuaternaryCoeffA m β (-s) • g (φ + s) ∧
    binaryStep (2 * m + 1) β (binaryStep (2 * m + 1) β g) (4 * φ) =
        ∑ s ∈ Finset.Icc (-(3 * (m : ℤ))) (3 * m + 1),
          oddQuaternaryCoeffB m β s • g (φ + s) ∧
    binaryStep (2 * m + 1) β (binaryStep (2 * m + 1) β g) (4 * φ + 1) =
        ∑ s ∈ Finset.Icc (-(3 * (m : ℤ))) (3 * m + 1),
          oddQuaternaryCoeffB m β (1 - s) • g (φ + s) := by
  obtain ⟨h1, h2, h3, h4⟩ := thm_odd_1_compact m β g φ
  exact ⟨h1.trans (quaternaryOddRuleM2_eq_sum m β g φ),
         h2.trans (quaternaryOddRuleM1_eq_sum m β g φ),
         h3.trans (quaternaryOddRule0_eq_sum m β g φ),
         h4.trans (quaternaryOddRuleP1_eq_sum m β g φ)⟩

/-- Direct linear-combination form of `quaternaryOddStep` at `4 * φ - 2`. -/
theorem quaternaryOddStep_four_mul_sub_two_linear (m : ℕ) (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    quaternaryOddStep m β g (4 * φ - 2) =
      ∑ s ∈ Finset.Icc (-(3 * (m : ℤ)) - 1) (3 * m + 1),
        oddQuaternaryCoeffA m β s • g (φ + s) := by
  rw [quaternaryOddStep_four_mul_sub_two, quaternaryOddRuleM2_eq_sum]

/-- Direct linear-combination form of `quaternaryOddStep` at `4 * φ - 1`. -/
theorem quaternaryOddStep_four_mul_sub_one_linear (m : ℕ) (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    quaternaryOddStep m β g (4 * φ - 1) =
      ∑ s ∈ Finset.Icc (-(3 * (m : ℤ)) - 1) (3 * m + 1),
        oddQuaternaryCoeffA m β (-s) • g (φ + s) := by
  rw [quaternaryOddStep_four_mul_sub_one, quaternaryOddRuleM1_eq_sum]

/-- Direct linear-combination form of `quaternaryOddStep` at `4 * φ`. -/
theorem quaternaryOddStep_four_mul_zero_linear (m : ℕ) (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    quaternaryOddStep m β g (4 * φ) =
      ∑ s ∈ Finset.Icc (-(3 * (m : ℤ))) (3 * m + 1),
        oddQuaternaryCoeffB m β s • g (φ + s) := by
  rw [quaternaryOddStep_four_mul_zero, quaternaryOddRule0_eq_sum]

/-- Direct linear-combination form of `quaternaryOddStep` at `4 * φ + 1`. -/
theorem quaternaryOddStep_four_mul_add_one_linear (m : ℕ) (β : ℤ → R) (g : ℤ → M) (φ : ℤ) :
    quaternaryOddStep m β g (4 * φ + 1) =
      ∑ s ∈ Finset.Icc (-(3 * (m : ℤ))) (3 * m + 1),
        oddQuaternaryCoeffB m β (1 - s) • g (φ + s) := by
  rw [quaternaryOddStep_four_mul_add_one, quaternaryOddRuleP1_eq_sum]

/-- Exact one-step equivalence: one step of the `(6m + 2)`-point relaxed quaternary scheme equals
two steps of the `(4m + 2)`-point binary subdivision scheme. -/
theorem quaternaryOddStep_eq_binaryStep_comp (m : ℕ) (β : ℤ → R) (g : ℤ → M) :
    quaternaryOddStep m β g = binaryStep (2 * m + 1) β (binaryStep (2 * m + 1) β g) := by
  funext i
  have hmod : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · rw [show i = 4 * (i / 4) by omega, quaternaryOddStep_four_mul_zero,
      (thm_odd_1_compact m β g (i / 4)).2.2.1]
  · rw [show i = 4 * (i / 4) + 1 by omega, quaternaryOddStep_four_mul_add_one,
      (thm_odd_1_compact m β g (i / 4)).2.2.2]
  · rw [show i = 4 * (i / 4 + 1) - 2 by omega, quaternaryOddStep_four_mul_sub_two,
      (thm_odd_1_compact m β g (i / 4 + 1)).1]
  · rw [show i = 4 * (i / 4 + 1) - 1 by omega, quaternaryOddStep_four_mul_sub_one,
      (thm_odd_1_compact m β g (i / 4 + 1)).2.1]

/-- Iterated equivalence: `k` steps of the `(6m + 2)`-point relaxed quaternary scheme equal `2k`
steps of the `(4m + 2)`-point binary subdivision scheme. -/
theorem quaternaryOddStep_iterate_eq (m : ℕ) (β : ℤ → R) (k : ℕ) (g : ℤ → M) :
    (quaternaryOddStep m β)^[k] g = (binaryStep (2 * m + 1) β)^[2 * k] g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, quaternaryOddStep_eq_binaryStep_comp,
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- Affine invariance transfer: if the `(4m + 2)`-point binary mask sums to `1`, then both
collapsed quaternary masks `oddQuaternaryCoeffA` and `oddQuaternaryCoeffB` sum to `1`. -/
theorem oddQuaternary_mask_sum_one (m : ℕ) (β : ℤ → R)
    (hβ : ∑ lam ∈ Finset.Icc (-(2 * (m : ℤ))) (2 * m + 1), β (2 * lam) = 1) :
    (∑ s ∈ Finset.Icc (-(3 * (m : ℤ)) - 1) (3 * m + 1), oddQuaternaryCoeffA m β s = 1) ∧
    (∑ s ∈ Finset.Icc (-(3 * (m : ℤ))) (3 * m + 1), oddQuaternaryCoeffB m β s = 1) := by
  have hβ' : ∑ lam ∈ Finset.Icc (-((2 * m + 1 : ℕ) : ℤ) + 1) (2 * m + 1 : ℕ), β (2 * lam) = 1 := by
    have heq : Finset.Icc (-((2 * m + 1 : ℕ) : ℤ) + 1) ((2 * m + 1 : ℕ) : ℤ) =
        Finset.Icc (-(2 * (m : ℤ))) (2 * m + 1) := by
      congr 1; push_cast; ring
    rw [heq]
    exact hβ
  have hconst : ∀ i : ℤ,
      binaryStep (2 * m + 1) β (binaryStep (2 * m + 1) β (fun _ ↦ (1 : R))) i = 1 := fun i ↦ by
    have hstep : binaryStep (2 * m + 1) β (fun _ ↦ (1 : R)) = fun _ ↦ (1 : R) :=
      funext fun j ↦ binaryStep_const (2 * m + 1) β hβ' (1 : R) j
    rw [hstep, binaryStep_const (2 * m + 1) β hβ' (1 : R) i]
  obtain ⟨hA, _, hB, _⟩ := thm_odd_1_linear_combination m β (fun _ ↦ (1 : R)) 0
  exact ⟨by simpa using ((hconst (4 * 0 - 2)).symm.trans hA).symm,
         by simpa using ((hconst (4 * 0)).symm.trans hB).symm⟩

/-- Evaluating `quaternaryOddStep` on the zero sequence yields zero. -/
@[simp]
theorem quaternaryOddStep_zero (m : ℕ) (β : ℤ → R) :
    quaternaryOddStep m β (0 : ℤ → M) = 0 := by
  rw [quaternaryOddStep_eq_binaryStep_comp, binaryStep_zero, binaryStep_zero]

/-- Additivity of `quaternaryOddStep` in the control polygon. -/
theorem quaternaryOddStep_add (m : ℕ) (β : ℤ → R) (g₁ g₂ : ℤ → M) :
    quaternaryOddStep m β (g₁ + g₂) =
      quaternaryOddStep m β g₁ + quaternaryOddStep m β g₂ := by
  simp only [quaternaryOddStep_eq_binaryStep_comp, binaryStep_add]

/-- Scalar homogeneity of `quaternaryOddStep` in the control polygon. -/
theorem quaternaryOddStep_smul (m : ℕ) (β : ℤ → R) (c : R) (g : ℤ → M) :
    quaternaryOddStep m β (c • g) = c • quaternaryOddStep m β g := by
  simp only [quaternaryOddStep_eq_binaryStep_comp, binaryStep_smul]

/-- Shift equivariance of `quaternaryOddStep`: shifting inputs by `t` shifts outputs by `4 * t`. -/
theorem quaternaryOddStep_shift (m : ℕ) (β : ℤ → R) (g : ℤ → M) (t i : ℤ) :
    quaternaryOddStep m β (fun j ↦ g (j + t)) i = quaternaryOddStep m β g (i + 4 * t) := by
  rw [quaternaryOddStep_eq_binaryStep_comp, quaternaryOddStep_eq_binaryStep_comp]
  have hinner : binaryStep (2 * m + 1) β (fun j ↦ g (j + t)) =
      fun j ↦ binaryStep (2 * m + 1) β g (j + 2 * t) :=
    funext fun j ↦ binaryStep_shift (2 * m + 1) β g t j
  rw [hinner, binaryStep_shift]; congr 1; ring

end OddQuaternary

end Papers.arxiv_2305_07115
