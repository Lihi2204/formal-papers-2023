module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caelan Atamanchuk, Luc Devroye, Massimo
   Vicenzo, "An Algorithm to Recover Shredded Random Matrices", arXiv:2310.16715,
   https://arxiv.org/abs/2310.16715, DOI: https://doi.org/10.1137/23m1615784. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2310_16715.DuplicateRowsCols
public import Papers.arxiv_2310_16715.PermutationOrbits

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# First-Moment Stabilizer Count, Lemma `\label{final}`, and Intermediate Threshold

First-moment analysis of the non-identity stabilizer count `N` (`nontrivialStabilizerCount`),
its exponential upper bound (`firstMomentPermBound`), Lemma `\label{final}`, and unique
reconstructibility in the intermediate density regime `(2 + ε) log n / n ≤ p n ≤ 17 log^2 n /
(n (log log n)^2)`, following Section 5 (lines 641–668) and Section 6 (lines 782–811) of
Atamanchuk, Devroye, and Vicenzo (*"An Algorithm to Recover Shredded Random Matrices"*,
`arXiv:2310.16715`).

## Main declarations

* `Papers.arxiv_2310_16715.nontrivialStabilizerCount`,
  `Papers.arxiv_2310_16715.expected_nontrivialStabilizerCount_eq_sum`,
  `Papers.arxiv_2310_16715.expected_nontrivialStabilizerCount_eq_mul_integral`,
  `Papers.arxiv_2310_16715.expected_nontrivialStabilizerCount_le_firstMomentPermBound`,
  `Papers.arxiv_2310_16715.tendsto_expected_nontrivialStabilizerCount`: the non-identity
  stabilizer count `N`, its exact uniform-permutation integral representation
  `(n! - 1)^2 E[P(M_{σ,τ} = M)]`, its domination by `firstMomentPermBound`, and its convergence
  to `0` in the intermediate regime.
* `Papers.arxiv_2310_16715.firstMomentPermBound`,
  `Papers.arxiv_2310_16715.firstMomentPermBound_eq_mul_integral`,
  `Papers.arxiv_2310_16715.factorial_sq_mul_integral_le_four_mul_firstMomentPermBound`,
  `Papers.arxiv_2310_16715.firstMomentPermBound_le_rpow_neg`,
  `Papers.arxiv_2310_16715.tendsto_firstMomentPermBound`,
  `Papers.arxiv_2310_16715.tendsto_factorial_sq_mul_integral_permBound`: Lemma `\label{final}`
  and its non-asymptotic power-decay bound.
* `Papers.arxiv_2310_16715.measureReal_not_reconstructible_le_expected_add_duplicate`,
  `Papers.arxiv_2310_16715.measureReal_not_reconstructible_le`,
  `Papers.arxiv_2310_16715.tendsto_not_isUniquelyReconstructible_of_le_upper`,
  `Papers.arxiv_2310_16715.tendsto_isUniquelyReconstructible_of_le_upper`: Markov/union bound
  separating nontrivial permutation pairs from duplicate rows/columns and high-probability
  unique reconstructibility up to `17 log^2 n / (n (log log n)^2)`.

## Source correspondence

* `main.tex` (`arXiv:2310.16715`):
  * Proof of Theorem `\label{thresh}` (Section 5, lines 641–668):
    `nontrivialStabilizerCount`, `expected_nontrivialStabilizerCount_eq_mul_integral`,
    `expected_nontrivialStabilizerCount_le_firstMomentPermBound`,
    `tendsto_expected_nontrivialStabilizerCount`,
    `measureReal_not_reconstructible_le_expected_add_duplicate`,
    `measureReal_not_reconstructible_le`, `tendsto_not_isUniquelyReconstructible_of_le_upper`,
    `tendsto_isUniquelyReconstructible_of_le_upper`.
  * Lemma `\label{final}` (Section 6, lines 782–811): `firstMomentPermBound`,
    `firstMomentPermBound_eq_mul_integral`,
    `factorial_sq_mul_integral_le_four_mul_firstMomentPermBound`,
    `firstMomentPermBound_le_rpow_neg`, `tendsto_firstMomentPermBound`,
    `tendsto_factorial_sq_mul_integral_permBound`.

## Formalization Notes

* Section 5 (Theorem `\label{thresh}` proof, line 662) writes `\prob(M \text{ is reconstructible})`
  as a typographical slip for `\prob(M \text{ is not reconstructible})` (cf. line 667).
  `measureReal_not_reconstructible_le_expected_add_duplicate` and
  `measureReal_not_reconstructible_le` formalize the intended upper bound on
  `P(¬ IsUniquelyReconstructible M)`.
-/

public section

namespace Papers.arxiv_2310_16715

open MeasureTheory ProbabilityTheory
open scoped Nat

/-! ### Non-identity stabilizer count `N` and first-moment permutation bound -/

section StabilizerCount

/-- The number `N` of pairs of non-identity permutations `(σ, τ) ∈ (S_n \ {1})^2` stabilizing
`M`, i.e., satisfying `permuteRowsCols M σ τ = M`. -/
def nontrivialStabilizerCount {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin 2)) : ℕ :=
  ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
    ∑ τ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
      if permuteRowsCols M σ τ = M then 1 else 0

/-- Definitional unfolding of `nontrivialStabilizerCount`. -/
lemma nontrivialStabilizerCount_def {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin 2)) :
    nontrivialStabilizerCount M =
      ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
        ∑ τ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
          if permuteRowsCols M σ τ = M then 1 else 0 := by
  rfl

/-- Exact finite-sum formula for the expected number of non-identity stabilizing permutation pairs
`E[nontrivialStabilizerCount M]` under `bernoulliMatrixMeasure n p`. -/
theorem expected_nontrivialStabilizerCount_eq_sum (n : ℕ) (p : unitInterval) :
    ∫ M, (nontrivialStabilizerCount M : ℝ) ∂(bernoulliMatrixMeasure n p) =
      ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
        ∑ τ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
          (bernoulliMatrixMeasure n p).real
            {M : Matrix (Fin n) (Fin n) (Fin 2) | permuteRowsCols M σ τ = M} := by
  rw [integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul, nontrivialStabilizerCount_def, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [bernoulliMatrixMeasure_real_eq_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  simp only [Set.mem_ofPred_eq]
  split_ifs <;> simp

private lemma uniformOn_ne_one_real_singleton {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (σ : Equiv.Perm (Fin n)) :
    (uniformOn ({1}ᶜ : Set (Equiv.Perm (Fin n)))).real {σ} =
      if σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)) then 1 / ((n ! : ℝ) - 1) else 0 := by
  let s : Finset (Equiv.Perm (Fin n)) := Finset.univ.erase 1
  have hs : (s : Set (Equiv.Perm (Fin n))) = {1}ᶜ := by
    ext x
    simp [s]
  have hscard : (s.card : ℝ) = (n ! : ℝ) - 1 := by
    have hnat : s.card = (n !) - 1 := by
      simp [s, Finset.card_erase_of_mem, Fintype.card_perm, Fintype.card_fin]
    rw [hnat, Nat.cast_sub (Nat.factorial_pos n), Nat.cast_one]
  rw [← hs, ← Finset.coe_singleton, measureReal_def, uniformOn_apply_finset, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, hscard]
  by_cases hmem : σ ∈ s
  · simp [s, hmem]
  · simp [s, hmem, Finset.inter_singleton_of_notMem hmem]

private lemma sum_erase_one_eq_mul_integral {n : ℕ} (hn : 2 ≤ n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (f : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ) :
    (∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
        ∑ τ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)), f (σ, τ)) =
      ((n ! : ℝ) - 1) ^ 2 *
        ∫ x : Equiv.Perm (Fin n) × Equiv.Perm (Fin n), f x
          ∂((uniformOn ({1}ᶜ : Set (Equiv.Perm (Fin n)))).prod
            (uniformOn ({1}ᶜ : Set (Equiv.Perm (Fin n))))) := by
  let μ := uniformOn ({1}ᶜ : Set (Equiv.Perm (Fin n)))
  have hden : ((n ! : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n ! : ℝ) := by
      exact_mod_cast (by simpa [Nat.factorial_two] using Nat.factorial_le hn : 2 ≤ n !)
    linarith
  have hsing : ∀ x : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      (μ.prod μ).real {x} = μ.real {x.1} * μ.real {x.2} := fun ⟨σ, τ⟩ ↦ by
    rw [measureReal_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  change _ = ((n ! : ℝ) - 1) ^ 2 * ∫ x, f x ∂(μ.prod μ)
  rw [integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul, hsing, show ∀ σ, μ.real {σ} =
      if σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)) then 1 / ((n ! : ℝ) - 1) else 0 from
    uniformOn_ne_one_real_singleton]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  have hsum : ∀ σ : Equiv.Perm (Fin n),
      ((n ! : ℝ) - 1) ^ 2 * ∑ τ : Equiv.Perm (Fin n),
        ((if σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)) then 1 / ((n ! : ℝ) - 1) else 0) *
          (if τ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)) then 1 / ((n ! : ℝ) - 1) else 0)) *
          f (σ, τ) =
      if σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)) then
        ∑ τ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)), f (σ, τ)
      else 0 := fun σ ↦ by
    by_cases hσ : σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n))
    · simp only [hσ, ↓reduceIte, Finset.mul_sum]
      rw [← Finset.sum_filter_of_ne (p := fun τ ↦ τ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)))]
      · simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
        refine Finset.sum_congr rfl fun τ hτ ↦ ?_
        simp only [hτ, ↓reduceIte]
        field_simp [hden]
      · intro τ _ hne
        by_contra hτ
        exact hne (by simp [hτ])
    · simp [hσ]
  simp_rw [hsum]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Exact uniform-permutation representation `E[N] = (n! - 1)^2 E[P(M_{σ,τ} = M)]` for `n ≥ 2`
where `σ, τ` are independent uniform over `S_n \ {1}`. -/
theorem expected_nontrivialStabilizerCount_eq_mul_integral {n : ℕ} (hn : 2 ≤ n)
    (p : unitInterval)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    ∫ M, (nontrivialStabilizerCount M : ℝ) ∂(bernoulliMatrixMeasure n p) =
      ((n ! : ℝ) - 1) ^ 2 *
        ∫ x : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          (bernoulliMatrixMeasure n p).real
            {M : Matrix (Fin n) (Fin n) (Fin 2) | permuteRowsCols M x.1 x.2 = M}
          ∂((uniformOn ({1}ᶜ : Set (Equiv.Perm (Fin n)))).prod
            (uniformOn ({1}ᶜ : Set (Equiv.Perm (Fin n))))) := by
  rw [expected_nontrivialStabilizerCount_eq_sum]
  exact sum_erase_one_eq_mul_integral hn fun x ↦
    (bernoulliMatrixMeasure n p).real
      {M : Matrix (Fin n) (Fin n) (Fin 2) | permuteRowsCols M x.1 x.2 = M}

/-- The first-moment permutation bound obtained by summing the exponential stabilizer upper bound
over all pairs of non-identity permutations `(σ, τ) ∈ (S_n \ {1})^2`. -/
noncomputable def firstMomentPermBound (n : ℕ) (p : ℝ) : ℝ :=
  ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
    ∑ τ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
      Real.exp (-p * (n : ℝ) ^ 2 +
        p * ((Equiv.Perm.fixedPointCount σ : ℝ) * (Equiv.Perm.fixedPointCount τ : ℝ)) +
        4 * ((n : ℝ) ^ 2 -
          (Equiv.Perm.fixedPointCount σ : ℝ) * (Equiv.Perm.fixedPointCount τ : ℝ)) * p ^ 2)

/-- Definitional unfolding of `firstMomentPermBound`. -/
theorem firstMomentPermBound_def (n : ℕ) (p : ℝ) :
    firstMomentPermBound n p =
      ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
        ∑ τ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
          Real.exp (-p * (n : ℝ) ^ 2 +
            p * ((Equiv.Perm.fixedPointCount σ : ℝ) * (Equiv.Perm.fixedPointCount τ : ℝ)) +
            4 * ((n : ℝ) ^ 2 -
              (Equiv.Perm.fixedPointCount σ : ℝ) * (Equiv.Perm.fixedPointCount τ : ℝ)) * p ^ 2) :=
  by rfl

/-- Nonnegativity of `firstMomentPermBound`. -/
lemma firstMomentPermBound_nonneg (n : ℕ) (p : ℝ) : 0 ≤ firstMomentPermBound n p := by
  rw [firstMomentPermBound_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le

/-- Upper bound `E[nontrivialStabilizerCount M] ≤ firstMomentPermBound n p` for all `p ≤ 1 / 2`. -/
theorem expected_nontrivialStabilizerCount_le_firstMomentPermBound (n : ℕ) (p : unitInterval)
    (hp : (p : ℝ) ≤ 1 / 2) :
    ∫ M, (nontrivialStabilizerCount M : ℝ) ∂(bernoulliMatrixMeasure n p) ≤
      firstMomentPermBound n (p : ℝ) := by
  rw [expected_nontrivialStabilizerCount_eq_sum, firstMomentPermBound_def]
  exact Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun τ _ ↦
    prob_permuteRowsCols_le_exp n p hp σ τ

/-- Exact relation between `firstMomentPermBound n p` and the expectation over independent
uniform permutations `σ, τ ∈ S_n \ {1}`. -/
theorem firstMomentPermBound_eq_mul_integral {n : ℕ} (hn : 2 ≤ n) (p : ℝ)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    firstMomentPermBound n p =
      ((n ! : ℝ) - 1) ^ 2 *
        ∫ x : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          Real.exp (-p * (n : ℝ) ^ 2 +
            p * ((Equiv.Perm.fixedPointCount x.1 : ℝ) * (Equiv.Perm.fixedPointCount x.2 : ℝ)) +
            4 * ((n : ℝ) ^ 2 -
              (Equiv.Perm.fixedPointCount x.1 : ℝ) * (Equiv.Perm.fixedPointCount x.2 : ℝ)) *
              p ^ 2)
          ∂((uniformOn ({1}ᶜ : Set (Equiv.Perm (Fin n)))).prod
            (uniformOn ({1}ᶜ : Set (Equiv.Perm (Fin n))))) := by
  rw [firstMomentPermBound_def]
  exact sum_erase_one_eq_mul_integral hn fun x ↦
    Real.exp (-p * (n : ℝ) ^ 2 +
      p * ((Equiv.Perm.fixedPointCount x.1 : ℝ) * (Equiv.Perm.fixedPointCount x.2 : ℝ)) +
      4 * ((n : ℝ) ^ 2 -
        (Equiv.Perm.fixedPointCount x.1 : ℝ) * (Equiv.Perm.fixedPointCount x.2 : ℝ)) * p ^ 2)

/-- The Lemma `\label{final}` expectation `(n!)^2 E[...]` is bounded above by
`4 * firstMomentPermBound n p` for `n ≥ 2`. -/
theorem factorial_sq_mul_integral_le_four_mul_firstMomentPermBound {n : ℕ} (hn : 2 ≤ n) (p : ℝ)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    (n ! : ℝ) ^ 2 *
        ∫ x : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          Real.exp (-p * (n : ℝ) ^ 2 +
            p * ((Equiv.Perm.fixedPointCount x.1 : ℝ) * (Equiv.Perm.fixedPointCount x.2 : ℝ)) +
            4 * ((n : ℝ) ^ 2 -
              (Equiv.Perm.fixedPointCount x.1 : ℝ) * (Equiv.Perm.fixedPointCount x.2 : ℝ)) *
              p ^ 2)
          ∂((uniformOn ({1}ᶜ : Set (Equiv.Perm (Fin n)))).prod
            (uniformOn ({1}ᶜ : Set (Equiv.Perm (Fin n))))) ≤
      4 * firstMomentPermBound n p := by
  rw [firstMomentPermBound_eq_mul_integral hn p, ← mul_assoc]
  have h2 : (2 : ℝ) ≤ (n ! : ℝ) := by
    exact_mod_cast (by simpa [Nat.factorial_two] using Nat.factorial_le hn : 2 ≤ n !)
  exact mul_le_mul_of_nonneg_right (by nlinarith) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)

end StabilizerCount

/-! ### Lemma `\label{final}` and first-moment threshold convergence -/

section FirstMomentAsymptotics

private lemma factorial_div_factorial_sub_le_pow {n k : ℕ} (hk : k ≤ n) :
    (n ! : ℝ) / ((n - k)! : ℝ) ≤ (n : ℝ) ^ k := by
  have hnat : n ! ≤ n ^ k * (n - k)! := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      have hfac : (n - k)! = (n - k) * (n - (k + 1))! := by
        conv_lhs => rw [hsub, Nat.factorial_succ]
        rw [← hsub]
      calc
        n ! ≤ n ^ k * (n - k)! := ih (Nat.le_of_succ_le hk)
        _ = n ^ k * ((n - k) * (n - (k + 1))!) := by rw [hfac]
        _ ≤ n ^ k * (n * (n - (k + 1))!) := by gcongr; exact Nat.sub_le n k
        _ = n ^ (k + 1) * (n - (k + 1))! := by rw [pow_succ]; ring
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))]
  exact_mod_cast hnat

private lemma bilinear_exponent_ge {n : ℕ} {q η k l : ℝ} (hn3 : 3 ≤ n) (hη : 0 < η)
    (hnη : (2 + η) / η ≤ (n : ℝ)) (hq : (2 + η) * Real.log (n : ℝ) / (n : ℝ) ≤ q)
    (hk1 : 1 ≤ k) (hkn : k ≤ (n : ℝ)) (hl1 : 1 ≤ l) (hln : l ≤ (n : ℝ)) :
    (2 + η) * Real.log (n : ℝ) ≤
      q * ((n : ℝ) * (k + l) - k * l) - (k + l) * Real.log (n : ℝ) := by
  have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hnq : (2 + η) * Real.log (n : ℝ) ≤ q * (n : ℝ) := (div_le_iff₀ hn_pos).mp hq
  have hηn : 2 + η ≤ η * (n : ℝ) := by linarith [(div_le_iff₀ hη).mp hnη]
  have hqnsq : (2 + η) * (n : ℝ) * Real.log (n : ℝ) ≤ q * (n : ℝ) ^ 2 := by nlinarith
  let g : ℝ → ℝ → ℝ := fun u v ↦ q * ((n : ℝ) * (u + v) - u * v) - (u + v) * Real.log (n : ℝ)
  have h11 : (2 + η) * Real.log (n : ℝ) ≤ g 1 1 := by
    have h1 : (2 + η) * (2 * (n : ℝ) - 1) * Real.log (n : ℝ) ≤
        q * (2 * (n : ℝ) - 1) * (n : ℝ) := by nlinarith
    have h2 : (4 + η) * (n : ℝ) * Real.log (n : ℝ) ≤ q * (2 * (n : ℝ) - 1) * (n : ℝ) :=
      (mul_le_mul_of_nonneg_right (show (4 + η) * (n : ℝ) ≤ (2 + η) * (2 * (n : ℝ) - 1) by
        nlinarith) hlog_pos.le).trans h1
    change (2 + η) * Real.log (n : ℝ) ≤
      q * ((n : ℝ) * (1 + 1) - 1 * 1) - (1 + 1) * Real.log (n : ℝ)
    nlinarith
  have h1n : (2 + η) * Real.log (n : ℝ) ≤ g 1 (n : ℝ) := by
    have hcomb : ((2 + η) + (1 + (n : ℝ))) * Real.log (n : ℝ) ≤ q * (n : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_right (show (2 + η) + (1 + (n : ℝ)) ≤ (2 + η) * (n : ℝ) by
        nlinarith) hlog_pos.le).trans hqnsq
    change (2 + η) * Real.log (n : ℝ) ≤
      q * ((n : ℝ) * (1 + (n : ℝ)) - 1 * (n : ℝ)) - (1 + (n : ℝ)) * Real.log (n : ℝ)
    nlinarith
  have hn1' : (2 + η) * Real.log (n : ℝ) ≤ g (n : ℝ) 1 := by
    simpa only [show g (n : ℝ) 1 = g 1 (n : ℝ) by simp only [g]; ring] using h1n
  have hnn : (2 + η) * Real.log (n : ℝ) ≤ g (n : ℝ) (n : ℝ) := by
    have hcomb : ((2 + η) + ((n : ℝ) + (n : ℝ))) * Real.log (n : ℝ) ≤ q * (n : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_right (show (2 + η) + ((n : ℝ) + (n : ℝ)) ≤ (2 + η) * (n : ℝ) by
        nlinarith) hlog_pos.le).trans hqnsq
    change (2 + η) * Real.log (n : ℝ) ≤
      q * ((n : ℝ) * ((n : ℝ) + (n : ℝ)) - (n : ℝ) * (n : ℝ)) -
        ((n : ℝ) + (n : ℝ)) * Real.log (n : ℝ)
    nlinarith
  let s : ℝ := (k - 1) / ((n : ℝ) - 1)
  let t : ℝ := (l - 1) / ((n : ℝ) - 1)
  have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hnm1.le
  have hs1 : s ≤ 1 := (div_le_one hnm1).mpr (by linarith)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hnm1.le
  have ht1 : t ≤ 1 := (div_le_one hnm1).mpr (by linarith)
  have hident : g k l =
      (1 - s) * (1 - t) * g 1 1 + (1 - s) * t * g 1 (n : ℝ) +
        s * (1 - t) * g (n : ℝ) 1 + s * t * g (n : ℝ) (n : ℝ) := by
    simp only [g, s, t]
    field_simp [hnm1.ne']
    ring
  change (2 + η) * Real.log (n : ℝ) ≤ g k l
  rw [hident]
  have hw1 : 0 ≤ (1 - s) * (1 - t) := by nlinarith
  have hw2 : 0 ≤ (1 - s) * t := by nlinarith
  have hw3 : 0 ≤ s * (1 - t) := by nlinarith
  have hw4 : 0 ≤ s * t := by nlinarith
  nlinarith

private lemma fixedPointCount_lt_of_ne_one {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    σ.fixedPointCount < n := by
  have hle : σ.fixedPointCount ≤ n := by
    simpa [Fintype.card_fin] using Equiv.Perm.fixedPointCount_le_card σ
  have hne : σ.fixedPointCount ≠ n := fun heq ↦
    hσ ((Equiv.Perm.fixedPointCount_eq_card_iff (σ := σ)).mp
      (by simpa [Fintype.card_fin] using heq))
  omega

/-- Non-asymptotic upper bound on `firstMomentPermBound n p`: whenever `n ≥ max(3, (2 + η) / η)`
and `p * (1 - 4 * p) ≥ (2 + η) * log n / n`, we have `firstMomentPermBound n p ≤ n ^ (-η)`. -/
theorem firstMomentPermBound_le_rpow_neg {n : ℕ} {p η : ℝ} (hn3 : 3 ≤ n) (hη : 0 < η)
    (hnη : (2 + η) / η ≤ (n : ℝ))
    (hq : (2 + η) * Real.log (n : ℝ) / (n : ℝ) ≤ p * (1 - 4 * p)) :
    firstMomentPermBound n p ≤ (n : ℝ) ^ (-η) := by
  let q : ℝ := p * (1 - 4 * p)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let S := Finset.univ.erase (1 : Equiv.Perm (Fin n))
  let c (x : ℕ) : ℕ :=
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ.fixedPointCount = x).card
  let w (xy : ℕ × ℕ) : ℝ := Real.exp (-q * ((n : ℝ) ^ 2 - (xy.1 : ℝ) * (xy.2 : ℝ)))
  have hmaps : ∀ π ∈ S ×ˢ S,
      (π.1.fixedPointCount, π.2.fixedPointCount) ∈ Finset.range n ×ˢ Finset.range n :=
    fun π hπ ↦ by
      rcases Finset.mem_product.mp hπ with ⟨h1, h2⟩
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (fixedPointCount_lt_of_ne_one (Finset.ne_of_mem_erase h1)),
         Finset.mem_range.mpr (fixedPointCount_lt_of_ne_one (Finset.ne_of_mem_erase h2))⟩
  have hgroup : firstMomentPermBound n p ≤
      ∑ xy ∈ Finset.range n ×ˢ Finset.range n, (c xy.1 : ℝ) * (c xy.2 : ℝ) * w xy := by
    rw [firstMomentPermBound_def, ← Finset.sum_product']
    have heq : ∑ π ∈ S ×ˢ S,
        Real.exp (-p * (n : ℝ) ^ 2 +
          p * ((π.1.fixedPointCount : ℝ) * (π.2.fixedPointCount : ℝ)) +
          4 * ((n : ℝ) ^ 2 - (π.1.fixedPointCount : ℝ) * (π.2.fixedPointCount : ℝ)) * p ^ 2) =
        ∑ π ∈ S ×ˢ S, w (π.1.fixedPointCount, π.2.fixedPointCount) :=
      Finset.sum_congr rfl fun _ _ ↦ by
        simp only [w, q]
        congr 1
        ring
    rw [heq, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun xy _ ↦ ?_
    have hfib : ((S ×ˢ S).filter fun π ↦ (π.1.fixedPointCount, π.2.fixedPointCount) = xy) ⊆
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ.fixedPointCount = xy.1) ×ˢ
          (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦ τ.fixedPointCount = xy.2) :=
      fun _ hπ ↦ Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst (Finset.mem_filter.mp hπ).2⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.snd (Finset.mem_filter.mp hπ).2⟩⟩
    calc
      ∑ π ∈ (S ×ˢ S).filter (fun π ↦ (π.1.fixedPointCount, π.2.fixedPointCount) = xy),
          w (π.1.fixedPointCount, π.2.fixedPointCount)
        = (((S ×ˢ S).filter fun π ↦
            (π.1.fixedPointCount, π.2.fixedPointCount) = xy).card : ℝ) * w xy := by
          rw [Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2],
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ (c xy.1 : ℝ) * (c xy.2 : ℝ) * w xy := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have hcard := Finset.card_le_card hfib
          rw [Finset.card_product] at hcard
          exact_mod_cast hcard
  have hterm : ∀ xy ∈ Finset.range n ×ˢ Finset.range n,
      (c xy.1 : ℝ) * (c xy.2 : ℝ) * w xy ≤ Real.exp (-(2 + η) * Real.log (n : ℝ)) := by
    intro ⟨x, y⟩ hxy
    have hxn : x < n := Finset.mem_range.mp (Finset.mem_product.mp hxy).1
    have hyn : y < n := Finset.mem_range.mp (Finset.mem_product.mp hxy).2
    let k : ℕ := n - x
    let l : ℕ := n - y
    have hcx : (c x : ℝ) ≤ (n : ℝ) ^ k :=
      (card_perm_fixedPointCount_le_div_factorial n x).trans (by
        rw [← Nat.sub_sub_self hxn.le]
        exact factorial_div_factorial_sub_le_pow (Nat.sub_le n x))
    have hcy : (c y : ℝ) ≤ (n : ℝ) ^ l :=
      (card_perm_fixedPointCount_le_div_factorial n y).trans (by
        rw [← Nat.sub_sub_self hyn.le]
        exact factorial_div_factorial_sub_le_pow (Nat.sub_le n y))
    have hpow :
        (n : ℝ) ^ k * (n : ℝ) ^ l = Real.exp (((k : ℝ) + (l : ℝ)) * Real.log (n : ℝ)) := by
      rw [← pow_add, ← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, Nat.cast_add, mul_comm]
    have hquad : (n : ℝ) ^ 2 - (x : ℝ) * (y : ℝ) =
        (n : ℝ) * ((k : ℝ) + (l : ℝ)) - (k : ℝ) * (l : ℝ) := by
      rw [show (k : ℝ) = (n : ℝ) - (x : ℝ) from Nat.cast_sub hxn.le,
        show (l : ℝ) = (n : ℝ) - (y : ℝ) from Nat.cast_sub hyn.le]
      ring
    have hbi := bilinear_exponent_ge (k := (k : ℝ)) (l := (l : ℝ)) hn3 hη hnη hq
      (by exact_mod_cast (by omega : 1 ≤ k)) (by exact_mod_cast Nat.sub_le n x)
      (by exact_mod_cast (by omega : 1 ≤ l)) (by exact_mod_cast Nat.sub_le n y)
    calc
      (c x : ℝ) * (c y : ℝ) * w (x, y)
        ≤ ((n : ℝ) ^ k * (n : ℝ) ^ l) * w (x, y) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hcx hcy (Nat.cast_nonneg _) (by positivity)) (Real.exp_pos _).le
      _ = Real.exp (((k : ℝ) + (l : ℝ)) * Real.log (n : ℝ) -
            q * ((n : ℝ) * ((k : ℝ) + (l : ℝ)) - (k : ℝ) * (l : ℝ))) := by
          rw [hpow, show w (x, y) = Real.exp (-q * ((n : ℝ) ^ 2 - (x : ℝ) * (y : ℝ))) from rfl,
            ← Real.exp_add, hquad]
          congr 1
          ring
      _ ≤ Real.exp (-(2 + η) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  calc
    firstMomentPermBound n p
      ≤ ∑ xy ∈ Finset.range n ×ˢ Finset.range n, (c xy.1 : ℝ) * (c xy.2 : ℝ) * w xy := hgroup
    _ ≤ ∑ _xy ∈ Finset.range n ×ˢ Finset.range n, Real.exp (-(2 + η) * Real.log (n : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (n : ℝ) ^ 2 * Real.exp (-(2 + η) * Real.log (n : ℝ)) := by simp [sq]
    _ = (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-(2 + η)) := by
        rw [Real.rpow_two, Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
    _ = (n : ℝ) ^ (-η) := by
        rw [← Real.rpow_add hn_pos]
        ring_nf

private lemma tendsto_upperThreshold_zero :
    Filter.Tendsto
      (fun n : ℕ ↦ 17 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2))
      Filter.atTop (nhds 0) := by
  have hdiv := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).tendsto_div_nhds_zero
  have hsq : Filter.Tendsto (fun x : ℝ ↦ 17 * (Real.log x / x ^ (1 / 4 : ℝ)) ^ 2)
      Filter.atTop (nhds 0) := by simpa using (hdiv.pow 2).const_mul 17
  have hupper : Filter.Tendsto (fun n : ℕ ↦ 17 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ))
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hsq.comp tendsto_natCast_atTop_atTop) (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    simp only [Function.comp_apply, div_pow, ← Real.rpow_natCast]
    rw [← Real.rpow_mul hn_pos.le, show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, mul_div_assoc']
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by simpa using Real.rpow_le_rpow_of_exponent_le hn1 (show (1 / 2 : ℝ) ≤ 1 by norm_num))
  have hloglog : Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [hloglog.eventually_ge_atTop 1, Filter.eventually_ge_atTop 2] with n hll hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_le_div_of_nonneg_left (by positivity) hn_pos
    (le_mul_of_one_le_right hn_pos.le (by nlinarith))

/-- Lemma `\label{final}` (sum form): whenever `ε > 0` and eventually
`(2 + ε) log n / n ≤ p n ≤ 17 log^2 n / (n (log log n)^2)`, the first-moment permutation bound
`firstMomentPermBound n (p n)` converges to `0`. -/
theorem tendsto_firstMomentPermBound {ε : ℝ} (hε : 0 < ε) (p : ℕ → ℝ)
    (hp_low : ∀ᶠ n : ℕ in Filter.atTop, (2 + ε) * Real.log (n : ℝ) / (n : ℝ) ≤ p n)
    (hp_high : ∀ᶠ n : ℕ in Filter.atTop,
      p n ≤ 17 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2)) :
    Filter.Tendsto (fun n ↦ firstMomentPermBound n (p n)) Filter.atTop (nhds 0) := by
  have hp_zero : Filter.Tendsto p Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_upperThreshold_zero ?_ hp_high
    filter_upwards [hp_low, Filter.eventually_ge_atTop 2] with n hlow hn2
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    exact le_trans (by positivity) hlow
  let η : ℝ := ε / 2
  have hη : 0 < η := by positivity
  have h1m4 : ∀ᶠ n : ℕ in Filter.atTop, (2 + η) / (2 + ε) ≤ 1 - 4 * p n := by
    have hlim : Filter.Tendsto (fun n ↦ 1 - 4 * p n) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (hp_zero.const_mul 4)
    have hlt : (2 + η) / (2 + ε) < 1 :=
      (div_lt_one (by positivity)).mpr (by simp only [η]; linarith)
    exact (hlim.eventually (eventually_gt_nhds hlt)).mono fun _ h ↦ h.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_rpow_neg_atTop hη).comp tendsto_natCast_atTop_atTop)
    (Filter.Eventually.of_forall fun n ↦ firstMomentPermBound_nonneg n (p n)) ?_
  filter_upwards [hp_low, h1m4, Filter.eventually_ge_atTop 3,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((2 + η) / η)] with
      n hlow h4 hn3 hnη
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hq : (2 + η) * Real.log (n : ℝ) / (n : ℝ) ≤ p n * (1 - 4 * p n) := by
    calc
      (2 + η) * Real.log (n : ℝ) / (n : ℝ)
        = ((2 + ε) * Real.log (n : ℝ) / (n : ℝ)) * ((2 + η) / (2 + ε)) := by
          field_simp [(show (2 + ε : ℝ) ≠ 0 by positivity)]
      _ ≤ p n * (1 - 4 * p n) :=
          mul_le_mul hlow h4 (by positivity) (le_trans (by positivity) hlow)
  exact firstMomentPermBound_le_rpow_neg hn3 hη hnη hq

/-- Convergence to `0` of `E[nontrivialStabilizerCount M]` in the intermediate density regime
`(2 + ε) log n / n ≤ p n ≤ 17 log^2 n / (n (log log n)^2)`. -/
theorem tendsto_expected_nontrivialStabilizerCount {ε : ℝ} (hε : 0 < ε) (p : ℕ → unitInterval)
    (hp_low : ∀ᶠ n : ℕ in Filter.atTop, (2 + ε) * Real.log (n : ℝ) / (n : ℝ) ≤ (p n : ℝ))
    (hp_high : ∀ᶠ n : ℕ in Filter.atTop,
      (p n : ℝ) ≤
        17 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2)) :
    Filter.Tendsto
      (fun n ↦ ∫ M, (nontrivialStabilizerCount M : ℝ) ∂(bernoulliMatrixMeasure n (p n)))
      Filter.atTop (nhds 0) := by
  have hp_half : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ 1 / 2 := by
    filter_upwards [hp_high, tendsto_upperThreshold_zero.eventually
      (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with _ hhigh hlt
    exact hhigh.trans hlt.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_firstMomentPermBound hε (fun n ↦ (p n : ℝ)) hp_low hp_high)
    (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _) ?_
  filter_upwards [hp_half] with n hhalf
  exact expected_nontrivialStabilizerCount_le_firstMomentPermBound n (p n) hhalf

/-- Lemma `\label{final}` (expectation form): for independent uniform `σ, τ ∈ S_n \ {1}` under
the discrete measurable space `⊤`,
`(n!)^2 E[exp(-p n^2 + p c₁(σ) c₁(τ) + 4 (n^2 - c₁(σ) c₁(τ)) p^2)] → 0` whenever
`(2 + ε) log n / n ≤ p n ≤ 17 log^2 n / (n (log log n)^2)`. -/
theorem tendsto_factorial_sq_mul_integral_permBound
    {ε : ℝ} (hε : 0 < ε) (p : ℕ → ℝ)
    (hp_low : ∀ᶠ n : ℕ in Filter.atTop, (2 + ε) * Real.log (n : ℝ) / (n : ℝ) ≤ p n)
    (hp_high : ∀ᶠ n : ℕ in Filter.atTop,
      p n ≤ 17 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2)) :
    Filter.Tendsto
      (fun n : ℕ ↦
        let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
        (n ! : ℝ) ^ 2 *
          ∫ x : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
            Real.exp (-p n * (n : ℝ) ^ 2 +
              p n * ((Equiv.Perm.fixedPointCount x.1 : ℝ) * (Equiv.Perm.fixedPointCount x.2 : ℝ)) +
              4 * ((n : ℝ) ^ 2 -
                (Equiv.Perm.fixedPointCount x.1 : ℝ) * (Equiv.Perm.fixedPointCount x.2 : ℝ)) *
                (p n) ^ 2)
            ∂((uniformOn ({1}ᶜ : Set (Equiv.Perm (Fin n)))).prod
              (uniformOn ({1}ᶜ : Set (Equiv.Perm (Fin n))))))
      Filter.atTop (nhds 0) := by
  have h4 : Filter.Tendsto (fun n ↦ 4 * firstMomentPermBound n (p n)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_firstMomentPermBound hε p hp_low hp_high).const_mul 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
    (Filter.Eventually.of_forall fun n ↦
      let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  exact factorial_sq_mul_integral_le_four_mul_firstMomentPermBound hn2 (p n)

end FirstMomentAsymptotics

/-! ### Reconstructibility probability upper bound and intermediate regime threshold -/

section IntermediateThreshold

private lemma subset_nonid_stabilizers_union_duplicates (n : ℕ) :
    {M : Matrix (Fin n) (Fin n) (Fin 2) | ¬ IsUniquelyReconstructible M} ⊆
      (⋃ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
          ⋃ τ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
            {M | permuteRowsCols M σ τ = M}) ∪
        {M | ¬ Function.Injective (rowVec M) ∨ ¬ Function.Injective (colVec M)} := by
  intro M hM
  rw [Set.mem_ofPred_eq, not_isUniquelyReconstructible_iff] at hM
  rcases hM with ⟨σ, τ, hne, hstab⟩
  by_cases hσ : σ = 1
  · refine Or.inr (Or.inr fun hinj ↦ ?_)
    have ⟨j, hj⟩ : ∃ j : Fin n, τ j ≠ j := by
      by_contra hall
      push Not at hall
      exact hne (Prod.ext hσ (Equiv.Perm.ext hall))
    exact hj (hinj (funext fun i ↦ by
      simpa [hσ, permuteRowsCols_apply, colVec_apply] using congrFun (congrFun hstab i) j))
  · by_cases hτ : τ = 1
    · refine Or.inr (Or.inl fun hinj ↦ ?_)
      have ⟨i, hi⟩ : ∃ i : Fin n, σ i ≠ i := by
        by_contra hall
        push Not at hall
        exact hσ (Equiv.Perm.ext hall)
      exact hi (hinj (funext fun j ↦ by
        simpa [hτ, permuteRowsCols_apply, rowVec_apply] using congrFun (congrFun hstab i) j))
    · refine Or.inl ?_
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨σ, Finset.mem_erase.mpr ⟨hσ, Finset.mem_univ _⟩,
        τ, Finset.mem_erase.mpr ⟨hτ, Finset.mem_univ _⟩, hstab⟩

/-- Markov/union bound for non-reconstructibility:
`P(¬ IsUniquelyReconstructible M) ≤ E[nontrivialStabilizerCount M] + P(duplicate rows or cols)`. -/
theorem measureReal_not_reconstructible_le_expected_add_duplicate
    (n : ℕ) (p : unitInterval) :
    (bernoulliMatrixMeasure n p).real
        {M : Matrix (Fin n) (Fin n) (Fin 2) | ¬ IsUniquelyReconstructible M} ≤
      (∫ M, (nontrivialStabilizerCount M : ℝ) ∂(bernoulliMatrixMeasure n p)) +
        (bernoulliMatrixMeasure n p).real
          {M : Matrix (Fin n) (Fin n) (Fin 2) |
            ¬ Function.Injective (rowVec M) ∨ ¬ Function.Injective (colVec M)} := by
  let S := Finset.univ.erase (1 : Equiv.Perm (Fin n))
  let E : Set (Matrix (Fin n) (Fin n) (Fin 2)) :=
    ⋃ σ ∈ S, ⋃ τ ∈ S, {M | permuteRowsCols M σ τ = M}
  have hmarkov : (bernoulliMatrixMeasure n p).real E ≤
      ∫ M, (nontrivialStabilizerCount M : ℝ) ∂(bernoulliMatrixMeasure n p) := by
    have hpt : ∀ M : Matrix (Fin n) (Fin n) (Fin 2),
        E.indicator (fun _ ↦ (1 : ℝ)) M ≤ (nontrivialStabilizerCount M : ℝ) := fun M ↦ by
      by_cases hM : M ∈ E
      · rw [Set.indicator_of_mem hM]
        simp only [E, Set.mem_iUnion, Set.mem_ofPred_eq] at hM
        rcases hM with ⟨σ, hσ, τ, hτ, hstab⟩
        have h1 : (1 : ℕ) ≤ ∑ τ' ∈ S, if permuteRowsCols M σ τ' = M then 1 else 0 := by
          refine Finset.single_le_sum (f := fun τ' ↦ if permuteRowsCols M σ τ' = M then 1 else 0)
            (fun _ _ ↦ Nat.zero_le _) hτ |>.trans' ?_
          simp [hstab]
        have h2 : 1 ≤ nontrivialStabilizerCount M := by
          rw [nontrivialStabilizerCount_def]
          exact h1.trans (Finset.single_le_sum
            (f := fun σ' ↦ ∑ τ' ∈ S, if permuteRowsCols M σ' τ' = M then 1 else 0)
            (fun _ _ ↦ Nat.zero_le _) hσ)
        exact_mod_cast h2
      · rw [Set.indicator_of_notMem hM]
        exact Nat.cast_nonneg _
    have hint := integral_mono (Integrable.of_finite (μ := bernoulliMatrixMeasure n p))
      (Integrable.of_finite (μ := bernoulliMatrixMeasure n p)) hpt
    rwa [integral_indicator_const 1 .of_discrete, smul_eq_mul, mul_one] at hint
  exact (measureReal_mono (subset_nonid_stabilizers_union_duplicates n) (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add hmarkov le_rfl))

/-- Union bound separating nontrivial permutation pairs `(σ, τ) ∈ (S_n \ {1})^2` from duplicate
rows or columns via Lemma `\label{definition}` and the exponential stabilizer bound. -/
theorem measureReal_not_reconstructible_le (n : ℕ) (p : unitInterval) (hp : (p : ℝ) ≤ 1 / 2) :
    (bernoulliMatrixMeasure n p).real
        {M : Matrix (Fin n) (Fin n) (Fin 2) | ¬ IsUniquelyReconstructible M} ≤
      firstMomentPermBound n (p : ℝ) +
        (bernoulliMatrixMeasure n p).real
          {M : Matrix (Fin n) (Fin n) (Fin 2) |
            ¬ Function.Injective (rowVec M) ∨ ¬ Function.Injective (colVec M)} :=
  (measureReal_not_reconstructible_le_expected_add_duplicate n p).trans
    (add_le_add (expected_nontrivialStabilizerCount_le_firstMomentPermBound n p hp) le_rfl)

/-- In the intermediate density regime
`(2 + ε) log n / n ≤ p n ≤ 17 log^2 n / (n (log log n)^2)`, the probability that a random
binary matrix fails to be uniquely reconstructible tends to `0`. -/
theorem tendsto_not_isUniquelyReconstructible_of_le_upper {ε : ℝ} (hε : 0 < ε)
    (p : ℕ → unitInterval)
    (hp_low : ∀ᶠ n : ℕ in Filter.atTop, (2 + ε) * Real.log (n : ℝ) / (n : ℝ) ≤ (p n : ℝ))
    (hp_high : ∀ᶠ n : ℕ in Filter.atTop,
      (p n : ℝ) ≤
        17 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2)) :
    Filter.Tendsto
      (fun n ↦ (bernoulliMatrixMeasure n (p n)).real
        {M : Matrix (Fin n) (Fin n) (Fin 2) | ¬ IsUniquelyReconstructible M})
      Filter.atTop (nhds 0) := by
  have hp_half : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ 1 / 2 := by
    filter_upwards [hp_high, tendsto_upperThreshold_zero.eventually
      (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with _ hhigh hlt
    exact hhigh.trans hlt.le
  have hp_dup_low : ∀ᶠ n : ℕ in Filter.atTop,
      (1 + ε) * Real.log (n : ℝ) / (n : ℝ) ≤ (p n : ℝ) := by
    filter_upwards [hp_low, Filter.eventually_ge_atTop 2] with n hlow hn2
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    exact (div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg n)).trans hlow
  have hsum : Filter.Tendsto
      (fun n ↦ firstMomentPermBound n (p n : ℝ) +
        (bernoulliMatrixMeasure n (p n)).real
          {M : Matrix (Fin n) (Fin n) (Fin 2) |
            ¬ Function.Injective (rowVec M) ∨ ¬ Function.Injective (colVec M)})
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_firstMomentPermBound hε (fun n ↦ (p n : ℝ)) hp_low hp_high).add
      (tendsto_measureReal_duplicate_rows_or_cols hε p hp_dup_low hp_half)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hp_half] with n hhalf
  exact measureReal_not_reconstructible_le n (p n) hhalf

/-- In the intermediate density regime
`(2 + ε) log n / n ≤ p n ≤ 17 log^2 n / (n (log log n)^2)`, the probability that a random
binary matrix is uniquely reconstructible tends to `1`. -/
theorem tendsto_isUniquelyReconstructible_of_le_upper {ε : ℝ} (hε : 0 < ε)
    (p : ℕ → unitInterval)
    (hp_low : ∀ᶠ n : ℕ in Filter.atTop, (2 + ε) * Real.log (n : ℝ) / (n : ℝ) ≤ (p n : ℝ))
    (hp_high : ∀ᶠ n : ℕ in Filter.atTop,
      (p n : ℝ) ≤
        17 * (Real.log (n : ℝ)) ^ 2 / ((n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2)) :
    Filter.Tendsto
      (fun n ↦ (bernoulliMatrixMeasure n (p n)).real
        {M : Matrix (Fin n) (Fin n) (Fin 2) | IsUniquelyReconstructible M})
      Filter.atTop (nhds 1) := by
  have hcompl : ∀ n : ℕ,
      (bernoulliMatrixMeasure n (p n)).real
          {M : Matrix (Fin n) (Fin n) (Fin 2) | IsUniquelyReconstructible M} =
        1 - (bernoulliMatrixMeasure n (p n)).real
          {M : Matrix (Fin n) (Fin n) (Fin 2) | ¬ IsUniquelyReconstructible M} := fun n ↦ by
    have h := probReal_compl_eq_one_sub (μ := bernoulliMatrixMeasure n (p n))
      (s := {M : Matrix (Fin n) (Fin n) (Fin 2) | IsUniquelyReconstructible M}) .of_discrete
    have hset : ({M : Matrix (Fin n) (Fin n) (Fin 2) | IsUniquelyReconstructible M})ᶜ =
        {M : Matrix (Fin n) (Fin n) (Fin 2) | ¬ IsUniquelyReconstructible M} := rfl
    rw [hset] at h
    linarith
  simp_rw [hcompl]
  simpa using tendsto_const_nhds.sub
    (tendsto_not_isUniquelyReconstructible_of_le_upper hε p hp_low hp_high)

end IntermediateThreshold

end Papers.arxiv_2310_16715
