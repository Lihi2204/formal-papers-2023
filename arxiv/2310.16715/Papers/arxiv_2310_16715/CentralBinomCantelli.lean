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

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2310_16715.BinomialBounds

import PaperLib.Probability.Concentration.Cantelli
import TauCeti.Data.Nat.Choose.Central
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Central Binomial Inequalities and Cantelli Inverse Square-Root Bounds

Quantitative central-binomial and inverse square-root expectation estimates for binomial random
variables used in the shredded random matrix reconstruction algorithm of Atamanchuk, Devroye,
and Vicenzo (*"An Algorithm to Recover Shredded Random Matrices"*, `arXiv:2310.16715`):

* **Central binomial upper bound**:
  `((2 * i).choose i : ℝ) * (2 : ℝ)⁻¹ ^ (2 * i) ≤ 1 / √(max (2 * i) 1)`, derived from
  `Nat.centralBinom_mul_sqrt_le_four_pow`, together with the explicit fair-coin lower-tail bound
  `1 / 4 ≤ Bin(n, 1 / 2).real {k | k < n / 2}` for `n ≥ 16`.
* **Inverse square-root expectation bound (Lemma `\label{binomial}`)**: for any `X ~ Bin(n, p)`
  with `16 ≤ n * p`, `∫ ω, 1 / √(max (X ω : ℝ) 1) ∂P ≤ 3 / √(n * p)`, proved via Cantelli's
  one-sided inequality `measureReal_le_integral_sub_le_variance_div`.

## Main declarations

* `Papers.arxiv_2310_16715.centralBinom_mul_inv_pow_le`: central binomial decay bound
  `((2 * i).choose i : ℝ) * 2⁻¹ ^ (2 * i) ≤ 1 / √(max (2 * i) 1)`.
* `Papers.arxiv_2310_16715.binomial_real_lt_half_ge_quarter`: fair-coin lower-tail bound
  `1 / 4 ≤ Bin(n, 1 / 2).real {k | k < n / 2}` for `16 ≤ n`.
* `Papers.arxiv_2310_16715.integral_inv_sqrt_max_one_binomial_le`,
  `Papers.arxiv_2310_16715.integral_inv_sqrt_max_one_le_of_hasLaw_binomial`,
  `Papers.arxiv_2310_16715.sum_binomialPMF_div_sqrt_max_one_le`: inverse square-root
  expectation bounds on `Bin(n, p)`, abstract `HasLaw X Bin(n, p) P`, and finite PMF sums.

## Source correspondence

* `main.tex` (`arXiv:2310.16715`):
  * Central binomial estimate in the proof of Theorem `\label{alg}` (lines 566–568):
    `centralBinom_mul_inv_pow_le`.
  * Lemma `\label{binomial}` (lines 765–779):
    `integral_inv_sqrt_max_one_binomial_le`, `integral_inv_sqrt_max_one_le_of_hasLaw_binomial`,
    `sum_binomialPMF_div_sqrt_max_one_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_16715

open MeasureTheory ProbabilityTheory
open scoped Nat ProbabilityTheory unitInterval

/-! ### Central binomial inequality and fair-coin lower tail -/

section CentralBinomial

/-- Sharp induction form of the central binomial inequality:
`((2 * i).choose i : ℝ) * 2⁻¹ ^ (2 * i) ≤ 1 / √(2 * i + 1)`. -/
private lemma centralBinom_mul_inv_pow_le_inv_sqrt (i : ℕ) :
    ((2 * i).choose i : ℝ) * (2 : ℝ)⁻¹ ^ (2 * i) ≤ 1 / Real.sqrt (2 * (i : ℝ) + 1) := by
  have h := Nat.centralBinom_mul_sqrt_le_four_pow i
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  have hpow : (2 : ℝ)⁻¹ ^ (2 * i) * (4 : ℝ) ^ i = 1 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 i, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))]
  calc
    ((2 * i).choose i : ℝ) * (2 : ℝ)⁻¹ ^ (2 * i) * Real.sqrt (2 * (i : ℝ) + 1)
      = ((2 * i).choose i : ℝ) * Real.sqrt (2 * (i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (2 * i) := by ring
    _ ≤ (4 : ℝ) ^ i * (2 : ℝ)⁻¹ ^ (2 * i) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = 1 := by rw [mul_comm]; exact hpow

/-- Central binomial probability upper bound: for every `i : ℕ`,
`((2 * i).choose i : ℝ) * (2 : ℝ)⁻¹ ^ (2 * i) ≤ 1 / Real.sqrt (max (2 * (i : ℝ)) 1)`. -/
theorem centralBinom_mul_inv_pow_le (i : ℕ) :
    ((2 * i).choose i : ℝ) * (2 : ℝ)⁻¹ ^ (2 * i) ≤ 1 / Real.sqrt (max (2 * (i : ℝ)) 1) := by
  refine (centralBinom_mul_inv_pow_le_inv_sqrt i).trans ?_
  have hmax_pos : 0 < max (2 * (i : ℝ)) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hmax_le : max (2 * (i : ℝ)) 1 ≤ 2 * (i : ℝ) + 1 :=
    max_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) i])
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hmax_pos) (Real.sqrt_le_sqrt hmax_le)

/-- Symmetry of the fair-coin binomial PMF:
`binomialPMF n (1 / 2) (n - k) = binomialPMF n (1 / 2) k` for all `k ≤ n`. -/
private lemma binomialPMF_half_symm {n k : ℕ} (hk : k ≤ n) :
    binomialPMF n (1 / 2) (n - k) = binomialPMF n (1 / 2) k := by
  rw [binomialPMF_def, binomialPMF_def, Nat.choose_symm hk, Nat.sub_sub_self hk]
  norm_num
  ring

/-- Tail symmetry of `binomialPMF n (1 / 2)` on `Ioc m n` versus `range (n - m)`. -/
private lemma sum_Ioc_binomialPMF_half (n m : ℕ) (hm : m ≤ n) :
    ∑ k ∈ Finset.Ioc m n, binomialPMF n (1 / 2) k =
      ∑ k ∈ Finset.range (n - m), binomialPMF n (1 / 2) k := by
  refine Finset.sum_nbij (fun k ↦ n - k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Ioc, Finset.mem_range] at hk ⊢
    omega
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Ioc] at ha hb
    dsimp only at hab
    omega
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range] at hj
    exact ⟨n - j, by simp only [Finset.mem_coe, Finset.mem_Ioc]; omega, by dsimp only; omega⟩
  · intro k hk
    simp only [Finset.mem_Ioc] at hk
    exact (binomialPMF_half_symm hk.2).symm

/-- Explicit lower-tail bound for a fair binomial distribution: for every `n ≥ 16`,
`1 / 4 ≤ Bin(n, 1 / 2).real {k : ℕ | k < n / 2}`. -/
theorem binomial_real_lt_half_ge_quarter {n : ℕ} (hn : 16 ≤ n) :
    (1 / 4 : ℝ) ≤
      Bin(n, ⟨1 / 2, by norm_num, by norm_num⟩).real {k : ℕ | k < n / 2} := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hlt_eq :
      Bin(n, half).real {k : ℕ | k < n / 2} =
        ∑ k ∈ Finset.range (n / 2), binomialPMF n (1 / 2) k := by
    rw [show ({k : ℕ | k < n / 2} : Set ℕ) = (↑(Finset.range (n / 2)) : Set ℕ) by ext k; simp,
      binomial_real_finset_eq_sum]
  have hsum_all : ∑ k ∈ Finset.range (n + 1), binomialPMF n (1 / 2) k = 1 :=
    (Finset.sum_congr rfl fun k _ ↦ by rw [binomialPMF_def]; ring).trans
      ((add_pow (1 / 2 : ℝ) (1 - 1 / 2 : ℝ) n).symm.trans (by norm_num))
  have hsplit_gen : ∀ m ≤ n,
      ∑ k ∈ Finset.range (n + 1), binomialPMF n (1 / 2) k =
        (∑ k ∈ Finset.range (m + 1), binomialPMF n (1 / 2) k) +
          ∑ k ∈ Finset.Ioc m n, binomialPMF n (1 / 2) k := fun m hm ↦ by
    rw [show Finset.range (n + 1) = Finset.range (m + 1) ∪ Finset.Ioc m n by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ioc] at h2; omega)]
  rw [hlt_eq]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 8 ≤ m by omega)
    rw [show 2 * m / 2 = m by omega]
    have hsplit := hsplit_gen m (by omega)
    have hsymm := sum_Ioc_binomialPMF_half (2 * m) m (by omega)
    rw [show 2 * m - m = m by omega] at hsymm
    have hsucc := Finset.sum_range_succ (binomialPMF (2 * m) (1 / 2)) m
    have hmid : binomialPMF (2 * m) (1 / 2) m ≤ 1 / 2 := by
      have heq : binomialPMF (2 * m) (1 / 2) m =
          ((2 * m).choose m : ℝ) * (2 : ℝ)⁻¹ ^ (2 * m) := by
        rw [binomialPMF_def, show 2 * m - m = m by omega, mul_assoc]
        congr 1
        norm_num
        rw [← pow_add, show m + m = 2 * m by omega]
      rw [heq]
      exact (centralBinom_mul_inv_pow_le m).trans (one_div_le_one_div_of_le (by norm_num)
        (Real.le_sqrt_of_sq_le (le_trans (by linarith) (le_max_left _ _))))
    linarith only [hsum_all, hsplit, hsymm, hsucc, hmid]
  · have hm : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 8 ≤ m by omega)
    rw [show (2 * m + 1) / 2 = m by omega]
    have hsplit := hsplit_gen m (by omega)
    have hsymm := sum_Ioc_binomialPMF_half (2 * m + 1) m (by omega)
    rw [show 2 * m + 1 - m = m + 1 by omega] at hsymm
    have hsucc := Finset.sum_range_succ (binomialPMF (2 * m + 1) (1 / 2)) m
    have hmid : binomialPMF (2 * m + 1) (1 / 2) m ≤ 1 / 4 := by
      have hchoose_le : (2 * m + 1).choose m ≤ 2 * (2 * m).choose m := by
        have hrel : (m + 1) * (2 * m + 1).choose m = (2 * m + 1) * (2 * m).choose m := by
          rw [show (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) by
            simpa only [show m + (m + 1) = 2 * m + 1 by omega] using
              Nat.choose_symm_add (a := m) (b := m + 1),
            mul_comm, ← Nat.add_one_mul_choose_eq (2 * m) m]
        exact Nat.le_of_mul_le_mul_left (by rw [hrel]; nlinarith) (Nat.succ_pos m)
      have hpmf_le :
          binomialPMF (2 * m + 1) (1 / 2) m ≤ ((2 * m).choose m : ℝ) * (2 : ℝ)⁻¹ ^ (2 * m) := by
        rw [binomialPMF_def, show 2 * m + 1 - m = m + 1 by omega, mul_assoc,
          show (1 / 2 : ℝ) ^ m * (1 - 1 / 2 : ℝ) ^ (m + 1) = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (2 * m) by
            norm_num; rw [pow_succ, ← mul_assoc, ← pow_add, show m + m = 2 * m by omega]; ring]
        have hch : ((2 * m + 1).choose m : ℝ) ≤ 2 * ((2 * m).choose m : ℝ) := by
          exact_mod_cast hchoose_le
        calc
          ((2 * m + 1).choose m : ℝ) * ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (2 * m))
            ≤ (2 * ((2 * m).choose m : ℝ)) * ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (2 * m)) := by gcongr
          _ = ((2 * m).choose m : ℝ) * (2 : ℝ)⁻¹ ^ (2 * m) := by ring
      exact hpmf_le.trans ((centralBinom_mul_inv_pow_le m).trans
        (one_div_le_one_div_of_le (by norm_num)
          (Real.le_sqrt_of_sq_le (le_trans (by linarith) (le_max_left _ _)))))
    linarith only [hsum_all, hsplit, hsymm, hsucc, hmid]

end CentralBinomial

/-! ### Inverse square-root expectation bound for binomial laws -/

section InverseSqrtExpectation

/-- Inverse square-root expectation bound directly on `Bin(n, p)`: if `16 ≤ n * p`, then
`∫ k, 1 / √(max (k : ℝ) 1) ∂Bin(n, p) ≤ 3 / √(n * p)`. -/
theorem integral_inv_sqrt_max_one_binomial_le {n : ℕ} {p : unitInterval}
    (hnp : 16 ≤ (n : ℝ) * p) :
    ∫ k : ℕ, (1 : ℝ) / Real.sqrt (max (k : ℝ) 1) ∂Bin(n, p) ≤
      3 / Real.sqrt ((n : ℝ) * p) := by
  set m : ℝ := (n : ℝ) * p
  have hm_pos : 0 < m := by linarith
  have hsqrt_m_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hsqrt_m_ge : (4 : ℝ) ≤ Real.sqrt m := (four_le_sqrt_and_sqrt_le_div_four hnp).1
  set E : Set ℕ := {k : ℕ | (k : ℝ) ≤ m / 2}
  have hpt : ∀ k : ℕ, (1 : ℝ) / Real.sqrt (max (k : ℝ) 1) ≤
      Real.sqrt (2 / m) + E.indicator (fun _ ↦ (1 : ℝ)) k := fun k ↦ by
    by_cases hk : k ∈ E
    · rw [Set.indicator_of_mem hk]
      have h1 : (1 : ℝ) / Real.sqrt (max (k : ℝ) 1) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos (le_max_right _ _)))]
        exact (Real.sqrt_one.symm).trans_le (Real.sqrt_le_sqrt (le_max_right _ _))
      linarith [Real.sqrt_nonneg (2 / m)]
    · rw [Set.indicator_of_notMem hk, add_zero]
      have hk_gt : m / 2 < (k : ℝ) := by simp only [Set.mem_ofPred_eq, not_le, E] at hk; exact hk
      have hdiv_eq : (1 : ℝ) / Real.sqrt (m / 2) = Real.sqrt (2 / m) := by
        rw [Real.sqrt_div hm_pos.le, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
        have hs2 : Real.sqrt 2 ≠ 0 := by positivity
        field_simp [hs2, hsqrt_m_pos.ne']
      rw [← hdiv_eq]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (hk_gt.le.trans (le_max_left _ _)))
  have hint_le : ∫ k : ℕ, (1 : ℝ) / Real.sqrt (max (k : ℝ) 1) ∂Bin(n, p) ≤
      Real.sqrt (2 / m) + Bin(n, p).real E := by
    refine (integral_mono (integrable_binomial _) (integrable_binomial _) hpt).trans_eq ?_
    rw [integral_add (integrable_const _) (integrable_binomial _), integral_const,
      integral_indicator_const _ .of_discrete]
    simp
  have hY : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hY_Lp : MemLp (Nat.cast : ℕ → ℝ) 2 Bin(n, p) :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2
      (integrable_binomial _)
  have hcant := measureReal_le_integral_sub_le_variance_div hY_Lp (t := m / 2) (by positivity)
  have hmean : (Bin(n, p))[Nat.cast (R := ℝ)] = m := by
    rw [integral_of_hasLaw_binomial hY]; dsimp only [m]; ring
  have hvar : Var[(Nat.cast : ℕ → ℝ); Bin(n, p)] = m * (1 - (p : ℝ)) := by
    rw [TauCeti.Probability.variance_of_hasLaw_binomial hY]; dsimp only [m]; ring
  rw [show {k : ℕ | (k : ℝ) ≤ (Bin(n, p))[Nat.cast (R := ℝ)] - m / 2} = E by
      rw [hmean]; ext k; simp only [Set.mem_ofPred_eq, E]; constructor <;> intro h <;> linarith,
    hvar] at hcant
  have hvar_nn : 0 ≤ m * (1 - (p : ℝ)) :=
    mul_nonneg hm_pos.le (sub_nonneg.mpr (unitInterval.le_one p))
  have hvar_le : m * (1 - (p : ℝ)) ≤ m := by nlinarith [unitInterval.nonneg p, hm_pos]
  have hratio_le : m * (1 - (p : ℝ)) / (m * (1 - (p : ℝ)) + (m / 2) ^ 2) ≤ 4 / (4 + m) := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith [hvar_le, hm_pos]
  have hfour_le : 4 / (4 + m) ≤ 1 / Real.sqrt m := by
    rw [div_le_div_iff₀ (by linarith : 0 < 4 + m) hsqrt_m_pos]
    nlinarith [hsqrt_m_ge, Real.mul_self_sqrt hm_pos.le]
  have hsqrt2_le : Real.sqrt (2 / m) ≤ 2 / Real.sqrt m := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right
      ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num)) hsqrt_m_pos.le
  calc
    ∫ k : ℕ, (1 : ℝ) / Real.sqrt (max (k : ℝ) 1) ∂Bin(n, p)
      ≤ Real.sqrt (2 / m) + Bin(n, p).real E := hint_le
    _ ≤ 2 / Real.sqrt m + 1 / Real.sqrt m := by linarith
    _ = 3 / Real.sqrt m := by ring

/-- Inverse square-root expectation bound for a binomial random variable: if `X` has law
`Bin(n, p)` under `P` and `16 ≤ n * p`, then
`∫ ω, 1 / √(max (X ω : ℝ) 1) ∂P ≤ 3 / √(n * p)`. -/
theorem integral_inv_sqrt_max_one_le_of_hasLaw_binomial
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(n, p) P) (hnp : 16 ≤ (n : ℝ) * p) :
    ∫ ω, (1 : ℝ) / Real.sqrt (max (X ω : ℝ) 1) ∂P ≤ 3 / Real.sqrt ((n : ℝ) * p) := by
  rw [show ∫ ω, (1 : ℝ) / Real.sqrt (max (X ω : ℝ) 1) ∂P =
      ∫ k : ℕ, (1 : ℝ) / Real.sqrt (max (k : ℝ) 1) ∂Bin(n, p) by
    rw [← hX.map_eq, integral_map hX.aemeasurable Measurable.of_discrete.aestronglyMeasurable]]
  exact integral_inv_sqrt_max_one_binomial_le hnp

/-- Finite-sum form of the inverse square-root binomial expectation bound: for `p ∈ [0, 1]` and
`16 ≤ n * p`,
`∑ k ∈ Finset.Iic n, binomialPMF n p k / √(max (k : ℝ) 1) ≤ 3 / √(n * p)`. -/
theorem sum_binomialPMF_div_sqrt_max_one_le {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hnp : 16 ≤ (n : ℝ) * p) :
    ∑ k ∈ Finset.Iic n, binomialPMF n p k / Real.sqrt (max (k : ℝ) 1) ≤
      3 / Real.sqrt ((n : ℝ) * p) := by
  let q : unitInterval := ⟨p, hp0, hp1⟩
  have hsum :
      ∑ k ∈ Finset.Iic n, binomialPMF n p k / Real.sqrt (max (k : ℝ) 1) =
        ∫ k : ℕ, (1 : ℝ) / Real.sqrt (max (k : ℝ) 1) ∂Bin(n, q) := by
    rw [integral_binomial]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [smul_eq_mul, binomialPMF_def, q]; ring
  rw [hsum]
  exact integral_inv_sqrt_max_one_binomial_le (p := q) hnp

end InverseSqrtExpectation

end Papers.arxiv_2310_16715
