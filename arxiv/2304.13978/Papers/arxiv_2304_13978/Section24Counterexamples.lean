module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masato Kobayashi, "Applications of
   Ramanujan's work on Eisenstein series", arXiv:2304.13978 (v2),
   https://arxiv.org/abs/2304.13978. Original paper copyright (c) 2023 Masato Kobayashi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Papers.arxiv_2304_13978.HahnLambertMoments
public import Papers.arxiv_2304_13978.RamanujanPhiCounterexample

import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Section 2.4 Counterexamples for Lambert Moment Series and CM Evaluations

This module formalizes compiling counterexamples under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.«arxiv-2304.13978»` documenting the
typographical slips in Section 2.4 (`main.tex` lines 1827–1945) of Masato Kobayashi,
*Applications of Ramanujan's work on Eisenstein series* (`arXiv:2304.13978v2`):

* `unshifted_ramanujanPhi_counterexample`: refutes the unshifted second expression
  $(q \frac{d}{dq})^r \sum_{n \ge 1} \sigma_s(n) q^n$ (`main.tex:1832`) against
  $288 \Phi_{1,2}(q) = Q(q) - P(q)^2$ (`main.tex:1837`) at $(r, s) = (1, 2)$.
* `unshifted_altRamanujanPhi_counterexample`: refutes the unshifted definition
  $(q \frac{d}{dq})^r \sum_{n \ge 1} \widetilde{\sigma}_s(n) q^n$ (`main.tex:1850`) against
  $32 \widetilde{\Phi}_{1,2}(q) = \mathcal{P}(q)^2 - \mathcal{Q}(q)$ (`main.tex:1861`) at
  $(r, s) = (1, 2)$.
* `ramanujanPhi_one_one_not_mvPolynomial` (re-exported from
  `Papers.«arxiv-2304.13978».RamanujanPhiCounterexample`): refutes "$r + s$ is even" in
  Ramanujan's polynomiality claim $\Phi_{r,s} \in \mathbb{Q}[P, Q, R]$ (`main.tex:1827, 1844-1845`)
  at $(r, s) = (1, 1)$.
* `altRamanujanPhi_even_sum_not_weightedHomogeneous` and
  `altRamanujanPhi_one_one_not_weightedHomogeneous`: refute "$r + s$ is even" in Theorem
  `\label{tr}` (`main.tex:1872-1878`) at $(r, s) = (0, 2)$ and $(r, s) = (1, 1)$.
* `altRamanujanPhi_zero_one_not_weightedHomogeneous`: refutes the boundary "$r \ge 0$" for
  weighted-homogeneous polynomiality in Theorem `\label{tr}` (`main.tex:1872-1878`) at
  $(r, s) = (0, 1)$.
* `ramanujanQ_neg_exp_neg_pi_ne`: refutes the omitted factor $-4$ in the auxiliary display
  $Q(-e^{-\pi}) = 3\pi^2 / (4 \Gamma(3/4)^8)$ (`main.tex:1942`).
-/

public section

namespace Papers.arxiv_2304_13978

private def pnatSuccEquiv : ℕ ≃ ℕ+ where
  toFun k := ⟨k + 1, Nat.succ_pos k⟩
  invFun n := (n : ℕ) - 1
  left_inv k := by simp
  right_inv n := Subtype.ext (Nat.sub_add_cancel n.pos)

@[simp]
private lemma coe_pnatSuccEquiv (k : ℕ) : ((pnatSuccEquiv k : ℕ+) : ℕ) = k + 1 := rfl

private lemma summable_pnat_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ+ ↦ r ^ (n : ℕ) :=
  (summable_geometric_of_lt_one hr0 hr1).comp_injective PNat.coe_injective

private lemma summable_erase {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [FiniteDimensional ℝ α] {f : ℕ+ → α} (hf : Summable f) (a : ℕ+) :
    Summable fun n : ℕ+ ↦ if n = a then 0 else f n :=
  hf.norm.of_norm_bounded fun n ↦ by split_ifs <;> simp

private lemma norm_altSigma_le (k : ℕ) (n : ℕ+) :
    ‖(altSigma k n : ℂ)‖ ≤ (n : ℝ) ^ (k + 1) := by
  have hsig_le : (ArithmeticFunction.sigma k n : ℝ) ≤ (n : ℝ) ^ (k + 1) := by
    rw [ArithmeticFunction.sigma_apply]
    have hsum : ((∑ d ∈ (n : ℕ).divisors, d ^ k : ℕ) : ℝ) =
        ∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ k := by push_cast; rfl
    rw [hsum]
    have hle : ∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ k ≤ ∑ _d ∈ (n : ℕ).divisors, (n : ℝ) ^ k :=
      Finset.sum_le_sum fun d hd ↦
        pow_le_pow_left₀ (Nat.cast_nonneg _)
          (Nat.cast_le.mpr (Nat.le_of_dvd n.pos (Nat.dvd_of_mem_divisors hd))) k
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have hcard : ((n : ℕ).divisors.card : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr (Nat.card_divisors_le_self (n : ℕ))
    calc ∑ d ∈ (n : ℕ).divisors, (d : ℝ) ^ k
        ≤ ((n : ℕ).divisors.card : ℝ) * (n : ℝ) ^ k := hle
      _ ≤ (n : ℝ) * (n : ℝ) ^ k := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (n : ℝ) ^ (k + 1) := by ring
  rw [altSigma_eq_sigma_sub]
  split_ifs with h2
  · simp only [Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    have hsig2 : (ArithmeticFunction.sigma k ((n : ℕ) / 2) : ℝ) ≤
        (((n : ℕ) / 2 : ℕ) : ℝ) ^ (k + 1) := by
      rw [ArithmeticFunction.sigma_apply]
      have hsum : ((∑ d ∈ ((n : ℕ) / 2).divisors, d ^ k : ℕ) : ℝ) =
          ∑ d ∈ ((n : ℕ) / 2).divisors, (d : ℝ) ^ k := by push_cast; rfl
      rw [hsum]
      have hq_pos : 0 < (n : ℕ) / 2 := Nat.div_pos (Nat.le_of_dvd n.pos h2) (by decide)
      have : NeZero ((n : ℕ) / 2) := ⟨hq_pos.ne'⟩
      have hle : ∑ d ∈ ((n : ℕ) / 2).divisors, (d : ℝ) ^ k ≤
          ∑ _d ∈ ((n : ℕ) / 2).divisors, (((n : ℕ) / 2 : ℕ) : ℝ) ^ k :=
        Finset.sum_le_sum fun d hd ↦
          pow_le_pow_left₀ (Nat.cast_nonneg _)
            (Nat.cast_le.mpr (Nat.le_of_dvd hq_pos (Nat.dvd_of_mem_divisors hd))) k
      rw [Finset.sum_const, nsmul_eq_mul] at hle
      have hcard : (((n : ℕ) / 2).divisors.card : ℝ) ≤ (((n : ℕ) / 2 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.card_divisors_le_self ((n : ℕ) / 2))
      calc ∑ d ∈ ((n : ℕ) / 2).divisors, (d : ℝ) ^ k
          ≤ (((n : ℕ) / 2).divisors.card : ℝ) * (((n : ℕ) / 2 : ℕ) : ℝ) ^ k := hle
        _ ≤ (((n : ℕ) / 2 : ℕ) : ℝ) * (((n : ℕ) / 2 : ℕ) : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (((n : ℕ) / 2 : ℕ) : ℝ) ^ (k + 1) := by ring
    have hdiv_le : (((n : ℕ) / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := Nat.cast_div_le
    have hterm2 : (2 : ℝ) ^ (k + 1) * (ArithmeticFunction.sigma k ((n : ℕ) / 2) : ℝ) ≤
        (n : ℝ) ^ (k + 1) := by
      have hdiv2 : ((n : ℝ) / 2) ^ (k + 1) = (n : ℝ) ^ (k + 1) / (2 : ℝ) ^ (k + 1) :=
        div_pow _ _ _
      have h2k : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
      calc (2 : ℝ) ^ (k + 1) * (ArithmeticFunction.sigma k ((n : ℕ) / 2) : ℝ)
          ≤ (2 : ℝ) ^ (k + 1) * (((n : ℕ) / 2 : ℕ) : ℝ) ^ (k + 1) := by gcongr
        _ ≤ (2 : ℝ) ^ (k + 1) * ((n : ℝ) / 2) ^ (k + 1) := by gcongr
        _ = (2 : ℝ) ^ (k + 1) * ((n : ℝ) ^ (k + 1) / (2 : ℝ) ^ (k + 1)) := by rw [hdiv2]
        _ = (n : ℝ) ^ (k + 1) := by field_simp [h2k]
    have ha0 : (0 : ℝ) ≤ (ArithmeticFunction.sigma k n : ℝ) := Nat.cast_nonneg _
    have hb0 : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) * (ArithmeticFunction.sigma k ((n : ℕ) / 2) : ℝ) := by
      positivity
    have hreal : ‖(((ArithmeticFunction.sigma k n : ℝ) -
        (2 : ℝ) ^ (k + 1) * (ArithmeticFunction.sigma k ((n : ℕ) / 2) : ℝ) : ℝ) : ℂ)‖ ≤
        (n : ℝ) ^ (k + 1) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    simpa using hreal
  · simpa using hsig_le

/-- Counterexample refuting the unshifted second expression
$(q \frac{d}{dq})^r \sum_{n \ge 1} \sigma_s(n) q^n$ in `main.tex:1832` against
$288 \Phi_{1,2}(q) = Q(q) - P(q)^2$ (`main.tex:1837`) at $(r, s) = (1, 2)$. -/
theorem unshifted_ramanujanPhi_counterexample :
    ∃ q : ℂ, ‖q‖ < 1 ∧
      288 * (q * deriv (fun z : ℂ ↦
        ∑' n : ℕ+, (ArithmeticFunction.sigma 2 n : ℂ) * z ^ (n : ℕ)) q) ≠
        ramanujanQ q - ramanujanP q ^ 2 := by
  refine ⟨(1 / 2 : ℂ), by norm_num, ?_⟩
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hfn : (fun z : ℂ ↦ ∑' n : ℕ+, (ArithmeticFunction.sigma 2 n : ℂ) * z ^ (n : ℕ)) =
      ramanujanPhi 0 2 := by
    ext z; simp [ramanujanPhi_apply]
  have hderiv := mul_deriv_ramanujanPhi 0 2 hq
  simp only [Nat.reduceAdd] at hderiv
  rw [hfn, hderiv, ← ramanujanPhi_one_two hq]
  intro heq
  have hphi : ramanujanPhi 1 3 (1 / 2 : ℂ) = ramanujanPhi 1 2 (1 / 2 : ℂ) := by
    linear_combination (1 / 288 : ℂ) * heq
  have hre : (ramanujanPhi 1 3 (1 / 2 : ℂ)).re = (ramanujanPhi 1 2 (1 / 2 : ℂ)).re :=
    congrArg Complex.re hphi
  have hs13 : Summable fun n : ℕ+ ↦
      (n : ℝ) * (ArithmeticFunction.sigma 2 n : ℝ) * (1 / 2 : ℝ) ^ (n : ℕ) := by
    simpa [pow_one] using (summable_ramanujanPhi_term 1 3 hq).norm
  have hs12 : Summable fun n : ℕ+ ↦
      (n : ℝ) * (ArithmeticFunction.sigma 1 n : ℝ) * (1 / 2 : ℝ) ^ (n : ℕ) := by
    simpa [pow_one] using (summable_ramanujanPhi_term 1 2 hq).norm
  have hre13 : (ramanujanPhi 1 3 (1 / 2 : ℂ)).re = ∑' n : ℕ+,
      (n : ℝ) * (ArithmeticFunction.sigma 2 n : ℝ) * (1 / 2 : ℝ) ^ (n : ℕ) := by
    rw [ramanujanPhi_apply, Complex.re_tsum (summable_ramanujanPhi_term 1 3 hq)]
    refine tsum_congr fun n ↦ ?_
    have hcast : ((n : ℂ) ^ 1 * (ArithmeticFunction.sigma (3 - 1) n : ℂ) *
        (1 / 2 : ℂ) ^ (n : ℕ)) =
        (((n : ℝ) * (ArithmeticFunction.sigma 2 n : ℝ) *
          (1 / 2 : ℝ) ^ (n : ℕ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_re]
  have hre12 : (ramanujanPhi 1 2 (1 / 2 : ℂ)).re = ∑' n : ℕ+,
      (n : ℝ) * (ArithmeticFunction.sigma 1 n : ℝ) * (1 / 2 : ℝ) ^ (n : ℕ) := by
    rw [ramanujanPhi_apply, Complex.re_tsum (summable_ramanujanPhi_term 1 2 hq)]
    refine tsum_congr fun n ↦ ?_
    have hcast : ((n : ℂ) ^ 1 * (ArithmeticFunction.sigma (2 - 1) n : ℂ) *
        (1 / 2 : ℂ) ^ (n : ℕ)) =
        (((n : ℝ) * (ArithmeticFunction.sigma 1 n : ℝ) *
          (1 / 2 : ℝ) ^ (n : ℕ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_re]
  rw [hre13, hre12] at hre
  have hdiff : ∑' n : ℕ+, ((n : ℝ) * (ArithmeticFunction.sigma 2 n : ℝ) * (1 / 2 : ℝ) ^ (n : ℕ) -
      (n : ℝ) * (ArithmeticFunction.sigma 1 n : ℝ) * (1 / 2 : ℝ) ^ (n : ℕ)) = 0 := by
    rw [hs13.tsum_sub hs12, hre, sub_self]
  have hnonneg : ∀ n : ℕ+, 0 ≤
      (n : ℝ) * (ArithmeticFunction.sigma 2 n : ℝ) * (1 / 2 : ℝ) ^ (n : ℕ) -
        (n : ℝ) * (ArithmeticFunction.sigma 1 n : ℝ) * (1 / 2 : ℝ) ^ (n : ℕ) := by
    intro n
    have hsig : ArithmeticFunction.sigma 1 n ≤ ArithmeticFunction.sigma 2 n := by
      simp only [ArithmeticFunction.sigma_apply]
      refine Finset.sum_le_sum fun d hd ↦ ?_
      have hdpos : 1 ≤ d := Nat.pos_of_mem_divisors hd
      nlinarith
    have hsigR : (ArithmeticFunction.sigma 1 n : ℝ) ≤ (ArithmeticFunction.sigma 2 n : ℝ) :=
      Nat.cast_le.mpr hsig
    have hcoeff : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (n : ℕ) := by positivity
    nlinarith
  have hle := (hs13.sub hs12).le_tsum ⟨2, by decide⟩ fun n _ ↦ hnonneg n
  have hs22 : ArithmeticFunction.sigma 2 2 = 5 := by decide
  have hs12_val : ArithmeticFunction.sigma 1 2 = 3 := by decide
  rw [hdiff] at hle
  simp only [PNat.mk_coe, hs22, hs12_val] at hle
  norm_num at hle

/-- Counterexample refuting the unshifted definition
$(q \frac{d}{dq})^r \sum_{n \ge 1} \widetilde{\sigma}_s(n) q^n$ in `main.tex:1850` against
$32 \widetilde{\Phi}_{1,2}(q) = \mathcal{P}(q)^2 - \mathcal{Q}(q)$ (`main.tex:1861`) at
$(r, s) = (1, 2)$. -/
theorem unshifted_altRamanujanPhi_counterexample :
    ∃ q : ℂ, ‖q‖ < 1 ∧
      32 * (q * deriv (fun z : ℂ ↦
        ∑' n : ℕ+, (altSigma 2 n : ℂ) * z ^ (n : ℕ)) q) ≠
        hahnP q ^ 2 - hahnQ q := by
  set q : ℂ := (1 / 2048 : ℂ)
  have hq : ‖q‖ < 1 := by norm_num [q]
  refine ⟨q, hq, ?_⟩
  have hfn : (fun z : ℂ ↦ ∑' n : ℕ+, (altSigma 2 n : ℂ) * z ^ (n : ℕ)) =
      altRamanujanPhi 0 2 := by
    ext z; simp [altRamanujanPhi_apply]
  have hderiv := mul_deriv_altRamanujanPhi 0 2 hq
  simp only [Nat.reduceAdd] at hderiv
  rw [hfn, hderiv, ← altRamanujanPhi_one_two hq]
  intro heq
  have hphi : altRamanujanPhi 1 3 q = altRamanujanPhi 1 2 q := by
    linear_combination (1 / 32 : ℂ) * heq
  set f : ℕ+ → ℂ := fun n ↦
    (n : ℂ) * ((altSigma 2 n : ℂ) - (altSigma 1 n : ℂ)) * q ^ (n : ℕ)
  have hf_sum : Summable f := by
    have hs13 := summable_altRamanujanPhi_term 1 3 hq
    have hs12 := summable_altRamanujanPhi_term 1 2 hq
    convert hs13.sub hs12 using 1
    ext n; simp [f]; ring
  have htsum_zero : (∑' n : ℕ+, f n) = 0 := by
    have hs13 := summable_altRamanujanPhi_term 1 3 hq
    have hs12 := summable_altRamanujanPhi_term 1 2 hq
    have hsub := hs13.tsum_sub hs12
    have hcongr : (∑' n : ℕ+, f n) = (∑' n : ℕ+,
        ((n : ℂ) ^ 1 * (altSigma (3 - 1) n : ℂ) * q ^ (n : ℕ) -
          (n : ℂ) ^ 1 * (altSigma (2 - 1) n : ℂ) * q ^ (n : ℕ))) := by
      refine tsum_congr fun n ↦ ?_
      simp [f]; ring
    rw [hcongr, hsub, ← altRamanujanPhi_apply, ← altRamanujanPhi_apply, hphi, sub_self]
  set n₁ : ℕ+ := ⟨1, by decide⟩
  set n₂ : ℕ+ := ⟨2, by decide⟩
  have hn12 : n₁ ≠ n₂ := by
    intro h
    have hv := congrArg PNat.val h
    norm_num [n₁, n₂] at hv
  have hf1 : f n₁ = 0 := by
    have ha2 : altSigma 2 1 = 1 := by simp [altSigma_def]
    have ha1 : altSigma 1 1 = 1 := by simp [altSigma_def]
    simp [f, n₁, ha2, ha1]
  have hf2 : f n₂ = (-1 / 1048576 : ℂ) := by
    have ha2 : altSigma 2 2 = -3 := by rw [altSigma_eq_sigma_sub]; decide
    have ha1 : altSigma 1 2 = -1 := by rw [altSigma_eq_sigma_sub]; decide
    simp [f, n₂, q, ha2, ha1]; norm_num
  have hsplit1 := hf_sum.tsum_eq_add_tsum_ite n₁
  have hf_sum2 : Summable (fun n : ℕ+ ↦ if n = n₁ then (0 : ℂ) else f n) :=
    summable_erase hf_sum n₁
  have hsplit2 := hf_sum2.tsum_eq_add_tsum_ite n₂
  have hif : (if n₂ = n₁ then (0 : ℂ) else f n₂) = f n₂ := by
    split_ifs with h
    · exact False.elim (hn12 h.symm)
    · rfl
  rw [hif] at hsplit2
  rw [htsum_zero, hf1, zero_add] at hsplit1
  rw [hsplit2, hf2] at hsplit1
  set tail : ℕ+ → ℂ := fun n ↦ if n = n₂ then 0 else if n = n₁ then 0 else f n
  have htail_sum : Summable tail := summable_erase hf_sum2 n₂
  have hbound : ∀ n : ℕ+, ‖tail n‖ ≤
      if (n : ℕ) ≤ 2 then (0 : ℝ) else (1 / 128 : ℝ) ^ (n : ℕ) := by
    intro n
    by_cases hn2 : n = n₂
    · subst hn2; simp [tail, n₂]
    · by_cases hn1 : n = n₁
      · subst hn1; simp [tail, n₁]
      · have hn1_nat : (n : ℕ) ≠ 1 := fun h ↦ hn1 (Subtype.ext h)
        have hn2_nat : (n : ℕ) ≠ 2 := fun h ↦ hn2 (Subtype.ext h)
        have hnpos := n.pos
        have hn3 : ¬ (n : ℕ) ≤ 2 := by omega
        have htail_val : tail n = f n := by simp [tail, hn1, hn2]
        have hif3 : (if (n : ℕ) ≤ 2 then (0 : ℝ) else (1 / 128 : ℝ) ^ (n : ℕ)) =
            (1 / 128 : ℝ) ^ (n : ℕ) :=
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hn3 h))
        rw [htail_val, hif3]
        have ha2 := norm_altSigma_le 2 n
        have ha1 := norm_altSigma_le 1 n
        have hn1_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
        have hdiff_norm : ‖(altSigma 2 n : ℂ) - (altSigma 1 n : ℂ)‖ ≤ 2 * (n : ℝ) ^ 3 := by
          have hp23 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ hn1_real (by decide)
          calc ‖(altSigma 2 n : ℂ) - (altSigma 1 n : ℂ)‖
              ≤ ‖(altSigma 2 n : ℂ)‖ + ‖(altSigma 1 n : ℂ)‖ := norm_sub_le _ _
            _ ≤ (n : ℝ) ^ 3 + (n : ℝ) ^ 2 := add_le_add ha2 ha1
            _ ≤ (n : ℝ) ^ 3 + (n : ℝ) ^ 3 := add_le_add_right hp23 _
            _ = 2 * (n : ℝ) ^ 3 := by ring
        have hpow_le : ∀ m : ℕ, 1 ≤ m → 2 * (m : ℝ) ^ 4 ≤ (16 : ℝ) ^ m := by
          intro m hm
          induction m with
          | zero => omega
          | succ k ih =>
            rcases Nat.eq_or_lt_of_le hm with h1 | hk
            · rw [← h1]; norm_num
            · have hk1 : 1 ≤ k := by omega
              have hkR : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
              have hstep : (k + 1 : ℝ) ^ 4 ≤ 16 * (k : ℝ) ^ 4 := by
                have hk2 : (k + 1 : ℝ) ≤ 2 * (k : ℝ) := by linarith
                calc (k + 1 : ℝ) ^ 4 ≤ (2 * (k : ℝ)) ^ 4 :=
                      pow_le_pow_left₀ (by positivity) hk2 4
                  _ = 16 * (k : ℝ) ^ 4 := by ring
              calc 2 * ((k + 1 : ℕ) : ℝ) ^ 4
                  = 2 * (k + 1 : ℝ) ^ 4 := by push_cast; ring
                _ ≤ 16 * (2 * (k : ℝ) ^ 4) := by linarith
                _ ≤ 16 * (16 : ℝ) ^ k := by gcongr; exact ih hk1
                _ = (16 : ℝ) ^ (k + 1) := by ring
        calc ‖f n‖
            = (n : ℝ) * ‖(altSigma 2 n : ℂ) - (altSigma 1 n : ℂ)‖ *
                (1 / 2048 : ℝ) ^ (n : ℕ) := by
              simp [f, q, norm_pow]
          _ ≤ (n : ℝ) * (2 * (n : ℝ) ^ 3) * (1 / 2048 : ℝ) ^ (n : ℕ) := by
              gcongr
          _ = (2 * (n : ℝ) ^ 4) * (1 / 2048 : ℝ) ^ (n : ℕ) := by ring
          _ ≤ (16 : ℝ) ^ (n : ℕ) * (1 / 2048 : ℝ) ^ (n : ℕ) := by
              gcongr; exact hpow_le n n.pos
          _ = (1 / 128 : ℝ) ^ (n : ℕ) := by rw [← mul_pow]; norm_num
  have hgeom : Summable fun n : ℕ+ ↦ if (n : ℕ) ≤ 2 then (0 : ℝ) else (1 / 128 : ℝ) ^ (n : ℕ) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
      (summable_pnat_geom (by norm_num) (by norm_num : (1 / 128 : ℝ) < 1))
    split_ifs
    · positivity
    · rfl
  have htail_norm : ‖∑' n : ℕ+, tail n‖ ≤
      ∑' n : ℕ+, if (n : ℕ) ≤ 2 then (0 : ℝ) else (1 / 128 : ℝ) ^ (n : ℕ) := by
    calc ‖∑' n : ℕ+, tail n‖
        ≤ ∑' n : ℕ+, ‖tail n‖ := norm_tsum_le_tsum_norm htail_sum.norm
      _ ≤ ∑' n : ℕ+, if (n : ℕ) ≤ 2 then (0 : ℝ) else (1 / 128 : ℝ) ^ (n : ℕ) :=
          htail_sum.norm.tsum_le_tsum hbound hgeom
  have hgeom_val : (∑' n : ℕ+, if (n : ℕ) ≤ 2 then (0 : ℝ) else (1 / 128 : ℝ) ^ (n : ℕ)) =
      1 / 2080768 := by
    have hfull : Summable fun n : ℕ+ ↦ (1 / 128 : ℝ) ^ (n : ℕ) :=
      summable_pnat_geom (by norm_num) (by norm_num)
    have hnat : (∑' n : ℕ+, (1 / 128 : ℝ) ^ (n : ℕ)) = ∑' k : ℕ, (1 / 128 : ℝ) ^ (k + 1) := by
      rw [← pnatSuccEquiv.tsum_eq (fun n : ℕ+ ↦ (1 / 128 : ℝ) ^ (n : ℕ))]
      exact tsum_congr fun k ↦ congrArg (fun m : ℕ ↦ (1 / 128 : ℝ) ^ m) (coe_pnatSuccEquiv k)
    have hnat_val : (∑' k : ℕ, (1 / 128 : ℝ) ^ (k + 1)) = 1 / 127 := by
      have hmul : (∑' k : ℕ, (1 / 128 : ℝ) ^ (k + 1)) =
          (∑' k : ℕ, (1 / 128 : ℝ) ^ k) * (1 / 128) := by
        rw [← (summable_geometric_of_lt_one (by norm_num)
          (by norm_num : (1 / 128 : ℝ) < 1)).tsum_mul_right]
        exact tsum_congr fun k ↦ pow_succ _ _
      rw [hmul, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    have hs1 := hfull.tsum_eq_add_tsum_ite n₁
    have hfull2 := summable_erase hfull n₁
    have hs2 := hfull2.tsum_eq_add_tsum_ite n₂
    have hif2 : (if n₂ = n₁ then (0 : ℝ) else (1 / 128 : ℝ) ^ (n₂ : ℕ)) =
        (1 / 128 : ℝ) ^ (n₂ : ℕ) := by
      split_ifs with h
      · exact False.elim (hn12 h.symm)
      · rfl
    rw [hif2] at hs2
    have hcongr : (∑' n : ℕ+, if n = n₂ then (0 : ℝ) else
          if n = n₁ then (0 : ℝ) else (1 / 128 : ℝ) ^ (n : ℕ)) =
        ∑' n : ℕ+, if (n : ℕ) ≤ 2 then (0 : ℝ) else (1 / 128 : ℝ) ^ (n : ℕ) := by
      refine tsum_congr fun n ↦ ?_
      have hpos := n.pos
      by_cases h1 : n = n₁
      · subst h1; simp [n₁]
      · by_cases h2 : n = n₂
        · subst h2; simp [n₂]
        · have hn1' : (n : ℕ) ≠ 1 := fun h ↦ h1 (Subtype.ext h)
          have hn2' : (n : ℕ) ≠ 2 := fun h ↦ h2 (Subtype.ext h)
          have hn3 : ¬ (n : ℕ) ≤ 2 := by omega
          simp [h1, h2, hn3]
    simp only [n₁, n₂, PNat.mk_coe, pow_one, pow_two] at hs1 hs2
    linarith
  have hsum_eq : (∑' n : ℕ+, tail n) = (1 / 1048576 : ℂ) := by
    calc (∑' n : ℕ+, tail n)
        = (-1 / 1048576 : ℂ) + (∑' n : ℕ+, tail n) - (-1 / 1048576 : ℂ) := by ring
      _ = 0 - (-1 / 1048576 : ℂ) := by rw [← hsplit1]
      _ = (1 / 1048576 : ℂ) := by norm_num
  have hnorm_eq : ‖∑' n : ℕ+, tail n‖ = 1 / 1048576 := by
    rw [hsum_eq]; norm_num
  linarith

/-- Counterexample showing that the literal parity condition "$r + s$ is even" in Theorem
`\label{tr}` (`main.tex:1872-1878`) fails at $(r, s) = (0, 2)$: no weighted-homogeneous polynomial
of weight $0 + 2 + 1 = 3$ in $(\mathcal{P}, \mathcal{E}, \mathcal{Q}, \mathcal{R})$ can equal
$\widetilde{\Phi}_{0,2}(q)$ on $\lVert q \rVert < 1$. -/
theorem altRamanujanPhi_even_sum_not_weightedHomogeneous :
    ¬ ∃ K : MvPolynomial (Fin 4) ℚ,
      MvPolynomial.IsWeightedHomogeneous (![2, 2, 4, 6] : Fin 4 → ℕ) K (0 + 2 + 1) ∧
      ∀ q : ℂ, ‖q‖ < 1 →
        altRamanujanPhi 0 2 q =
          MvPolynomial.aeval ![hahnP q, hahnE q, hahnQ q, hahnR q] K := by
  rintro ⟨K, hKwh, hKeval⟩
  have hK0 : K = 0 := by
    ext e
    by_cases hc : K.coeff e = 0
    · simp [hc]
    · have hw := hKwh hc
      simp only [Finsupp.weight_eq_sum, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, smul_eq_mul] at hw
      change (e 0 : ℕ) * 2 + (e 1 : ℕ) * 2 + (e 2 : ℕ) * 4 + (e 3 : ℕ) * 6 = 3 at hw
      omega
  subst hK0
  set q : ℂ := (1 / 32 : ℂ)
  have hq : ‖q‖ < 1 := by norm_num [q]
  have hval := hKeval q hq
  simp only [map_zero] at hval
  have hs02 : Summable fun n : ℕ+ ↦ (altSigma 2 n : ℂ) * q ^ (n : ℕ) := by
    simpa [pow_one] using summable_altRamanujanPhi_term 0 2 hq
  set n₁ : ℕ+ := ⟨1, by decide⟩
  have hsplit := hs02.tsum_eq_add_tsum_ite n₁
  have h1 : (altSigma 2 n₁ : ℂ) * q ^ (n₁ : ℕ) = (1 / 32 : ℂ) := by
    have ha1 : altSigma 2 1 = 1 := by simp [altSigma_def]
    simp [n₁, q, ha1]
  have hphi_eq : altRamanujanPhi 0 2 q = ∑' n : ℕ+, (altSigma 2 n : ℂ) * q ^ (n : ℕ) := by
    simp [altRamanujanPhi_apply]
  rw [← hphi_eq, hval, h1] at hsplit
  set tail : ℕ+ → ℂ := fun n ↦ if n = n₁ then 0 else (altSigma 2 n : ℂ) * q ^ (n : ℕ)
  have htail_sum : Summable tail := summable_erase hs02 n₁
  have hbound' : ∀ n : ℕ+, ‖tail n‖ ≤ if n = n₁ then (0 : ℝ) else (1 / 8 : ℝ) ^ (n : ℕ) := by
    intro n
    split_ifs with hn
    · simp [tail, hn]
    · have hn2 : 2 ≤ (n : ℕ) := by
        have := n.pos
        have : (n : ℕ) ≠ 1 := fun h ↦ hn (Subtype.ext h)
        omega
      have ha2 := norm_altSigma_le 2 n
      have hpow_le : ∀ m : ℕ, 2 ≤ m → (m : ℝ) ^ 3 ≤ (4 : ℝ) ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ k ih =>
          rcases Nat.eq_or_lt_of_le hm with h2 | hk
          · rw [← h2]; norm_num
          · have hk2 : 2 ≤ k := by omega
            have hstep : (k + 1 : ℝ) ^ 3 ≤ 4 * (k : ℝ) ^ 3 := by
              have hkR : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2
              have hdiff : 4 * (k : ℝ) ^ 3 - (k + 1 : ℝ) ^ 3 =
                  (k - 2) * (3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 3) + 5 := by ring
              have h1 : 0 ≤ (k : ℝ) - 2 := by linarith
              have h2 : 0 ≤ 3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 3 := by positivity
              nlinarith
            calc ((k + 1 : ℕ) : ℝ) ^ 3 = (k + 1 : ℝ) ^ 3 := by push_cast; norm_num
              _ ≤ 4 * (k : ℝ) ^ 3 := hstep
              _ ≤ 4 * (4 : ℝ) ^ k := by gcongr; exact ih hk2
              _ = (4 : ℝ) ^ (k + 1) := by ring
      have htail_val : tail n = (altSigma 2 n : ℂ) * q ^ (n : ℕ) := by
        simp [tail, hn]
      rw [htail_val]
      calc ‖(altSigma 2 n : ℂ) * q ^ (n : ℕ)‖
          = ‖(altSigma 2 n : ℂ)‖ * (1 / 32 : ℝ) ^ (n : ℕ) := by
            simp [q, norm_pow]
        _ ≤ (n : ℝ) ^ 3 * (1 / 32 : ℝ) ^ (n : ℕ) := by gcongr
        _ ≤ (4 : ℝ) ^ (n : ℕ) * (1 / 32 : ℝ) ^ (n : ℕ) := by gcongr; exact hpow_le n hn2
        _ = (1 / 8 : ℝ) ^ (n : ℕ) := by rw [← mul_pow]; norm_num
  have hgeom : Summable fun n : ℕ+ ↦ if n = n₁ then (0 : ℝ) else (1 / 8 : ℝ) ^ (n : ℕ) :=
    summable_erase (summable_pnat_geom (by norm_num) (by norm_num)) n₁
  have htail_norm : ‖∑' n : ℕ+, tail n‖ ≤
      ∑' n : ℕ+, if n = n₁ then (0 : ℝ) else (1 / 8 : ℝ) ^ (n : ℕ) := by
    calc ‖∑' n : ℕ+, tail n‖ ≤ ∑' n : ℕ+, ‖tail n‖ := norm_tsum_le_tsum_norm htail_sum.norm
      _ ≤ ∑' n : ℕ+, if n = n₁ then (0 : ℝ) else (1 / 8 : ℝ) ^ (n : ℕ) :=
          htail_sum.norm.tsum_le_tsum hbound' hgeom
  have hgeom_val : (∑' n : ℕ+, if n = n₁ then (0 : ℝ) else (1 / 8 : ℝ) ^ (n : ℕ)) = 1 / 56 := by
    have hfull : Summable fun n : ℕ+ ↦ (1 / 8 : ℝ) ^ (n : ℕ) :=
      summable_pnat_geom (by norm_num) (by norm_num)
    have hsp := hfull.tsum_eq_add_tsum_ite n₁
    have hnat : (∑' n : ℕ+, (1 / 8 : ℝ) ^ (n : ℕ)) = ∑' k : ℕ, (1 / 8 : ℝ) ^ (k + 1) := by
      rw [← pnatSuccEquiv.tsum_eq (fun n : ℕ+ ↦ (1 / 8 : ℝ) ^ (n : ℕ))]
      refine tsum_congr fun k ↦ ?_
      exact congrArg (fun m : ℕ ↦ (1 / 8 : ℝ) ^ m) (coe_pnatSuccEquiv k)
    have hnat_val : (∑' k : ℕ, (1 / 8 : ℝ) ^ (k + 1)) = 1 / 7 := by
      have hmul : (∑' k : ℕ, (1 / 8 : ℝ) ^ (k + 1)) = (∑' k : ℕ, (1 / 8 : ℝ) ^ k) * (1 / 8) := by
        rw [← (summable_geometric_of_lt_one (by norm_num) (by norm_num)).tsum_mul_right]
        refine tsum_congr fun k ↦ ?_; rw [pow_succ]
      rw [hmul, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    simp only [n₁, PNat.mk_coe, pow_one] at hsp
    linarith
  have hsum_eq : (∑' n : ℕ+, tail n) = -(1 / 32 : ℂ) := by
    calc (∑' n : ℕ+, tail n)
        = (1 / 32 : ℂ) + (∑' n : ℕ+, tail n) - (1 / 32 : ℂ) := by ring
      _ = 0 - (1 / 32 : ℂ) := by rw [← hsplit]
      _ = -(1 / 32 : ℂ) := by norm_num
  have hnorm_eq : ‖∑' n : ℕ+, tail n‖ = 1 / 32 := by rw [hsum_eq]; norm_num
  linarith

/-- Counterexample showing that the literal parity condition "$r + s$ is even" in Theorem
`\label{tr}` (`main.tex:1872-1878`) also fails within $1 \le r \le s$ at $(r, s) = (1, 1)$:
no weighted-homogeneous polynomial of weight $1 + 1 + 1 = 3$ in
$(\mathcal{P}, \mathcal{E}, \mathcal{Q}, \mathcal{R})$ can equal $\widetilde{\Phi}_{1,1}(q)$ on
$\lVert q \rVert < 1$. -/
theorem altRamanujanPhi_one_one_not_weightedHomogeneous :
    ¬ ∃ K : MvPolynomial (Fin 4) ℚ,
      MvPolynomial.IsWeightedHomogeneous (![2, 2, 4, 6] : Fin 4 → ℕ) K (1 + 1 + 1) ∧
      ∀ q : ℂ, ‖q‖ < 1 →
        altRamanujanPhi 1 1 q =
          MvPolynomial.aeval ![hahnP q, hahnE q, hahnQ q, hahnR q] K := by
  rintro ⟨K, hKwh, hKeval⟩
  have hK0 : K = 0 := by
    ext e
    by_cases hc : K.coeff e = 0
    · simp [hc]
    · have hw := hKwh hc
      simp only [Finsupp.weight_eq_sum, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, smul_eq_mul] at hw
      change (e 0 : ℕ) * 2 + (e 1 : ℕ) * 2 + (e 2 : ℕ) * 4 + (e 3 : ℕ) * 6 = 3 at hw
      omega
  subst hK0
  set q : ℂ := (1 / 32 : ℂ)
  have hq : ‖q‖ < 1 := by norm_num [q]
  have hval := hKeval q hq
  simp only [map_zero] at hval
  have hs11 : Summable fun n : ℕ+ ↦ (n : ℂ) * (altSigma 0 n : ℂ) * q ^ (n : ℕ) := by
    simpa [pow_one] using summable_altRamanujanPhi_term 1 1 hq
  set n₁ : ℕ+ := ⟨1, by decide⟩
  have hsplit := hs11.tsum_eq_add_tsum_ite n₁
  have h1 : (n₁ : ℂ) * (altSigma 0 n₁ : ℂ) * q ^ (n₁ : ℕ) = (1 / 32 : ℂ) := by
    have ha1 : altSigma 0 1 = 1 := by simp [altSigma_def]
    simp [n₁, q, ha1]
  have hphi_eq : altRamanujanPhi 1 1 q =
      ∑' n : ℕ+, (n : ℂ) * (altSigma 0 n : ℂ) * q ^ (n : ℕ) := by
    simp [altRamanujanPhi_apply]
  rw [← hphi_eq, hval, h1] at hsplit
  set tail : ℕ+ → ℂ := fun n ↦ if n = n₁ then 0 else (n : ℂ) * (altSigma 0 n : ℂ) * q ^ (n : ℕ)
  have htail_sum : Summable tail := summable_erase hs11 n₁
  have hbound : ∀ n : ℕ+, ‖tail n‖ ≤ if n = n₁ then (0 : ℝ) else (1 / 8 : ℝ) ^ (n : ℕ) := by
    intro n
    split_ifs with hn
    · simp [tail, hn]
    · have hn2 : 2 ≤ (n : ℕ) := by
        have := n.pos
        have : (n : ℕ) ≠ 1 := fun h ↦ hn (Subtype.ext h)
        omega
      have ha0 : ‖(altSigma 0 n : ℂ)‖ ≤ (n : ℝ) := by
        simpa [pow_one] using norm_altSigma_le 0 n
      have hpow_le : ∀ m : ℕ, 2 ≤ m → (m : ℝ) ^ 2 ≤ (4 : ℝ) ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ k ih =>
          rcases Nat.eq_or_lt_of_le hm with h2 | hk
          · rw [← h2]; norm_num
          · have hk2 : 2 ≤ k := by omega
            have hstep : (k + 1 : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by
              have hkR : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2
              nlinarith
            calc ((k + 1 : ℕ) : ℝ) ^ 2 = (k + 1 : ℝ) ^ 2 := by push_cast; norm_num
              _ ≤ 4 * (k : ℝ) ^ 2 := hstep
              _ ≤ 4 * (4 : ℝ) ^ k := by gcongr; exact ih hk2
              _ = (4 : ℝ) ^ (k + 1) := by ring
      have htail_val : tail n = (n : ℂ) * (altSigma 0 n : ℂ) * q ^ (n : ℕ) := by
        simp [tail, hn]
      rw [htail_val]
      calc ‖(n : ℂ) * (altSigma 0 n : ℂ) * q ^ (n : ℕ)‖
          = (n : ℝ) * ‖(altSigma 0 n : ℂ)‖ * (1 / 32 : ℝ) ^ (n : ℕ) := by
            simp [q, norm_pow]
        _ ≤ (n : ℝ) * (n : ℝ) * (1 / 32 : ℝ) ^ (n : ℕ) := by gcongr
        _ = (n : ℝ) ^ 2 * (1 / 32 : ℝ) ^ (n : ℕ) := by ring
        _ ≤ (4 : ℝ) ^ (n : ℕ) * (1 / 32 : ℝ) ^ (n : ℕ) := by gcongr; exact hpow_le n hn2
        _ = (1 / 8 : ℝ) ^ (n : ℕ) := by rw [← mul_pow]; norm_num
  have hgeom : Summable fun n : ℕ+ ↦ if n = n₁ then (0 : ℝ) else (1 / 8 : ℝ) ^ (n : ℕ) :=
    summable_erase (summable_pnat_geom (by norm_num) (by norm_num)) n₁
  have htail_norm : ‖∑' n : ℕ+, tail n‖ ≤
      ∑' n : ℕ+, if n = n₁ then (0 : ℝ) else (1 / 8 : ℝ) ^ (n : ℕ) := by
    calc ‖∑' n : ℕ+, tail n‖ ≤ ∑' n : ℕ+, ‖tail n‖ := norm_tsum_le_tsum_norm htail_sum.norm
      _ ≤ ∑' n : ℕ+, if n = n₁ then (0 : ℝ) else (1 / 8 : ℝ) ^ (n : ℕ) :=
          htail_sum.norm.tsum_le_tsum hbound hgeom
  have hgeom_val : (∑' n : ℕ+, if n = n₁ then (0 : ℝ) else (1 / 8 : ℝ) ^ (n : ℕ)) = 1 / 56 := by
    have hfull : Summable fun n : ℕ+ ↦ (1 / 8 : ℝ) ^ (n : ℕ) :=
      summable_pnat_geom (by norm_num) (by norm_num)
    have hsp := hfull.tsum_eq_add_tsum_ite n₁
    have hnat : (∑' n : ℕ+, (1 / 8 : ℝ) ^ (n : ℕ)) = ∑' k : ℕ, (1 / 8 : ℝ) ^ (k + 1) := by
      rw [← pnatSuccEquiv.tsum_eq (fun n : ℕ+ ↦ (1 / 8 : ℝ) ^ (n : ℕ))]
      refine tsum_congr fun k ↦ ?_
      exact congrArg (fun m : ℕ ↦ (1 / 8 : ℝ) ^ m) (coe_pnatSuccEquiv k)
    have hnat_val : (∑' k : ℕ, (1 / 8 : ℝ) ^ (k + 1)) = 1 / 7 := by
      have hmul : (∑' k : ℕ, (1 / 8 : ℝ) ^ (k + 1)) = (∑' k : ℕ, (1 / 8 : ℝ) ^ k) * (1 / 8) := by
        rw [← (summable_geometric_of_lt_one (by norm_num) (by norm_num)).tsum_mul_right]
        refine tsum_congr fun k ↦ ?_; rw [pow_succ]
      rw [hmul, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    simp only [n₁, PNat.mk_coe, pow_one] at hsp
    linarith
  have hsum_eq : (∑' n : ℕ+, tail n) = -(1 / 32 : ℂ) := by
    calc (∑' n : ℕ+, tail n)
        = (1 / 32 : ℂ) + (∑' n : ℕ+, tail n) - (1 / 32 : ℂ) := by ring
      _ = 0 - (1 / 32 : ℂ) := by rw [← hsplit]
      _ = -(1 / 32 : ℂ) := by norm_num
  have hnorm_eq : ‖∑' n : ℕ+, tail n‖ = 1 / 32 := by rw [hsum_eq]; norm_num
  linarith

/-- Counterexample showing that the literal lower bound $r \ge 0$ for weighted-homogeneous
polynomiality in Theorem `\label{tr}` (`main.tex:1872-1878`) fails at $(r, s) = (0, 1)$:
$\widetilde{\Phi}_{0,1}(q) = (\mathcal{P}(q) - 1) / 8$ cannot equal a weighted-homogeneous
polynomial of weight $0 + 1 + 1 = 2$ in $(\mathcal{P}, \mathcal{E}, \mathcal{Q}, \mathcal{R})$. -/
theorem altRamanujanPhi_zero_one_not_weightedHomogeneous :
    ¬ ∃ K : MvPolynomial (Fin 4) ℚ,
      MvPolynomial.IsWeightedHomogeneous (![2, 2, 4, 6] : Fin 4 → ℕ) K (0 + 1 + 1) ∧
      ∀ q : ℂ, ‖q‖ < 1 →
        altRamanujanPhi 0 1 q =
          MvPolynomial.aeval ![hahnP q, hahnE q, hahnQ q, hahnR q] K := by
  rintro ⟨K, hKwh, hKeval⟩
  have hKeq : K = MvPolynomial.C (K.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 +
      MvPolynomial.C (K.coeff (Finsupp.single 1 1)) * MvPolynomial.X 1 := by
    ext e
    have hne : (Finsupp.single (1 : Fin 4) 1 : Fin 4 →₀ ℕ) ≠ Finsupp.single 0 1 := by
      intro h; simpa using DFunLike.congr_fun h 0
    rw [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      MvPolynomial.coeff_X]
    by_cases he0 : e = Finsupp.single 0 1
    · subst he0
      simp [hne]
    · by_cases he1 : e = Finsupp.single 1 1
      · subst he1
        simp [Ne.symm hne]
      · have hzero : K.coeff e = 0 := by
          by_contra hc
          have hw := hKwh hc
          simp only [Finsupp.weight_eq_sum, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, smul_eq_mul] at hw
          change (e 0 : ℕ) * 2 + (e 1 : ℕ) * 2 + (e 2 : ℕ) * 4 + (e 3 : ℕ) * 6 = 2 at hw
          have he2 : e 2 = 0 := by omega
          have he3 : e 3 = 0 := by omega
          have hsum01 : e 0 + e 1 = 1 := by omega
          rcases Nat.eq_zero_or_pos (e 0) with h0 | h0
          · have h1 : e 1 = 1 := by omega
            exact he1 (by ext i; fin_cases i <;> simp [h0, h1, he2, he3])
          · have h0' : e 0 = 1 := by omega
            have h1 : e 1 = 0 := by omega
            exact he0 (by ext i; fin_cases i <;> simp [h0', h1, he2, he3])
        simp [hzero, Ne.symm he0, Ne.symm he1]
  have hq : ‖(-Real.exp (-Real.pi) : ℂ)‖ < 1 := by
    rw [norm_neg, Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    linarith [Real.pi_pos]
  have hval := hKeval (-Real.exp (-Real.pi) : ℂ) hq
  obtain ⟨hP, _, hE, _⟩ := hahnPEQR_neg_exp_neg_pi
  obtain ⟨hphi, _, _, _⟩ := altRamanujanPhi_cor_t5
  rw [hKeq, map_add, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X] at hval
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hP, hE, mul_zero, add_zero] at hval
  rw [hphi] at hval
  set c₀ : ℚ := K.coeff (Finsupp.single 0 1)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpiC : (Real.pi : ℂ) = ((2 - 16 * c₀ : ℚ) : ℂ) := by
    have hmul : (1 / (4 * (Real.pi : ℂ)) - 1 / 8) * (8 * (Real.pi : ℂ)) =
        ((c₀ : ℂ) * (2 / (Real.pi : ℂ))) * (8 * (Real.pi : ℂ)) :=
      congrArg (· * (8 * (Real.pi : ℂ))) hval
    have hlin : (2 : ℂ) - (Real.pi : ℂ) = 16 * (c₀ : ℂ) := by
      calc (2 : ℂ) - (Real.pi : ℂ)
          = (1 / (4 * (Real.pi : ℂ)) - 1 / 8) * (8 * (Real.pi : ℂ)) := by
            field_simp [hpi_ne]; ring
        _ = ((c₀ : ℂ) * (2 / (Real.pi : ℂ))) * (8 * (Real.pi : ℂ)) := hmul
        _ = 16 * (c₀ : ℂ) := by field_simp [hpi_ne]; ring
    push_cast
    linear_combination -hlin
  have hpiR : Real.pi = ((2 - 16 * c₀ : ℚ) : ℝ) :=
    Complex.ofReal_injective (by simpa using hpiC)
  exact irrational_pi.ne_rat (2 - 16 * c₀) hpiR

/-- Counterexample refuting the omitted $-4$ factor in $Q(-e^{-\pi}) = 3\pi^2 / (4 \Gamma(3/4)^8)$
in the proof of Corollary `\label{t5}` (`main.tex:1942`), repaired in
`Papers.«arxiv-2304.13978».ramanujanQ_neg_exp_neg_pi`. -/
theorem ramanujanQ_neg_exp_neg_pi_ne :
    ramanujanQ (-Real.exp (-Real.pi) : ℂ) ≠
      3 * (Real.pi : ℂ) ^ 2 / (4 * (Real.Gamma (3 / 4 : ℝ) : ℂ) ^ 8) := by
  rw [ramanujanQ_neg_exp_neg_pi.2]
  intro heq
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hG : (Real.Gamma (3 / 4 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hnum : (-12 : ℂ) = 3 := by
    calc (-12 : ℂ) = (-3 * (Real.pi : ℂ) ^ 2 / (Real.Gamma (3 / 4 : ℝ) : ℂ) ^ 8) *
            (4 * (Real.Gamma (3 / 4 : ℝ) : ℂ) ^ 8 / (Real.pi : ℂ) ^ 2) := by
          field_simp [hpi, hG]; norm_num
      _ = (3 * (Real.pi : ℂ) ^ 2 / (4 * (Real.Gamma (3 / 4 : ℝ) : ℂ) ^ 8)) *
            (4 * (Real.Gamma (3 / 4 : ℝ) : ℂ) ^ 8 / (Real.pi : ℂ) ^ 2) := by rw [heq]
      _ = 3 := by field_simp [hpi, hG]
  norm_num at hnum

end Papers.arxiv_2304_13978

end
