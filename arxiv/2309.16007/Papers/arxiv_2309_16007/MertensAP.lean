module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Muhammet Boran, John Byun, Zhangze Li, Steven J. Miller, Stephanie Reyes, "Sums of Powers of
Primes in Arithmetic Progression", arXiv:2309.16007 (v1), https://arxiv.org/abs/2309.16007v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumberTheory.Sieve.ProgressionReciprocal

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# Mertens' Theorems in Arithmetic Progressions

Self-contained formalization under standard Lean axioms of Mertens' first theorem in arithmetic
progressions (Apostol, *Introduction to Analytic Number Theory*, Theorem 7.3) and Mertens' second
theorem in arithmetic progressions (Lemma 2.1 of Boran--Byun--Li--Miller--Reyes,
`arXiv:2309.16007v1`).

## Main declarations

- `Papers.arxiv_2309_16007.sum_log_div_prime_ap_isBigO`: Mertens' first theorem in arithmetic
  progressions,
  $\sum_{p \le x,\, p \equiv n \pmod m} \frac{\log p}{p} - \frac{\log x}{\varphi(m)} = O(1)$,
  derived unconditionally via Siegel--Walfisz for `Chebyshev.thetaIntMod` and Abel summation.
- `Papers.arxiv_2309_16007.exists_sum_inv_prime_ap_bound`: quantitative Mertens' second theorem in
  arithmetic progressions, producing $B \in \mathbb{R}$ and $C > 0$ such that for all $x \ge 2$,
  $\bigl|\sum_{p \le x,\, p \equiv n \pmod m} \frac{1}{p} -
  (\frac{\log\log x}{\varphi(m)} + B)\bigr| \le \frac{C}{\log x}$.
- `Papers.arxiv_2309_16007.exists_sum_inv_prime_ap_isBigO`: asymptotic `=O[atTop]` form of
  Mertens' second theorem in arithmetic progressions (Lemma 2.1).
- `Papers.arxiv_2309_16007.exists_tendsto_sum_inv_prime_ap_sub_log_log`: limit form showing
  $\sum_{p \le x,\, p \equiv n \pmod m} \frac{1}{p} - \frac{\log\log x}{\varphi(m)} \to B$ as
  $x \to \infty$.

## Source correspondence

`main.tex` (`arXiv:2309.16007v1`, lines 420--492):
- Cited Apostol Theorem 7.3 (line 449): `Papers.arxiv_2309_16007.sum_log_div_prime_ap_isBigO`.
- Lemma 2.1: `Papers.arxiv_2309_16007.exists_sum_inv_prime_ap_bound`,
  `Papers.arxiv_2309_16007.exists_sum_inv_prime_ap_isBigO`,
  `Papers.arxiv_2309_16007.exists_tendsto_sum_inv_prime_ap_sub_log_log`.
-/

public section

open Filter Finset MeasureTheory
open scoped Topology

namespace Papers.arxiv_2309_16007

/-! ### Elementary calculus helpers for inverse and iterated-logarithm weights -/

private lemma hasDerivAt_inv_real' {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(t ^ 2)⁻¹) t := by
  simpa using (hasDerivAt_inv ht)

private lemma hasDerivAt_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x : ℝ ↦ (Real.log x)⁻¹) (-(1 / (t * (Real.log t) ^ 2))) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have h := (hasDerivAt_inv hlog).comp t (Real.hasDerivAt_log ht0)
  have heq : -(Real.log t ^ 2)⁻¹ * t⁻¹ = -(1 / (t * (Real.log t) ^ 2)) := by
    field_simp [ht0, hlog]
  exact heq ▸ h

private lemma hasDerivAt_neg_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x : ℝ ↦ -(Real.log x)⁻¹) (1 / (t * (Real.log t) ^ 2)) t := by
  have h := (hasDerivAt_inv_log ht).neg
  have heq : - -(1 / (t * (Real.log t) ^ 2)) = 1 / (t * (Real.log t) ^ 2) := neg_neg _
  exact heq ▸ h

private lemma hasDerivAt_log_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x : ℝ ↦ Real.log (Real.log x)) (1 / (t * Real.log t)) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have h := (Real.hasDerivAt_log hlog).comp t (Real.hasDerivAt_log ht0)
  have heq : (Real.log t)⁻¹ * t⁻¹ = 1 / (t * Real.log t) := by
    field_simp [ht0, hlog]
  exact heq ▸ h

private lemma tendsto_inv_log_atTop :
    Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop

private lemma tendsto_neg_inv_log_atTop :
    Tendsto (fun x : ℝ ↦ -(Real.log x)⁻¹) atTop (𝓝 0) := by
  simpa using tendsto_inv_log_atTop.neg

private lemma continuousOn_inv_mul_log_sq {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (fun t : ℝ ↦ 1 / (t * (Real.log t) ^ 2)) (Set.Icc a b) := by
  refine ContinuousOn.div continuousOn_const ?_ fun t ht ↦ ?_
  · refine continuousOn_id.mul ((Real.continuousOn_log.mono ?_).pow 2)
    intro t ht; exact ne_of_gt (lt_of_lt_of_le (by linarith) ht.1)
  · have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
    exact mul_ne_zero (by linarith) (pow_ne_zero 2 (Real.log_pos ht1).ne')

private lemma continuousOn_inv_mul_log {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (fun t : ℝ ↦ 1 / (t * Real.log t)) (Set.Icc a b) := by
  refine ContinuousOn.div continuousOn_const ?_ fun t ht ↦ ?_
  · refine continuousOn_id.mul (Real.continuousOn_log.mono ?_)
    intro t ht; exact ne_of_gt (lt_of_lt_of_le (by linarith) ht.1)
  · have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
    exact mul_ne_zero (by linarith) (Real.log_pos ht1).ne'

private lemma integral_Ioc_inv_mul_log_sq {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in Set.Ioc a b, 1 / (t * (Real.log t) ^ 2) = 1 / Real.log a - 1 / Real.log b := by
  rw [← intervalIntegral.integral_of_le hab]
  have hint : IntervalIntegrable (fun t : ℝ ↦ 1 / (t * (Real.log t) ^ 2)) volume a b :=
    (continuousOn_inv_mul_log_sq ha).intervalIntegrable_of_Icc hab
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ -(Real.log x)⁻¹) (1 / (t * (Real.log t) ^ 2)) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hab] at ht
    exact hasDerivAt_neg_inv_log (lt_of_lt_of_le ha ht.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma integral_Ioc_inv_mul_log {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in Set.Ioc a b, 1 / (t * Real.log t) = Real.log (Real.log b) - Real.log (Real.log a) := by
  rw [← intervalIntegral.integral_of_le hab]
  have hint : IntervalIntegrable (fun t : ℝ ↦ 1 / (t * Real.log t)) volume a b :=
    (continuousOn_inv_mul_log ha).intervalIntegrable_of_Icc hab
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ Real.log (Real.log x)) (1 / (t * Real.log t)) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hab] at ht
    exact hasDerivAt_log_log (lt_of_lt_of_le ha ht.1)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma integrableOn_Ioi_inv_mul_log_sq {a : ℝ} (ha : 1 < a) :
    IntegrableOn (fun t : ℝ ↦ 1 / (t * (Real.log t) ^ 2)) (Set.Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg' (g := fun x : ℝ ↦ -(Real.log x)⁻¹)
    (l := 0) (fun t ht ↦ hasDerivAt_neg_inv_log (lt_of_lt_of_le ha ht))
    (fun t ht ↦ by
      have ht1 : 1 < t := lt_trans ha ht
      have hlp : 0 < Real.log t := Real.log_pos ht1
      positivity)
    tendsto_neg_inv_log_atTop

private lemma integral_Ioi_inv_mul_log_sq {a : ℝ} (ha : 1 < a) :
    ∫ t in Set.Ioi a, 1 / (t * (Real.log t) ^ 2) = 1 / Real.log a := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (g := fun x : ℝ ↦ -(Real.log x)⁻¹)
    (l := 0) (fun t ht ↦ hasDerivAt_neg_inv_log (lt_of_lt_of_le ha ht))
    (fun t ht ↦ by
      have ht1 : 1 < t := lt_trans ha ht
      have hlp : 0 < Real.log t := Real.log_pos ht1
      positivity)
    tendsto_neg_inv_log_atTop
  simpa [one_div] using h

private lemma integral_Ioc_inv_real {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in Set.Ioc a b, t⁻¹ = Real.log b - Real.log a := by
  rw [← intervalIntegral.integral_of_le hab]
  have hint : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume a b := by
    refine (ContinuousOn.inv₀ continuousOn_id fun t ht ↦ ?_).intervalIntegrable_of_Icc hab
    exact ne_of_gt (lt_of_lt_of_le ha ht.1)
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt Real.log t⁻¹ t := fun t ht ↦ by
    rw [Set.uIcc_of_le hab] at ht
    exact Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le ha ht.1))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-! ### Prime-sum bridges -/

private lemma primesLE_filter_eq_Icc_filter (m n : ℕ) (x : ℝ) :
    (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ n [MOD m]) =
      (Icc 0 ⌊x⌋₊).filter (fun p ↦ p.Prime ∧ p ≡ n [MOD m]) := by
  ext p
  simp only [mem_filter, Nat.mem_primesLE, mem_Icc, Nat.zero_le, true_and]
  tauto

private lemma sum_Icc_prime_log_eq_thetaIntMod (m n : ℕ) (x : ℝ) :
    (∑ k ∈ Icc 0 ⌊x⌋₊, if k.Prime ∧ k ≡ n [MOD m] then Real.log (k : ℝ) else 0) =
      Chebyshev.thetaIntMod x m (n : ℤ) := by
  rw [Chebyshev.thetaIntMod_def, ← sum_filter]
  refine sum_congr (ext fun p ↦ ?_) fun _ _ ↦ rfl
  simp only [mem_filter, mem_Icc, mem_Ioc, Nat.zero_le, true_and, Int.natCast_modEq_iff]
  refine ⟨fun ⟨hle, hp, hmod⟩ ↦ ⟨⟨hp.pos, hle⟩, hp, hmod⟩,
    fun ⟨⟨_, hle⟩, hp, hmod⟩ ↦ ⟨hle, hp, hmod⟩⟩

private lemma thetaIntMod_measurable (m n : ℕ) :
    Measurable (fun t : ℝ ↦ Chebyshev.thetaIntMod t m (n : ℤ)) := by
  have h : (fun t : ℝ ↦ Chebyshev.thetaIntMod t m (n : ℤ)) =
      (fun k : ℕ ↦ ∑ p ∈ (Ioc 0 k).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (n : ℤ) [ZMOD m]),
        Real.log (p : ℝ)) ∘ (fun t : ℝ ↦ ⌊t⌋₊) := by
    ext t; exact Chebyshev.thetaIntMod_def t m (n : ℤ)
  rw [h]
  exact (measurable_of_countable _).comp Nat.measurable_floor

private lemma sum_log_div_prime_ap_measurable (m n : ℕ) :
    Measurable (fun t : ℝ ↦
      ∑ p ∈ (Nat.primesLE ⌊t⌋₊).filter (fun p ↦ p ≡ n [MOD m]),
        Real.log (p : ℝ) / (p : ℝ)) := by
  have h : (fun t : ℝ ↦
      ∑ p ∈ (Nat.primesLE ⌊t⌋₊).filter (fun p ↦ p ≡ n [MOD m]),
        Real.log (p : ℝ) / (p : ℝ)) =
      (fun k : ℕ ↦ ∑ p ∈ (Nat.primesLE k).filter (fun p ↦ p ≡ n [MOD m]),
        Real.log (p : ℝ) / (p : ℝ)) ∘ (fun t : ℝ ↦ ⌊t⌋₊) := rfl
  rw [h]
  exact (measurable_of_countable _).comp Nat.measurable_floor

/-! ### Mertens' First Theorem in Arithmetic Progressions -/

private lemma sum_log_div_prime_ap_sub_eq {m n : ℕ} (hm : 0 < m) {t₀ x : ℝ}
    (ht₀_pos : 0 < t₀) (hx : t₀ ≤ x) :
    (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ n [MOD m]), Real.log (p : ℝ) / (p : ℝ)) -
      (∑ p ∈ (Nat.primesLE ⌊t₀⌋₊).filter (fun p ↦ p ≡ n [MOD m]), Real.log (p : ℝ) / (p : ℝ)) =
    Chebyshev.thetaIntMod x m (n : ℤ) / x - Chebyshev.thetaIntMod t₀ m (n : ℤ) / t₀ +
      (Real.log x - Real.log t₀) / (m.totient : ℝ) +
      ∫ t in Set.Ioc t₀ x,
        (Chebyshev.thetaIntMod t m (n : ℤ) - t / (m.totient : ℝ)) / t ^ 2 := by
  have htp : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  let A : ℝ → ℝ := fun y ↦
    ∑ p ∈ (Nat.primesLE ⌊y⌋₊).filter (fun p ↦ p ≡ n [MOD m]), Real.log (p : ℝ) / (p : ℝ)
  let c : ℕ → ℝ := fun k ↦ if k.Prime ∧ k ≡ n [MOD m] then Real.log (k : ℝ) else 0
  have hf_diff : ∀ t ∈ Set.Icc t₀ x, DifferentiableAt ℝ (fun u : ℝ ↦ u⁻¹) t := fun t ht ↦
    (hasDerivAt_inv_real' (ne_of_gt (lt_of_lt_of_le ht₀_pos ht.1))).differentiableAt
  have hderiv_eq : Set.EqOn (deriv (fun u : ℝ ↦ u⁻¹)) (fun t : ℝ ↦ -(t ^ 2)⁻¹) (Set.Icc t₀ x) :=
    fun t ht ↦ (hasDerivAt_inv_real' (ne_of_gt (lt_of_lt_of_le ht₀_pos ht.1))).deriv
  have hcont_neg_inv_sq : ContinuousOn (fun t : ℝ ↦ -(t ^ 2)⁻¹) (Set.Icc t₀ x) := by
    refine ContinuousOn.neg (ContinuousOn.inv₀ (continuousOn_id.pow 2) fun t ht ↦ ?_)
    exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ht₀_pos ht.1))
  have hf_int : IntegrableOn (deriv (fun u : ℝ ↦ u⁻¹)) (Set.Icc t₀ x) :=
    (hcont_neg_inv_sq.integrableOn_Icc).congr_fun
      (fun t ht ↦ (hderiv_eq ht).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul c ht₀_pos.le hx hf_diff hf_int
  have hA_diff : A x - A t₀ = ∑ k ∈ Ioc ⌊t₀⌋₊ ⌊x⌋₊, (k : ℝ)⁻¹ * c k := by
    have hA_eq : ∀ y : ℝ, A y = ∑ k ∈ Icc 0 ⌊y⌋₊, (k : ℝ)⁻¹ * c k := fun y ↦ by
      dsimp only [A, c]
      rw [primesLE_filter_eq_Icc_filter, sum_filter]
      refine sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp [div_eq_inv_mul]
    have hunion : Icc 0 ⌊t₀⌋₊ ∪ Ioc ⌊t₀⌋₊ ⌊x⌋₊ = Icc 0 ⌊x⌋₊ := by
      have hle : ⌊t₀⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hx
      ext k
      simp only [mem_union, mem_Icc, mem_Ioc, Nat.zero_le, true_and]
      omega
    have hdisj : Disjoint (Icc 0 ⌊t₀⌋₊) (Ioc ⌊t₀⌋₊ ⌊x⌋₊) :=
      disjoint_left.mpr fun k hk1 hk2 ↦ by
        have h1 := (mem_Icc.mp hk1).2
        have h2 := (mem_Ioc.mp hk2).1
        omega
    rw [hA_eq x, hA_eq t₀, ← hunion, sum_union hdisj]
    ring
  have hsum_theta : ∀ t : ℝ, (∑ k ∈ Icc 0 ⌊t⌋₊, c k) = Chebyshev.thetaIntMod t m (n : ℤ) :=
    fun t ↦ sum_Icc_prime_log_eq_thetaIntMod m n t
  have hint_eq :
      ∫ t in Set.Ioc t₀ x, deriv (fun u : ℝ ↦ u⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k =
        -(∫ t in Set.Ioc t₀ x, Chebyshev.thetaIntMod t m (n : ℤ) / t ^ 2) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [hderiv_eq (Set.Ioc_subset_Icc_self ht), hsum_theta t]
    ring
  have hinv_cont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Icc t₀ x) :=
    ContinuousOn.inv₀ continuousOn_id fun t ht ↦ ne_of_gt (lt_of_lt_of_le ht₀_pos ht.1)
  have hmain_int : IntegrableOn (fun t : ℝ ↦ (m.totient : ℝ)⁻¹ * t⁻¹) (Set.Ioc t₀ x) :=
    (hinv_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul _
  have htheta_int :
      IntegrableOn (fun t : ℝ ↦ Chebyshev.thetaIntMod t m (n : ℤ) / t ^ 2) (Set.Ioc t₀ x) := by
    have hsq_inv_cont : ContinuousOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Set.Icc t₀ x) :=
      ContinuousOn.inv₀ (continuousOn_id.pow 2) fun t ht ↦
        pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ht₀_pos ht.1))
    have hmul := integrableOn_mul_sum_Icc (m := 0) c ht₀_pos.le hsq_inv_cont.integrableOn_Icc
    refine (hmul.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
    dsimp only
    rw [hsum_theta t, inv_mul_eq_div]
  have hE_int : IntegrableOn
      (fun t : ℝ ↦ (Chebyshev.thetaIntMod t m (n : ℤ) - t / (m.totient : ℝ)) / t ^ 2)
      (Set.Ioc t₀ x) := by
    refine (htheta_int.sub hmain_int).congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    dsimp only [Pi.sub_apply]
    have ht_pos : 0 < t := lt_trans ht₀_pos ht.1
    field_simp [ht_pos.ne', htp.ne']
  have hint_split :
      ∫ t in Set.Ioc t₀ x, Chebyshev.thetaIntMod t m (n : ℤ) / t ^ 2 =
        (Real.log x - Real.log t₀) / (m.totient : ℝ) +
          ∫ t in Set.Ioc t₀ x,
            (Chebyshev.thetaIntMod t m (n : ℤ) - t / (m.totient : ℝ)) / t ^ 2 := by
    have hfun : Set.EqOn (fun t : ℝ ↦ Chebyshev.thetaIntMod t m (n : ℤ) / t ^ 2)
        (fun t : ℝ ↦ (m.totient : ℝ)⁻¹ * t⁻¹ +
          (Chebyshev.thetaIntMod t m (n : ℤ) - t / (m.totient : ℝ)) / t ^ 2) (Set.Ioc t₀ x) := by
      intro t ht
      have ht_pos : 0 < t := lt_trans ht₀_pos ht.1
      field_simp [ht_pos.ne', htp.ne']
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc hfun, integral_add hmain_int hE_int,
      integral_const_mul, integral_Ioc_inv_real ht₀_pos hx, inv_mul_eq_div]
  change A x - A t₀ = _
  rw [hA_diff, habel, hsum_theta x, hsum_theta t₀, hint_eq, hint_split]
  simp only [inv_mul_eq_div]
  ring

private lemma exists_abs_sum_log_div_prime_ap_sub_le {m n : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime m n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ n [MOD m]),
          Real.log (p : ℝ) / (p : ℝ)) - Real.log x / (m.totient : ℝ)| ≤ M := by
  obtain ⟨C, hC, hSW⟩ := Chebyshev.exists_siegel_walfisz_thetaIntMod 1 2 zero_lt_one
  have hcopZ : IsCoprime (n : ℤ) (m : ℤ) := by exact_mod_cast hcop.symm.isCoprime
  have htp : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  let t₀ : ℝ := max 3 (Real.exp (m : ℝ))
  have ht₀3 : 3 ≤ t₀ := le_max_left _ _
  have ht₀_pos : 0 < t₀ := by linarith
  have ht₀1 : 1 < t₀ := by linarith
  have hlogt₀_pos : 0 < Real.log t₀ := Real.log_pos ht₀1
  have hlogt₀_ge_m : (m : ℝ) ≤ Real.log t₀ := by
    have := Real.log_le_log (Real.exp_pos (m : ℝ)) (le_max_right 3 (Real.exp (m : ℝ)))
    rwa [Real.log_exp] at this
  have hSW_t : ∀ t : ℝ, t₀ ≤ t →
      |Chebyshev.thetaIntMod t m (n : ℤ) - t / (m.totient : ℝ)| ≤
        C * t / (Real.log t) ^ 2 := fun t ht ↦ by
    have ht3 : 3 ≤ t := ht₀3.trans ht
    have hm_le : (m : ℝ) ≤ (Real.log t) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      exact hlogt₀_ge_m.trans (Real.log_le_log ht₀_pos ht)
    have h := hSW t ht3 m hm hm_le (n : ℤ) hcopZ
    rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  let A : ℝ → ℝ := fun x ↦
    ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ n [MOD m]), Real.log (p : ℝ) / (p : ℝ)
  let E : ℝ → ℝ := fun t ↦ Chebyshev.thetaIntMod t m (n : ℤ) - t / (m.totient : ℝ)
  let M_hi : ℝ :=
    |A t₀| + 1 / (m.totient : ℝ) + C / (Real.log t₀) ^ 2 +
      |Chebyshev.thetaIntMod t₀ m (n : ℤ) / t₀| + |Real.log t₀ / (m.totient : ℝ)| +
      C / Real.log t₀
  have hhi : ∀ x : ℝ, t₀ ≤ x → |A x - Real.log x / (m.totient : ℝ)| ≤ M_hi := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ht₀_pos hx
    have hx1 : 1 < x := lt_of_lt_of_le ht₀1 hx
    have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
    have hA_formula := sum_log_div_prime_ap_sub_eq (n := n) hm ht₀_pos hx
    have hE_int : IntegrableOn (fun t : ℝ ↦ E t / t ^ 2) (Set.Ioc t₀ x) := by
      have hdom : IntegrableOn (fun t : ℝ ↦ C * (1 / (t * (Real.log t) ^ 2))) (Set.Ioc t₀ x) :=
        ((continuousOn_inv_mul_log_sq ht₀1).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self).const_mul C
      refine hdom.mono' ?_ ?_
      · refine (((thetaIntMod_measurable m n).sub (measurable_id.div_const _)).div
          (measurable_id.pow_const 2)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht_ge : t₀ ≤ t := ht.1.le
        have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht_ge
        have hlt_pos : 0 < Real.log t := Real.log_pos (lt_of_lt_of_le ht₀1 ht_ge)
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht_pos)]
        calc |E t| / t ^ 2 ≤ (C * t / (Real.log t) ^ 2) / t ^ 2 :=
              div_le_div_of_nonneg_right (hSW_t t ht_ge) (sq_nonneg t)
          _ = C * (1 / (t * (Real.log t) ^ 2)) := by field_simp [ht_pos.ne', hlt_pos.ne']
    have hE_int_bd : |∫ t in Set.Ioc t₀ x, E t / t ^ 2| ≤ C / Real.log t₀ := by
      have h1 : |∫ t in Set.Ioc t₀ x, E t / t ^ 2| ≤
          ∫ t in Set.Ioc t₀ x, C * (1 / (t * (Real.log t) ^ 2)) := by
        calc |∫ t in Set.Ioc t₀ x, E t / t ^ 2|
            = ‖∫ t in Set.Ioc t₀ x, E t / t ^ 2‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ t in Set.Ioc t₀ x, ‖E t / t ^ 2‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ t in Set.Ioc t₀ x, C * (1 / (t * (Real.log t) ^ 2)) := by
              refine setIntegral_mono_on hE_int.norm
                (((continuousOn_inv_mul_log_sq ht₀1).integrableOn_Icc.mono_set
                  Set.Ioc_subset_Icc_self).const_mul C)
                measurableSet_Ioc fun t ht ↦ ?_
              have ht_pos : 0 < t := lt_trans ht₀_pos ht.1
              have hlt_pos : 0 < Real.log t := Real.log_pos (lt_trans ht₀1 ht.1)
              rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht_pos)]
              calc |E t| / t ^ 2 ≤ (C * t / (Real.log t) ^ 2) / t ^ 2 :=
                    div_le_div_of_nonneg_right (hSW_t t ht.1.le) (sq_nonneg t)
                _ = C * (1 / (t * (Real.log t) ^ 2)) := by field_simp [ht_pos.ne', hlt_pos.ne']
      rw [integral_const_mul, integral_Ioc_inv_mul_log_sq ht₀1 hx] at h1
      have hsub_le : C * (1 / Real.log t₀ - 1 / Real.log x) ≤ C / Real.log t₀ := by
        have : 0 ≤ C / Real.log x := by positivity
        linarith [show C * (1 / Real.log t₀ - 1 / Real.log x) =
          C / Real.log t₀ - C / Real.log x by ring]
      exact h1.trans hsub_le
    have htheta_x_bd : |Chebyshev.thetaIntMod x m (n : ℤ) / x| ≤
        1 / (m.totient : ℝ) + C / (Real.log t₀) ^ 2 := by
      have hdiv : Chebyshev.thetaIntMod x m (n : ℤ) / x = 1 / (m.totient : ℝ) + E x / x := by
        dsimp only [E]; field_simp [hx_pos.ne', htp.ne']; ring
      rw [hdiv]
      have hEx_bd : |E x / x| ≤ C / (Real.log t₀) ^ 2 := by
        rw [abs_div, abs_of_pos hx_pos]
        calc |E x| / x ≤ (C * x / (Real.log x) ^ 2) / x :=
              div_le_div_of_nonneg_right (hSW_t x hx) hx_pos.le
          _ = C / (Real.log x) ^ 2 := by field_simp [hx_pos.ne']
          _ ≤ C / (Real.log t₀) ^ 2 :=
              div_le_div_of_nonneg_left hC.le (sq_pos_of_pos hlogt₀_pos)
                (pow_le_pow_left₀ hlogt₀_pos.le (Real.log_le_log ht₀_pos hx) 2)
      calc |1 / (m.totient : ℝ) + E x / x|
          ≤ |1 / (m.totient : ℝ)| + |E x / x| := abs_add_le _ _
        _ = 1 / (m.totient : ℝ) + |E x / x| := by rw [abs_of_pos (by positivity)]
        _ ≤ 1 / (m.totient : ℝ) + C / (Real.log t₀) ^ 2 := by linarith
    have hdecomp : A x - Real.log x / (m.totient : ℝ) =
        A t₀ + Chebyshev.thetaIntMod x m (n : ℤ) / x -
          Chebyshev.thetaIntMod t₀ m (n : ℤ) / t₀ - Real.log t₀ / (m.totient : ℝ) +
          ∫ t in Set.Ioc t₀ x, E t / t ^ 2 := by
      change A x - A t₀ = _ at hA_formula
      linarith [hA_formula, show (Real.log x - Real.log t₀) / (m.totient : ℝ) =
        Real.log x / (m.totient : ℝ) - Real.log t₀ / (m.totient : ℝ) by ring]
    rw [hdecomp]
    dsimp only [M_hi]
    have h1 := abs_add_le (A t₀ + Chebyshev.thetaIntMod x m (n : ℤ) / x -
      Chebyshev.thetaIntMod t₀ m (n : ℤ) / t₀ - Real.log t₀ / (m.totient : ℝ))
      (∫ t in Set.Ioc t₀ x, E t / t ^ 2)
    have h2 := abs_sub (A t₀ + Chebyshev.thetaIntMod x m (n : ℤ) / x -
      Chebyshev.thetaIntMod t₀ m (n : ℤ) / t₀) (Real.log t₀ / (m.totient : ℝ))
    have h3 := abs_sub (A t₀ + Chebyshev.thetaIntMod x m (n : ℤ) / x)
      (Chebyshev.thetaIntMod t₀ m (n : ℤ) / t₀)
    have h4 := abs_add_le (A t₀) (Chebyshev.thetaIntMod x m (n : ℤ) / x)
    linarith
  let M : ℝ := max M_hi (A t₀ + Real.log t₀ / (m.totient : ℝ))
  have hA_nonneg : ∀ y : ℝ, 0 ≤ A y := fun y ↦ sum_nonneg fun p _ ↦
    div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hM_nonneg : 0 ≤ M := le_trans (by
    have := hA_nonneg t₀; positivity) (le_max_right _ _)
  refine ⟨M, hM_nonneg, fun x hx2 ↦ ?_⟩
  rcases le_or_gt t₀ x with hx_hi | hx_lo
  · exact (hhi x hx_hi).trans (le_max_left _ _)
  · have hA_mono : A x ≤ A t₀ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦
        div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
      intro p hp
      simp only [mem_filter, Nat.mem_primesLE] at hp ⊢
      exact ⟨⟨hp.1.1.trans (Nat.floor_mono hx_lo.le), hp.1.2⟩, hp.2⟩
    have hlog_nn : 0 ≤ Real.log x / (m.totient : ℝ) :=
      div_nonneg (Real.log_nonneg (by linarith)) htp.le
    have hlog_le : Real.log x / (m.totient : ℝ) ≤ Real.log t₀ / (m.totient : ℝ) :=
      div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hx_lo.le) htp.le
    have habs : |A x - Real.log x / (m.totient : ℝ)| ≤ A t₀ + Real.log t₀ / (m.totient : ℝ) := by
      have hAnn := hA_nonneg x
      rw [abs_le]; constructor <;> linarith
    exact habs.trans (le_max_right _ _)

/-- Mertens' first theorem in arithmetic progressions: for coprime $m, n \in \mathbb{N}$ with
$m > 0$,
$\sum_{p \le x,\, p \equiv n \pmod m} \frac{\log p}{p} - \frac{\log x}{\varphi(m)} = O(1)$
as $x \to \infty$. -/
theorem sum_log_div_prime_ap_isBigO {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n) :
    (fun x : ℝ ↦
      (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ n [MOD m]),
        Real.log (p : ℝ) / (p : ℝ)) - Real.log x / (m.totient : ℝ))
    =O[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  obtain ⟨M, _, hM⟩ := exists_abs_sum_log_div_prime_ap_sub_le hm hcop
  rw [Asymptotics.isBigO_iff]
  refine ⟨M, Filter.eventually_atTop.mpr ⟨2, fun x hx ↦ ?_⟩⟩
  simpa [Real.norm_eq_abs] using hM x hx

/-! ### Mertens' Second Theorem in Arithmetic Progressions -/

/-- Quantitative Mertens' second theorem in arithmetic progressions: for coprime
$m, n \in \mathbb{N}$ with $m > 0$, there exist $B \in \mathbb{R}$ and $C > 0$ such that for all
$x \ge 2$,
$\bigl|\sum_{p \le x,\, p \equiv n \pmod m} \frac{1}{p} -
(\frac{\log\log x}{\varphi(m)} + B)\bigr| \le \frac{C}{\log x}$. -/
theorem exists_sum_inv_prime_ap_bound {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n) :
    ∃ B : ℝ, ∃ C > 0, ∀ x ≥ 2,
      |(∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ n [MOD m]), (1 : ℝ) / (p : ℝ)) -
          (Real.log (Real.log x) / (m.totient : ℝ) + B)| ≤ C / Real.log x := by
  obtain ⟨M, _, hM⟩ := exists_abs_sum_log_div_prime_ap_sub_le hm hcop
  have htp : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  let A : ℝ → ℝ := fun t ↦
    ∑ p ∈ (Nat.primesLE ⌊t⌋₊).filter (fun p ↦ p ≡ n [MOD m]), Real.log (p : ℝ) / (p : ℝ)
  let R : ℝ → ℝ := fun t ↦ A t - Real.log t / (m.totient : ℝ)
  let c : ℕ → ℝ := fun k ↦ if k.Prime ∧ k ≡ n [MOD m] then Real.log (k : ℝ) / (k : ℝ) else 0
  have hR_meas : Measurable R :=
    (sum_log_div_prime_ap_measurable m n).sub (Real.measurable_log.div_const _)
  -- Integrability of t ↦ R(t) / (t * (log t)^2) on (2, ∞)
  have hR_int : IntegrableOn (fun t : ℝ ↦ R t / (t * (Real.log t) ^ 2)) (Set.Ioi 2) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ M * (1 / (t * (Real.log t) ^ 2))) (Set.Ioi 2) :=
      (integrableOn_Ioi_inv_mul_log_sq one_lt_two).const_mul M
    refine hdom.mono' ?_ ?_
    · exact (hR_meas.div (measurable_id.mul (Real.measurable_log.pow_const 2))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht2 : 2 ≤ t := ht.le
      have ht_pos : 0 < t := by linarith
      have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos ht_pos (sq_pos_of_pos hlt_pos))]
      calc |R t| / (t * (Real.log t) ^ 2)
          ≤ M / (t * (Real.log t) ^ 2) := div_le_div_of_nonneg_right (hM t ht2) (by positivity)
        _ = M * (1 / (t * (Real.log t) ^ 2)) := by ring
  let B : ℝ :=
    1 / (m.totient : ℝ) - Real.log (Real.log 2) / (m.totient : ℝ) +
      ∫ t in Set.Ioi (2 : ℝ), R t / (t * (Real.log t) ^ 2)
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM 2 le_rfl)
  refine ⟨B, 2 * M + 1, by linarith, fun x hx ↦ ?_⟩
  have hx1 : 1 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  -- Apply Abel summation (sum_mul_eq_sub_integral_mul₁) with c and f(t) = (log t)⁻¹
  have hc0 : c 0 = 0 := by simp [c]
  have hc1 : c 1 = 0 := by simp [c, Nat.not_prime_one]
  have hf_diff : ∀ t ∈ Set.Icc 2 x, DifferentiableAt ℝ (fun u : ℝ ↦ (Real.log u)⁻¹) t :=
    fun t ht ↦ (hasDerivAt_inv_log (by linarith [ht.1])).differentiableAt
  have hderiv_eq : Set.EqOn (deriv (fun u : ℝ ↦ (Real.log u)⁻¹))
      (fun t : ℝ ↦ -(1 / (t * (Real.log t) ^ 2))) (Set.Icc 2 x) :=
    fun t ht ↦ (hasDerivAt_inv_log (by linarith [ht.1])).deriv
  have hf_int : IntegrableOn (deriv (fun u : ℝ ↦ (Real.log u)⁻¹)) (Set.Icc 2 x) :=
    ((continuousOn_inv_mul_log_sq one_lt_two).neg.integrableOn_Icc).congr_fun
      (fun t ht ↦ (hderiv_eq ht).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ c hc0 hc1 x hf_diff hf_int
  -- Identify LHS with ∑_{p ≤ x, p ≡ n [m]} 1 / p
  have hlhs : (∑ k ∈ Icc 0 ⌊x⌋₊, (Real.log (k : ℝ))⁻¹ * c k) =
      ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ n [MOD m]), (1 : ℝ) / (p : ℝ) := by
    rw [primesLE_filter_eq_Icc_filter, sum_filter]
    refine sum_congr rfl fun k _ ↦ ?_
    dsimp only [c]
    split_ifs with h
    · have hlk : Real.log (k : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast h.1.one_lt)).ne'
      have hkp : (k : ℝ) ≠ 0 := by exact_mod_cast h.1.ne_zero
      field_simp [hlk, hkp]
    · simp
  -- Identify partial sum of c with A
  have hsum_c : ∀ t : ℝ, (∑ k ∈ Icc 0 ⌊t⌋₊, c k) = A t := fun t ↦ by
    dsimp only [A, c]
    rw [primesLE_filter_eq_Icc_filter, sum_filter]
  -- Rewrite the integral term in habel
  have hint_eq :
      ∫ t in Set.Ioc 2 x, deriv (fun u : ℝ ↦ (Real.log u)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k =
        -(∫ t in Set.Ioc 2 x, A t / (t * (Real.log t) ^ 2)) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [hderiv_eq (Set.Ioc_subset_Icc_self ht), hsum_c t]
    ring
  have hS_eq :
      (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ n [MOD m]), (1 : ℝ) / (p : ℝ)) =
        A x / Real.log x + ∫ t in Set.Ioc 2 x, A t / (t * (Real.log t) ^ 2) := by
    rw [← hlhs, habel, hsum_c x, hint_eq]
    simp only [inv_mul_eq_div, sub_neg_eq_add]
  -- Split ∫_{2}^{x} A(t)/(t log^2 t) = (log log x - log log 2)/φ(m) + ∫_{2}^{x} R(t)/(t log^2 t)
  have hmain_int : IntegrableOn (fun t : ℝ ↦ (m.totient : ℝ)⁻¹ * (1 / (t * Real.log t)))
      (Set.Ioc 2 x) :=
    ((continuousOn_inv_mul_log one_lt_two).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self).const_mul _
  have hR_Ioc : IntegrableOn (fun t : ℝ ↦ R t / (t * (Real.log t) ^ 2)) (Set.Ioc 2 x) :=
    hR_int.mono_set Set.Ioc_subset_Ioi_self
  have hint_A_split :
      ∫ t in Set.Ioc 2 x, A t / (t * (Real.log t) ^ 2) =
        (Real.log (Real.log x) - Real.log (Real.log 2)) / (m.totient : ℝ) +
          ∫ t in Set.Ioc 2 x, R t / (t * (Real.log t) ^ 2) := by
    have hfun : Set.EqOn (fun t : ℝ ↦ A t / (t * (Real.log t) ^ 2))
        (fun t : ℝ ↦ (m.totient : ℝ)⁻¹ * (1 / (t * Real.log t)) +
          R t / (t * (Real.log t) ^ 2)) (Set.Ioc 2 x) := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      dsimp only [R]
      field_simp [ht_pos.ne', hlt_pos.ne', htp.ne']
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc hfun, integral_add hmain_int hR_Ioc,
      integral_const_mul, integral_Ioc_inv_mul_log one_lt_two hx, inv_mul_eq_div]
  -- Split ∫_{(2, ∞)} = ∫_{(2, x]} + ∫_{(x, ∞)}
  have hIoi_split :
      ∫ t in Set.Ioi (2 : ℝ), R t / (t * (Real.log t) ^ 2) =
        (∫ t in Set.Ioc 2 x, R t / (t * (Real.log t) ^ 2)) +
          ∫ t in Set.Ioi x, R t / (t * (Real.log t) ^ 2) := by
    have hunion : Set.Ioc 2 x ∪ Set.Ioi x = Set.Ioi (2 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi hx
    have hdisj : Disjoint (Set.Ioc (2 : ℝ) x) (Set.Ioi x) :=
      Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge ht1.2 ht2
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hR_Ioc
      (hR_int.mono_set (Set.Ioi_subset_Ioi hx))]
  -- Bound the tail integral |∫_{(x, ∞)} R(t)/(t log^2 t)| ≤ M / log x
  have htail_bd : |∫ t in Set.Ioi x, R t / (t * (Real.log t) ^ 2)| ≤ M / Real.log x := by
    have hR_Ioi_x : IntegrableOn (fun t : ℝ ↦ R t / (t * (Real.log t) ^ 2)) (Set.Ioi x) :=
      hR_int.mono_set (Set.Ioi_subset_Ioi hx)
    have hdom_x : IntegrableOn (fun t : ℝ ↦ M * (1 / (t * (Real.log t) ^ 2))) (Set.Ioi x) :=
      (integrableOn_Ioi_inv_mul_log_sq hx1).const_mul M
    calc |∫ t in Set.Ioi x, R t / (t * (Real.log t) ^ 2)|
        = ‖∫ t in Set.Ioi x, R t / (t * (Real.log t) ^ 2)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Set.Ioi x, ‖R t / (t * (Real.log t) ^ 2)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi x, M * (1 / (t * (Real.log t) ^ 2)) := by
          refine setIntegral_mono_on hR_Ioi_x.norm hdom_x measurableSet_Ioi fun t ht ↦ ?_
          have ht2 : 2 ≤ t := le_trans hx ht.le
          have ht_pos : 0 < t := by linarith
          have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith)
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos ht_pos (sq_pos_of_pos hlt_pos))]
          calc |R t| / (t * (Real.log t) ^ 2)
              ≤ M / (t * (Real.log t) ^ 2) := div_le_div_of_nonneg_right (hM t ht2) (by positivity)
            _ = M * (1 / (t * (Real.log t) ^ 2)) := by ring
      _ = M / Real.log x := by
          rw [integral_const_mul, integral_Ioi_inv_mul_log_sq hx1]; ring
  -- Combine identity and error bounds
  have hAx_div : A x / Real.log x = 1 / (m.totient : ℝ) + R x / Real.log x := by
    dsimp only [R]; field_simp [hlogx_pos.ne', htp.ne']; ring
  have hdiff :
      (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ n [MOD m]), (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log x) / (m.totient : ℝ) + B) =
      R x / Real.log x - ∫ t in Set.Ioi x, R t / (t * (Real.log t) ^ 2) := by
    rw [hS_eq, hAx_div, hint_A_split]
    dsimp only [B]
    rw [hIoi_split]
    ring
  rw [hdiff]
  have hRx_bd : |R x / Real.log x| ≤ M / Real.log x := by
    rw [abs_div, abs_of_pos hlogx_pos]
    exact div_le_div_of_nonneg_right (hM x hx) hlogx_pos.le
  calc |R x / Real.log x - ∫ t in Set.Ioi x, R t / (t * (Real.log t) ^ 2)|
      ≤ |R x / Real.log x| + |∫ t in Set.Ioi x, R t / (t * (Real.log t) ^ 2)| := abs_sub _ _
    _ ≤ M / Real.log x + M / Real.log x := add_le_add hRx_bd htail_bd
    _ ≤ (2 * M + 1) / Real.log x := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hlogx_pos.le

/-- Mertens' second theorem in arithmetic progressions (big-$O$ form): for coprime
$m, n \in \mathbb{N}$ with $m > 0$, there exists a constant $B \in \mathbb{R}$ such that
$\sum_{p \le x,\, p \equiv n \pmod m} \frac{1}{p} - (\frac{\log\log x}{\varphi(m)} + B)
= O\bigl(\frac{1}{\log x}\bigr)$ as $x \to \infty$. -/
theorem exists_sum_inv_prime_ap_isBigO {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n) :
    ∃ B : ℝ,
      (fun x : ℝ ↦
        (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ n [MOD m]), (1 : ℝ) / (p : ℝ)) -
          (Real.log (Real.log x) / (m.totient : ℝ) + B))
      =O[Filter.atTop] (fun x : ℝ ↦ (1 : ℝ) / Real.log x) := by
  obtain ⟨B, C, _, hC⟩ := exists_sum_inv_prime_ap_bound hm hcop
  refine ⟨B, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨2, fun x hx ↦ ?_⟩⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (1 : ℝ) / Real.log x),
    mul_one_div]
  exact hC x hx

/-- Limit form of Mertens' second theorem in arithmetic progressions: for coprime
$m, n \in \mathbb{N}$ with $m > 0$, there exists a constant $B \in \mathbb{R}$ such that
$\sum_{p \le x,\, p \equiv n \pmod m} \frac{1}{p} - \frac{\log\log x}{\varphi(m)} \to B$
as $x \to \infty$. -/
theorem exists_tendsto_sum_inv_prime_ap_sub_log_log {m n : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime m n) :
    ∃ B : ℝ, Filter.Tendsto
      (fun x : ℝ ↦
        (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ n [MOD m]), (1 : ℝ) / (p : ℝ)) -
          Real.log (Real.log x) / (m.totient : ℝ))
      Filter.atTop (nhds B) := by
  obtain ⟨B, hO⟩ := exists_sum_inv_prime_ap_isBigO hm hcop
  refine ⟨B, ?_⟩
  have hinv_log : Filter.Tendsto (fun x : ℝ ↦ (1 : ℝ) / Real.log x) Filter.atTop (𝓝 0) := by
    have h0 := tendsto_inv_log_atTop
    exact h0.congr fun x ↦ (one_div _).symm
  have hsub : Filter.Tendsto
      (fun x : ℝ ↦
        (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ n [MOD m]), (1 : ℝ) / (p : ℝ)) -
          (Real.log (Real.log x) / (m.totient : ℝ) + B))
      Filter.atTop (𝓝 0) :=
    hO.trans_tendsto hinv_log
  have hadd : Filter.Tendsto
      (fun x : ℝ ↦
        ((∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ n [MOD m]), (1 : ℝ) / (p : ℝ)) -
          (Real.log (Real.log x) / (m.totient : ℝ) + B)) + B)
      Filter.atTop (𝓝 (0 + B)) :=
    hsub.add_const B
  rw [zero_add] at hadd
  exact hadd.congr fun x ↦ by ring

end Papers.arxiv_2309_16007
