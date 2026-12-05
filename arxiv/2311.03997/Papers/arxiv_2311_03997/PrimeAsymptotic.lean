module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Takao Komatsu, "On a
   conjecture of Ram\'{\i}rez Alfons\'{\i}n and Ska{\l}ba III", arXiv:2311.03997v1,
   https://arxiv.org/abs/2311.03997v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.PrimeCounting
public import Papers.arxiv_2311_03997.WeightedAsymptotic

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import Mathlib.NumberTheory.AbelSummation

/-!
# Asymptotic Formula for Restricted Primes in $\ell$-Numerical Semigroups

This module completes the proof of Theorem 1.1 of Yuchen Ding and Takao Komatsu, *On a conjecture
of Ramírez Alfonsín and Skałba III* (`arXiv:2311.03997v1`, Section 4): for every nonnegative integer
$\ell$,
$$
  \pi_{\ell,c,d} \sim \frac{\pi\bigl(g_\ell(c, d)\bigr)}{2\ell + 2}
  \qquad (\text{as } c \to \infty,\; 1 < c < d,\; \gcd(c, d) = 1).
$$

## Main declarations

- `ellPrimeCount_eq_ellTheta_div_log_add_integral`: partial summation identity,
  $\pi_{\ell,c,d} = \vartheta_{\ell,c,d}(g_\ell(c, d)) / \log g_\ell(c, d) +
  \int_{\ell c d}^{g_\ell(c, d)} \vartheta_{\ell,c,d}(t) / (t \log^2 t)\,dt$.
- `integral_ellTheta_div_mul_log_sq_le`: Chebyshev integral tail bound,
  $0 \le \int_{\ell c d}^{g_\ell(c, d)} \vartheta_{\ell,c,d}(t) / (t \log^2 t)\,dt \le
  C_\ell g_0(c, d) / (\log g_0(c, d))^2$.
- `ellPsi_sub_ellTheta_le_mul_sqrt`: prime-power comparison,
  $0 \le \psi_{\ell,c,d} - \vartheta_{\ell,c,d}(g_\ell(c, d)) \le C_\ell \sqrt{g_0(c, d)}$.
- `ellPrimeCount_sub_ellPsi_div_log_le` and `ellPrimeCount_isEquivalent_half_div_log`:
  transfer from $\psi_{\ell,c,d}$ to $\pi_{\ell,c,d}$,
  $\pi_{\ell,c,d} \sim \tfrac{1}{2} g_0(c, d) / \log g_\ell(c, d)$.
- `primeCounting_ellFrobenius_isEquivalent_div_log` and `primeCounting_ellFrobenius_isEquivalent`:
  Prime Number Theorem asymptotic,
  $\pi(g_\ell(c, d)) \sim g_\ell(c, d) / \log g_\ell(c, d) \sim
  (\ell + 1) g_0(c, d) / \log g_\ell(c, d)$.
- `ellPrimeCount_isEquivalent`, `tendsto_ellPrimeCount_div_primeCounting`, and
  `ellPrimeCount_sub_primeCounting_div_eventually`: Theorem 1.1.
- Concrete non-vacuity checks at `(ℓ, c, d) = (1, 3, 5)` and `(1, 3, 7)`.

## Source correspondence

- `main.tex`:
  `ellPrimeCount_eq_ellTheta_div_log_add_integral`.
- `main.tex`:
  `integral_ellTheta_div_mul_log_sq_le`.
- `main.tex`:
  `ellPsi_sub_ellTheta_le_mul_sqrt`.
- `main.tex`:
  `ellPrimeCount_sub_ellPsi_div_log_le`, `ellPrimeCount_isEquivalent_half_div_log`.
- `main.tex`:
  `primeCounting_ellFrobenius_isEquivalent_div_log`, `primeCounting_ellFrobenius_isEquivalent`.
- `main.tex` (Theorem 1.1):
  `ellPrimeCount_isEquivalent`, `tendsto_ellPrimeCount_div_primeCounting`,
  `ellPrimeCount_sub_primeCounting_div_eventually`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_03997

/-! ### Partial summation -/

private lemma one_le_log_of_five_le {x : ℝ} (hx : 5 ≤ x) : 1 ≤ Real.log x := by
  have h54 : (1 : ℝ) / 5 ≤ Real.log (5 / 4) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (4 : ℝ) / 5)
    rw [show (4 : ℝ) / 5 = ((5 : ℝ) / 4)⁻¹ by norm_num, Real.log_inv] at h
    linarith
  have hpow : (1 : ℝ) ≤ Real.log ((5 / 4 : ℝ) ^ (5 : ℕ)) := by
    rw [Real.log_pow]
    norm_num
    linarith
  have hle : ((5 / 4 : ℝ) ^ (5 : ℕ)) ≤ x := by norm_num at *; linarith
  exact hpow.trans (Real.log_le_log (by positivity) hle)

private noncomputable def ellPrimeLogWeight (ℓ c d n : ℕ) : ℝ :=
  if ℓ * c * d < n ∧ n ≤ ellFrobenius ℓ c d ∧ n.Prime ∧
      ∃ x₀ ≤ d, ∃ y₀ ≤ c, n = ℓ * c * d + c * x₀ + d * y₀ then
    Real.log n
  else 0

private lemma ellPrimeLogWeight_zero (ℓ c d : ℕ) : ellPrimeLogWeight ℓ c d 0 = 0 := by
  simp [ellPrimeLogWeight, Nat.not_prime_zero]

private lemma ellPrimeLogWeight_one (ℓ c d : ℕ) : ellPrimeLogWeight ℓ c d 1 = 0 := by
  simp [ellPrimeLogWeight, Nat.not_prime_one]

private lemma sum_Icc_ellPrimeLogWeight_eq_ellTheta (ℓ c d : ℕ) (t : ℝ) :
    ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, ellPrimeLogWeight ℓ c d n = ellTheta ℓ c d t := by
  rw [ellTheta_def]
  simp only [ellPrimeLogWeight]
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, zero_le, true_and, Finset.mem_Ioc]
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨⟨h2, h1⟩, h4, h3, h5⟩,
    fun ⟨⟨h2, h1⟩, h4, h3, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

private lemma ellTheta_of_lt_two (ℓ c d : ℕ) {t : ℝ} (ht : t < 2) : ellTheta ℓ c d t = 0 := by
  rw [ellTheta_def]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hmem := Finset.mem_filter.mp hp
  have hp_le : p ≤ ⌊t⌋₊ := (Finset.mem_Ioc.mp hmem.1).2
  have hp2 : 2 ≤ p := hmem.2.1.two_le
  have hfl : ⌊t⌋₊ < 2 := by
    rcases le_or_gt 0 t with ht0 | ht0
    · exact (Nat.floor_lt ht0).mpr ht
    · rw [Nat.floor_of_nonpos ht0.le]
      omega
  omega

private lemma ellTheta_le_chebyshev_theta (ℓ c d : ℕ) (t : ℝ) :
    ellTheta ℓ c d t ≤ Chebyshev.theta t := by
  rw [ellTheta_def, Chebyshev.theta]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ ↦ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨hp.2.1.pos, hp.1.2⟩, hp.2.1⟩
  · have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    exact Real.log_nonneg (Nat.one_le_cast.mpr hprime.pos)

private lemma ellTheta_le_log4_mul (ℓ c d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ellTheta ℓ c d t ≤ Real.log 4 * t :=
  (ellTheta_le_chebyshev_theta ℓ c d t).trans (Chebyshev.theta_le_log4_mul_x ht)

private lemma integrableOn_ellTheta_div_mul_log_sq (ℓ c d : ℕ) (x : ℝ) :
    MeasureTheory.IntegrableOn (fun t ↦ ellTheta ℓ c d t / (t * Real.log t ^ 2))
      (Set.Icc 2 x) MeasureTheory.volume := by
  have hfun : (fun t ↦ ellTheta ℓ c d t / (t * Real.log t ^ 2)) =
      (fun t ↦ (t * Real.log t ^ 2)⁻¹ *
        ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, ellPrimeLogWeight ℓ c d n) := by
    ext t
    rw [sum_Icc_ellPrimeLogWeight_eq_ellTheta, div_eq_mul_inv, mul_comm]
  rw [hfun]
  refine integrableOn_mul_sum_Icc (ellPrimeLogWeight ℓ c d) (by norm_num : (0 : ℝ) ≤ 2) ?_
  refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  have ht_pos : 0 < t := by linarith [ht.1]
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
  have hne : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht_ne (pow_ne_zero 2 hlog_pos.ne')
  fun_prop

private lemma deriv_inv_log {u : ℝ} (hu : 0 < u) (hu1 : u ≠ 1) :
    deriv (fun t ↦ (Real.log t)⁻¹) u = -(u * Real.log u ^ 2)⁻¹ := by
  have hlog_ne : Real.log u ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hu hu1
  have hd : HasDerivAt (fun t ↦ (Real.log t)⁻¹) (-(u⁻¹) / Real.log u ^ 2) u :=
    (Real.hasDerivAt_log hu.ne').inv hlog_ne
  rw [hd.deriv]
  field_simp [hu.ne', hlog_ne]

private lemma integral_ellTheta_div_eq_from_two (ℓ : ℕ) {c d : ℕ} (hc : 3 ≤ c) (hcd : c < d) :
    ∫ t in ((ℓ * c * d : ℕ) : ℝ)..(ellFrobenius ℓ c d : ℝ),
        ellTheta ℓ c d t / (t * Real.log t ^ 2) =
      ∫ t in (2 : ℝ)..(ellFrobenius ℓ c d : ℝ), ellTheta ℓ c d t / (t * Real.log t ^ 2) := by
  set gℓ : ℕ := ellFrobenius ℓ c d
  have hg0 : 5 ≤ ellFrobenius 0 c d := five_le_ellFrobenius_zero hc hcd
  have hgℓ_eq : gℓ = ℓ * c * d + ellFrobenius 0 c d :=
    ellFrobenius_eq_add (ℓ := ℓ) (c := c) (d := d) (by omega) (by omega)
  have hgℓ_ge2 : (2 : ℝ) ≤ (gℓ : ℝ) := by exact_mod_cast (by omega : 2 ≤ gℓ)
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
  · simp only [zero_mul, Nat.cast_zero]
    have hae : (fun t ↦ ellTheta 0 c d t / (t * Real.log t ^ 2)) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 2)] (fun _ ↦ (0 : ℝ)) := by
      have hne2 : ∀ᵐ t ∂MeasureTheory.volume, t ≠ (2 : ℝ) := by
        simp [MeasureTheory.ae_iff]
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc,
        MeasureTheory.ae_restrict_of_ae hne2] with t ht hne
      rw [ellTheta_of_lt_two 0 c d (lt_of_le_of_ne ht.2 hne), zero_div]
    have hzero_int :
        ∫ t in (0 : ℝ)..(2 : ℝ), ellTheta 0 c d t / (t * Real.log t ^ 2) = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
        MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_zero]
    have hint02 : IntervalIntegrable (fun t ↦ ellTheta 0 c d t / (t * Real.log t ^ 2))
        MeasureTheory.volume 0 2 := by
      rw [intervalIntegrable_iff, Set.uIoc_of_le (by norm_num)]
      exact (MeasureTheory.integrable_zero _ _ _).congr hae.symm
    have hint2g : IntervalIntegrable (fun t ↦ ellTheta 0 c d t / (t * Real.log t ^ 2))
        MeasureTheory.volume 2 (gℓ : ℝ) := by
      rw [intervalIntegrable_iff, Set.uIoc_of_le hgℓ_ge2]
      exact (integrableOn_ellTheta_div_mul_log_sq 0 c d (gℓ : ℝ)).mono_set Set.Ioc_subset_Icc_self
    rw [← intervalIntegral.integral_add_adjacent_intervals hint02 hint2g, hzero_int, zero_add]
  · have hM_ge2 : (2 : ℝ) ≤ ((ℓ * c * d : ℕ) : ℝ) := by
      have h1 : 1 * 3 * 4 ≤ ℓ * c * d :=
        Nat.mul_le_mul (Nat.mul_le_mul hℓ_pos hc) (by omega)
      exact_mod_cast (by omega : 2 ≤ ℓ * c * d)
    have hM_le_gℓ : ((ℓ * c * d : ℕ) : ℝ) ≤ (gℓ : ℝ) := by
      exact_mod_cast (by omega : ℓ * c * d ≤ gℓ)
    have hint2M : IntervalIntegrable (fun t ↦ ellTheta ℓ c d t / (t * Real.log t ^ 2))
        MeasureTheory.volume 2 ((ℓ * c * d : ℕ) : ℝ) := by
      rw [intervalIntegrable_iff, Set.uIoc_of_le hM_ge2]
      exact (integrableOn_ellTheta_div_mul_log_sq ℓ c d ((ℓ * c * d : ℕ) : ℝ)).mono_set
        Set.Ioc_subset_Icc_self
    have hintMg : IntervalIntegrable (fun t ↦ ellTheta ℓ c d t / (t * Real.log t ^ 2))
        MeasureTheory.volume ((ℓ * c * d : ℕ) : ℝ) (gℓ : ℝ) := by
      rw [intervalIntegrable_iff, Set.uIoc_of_le hM_le_gℓ]
      exact (integrableOn_ellTheta_div_mul_log_sq ℓ c d (gℓ : ℝ)).mono_set
        fun t ht ↦ ⟨hM_ge2.trans ht.1.le, ht.2⟩
    have hzero2M :
        ∫ t in (2 : ℝ)..((ℓ * c * d : ℕ) : ℝ), ellTheta ℓ c d t / (t * Real.log t ^ 2) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
      · simp
      · intro t ht
        rw [Set.uIcc_of_le hM_ge2] at ht
        dsimp only
        rw [ellTheta_of_le ht.2, zero_div]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint2M hintMg, hzero2M, zero_add]

/-- Partial summation identity for restricted primes: for coprime `3 ≤ c < d` and any `ℓ : ℕ`,
`π_{ℓ,c,d} = ϑ_{ℓ,c,d}(g_ℓ(c, d)) / log g_ℓ(c, d) + ∫_{ℓ c d}^{g_ℓ(c, d)} ϑ_{ℓ,c,d}(t) / (t log² t)
dt`. Note that when `ℓ = 0`, `ϑ_{0,c,d}(t) = 0` for `t < 2`, so the integral from `0` agrees with
the integral from `2`. -/
theorem ellPrimeCount_eq_ellTheta_div_log_add_integral (ℓ : ℕ) {c d : ℕ}
    (hc : 3 ≤ c) (hcd : c < d) (hcop : Nat.Coprime c d) :
    (ellPrimeCount ℓ c d : ℝ) =
      ellTheta ℓ c d (ellFrobenius ℓ c d) / Real.log (ellFrobenius ℓ c d : ℝ) +
        ∫ t in ((ℓ * c * d : ℕ) : ℝ)..(ellFrobenius ℓ c d : ℝ),
          ellTheta ℓ c d t / (t * Real.log t ^ 2) := by
  set gℓ : ℕ := ellFrobenius ℓ c d
  have hg0 : 5 ≤ ellFrobenius 0 c d := five_le_ellFrobenius_zero hc hcd
  have hgℓ_eq : gℓ = ℓ * c * d + ellFrobenius 0 c d :=
    ellFrobenius_eq_add (ℓ := ℓ) (c := c) (d := d) (by omega) (by omega)
  have hgℓ_ge2 : (2 : ℝ) ≤ (gℓ : ℝ) := by exact_mod_cast (by omega : 2 ≤ gℓ)
  have hpi_sum :
      (ellPrimeCount ℓ c d : ℝ) =
        ∑ n ∈ Finset.Icc 0 gℓ, (Real.log (n : ℝ))⁻¹ * ellPrimeLogWeight ℓ c d n := by
    rw [ellPrimeCount_eq_sum_repr (by omega) hcd hcop]
    push_cast
    rw [Finset.sum_filter]
    have hsub :
        (∑ n ∈ Finset.Ioc (ℓ * c * d) gℓ,
          if n.Prime ∧ ∃ x₀ ≤ d, ∃ y₀ ≤ c, n = ℓ * c * d + c * x₀ + d * y₀ then (1 : ℝ) else 0) =
        ∑ n ∈ Finset.Icc 0 gℓ,
          if ℓ * c * d < n ∧ n ≤ gℓ ∧ n.Prime ∧
              ∃ x₀ ≤ d, ∃ y₀ ≤ c, n = ℓ * c * d + c * x₀ + d * y₀ then (1 : ℝ) else 0 := by
      have hinc : Finset.Ioc (ℓ * c * d) gℓ ⊆ Finset.Icc 0 gℓ := by
        intro n hn
        simp only [Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢
        exact ⟨Nat.zero_le n, hn.2⟩
      rw [← Finset.sum_subset hinc]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hmem := Finset.mem_Ioc.mp hn
        simp [hmem.1, hmem.2]
      · intro n hn hnot
        have hle : n ≤ gℓ := (Finset.mem_Icc.mp hn).2
        have hnotlt : ¬ ℓ * c * d < n := fun hlt ↦ hnot (Finset.mem_Ioc.mpr ⟨hlt, hle⟩)
        simp [hnotlt]
    rw [hsub]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp [ellPrimeLogWeight]
    split_ifs with h
    · have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one (Nat.cast_pos.mpr h.2.2.1.pos)
          (by exact_mod_cast h.2.2.1.ne_one)
      exact (inv_mul_cancel₀ hlog_ne).symm
    · simp
  have habel :
      (ellPrimeCount ℓ c d : ℝ) =
        ellTheta ℓ c d (gℓ : ℝ) / Real.log (gℓ : ℝ) +
          ∫ t in (2 : ℝ)..(gℓ : ℝ), ellTheta ℓ c d t / (t * Real.log t ^ 2) := by
    rw [hpi_sum]
    have hfl : ⌊(gℓ : ℝ)⌋₊ = gℓ := Nat.floor_natCast gℓ
    rw [← hfl]
    rw [sum_mul_eq_sub_integral_mul₁ (ellPrimeLogWeight ℓ c d) (ellPrimeLogWeight_zero ℓ c d)
      (ellPrimeLogWeight_one ℓ c d) (gℓ : ℝ) (f := fun t ↦ (Real.log t)⁻¹) ?hdiff ?hint,
      ← intervalIntegral.integral_of_le hgℓ_ge2]
    · have hderiv_eq :
          ∫ u in (2 : ℝ)..(gℓ : ℝ),
              deriv (fun t ↦ (Real.log t)⁻¹) u *
                ∑ n ∈ Finset.Icc 0 ⌊u⌋₊, ellPrimeLogWeight ℓ c d n =
            ∫ u in (2 : ℝ)..(gℓ : ℝ), -(ellTheta ℓ c d u / (u * Real.log u ^ 2)) := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le hgℓ_ge2] at hu
        rw [sum_Icc_ellPrimeLogWeight_eq_ellTheta,
          deriv_inv_log (by linarith [hu.1]) (by linarith [hu.1])]
        ring
      rw [hderiv_eq, intervalIntegral.integral_neg, sub_neg_eq_add,
        sum_Icc_ellPrimeLogWeight_eq_ellTheta, hfl, div_eq_mul_inv, mul_comm]
    · intro z hz
      have hz_pos : 0 < z := by linarith [hz.1]
      have hz_ne : z ≠ 0 := hz_pos.ne'
      have hlog_ne : Real.log z ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one hz_pos (by linarith [hz.1])
      fun_prop
    · refine ContinuousOn.integrableOn_Icc ?_
      refine ContinuousOn.congr (f := fun z ↦ -(z * Real.log z ^ 2)⁻¹) ?_ fun z hz ↦
        deriv_inv_log (by linarith [hz.1]) (by linarith [hz.1])
      intro z hz
      have hz_pos : 0 < z := by linarith [hz.1]
      have hz_ne : z ≠ 0 := hz_pos.ne'
      have hlog_ne : Real.log z ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one hz_pos (by linarith [hz.1])
      have hprod_ne : z * Real.log z ^ 2 ≠ 0 := mul_ne_zero hz_ne (pow_ne_zero 2 hlog_ne)
      exact ContinuousAt.continuousWithinAt (by fun_prop)
  rw [habel, integral_ellTheta_div_eq_from_two ℓ hc hcd]

/-! ### Chebyshev integral tail bound and prime-power comparison -/

private lemma ellFrobenius_cast_le_three_mul_succ {ℓ c d : ℕ} (hc : 3 ≤ c) (hcd : c < d) :
    (ellFrobenius ℓ c d : ℝ) ≤ 3 * ((ℓ : ℝ) + 1) * (ellFrobenius 0 c d : ℝ) := by
  have hgℓ_eq := ellFrobenius_eq_add (ℓ := ℓ) (c := c) (d := d) (by omega) (by omega)
  have hcd_le := mul_le_three_mul_ellFrobenius_zero hc hcd
  have hnat : ellFrobenius ℓ c d ≤ 3 * (ℓ + 1) * ellFrobenius 0 c d := by
    calc
      ellFrobenius ℓ c d = ℓ * (c * d) + ellFrobenius 0 c d := by rw [hgℓ_eq]; ring
      _ ≤ ℓ * (3 * ellFrobenius 0 c d) + ellFrobenius 0 c d := by gcongr
      _ ≤ 3 * (ℓ + 1) * ellFrobenius 0 c d := by nlinarith
  exact_mod_cast hnat

/-- Chebyshev integral tail estimate: for every `ℓ : ℕ`, there exists `C > 0` such that
for all `3 ≤ c < d`,
`0 ≤ ∫_{ℓ c d}^{g_ℓ(c, d)} ϑ_{ℓ,c,d}(t) / (t log² t) dt ≤ C * g_0(c, d) / (log g_0(c, d))²`. -/
theorem integral_ellTheta_div_mul_log_sq_le (ℓ : ℕ) :
    ∃ C > 0, ∀ {c d : ℕ}, 3 ≤ c → c < d →
      0 ≤ (∫ t in ((ℓ * c * d : ℕ) : ℝ)..(ellFrobenius ℓ c d : ℝ),
            ellTheta ℓ c d t / (t * Real.log t ^ 2)) ∧
      (∫ t in ((ℓ * c * d : ℕ) : ℝ)..(ellFrobenius ℓ c d : ℝ),
          ellTheta ℓ c d t / (t * Real.log t ^ 2)) ≤
        C * (ellFrobenius 0 c d : ℝ) / (Real.log (ellFrobenius 0 c d : ℝ)) ^ 2 := by
  obtain ⟨K₀, hK₀_ev⟩ := Chebyshev.integral_theta_div_log_sq_isBigO.bound
  rw [Filter.eventually_atTop] at hK₀_ev
  obtain ⟨X₀, hX₀⟩ := hK₀_ev
  let K : ℝ := max K₀ 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let X₁ : ℝ := max X₀ 4
  have hX₁_ge4 : 4 ≤ X₁ := le_max_right _ _
  have hX₁_pos : 0 < X₁ := by linarith
  let L : ℝ := 3 * ((ℓ : ℝ) + 1)
  have hL_ge3 : 3 ≤ L := by dsimp [L]; nlinarith
  let C_small : ℝ := Real.log 4 * X₁ / (Real.log 2) ^ 2 * (Real.log X₁) ^ 2
  let C_tot : ℝ := max (K * L) C_small
  have hC_tot_pos : 0 < C_tot := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_tot, hC_tot_pos, fun {c d} hc hcd ↦ ?_⟩
  set g₀ : ℕ := ellFrobenius 0 c d
  set gℓ : ℕ := ellFrobenius ℓ c d
  have hg₀5 : 5 ≤ g₀ := five_le_ellFrobenius_zero hc hcd
  have hgℓ_eq : gℓ = ℓ * c * d + g₀ :=
    ellFrobenius_eq_add (ℓ := ℓ) (c := c) (d := d) (by omega) (by omega)
  have hg₀_pos : (0 : ℝ) < g₀ := Nat.cast_pos.mpr (by omega)
  have hgℓ_ge5 : (5 : ℝ) ≤ (gℓ : ℝ) := by exact_mod_cast (by omega : 5 ≤ gℓ)
  have hM_le_gℓ : ((ℓ * c * d : ℕ) : ℝ) ≤ (gℓ : ℝ) := by exact_mod_cast (by omega : ℓ * c * d ≤ gℓ)
  have hlog_g₀_ge1 : 1 ≤ Real.log (g₀ : ℝ) := one_le_log_of_five_le (by exact_mod_cast hg₀5)
  have hlog_g₀_pos : 0 < Real.log (g₀ : ℝ) := by linarith
  have hgℓ_le_Lg₀ : (gℓ : ℝ) ≤ L * (g₀ : ℝ) := ellFrobenius_cast_le_three_mul_succ hc hcd
  have hnonneg :
      0 ≤ ∫ t in ((ℓ * c * d : ℕ) : ℝ)..(gℓ : ℝ), ellTheta ℓ c d t / (t * Real.log t ^ 2) := by
    refine intervalIntegral.integral_nonneg hM_le_gℓ fun t ht ↦ ?_
    exact div_nonneg (ellTheta_nonneg ℓ c d t)
      (mul_nonneg (le_trans (Nat.cast_nonneg _) ht.1) (sq_nonneg _))
  refine ⟨hnonneg, ?_⟩
  have hle_from2 :
      (∫ t in ((ℓ * c * d : ℕ) : ℝ)..(gℓ : ℝ), ellTheta ℓ c d t / (t * Real.log t ^ 2)) ≤
        ∫ t in (2 : ℝ)..(gℓ : ℝ), Chebyshev.theta t / (t * Real.log t ^ 2) := by
    rw [integral_ellTheta_div_eq_from_two ℓ hc hcd]
    refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun t ht ↦ ?_
    · rw [intervalIntegrable_iff, Set.uIoc_of_le (by linarith)]
      exact (integrableOn_ellTheta_div_mul_log_sq ℓ c d (gℓ : ℝ)).mono_set Set.Ioc_subset_Icc_self
    · rw [intervalIntegrable_iff, Set.uIoc_of_le (by linarith)]
      exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq (gℓ : ℝ)).mono_set
        Set.Ioc_subset_Icc_self
    · exact div_le_div_of_nonneg_right (ellTheta_le_chebyshev_theta ℓ c d t)
        (mul_nonneg (by linarith [ht.1]) (sq_nonneg _))
  have hgℓ_ge_g₀ : (g₀ : ℝ) ≤ (gℓ : ℝ) := by exact_mod_cast (by omega : g₀ ≤ gℓ)
  have hlog_mono : Real.log (g₀ : ℝ) ≤ Real.log (gℓ : ℝ) := Real.log_le_log hg₀_pos hgℓ_ge_g₀
  rcases le_or_gt X₁ (gℓ : ℝ) with hbig | hsmall
  · have hbd := hX₀ (gℓ : ℝ) ((le_max_left _ _).trans hbig)
    simp only [Real.norm_eq_abs] at hbd
    have hint_nn : 0 ≤ ∫ t in (2 : ℝ)..(gℓ : ℝ), Chebyshev.theta t / (t * Real.log t ^ 2) :=
      intervalIntegral.integral_nonneg (by linarith) fun t ht ↦
        div_nonneg (Chebyshev.theta_nonneg t) (mul_nonneg (by linarith [ht.1]) (sq_nonneg _))
    rw [abs_of_nonneg hint_nn,
      abs_of_nonneg (div_nonneg (by linarith) (sq_nonneg _))] at hbd
    have hK₀_le : K₀ * ((gℓ : ℝ) / (Real.log (gℓ : ℝ)) ^ 2) ≤
        K * ((gℓ : ℝ) / (Real.log (gℓ : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hlog_sq_le : (Real.log (g₀ : ℝ)) ^ 2 ≤ (Real.log (gℓ : ℝ)) ^ 2 := by nlinarith
    calc
      (∫ t in ((ℓ * c * d : ℕ) : ℝ)..(gℓ : ℝ), ellTheta ℓ c d t / (t * Real.log t ^ 2))
          ≤ ∫ t in (2 : ℝ)..(gℓ : ℝ), Chebyshev.theta t / (t * Real.log t ^ 2) := hle_from2
      _ ≤ K * ((gℓ : ℝ) / (Real.log (gℓ : ℝ)) ^ 2) := hbd.trans hK₀_le
      _ ≤ K * ((L * (g₀ : ℝ)) / (Real.log (g₀ : ℝ)) ^ 2) := by
          gcongr
      _ = (K * L) * (g₀ : ℝ) / (Real.log (g₀ : ℝ)) ^ 2 := by ring
      _ ≤ C_tot * (g₀ : ℝ) / (Real.log (g₀ : ℝ)) ^ 2 := by
          gcongr
          exact le_max_left _ _
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_g₀_le : Real.log (g₀ : ℝ) ≤ Real.log X₁ :=
      Real.log_le_log hg₀_pos (hgℓ_ge_g₀.trans hsmall.le)
    have hbound_int :
        (∫ t in (2 : ℝ)..(gℓ : ℝ), Chebyshev.theta t / (t * Real.log t ^ 2)) ≤
          Real.log 4 * X₁ / (Real.log 2) ^ 2 := by
      have hmono :
          (∫ t in (2 : ℝ)..(gℓ : ℝ), Chebyshev.theta t / (t * Real.log t ^ 2)) ≤
            ∫ _ in (2 : ℝ)..(gℓ : ℝ), Real.log 4 / (Real.log 2) ^ 2 := by
        refine intervalIntegral.integral_mono_on (by linarith) ?_
          (intervalIntegrable_const (μ := MeasureTheory.volume)) fun t ht ↦ ?_
        · rw [intervalIntegrable_iff, Set.uIoc_of_le (by linarith)]
          exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq (gℓ : ℝ)).mono_set
            Set.Ioc_subset_Icc_self
        · have ht_pos : 0 < t := by linarith [ht.1]
          have hlog2_le : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht.1
          have h1 : Chebyshev.theta t / (t * Real.log t ^ 2) ≤
              (Real.log 4 * t) / (t * Real.log t ^ 2) :=
            div_le_div_of_nonneg_right (Chebyshev.theta_le_log4_mul_x ht_pos.le) (by positivity)
          have h2 : (Real.log 4 * t) / (t * Real.log t ^ 2) = Real.log 4 / Real.log t ^ 2 := by
            field_simp [ht_pos.ne']
          rw [h2] at h1
          exact h1.trans (div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num))
            (sq_pos_of_pos hlog2_pos) (by nlinarith))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      calc
        (∫ t in (2 : ℝ)..(gℓ : ℝ), Chebyshev.theta t / (t * Real.log t ^ 2))
            ≤ ((gℓ : ℝ) - 2) * (Real.log 4 / (Real.log 2) ^ 2) := hmono
        _ ≤ X₁ * (Real.log 4 / (Real.log 2) ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = Real.log 4 * X₁ / (Real.log 2) ^ 2 := by ring
    have hg₀1 : (1 : ℝ) ≤ (g₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ g₀)
    have hlog_sq_ratio : (Real.log (g₀ : ℝ)) ^ 2 ≤ (Real.log X₁) ^ 2 := by nlinarith
    have hC_small_ge :
        Real.log 4 * X₁ / (Real.log 2) ^ 2 ≤
          C_small * (g₀ : ℝ) / (Real.log (g₀ : ℝ)) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hlog_g₀_pos)]
      dsimp [C_small]
      calc
        Real.log 4 * X₁ / (Real.log 2) ^ 2 * (Real.log (g₀ : ℝ)) ^ 2
            ≤ Real.log 4 * X₁ / (Real.log 2) ^ 2 * (Real.log X₁) ^ 2 :=
              mul_le_mul_of_nonneg_left hlog_sq_ratio (by positivity)
        _ = (Real.log 4 * X₁ / (Real.log 2) ^ 2 * (Real.log X₁) ^ 2) * 1 := (mul_one _).symm
        _ ≤ (Real.log 4 * X₁ / (Real.log 2) ^ 2 * (Real.log X₁) ^ 2) * (g₀ : ℝ) :=
              mul_le_mul_of_nonneg_left hg₀1 (by positivity)
    calc
      (∫ t in ((ℓ * c * d : ℕ) : ℝ)..(gℓ : ℝ), ellTheta ℓ c d t / (t * Real.log t ^ 2))
          ≤ ∫ t in (2 : ℝ)..(gℓ : ℝ), Chebyshev.theta t / (t * Real.log t ^ 2) := hle_from2
      _ ≤ Real.log 4 * X₁ / (Real.log 2) ^ 2 := hbound_int
      _ ≤ C_small * (g₀ : ℝ) / (Real.log (g₀ : ℝ)) ^ 2 := hC_small_ge
      _ ≤ C_tot * (g₀ : ℝ) / (Real.log (g₀ : ℝ)) ^ 2 := by
          gcongr
          exact le_max_right _ _

/-- Prime-power difference estimate: for every `ℓ : ℕ`, there exists `C > 0`
such that for all `3 ≤ c < d`,
`0 ≤ ψ_{ℓ,c,d} - ϑ_{ℓ,c,d}(g_ℓ(c, d)) ≤ C * √(g_0(c, d))`. -/
theorem ellPsi_sub_ellTheta_le_mul_sqrt (ℓ : ℕ) :
    ∃ C > 0, ∀ {c d : ℕ}, 3 ≤ c → c < d →
      0 ≤ ellPsi ℓ c d - ellTheta ℓ c d (ellFrobenius ℓ c d) ∧
      ellPsi ℓ c d - ellTheta ℓ c d (ellFrobenius ℓ c d) ≤
        C * Real.sqrt (ellFrobenius 0 c d : ℝ) := by
  obtain ⟨C₀, hC₀⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let K : ℝ := max C₀ 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let L : ℝ := 3 * ((ℓ : ℝ) + 1)
  have hL_pos : 0 < L := by dsimp [L]; positivity
  refine ⟨K * Real.sqrt L, by positivity, fun {c d} hc hcd ↦ ?_⟩
  set g₀ : ℕ := ellFrobenius 0 c d
  set gℓ : ℕ := ellFrobenius ℓ c d
  refine ⟨sub_nonneg.mpr (ellTheta_at_ellFrobenius_le_ellPsi ℓ c d), ?_⟩
  have hdiff_le_cheb :
      ellPsi ℓ c d - ellTheta ℓ c d (gℓ : ℝ) ≤
        Chebyshev.psi (gℓ : ℝ) - Chebyshev.theta (gℓ : ℝ) := by
    rw [ellPsi_sub_ellTheta_at_ellFrobenius]
    have hcheb_diff :
        Chebyshev.psi (gℓ : ℝ) - Chebyshev.theta (gℓ : ℝ) =
          ∑ n ∈ (Finset.Ioc 0 gℓ).filter (fun n ↦ ¬ n.Prime),
            ArithmeticFunction.vonMangoldt n := by
      rw [Chebyshev.psi, Chebyshev.theta, Nat.floor_natCast]
      have htheta_eq :
          ∑ p ∈ (Finset.Ioc 0 gℓ).filter Nat.Prime, Real.log p =
            ∑ p ∈ (Finset.Ioc 0 gℓ).filter Nat.Prime, ArithmeticFunction.vonMangoldt p := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        exact (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
      rw [htheta_eq]
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 gℓ) Nat.Prime
        ArithmeticFunction.vonMangoldt
      linarith
    rw [hcheb_diff]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
    exact ⟨⟨by omega, hn.1.2⟩, hn.2.1⟩
  have hgℓ_le_Lg₀ : (gℓ : ℝ) ≤ L * (g₀ : ℝ) := ellFrobenius_cast_le_three_mul_succ hc hcd
  calc
    ellPsi ℓ c d - ellTheta ℓ c d (gℓ : ℝ)
        ≤ Chebyshev.psi (gℓ : ℝ) - Chebyshev.theta (gℓ : ℝ) := hdiff_le_cheb
    _ ≤ C₀ * Real.sqrt (gℓ : ℝ) := hC₀ (gℓ : ℝ)
    _ ≤ K * Real.sqrt (gℓ : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    _ ≤ K * Real.sqrt (L * (g₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgℓ_le_Lg₀) hK_pos.le
    _ = K * Real.sqrt L * Real.sqrt (g₀ : ℝ) := by
        rw [Real.sqrt_mul hL_pos.le, mul_assoc]

/-! ### Asymptotics for $\pi_{\ell,c,d}$ and $\pi(g_\ell(c, d))$ -/

/-- Quantitative error bound comparing restricted primes with the weighted Chebyshev sum:
`|\pi_{\ell,c,d} - \psi_{\ell,c,d} / \log g_\ell(c, d)| \le
C_\ell (\sqrt{g_0(c, d)} / \log g_0(c, d) + g_0(c, d) / (\log g_0(c, d))^2)`. -/
theorem ellPrimeCount_sub_ellPsi_div_log_le (ℓ : ℕ) :
    ∃ C > 0, ∀ {c d : ℕ}, 3 ≤ c → c < d → Nat.Coprime c d →
      |(ellPrimeCount ℓ c d : ℝ) - ellPsi ℓ c d / Real.log (ellFrobenius ℓ c d : ℝ)| ≤
        C * (Real.sqrt (ellFrobenius 0 c d : ℝ) / Real.log (ellFrobenius 0 c d : ℝ) +
          (ellFrobenius 0 c d : ℝ) / (Real.log (ellFrobenius 0 c d : ℝ)) ^ 2) := by
  obtain ⟨C₂, hC₂, hint⟩ := integral_ellTheta_div_mul_log_sq_le ℓ
  obtain ⟨C₃, hC₃, hdiff⟩ := ellPsi_sub_ellTheta_le_mul_sqrt ℓ
  refine ⟨max C₂ C₃, lt_of_lt_of_le hC₂ (le_max_left _ _), fun {c d} hc hcd hcop ↦ ?_⟩
  set g₀ : ℕ := ellFrobenius 0 c d
  set gℓ : ℕ := ellFrobenius ℓ c d
  have hg₀5 : 5 ≤ g₀ := five_le_ellFrobenius_zero hc hcd
  have hgℓ_eq : gℓ = ℓ * c * d + g₀ :=
    ellFrobenius_eq_add (ℓ := ℓ) (c := c) (d := d) (by omega) (by omega)
  have hg₀_pos : (0 : ℝ) < g₀ := Nat.cast_pos.mpr (by omega)
  have hlog_g₀_pos : 0 < Real.log (g₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < g₀))
  have hlog_mono : Real.log (g₀ : ℝ) ≤ Real.log (gℓ : ℝ) :=
    Real.log_le_log hg₀_pos (by exact_mod_cast (by omega : g₀ ≤ gℓ))
  have hlog_gℓ_pos : 0 < Real.log (gℓ : ℝ) := lt_of_lt_of_le hlog_g₀_pos hlog_mono
  have hE1 := ellPrimeCount_eq_ellTheta_div_log_add_integral ℓ hc hcd hcop
  obtain ⟨hI_nn, hI_ub⟩ := hint hc hcd
  obtain ⟨hD_nn, hD_ub⟩ := hdiff hc hcd
  have hrew :
      (ellPrimeCount ℓ c d : ℝ) - ellPsi ℓ c d / Real.log (gℓ : ℝ) =
        -((ellPsi ℓ c d - ellTheta ℓ c d (gℓ : ℝ)) / Real.log (gℓ : ℝ)) +
          ∫ t in ((ℓ * c * d : ℕ) : ℝ)..(gℓ : ℝ), ellTheta ℓ c d t / (t * Real.log t ^ 2) := by
    rw [hE1]
    ring
  rw [hrew]
  have htri := abs_add_le
    (-((ellPsi ℓ c d - ellTheta ℓ c d (gℓ : ℝ)) / Real.log (gℓ : ℝ)))
    (∫ t in ((ℓ * c * d : ℕ) : ℝ)..(gℓ : ℝ), ellTheta ℓ c d t / (t * Real.log t ^ 2))
  rw [abs_neg, abs_of_nonneg (div_nonneg hD_nn hlog_gℓ_pos.le), abs_of_nonneg hI_nn] at htri
  have hterm1 :
      (ellPsi ℓ c d - ellTheta ℓ c d (gℓ : ℝ)) / Real.log (gℓ : ℝ) ≤
        C₃ * (Real.sqrt (g₀ : ℝ) / Real.log (g₀ : ℝ)) := by
    calc
      (ellPsi ℓ c d - ellTheta ℓ c d (gℓ : ℝ)) / Real.log (gℓ : ℝ)
          ≤ (C₃ * Real.sqrt (g₀ : ℝ)) / Real.log (g₀ : ℝ) :=
            div_le_div₀ (by positivity) hD_ub hlog_g₀_pos hlog_mono
      _ = C₃ * (Real.sqrt (g₀ : ℝ) / Real.log (g₀ : ℝ)) := by ring
  have hterm2 :
      (∫ t in ((ℓ * c * d : ℕ) : ℝ)..(gℓ : ℝ), ellTheta ℓ c d t / (t * Real.log t ^ 2)) ≤
        C₂ * ((g₀ : ℝ) / (Real.log (g₀ : ℝ)) ^ 2) := by
    simpa [mul_div_assoc] using hI_ub
  calc
    |-((ellPsi ℓ c d - ellTheta ℓ c d (gℓ : ℝ)) / Real.log (gℓ : ℝ)) +
        ∫ t in ((ℓ * c * d : ℕ) : ℝ)..(gℓ : ℝ), ellTheta ℓ c d t / (t * Real.log t ^ 2)|
        ≤ C₃ * (Real.sqrt (g₀ : ℝ) / Real.log (g₀ : ℝ)) +
            C₂ * ((g₀ : ℝ) / (Real.log (g₀ : ℝ)) ^ 2) := by linarith
    _ ≤ max C₂ C₃ * (Real.sqrt (g₀ : ℝ) / Real.log (g₀ : ℝ)) +
          max C₂ C₃ * ((g₀ : ℝ) / (Real.log (g₀ : ℝ)) ^ 2) := by
        gcongr
        · exact le_max_right _ _
        · exact le_max_left _ _
    _ = max C₂ C₃ * (Real.sqrt (g₀ : ℝ) / Real.log (g₀ : ℝ) +
          (g₀ : ℝ) / (Real.log (g₀ : ℝ)) ^ 2) := by ring

private lemma tendsto_ellFrobenius_zero_atTop :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ (ellFrobenius 0 p.1 p.2 : ℝ))
      coprimePairFilter Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  rw [eventually_coprimePairFilter]
  refine ⟨max 3 (Nat.ceil B), fun c d hcN _ hcd _ ↦ ?_⟩
  have hc3 : 3 ≤ c := (le_max_left _ _).trans hcN
  have hge : c ≤ ellFrobenius 0 c d := (hcd.trans (ellFrobenius_zero_ge_d hc3 hcd)).le
  have hB : B ≤ (c : ℝ) :=
    (Nat.le_ceil B).trans (by exact_mod_cast (le_max_right 3 _).trans hcN)
  exact hB.trans (by exact_mod_cast hge)

private lemma tendsto_ellFrobenius_atTop (ℓ : ℕ) :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ (ellFrobenius ℓ p.1 p.2 : ℝ))
      coprimePairFilter Filter.atTop := by
  refine Filter.tendsto_atTop_mono' coprimePairFilter ?_ tendsto_ellFrobenius_zero_atTop
  rw [Filter.EventuallyLE, eventually_coprimePairFilter]
  refine ⟨3, fun c d hc3 _ hcd _ ↦ ?_⟩
  have heq := ellFrobenius_eq_add (ℓ := ℓ) (c := c) (d := d) (by omega) (by omega)
  exact_mod_cast (by omega : ellFrobenius 0 c d ≤ ellFrobenius ℓ c d)

/-- Asymptotic equivalence transferring the weighted Chebyshev asymptotic to restricted primes:
`\pi_{\ell,c,d} \sim \tfrac{1}{2} g_0(c, d) / \log g_\ell(c, d)` along `coprimePairFilter`. -/
theorem ellPrimeCount_isEquivalent_half_div_log (ℓ : ℕ) :
    Asymptotics.IsEquivalent coprimePairFilter
      (fun p : ℕ × ℕ ↦ (ellPrimeCount ℓ p.1 p.2 : ℝ))
      (fun p : ℕ × ℕ ↦ ((ellFrobenius 0 p.1 p.2 : ℝ) / 2) /
        Real.log (ellFrobenius ℓ p.1 p.2 : ℝ)) := by
  have hpsi_div :
      Asymptotics.IsEquivalent coprimePairFilter
        (fun p : ℕ × ℕ ↦ ellPsi ℓ p.1 p.2 / Real.log (ellFrobenius ℓ p.1 p.2 : ℝ))
        (fun p : ℕ × ℕ ↦ ((ellFrobenius 0 p.1 p.2 : ℝ) / 2) /
          Real.log (ellFrobenius ℓ p.1 p.2 : ℝ)) :=
    (ellPsi_isEquivalent ℓ).div Asymptotics.IsEquivalent.refl
  have hdiff_o :
      (fun p : ℕ × ℕ ↦ (ellPrimeCount ℓ p.1 p.2 : ℝ) -
          ellPsi ℓ p.1 p.2 / Real.log (ellFrobenius ℓ p.1 p.2 : ℝ)) =o[coprimePairFilter]
        (fun p : ℕ × ℕ ↦ ((ellFrobenius 0 p.1 p.2 : ℝ) / 2) /
          Real.log (ellFrobenius ℓ p.1 p.2 : ℝ)) := by
    obtain ⟨C, hC, hbd⟩ := ellPrimeCount_sub_ellPsi_div_log_le ℓ
    let L : ℝ := 3 * ((ℓ : ℝ) + 1)
    have hL_ge3 : 3 ≤ L := by dsimp [L]; nlinarith
    have hL_pos : 0 < L := by linarith
    have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    let M₁ : ℝ := (4 * C * (1 + Real.log L) / ε) ^ 2
    let M₂ : ℝ := Real.exp (4 * C * (1 + Real.log L) / ε)
    let N : ℕ := max 3 (Nat.ceil (max M₁ M₂))
    rw [eventually_coprimePairFilter]
    refine ⟨N, fun c d hcN _ hcd hcop ↦ ?_⟩
    set g₀ : ℕ := ellFrobenius 0 c d
    set gℓ : ℕ := ellFrobenius ℓ c d
    have hc3 : 3 ≤ c := (le_max_left _ _).trans hcN
    have hg₀5 : 5 ≤ g₀ := five_le_ellFrobenius_zero hc3 hcd
    have hg₀_ge_c : c ≤ g₀ := (hcd.trans (ellFrobenius_zero_ge_d hc3 hcd)).le
    have hg₀_pos : (0 : ℝ) < g₀ := Nat.cast_pos.mpr (by omega)
    have hgℓ_eq : gℓ = ℓ * c * d + g₀ :=
      ellFrobenius_eq_add (ℓ := ℓ) (c := c) (d := d) (by omega) (by omega)
    have hlog_g₀_ge1 : 1 ≤ Real.log (g₀ : ℝ) := one_le_log_of_five_le (by exact_mod_cast hg₀5)
    have hlog_g₀_pos : 0 < Real.log (g₀ : ℝ) := by linarith
    have hgℓ_le_Lg₀ : (gℓ : ℝ) ≤ L * (g₀ : ℝ) := ellFrobenius_cast_le_three_mul_succ hc3 hcd
    have hlog_gℓ_le : Real.log (gℓ : ℝ) ≤ (1 + Real.log L) * Real.log (g₀ : ℝ) := by
      have h1 : Real.log (gℓ : ℝ) ≤ Real.log (L * (g₀ : ℝ)) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) hgℓ_le_Lg₀
      rw [Real.log_mul hL_pos.ne' hg₀_pos.ne'] at h1
      have h2 : Real.log L ≤ Real.log L * Real.log (g₀ : ℝ) := by
        calc
          Real.log L = Real.log L * 1 := (mul_one _).symm
          _ ≤ Real.log L * Real.log (g₀ : ℝ) := mul_le_mul_of_nonneg_left hlog_g₀_ge1 hlogL_nn
      linarith
    have hlog_gℓ_pos : 0 < Real.log (gℓ : ℝ) :=
      lt_of_lt_of_le hlog_g₀_pos (Real.log_le_log hg₀_pos (by exact_mod_cast (by omega : g₀ ≤ gℓ)))
    have hM_le_g₀ : max M₁ M₂ ≤ (g₀ : ℝ) := by
      have h1 : Nat.ceil (max M₁ M₂) ≤ c := (le_max_right _ _).trans hcN
      have h2 : (Nat.ceil (max M₁ M₂) : ℝ) ≤ (c : ℝ) := by exact_mod_cast h1
      exact ((Nat.le_ceil _).trans h2).trans (by exact_mod_cast hg₀_ge_c)
    have hM₁_le : M₁ ≤ (g₀ : ℝ) := (le_max_left _ _).trans hM_le_g₀
    have hM₂_le : M₂ ≤ (g₀ : ℝ) := (le_max_right _ _).trans hM_le_g₀
    have hsqrt_ge : 4 * C * (1 + Real.log L) / ε ≤ Real.sqrt (g₀ : ℝ) := by
      have hnn : 0 ≤ 4 * C * (1 + Real.log L) / ε := by positivity
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt hM₁_le
    have hlog_ge : 4 * C * (1 + Real.log L) / ε ≤ Real.log (g₀ : ℝ) := by
      simpa [M₂, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hM₂_le
    have hinv_ratio : (Real.log (g₀ : ℝ))⁻¹ ≤ (1 + Real.log L) / Real.log (gℓ : ℝ) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hlog_g₀_pos hlog_gℓ_pos]
      linarith
    have hterm1 :
        C * (Real.sqrt (g₀ : ℝ) / Real.log (g₀ : ℝ)) ≤
          (ε / 2) * (((g₀ : ℝ) / 2) / Real.log (gℓ : ℝ)) := by
      have h1 : 4 * C * (1 + Real.log L) ≤ ε * Real.sqrt (g₀ : ℝ) :=
        (div_le_iff₀' hε).mp hsqrt_ge
      have h2 : C * Real.sqrt (g₀ : ℝ) * (1 + Real.log L) ≤ (ε / 4) * (g₀ : ℝ) := by
        have hsq : Real.sqrt (g₀ : ℝ) * Real.sqrt (g₀ : ℝ) = (g₀ : ℝ) :=
          Real.mul_self_sqrt hg₀_pos.le
        nlinarith [Real.sqrt_nonneg (g₀ : ℝ)]
      calc
        C * (Real.sqrt (g₀ : ℝ) / Real.log (g₀ : ℝ))
            = C * Real.sqrt (g₀ : ℝ) * (Real.log (g₀ : ℝ))⁻¹ := by ring
        _ ≤ C * Real.sqrt (g₀ : ℝ) * ((1 + Real.log L) / Real.log (gℓ : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv_ratio (by positivity)
        _ = (C * Real.sqrt (g₀ : ℝ) * (1 + Real.log L)) / Real.log (gℓ : ℝ) := by ring
        _ ≤ ((ε / 4) * (g₀ : ℝ)) / Real.log (gℓ : ℝ) :=
            div_le_div_of_nonneg_right h2 hlog_gℓ_pos.le
        _ = (ε / 2) * (((g₀ : ℝ) / 2) / Real.log (gℓ : ℝ)) := by ring
    have hterm2 :
        C * ((g₀ : ℝ) / (Real.log (g₀ : ℝ)) ^ 2) ≤
          (ε / 2) * (((g₀ : ℝ) / 2) / Real.log (gℓ : ℝ)) := by
      have h1 : 4 * C * (1 + Real.log L) ≤ ε * Real.log (g₀ : ℝ) :=
        (div_le_iff₀' hε).mp hlog_ge
      have h2 : C * (1 + Real.log L) / Real.log (g₀ : ℝ) ≤ ε / 4 := by
        rw [div_le_iff₀ hlog_g₀_pos]
        linarith
      calc
        C * ((g₀ : ℝ) / (Real.log (g₀ : ℝ)) ^ 2)
            = (C / Real.log (g₀ : ℝ)) * (g₀ : ℝ) * (Real.log (g₀ : ℝ))⁻¹ := by ring
        _ ≤ (C / Real.log (g₀ : ℝ)) * (g₀ : ℝ) * ((1 + Real.log L) / Real.log (gℓ : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv_ratio (by positivity)
        _ = (C * (1 + Real.log L) / Real.log (g₀ : ℝ)) * ((g₀ : ℝ) / Real.log (gℓ : ℝ)) := by ring
        _ ≤ (ε / 4) * ((g₀ : ℝ) / Real.log (gℓ : ℝ)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (ε / 2) * (((g₀ : ℝ) / 2) / Real.log (gℓ : ℝ)) := by ring
    simp only [Real.norm_eq_abs, abs_of_pos (div_pos (half_pos hg₀_pos) hlog_gℓ_pos)]
    have hmain := hbd hc3 hcd hcop
    calc
      |(ellPrimeCount ℓ c d : ℝ) - ellPsi ℓ c d / Real.log (gℓ : ℝ)|
          ≤ C * (Real.sqrt (g₀ : ℝ) / Real.log (g₀ : ℝ) +
              (g₀ : ℝ) / (Real.log (g₀ : ℝ)) ^ 2) := hmain
      _ = C * (Real.sqrt (g₀ : ℝ) / Real.log (g₀ : ℝ)) +
            C * ((g₀ : ℝ) / (Real.log (g₀ : ℝ)) ^ 2) := by ring
      _ ≤ (ε / 2) * (((g₀ : ℝ) / 2) / Real.log (gℓ : ℝ)) +
            (ε / 2) * (((g₀ : ℝ) / 2) / Real.log (gℓ : ℝ)) := add_le_add hterm1 hterm2
      _ = ε * (((g₀ : ℝ) / 2) / Real.log (gℓ : ℝ)) := by ring
  have hsum := hpsi_div.add_isLittleO hdiff_o
  refine hsum.congr_left ?_
  exact Filter.Eventually.of_forall fun p ↦ by simp

/-- Classical Prime Number Theorem along `atTop`: `\pi(\lfloor x \rfloor) \sim x / \log x`. -/
private lemma primeCounting_floor_isEquivalent_atTop :
    Asymptotics.IsEquivalent Filter.atTop
      (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ))
      (fun x : ℝ ↦ x / Real.log x) := by
  have htheta_equiv :
      Asymptotics.IsEquivalent Filter.atTop Chebyshev.theta (fun x : ℝ ↦ x) := by
    obtain ⟨c, C, hc, hC, hbd⟩ := Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log
    rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
    intro ε hε
    rw [Filter.eventually_atTop]
    let X : ℝ := max 2 (Real.exp ((C / (ε * c)) ^ 2))
    refine ⟨X, fun x hx ↦ ?_⟩
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hx_pos : 0 < x := by linarith
    have hlog_ge : (C / (ε * c)) ^ 2 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx)
    have hsqrt_ge : C / (ε * c) ≤ Real.sqrt (Real.log x) := by
      have hnn : 0 ≤ C / (ε * c) := by positivity
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt hlog_ge
    have hexp_ge : C / ε ≤ Real.exp (c * Real.sqrt (Real.log x)) := by
      have hmul : C / ε ≤ c * Real.sqrt (Real.log x) := by
        have := (div_le_iff₀ (mul_pos hε hc)).mp hsqrt_ge
        rw [div_le_iff₀ hε]
        linarith
      linarith [Real.add_one_le_exp (c * Real.sqrt (Real.log x))]
    have hexp_le : Real.exp (-c * Real.sqrt (Real.log x)) ≤ ε / C := by
      have hrew : -c * Real.sqrt (Real.log x) = -(c * Real.sqrt (Real.log x)) := by ring
      rw [hrew, Real.exp_neg]
      simpa [inv_div] using inv_anti₀ (div_pos hC hε) hexp_ge
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_pos hx_pos]
    calc
      |Chebyshev.theta x - x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := hbd x hx2
      _ ≤ C * x * (ε / C) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = ε * x := by field_simp [hC.ne']
  have htheta_div :
      Asymptotics.IsEquivalent Filter.atTop
        (fun x : ℝ ↦ Chebyshev.theta x / Real.log x)
        (fun x : ℝ ↦ x / Real.log x) :=
    htheta_equiv.div Asymptotics.IsEquivalent.refl
  have hdiff_o :
      (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x) =o[Filter.atTop]
        (fun x : ℝ ↦ x / Real.log x) := by
    refine Chebyshev.primeCounting_sub_theta_div_log_isBigO.trans_isLittleO ?_
    refine Asymptotics.isLittleO_iff_tendsto' (by simp) |>.mpr ?_
    refine Filter.Tendsto.congr' (f₁ := fun x ↦ (Real.log x)⁻¹) ?_
      Real.tendsto_log_atTop.inv_tendsto_atTop
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos hx
    field_simp [hx_pos.ne', hlog_pos.ne']
  have hsum := htheta_div.add_isLittleO hdiff_o
  refine hsum.congr_left ?_
  exact Filter.Eventually.of_forall fun x ↦ by simp

/-- Prime Number Theorem asymptotic for the `ℓ`-Frobenius number:
`\pi(g_\ell(c, d)) \sim g_\ell(c, d) / \log g_\ell(c, d)` along `coprimePairFilter`. -/
theorem primeCounting_ellFrobenius_isEquivalent_div_log (ℓ : ℕ) :
    Asymptotics.IsEquivalent coprimePairFilter
      (fun p : ℕ × ℕ ↦ (Nat.primeCounting (ellFrobenius ℓ p.1 p.2) : ℝ))
      (fun p : ℕ × ℕ ↦ (ellFrobenius ℓ p.1 p.2 : ℝ) / Real.log (ellFrobenius ℓ p.1 p.2 : ℝ)) := by
  have hcomp := primeCounting_floor_isEquivalent_atTop.comp_tendsto (tendsto_ellFrobenius_atTop ℓ)
  simpa only [Function.comp_def, Nat.floor_natCast] using hcomp

/-- Asymptotic ratio of `g_ℓ(c, d)` and `(ℓ + 1) * g_0(c, d)`:
`g_\ell(c, d) \sim (\ell + 1) g_0(c, d)` along `coprimePairFilter`. -/
theorem ellFrobenius_isEquivalent_succ_mul_zero (ℓ : ℕ) :
    Asymptotics.IsEquivalent coprimePairFilter
      (fun p : ℕ × ℕ ↦ (ellFrobenius ℓ p.1 p.2 : ℝ))
      (fun p : ℕ × ℕ ↦ ((ℓ : ℝ) + 1) * (ellFrobenius 0 p.1 p.2 : ℝ)) := by
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro ε hε
  let N : ℕ := max 3 (Nat.ceil (6 / ε))
  rw [eventually_coprimePairFilter]
  refine ⟨N, fun c d hcN _ hcd _ ↦ ?_⟩
  have hc3 : 3 ≤ c := (le_max_left _ _).trans hcN
  have hg₀5 : 5 ≤ ellFrobenius 0 c d := five_le_ellFrobenius_zero hc3 hcd
  have hg₀_pos : (0 : ℝ) < ellFrobenius 0 c d := Nat.cast_pos.mpr (by omega)
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr (by omega)
  have hdiff_eq :
      (ellFrobenius ℓ c d : ℝ) - ((ℓ : ℝ) + 1) * (ellFrobenius 0 c d : ℝ) =
        (ℓ : ℝ) * ((c : ℝ) + (d : ℝ)) := by
    have hzℓ := ellFrobenius_cast_int (ℓ := ℓ) (c := c) (d := d) (by omega) (by omega)
    have hz0 := ellFrobenius_cast_int (ℓ := 0) (c := c) (d := d) (by omega) (by omega)
    have hRℓ : (ellFrobenius ℓ c d : ℝ) = ((ℓ : ℝ) + 1) * c * d - c - d := by
      exact_mod_cast hzℓ
    have hR0 : (ellFrobenius 0 c d : ℝ) = (c : ℝ) * d - c - d := by
      have : ((ellFrobenius 0 c d : ℤ) : ℝ) = (((0 + 1 : ℤ) * c * d - c - d : ℤ) : ℝ) := by
        exact_mod_cast hz0
      push_cast at this
      linarith
    rw [hRℓ, hR0]
    ring
  have hcd_le : (c : ℝ) * (d : ℝ) ≤ 3 * (ellFrobenius 0 c d : ℝ) := by
    exact_mod_cast mul_le_three_mul_ellFrobenius_zero hc3 hcd
  have h6_le : 6 / ε ≤ (c : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 3 _).trans hcN)
  have h6_mul : 6 ≤ ε * (c : ℝ) := (div_le_iff₀' hε).mp h6_le
  have hsum_le : (c : ℝ) + (d : ℝ) ≤ 6 * (ellFrobenius 0 c d : ℝ) / (c : ℝ) := by
    rw [le_div_iff₀ hc_pos]
    have hc_lt_d : (c : ℝ) < (d : ℝ) := by exact_mod_cast hcd
    nlinarith
  have hsum_eps : (c : ℝ) + (d : ℝ) ≤ ε * (ellFrobenius 0 c d : ℝ) := by
    calc
      (c : ℝ) + (d : ℝ) ≤ 6 * (ellFrobenius 0 c d : ℝ) / (c : ℝ) := hsum_le
      _ ≤ (ε * (c : ℝ)) * (ellFrobenius 0 c d : ℝ) / (c : ℝ) := by gcongr
      _ = ε * (ellFrobenius 0 c d : ℝ) := by field_simp [hc_pos.ne']
  have hℓ_le : (ℓ : ℝ) ≤ (ℓ : ℝ) + 1 := by linarith
  simp only [Pi.sub_apply, Real.norm_eq_abs, hdiff_eq,
    abs_of_nonneg (by positivity : 0 ≤ (ℓ : ℝ) * ((c : ℝ) + (d : ℝ))),
    abs_of_pos (by positivity : 0 < ((ℓ : ℝ) + 1) * (ellFrobenius 0 c d : ℝ))]
  calc
    (ℓ : ℝ) * ((c : ℝ) + (d : ℝ))
        ≤ ((ℓ : ℝ) + 1) * (ε * (ellFrobenius 0 c d : ℝ)) :=
          mul_le_mul hℓ_le hsum_eps (by positivity) (by positivity)
    _ = ε * (((ℓ : ℝ) + 1) * (ellFrobenius 0 c d : ℝ)) := by ring

/-- Prime counting asymptotic for the `ℓ`-Frobenius number in terms of `g_0(c, d)`:
`\pi(g_\ell(c, d)) \sim (\ell + 1) g_0(c, d) / \log g_\ell(c, d)` along `coprimePairFilter`. -/
theorem primeCounting_ellFrobenius_isEquivalent (ℓ : ℕ) :
    Asymptotics.IsEquivalent coprimePairFilter
      (fun p : ℕ × ℕ ↦ (Nat.primeCounting (ellFrobenius ℓ p.1 p.2) : ℝ))
      (fun p : ℕ × ℕ ↦ ((ℓ : ℝ) + 1) * (ellFrobenius 0 p.1 p.2 : ℝ) /
        Real.log (ellFrobenius ℓ p.1 p.2 : ℝ)) :=
  (primeCounting_ellFrobenius_isEquivalent_div_log ℓ).trans
    ((ellFrobenius_isEquivalent_succ_mul_zero ℓ).div Asymptotics.IsEquivalent.refl)

/-! ### Main asymptotic formula for `π_{ℓ,c,d}` -/

/-- Asymptotic formula for primes `p ≤ g_ℓ(c, d)` admitting strictly more than `ℓ` nonnegative
representations by `c x + d y`: for every nonnegative integer `ℓ`,
`\pi_{\ell,c,d} \sim \pi(g_\ell(c, d)) / (2\ell + 2)` as `c \to \infty` over coprime integers
`1 < c < d`. -/
theorem ellPrimeCount_isEquivalent (ℓ : ℕ) :
    Asymptotics.IsEquivalent coprimePairFilter
      (fun p : ℕ × ℕ ↦ (ellPrimeCount ℓ p.1 p.2 : ℝ))
      (fun p : ℕ × ℕ ↦ (Nat.primeCounting (ellFrobenius ℓ p.1 p.2) : ℝ) / (2 * (ℓ : ℝ) + 2)) := by
  have h1 := ellPrimeCount_isEquivalent_half_div_log ℓ
  have h2 := (primeCounting_ellFrobenius_isEquivalent ℓ).div
    (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ × ℕ ↦ (2 * (ℓ : ℝ) + 2)))
  have h2_simp :
      Asymptotics.IsEquivalent coprimePairFilter
        (fun p : ℕ × ℕ ↦ (Nat.primeCounting (ellFrobenius ℓ p.1 p.2) : ℝ) / (2 * (ℓ : ℝ) + 2))
        (fun p : ℕ × ℕ ↦ ((ellFrobenius 0 p.1 p.2 : ℝ) / 2) /
          Real.log (ellFrobenius ℓ p.1 p.2 : ℝ)) := by
    refine h2.congr_right (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Pi.div_apply]
    have hne : (ℓ : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
  exact h1.trans h2_simp.symm

/-- Ratio formulation of the main prime asymptotic:
`\pi_{\ell,c,d} / (\pi(g_\ell(c, d)) / (2\ell + 2)) \to 1` as `c \to \infty` over coprime
`1 < c < d`. -/
theorem tendsto_ellPrimeCount_div_primeCounting (ℓ : ℕ) :
    Filter.Tendsto
      (fun p : ℕ × ℕ ↦
        (ellPrimeCount ℓ p.1 p.2 : ℝ) /
          ((Nat.primeCounting (ellFrobenius ℓ p.1 p.2) : ℝ) / (2 * (ℓ : ℝ) + 2)))
      coprimePairFilter (nhds 1) := by
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp (ellPrimeCount_isEquivalent ℓ)
  rw [eventually_coprimePairFilter]
  refine ⟨3, fun c d hc3 _ hcd _ ↦ ?_⟩
  have hg₀5 : 5 ≤ ellFrobenius 0 c d := five_le_ellFrobenius_zero hc3 hcd
  have hgℓ_eq := ellFrobenius_eq_add (ℓ := ℓ) (c := c) (d := d) (by omega) (by omega)
  have hpi_ge : 1 ≤ Nat.primeCounting (ellFrobenius ℓ c d) := by
    have h2 : 2 ≤ ellFrobenius ℓ c d := by omega
    have hmono := Nat.monotone_primeCounting h2
    have hpi2 : Nat.primeCounting 2 = 1 := by decide
    omega
  have hpi_pos : (0 : ℝ) < (Nat.primeCounting (ellFrobenius ℓ c d) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  exact (div_pos hpi_pos (by positivity)).ne'

/-- Explicit `ε`-threshold formulation of the main prime asymptotic: for every `ℓ : ℕ` and `ε > 0`,
there exists `N` such that for all coprime integers `1 < c < d` with `N ≤ c`,
`|\pi_{\ell,c,d} - \pi(g_\ell(c, d)) / (2\ell + 2)|` is at most
`\varepsilon \pi(g_\ell(c, d)) / (2\ell + 2)`. -/
theorem ellPrimeCount_sub_primeCounting_div_eventually (ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {c d : ℕ}, N ≤ c → 1 < c → c < d → Nat.Coprime c d →
      |(ellPrimeCount ℓ c d : ℝ) -
          (Nat.primeCounting (ellFrobenius ℓ c d) : ℝ) / (2 * (ℓ : ℝ) + 2)| ≤
        ε * ((Nat.primeCounting (ellFrobenius ℓ c d) : ℝ) / (2 * (ℓ : ℝ) + 2)) := by
  have hev := (Asymptotics.isLittleO_iff.mp (ellPrimeCount_isEquivalent ℓ).isLittleO) hε
  obtain ⟨N, hN⟩ := eventually_coprimePairFilter.mp hev
  refine ⟨N, fun {c d} hcN hc1 hcd hcop ↦ ?_⟩
  have h := hN c d hcN hc1 hcd hcop
  have hrhs : 0 ≤ (Nat.primeCounting (ellFrobenius ℓ c d) : ℝ) / (2 * (ℓ : ℝ) + 2) := by positivity
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hrhs] at h
  exact h

/-! ### Concrete non-vacuity checks -/

/-- Non-vacuity witness for `ellPrimeCount_eq_ellTheta_div_log_add_integral` at
`(ℓ, c, d) = (1, 3, 7)`: the exact partial summation identity holds on the non-degenerate coprime
pair `(3, 7)` with `g_1(3, 7) = 32` and `π_{1,3,7} = 1`. -/
theorem ellPrimeCount_eq_integral_one_three_seven :
    (1 : ℝ) = ellTheta 1 3 7 32 / Real.log 32 +
      ∫ t in (21 : ℝ)..(32 : ℝ), ellTheta 1 3 7 t / (t * Real.log t ^ 2) := by
  have h := ellPrimeCount_eq_ellTheta_div_log_add_integral (ℓ := 1) (c := 3) (d := 7)
    (by decide) (by decide) (by decide)
  have hg : ellFrobenius 1 3 7 = 32 := by decide
  rw [ellPrimeCount_one_three_seven, hg] at h
  simpa using h

/-- Non-vacuity witness confirming the target ratio `π(g_1(3, 7)) / (2 * 1 + 2)` is strictly
positive (`11 / 4`) at `(ℓ, c, d) = (1, 3, 7)`. -/
theorem primeCounting_ellFrobenius_one_three_seven :
    Nat.primeCounting (ellFrobenius 1 3 7) = 11 := by
  have hg : ellFrobenius 1 3 7 = 32 := by decide
  rw [hg]
  decide

end Papers.arxiv_2311_03997
