module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "The resolvent kernel on the discrete circle and twisted cosecant sums",
   arXiv:2305.00202, https://arxiv.org/abs/2305.00202, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128454. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2305_00202.GeneratingDefs

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Papers.arxiv_2305_00202.ResolventKernel

/-!
# Double-Argument Secant Generating Functions, Recurrences, and Shifted Cosecant Series

Formalizes Section 7.3 constant-term formulas (`lines 1194–1212`), Section 5 Theorem 2,
and the shifted double-argument cosecant generating function (`lines 874–889`) of
Jorgenson–Karlsson–Smajlović (`arXiv:2305.00202`).

## Main declarations

* `chebTCoeffZero_zero_right_of_odd`, `chebTCoeffZero_zero_right_of_even`,
  `chebUCoeffZero_zero_right_of_odd`, `chebUCoeffZero_zero_right_of_even`.
* `doubleSecGenRat_eq_chebyshev`, `doubleSecGenRat_den_eq_zero_iff`, `doubleSecGenRat_eq_spectral`,
  `hasSum_doubleSecGenRat`, `summable_norm_doubleSecGenRat`, `tendstoUniformlyOn_doubleSecGenRat`,
  `hasSum_doubleSecRecCoeff`, `hasFPowerSeriesAt_doubleSecRecCoeff`, `meromorphic_doubleSecGenRat`,
  `not_doubleSecRecCoeff_recurrence_binom`, `doubleSecRecCoeff_recurrence`.
* `not_doubleCosecGenRat_literal`, `hasSum_doubleCosecGenRat`, `summable_norm_doubleCosecGenRat`,
  `tendstoUniformlyOn_doubleCosecGenRat`, `meromorphic_doubleCosecGenRat`.

## Source correspondence & errata

Corresponds to `main.tex` lines 824–889 and 1194–1212. Statement
discrepancies disproved and repaired: line 850 `Nat.choose n j` and line 885 `-m / 4` shift.
-/

@[expose] public section

namespace Papers.arxiv_2305_00202

noncomputable section

open Filter Metric
open scoped Polynomial Topology

/-! ### Private algebraic, analytic, and geometric-series helpers -/

private lemma int_cast_ne_half (k : ℤ) : (k : ℝ) ≠ 1 / 2 := fun hk ↦ by
  have h2 : (2 * k : ℤ) = 1 := by
    exact_mod_cast show ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) by push_cast; linarith
  omega

private lemma int_cast_ne_neg_half (k : ℤ) : (k : ℝ) ≠ -(1 / 2 : ℝ) := fun hk ↦ by
  have h2 : (2 * k : ℤ) = -1 := by
    exact_mod_cast show ((2 * k : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) by push_cast; linarith
  omega

private lemma norm_cexp_two_pi_I_mul_div (r : ℤ) (j m : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ) =
      ((2 * Real.pi * (r : ℝ) * (j : ℝ) / m : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma circleLaplacianEigenval_sub_one_complex (m : ℕ) (α : ℝ) (j : ℕ) :
    (circleLaplacianEigenval m α j : ℂ) - 1 =
      -(Real.cos (2 * ((j : ℝ) + α) * Real.pi / m) : ℂ) := by
  have hc := congrArg (Complex.ofReal : ℝ → ℂ) (circleLaplacianEigenval_sub_one m α j)
  rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_neg,
    show 2 * Real.pi * ((j : ℝ) + α) / m = 2 * ((j : ℝ) + α) * Real.pi / m by ring] at hc
  exact hc

private lemma hasSum_inv_sub_geom {a z : ℂ} (ha : a ≠ 0) (hz : ‖z‖ < ‖a‖) :
    HasSum (fun n : ℕ ↦ (a⁻¹) ^ (n + 1) * z ^ n) (1 / (a - z)) := by
  have hnorm : ‖z / a‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.mpr ha)]; exact hz
  have hgeom := (hasSum_geometric_of_norm_lt_one hnorm).mul_left a⁻¹
  have hterm : (fun n : ℕ ↦ a⁻¹ * (z / a) ^ n) = fun n : ℕ ↦ (a⁻¹) ^ (n + 1) * z ^ n := by
    ext n; rw [div_pow, inv_pow, pow_succ']; ring
  have hlim : a⁻¹ * (1 - z / a)⁻¹ = 1 / (a - z) := by
    have haz : a - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by subst h; exact lt_irrefl _ hz
    field_simp [ha, haz]
  rwa [hterm, hlim] at hgeom

private lemma hasFPowerSeriesAt_ofScalars_mul {f g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) 0)
    (hg : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ b) 0) :
    HasFPowerSeriesAt (f * g)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ ∑ k ∈ Finset.range (n + 1), a k * b (n - k))
      0 := by
  obtain ⟨r₁, hr₁⟩ := hf; obtain ⟨r₂, hr₂⟩ := hg
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [Metric.eball_mem_nhds (0 : ℂ) (lt_min hr₁.r_pos hr₂.r_pos)] with z hz
  have hz₁ : z ∈ Metric.eball (0 : ℂ) r₁ :=
    Metric.mem_eball.mpr ((Metric.mem_eball.mp hz).trans_le (min_le_left _ _))
  have hz₂ : z ∈ Metric.eball (0 : ℂ) r₂ :=
    Metric.mem_eball.mpr ((Metric.mem_eball.mp hz).trans_le (min_le_right _ _))
  have hf_sum : HasSum (fun n : ℕ ↦ a n * z ^ n) (f z) := by
    simpa [smul_eq_mul, mul_comm] using hr₁.hasSum hz₁
  have hg_sum : HasSum (fun n : ℕ ↦ b n * z ^ n) (g z) := by
    simpa [smul_eq_mul, mul_comm] using hr₂.hasSum hz₂
  have hf_norm : Summable (fun n : ℕ ↦ ‖a n * z ^ n‖) :=
    ((FormalMultilinearSeries.ofScalars ℂ a).summable_norm_apply
      (Metric.eball_subset_eball hr₁.r_le hz₁)).congr fun n ↦ by simp [mul_comm]
  have hg_norm : Summable (fun n : ℕ ↦ ‖b n * z ^ n‖) :=
    ((FormalMultilinearSeries.ofScalars ℂ b).summable_norm_apply
      (Metric.eball_subset_eball hr₂.r_le hz₂)).congr fun n ↦ by simp [mul_comm]
  have hprod := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  rw [hf_sum.tsum_eq, hg_sum.tsum_eq] at hprod
  rw [zero_add, Pi.mul_apply]
  refine hprod.congr_fun fun n ↦ ?_
  simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hpow : z ^ k * z ^ (n - k) = z ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  rw [← hpow]; ring

private lemma hasFPowerSeriesAt_poly_eval_zero (N : ℕ) (p : ℂ[X]) (d : ℕ → ℂ)
    (hp : p.natDegree < N) (hd_lt : ∀ k < N, d k = p.coeff k) (hd_ge : ∀ k, N ≤ k → d k = 0) :
    HasFPowerSeriesAt (fun z : ℂ ↦ p.eval z) (FormalMultilinearSeries.ofScalars ℂ d) 0 := by
  rw [hasFPowerSeriesAt_iff]; refine Eventually.of_forall fun z ↦ ?_
  have hsum : HasSum (fun k : ℕ ↦ z ^ k • (FormalMultilinearSeries.ofScalars ℂ d).coeff k)
      (∑ k ∈ Finset.range N, z ^ k • (FormalMultilinearSeries.ofScalars ℂ d).coeff k) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      simp [FormalMultilinearSeries.coeff_ofScalars,
        hd_ge k (not_lt.mp (Finset.mem_range.not.mp hk))]
  have hfin : ∑ k ∈ Finset.range N, z ^ k • (FormalMultilinearSeries.ofScalars ℂ d).coeff k =
      p.eval (0 + z) := by
    rw [zero_add, Polynomial.eval_eq_sum_range' hp]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [FormalMultilinearSeries.coeff_ofScalars, hd_lt k (Finset.mem_range.mp hk), mul_comm]
  rwa [hfin] at hsum

private lemma summable_norm_geom_bound {c : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : ‖z‖ < δ)
    (hbound : ∀ n : ℕ, ‖c n‖ ≤ (δ⁻¹) ^ (n + 1)) : Summable (fun n : ℕ ↦ ‖c n * z ^ n‖) :=
  ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg z) hδ.le)
    ((div_lt_one hδ).mpr hz)).mul_left δ⁻¹).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      rw [norm_mul, norm_pow]
      calc ‖c n‖ * ‖z‖ ^ n ≤ (δ⁻¹) ^ (n + 1) * ‖z‖ ^ n :=
            mul_le_mul_of_nonneg_right (hbound n) (pow_nonneg (norm_nonneg z) n)
        _ = δ⁻¹ * (‖z‖ / δ) ^ n := by rw [pow_succ', div_eq_mul_inv, mul_pow]; ring

private lemma tendstoUniformlyOn_geom_series {f : ℂ → ℂ} {c : ℕ → ℂ} {δ ρ : ℝ}
    (hδ : 0 < δ) (hρ0 : 0 ≤ ρ) (hρδ : ρ < δ) (hbound : ∀ n : ℕ, ‖c n‖ ≤ (δ⁻¹) ^ (n + 1))
    (hsum : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, HasSum (fun n : ℕ ↦ c n * z ^ n) (f z)) :
    TendstoUniformlyOn (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N, c n * z ^ n) f atTop
      (Metric.closedBall (0 : ℂ) ρ) :=
  (tendstoUniformlyOn_tsum_nat
    ((summable_geometric_of_lt_one (div_nonneg hρ0 hδ.le) ((div_lt_one hδ).mpr hρδ)).mul_left δ⁻¹)
    fun n z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hz; rw [norm_mul, norm_pow]
      calc ‖c n‖ * ‖z‖ ^ n ≤ (δ⁻¹) ^ (n + 1) * ρ ^ n :=
            mul_le_mul (hbound n) (pow_le_pow_left₀ (norm_nonneg z) hz n) (by positivity)
              (by positivity)
        _ = δ⁻¹ * (ρ / δ) ^ n := by rw [pow_succ', div_eq_mul_inv, mul_pow]; ring).congr_right
    fun z hz ↦ (hsum z hz).tsum_eq

private lemma norm_inv_pow_mul_cexp_sum_le {m : ℕ} (hm : 1 ≤ m) (S : Finset ℕ)
    (hS : S.card ≤ m) (g : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ) (hg : ∀ j ∈ S, δ ≤ |g j|)
    (r : ℤ) (n : ℕ) :
    ‖(m : ℂ)⁻¹ * ∑ j ∈ S, (((g j)⁻¹ : ℝ) : ℂ) ^ (n + 1) *
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ))‖ ≤
      (δ⁻¹) ^ (n + 1) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hcard : (S.card : ℝ) ≤ m := by exact_mod_cast hS
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (m : ℝ)⁻¹ * ‖∑ j ∈ S, (((g j)⁻¹ : ℝ) : ℂ) ^ (n + 1) *
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ))‖
      ≤ (m : ℝ)⁻¹ * ∑ j ∈ S, ‖(((g j)⁻¹ : ℝ) : ℂ) ^ (n + 1) *
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ))‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ (m : ℝ)⁻¹ * ∑ _j ∈ S, (δ⁻¹) ^ (n + 1) := by
        gcongr with j hj
        rw [norm_mul, norm_cexp_two_pi_I_mul_div, mul_one, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_inv]
        exact pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) (inv_anti₀ hδ (hg j hj)) (n + 1)
    _ = ((S.card : ℝ) / m) * (δ⁻¹) ^ (n + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]; ring
    _ ≤ 1 * (δ⁻¹) ^ (n + 1) := by gcongr; exact (div_le_one hm0).mpr hcard
    _ = (δ⁻¹) ^ (n + 1) := one_mul _

private lemma norm_doubleArgSecSum_le_pow {m : ℕ} (hm : 1 ≤ m) (r : ℤ) (α : ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hδ_le : ∀ j ∈ Finset.range m, δ ≤ |Real.cos (2 * ((j : ℝ) + α) * Real.pi / m)|) (n : ℕ) :
    ‖doubleArgSecSum m r α (n + 1)‖ ≤ (δ⁻¹) ^ (n + 1) := by
  rw [doubleArgSecSum_def]
  exact norm_inv_pow_mul_cexp_sum_le hm (Finset.range m) (Finset.card_range m).le _ hδ hδ_le r n


/-! ### Section 7.3: Constant-Term Lemmas for `chebTCoeffZero` & `chebUCoeffZero` -/

section ChebZeroConstantTerms

/-- For odd `n : ℕ`, `chebTCoeffZero n 0 = 0` (`line 1202`). -/
theorem chebTCoeffZero_zero_right_of_odd {n : ℕ} (hn : Odd n) : chebTCoeffZero n 0 = 0 := by
  have hpar : (0 : ℕ) % 2 ≠ n % 2 := by rw [Nat.zero_mod, Nat.odd_iff.mp hn]; decide
  simp [chebTCoeffZero_def, hn.pos.ne', hpar]

/-- For even `n : ℕ`, `chebTCoeffZero n 0 = (-1) ^ (n / 2)` (`line 1202`). -/
theorem chebTCoeffZero_zero_right_of_even {n : ℕ} (hn : Even n) :
    chebTCoeffZero n 0 = (-1 : ℝ) ^ (n / 2) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [chebTCoeffZero_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hpar : (0 : ℕ) % 2 = n % 2 := by rw [Nat.zero_mod, Nat.even_iff.mp hn]
  simp only [chebTCoeffZero_def, hn0, ↓reduceIte, Nat.zero_le, hpar, and_self, Nat.sub_zero,
    Nat.cast_zero, add_zero, div_self hn_pos.ne', mul_one, Nat.choose_self, Nat.cast_one, pow_zero]

/-- For odd `n : ℤ`, `chebUCoeffZero n 0 = 0` (`line 1202`). -/
theorem chebUCoeffZero_zero_right_of_odd {n : ℤ} (hn : Odd n) : chebUCoeffZero n 0 = 0 := by
  obtain ⟨q, rfl⟩ := hn; rw [chebUCoeffZero_def]
  split_ifs with h0 hcond
  · have hpar : (2 * q + 1).toNat % 2 = 1 := by omega
    exfalso; have := hcond.2; omega
  · rfl
  · rfl

/-- For nonnegative even `n : ℤ`, `chebUCoeffZero n 0 = (-1) ^ (n.toNat / 2)` (`line 1202`). -/
theorem chebUCoeffZero_zero_right_of_even {n : ℤ} (hn0 : 0 ≤ n) (hn : Even n) :
    chebUCoeffZero n 0 = (-1 : ℝ) ^ (n.toNat / 2) := by
  obtain ⟨q, rfl⟩ := hn
  have hpar : (0 : ℕ) % 2 = (q + q).toNat % 2 := by omega
  simp only [chebUCoeffZero_def, hn0, ↓reduceIte, Nat.zero_le, hpar, and_self, Nat.sub_zero,
    Nat.add_zero, Nat.choose_self, Nat.cast_one, mul_one, pow_zero]

end ChebZeroConstantTerms

/-! ### Section 5 (Theorem 2): Double-Argument Secant Generating Function & Recurrence -/

section DoubleSecantTheorem2

/-- Explicit Chebyshev rational expression for `doubleSecGenRat m r α z` (`line 839`). -/
theorem doubleSecGenRat_eq_chebyshev (m : ℕ) (r : ℤ) (α : ℝ) (z : ℂ) :
    doubleSecGenRat m r α z =
      Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (remMod m r : ℂ) / (m : ℂ)) *
        (((Polynomial.Chebyshev.U ℂ ((m : ℤ) - (remMod m r : ℤ) - 1)).eval z +
            Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) *
              (Polynomial.Chebyshev.U ℂ ((remMod m r : ℤ) - 1)).eval z) /
          ((Polynomial.Chebyshev.T ℂ (m : ℤ)).eval z - Complex.cos (2 * Real.pi * (α : ℂ)))) := by
  rw [doubleSecGenRat_def, resolventRat_def, sub_add_cancel]

/-- Exact characterization of the zeros of `T_m(z) - cos (2π α)` for `1 ≤ m`. -/
theorem doubleSecGenRat_den_eq_zero_iff {m : ℕ} (hm : 1 ≤ m) (α : ℝ) (z : ℂ) :
    (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval z - Complex.cos (2 * Real.pi * (α : ℂ)) = 0 ↔
      ∃ j ∈ Finset.range m, z = (Real.cos (2 * ((j : ℝ) + α) * Real.pi / m) : ℂ) := by
  have hres := resolventRat_den_eq_zero_iff hm α (z - 1)
  rw [sub_add_cancel] at hres; rw [hres]
  refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
  have hc := circleLaplacianEigenval_sub_one_complex m α j
  exact ⟨fun h ↦ by linear_combination h - hc, fun h ↦ by linear_combination h + hc⟩

/-- Spectral partial-fraction identity (`eq: starting for sec thm`, line 858). -/
theorem doubleSecGenRat_eq_spectral {m : ℕ} (hm : 1 ≤ m) (r : ℤ) (α : ℝ) {z : ℂ}
    (hz : ∀ j ∈ Finset.range m, z ≠ (Real.cos (2 * ((j : ℝ) + α) * Real.pi / m) : ℂ)) :
    doubleSecGenRat m r α z =
      (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / (m : ℂ)) /
          (z - (Real.cos (2 * ((j : ℝ) + α) * Real.pi / m) : ℂ)) := by
  have hsub (j : ℕ) : z - 1 + (circleLaplacianEigenval m α j : ℂ) =
      z - (Real.cos (2 * ((j : ℝ) + α) * Real.pi / m) : ℂ) := by
    linear_combination circleLaplacianEigenval_sub_one_complex m α j
  have hne : ∀ j ∈ Finset.range m, z - 1 + (circleLaplacianEigenval m α j : ℂ) ≠ 0 :=
    fun j hj ↦ by rw [hsub j, sub_ne_zero]; exact hz j hj
  rw [doubleSecGenRat_def, resolventRat_eq_spectralSum hm r α hne, spectralResolventSum_def]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hsub j]

/-- Taylor series expansion of `doubleSecGenRat m r α z` around `z = 0` (`eq: Taylor series s=-1`,
line 835). -/
theorem hasSum_doubleSecGenRat {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {α : ℝ}
    (h0 : 4 ∣ m → ∀ k : ℤ, (k : ℝ) ≠ α) (h2 : m % 4 = 2 → ∀ k : ℤ, (k : ℝ) ≠ α - 1 / 2)
    (hodd : ¬ Even m → ∀ k : ℤ, (k : ℝ) ≠ 2 * α - 1 / 2) {z : ℂ}
    (hz : ∀ j ∈ Finset.range m, ‖z‖ < |Real.cos (2 * ((j : ℝ) + α) * Real.pi / m)|) :
    HasSum (fun n : ℕ ↦ -(doubleArgSecSum m r α (n + 1) * z ^ n)) (doubleSecGenRat m r α z) := by
  have hz_ne : ∀ j ∈ Finset.range m, z ≠ (Real.cos (2 * ((j : ℝ) + α) * Real.pi / m) : ℂ) :=
    fun j hj hEq ↦ by
      have hlt := hz j hj; rw [hEq, Complex.norm_real, Real.norm_eq_abs] at hlt
      exact lt_irrefl _ hlt
  rw [doubleSecGenRat_eq_spectral hm r α hz_ne, Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range m,
      HasSum (fun n : ℕ ↦ -((m : ℂ)⁻¹ *
          ((((Real.cos (2 * ((j : ℝ) + α) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (n + 1) *
            Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ))) * z ^ n))
        ((m : ℂ)⁻¹ * (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / (m : ℂ)) /
          (z - (Real.cos (2 * ((j : ℝ) + α) * Real.pi / m) : ℂ)))) := fun j hj ↦ by
    set c : ℝ := Real.cos (2 * ((j : ℝ) + α) * Real.pi / m)
    have hc_ne : (c : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (cos_two_mul_add_div_ne_zero hm h0 h2 hodd j)
    have hz_norm : ‖z‖ < ‖(c : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hz j hj
    have hgeom := ((hasSum_inv_sub_geom hc_ne hz_norm).mul_left
      ((m : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ)))).neg
    refine hgeom.congr_fun (fun n ↦ ?_) |>.trans_eq ?_
    · simp only [Complex.ofReal_inv]; ring
    · rw [show 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ) =
          2 * Real.pi * Complex.I * (j : ℂ) * (r : ℂ) / (m : ℂ) by ring,
        ← mul_neg, ← div_neg, neg_sub, mul_one_div, mul_div_assoc']
  refine (hasSum_sum hterm).congr_fun fun n ↦ ?_
  rw [doubleArgSecSum_def, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Absolute convergence of the Taylor series of `doubleSecGenRat m r α`. -/
theorem summable_norm_doubleSecGenRat {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {α : ℝ}
    (h0 : 4 ∣ m → ∀ k : ℤ, (k : ℝ) ≠ α) (h2 : m % 4 = 2 → ∀ k : ℤ, (k : ℝ) ≠ α - 1 / 2)
    (hodd : ¬ Even m → ∀ k : ℤ, (k : ℝ) ≠ 2 * α - 1 / 2) {z : ℂ}
    (hz : ∀ j ∈ Finset.range m, ‖z‖ < |Real.cos (2 * ((j : ℝ) + α) * Real.pi / m)|) :
    Summable (fun n : ℕ ↦ ‖-(doubleArgSecSum m r α (n + 1) * z ^ n)‖) := by
  have hm_ne : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  set δ : ℝ := (Finset.range m).inf' hm_ne (fun j ↦ |Real.cos (2 * ((j : ℝ) + α) * Real.pi / m)|)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hm_ne).mpr fun j _ ↦
    abs_pos.mpr (cos_two_mul_add_div_ne_zero hm h0 h2 hodd j)
  simpa only [norm_neg] using summable_norm_geom_bound hδ_pos ((Finset.lt_inf'_iff hm_ne).mpr hz)
    (norm_doubleArgSecSum_le_pow hm r α hδ_pos fun j hj ↦ Finset.inf'_le _ hj)

/-- Uniform convergence of the Taylor series of `doubleSecGenRat m r α` on closed subdisks
`Metric.closedBall 0 ρ` (`0 < ρ`). -/
theorem tendstoUniformlyOn_doubleSecGenRat {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {α : ℝ}
    (h0 : 4 ∣ m → ∀ k : ℤ, (k : ℝ) ≠ α) (h2 : m % 4 = 2 → ∀ k : ℤ, (k : ℝ) ≠ α - 1 / 2)
    (hodd : ¬ Even m → ∀ k : ℤ, (k : ℝ) ≠ 2 * α - 1 / 2) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ∀ j ∈ Finset.range m, ρ < |Real.cos (2 * ((j : ℝ) + α) * Real.pi / m)|) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N, -(doubleArgSecSum m r α (n + 1) * z ^ n))
      (doubleSecGenRat m r α) atTop (Metric.closedBall (0 : ℂ) ρ) := by
  have hm_ne : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  set δ : ℝ := (Finset.range m).inf' hm_ne (fun j ↦ |Real.cos (2 * ((j : ℝ) + α) * Real.pi / m)|)
  have hρδ : ρ < δ := (Finset.lt_inf'_iff hm_ne).mpr hρ
  have hδ_pos : 0 < δ := hρ0.trans hρδ
  have hbound (n : ℕ) : ‖-doubleArgSecSum m r α (n + 1)‖ ≤ (δ⁻¹) ^ (n + 1) := by
    rw [norm_neg]
    exact norm_doubleArgSecSum_le_pow hm r α hδ_pos (fun j hj ↦ Finset.inf'_le _ hj) n
  have hsum : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ,
      HasSum (fun n : ℕ ↦ -doubleArgSecSum m r α (n + 1) * z ^ n) (doubleSecGenRat m r α z) := by
    intro z hz; rw [Metric.mem_closedBall, dist_zero_right] at hz
    simpa [neg_mul] using hasSum_doubleSecGenRat hm r h0 h2 hodd fun j hj ↦ hz.trans_lt (hρ j hj)
  simpa [neg_mul] using tendstoUniformlyOn_geom_series hδ_pos hρ0.le hρδ hbound hsum

/-- Power-series expansion for `doubleSecRecCoeff m r α`. -/
theorem hasSum_doubleSecRecCoeff {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {α : ℝ}
    (h0 : 4 ∣ m → ∀ k : ℤ, (k : ℝ) ≠ α) (h2 : m % 4 = 2 → ∀ k : ℤ, (k : ℝ) ≠ α - 1 / 2)
    (hodd : ¬ Even m → ∀ k : ℤ, (k : ℝ) ≠ 2 * α - 1 / 2) {z : ℂ}
    (hz : ∀ j ∈ Finset.range m, ‖z‖ < |Real.cos (2 * ((j : ℝ) + α) * Real.pi / m)|) :
    HasSum (fun n : ℕ ↦ doubleSecRecCoeff m r α n * z ^ n)
      (Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (remMod m r : ℂ) / (m : ℂ)) *
        doubleSecGenRat m r α z) :=
  ((hasSum_doubleSecGenRat hm r h0 h2 hodd hz).mul_left _).congr_fun fun _ ↦ by
    rw [doubleSecRecCoeff_def]; ring

/-- Formal power series at `0` for `z ↦ exp (2π i α ℓ / m) * doubleSecGenRat m r α z`. -/
theorem hasFPowerSeriesAt_doubleSecRecCoeff {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {α : ℝ}
    (h0 : 4 ∣ m → ∀ k : ℤ, (k : ℝ) ≠ α) (h2 : m % 4 = 2 → ∀ k : ℤ, (k : ℝ) ≠ α - 1 / 2)
    (hodd : ¬ Even m → ∀ k : ℤ, (k : ℝ) ≠ 2 * α - 1 / 2) :
    HasFPowerSeriesAt (fun z : ℂ ↦
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (remMod m r : ℂ) / (m : ℂ)) *
          doubleSecGenRat m r α z)
      (FormalMultilinearSeries.ofScalars ℂ (doubleSecRecCoeff m r α)) 0 := by
  have hm_ne : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  set δ : ℝ := (Finset.range m).inf' hm_ne (fun j ↦ |Real.cos (2 * ((j : ℝ) + α) * Real.pi / m)|)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hm_ne).mpr fun j _ ↦
    abs_pos.mpr (cos_two_mul_add_div_ne_zero hm h0 h2 hodd j)
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ_pos] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  simpa [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm, zero_add] using
    hasSum_doubleSecRecCoeff hm r h0 h2 hodd fun j hj ↦ hz.trans_le (Finset.inf'_le _ hj)

/-- Meromorphy of `doubleSecGenRat m r α` on all of `ℂ` for `1 ≤ m` (`thm: main2`). -/
theorem meromorphic_doubleSecGenRat {m : ℕ} (hm : 1 ≤ m) (r : ℤ) (α : ℝ) :
    Meromorphic (doubleSecGenRat m r α) := by
  have hpos : 0 < m := hm
  rw [show doubleSecGenRat m r α = fun z : ℂ ↦
      Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (remMod m r : ℂ) / (m : ℂ)) *
        (((Polynomial.Chebyshev.U ℂ ((m : ℤ) - (remMod m r : ℤ) - 1)).eval z +
            Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) *
              (Polynomial.Chebyshev.U ℂ ((remMod m r : ℤ) - 1)).eval z) /
          ((Polynomial.Chebyshev.T ℂ (m : ℤ)).eval z - Complex.cos (2 * Real.pi * (α : ℂ)))) from
    funext (doubleSecGenRat_eq_chebyshev m r α)]
  intro z
  have hT := (AnalyticOnNhd.eval_polynomial (Polynomial.Chebyshev.T ℂ (m : ℤ)) z
    (Set.mem_univ z)).meromorphicAt
  have hU1 := (AnalyticOnNhd.eval_polynomial
    (Polynomial.Chebyshev.U ℂ ((m : ℤ) - (remMod m r : ℤ) - 1)) z (Set.mem_univ z)).meromorphicAt
  have hU2 := (AnalyticOnNhd.eval_polynomial
    (Polynomial.Chebyshev.U ℂ ((remMod m r : ℤ) - 1)) z (Set.mem_univ z)).meromorphicAt
  exact (MeromorphicAt.const _ z).mul
    ((hU1.add ((MeromorphicAt.const _ z).mul hU2)).div (hT.sub (MeromorphicAt.const _ z)))

/-- **Erratum (`line 850`)**: disproves the spurious
binomial factor `Nat.choose n j` at `m = 1, r = 0, α = 0, n = 2`. -/
theorem not_doubleSecRecCoeff_recurrence_binom :
    ¬ (∀ (m : ℕ), 1 ≤ m → ∀ (r : ℤ) (α : ℝ),
      (4 ∣ m → ∀ k : ℤ, (k : ℝ) ≠ α) → (m % 4 = 2 → ∀ k : ℤ, (k : ℝ) ≠ α - 1 / 2) →
      (¬ Even m → ∀ k : ℤ, (k : ℝ) ≠ 2 * α - 1 / 2) → ∀ n : ℕ,
        (∑ j ∈ Finset.range n,
          (Nat.choose n j : ℂ) * (chebTCoeffZero m (n - j) : ℂ) * doubleSecRecCoeff m r α j) +
          ((chebTCoeffZero m 0 : ℂ) - Complex.cos (2 * Real.pi * (α : ℂ))) *
            doubleSecRecCoeff m r α n =
          (chebUCoeffZero ((m : ℤ) - (remMod m r : ℤ) - 1) n : ℂ) +
            Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) *
              (chebUCoeffZero ((remMod m r : ℤ) - 1) n : ℂ)) := by
  intro h
  have hval := h 1 le_rfl 0 0 (fun hd ↦ by omega) (fun hm2 ↦ by omega)
    (fun _ k hk ↦ int_cast_ne_neg_half k (by linarith)) 2
  have hc (j : ℕ) : doubleSecRecCoeff 1 0 0 j = -1 := by
    rw [doubleSecRecCoeff_def, doubleArgSecSum_def, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      remMod_of_lt (by omega : 0 < 1)]; simp
  have ht0 : chebTCoeffZero 1 0 = 0 := by simp [chebTCoeffZero_def]
  have ht1 : chebTCoeffZero 1 1 = 1 := by simp [chebTCoeffZero_def]; norm_num
  have ht2 : chebTCoeffZero 1 2 = 0 := chebTCoeffZero_eq_zero_of_lt (by omega)
  have hu0 : chebUCoeffZero 0 2 = 0 := chebUCoeffZero_eq_zero_of_lt le_rfl (by omega)
  have hu1 : chebUCoeffZero (-1) 2 = 0 := chebUCoeffZero_neg_one 2
  rw [show remMod 1 (0 : ℤ) = 0 from remMod_of_lt (by omega : 0 < 1)] at hval
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_zero, sub_zero, zero_sub,
    Complex.ofReal_zero, mul_zero, Complex.cos_zero, Complex.exp_zero, hc, ht0, ht1, ht2,
    hu1] at hval
  rw [show ((1 : ℕ) : ℤ) - 1 = 0 by norm_num, hu0] at hval; norm_num at hval

/-- **Repaired linear recurrence for `doubleSecRecCoeff m r α`**
(`\label{eq: recursion sec any power sum}`, line 850, without `Nat.choose n j`). -/
theorem doubleSecRecCoeff_recurrence {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {α : ℝ}
    (h0 : 4 ∣ m → ∀ k : ℤ, (k : ℝ) ≠ α) (h2 : m % 4 = 2 → ∀ k : ℤ, (k : ℝ) ≠ α - 1 / 2)
    (hodd : ¬ Even m → ∀ k : ℤ, (k : ℝ) ≠ 2 * α - 1 / 2) (n : ℕ) :
    (∑ j ∈ Finset.range n, (chebTCoeffZero m (n - j) : ℂ) * doubleSecRecCoeff m r α j) +
        ((chebTCoeffZero m 0 : ℂ) - Complex.cos (2 * Real.pi * (α : ℂ))) *
          doubleSecRecCoeff m r α n =
      (chebUCoeffZero ((m : ℤ) - (remMod m r : ℤ) - 1) n : ℂ) +
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) *
          (chebUCoeffZero ((remMod m r : ℤ) - 1) n : ℂ) := by
  let ℓ : ℕ := remMod m r; have hℓ : ℓ < m := remMod_lt hm r
  have hm_ne : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  set δ : ℝ := (Finset.range m).inf' hm_ne (fun j ↦ |Real.cos (2 * ((j : ℝ) + α) * Real.pi / m)|)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hm_ne).mpr fun j _ ↦
    abs_pos.mpr (cos_two_mul_add_div_ne_zero hm h0 h2 hodd j)
  let D : ℂ → ℂ := fun z ↦ (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval z -
    Complex.cos (2 * Real.pi * (α : ℂ))
  let N : ℂ → ℂ := fun z ↦ (Polynomial.Chebyshev.U ℂ ((m : ℤ) - (ℓ : ℤ) - 1)).eval z +
    Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) *
      (Polynomial.Chebyshev.U ℂ ((ℓ : ℤ) - 1)).eval z
  let f : ℂ → ℂ := fun z ↦ Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (ℓ : ℂ) / (m : ℂ)) *
    doubleSecGenRat m r α z
  let d : ℕ → ℂ := fun k ↦
    if k = 0 then (chebTCoeffZero m 0 : ℂ) - Complex.cos (2 * Real.pi * (α : ℂ))
    else (chebTCoeffZero m k : ℂ)
  let u : ℕ → ℂ := fun k ↦ (chebUCoeffZero ((m : ℤ) - (ℓ : ℤ) - 1) k : ℂ) +
    Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) * (chebUCoeffZero ((ℓ : ℤ) - 1) k : ℂ)
  have hD_fps : HasFPowerSeriesAt D (FormalMultilinearSeries.ofScalars ℂ d) 0 := by
    let pD : ℂ[X] := Polynomial.Chebyshev.T ℂ (m : ℤ) -
      Polynomial.C (Complex.cos (2 * Real.pi * (α : ℂ)))
    have hT_deg : (Polynomial.Chebyshev.T ℂ (m : ℤ)).natDegree < m + 1 := by
      rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]; omega
    rw [show D = fun z ↦ pD.eval z from funext fun z ↦ by simp [pD, D]]
    exact hasFPowerSeriesAt_poly_eval_zero (m + 1) pD d
      ((Polynomial.natDegree_sub_le _ _).trans_lt <| by
        rw [Polynomial.natDegree_C]; exact max_lt hT_deg (Nat.zero_lt_succ m))
      (fun k _ ↦ by dsimp only [d, pD]; rw [Polynomial.coeff_sub, Polynomial.coeff_C,
        coeff_T_complex]; split_ifs with hk0 <;> simp [hk0])
      (fun k hk ↦ by simp [d, show k ≠ 0 by omega, chebTCoeffZero_eq_zero_of_lt (by omega : m < k)])
  have hN_fps : HasFPowerSeriesAt N (FormalMultilinearSeries.ofScalars ℂ u) 0 := by
    let pN : ℂ[X] := Polynomial.Chebyshev.U ℂ ((m : ℤ) - (ℓ : ℤ) - 1) +
      Polynomial.C (Complex.exp (2 * Real.pi * Complex.I * (α : ℂ))) *
        Polynomial.Chebyshev.U ℂ ((ℓ : ℤ) - 1)
    have hU1_deg : (Polynomial.Chebyshev.U ℂ ((m : ℤ) - (ℓ : ℤ) - 1)).natDegree < m + 1 := by
      rw [show (m : ℤ) - (ℓ : ℤ) - 1 = ((m - ℓ - 1 : ℕ) : ℤ) by omega,
        Polynomial.Chebyshev.natDegree_U_natCast]; omega
    have hU2_deg : (Polynomial.Chebyshev.U ℂ ((ℓ : ℤ) - 1)).natDegree < m + 1 := by
      rcases eq_or_ne ℓ 0 with hℓ0 | hℓ0
      · rw [hℓ0, Nat.cast_zero, zero_sub, Polynomial.Chebyshev.natDegree_U_neg_one]; omega
      · rw [show (ℓ : ℤ) - 1 = ((ℓ - 1 : ℕ) : ℤ) by omega,
          Polynomial.Chebyshev.natDegree_U_natCast]; omega
    rw [show N = fun z ↦ pN.eval z from funext fun z ↦ by simp [pN, N]]
    refine hasFPowerSeriesAt_poly_eval_zero (m + 1) pN u ((Polynomial.natDegree_add_le _ _).trans_lt
      (max_lt hU1_deg ((Polynomial.natDegree_C_mul_le _ _).trans_lt hU2_deg)))
      (fun k _ ↦ by dsimp only [u, pN]; rw [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        coeff_U_complex (by omega : -1 ≤ (m : ℤ) - (ℓ : ℤ) - 1),
        coeff_U_complex (by omega : -1 ≤ (ℓ : ℤ) - 1)])
      (fun k hk ↦ by
        have h1 := chebUCoeffZero_eq_zero_of_lt (by omega : 0 ≤ (m : ℤ) - (ℓ : ℤ) - 1)
          (by omega : (m : ℤ) - (ℓ : ℤ) - 1 < k)
        have h2 : chebUCoeffZero ((ℓ : ℤ) - 1) k = 0 := by
          rcases eq_or_ne ℓ 0 with hℓ0 | hℓ0
          · rw [hℓ0, Nat.cast_zero, zero_sub]; exact chebUCoeffZero_neg_one k
          · exact chebUCoeffZero_eq_zero_of_lt (by omega) (by omega)
        simp [u, h1, h2])
  have hmul_eq : D * f =ᶠ[𝓝 0] N := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ_pos] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hD_ne : D z ≠ 0 := mt (doubleSecGenRat_den_eq_zero_iff hm α z).mp fun ⟨j, hj, hEq⟩ ↦ by
      have hle : δ ≤ |Real.cos (2 * ((j : ℝ) + α) * Real.pi / m)| := Finset.inf'_le _ hj
      rw [hEq, Complex.norm_real, Real.norm_eq_abs] at hz; linarith
    have hexp_mul : Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (ℓ : ℂ) / (m : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (α : ℂ) * (ℓ : ℂ) / (m : ℂ)) = 1 := by
      rw [← Complex.exp_add, show 2 * Real.pi * Complex.I * (α : ℂ) * (ℓ : ℂ) / (m : ℂ) +
        -2 * Real.pi * Complex.I * (α : ℂ) * (ℓ : ℂ) / (m : ℂ) = 0 by ring, Complex.exp_zero]
    simp only [Pi.mul_apply, f, doubleSecGenRat_eq_chebyshev]; dsimp only [ℓ] at hexp_mul ⊢
    rw [← mul_assoc (Complex.exp _), hexp_mul, one_mul, mul_div_cancel₀ _ hD_ne]
  have hseq := congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    ((hasFPowerSeriesAt_ofScalars_mul hD_fps
      (hasFPowerSeriesAt_doubleSecRecCoeff hm r h0 h2 hodd)).eq_formalMultilinearSeries
        (hN_fps.congr hmul_eq.symm))) n
  have hcongr : ∑ x ∈ Finset.range (n + 1), d (n - (n + 1 - 1 - x)) *
      doubleSecRecCoeff m r α (n + 1 - 1 - x) =
      ∑ k ∈ Finset.range (n + 1), d k * doubleSecRecCoeff m r α (n - k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range, Nat.lt_succ_iff] at hk
      rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega]
  rw [← hcongr, Finset.sum_range_reflect (fun j ↦ d (n - j) * doubleSecRecCoeff m r α j) (n + 1),
    Finset.sum_range_succ, Nat.sub_self] at hseq
  have hhead : ∑ j ∈ Finset.range n, d (n - j) * doubleSecRecCoeff m r α j =
      ∑ j ∈ Finset.range n, (chebTCoeffZero m (n - j) : ℂ) * doubleSecRecCoeff m r α j :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp [d, show n - j ≠ 0 by exact Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hj)]
  simpa only [hhead, d, ↓reduceIte, u, ℓ] using hseq

end DoubleSecantTheorem2

/-! ### Section 5: Shifted Double-Argument Cosecant Corollary -/

section DoubleCosecShifted

private lemma shifted_alpha_conditions {m : ℕ} {β : ℝ}
    (hodd : ¬ Even m → ∀ k : ℤ, (k : ℝ) ≠ 2 * β) (heven : Even m → ∀ k : ℤ, (k : ℝ) ≠ β) :
    (4 ∣ m → ∀ k : ℤ, (k : ℝ) ≠ β - (m : ℝ) / 4) ∧
      (m % 4 = 2 → ∀ k : ℤ, (k : ℝ) ≠ β - (m : ℝ) / 4 - 1 / 2) ∧
      (¬ Even m → ∀ k : ℤ, (k : ℝ) ≠ 2 * (β - (m : ℝ) / 4) - 1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨q, rfl⟩ k hk; refine heven ⟨2 * q, by omega⟩ (k + q) ?_; push_cast at hk ⊢; linarith
  · intro hm2 k hk; obtain ⟨q, hq⟩ : ∃ q : ℕ, m = 4 * q + 2 := ⟨m / 4, by omega⟩
    refine heven ⟨2 * q + 1, by omega⟩ (k + q + 1) ?_; rw [hq] at hk; push_cast at hk ⊢; linarith
  · intro hm_odd k hk; obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp hm_odd
    refine hodd hm_odd (k + q + 1) ?_; rw [hq] at hk; push_cast at hk ⊢; linarith

private lemma cos_two_mul_add_sub_div_four_eq_sin {m : ℕ} (hm : 1 ≤ m) (j : ℕ) (β : ℝ) :
    Real.cos (2 * ((j : ℝ) + (β - (m : ℝ) / 4)) * Real.pi / m) =
      Real.sin (2 * ((j : ℝ) + β) * Real.pi / m) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show 2 * ((j : ℝ) + (β - (m : ℝ) / 4)) * Real.pi / m =
      2 * ((j : ℝ) + β) * Real.pi / m - Real.pi / 2 by field_simp [hm0]; ring,
    Real.cos_sub_pi_div_two]

/-- **Erratum (`line 885`)**: disproves the literal formula for `\tilde{h}_{m,r}(z, \beta)`
missing the `-m / 4` shift in the exponential prefactors, witnessed at
`m = 2, r = 1, β = 1 / 2, z = 0`. -/
theorem not_doubleCosecGenRat_literal :
    ¬ (∀ (m : ℕ), 1 ≤ m → ∀ (r : ℤ) (β : ℝ),
      (¬ Even m → ∀ k : ℤ, (k : ℝ) ≠ 2 * β) → (Even m → ∀ k : ℤ, (k : ℝ) ≠ β) →
      ∀ (z : ℂ), (∀ j ∈ Finset.range m, ‖z‖ < |Real.sin (2 * ((j : ℝ) + β) * Real.pi / m)|) →
        HasSum (fun n : ℕ ↦ -(doubleArgCosecSum m r β (n + 1) * z ^ n))
          (Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (remMod m r : ℂ) / (m : ℂ)) *
            (((Polynomial.Chebyshev.U ℂ ((m : ℤ) - (remMod m r : ℤ) - 1)).eval z +
                Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) *
                  (Polynomial.Chebyshev.U ℂ ((remMod m r : ℤ) - 1)).eval z) /
              ((Polynomial.Chebyshev.T ℂ (m : ℤ)).eval z -
                Complex.cos (Real.pi * (2 * (β : ℂ) - (m : ℂ) / 2)))))) := by
  intro h
  have hs0 : Real.sin (2 * ((0 : ℝ) + 1 / 2) * Real.pi / 2) = 1 := by
    rw [show 2 * ((0 : ℝ) + 1 / 2) * Real.pi / 2 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hs1 : Real.sin (2 * ((1 : ℝ) + 1 / 2) * Real.pi / 2) = -1 := by
    rw [show 2 * ((1 : ℝ) + 1 / 2) * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  have hz0 : ∀ j ∈ Finset.range 2,
      ‖(0 : ℂ)‖ < |Real.sin (2 * ((j : ℝ) + 1 / 2) * Real.pi / 2)| := fun j hj ↦ by
    rw [Finset.mem_range] at hj; rw [norm_zero, abs_pos]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [Nat.cast_zero, hs0]; exact one_ne_zero
    · rw [Nat.cast_one, hs1]; norm_num
  have hsum := h 2 (by norm_num) 1 (1 / 2) (fun hne ↦ absurd ⟨1, rfl⟩ hne)
    (fun _ k hk ↦ int_cast_ne_half k hk) 0 hz0
  have hzero : HasSum (fun n : ℕ ↦ -(doubleArgCosecSum 2 1 (1 / 2) (n + 1) * (0 : ℂ) ^ n))
      (-doubleArgCosecSum 2 1 (1 / 2) 1) :=
    (hasSum_single (0 : ℕ) fun n hn ↦ by simp [zero_pow hn]).trans_eq (by simp)
  have heq := hsum.unique hzero
  have hexp : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
  rw [show remMod 2 (1 : ℤ) = 1 from remMod_of_lt (by omega : 1 < 2), hexp] at heq
  simp only [Nat.cast_ofNat, Nat.cast_one] at heq
  rw [show (2 : ℤ) - 1 - 1 = 0 by norm_num, sub_self, Polynomial.Chebyshev.U_zero,
    Polynomial.eval_one] at heq
  simp only [mul_one, add_neg_cancel, zero_div, mul_zero] at heq
  rw [doubleArgCosecSum_def, Finset.sum_range_succ, Finset.sum_range_one] at heq
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.cast_one] at heq
  rw [hs0, hs1, mul_zero, zero_div, Complex.exp_zero, pow_one, mul_one,
    show 2 * (Real.pi : ℂ) * Complex.I * 1 * 1 / 2 = Real.pi * Complex.I by ring,
    Complex.exp_pi_mul_I] at heq
  norm_num at heq

/-- **Repaired shifted double-argument cosecant Taylor expansion** (`lines 880–886`). -/
theorem hasSum_doubleCosecGenRat {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {β : ℝ}
    (hodd : ¬ Even m → ∀ k : ℤ, (k : ℝ) ≠ 2 * β) (heven : Even m → ∀ k : ℤ, (k : ℝ) ≠ β)
    {z : ℂ} (hz : ∀ j ∈ Finset.range m, ‖z‖ < |Real.sin (2 * ((j : ℝ) + β) * Real.pi / m)|) :
    HasSum (fun n : ℕ ↦ -(doubleArgCosecSum m r β (n + 1) * z ^ n))
      (doubleCosecGenRat m r β z) := by
  have hcond := shifted_alpha_conditions hodd heven
  have hzs : ∀ j ∈ Finset.range m,
      ‖z‖ < |Real.cos (2 * ((j : ℝ) + (β - (m : ℝ) / 4)) * Real.pi / m)| := fun j hj ↦ by
    rw [cos_two_mul_add_sub_div_four_eq_sin hm j β]; exact hz j hj
  have hs := hasSum_doubleSecGenRat hm r hcond.1 hcond.2.1 hcond.2.2 hzs
  rw [doubleSecGenRat_def, ← doubleCosecGenRat_def] at hs
  exact hs.congr_fun fun n ↦ by rw [doubleArgCosecSum_eq_doubleArgSecSum hm]

/-- Absolute convergence of the Taylor series of `doubleCosecGenRat m r β`. -/
theorem summable_norm_doubleCosecGenRat {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {β : ℝ}
    (hodd : ¬ Even m → ∀ k : ℤ, (k : ℝ) ≠ 2 * β) (heven : Even m → ∀ k : ℤ, (k : ℝ) ≠ β)
    {z : ℂ} (hz : ∀ j ∈ Finset.range m, ‖z‖ < |Real.sin (2 * ((j : ℝ) + β) * Real.pi / m)|) :
    Summable (fun n : ℕ ↦ ‖-(doubleArgCosecSum m r β (n + 1) * z ^ n)‖) := by
  have hcond := shifted_alpha_conditions hodd heven
  have hzs : ∀ j ∈ Finset.range m,
      ‖z‖ < |Real.cos (2 * ((j : ℝ) + (β - (m : ℝ) / 4)) * Real.pi / m)| := fun j hj ↦ by
    rw [cos_two_mul_add_sub_div_four_eq_sin hm j β]; exact hz j hj
  simpa only [doubleArgCosecSum_eq_doubleArgSecSum hm] using
    summable_norm_doubleSecGenRat hm r hcond.1 hcond.2.1 hcond.2.2 hzs

/-- Uniform convergence of the Taylor series of `doubleCosecGenRat m r β` on closed subdisks
`Metric.closedBall 0 ρ` (`0 < ρ`). -/
theorem tendstoUniformlyOn_doubleCosecGenRat {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {β : ℝ}
    (hodd : ¬ Even m → ∀ k : ℤ, (k : ℝ) ≠ 2 * β) (heven : Even m → ∀ k : ℤ, (k : ℝ) ≠ β)
    {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ∀ j ∈ Finset.range m, ρ < |Real.sin (2 * ((j : ℝ) + β) * Real.pi / m)|) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun z : ℂ ↦ ∑ n ∈ Finset.range N, -(doubleArgCosecSum m r β (n + 1) * z ^ n))
      (doubleCosecGenRat m r β) atTop (Metric.closedBall (0 : ℂ) ρ) := by
  have hcond := shifted_alpha_conditions hodd heven
  have hρs : ∀ j ∈ Finset.range m,
      ρ < |Real.cos (2 * ((j : ℝ) + (β - (m : ℝ) / 4)) * Real.pi / m)| := fun j hj ↦ by
    rw [cos_two_mul_add_sub_div_four_eq_sin hm j β]; exact hρ j hj
  have ht := tendstoUniformlyOn_doubleSecGenRat hm r hcond.1 hcond.2.1 hcond.2.2 hρ0 hρs
  simp_rw [← doubleArgCosecSum_eq_doubleArgSecSum hm] at ht
  rwa [show doubleSecGenRat m r (β - (m : ℝ) / 4) = doubleCosecGenRat m r β from
    funext fun z ↦ by rw [doubleSecGenRat_def, doubleCosecGenRat_def]] at ht

/-- Meromorphy of `doubleCosecGenRat m r β` on `ℂ` for `1 ≤ m`. -/
theorem meromorphic_doubleCosecGenRat {m : ℕ} (hm : 1 ≤ m) (r : ℤ) (β : ℝ) :
    Meromorphic (doubleCosecGenRat m r β) := by
  rw [show doubleCosecGenRat m r β = doubleSecGenRat m r (β - (m : ℝ) / 4) from
    funext fun z ↦ by rw [doubleCosecGenRat_def, doubleSecGenRat_def]]
  exact meromorphic_doubleSecGenRat hm r (β - (m : ℝ) / 4)

end DoubleCosecShifted

end

end Papers.arxiv_2305_00202
