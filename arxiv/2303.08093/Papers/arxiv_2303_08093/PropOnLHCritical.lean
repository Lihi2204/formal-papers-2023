module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nguyen, "A note on $\theta_2$",
   arXiv:2303.08093v1, https://arxiv.org/abs/2303.08093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08093.D2Function
public import Papers.arxiv_2303_08093.Defs
public import TauCeti.Analysis.Contour.Curve.Rectangle
public import TauCeti.Analysis.Contour.Residue.Basic

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.Kloosterman.CompositeBound
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Papers.arxiv_2303_08093.AfeCounterexample
import Papers.arxiv_2303_08093.D2Convexity
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Critical-Line Bound for $D_2(\frac{1}{2} + i\tau; p, a)$ under `conjectureLHPrime`

This module establishes the analytic, arithmetic, and rectangular-contour helpers together with
the critical-line estimate `exists_norm_D2_critical_line_onLH` used in the sharp repaired
Proposition 1 (`Papers.arxiv_2303_08093.PropOnLHRepaired`) of David Nguyen,
*A note on $\theta_2$* (`arXiv:2303.08093v1`).

## Main declarations

- `Papers.arxiv_2303_08093.exists_norm_D2_critical_line_onLH`: critical-line bound on
  $|D_2(\frac{1}{2} + i\tau; p, a)|$ for primes $p \nmid a$ assuming `conjectureLHPrime`,
  obtained by combining `lemma_eleven_D2_prime_eq`, the parity-separated Gauss-sum identities in
  `AfeCounterexample`, and contour shifting of the principal coprime double series.
- `Papers.arxiv_2303_08093.integral_rectBoundary_two_poles` and
  `Papers.arxiv_2303_08093.contour_rect_rearrange`: rectangular two-pole residue identities.
- `Papers.arxiv_2303_08093.summable_divisors_card_div_rpow`,
  `Papers.arxiv_2303_08093.tsum_divisors_card_div_rpow_le`, and
  `Papers.arxiv_2303_08093.norm_kloostermanSum_prime_le`: arithmetic bounds for Perron
  truncation.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2303_08093

open Complex DirichletCharacter Filter Finset MeasureTheory Real Set Topology

/-! ## 0. Analytic, Arithmetic, and Contour Helpers -/

/-- The norm of a nonzero natural number raised to a complex power $s$ equals $n^{\mathrm{Re}(s)}$.
-/
theorem norm_natCast_cpow {n : ℕ} (hn : n ≠ 0) (s : ℂ) :
    ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
  rw [← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]

/-- Elementary logarithm bound $\log y \le \alpha^{-1} y^{\alpha}$ for $y \ge 1$ and $\alpha > 0$.
-/
theorem log_le_inv_mul_rpow {y α : ℝ} (hy : 1 ≤ y) (hα : 0 < α) :
    Real.log y ≤ α⁻¹ * y ^ α := by
  have hy_pos : 0 < y := by linarith
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos α)
  rw [Real.log_rpow hy_pos] at h1; rw [inv_mul_eq_div, le_div_iff₀' hα]; linarith

/-- Weighted geometric mean $A^{1-\theta} B^{\theta}$ is bounded by $\max(A, B)$ for
$A, B > 0$ and $\theta \in [0, 1]$. -/
theorem rpow_convex_le_max {A B θ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : A ^ (1 - θ) * B ^ θ ≤ max A B := by
  set M : ℝ := max A B
  have hM : 0 < M := lt_of_lt_of_le hA (le_max_left A B)
  calc A ^ (1 - θ) * B ^ θ
      ≤ M ^ (1 - θ) * M ^ θ := mul_le_mul (Real.rpow_le_rpow hA.le (le_max_left _ _) (by linarith))
        (Real.rpow_le_rpow hB.le (le_max_right _ _) hθ0) (Real.rpow_nonneg hB.le _) (by positivity)
    _ = M := by rw [← Real.rpow_add hM, sub_add_cancel, Real.rpow_one]

private lemma one_add_rpow_mul_exp_neg_sq_le {B c x : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (hx : 0 ≤ x) :
    (1 + x) ^ B * Real.exp (-c * x ^ 2) ≤
      Real.exp (B ^ 2 / (2 * c)) * Real.exp (-(c / 2) * x ^ 2) := by
  have h1 : (1 + x) ^ B ≤ Real.exp (B * x) :=
    (Real.rpow_le_rpow (by positivity)
      (by linarith [Real.add_one_le_exp x] : 1 + x ≤ Real.exp x) hB).trans_eq
      (by rw [← Real.exp_mul]; ring_nf)
  calc (1 + x) ^ B * Real.exp (-c * x ^ 2)
      ≤ Real.exp (B * x) * Real.exp (-c * x ^ 2) := by gcongr
    _ = Real.exp (B * x - c * x ^ 2) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (B ^ 2 / (2 * c) - (c / 2) * x ^ 2) := Real.exp_le_exp.mpr (by
        have hsq : 0 ≤ (c * x - B) ^ 2 / (2 * c) := div_nonneg (sq_nonneg _) (by linarith)
        have hid : B ^ 2 / (2 * c) - (c / 2) * x ^ 2 - (B * x - c * x ^ 2) =
            (c * x - B) ^ 2 / (2 * c) := by field_simp [hc.ne']; ring
        linarith)
    _ = Real.exp (B ^ 2 / (2 * c)) * Real.exp (-(c / 2) * x ^ 2) := by rw [← Real.exp_add]; ring_nf

/-- Explicit evaluation $\int_{-T}^{T} (1 + |\tau|)^{-1}\,d\tau = 2 \log(1 + T)$ for $T \ge 0$. -/
theorem integral_inv_one_add_abs_eq {T : ℝ} (hT : 0 ≤ T) :
    ∫ τ in (-T)..T, (1 + |τ|)⁻¹ = 2 * Real.log (1 + T) := by
  have hpos : ∫ τ in (0 : ℝ)..T, (1 + |τ|)⁻¹ = Real.log (1 + T) := by
    rw [intervalIntegral.integral_congr (g := fun y : ℝ ↦ (1 + y)⁻¹) fun τ hτ ↦ by
      rw [Set.uIcc_of_le hT] at hτ; rw [abs_of_nonneg hτ.1]]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ ↦ Real.log (1 + y))
      (fun x hx ↦ by
        rw [Set.uIcc_of_le hT] at hx
        simpa [one_div] using ((hasDerivAt_id x).const_add (1 : ℝ)).log
          (by change (1 : ℝ) + x ≠ 0; linarith [hx.1]))
      (ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le hT]
        exact (continuousOn_const.add continuousOn_id).inv₀ fun x hx ↦ by
          change (1 : ℝ) + x ≠ 0; linarith [hx.1])),
      add_zero, Real.log_one, sub_zero]
  have hneg : ∫ τ in (-T)..(0 : ℝ), (1 + |τ|)⁻¹ = Real.log (1 + T) := by
    have hc := intervalIntegral.integral_comp_neg (f := fun y : ℝ ↦ (1 + |y|)⁻¹)
      (a := -T) (b := 0)
    simp only [neg_zero, neg_neg, abs_neg] at hc; rw [hc, hpos]
  have ha (a b : ℝ) : IntervalIntegrable (fun τ : ℝ ↦ (1 + |τ|)⁻¹) volume a b :=
    ((continuous_const.add continuous_abs).inv₀ fun x ↦ by
      change (1 : ℝ) + |x| ≠ 0; linarith [abs_nonneg x]).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (ha (-T) 0) (ha 0 T), hneg, hpos]; ring

/-- Residue theorem on the axis-aligned rectangle $[a, b] \times [-M, M]$ with two distinct
interior meromorphic singularities $w_1, w_2$. -/
theorem integral_rectBoundary_two_poles {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    {w₁ w₂ : ℂ} (hw12 : w₁ ≠ w₂) {a b M : ℝ} (hab : a < b) (hM : 0 < M)
    (hrect : Complex.Rectangle ((a : ℂ) + ((-M : ℝ) : ℂ) * I) ((b : ℂ) + (M : ℂ) * I) ⊆ U)
    (hw1 : a < w₁.re ∧ w₁.re < b ∧ -M < w₁.im ∧ w₁.im < M)
    (hw2 : a < w₂.re ∧ w₂.re < b ∧ -M < w₂.im ∧ w₂.im < M)
    (hdiff : DifferentiableOn ℂ F (U \ ({w₁, w₂} : Finset ℂ)))
    (hm1 : MeromorphicAt F w₁) (hm2 : MeromorphicAt F w₂) :
    (∫ x in a..b, F ((x : ℂ) + ((-M : ℝ) : ℂ) * I)) -
      (∫ x in a..b, F ((x : ℂ) + (M : ℂ) * I)) +
      I * (∫ y in (-M)..M, F ((b : ℂ) + (y : ℂ) * I)) -
      I * (∫ y in (-M)..M, F ((a : ℂ) + (y : ℂ) * I)) =
    2 * (Real.pi : ℂ) * I * (TauCeti.Contour.residue F w₁ + TauCeti.Contour.residue F w₂) := by
  set z₀ : ℂ := (a : ℂ) + ((-M : ℝ) : ℂ) * I; set z₁ : ℂ := (b : ℂ) + (M : ℂ) * I
  set S : Finset ℂ := {w₁, w₂}
  have hzre : z₀.re = a := by simp [z₀]
  have hzim : z₀.im = -M := by simp [z₀]
  have hwre : z₁.re = b := by simp [z₁]
  have hwim : z₁.im = M := by simp [z₁]
  have hw1_mem : w₁ ∈ Set.Ioo z₀.re z₁.re ×ℂ Set.Ioo z₀.im z₁.im :=
    ⟨⟨by rw [hzre]; exact hw1.1, by rw [hwre]; exact hw1.2.1⟩,
     ⟨by rw [hzim]; exact hw1.2.2.1, by rw [hwim]; exact hw1.2.2.2⟩⟩
  have hw2_mem : w₂ ∈ Set.Ioo z₀.re z₁.re ×ℂ Set.Ioo z₀.im z₁.im :=
    ⟨⟨by rw [hzre]; exact hw2.1, by rw [hwre]; exact hw2.2.1⟩,
     ⟨by rw [hzim]; exact hw2.2.2.1, by rw [hwim]; exact hw2.2.2.2⟩⟩
  have hnot_fr (u : ℂ) (hu : u ∈ S) : u ∉ frontier (Complex.Rectangle z₀ z₁) := by
    refine Set.disjoint_left.1 disjoint_interior_frontier ?_
    rw [Complex.interior_rectangle (by rw [hzre, hwre]; exact hab.le)
      (by rw [hzim, hwim]; linarith)]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  have hcl_rect : IsClosed (Complex.Rectangle z₀ z₁) := isClosed_Icc.reProdIm isClosed_Icc
  have hcont_fr : ContinuousOn F (frontier (Complex.Rectangle z₀ z₁)) :=
    (hdiff.mono fun u hu ↦
      ⟨hrect (hcl_rect.frontier_subset hu), fun hS ↦ hnot_fr u hS hu⟩).continuousOn
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU hdiff
    (fun u hu _ ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption)
    (Complex.isPiecewiseC1On_rectBoundary z₀ z₁)
    (fun u _ ↦ hrect (Complex.rectBoundary_mem_rectangle u))
    (by rw [Complex.rectBoundary_zero, Complex.rectBoundary_four])
    (fun u _ hu ↦ hnot_fr _ hu (Complex.rectBoundary_mem_frontier u))
    (TauCeti.Contour.isNullHomologous_rectBoundary hrect)
  rw [Complex.integral_rectBoundary hcont_fr] at hres
  simp only [hzre, hzim, hwre, hwim, S, Finset.sum_pair hw12, smul_eq_mul,
    TauCeti.Contour.windingNumber_rectBoundary_eq_one hw1_mem,
    TauCeti.Contour.windingNumber_rectBoundary_eq_one hw2_mem, one_mul] at hres
  exact hres

/-- Algebraic rearrangement of a two-pole rectangular contour integral isolating
$(2\pi)^{-1} R - r_0$. -/
theorem contour_rect_rearrange {B T_int R L r₀ r₁ : ℂ}
    (h : B - T_int + I * R - I * L = 2 * (Real.pi : ℂ) * I * (r₀ + r₁)) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * R - r₀ =
      r₁ + ((2 * Real.pi : ℝ) : ℂ)⁻¹ * L +
        (2 * (Real.pi : ℂ) * I)⁻¹ * T_int - (2 * (Real.pi : ℂ) * I)⁻¹ * B := by
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 := mul_ne_zero hpi I_ne_zero
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [hpi, h2piI]; linear_combination h

/-- Summability of $\sum_{n \ge 1} \tau_2(n) / n^{\sigma}$ for $\sigma > 1$. -/
theorem summable_divisors_card_div_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ ↦ (n.divisors.card : ℝ) / (n : ℝ) ^ σ) := by
  have hL : LSeriesSummable (1 : ℕ → ℂ) (σ : ℂ) := LSeriesSummable_one_iff.mpr (by simpa using hσ)
  have hconv : LSeriesSummable (fun n : ℕ ↦ (n.divisors.card : ℂ)) (σ : ℂ) := by
    convert hL.convolution hL using 1; funext n
    simp only [LSeries.convolution_def, Pi.one_apply, mul_one, Finset.sum_const, nsmul_eq_mul]
    rw [show n.divisorsAntidiagonal.card = n.divisors.card by
      simpa using Nat.sum_divisorsAntidiagonal (fun _ _ ↦ (1 : ℕ)) (n := n)]
  refine hconv.norm.congr fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term, Real.zero_rpow (by linarith : σ ≠ 0)]
  · simp [LSeries.term_of_ne_zero hn, norm_natCast_cpow hn]

/-- Upper bound $\sum_{n \ge 1} \tau_2(n) / n^{\sigma} \le (1 + (\sigma - 1)^{-1})^2$ for
$\sigma > 1$. -/
theorem tsum_divisors_card_div_rpow_le {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, (n.divisors.card : ℝ) / (n : ℝ) ^ σ ≤ (1 + 1 / (σ - 1)) ^ 2 := by
  have h2 := D2_eq_tsum_of_one_lt_re (q := 1) (A := 0) (s := (σ : ℂ)) (by simpa using hσ)
  rw [show ((0 : ℤ) : ZMod 1) = (0 : ZMod 1) from rfl, D2_modOne] at h2
  have hK (n : ℕ) : Int.kloostermanSum 1 ((n : ℤ) * 0) 1 = 1 := by
    rw [Int.kloostermanSum_eq_sum, ← Finset.singleton_eq_univ (1 : (ZMod 1)ˣ), Finset.sum_singleton]
    exact ZMod.stdExpChar_one_mod _
  have htsum_eq :
      (∑' n : ℕ, ((n.divisors.card : ℂ) * Int.kloostermanSum 1 ((n : ℤ) * 0) 1) /
          (n : ℂ) ^ (σ : ℂ)) = ((∑' n : ℕ, (n.divisors.card : ℝ) / (n : ℝ) ^ σ : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; refine tsum_congr fun n ↦ ?_; rw [hK n, mul_one]
    by_cases hn : n = 0
    · subst hn; simp [Real.zero_rpow (by linarith : σ ≠ 0)]
    · rw [Complex.ofReal_div, Complex.ofReal_natCast,
        Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
  rw [htsum_eq] at h2
  have hnorm := congrArg norm h2.symm
  rw [Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun n ↦
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)), norm_pow] at hnorm
  rw [hnorm]; exact pow_le_pow_left₀ (norm_nonneg _) (by
    simpa using RiemannZeta.norm_riemannZeta_le_one_add_inv (s := (σ : ℂ)) (by simpa using hσ)) 2

/-- Weil bound $|S(1, b; p)| \le 2 \sqrt{p}$ for prime modulus $p$ and any $b \in \mathbb{Z}$. -/
theorem norm_kloostermanSum_prime_le (p : ℕ) [Fact p.Prime] (b : ℤ) :
    ‖Int.kloostermanSum 1 b p‖ ≤ 2 * Real.sqrt p := by
  have hp : p.Prime := Fact.out
  have h := Int.norm_kloostermanSum_le_card_divisors hp.one_le 1 b
  rw [hp.divisors, Finset.card_pair hp.ne_one.symm, show Nat.gcd (Int.gcd 1 b) p = 1 by simp] at h
  simpa using h

private lemma exists_norm_riemannZeta_half_add_eps_le {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 4) :
    ∃ C > 0, ∀ y : ℝ,
      ‖riemannZeta (((1 / 2 + η : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ C * (1 + |y|) ^ (1 / 4 : ℝ) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := lemma_nine_D2_convexity_bound (ε := η) hη
  have hcont : ContinuousOn (fun y : ℝ ↦ riemannZeta (((1 / 2 + η : ℝ) : ℂ) + (y : ℂ) * I))
      (Set.Icc (-1 : ℝ) 1) := fun y _ ↦
    ((differentiableAt_riemannZeta fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith).continuousAt.comp
      (f := fun u : ℝ ↦ ((1 / 2 + η : ℝ) : ℂ) + (u : ℂ) * I) (by fun_prop)).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set C : ℝ := max (Real.sqrt C₁) (max M₀ 1)
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (by positivity) ((le_max_right M₀ 1).trans (le_max_right _ _))
  refine ⟨C, hC_pos, fun y ↦ ?_⟩
  rcases le_or_gt 1 |y| with hy | hy
  · set s : ℂ := ((1 / 2 + η : ℝ) : ℂ) + (y : ℂ) * I
    have hsq := hbd₁ 1 1 isUnit_one s (by simp [s]; linarith) (by simp [s]; linarith) (by simpa [s])
    simp only [D2_modOne, norm_pow, Nat.cast_one, Real.one_rpow, mul_one,
      show s.re = 1 / 2 + η by simp [s], show |s.im| = |y| by simp [s],
      show 1 - (1 / 2 + η) + η = (1 / 2 : ℝ) by ring] at hsq
    have hsq' : ‖riemannZeta s‖ ^ 2 ≤ (Real.sqrt C₁ * (1 + |y|) ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC₁.le, ← Real.rpow_natCast ((1 + |y|) ^ (1 / 4 : ℝ)) 2,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + |y|)]; norm_num; exact hsq
    have hsqrt : ‖riemannZeta s‖ ≤ Real.sqrt C₁ * (1 + |y|) ^ (1 / 4 : ℝ) := by
      nlinarith [norm_nonneg (riemannZeta s),
        show 0 ≤ Real.sqrt C₁ * (1 + |y|) ^ (1 / 4 : ℝ) by positivity]
    exact hsqrt.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · calc ‖riemannZeta (((1 / 2 + η : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ M₀ := hM₀ y (abs_le.mp hy.le)
      _ ≤ C * 1 := by rw [mul_one]; exact (le_max_left M₀ 1).trans (le_max_right _ _)
      _ ≤ C * (1 + |y|) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left
          (Real.one_le_rpow (le_add_of_nonneg_right (abs_nonneg y)) (by norm_num)) hC_pos.le

private lemma exists_norm_afeKernel_zero_le {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : σ₁ ≤ σ₂) :
    ∃ C > 0, ∀ (τ : ℝ) (w : ℂ), σ₁ ≤ w.re → w.re ≤ σ₂ →
      ‖DirichletCharacter.afeKernel 0 ((1 / 2 : ℂ) + (τ : ℂ) * I) w‖ ≤
        C * (1 + |τ|) ^ w.re * Real.exp (-(1 / 4) * w.im ^ 2) := by
  obtain ⟨Cg, hCg, hg⟩ := RiemannZeta.exists_norm_gamma_ratio_sq_le (B := σ₂) (by linarith)
  set A : ℝ := 5 * Real.pi / 2 + (σ₂ + 1 / 2)
  set C : ℝ := Cg * Real.exp (σ₂ ^ 2) * σ₁⁻¹ * Real.exp (A ^ 2 / 3)
  refine ⟨C, by positivity, fun τ w hw1 hw2 ↦ ?_⟩
  set z : ℂ := (1 / 2 : ℂ) + (τ : ℂ) * I
  set G : ℂ := (Real.pi : ℂ) ^ (-w) *
    (Complex.Gamma ((z + w) / 2) * Complex.Gamma ((1 - z + w) / 2) /
      (Complex.Gamma (z / 2) * Complex.Gamma ((1 - z) / 2)))
  set B : ℝ := Cg * (1 + |τ|) ^ w.re * (1 + |w.im|) ^ (w.re + 1 / 2) *
    Real.exp (Real.pi * |w.im| / 2)
  have hgam : ‖G‖ ≤ B := by
    have h1 := hg τ w (by linarith) hw2
    have h2 : ‖(Real.pi : ℂ) ^ (-w) *
        (Complex.Gamma ((1 - z + w) / 2) / Complex.Gamma ((1 - z) / 2)) ^ 2‖ ≤ B := by
      rw [show 1 - z = (1 / 2 : ℂ) + ((-τ : ℝ) : ℂ) * I by dsimp [z]; push_cast; ring]
      simpa [B, abs_neg] using hg (-τ) w (by linarith) hw2
    have hsq : ‖G‖ ^ 2 ≤ B ^ 2 := by
      rw [← norm_pow, show G ^ 2 = ((Real.pi : ℂ) ^ (-w) * (Complex.Gamma ((z + w) / 2) /
          Complex.Gamma (z / 2)) ^ 2) * ((Real.pi : ℂ) ^ (-w) *
          (Complex.Gamma ((1 - z + w) / 2) / Complex.Gamma ((1 - z) / 2)) ^ 2) by dsimp [G]; ring,
        norm_mul, pow_two B]
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    nlinarith [norm_nonneg G, show 0 ≤ B by positivity]
  have hw_ge : σ₁ ≤ ‖w‖ := hw1.trans ((le_abs_self w.re).trans (Complex.abs_re_le_norm w))
  have hcos_le : ‖Complex.cos ((Real.pi : ℂ) * w)‖ ≤ Real.exp (Real.pi * |w.im|) := by
    rw [Complex.cos, norm_div, Complex.norm_ofNat]
    have h1 : ‖Complex.exp ((Real.pi : ℂ) * w * I)‖ ≤ Real.exp (Real.pi * |w.im|) := by
      rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
      simp only [mul_re, ofReal_re, ofReal_im, I_re, mul_zero, I_im, mul_one, zero_mul, sub_zero,
        zero_sub, mul_im, add_zero]
      have := neg_le_abs w.im; nlinarith [Real.pi_pos]
    have h2 : ‖Complex.exp (-((Real.pi : ℂ) * w) * I)‖ ≤ Real.exp (Real.pi * |w.im|) := by
      rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
      simp only [neg_mul, mul_re, neg_re, ofReal_re, ofReal_im, zero_mul, sub_zero, I_re, mul_zero,
        mul_im, add_zero, I_im, mul_one, zero_sub, neg_neg]
      have := le_abs_self w.im; nlinarith [Real.pi_pos]
    linarith [norm_add_le (Complex.exp ((Real.pi : ℂ) * w * I))
      (Complex.exp (-((Real.pi : ℂ) * w) * I))]
  have hexp_cos : ‖Complex.exp (w ^ 2) * Complex.cos ((Real.pi : ℂ) * w) ^ 2 / w‖ ≤
      Real.exp (σ₂ ^ 2) * σ₁⁻¹ * Real.exp (-w.im ^ 2 + 2 * Real.pi * |w.im|) := by
    rw [norm_div, norm_mul, Complex.norm_exp, norm_pow,
      show (w ^ 2).re = w.re ^ 2 - w.im ^ 2 by rw [sq, Complex.mul_re]; ring]
    have hcos2 : ‖Complex.cos ((Real.pi : ℂ) * w)‖ ^ 2 ≤ Real.exp (2 * Real.pi * |w.im|) :=
      (pow_le_pow_left₀ (norm_nonneg _) hcos_le 2).trans_eq
        (by rw [← Real.exp_nat_mul]; push_cast; ring_nf)
    have hre_sq : w.re ^ 2 ≤ σ₂ ^ 2 := by nlinarith
    calc _ ≤ Real.exp (σ₂ ^ 2 - w.im ^ 2) * Real.exp (2 * Real.pi * |w.im|) / σ₁ := by gcongr
      _ = Real.exp (σ₂ ^ 2) * σ₁⁻¹ * Real.exp (-w.im ^ 2 + 2 * Real.pi * |w.im|) := by
          rw [← Real.exp_add, show σ₂ ^ 2 - w.im ^ 2 + 2 * Real.pi * |w.im| =
            σ₂ ^ 2 + (-w.im ^ 2 + 2 * Real.pi * |w.im|) by ring, Real.exp_add, div_eq_mul_inv]; ring
  rw [DirichletCharacter.afeKernel_def]; simp only [Nat.cast_zero, add_zero]
  rw [show (Real.pi : ℂ) ^ (-w) * (Complex.exp (w ^ 2) * Complex.cos ((Real.pi : ℂ) * w) ^ 2 / w) *
        (Complex.Gamma ((z + w) / 2) * Complex.Gamma ((1 - z + w) / 2) /
          (Complex.Gamma (z / 2) * Complex.Gamma ((1 - z) / 2))) =
      G * (Complex.exp (w ^ 2) * Complex.cos ((Real.pi : ℂ) * w) ^ 2 / w) by dsimp [G]; ring,
    norm_mul]
  have hpow_exp : (1 + |w.im|) ^ (w.re + 1 / 2) ≤ Real.exp ((σ₂ + 1 / 2) * |w.im|) :=
    ((Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg w.im))
      (by linarith : w.re + 1 / 2 ≤ σ₂ + 1 / 2)).trans
      (Real.rpow_le_rpow (by positivity)
        (by linarith [Real.add_one_le_exp |w.im|] : 1 + |w.im| ≤ Real.exp |w.im|)
        (by linarith))).trans_eq (by rw [← Real.exp_mul]; ring_nf)
  have hquad : Real.exp ((σ₂ + 1 / 2) * |w.im|) * Real.exp (Real.pi * |w.im| / 2) *
      Real.exp (-w.im ^ 2 + 2 * Real.pi * |w.im|) ≤
      Real.exp (A ^ 2 / 3) * Real.exp (-(1 / 4) * w.im ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    have habs : |w.im| ^ 2 = w.im ^ 2 := sq_abs w.im
    dsimp [A]; nlinarith [sq_nonneg (3 / 2 * |w.im| - (5 * Real.pi / 2 + (σ₂ + 1 / 2)))]
  have hprod_le : (1 + |w.im|) ^ (w.re + 1 / 2) * Real.exp (Real.pi * |w.im| / 2) *
      Real.exp (-w.im ^ 2 + 2 * Real.pi * |w.im|) ≤
      Real.exp (A ^ 2 / 3) * Real.exp (-(1 / 4) * w.im ^ 2) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_exp (Real.exp_pos _).le)
      (Real.exp_pos _).le).trans hquad
  calc ‖G‖ * ‖Complex.exp (w ^ 2) * Complex.cos ((Real.pi : ℂ) * w) ^ 2 / w‖
      ≤ B * (Real.exp (σ₂ ^ 2) * σ₁⁻¹ * Real.exp (-w.im ^ 2 + 2 * Real.pi * |w.im|)) :=
        mul_le_mul hgam hexp_cos (norm_nonneg _) (by positivity)
    _ = Cg * Real.exp (σ₂ ^ 2) * σ₁⁻¹ * (1 + |τ|) ^ w.re *
        ((1 + |w.im|) ^ (w.re + 1 / 2) * Real.exp (Real.pi * |w.im| / 2) *
          Real.exp (-w.im ^ 2 + 2 * Real.pi * |w.im|)) := by dsimp [B]; ring
    _ ≤ Cg * Real.exp (σ₂ ^ 2) * σ₁⁻¹ * (1 + |τ|) ^ w.re *
        (Real.exp (A ^ 2 / 3) * Real.exp (-(1 / 4) * w.im ^ 2)) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = C * (1 + |τ|) ^ w.re * Real.exp (-(1 / 4) * w.im ^ 2) := by dsimp [C]; ring

/-! ## 1. Principal Coprime Double Series and Contour Shift -/

private noncomputable def zetaPoleCleared (s : ℂ) : ℂ :=
  Function.update (fun w : ℂ ↦ (w - 1) * riemannZeta w) 1 1 s

private lemma differentiable_zetaPoleCleared : Differentiable ℂ zetaPoleCleared := by
  rw [← differentiableOn_univ, ← differentiableOn_compl_singleton_and_continuousAt_iff
    (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : ℂ)), continuousAt_iff_punctured_nhds,
    ← Set.compl_eq_univ_sdiff]
  refine ⟨DifferentiableOn.congr (f := fun s : ℂ ↦ (s - 1) * riemannZeta s)
      (fun z hz ↦ ((differentiableAt_id.sub_const 1).mul
        (differentiableAt_riemannZeta hz)).differentiableWithinAt)
      (fun z hz ↦ by
        simp only [zetaPoleCleared, mem_compl_iff, mem_singleton_iff] at hz ⊢; simp [hz]),
    ?_⟩
  rw [show zetaPoleCleared 1 = 1 by simp [zetaPoleCleared]]
  refine riemannZeta_residue_one.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [mem_compl_iff, mem_singleton_iff] at hs; simp [zetaPoleCleared, hs]

private noncomputable def principalCoprimeSum (p : ℕ) (τ : ℝ) : ℂ :=
  let z : ℂ := (1 / 2 : ℂ) + (τ : ℂ) * Complex.I
  ∑' mn : ℕ × ℕ,
    if mn.1 = 0 ∨ mn.2 = 0 ∨ ¬ Nat.Coprime (mn.1 * mn.2) p then (0 : ℂ)
    else ((mn.1 : ℂ) ^ z * (mn.2 : ℂ) ^ (1 - z))⁻¹ *
      DirichletCharacter.afeWeight 0 z (((mn.1 : ℝ) * (mn.2 : ℝ)) / (p : ℝ))

private noncomputable def zetaCoprime (p : ℕ) (s : ℂ) : ℂ :=
  (1 - (p : ℂ) ^ (-s)) * riemannZeta s

private noncomputable def principalIntegrand (p : ℕ) (z w : ℂ) : ℂ :=
  DirichletCharacter.afeKernel 0 z w * (p : ℂ) ^ w *
    zetaCoprime p (z + w) * zetaCoprime p (1 - z + w)

private lemma differentiableAt_zetaCoprime {p : ℕ} [Fact p.Prime] {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (zetaCoprime p) s :=
  ((differentiableAt_const _).sub (differentiableAt_id.neg.const_cpow
    (Or.inl (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)))).mul
    (differentiableAt_riemannZeta hs)

private lemma norm_zetaCoprime_le {p : ℕ} [Fact p.Prime] {s : ℂ} (hs : 0 ≤ s.re) :
    ‖zetaCoprime p s‖ ≤ 2 * ‖riemannZeta s‖ := by
  have hp : p.Prime := Fact.out
  dsimp [zetaCoprime]; rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hpow : (p : ℝ) ^ (-s.re) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_le) (by linarith)
  calc ‖(1 : ℂ) - (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
    _ = 1 + (p : ℝ) ^ (-s.re) := by rw [norm_one, norm_natCast_cpow hp.ne_zero, neg_re]
    _ ≤ 2 := by linarith

private lemma LSeriesSummable_coprime_prime (p : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ if Nat.Coprime n p then (1 : ℂ) else 0) s := by
  refine Summable.of_norm_bounded (LSeriesSummable_one_iff.mpr hs).norm fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply]; split_ifs
    · exact le_rfl
    · simp only [zero_div, norm_zero]; exact norm_nonneg _

private lemma LSeries_coprime_prime (p : ℕ) [Fact p.Prime] {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ if Nat.Coprime n p then (1 : ℂ) else 0) s = zetaCoprime p s := by
  have hp : p.Prime := Fact.out
  have h1 : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs
  let indp : ℕ → ℂ := fun n ↦ if p ∣ n then 1 else 0
  have hindp_summ : LSeriesSummable indp s := by
    refine Summable.of_norm_bounded h1.norm fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, indp]; split_ifs
      · exact le_rfl
      · simp only [zero_div, norm_zero]; exact norm_nonneg _
  have hL_indp : LSeries indp s = (p : ℂ) ^ (-s) * riemannZeta s := by
    rw [← LSeries_one_eq_riemannZeta hs, LSeries, LSeries, ← tsum_mul_left]
    have hinj : ∑' m : ℕ, LSeries.term indp s (p * m) = ∑' n : ℕ, LSeries.term indp s n :=
      (mul_right_injective₀ hp.ne_zero).tsum_eq fun n hn ↦ by
        rw [Function.mem_support] at hn
        by_cases hpn : p ∣ n
        · obtain ⟨m, rfl⟩ := hpn; exact ⟨m, rfl⟩
        · exfalso; by_cases hn0 : n = 0
          · subst hn0; exact hn (by simp [LSeries.term])
          · exact hn (by simp [LSeries.term_of_ne_zero hn0, indp, hpn])
    rw [← hinj]; refine tsum_congr fun m ↦ ?_
    by_cases hm : m = 0
    · subst hm; simp [LSeries.term]
    · simp only [LSeries.term_of_ne_zero (mul_ne_zero hp.ne_zero hm), LSeries.term_of_ne_zero hm,
        indp, dvd_mul_right, ↓reduceIte, Pi.one_apply]
      rw [Nat.cast_mul, ← Complex.ofReal_natCast p, ← Complex.ofReal_natCast m,
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg m),
        Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.cpow_neg]; ring
  have hsub : (fun n : ℕ ↦ if Nat.Coprime n p then (1 : ℂ) else 0) = (1 : ℕ → ℂ) - indp := by
    funext n; simp only [Pi.sub_apply, Pi.one_apply, indp]
    have hiff : Nat.Coprime n p ↔ ¬ p ∣ n := by rw [Nat.coprime_comm]; exact hp.coprime_iff_not_dvd
    by_cases hpn : p ∣ n <;> simp [hiff, hpn]
  rw [hsub, LSeries_sub h1 hindp_summ, LSeries_one_eq_riemannZeta hs, hL_indp, zetaCoprime]; ring

private lemma differentiableOn_afeKernel_zero (τ : ℝ) :
    DifferentiableOn ℂ (fun w : ℂ ↦ DirichletCharacter.afeKernel 0 ((1 / 2 : ℂ) + (τ : ℂ) * I) w)
      {w : ℂ | 0 < w.re} := fun w hw ↦ by
  change 0 < w.re at hw; set z : ℂ := (1 / 2 : ℂ) + (τ : ℂ) * I
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, zero_re] at hw; linarith
  have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ (Real.pi : ℂ) ^ (-u)) w :=
    differentiableAt_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have h2 : DifferentiableAt ℂ
      (fun u : ℂ ↦ Complex.exp (u ^ 2) * Complex.cos ((Real.pi : ℂ) * u) ^ 2 / u) w :=
    (((differentiableAt_id.pow 2).cexp).mul
      (((differentiableAt_const _).mul differentiableAt_id).ccos.pow 2)).div differentiableAt_id hw0
  have h3a : DifferentiableAt ℂ (fun u : ℂ ↦ Complex.Gamma ((z + u) / 2)) w :=
    (Complex.differentiableAt_Gamma _ fun m h ↦ by
      have hre := congrArg Complex.re h; simp [z] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]).comp w
      (((differentiableAt_const z).add differentiableAt_id).div_const 2)
  have h3b : DifferentiableAt ℂ (fun u : ℂ ↦ Complex.Gamma ((1 - z + u) / 2)) w :=
    (Complex.differentiableAt_Gamma _ fun m h ↦ by
      have hre := congrArg Complex.re h; simp [z] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]).comp w
      (((differentiableAt_const (1 - z)).add differentiableAt_id).div_const 2)
  have hfun : (fun u : ℂ ↦ DirichletCharacter.afeKernel 0 z u) = fun u : ℂ ↦
      (Real.pi : ℂ) ^ (-u) * (Complex.exp (u ^ 2) * Complex.cos ((Real.pi : ℂ) * u) ^ 2 / u) *
        (Complex.Gamma ((z + u) / 2) * Complex.Gamma ((1 - z + u) / 2) /
          (Complex.Gamma (z / 2) * Complex.Gamma ((1 - z) / 2))) := by
    funext u; rw [DirichletCharacter.afeKernel_def]; simp
  rw [hfun]; exact ((h1.mul h2).mul ((h3a.mul h3b).div_const _)).differentiableWithinAt

private lemma principalCoprimeSum_eq_vertical_integral (p : ℕ) [Fact p.Prime] (τ : ℝ)
    {c : ℝ} (hc : 1 / 2 < c) :
    principalCoprimeSum p τ =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ u : ℝ, principalIntegrand p ((1 / 2 : ℂ) + (τ : ℂ) * I) ((c : ℂ) + (u : ℂ) * I) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  set z : ℂ := (1 / 2 : ℂ) + (τ : ℂ) * I
  set Fterm : ℕ × ℕ → ℝ → ℂ := fun mn u ↦
    if mn.1 = 0 ∨ mn.2 = 0 ∨ ¬ Nat.Coprime (mn.1 * mn.2) p then (0 : ℂ)
    else ((mn.1 : ℂ) ^ z * (mn.2 : ℂ) ^ (1 - z))⁻¹ *
      (DirichletCharacter.afeKernel 0 z ((c : ℂ) + (u : ℂ) * I) *
        ((((mn.1 : ℝ) * (mn.2 : ℝ)) / (p : ℝ) : ℝ) : ℂ) ^ (-((c : ℂ) + (u : ℂ) * I)))
  have hpt_sum (u : ℝ) :
      principalIntegrand p z ((c : ℂ) + (u : ℂ) * I) = ∑' mn : ℕ × ℕ, Fterm mn u := by
    set w : ℂ := (c : ℂ) + (u : ℂ) * I
    have hre1 : 1 < (z + w).re := by simp [z, w]; linarith
    have hre2 : 1 < (1 - z + w).re := by simp [z, w]; linarith
    dsimp [principalIntegrand]
    rw [← LSeries_coprime_prime p hre1, ← LSeries_coprime_prime p hre2, LSeries, LSeries,
      mul_assoc, tsum_mul_tsum_of_summable_norm (LSeriesSummable_coprime_prime p hre1).norm
        (LSeriesSummable_coprime_prime p hre2).norm, ← tsum_mul_left]
    refine tsum_congr fun mn ↦ ?_; dsimp [Fterm]; split_ifs with h0
    · rcases h0 with hm0 | hn0 | hncop
      · simp [hm0, LSeries.term_zero]
      · simp [hn0, LSeries.term_zero]
      · by_cases hm0 : mn.1 = 0
        · simp [hm0, LSeries.term_zero]
        · by_cases hn0 : mn.2 = 0
          · simp [hn0, LSeries.term_zero]
          · simp only [LSeries.term_of_ne_zero hm0, LSeries.term_of_ne_zero hn0]
            by_cases hc1 : Nat.Coprime mn.1 p
            · simp [show ¬ Nat.Coprime mn.2 p from fun h ↦ hncop (Nat.Coprime.mul_left hc1 h)]
            · simp [hc1]
    · push Not at h0
      have hc12 := Nat.coprime_mul_iff_left.mp h0.2.2
      rw [LSeries.term_of_ne_zero h0.1, LSeries.term_of_ne_zero h0.2.1,
        ite_eq_left_iff.mpr (fun h ↦ (h hc12.1).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hc12.2).elim)]
      have hm_pos : (0 : ℝ) < (mn.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0.1)
      have hn_pos : (0 : ℝ) < (mn.2 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0.2.1)
      have hdiv_pow : ((((mn.1 : ℝ) * (mn.2 : ℝ)) / (p : ℝ) : ℝ) : ℂ) ^ (-w) =
          (p : ℂ) ^ w * ((mn.1 : ℂ) ^ w)⁻¹ * ((mn.2 : ℂ) ^ w)⁻¹ := by
        rw [Complex.cpow_neg, Complex.ofReal_div,
          Complex.div_cpow_ofReal_nonneg (by positivity : (0 : ℝ) ≤ (mn.1 : ℝ) * (mn.2 : ℝ))
            hp_pos.le, inv_div, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg hm_pos.le hn_pos.le, div_eq_mul_inv, mul_inv]
        push_cast; ring
      rw [hdiv_pow, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr h0.1),
        Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr h0.2.1)]; ring
  obtain ⟨Ka, hKa, hKa_bd⟩ := exists_norm_afeKernel_zero_le (σ₁ := c) (σ₂ := c) (by linarith) le_rfl
  set Kτ : ℝ := Ka * (1 + |τ|) ^ c; set I₀ : ℝ := ∫ u : ℝ, Real.exp (-(1 / 4) * u ^ 2)
  have hI₀_int := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
  have hFterm_bd (mn : ℕ × ℕ) (u : ℝ) :
      ‖Fterm mn u‖ ≤ (Kτ * (p : ℝ) ^ c) *
        ((mn.1 : ℝ) ^ (-(c + 1 / 2)) * (mn.2 : ℝ) ^ (-(c + 1 / 2))) *
        Real.exp (-(1 / 4) * u ^ 2) := by
    dsimp [Fterm]; split_ifs with h0
    · rw [norm_zero]; positivity
    · push Not at h0
      have hm_pos : (0 : ℝ) < (mn.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0.1)
      have hn_pos : (0 : ℝ) < (mn.2 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0.2.1)
      have hy_pos : (0 : ℝ) < (mn.1 : ℝ) * (mn.2 : ℝ) / (p : ℝ) := by positivity
      rw [norm_mul, norm_mul, norm_inv, norm_mul, norm_natCast_cpow h0.1, norm_natCast_cpow h0.2.1,
        Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, show z.re = 1 / 2 by simp [z],
        show (1 - z).re = 1 / 2 by simp [z]; norm_num,
        show (-((c : ℂ) + (u : ℂ) * I)).re = -c by simp]
      have h1 : ‖DirichletCharacter.afeKernel 0 z ((c : ℂ) + (u : ℂ) * I)‖ ≤
          Kτ * Real.exp (-(1 / 4) * u ^ 2) := by
        simpa [z, Kτ] using hKa_bd τ ((c : ℂ) + (u : ℂ) * I) (by simp) (by simp)
      have hdiv : ((mn.1 : ℝ) * (mn.2 : ℝ) / (p : ℝ)) ^ (-c) =
          (p : ℝ) ^ c * ((mn.1 : ℝ) ^ (-c) * (mn.2 : ℝ) ^ (-c)) := by
        rw [Real.rpow_neg hy_pos.le, Real.div_rpow (by positivity) hp_pos.le, inv_div,
          Real.mul_rpow hm_pos.le hn_pos.le, div_eq_mul_inv, mul_inv,
          ← Real.rpow_neg hm_pos.le, ← Real.rpow_neg hn_pos.le]
      have hm_add (k : ℕ) (hk : (0 : ℝ) < (k : ℝ)) :
          ((k : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (k : ℝ) ^ (-c) = (k : ℝ) ^ (-(c + 1 / 2)) := by
        rw [← Real.rpow_neg hk.le, ← Real.rpow_add hk]; congr 1; ring
      rw [hdiv]
      calc _ ≤ ((mn.1 : ℝ) ^ (1 / 2 : ℝ) * (mn.2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ *
              (Kτ * Real.exp (-(1 / 4) * u ^ 2) *
                ((p : ℝ) ^ c * ((mn.1 : ℝ) ^ (-c) * (mn.2 : ℝ) ^ (-c)))) := by gcongr
        _ = (Kτ * (p : ℝ) ^ c) * ((((mn.1 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (mn.1 : ℝ) ^ (-c)) *
              (((mn.2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (mn.2 : ℝ) ^ (-c))) *
              Real.exp (-(1 / 4) * u ^ 2) := by rw [mul_inv]; ring
        _ = _ := by rw [hm_add _ hm_pos, hm_add _ hn_pos]
  have hFterm_int (mn : ℕ × ℕ) : Integrable (Fterm mn) := by
    refine (hI₀_int.const_mul _).mono' ?_ (Filter.Eventually.of_forall (hFterm_bd mn))
    dsimp [Fterm]; split_ifs with h0
    · exact continuous_const.aestronglyMeasurable
    · push Not at h0
      have hy_pos : (0 : ℝ) < (mn.1 : ℝ) * (mn.2 : ℝ) / (p : ℝ) := by
        have := Nat.cast_pos (α := ℝ).mpr (Nat.pos_of_ne_zero h0.1)
        have := Nat.cast_pos (α := ℝ).mpr (Nat.pos_of_ne_zero h0.2.1); positivity
      exact (continuous_const.mul (Continuous.mul
        ((differentiableOn_afeKernel_zero τ).continuousOn.comp_continuous
          (continuous_const.add (continuous_ofReal.mul continuous_const)) fun _ ↦ by simp; linarith)
        (((continuous_const.add (continuous_ofReal.mul continuous_const)).neg).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hy_pos.ne'))))).aestronglyMeasurable
  have hFterm_sum : Summable fun mn : ℕ × ℕ ↦ ∫ u : ℝ, ‖Fterm mn u‖ := by
    have hsum1 : Summable fun m : ℕ ↦ (m : ℝ) ^ (-(c + 1 / 2)) := by
      rw [Real.summable_nat_rpow]; linarith
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun mn ↦ ?_)
      ((hsum1.mul_of_nonneg hsum1 (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)).mul_left (Kτ * (p : ℝ) ^ c * I₀))
    exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hI₀_int.const_mul _) (Filter.Eventually.of_forall (hFterm_bd mn))).trans_eq
      (by rw [integral_const_mul]; dsimp [I₀]; ring)
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt_sum),
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hFterm_int hFterm_sum,
    ← tsum_mul_left, principalCoprimeSum]
  refine tsum_congr fun mn ↦ ?_; dsimp [Fterm]; split_ifs with h0
  · simp
  · push Not at h0
    have hy_pos : (0 : ℝ) < (mn.1 : ℝ) * (mn.2 : ℝ) / (p : ℝ) := by
      have := Nat.cast_pos (α := ℝ).mpr (Nat.pos_of_ne_zero h0.1)
      have := Nat.cast_pos (α := ℝ).mpr (Nat.pos_of_ne_zero h0.2.1); positivity
    rw [MeasureTheory.integral_const_mul,
      DirichletCharacter.afeWeight_eq_vertical_integral (by simp) (by simp; norm_num)
        (by linarith : 0 < c) hy_pos]; ring

private lemma norm_principalIntegrand_eta_le {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 4)
    {Ka Cη : ℝ} (hKa : 0 < Ka) (hCη : 0 < Cη)
    (hKa_bd : ∀ (τ : ℝ) (w : ℂ), η ≤ w.re → w.re ≤ 1 →
      ‖DirichletCharacter.afeKernel 0 ((1 / 2 : ℂ) + (τ : ℂ) * I) w‖ ≤
        Ka * (1 + |τ|) ^ w.re * Real.exp (-(1 / 4) * w.im ^ 2))
    (hCη_bd : ∀ y : ℝ,
      ‖riemannZeta (((1 / 2 + η : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ Cη * (1 + |y|) ^ (1 / 4 : ℝ))
    (p : ℕ) [Fact p.Prime] (τ u : ℝ) :
    ‖principalIntegrand p ((1 / 2 : ℂ) + (τ : ℂ) * I) ((η : ℂ) + (u : ℂ) * I)‖ ≤
      (Ka * (4 * Cη ^ 2) * Real.exp (1 / 2) * (p : ℝ) ^ η * (1 + |τ|) ^ (1 / 2 + η)) *
        Real.exp (-(1 / 8) * u ^ 2) := by
  have hp : p.Prime := Fact.out
  set z : ℂ := (1 / 2 : ℂ) + (τ : ℂ) * I
  dsimp [principalIntegrand]
  rw [norm_mul, norm_mul, norm_mul, norm_natCast_cpow hp.ne_zero,
    show ((η : ℂ) + (u : ℂ) * I).re = η by simp]
  have hK := hKa_bd τ ((η : ℂ) + (u : ℂ) * I) (by simp) (by simp; linarith)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, mul_im, zero_add] at hK
  have hzeta_shift (sgn : ℝ) (hsgn : |sgn| = 1) :
      ‖zetaCoprime p (((1 / 2 + η : ℝ) : ℂ) + ((sgn * τ + u : ℝ) : ℂ) * I)‖ ≤
        2 * Cη * (1 + |τ|) ^ (1 / 4 : ℝ) * (1 + |u|) ^ (1 / 4 : ℝ) := by
    refine (norm_zetaCoprime_le (by simp; linarith)).trans ?_
    have hmul : 1 + |sgn * τ + u| ≤ (1 + |τ|) * (1 + |u|) := by
      have htri := abs_add_le (sgn * τ) u
      rw [abs_mul, hsgn, one_mul] at htri; nlinarith [abs_nonneg τ, abs_nonneg u]
    have hpow : (1 + |sgn * τ + u|) ^ (1 / 4 : ℝ) ≤
        (1 + |τ|) ^ (1 / 4 : ℝ) * (1 + |u|) ^ (1 / 4 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hmul (by norm_num)
    calc 2 * ‖riemannZeta _‖ ≤ 2 * (Cη * (1 + |sgn * τ + u|) ^ (1 / 4 : ℝ)) := by
          gcongr; exact hCη_bd _
      _ ≤ 2 * (Cη * ((1 + |τ|) ^ (1 / 4 : ℝ) * (1 + |u|) ^ (1 / 4 : ℝ))) := by gcongr
      _ = _ := by ring
  have hz1 : ‖zetaCoprime p (z + ((η : ℂ) + (u : ℂ) * I))‖ ≤
      2 * Cη * (1 + |τ|) ^ (1 / 4 : ℝ) * (1 + |u|) ^ (1 / 4 : ℝ) := by
    rw [show z + ((η : ℂ) + (u : ℂ) * I) =
      ((1 / 2 + η : ℝ) : ℂ) + (((1 : ℝ) * τ + u : ℝ) : ℂ) * I by dsimp [z]; push_cast; ring]
    exact hzeta_shift 1 (by norm_num)
  have hz2 : ‖zetaCoprime p (1 - z + ((η : ℂ) + (u : ℂ) * I))‖ ≤
      2 * Cη * (1 + |τ|) ^ (1 / 4 : ℝ) * (1 + |u|) ^ (1 / 4 : ℝ) := by
    rw [show 1 - z + ((η : ℂ) + (u : ℂ) * I) =
      ((1 / 2 + η : ℝ) : ℂ) + (((-1 : ℝ) * τ + u : ℝ) : ℂ) * I by dsimp [z]; push_cast; ring]
    exact hzeta_shift (-1) (by norm_num)
  have hu_exp : (1 + |u|) ^ (1 / 2 : ℝ) * Real.exp (-(1 / 4) * u ^ 2) ≤
      Real.exp (1 / 2) * Real.exp (-(1 / 8) * u ^ 2) := by
    have h := one_add_rpow_mul_exp_neg_sq_le (B := 1 / 2) (c := 1 / 4) (x := |u|)
      (by norm_num) (by norm_num) (abs_nonneg u)
    rw [sq_abs] at h; norm_num at h
    simpa [neg_mul] using h
  have hτ_c : (1 + |τ|) ^ η * ((1 + |τ|) ^ (1 / 4 : ℝ) * (1 + |τ|) ^ (1 / 4 : ℝ)) =
      (1 + |τ|) ^ (1 / 2 + η) := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]; congr 1; ring
  have hu_c : (1 + |u|) ^ (1 / 4 : ℝ) * (1 + |u|) ^ (1 / 4 : ℝ) = (1 + |u|) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
  calc _ ≤ (Ka * (1 + |τ|) ^ η * Real.exp (-(1 / 4) * u ^ 2)) * (p : ℝ) ^ η *
          (2 * Cη * (1 + |τ|) ^ (1 / 4 : ℝ) * (1 + |u|) ^ (1 / 4 : ℝ)) *
          (2 * Cη * (1 + |τ|) ^ (1 / 4 : ℝ) * (1 + |u|) ^ (1 / 4 : ℝ)) := by gcongr
    _ = Ka * (4 * Cη ^ 2) * (p : ℝ) ^ η *
          ((1 + |τ|) ^ η * ((1 + |τ|) ^ (1 / 4 : ℝ) * (1 + |τ|) ^ (1 / 4 : ℝ))) *
          (((1 + |u|) ^ (1 / 4 : ℝ) * (1 + |u|) ^ (1 / 4 : ℝ)) *
            Real.exp (-(1 / 4) * u ^ 2)) := by ring
    _ = Ka * (4 * Cη ^ 2) * (p : ℝ) ^ η * (1 + |τ|) ^ (1 / 2 + η) *
          ((1 + |u|) ^ (1 / 2 : ℝ) * Real.exp (-(1 / 4) * u ^ 2)) := by rw [hτ_c, hu_c]
    _ ≤ Ka * (4 * Cη ^ 2) * (p : ℝ) ^ η * (1 + |τ|) ^ (1 / 2 + η) *
          (Real.exp (1 / 2) * Real.exp (-(1 / 8) * u ^ 2)) :=
        mul_le_mul_of_nonneg_left hu_exp (by positivity)
    _ = _ := by ring

private lemma principalIntegrand_shift_large_tau (p : ℕ) [Fact p.Prime] {τ η : ℝ}
    (hτ : 1 < |τ|) (hη : 0 < η) (hη_le : η ≤ 1 / 4) :
    let z : ℂ := (1 / 2 : ℂ) + (τ : ℂ) * I
    principalCoprimeSum p τ =
      DirichletCharacter.afeKernel 0 z (1 - z) * (p : ℂ) ^ (1 - z) *
          (1 - (p : ℂ) ^ (-1 : ℂ)) * zetaCoprime p (2 - 2 * z) +
        DirichletCharacter.afeKernel 0 z z * (p : ℂ) ^ z *
          (1 - (p : ℂ) ^ (-1 : ℂ)) * zetaCoprime p (2 * z) +
        (2 * Real.pi : ℂ)⁻¹ * ∫ u : ℝ, principalIntegrand p z ((η : ℂ) + (u : ℂ) * I) := by
  intro z
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set Φ : ℂ → ℂ := principalIntegrand p z; set U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  set w₁ : ℂ := 1 - z; set w₂ : ℂ := z
  have hw12 : w₁ ≠ w₂ := fun h ↦ by
    have him := congrArg Complex.im h; simp [w₁, w₂, z] at him
    have : τ = 0 := by linarith
    rw [this, abs_zero] at hτ; linarith
  set S : Finset ℂ := {w₁, w₂}
  have hΦ_diff : DifferentiableOn ℂ Φ (U \ (S : Set ℂ)) := fun w hw ↦ by
    have hne1 : w ≠ w₁ := fun h ↦ hw.2 (by simp [S, h])
    have hne2 : w ≠ w₂ := fun h ↦ hw.2 (by simp [S, h])
    exact ((((differentiableOn_afeKernel_zero τ).differentiableAt (hU_open.mem_nhds hw.1)).mul
      (differentiableAt_id.const_cpow (Or.inl hp0))).mul
      ((differentiableAt_zetaCoprime (p := p) (fun h ↦ hne1 (by
          simp only [Pi.add_apply, id_eq] at h; dsimp [w₁]; linear_combination h))).comp w
        ((differentiableAt_const z).add differentiableAt_id))).mul
      ((differentiableAt_zetaCoprime (p := p) (fun h ↦ hne2 (by
          simp only [Pi.add_apply, id_eq] at h; dsimp [w₂]; linear_combination h))).comp w
        ((differentiableAt_const (1 - z)).add differentiableAt_id)) |>.differentiableWithinAt
  have hpc_an (a₀ w₀ : ℂ) : AnalyticAt ℂ (fun u : ℂ ↦
      (1 - (p : ℂ) ^ (-(a₀ + u))) * zetaPoleCleared (a₀ + u)) w₀ :=
    (((differentiable_const _).sub
      (((differentiable_const a₀).add differentiable_id).neg.const_cpow (Or.inl hp0))).mul
      (differentiable_zetaPoleCleared.comp
        ((differentiable_const a₀).add differentiable_id))).analyticAt w₀
  have hzc_an (a₀ w₀ : ℂ) (hne : a₀ + w₀ ≠ 1) :
      AnalyticAt ℂ (fun u : ℂ ↦ zetaCoprime p (a₀ + u)) w₀ :=
    DifferentiableOn.analyticAt (fun u hu ↦
      ((differentiableAt_zetaCoprime (p := p) hu).comp u
        ((differentiableAt_const a₀).add differentiableAt_id)).differentiableWithinAt)
      ((isOpen_ne.preimage (continuous_const.add continuous_id)).mem_nhds hne)
  have hg1_an : AnalyticAt ℂ (fun w : ℂ ↦ DirichletCharacter.afeKernel 0 z w * (p : ℂ) ^ w *
      ((1 - (p : ℂ) ^ (-(z + w))) * zetaPoleCleared (z + w)) * zetaCoprime p (1 - z + w)) w₁ :=
    ((((differentiableOn_afeKernel_zero τ).analyticAt
        (hU_open.mem_nhds (by simp [U, w₁, z]; norm_num))).mul
      ((differentiable_id.const_cpow (Or.inl hp0)).analyticAt w₁)).mul
      (hpc_an z w₁)).mul
      (hzc_an (1 - z) w₁ (fun h ↦ hw12 (by dsimp [w₁, w₂]; linear_combination h)))
  have hg2_an : AnalyticAt ℂ (fun w : ℂ ↦ DirichletCharacter.afeKernel 0 z w * (p : ℂ) ^ w *
      zetaCoprime p (z + w) *
        ((1 - (p : ℂ) ^ (-(1 - z + w))) * zetaPoleCleared (1 - z + w))) w₂ :=
    ((((differentiableOn_afeKernel_zero τ).analyticAt
        (hU_open.mem_nhds (by simp [U, w₂, z]))).mul
      ((differentiable_id.const_cpow (Or.inl hp0)).analyticAt w₂)).mul
      (hzc_an z w₂ (fun h ↦ hw12 (by dsimp [w₁, w₂]; linear_combination -h)))).mul
      (hpc_an (1 - z) w₂)
  have hΦ_eq1 : Φ =ᶠ[𝓝[≠] w₁] fun w ↦
      (w - w₁) ^ (-1 : ℤ) • (DirichletCharacter.afeKernel 0 z w * (p : ℂ) ^ w *
        ((1 - (p : ℂ) ^ (-(z + w))) * zetaPoleCleared (z + w)) * zetaCoprime p (1 - z + w)) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hne : w - w₁ ≠ 0 := sub_ne_zero.mpr hw
    have hzw1 : z + w ≠ 1 := fun h ↦ hne (by dsimp [w₁]; linear_combination h)
    have hpc : zetaPoleCleared (z + w) = (w - w₁) * riemannZeta (z + w) := by
      simp only [zetaPoleCleared, Function.update_of_ne hzw1, w₁]; congr 1; ring
    simp only [Φ, principalIntegrand, zetaCoprime, smul_eq_mul, zpow_neg_one, hpc]
    field_simp [hne]
  have hΦ_eq2 : Φ =ᶠ[𝓝[≠] w₂] fun w ↦
      (w - w₂) ^ (-1 : ℤ) • (DirichletCharacter.afeKernel 0 z w * (p : ℂ) ^ w *
        zetaCoprime p (z + w) *
        ((1 - (p : ℂ) ^ (-(1 - z + w))) * zetaPoleCleared (1 - z + w))) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hne : w - w₂ ≠ 0 := sub_ne_zero.mpr hw
    have h1zw1 : 1 - z + w ≠ 1 := fun h ↦ hne (by dsimp [w₂]; linear_combination h)
    have hpc : zetaPoleCleared (1 - z + w) = (w - w₂) * riemannZeta (1 - z + w) := by
      simp only [zetaPoleCleared, Function.update_of_ne h1zw1, w₂]; congr 1; ring
    simp only [Φ, principalIntegrand, zetaCoprime, smul_eq_mul, zpow_neg_one, hpc]
    field_simp [hne]
  have hres1 : TauCeti.Contour.residue Φ w₁ =
      DirichletCharacter.afeKernel 0 z (1 - z) * (p : ℂ) ^ (1 - z) *
        (1 - (p : ℂ) ^ (-1 : ℂ)) * zetaCoprime p (2 - 2 * z) := by
    have h := TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (n := -1) le_rfl hg1_an hΦ_eq1
    simp only [sub_self, Int.toNat_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      iteratedDeriv_zero] at h
    rw [show z + w₁ = 1 by dsimp [w₁]; ring, show 1 - z + w₁ = 2 - 2 * z by dsimp [w₁]; ring] at h
    simpa [zetaPoleCleared, w₁] using h
  have hres2 : TauCeti.Contour.residue Φ w₂ =
      DirichletCharacter.afeKernel 0 z z * (p : ℂ) ^ z *
        (1 - (p : ℂ) ^ (-1 : ℂ)) * zetaCoprime p (2 * z) := by
    have h := TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (n := -1) le_rfl hg2_an hΦ_eq2
    simp only [sub_self, Int.toNat_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      iteratedDeriv_zero] at h
    rw [show 1 - z + w₂ = 1 by dsimp [w₂]; ring, show z + w₂ = 2 * z by dsimp [w₂]; ring] at h
    simpa [zetaPoleCleared, w₂, mul_comm, mul_left_comm, mul_assoc] using h
  obtain ⟨Ka, hKa, hKa_bd⟩ := exists_norm_afeKernel_zero_le (σ₁ := η) (σ₂ := 1) hη (by linarith)
  obtain ⟨Cη, hCη, hCη_bd⟩ := exists_norm_riemannZeta_half_add_eps_le hη hη_le
  have hcont_line (σ : ℝ) (hσ : 0 < σ) (hσne : σ ≠ 1 / 2) :
      Continuous (fun u : ℝ ↦ Φ ((σ : ℂ) + (u : ℂ) * I)) :=
    hΦ_diff.continuousOn.comp_continuous
      (continuous_const.add (continuous_ofReal.mul continuous_const)) fun u ↦ by
        refine ⟨by simp [U, hσ], ?_⟩
        simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor <;> intro h <;>
          (have hre := congrArg Complex.re h; simp [w₁, w₂, z] at hre; apply hσne; linarith)
  have hI_int_1 : Integrable (fun u : ℝ ↦ Φ ((1 : ℂ) + (u : ℂ) * I)) := by
    set Bz1 : ℝ := 2 * (1 + 1 / (1 / 2 : ℝ))
    have hc1 : Continuous (fun u : ℝ ↦ Φ ((1 : ℂ) + (u : ℂ) * I)) := by
      simpa [ofReal_one] using hcont_line 1 zero_lt_one (by norm_num)
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
      (Ka * (1 + |τ|) ^ (1 : ℝ) * (p : ℝ) * Bz1 ^ 2)).mono' hc1.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp [Φ, principalIntegrand]
    rw [norm_mul, norm_mul, norm_mul, norm_natCast_cpow hp.ne_zero,
      show ((1 : ℂ) + (u : ℂ) * I).re = 1 by simp, Real.rpow_one]
    have hK := hKa_bd τ ((1 : ℂ) + (u : ℂ) * I) (by simp; linarith) (by simp)
    simp only [add_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, one_im, mul_im, zero_add] at hK
    have hzp1 (s : ℂ) (hs : s.re = 3 / 2) : ‖zetaCoprime p s‖ ≤ Bz1 :=
      (norm_zetaCoprime_le (by linarith)).trans (by
        have hb := RiemannZeta.norm_riemannZeta_le_one_add_inv (s := s) (by linarith)
        rw [hs, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at hb
        exact mul_le_mul_of_nonneg_left hb zero_le_two)
    have h1 := hzp1 (z + ((1 : ℂ) + (u : ℂ) * I)) (by simp [z]; norm_num)
    have h2 := hzp1 (1 - z + ((1 : ℂ) + (u : ℂ) * I)) (by simp [z]; norm_num)
    calc _ ≤ (Ka * (1 + |τ|) ^ (1 : ℝ) * Real.exp (-(1 / 4) * u ^ 2)) * (p : ℝ) * Bz1 * Bz1 := by
          gcongr
      _ = _ := by ring
  have hI_int_η : Integrable (fun u : ℝ ↦ Φ ((η : ℂ) + (u : ℂ) * I)) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul _).mono'
      (hcont_line η hη (by linarith)).aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦
        norm_principalIntegrand_eta_le hη hη_le hKa hCη hKa_bd hCη_bd p τ u)
  have hrect_eq (M : ℝ) (hM : |τ| + 1 ≤ M) :
      (∫ x in η..1, Φ ((x : ℂ) + ((-M : ℝ) : ℂ) * I)) -
        (∫ x in η..1, Φ ((x : ℂ) + (M : ℂ) * I)) +
        I * (∫ u in (-M)..M, Φ ((1 : ℂ) + (u : ℂ) * I)) -
        I * (∫ u in (-M)..M, Φ ((η : ℂ) + (u : ℂ) * I)) =
      2 * (Real.pi : ℂ) * I * (TauCeti.Contour.residue Φ w₁ + TauCeti.Contour.residue Φ w₂) := by
    have h := integral_rectBoundary_two_poles hU_open hw12 (by linarith : η < 1)
      (by linarith [abs_nonneg τ] : 0 < M)
      (fun u hu ↦ by
        have h1 := hu.1; simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero] at h1
        rw [Set.uIcc_of_le (by linarith)] at h1; change 0 < u.re; linarith [h1.1])
      ⟨by simp [w₁, z]; linarith, by simp [w₁, z],
       by simp [w₁, z]; linarith [le_abs_self τ], by simp [w₁, z]; linarith [neg_abs_le τ]⟩
      ⟨by simp [w₂, z]; linarith, by simp [w₂, z]; norm_num,
       by simp [w₂, z]; linarith [neg_abs_le τ], by simp [w₂, z]; linarith [le_abs_self τ]⟩
      hΦ_diff
      (((analyticAt_id.sub analyticAt_const).meromorphicAt.inv.mul hg1_an.meromorphicAt).congr
        (hΦ_eq1.symm.mono fun w hw ↦ by simpa [zpow_neg_one, smul_eq_mul] using hw))
      (((analyticAt_id.sub analyticAt_const).meromorphicAt.inv.mul hg2_an.meromorphicAt).congr
        (hΦ_eq2.symm.mono fun w hw ↦ by simpa [zpow_neg_one, smul_eq_mul] using hw))
    simpa [ofReal_one] using h
  have hhoriz (sgn : ℝ) (hsgn : |sgn| = 1) :
      Tendsto (fun M : ℝ ↦ ∫ x in η..1, Φ ((x : ℂ) + ((sgn * M : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    set C_h : ℝ := Ka * (1 + |τ|) * (p : ℝ) * (196 * (1 + |τ|) ^ 2)
    refine squeeze_zero_norm' ?_ (show Tendsto
      (fun M : ℝ ↦ (1 - η) * (C_h * (1 + M) ^ 2 * Real.exp (-(1 / 4) * M ^ 2)))
      atTop (𝓝 0) from by
        have h1 : Tendsto (fun M : ℝ ↦ (1 + M) ^ 2 * Real.exp (-(1 / 4) * M ^ 2))
            atTop (𝓝 0) :=
          squeeze_zero' (eventually_ge_atTop (0 : ℝ) |>.mono fun M hM ↦ by positivity)
            (eventually_ge_atTop (0 : ℝ) |>.mono fun M hM ↦ by
              have h := one_add_rpow_mul_exp_neg_sq_le (B := 2) (c := 1 / 4) (x := M)
                (by norm_num) (by norm_num) hM
              norm_num at h; simpa [neg_mul] using h)
            (by simpa [mul_zero] using (Real.tendsto_exp_atBot.comp
              (Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 8 : ℝ) < 0)
                (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))).const_mul (Real.exp 8))
        simpa [mul_assoc, mul_zero] using ((h1.const_mul C_h).const_mul (1 - η)))
    filter_upwards [eventually_ge_atTop (|τ| + 1)] with M hM
    have hM_pos : 0 < M := by linarith [abs_nonneg τ]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C_h * (1 + M) ^ 2 * Real.exp (-(1 / 4) * M ^ 2)) fun x hx ↦ ?_).trans_eq (by
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - η)]; ring)
    rw [Set.uIoc_of_le (by linarith : η ≤ 1)] at hx
    set w : ℂ := (x : ℂ) + ((sgn * M : ℝ) : ℂ) * I
    have hw_re : w.re = x := by simp [w]
    have hwm_sq : w.im ^ 2 = M ^ 2 := by
      simp only [w, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
        add_zero, zero_add]
      rw [mul_pow, ← sq_abs sgn, hsgn, one_pow, one_mul]
    have hK := hKa_bd τ w (by rw [hw_re]; exact hx.1.le) (by rw [hw_re]; exact hx.2)
    rw [hw_re, hwm_sq] at hK
    have h1τx : (1 + |τ|) ^ x ≤ 1 + |τ| :=
      (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg τ)) hx.2).trans_eq
        (Real.rpow_one _)
    have hp_x : (p : ℝ) ^ x ≤ (p : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le : (1 : ℝ) ≤ (p : ℝ))
        hx.2).trans_eq (Real.rpow_one _)
    have hz_hor (s : ℂ) (hs_re : s.re = 1 / 2 + x)
        (hs_im : |s.im| = |τ + sgn * M| ∨ |s.im| = |-τ + sgn * M|) :
        ‖zetaCoprime p s‖ ≤ 14 * ((1 + |τ|) * (1 + M)) := by
      have him_ge : 1 ≤ |s.im| := by
        rcases hs_im with h | h <;> rw [h]
        · have h1 := abs_sub (τ + sgn * M) τ; simp only [add_sub_cancel_left] at h1
          rw [abs_mul, hsgn, one_mul, abs_of_pos hM_pos] at h1; linarith
        · have h1 := abs_sub (-τ + sgn * M) (-τ); simp only [add_sub_cancel_left, abs_neg] at h1
          rw [abs_mul, hsgn, one_mul, abs_of_pos hM_pos] at h1; linarith
      have him_ub : 1 + |s.im| ≤ (1 + |τ|) * (1 + M) := by
        rcases hs_im with h | h <;> rw [h]
        · have h1 := (abs_add_le τ (sgn * M)).trans
            (by rw [abs_mul, hsgn, one_mul, abs_of_pos hM_pos])
          nlinarith [abs_nonneg τ]
        · have h1 := (abs_add_le (-τ) (sgn * M)).trans
            (by rw [abs_neg, abs_mul, hsgn, one_mul, abs_of_pos hM_pos])
          nlinarith [abs_nonneg τ]
      refine (norm_zetaCoprime_le (by linarith [hx.1])).trans ?_
      have hb := RiemannZeta.norm_riemannZeta_le_of_half_le_re (s := s) (by linarith [hx.1]) him_ge
      nlinarith [hx.2, abs_nonneg τ]
    have hz1 := hz_hor (z + w) (by simp [z, w]) (Or.inl (by simp [z, w]))
    have hz2 := hz_hor (1 - z + w) (by simp [z, w]; ring) (Or.inr (by simp [z, w]))
    dsimp [Φ, principalIntegrand]
    rw [norm_mul, norm_mul, norm_mul, norm_natCast_cpow hp.ne_zero, hw_re]
    have hK' : ‖DirichletCharacter.afeKernel 0 z w‖ ≤
        Ka * (1 + |τ|) * Real.exp (-(1 / 4) * M ^ 2) := hK.trans (by gcongr)
    calc _ ≤ (Ka * (1 + |τ|) * Real.exp (-(1 / 4) * M ^ 2)) * (p : ℝ) *
            (14 * ((1 + |τ|) * (1 + M))) * (14 * ((1 + |τ|) * (1 + M))) := by gcongr
      _ = C_h * (1 + M) ^ 2 * Real.exp (-(1 / 4) * M ^ 2) := by
          dsimp [C_h]; ring
  have hbot0 : Tendsto (fun M : ℝ ↦ ∫ x in η..1, Φ ((x : ℂ) + ((-M : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    simpa [neg_mul, one_mul] using hhoriz (-1) (by norm_num)
  have htop0 : Tendsto (fun M : ℝ ↦ ∫ x in η..1, Φ ((x : ℂ) + (M : ℂ) * I)) atTop (𝓝 0) := by
    simpa [one_mul] using hhoriz 1 (by norm_num)
  have hres_lim := tendsto_nhds_unique
    (((hbot0.sub htop0).add ((MeasureTheory.intervalIntegral_tendsto_integral hI_int_1
        tendsto_neg_atTop_atBot tendsto_id).const_mul I)).sub
      ((MeasureTheory.intervalIntegral_tendsto_integral hI_int_η
        tendsto_neg_atTop_atBot tendsto_id).const_mul I))
    (tendsto_const_nhds.congr' ((eventually_ge_atTop (|τ| + 1)).mono fun M hM ↦ by
      simpa only [id_eq] using (hrect_eq M hM).symm))
  simp only [sub_self, zero_add] at hres_lim
  rw [principalCoprimeSum_eq_vertical_integral p τ (by norm_num : (1 / 2 : ℝ) < 1),
    ← hres1, ← hres2]
  have h2 : (∫ u : ℝ, Φ ((1 : ℂ) + (u : ℂ) * I)) - (∫ u : ℝ, Φ ((η : ℂ) + (u : ℂ) * I)) -
      2 * (Real.pi : ℂ) * (TauCeti.Contour.residue Φ w₁ + TauCeti.Contour.residue Φ w₂) = 0 :=
    (mul_eq_zero.mp (show I * _ = 0 by linear_combination hres_lim)).resolve_left I_ne_zero
  have h4 : (2 * (Real.pi : ℂ))⁻¹ * (2 * (Real.pi : ℂ)) = 1 :=
    inv_mul_cancel₀ (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  linear_combination (2 * (Real.pi : ℂ))⁻¹ * h2 +
    (TauCeti.Contour.residue Φ w₁ + TauCeti.Contour.residue Φ w₂) * h4

private lemma exists_norm_principalCoprimeSum_le {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 4) :
    ∃ C > 0, ∀ (p : ℕ) [Fact p.Prime] (τ : ℝ),
      (2 * (p : ℝ) ^ (1 / 2 : ℝ) / ((p : ℝ) - 1)) * ‖principalCoprimeSum p τ‖ ≤
        C * (p : ℝ) ^ η + C * (p : ℝ) ^ (-(1 / 2 : ℝ) + η) * (1 + |τ|) ^ (1 / 2 + η) := by
  set c_sm : ℝ := 1 / 2 + η
  obtain ⟨Ksm, hKsm, hKsm_bd⟩ :=
    exists_norm_afeKernel_zero_le (σ₁ := c_sm) (σ₂ := c_sm) (by positivity) le_rfl
  obtain ⟨Ka, hKa, hKa_bd⟩ := exists_norm_afeKernel_zero_le (σ₁ := η) (σ₂ := 1) hη (by linarith)
  obtain ⟨Cη, hCη, hCη_bd⟩ := exists_norm_riemannZeta_half_add_eps_le hη hη_le
  set I₄ : ℝ := ∫ u : ℝ, Real.exp (-(1 / 4) * u ^ 2)
  set I₈ : ℝ := ∫ u : ℝ, Real.exp (-(1 / 8) * u ^ 2)
  have hI₄_int := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
  have hI₈_int := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)
  have hI₄_pos : 0 < I₄ := integral_pos_of_integrable_nonneg_ne_zero (by fun_prop) hI₄_int
    (fun _ ↦ (Real.exp_pos _).le) (x := 0) (Real.exp_ne_zero _)
  have hI₈_pos : 0 < I₈ := integral_pos_of_integrable_nonneg_ne_zero (by fun_prop) hI₈_int
    (fun _ ↦ (Real.exp_pos _).le) (x := 0) (Real.exp_ne_zero _)
  set Bz : ℝ := 2 * (1 + 1 / η)
  set C_sm : ℝ := 4 * ((2 * Real.pi)⁻¹ * (Ksm * 2 ^ c_sm * Bz ^ 2 * I₄))
  set C_res : ℝ := 4 * (2 * (Ka * 2 * 24 * Real.exp (9 / 2)))
  set C_sh : ℝ := 4 * ((2 * Real.pi)⁻¹ * (Ka * (4 * Cη ^ 2) * Real.exp (1 / 2) * I₈))
  set C : ℝ := max (max C_sm C_res) C_sh
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun p _ τ ↦ ?_⟩
  have hp : p.Prime := Fact.out
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h2pi_norm : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hpref : 2 * (p : ℝ) ^ (1 / 2 : ℝ) / ((p : ℝ) - 1) ≤ 4 * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 1)]
    have hsq : (p : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) ^ (-(1 / 2 : ℝ)) * (p : ℝ) := by
      have h := (Real.rpow_add hp_pos (-(1 / 2 : ℝ)) 1).symm
      rw [Real.rpow_one] at h; rw [h]; norm_num
    nlinarith [Real.rpow_nonneg hp_pos.le (-(1 / 2 : ℝ))]
  set z : ℂ := (1 / 2 : ℂ) + (τ : ℂ) * I
  by_cases hτ : |τ| ≤ 1
  · have hsm : ‖principalCoprimeSum p τ‖ ≤
        (2 * Real.pi)⁻¹ * (Ksm * 2 ^ c_sm * Bz ^ 2 * I₄) * (p : ℝ) ^ c_sm := by
      rw [principalCoprimeSum_eq_vertical_integral p τ (by dsimp [c_sm]; linarith : 1 / 2 < c_sm),
        norm_mul, norm_inv, h2pi_norm]
      have hzp (s : ℂ) (hs : s.re = 1 + η) : ‖zetaCoprime p s‖ ≤ Bz :=
        (norm_zetaCoprime_le (by linarith)).trans (by
          simpa [hs, Bz] using mul_le_mul_of_nonneg_left
            (RiemannZeta.norm_riemannZeta_le_one_add_inv (s := s) (by linarith)) zero_le_two)
      have hint : ‖∫ u : ℝ, principalIntegrand p z ((c_sm : ℂ) + (u : ℂ) * I)‖ ≤
          (Ksm * 2 ^ c_sm * Bz ^ 2 * (p : ℝ) ^ c_sm) * I₄ :=
        (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (hI₄_int.const_mul _)
          (Filter.Eventually.of_forall fun u ↦ by
            dsimp [principalIntegrand]
            rw [norm_mul, norm_mul, norm_mul, norm_natCast_cpow hp.ne_zero,
              show ((c_sm : ℂ) + (u : ℂ) * I).re = c_sm by simp]
            have hK1 : ‖DirichletCharacter.afeKernel 0 z ((c_sm : ℂ) + (u : ℂ) * I)‖ ≤
                Ksm * 2 ^ c_sm * Real.exp (-(1 / 4) * u ^ 2) := by
              have h0 := hKsm_bd τ ((c_sm : ℂ) + (u : ℂ) * I) (by simp) (by simp)
              simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
                sub_self, add_zero, add_im, mul_im, zero_add] at h0
              have h2 : (1 + |τ|) ^ c_sm ≤ 2 ^ c_sm :=
                Real.rpow_le_rpow (by positivity) (by linarith) (by dsimp [c_sm]; linarith)
              exact h0.trans (by gcongr)
            have h1 := hzp (z + ((c_sm : ℂ) + (u : ℂ) * I)) (by simp [z, c_sm]; ring)
            have h2 := hzp (1 - z + ((c_sm : ℂ) + (u : ℂ) * I)) (by simp [z, c_sm]; ring)
            calc _ ≤ (Ksm * 2 ^ c_sm * Real.exp (-(1 / 4) * u ^ 2)) *
                    (p : ℝ) ^ c_sm * Bz * Bz := by gcongr
              _ = _ := by ring)).trans_eq (integral_const_mul _ _))
      exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq (by ring)
    have hmain : (2 * (p : ℝ) ^ (1 / 2 : ℝ) / ((p : ℝ) - 1)) * ‖principalCoprimeSum p τ‖ ≤
        C_sm * (p : ℝ) ^ η :=
      (mul_le_mul hpref hsm (norm_nonneg _) (by positivity)).trans_eq (by
        calc _ = C_sm * ((p : ℝ) ^ (-(1 / 2 : ℝ)) * (p : ℝ) ^ c_sm) := by dsimp [C_sm]; ring
          _ = C_sm * (p : ℝ) ^ η := by rw [← Real.rpow_add hp_pos]; congr 2; dsimp [c_sm]; ring)
    have hle1 : C_sm * (p : ℝ) ^ η ≤ C * (p : ℝ) ^ η :=
      mul_le_mul_of_nonneg_right ((le_max_left C_sm C_res).trans (le_max_left _ _)) (by positivity)
    linarith [show 0 ≤ C * (p : ℝ) ^ (-(1 / 2 : ℝ) + η) * (1 + |τ|) ^ (1 / 2 + η) by positivity]
  · push Not at hτ
    have hshift := principalIntegrand_shift_large_tau p hτ hη hη_le
    dsimp only [] at hshift
    have hres_bd (w s : ℂ) (hw_re : w.re = 1 / 2) (hw_im : |w.im| = |τ|)
        (hs_re : s.re = 1) (hs_im : |s.im| = 2 * |τ|) :
        ‖DirichletCharacter.afeKernel 0 z w * (p : ℂ) ^ w *
          (1 - (p : ℂ) ^ (-1 : ℂ)) * zetaCoprime p s‖ ≤
          Ka * 2 * 24 * Real.exp (9 / 2) * (p : ℝ) ^ (1 / 2 : ℝ) := by
      rw [norm_mul, norm_mul, norm_mul, norm_natCast_cpow hp.ne_zero, hw_re]
      have hK := hKa_bd τ w (by linarith) (by linarith)
      rw [hw_re, show w.im ^ 2 = τ ^ 2 by rw [← sq_abs w.im, hw_im, sq_abs]] at hK
      have heul : ‖(1 : ℂ) - (p : ℂ) ^ (-1 : ℂ)‖ ≤ 2 := by
        have hp_inv : (p : ℝ) ^ (-1 : ℝ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_le) (by norm_num)
        calc ‖(1 : ℂ) - (p : ℂ) ^ (-1 : ℂ)‖ ≤ 1 + ‖(p : ℂ) ^ (-1 : ℂ)‖ := by
              simpa using norm_sub_le (1 : ℂ) ((p : ℂ) ^ (-1 : ℂ))
          _ = 1 + (p : ℝ) ^ (-1 : ℝ) := by rw [norm_natCast_cpow hp.ne_zero]; simp
          _ ≤ 2 := by linarith
      have hzs : ‖zetaCoprime p s‖ ≤ 24 * (1 + |τ|) := by
        refine (norm_zetaCoprime_le (by linarith)).trans ?_
        have hb := RiemannZeta.norm_riemannZeta_le_of_half_le_re (s := s) (by linarith)
          (by rw [hs_im]; linarith)
        rw [hs_re, hs_im] at hb; linarith [abs_nonneg τ]
      have hτ_exp : (1 + |τ|) ^ (3 / 2 : ℝ) * Real.exp (-(1 / 4) * τ ^ 2) ≤ Real.exp (9 / 2) := by
        have h := one_add_rpow_mul_exp_neg_sq_le (B := 3 / 2) (c := 1 / 4) (x := |τ|)
          (by norm_num) (by norm_num) (abs_nonneg τ)
        rw [sq_abs] at h
        refine h.trans ?_
        have hle1 : Real.exp (-(1 / 4 / 2) * τ ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg τ])
        have hval : (3 / 2 : ℝ) ^ 2 / (2 * (1 / 4)) = 9 / 2 := by norm_num
        rw [hval]
        simpa using mul_le_mul_of_nonneg_left hle1 (Real.exp_pos (9 / 2)).le
      have hcomb : (1 + |τ|) ^ (1 / 2 : ℝ) * (1 + |τ|) = (1 + |τ|) ^ (3 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add (by positivity), Real.rpow_one]
      calc _ ≤ (Ka * (1 + |τ|) ^ (1 / 2 : ℝ) * Real.exp (-(1 / 4) * τ ^ 2)) *
              (p : ℝ) ^ (1 / 2 : ℝ) * 2 * (24 * (1 + |τ|)) := by gcongr
        _ = Ka * 2 * 24 *
            (((1 + |τ|) ^ (1 / 2 : ℝ) * (1 + |τ|)) * Real.exp (-(1 / 4) * τ ^ 2)) *
            (p : ℝ) ^ (1 / 2 : ℝ) := by ring
        _ = Ka * 2 * 24 * ((1 + |τ|) ^ (3 / 2 : ℝ) * Real.exp (-(1 / 4) * τ ^ 2)) *
            (p : ℝ) ^ (1 / 2 : ℝ) := by rw [hcomb]
        _ ≤ _ := by gcongr
    have hr1 := hres_bd (1 - z) (2 - 2 * z) (by simp [z]; norm_num) (by simp [z])
      (by simp [z]; norm_num) (by simp [z, abs_mul])
    have hr2 := hres_bd z (2 * z) (by simp [z]) (by simp [z]) (by simp [z]) (by simp [z, abs_mul])
    have hη_int_bd :
        ‖(2 * Real.pi : ℂ)⁻¹ * ∫ u : ℝ, principalIntegrand p z ((η : ℂ) + (u : ℂ) * I)‖ ≤
          (2 * Real.pi)⁻¹ * (Ka * (4 * Cη ^ 2) * Real.exp (1 / 2) * I₈) *
            (p : ℝ) ^ η * (1 + |τ|) ^ (1 / 2 + η) := by
      rw [norm_mul, norm_inv, h2pi_norm]
      have hint := (norm_integral_le_integral_norm _).trans
        ((integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hI₈_int.const_mul _) (Filter.Eventually.of_forall fun u ↦
            norm_principalIntegrand_eta_le hη hη_le hKa hCη hKa_bd hCη_bd p τ u)).trans_eq
          (integral_const_mul _ _))
      exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq (by ring)
    have hsum_bd : ‖principalCoprimeSum p τ‖ ≤
        2 * (Ka * 2 * 24 * Real.exp (9 / 2)) * (p : ℝ) ^ (1 / 2 : ℝ) +
        (2 * Real.pi)⁻¹ * (Ka * (4 * Cη ^ 2) * Real.exp (1 / 2) * I₈) *
          (p : ℝ) ^ η * (1 + |τ|) ^ (1 / 2 + η) := by
      rw [hshift]
      set t₁ : ℂ := DirichletCharacter.afeKernel 0 z (1 - z) * (p : ℂ) ^ (1 - z) *
        (1 - (p : ℂ) ^ (-1 : ℂ)) * zetaCoprime p (2 - 2 * z)
      set t₂ : ℂ := DirichletCharacter.afeKernel 0 z z * (p : ℂ) ^ z *
        (1 - (p : ℂ) ^ (-1 : ℂ)) * zetaCoprime p (2 * z)
      have h1 := norm_add_le (t₁ + t₂) ((2 * Real.pi : ℂ)⁻¹ *
        ∫ u : ℝ, principalIntegrand p z ((η : ℂ) + (u : ℂ) * I))
      have h2 := norm_add_le t₁ t₂
      linarith
    have h1_le_pη : (1 : ℝ) ≤ (p : ℝ) ^ η :=
      Real.one_le_rpow (by exact_mod_cast hp.one_le : (1 : ℝ) ≤ (p : ℝ)) hη.le
    calc _ ≤ (4 * (p : ℝ) ^ (-(1 / 2 : ℝ))) * _ :=
          mul_le_mul hpref hsum_bd (norm_nonneg _) (by positivity)
      _ = C_res * ((p : ℝ) ^ (-(1 / 2 : ℝ)) * (p : ℝ) ^ (1 / 2 : ℝ)) +
          C_sh * ((p : ℝ) ^ (-(1 / 2 : ℝ)) * (p : ℝ) ^ η) * (1 + |τ|) ^ (1 / 2 + η) := by
          dsimp [C_res, C_sh]; ring
      _ = C_res * 1 + C_sh * (p : ℝ) ^ (-(1 / 2 : ℝ) + η) * (1 + |τ|) ^ (1 / 2 + η) := by
          rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]; norm_num
      _ ≤ C * (p : ℝ) ^ η + C * (p : ℝ) ^ (-(1 / 2 : ℝ) + η) * (1 + |τ|) ^ (1 / 2 + η) := by
          have hC1 : C_res ≤ C := (le_max_right C_sm C_res).trans (le_max_left _ _)
          have hC2 : C_sh ≤ C := le_max_right _ _
          gcongr

/-! ## 2. Critical-Line Bound for $D_2(\frac{1}{2} + i\tau; p, a)$ under `conjectureLHPrime` -/

private lemma norm_gamma_ratio_critical_line (τ : ℝ) (r : ℕ) :
    let z : ℂ := (1 / 2 : ℂ) + (τ : ℂ) * I
    ‖Complex.Gamma (((1 - z) + (r : ℂ)) / 2) / Complex.Gamma ((z + (r : ℂ)) / 2)‖ = 1 := by
  intro z
  have hne : Complex.Gamma ((z + (r : ℂ)) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [z]; linarith [Nat.cast_nonneg (α := ℝ) r])
  have hconj : ((1 - z) + (r : ℂ)) / 2 = starRingEnd ℂ ((z + (r : ℂ)) / 2) := by
    simp only [z, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      map_natCast, map_ofNat, map_one]; ring
  rw [hconj, Complex.Gamma_conj, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hne)]

/-- Critical-line upper bound for $D_2(\frac{1}{2} + i\tau; p, a)$ assuming
`conjectureLHPrime`: for every $0 < \eta \le 1/4$ there exists $C > 0$ such that for all primes
$p$, all $a \in \mathbb{Z}$ with $p \nmid a$, and all $\tau \in \mathbb{R}$,
$$|D_2(\tfrac{1}{2} + i\tau; p, a)| \le C\,p^{1/2 + \eta}(1 + |\tau|)^{\eta}
  + C\,p^{-1/2 + \eta}(1 + |\tau|)^{1/2 + \eta}.$$ -/
theorem exists_norm_D2_critical_line_onLH (hLH : conjectureLHPrime) {η : ℝ}
    (hη : 0 < η) (hη_le : η ≤ 1 / 4) :
    ∃ C > 0, ∀ (p : ℕ) [Fact p.Prime] (a : ℤ), ¬ (p : ℤ) ∣ a → ∀ τ : ℝ,
      ‖D2 p (a : ZMod p) ((1 / 2 : ℂ) + (τ : ℂ) * I)‖ ≤
        C * (p : ℝ) ^ (1 / 2 + η) * (1 + |τ|) ^ η +
          C * (p : ℝ) ^ (-(1 / 2 : ℝ) + η) * (1 + |τ|) ^ (1 / 2 + η) := by
  obtain ⟨Cz, hCz, hz_bd⟩ := lemma_nine_D2_convexity_critical_line hη
  obtain ⟨Clh, hClh, hlh_bd⟩ := (conjectureLHPrime_iff.mp hLH) η hη
  obtain ⟨Cp, hCp, hp_bd⟩ := exists_norm_principalCoprimeSum_le hη hη_le
  set C : ℝ := max (4 * Clh + Cp) (8 * Cz + Cp)
  refine ⟨C, by positivity, fun p _ a ha τ ↦ ?_⟩
  classical
  have hp : p.Prime := Fact.out
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hA_unit : IsUnit (a : ZMod p) :=
    IsUnit.mk0 (a : ZMod p) (mt (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha)
  set A : (ZMod p)ˣ := hA_unit.unit; set z : ℂ := (1 / 2 : ℂ) + (τ : ℂ) * I
  set F0 : ℂ := (Real.pi : ℂ) ^ (z - 1 / 2) * (Complex.Gamma ((1 - z) / 2) / Complex.Gamma (z / 2))
  set F1 : ℂ := I * (Real.pi : ℂ) ^ (z - 1 / 2) *
    (Complex.Gamma (((1 - z) + 1) / 2) / Complex.Gamma ((z + 1) / 2))
  set S0 : ℂ := twistedBilinearSum p (a : ZMod p) τ (DirichletCharacter.afeWeight 0 z) +
    twistedBilinearSum p (-(a : ZMod p)) τ (DirichletCharacter.afeWeight 0 z)
  set S1 : ℂ := twistedBilinearSum p (a : ZMod p) τ (DirichletCharacter.afeWeight 1 z) -
    twistedBilinearSum p (-(a : ZMod p)) τ (DirichletCharacter.afeWeight 1 z)
  have hΓ : ∀ χ ∈ primChars p, Complex.Gamma ((z + (charParity χ : ℂ)) / 2) ≠ 0 ∧
      Complex.Gamma (((1 - z) + (charParity χ : ℂ)) / 2) ≠ 0 := fun χ _ ↦
    ⟨Complex.Gamma_ne_zero_of_re_pos (by
        simp [z]; linarith [Nat.cast_nonneg (α := ℝ) (charParity χ)]),
     Complex.Gamma_ne_zero_of_re_pos (by
        simp [z]; linarith [Nat.cast_nonneg (α := ℝ) (charParity χ)])⟩
  have hdecomp := lemma_eleven_D2_prime_eq A
    (fun h ↦ by have hre := congrArg Complex.re h; simp [z] at hre) hΓ
  have hsplit :
      (∑ χ ∈ primChars p, starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar *
        Complex.I ^ (charParity χ) * (Real.pi : ℂ) ^ (z - 1 / 2) *
        (Complex.Gamma (((1 - z) + (charParity χ : ℂ)) / 2) /
          Complex.Gamma ((z + (charParity χ : ℂ)) / 2)) *
        χ.LFunction (1 - z) * χ⁻¹.LFunction z) =
        F0 * (∑ χ ∈ evenPrimChars p, starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar *
          (χ.LFunction (1 - z) * χ⁻¹.LFunction z)) +
        F1 * (∑ χ ∈ oddPrimChars p, starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar *
          (χ.LFunction (1 - z) * χ⁻¹.LFunction z)) := by
    rw [← evenPrimChars_union_oddPrimChars p,
      Finset.sum_union (disjoint_evenPrimChars_oddPrimChars p), Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun χ hχ ↦ ?_
      rw [charParity_even (mem_evenPrimChars.mp hχ).2]; dsimp [F0]; simp; ring
    · refine Finset.sum_congr rfl fun χ hχ ↦ ?_
      rw [charParity_odd (mem_oddPrimChars.mp hχ).2]; dsimp [F1]; simp; ring
  have hev := sum_evenPrimChars_gaussSum_mul_LFunction_mul hA_unit τ
  have hod := sum_oddPrimChars_gaussSum_mul_LFunction_mul hA_unit τ
  dsimp only [] at hev hod
  rw [hsplit, hA_unit.unit_spec] at hdecomp
  rw [hdecomp, hev, hod]
  have hp1_ne : ((p : ℂ) - 1) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith
  have hpi_norm : ‖(Real.pi : ℂ) ^ (z - 1 / 2)‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, show (z - 1 / 2).re = 0 by simp [z],
      Real.rpow_zero]
  have hfac0 : ‖F0‖ = 1 := by
    dsimp [F0]; rw [norm_mul, hpi_norm, one_mul]; simpa [z] using norm_gamma_ratio_critical_line τ 0
  have hfac1 : ‖F1‖ = 1 := by
    dsimp [F1]; rw [norm_mul, norm_mul, Complex.norm_I, hpi_norm, one_mul, one_mul]
    simpa [z] using norm_gamma_ratio_critical_line τ 1
  have hp_norm : ‖(p : ℂ) ^ (1 - z)‖ = (p : ℝ) ^ (1 / 2 : ℝ) := by
    rw [norm_natCast_cpow hp.ne_zero]; congr 1; simp [z]; norm_num
  have hp_sub_norm : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
    rw [show (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have htermA : ‖((1 - 2 * (p : ℂ) ^ (1 - z) + (p : ℂ) ^ (1 - 2 * z)) / ((p : ℂ) - 1)) *
      riemannZeta z ^ 2‖ ≤ 8 * Cz * (p : ℝ) ^ (-(1 / 2 : ℝ) + η) * (1 + |τ|) ^ (1 / 2 + η) := by
    rw [norm_mul, norm_div, hp_sub_norm]
    have hnum : ‖(1 : ℂ) - 2 * (p : ℂ) ^ (1 - z) + (p : ℂ) ^ (1 - 2 * z)‖ ≤
        4 * (p : ℝ) ^ (1 / 2 : ℝ) := by
      have hp12 : ‖(p : ℂ) ^ (1 - 2 * z)‖ = 1 := by
        rw [norm_natCast_cpow hp.ne_zero, show (1 - 2 * z).re = 0 by simp [z], Real.rpow_zero]
      have h1_le : (1 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      calc _ ≤ ‖(1 : ℂ) - 2 * (p : ℂ) ^ (1 - z)‖ + ‖(p : ℂ) ^ (1 - 2 * z)‖ := norm_add_le _ _
        _ ≤ (‖(1 : ℂ)‖ + ‖2 * (p : ℂ) ^ (1 - z)‖) + 1 := by rw [hp12]; gcongr; exact norm_sub_le _ _
        _ = 1 + 2 * (p : ℝ) ^ (1 / 2 : ℝ) + 1 := by
            rw [norm_one, norm_mul, Complex.norm_ofNat, hp_norm]
        _ ≤ 4 * (p : ℝ) ^ (1 / 2 : ℝ) := by linarith
    have hquot : ‖(1 : ℂ) - 2 * (p : ℂ) ^ (1 - z) + (p : ℂ) ^ (1 - 2 * z)‖ / ((p : ℝ) - 1) ≤
        8 * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [div_le_iff₀ (by linarith)]
      have hsq : (p : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) ^ (-(1 / 2 : ℝ)) * (p : ℝ) := by
        have h := (Real.rpow_add hp_pos (-(1 / 2 : ℝ)) 1).symm
        rw [Real.rpow_one] at h; rw [h]; norm_num
      nlinarith [Real.rpow_nonneg hp_pos.le (-(1 / 2 : ℝ))]
    have hzsq : ‖riemannZeta z ^ 2‖ ≤ Cz * (1 + |τ|) ^ (1 / 2 + η) := by
      simpa [D2_modOne, z] using hz_bd 1 1 isUnit_one τ
    have hp_mono : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ) + η) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc _ ≤ (8 * (p : ℝ) ^ (-(1 / 2 : ℝ))) * (Cz * (1 + |τ|) ^ (1 / 2 + η)) :=
          mul_le_mul hquot hzsq (norm_nonneg _) (by positivity)
      _ ≤ (8 * (p : ℝ) ^ (-(1 / 2 : ℝ) + η)) * (Cz * (1 + |τ|) ^ (1 / 2 + η)) := by gcongr
      _ = _ := by ring
  have hprinc_eq : (∑' mn : ℕ × ℕ,
      if mn.1 = 0 ∨ mn.2 = 0 ∨ ¬ Nat.Coprime (mn.1 * mn.2) p then (0 : ℂ)
      else ((mn.1 : ℂ) ^ z * (mn.2 : ℂ) ^ (1 - z))⁻¹ *
        DirichletCharacter.afeWeight 0 z (((mn.1 : ℝ) * (mn.2 : ℝ)) / (p : ℝ))) =
      principalCoprimeSum p τ := rfl
  have hsplit_mul : ((p : ℂ) ^ (1 - z) / ((p : ℂ) - 1)) *
      (F0 * (((p : ℂ) - 1) * S0 + 2 * principalCoprimeSum p τ) + F1 * (((p : ℂ) - 1) * S1)) =
      F0 * (p : ℂ) ^ (1 - z) * S0 + F1 * (p : ℂ) ^ (1 - z) * S1 +
        F0 * (2 * (p : ℂ) ^ (1 - z) / ((p : ℂ) - 1)) * principalCoprimeSum p τ := by
    field_simp [hp1_ne]; ring
  rw [hprinc_eq]
  change ‖((1 - 2 * (p : ℂ) ^ (1 - z) + (p : ℂ) ^ (1 - 2 * z)) / ((p : ℂ) - 1)) *
      riemannZeta z ^ 2 + _‖ ≤ _
  rw [hsplit_mul]
  have hB (F S : ℂ) (hF : ‖F‖ = 1) (hS : ‖S‖ ≤ 2 * Clh * (p : ℝ) ^ η * (1 + |τ|) ^ η) :
      ‖F * (p : ℂ) ^ (1 - z) * S‖ ≤ 2 * Clh * (p : ℝ) ^ (1 / 2 + η) * (1 + |τ|) ^ η := by
    rw [norm_mul, norm_mul, hF, one_mul, hp_norm]
    exact (mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq (by
      rw [show (p : ℝ) ^ (1 / 2 + η) = (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ η from
        Real.rpow_add hp_pos _ _]; ring)
  have hB0 := hB F0 S0 hfac0 ((norm_add_le _ _).trans (by
    linarith [hlh_bd p _ hA_unit τ 0 (by omega), hlh_bd p _ hA_unit.neg τ 0 (by omega)]))
  have hB1 := hB F1 S1 hfac1 ((norm_sub_le _ _).trans (by
    linarith [hlh_bd p _ hA_unit τ 1 le_rfl, hlh_bd p _ hA_unit.neg τ 1 le_rfl]))
  have hC : ‖F0 * (2 * (p : ℂ) ^ (1 - z) / ((p : ℂ) - 1)) * principalCoprimeSum p τ‖ ≤
      Cp * (p : ℝ) ^ (1 / 2 + η) * (1 + |τ|) ^ η +
        Cp * (p : ℝ) ^ (-(1 / 2 : ℝ) + η) * (1 + |τ|) ^ (1 / 2 + η) := by
    rw [norm_mul, norm_mul, hfac0, one_mul, norm_div, norm_mul, Complex.norm_ofNat, hp_norm,
      hp_sub_norm]
    have hp_up : (p : ℝ) ^ η ≤ (p : ℝ) ^ (1 / 2 + η) * (1 + |τ|) ^ η := by
      simpa using mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
        (Real.one_le_rpow (le_add_of_nonneg_right (abs_nonneg τ)) hη.le) zero_le_one (by positivity)
    calc _ ≤ Cp * (p : ℝ) ^ η + Cp * (p : ℝ) ^ (-(1 / 2 : ℝ) + η) * (1 + |τ|) ^ (1 / 2 + η) :=
          hp_bd p τ
      _ ≤ Cp * ((p : ℝ) ^ (1 / 2 + η) * (1 + |τ|) ^ η) +
            Cp * (p : ℝ) ^ (-(1 / 2 : ℝ) + η) * (1 + |τ|) ^ (1 / 2 + η) := by gcongr
      _ = _ := by ring
  have ht1 := norm_add_le
    (((1 - 2 * (p : ℂ) ^ (1 - z) + (p : ℂ) ^ (1 - 2 * z)) / ((p : ℂ) - 1)) * riemannZeta z ^ 2)
    (F0 * (p : ℂ) ^ (1 - z) * S0 + F1 * (p : ℂ) ^ (1 - z) * S1 +
      F0 * (2 * (p : ℂ) ^ (1 - z) / ((p : ℂ) - 1)) * principalCoprimeSum p τ)
  have ht2 := norm_add_le (F0 * (p : ℂ) ^ (1 - z) * S0 + F1 * (p : ℂ) ^ (1 - z) * S1)
    (F0 * (2 * (p : ℂ) ^ (1 - z) / ((p : ℂ) - 1)) * principalCoprimeSum p τ)
  have ht3 := norm_add_le (F0 * (p : ℂ) ^ (1 - z) * S0) (F1 * (p : ℂ) ^ (1 - z) * S1)
  have hC1 : 4 * Clh + Cp ≤ C := le_max_left _ _
  have hC2 : 8 * Cz + Cp ≤ C := le_max_right _ _
  have htri : ‖((1 - 2 * (p : ℂ) ^ (1 - z) + (p : ℂ) ^ (1 - 2 * z)) / ((p : ℂ) - 1)) *
        riemannZeta z ^ 2 + (F0 * (p : ℂ) ^ (1 - z) * S0 + F1 * (p : ℂ) ^ (1 - z) * S1 +
          F0 * (2 * (p : ℂ) ^ (1 - z) / ((p : ℂ) - 1)) * principalCoprimeSum p τ)‖ ≤
      (4 * Clh + Cp) * (p : ℝ) ^ (1 / 2 + η) * (1 + |τ|) ^ η +
        (8 * Cz + Cp) * (p : ℝ) ^ (-(1 / 2 : ℝ) + η) * (1 + |τ|) ^ (1 / 2 + η) := by linarith
  exact htri.trans (by gcongr)

end Papers.arxiv_2303_08093
