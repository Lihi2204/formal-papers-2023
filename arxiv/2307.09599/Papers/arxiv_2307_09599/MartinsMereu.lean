module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago M. P. de Abreu, Ricardo Miranda
   Martins, "Sharp estimates for the number of limit cycles in discontinuous generalized
   Li\'enard equations", arXiv:2307.09599, https://arxiv.org/abs/2307.09599. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09599.AveragedPoly
public import Papers.arxiv_2307_09599.RegularizedAveraging

import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Thickening
import Papers.arxiv_2307_09599.RegularizedLienard
import Papers.arxiv_2307_09599.RegularizedLimitCycleLift
import Papers.arxiv_2307_09599.TwoZoneFlow
import Papers.arxiv_2307_09599.TwoZoneUniqueness

/-!
# Martins–Mereu Regularized Limit-Cycle Theorem (`\eqref{miranda-syst2}`)

Completes Theorem 1 (`\label{martins-mereu}`, `main.tex:90-102`) for the Sotomayor–Teixeira
regularized generalized Liénard system (`\eqref{miranda-syst2}`) with linear $g(x) = k_1 x + k_2$:
1. Necessary condition `regularized_bifurcation_radius_root`: any positive bifurcation radius of
   `RegularizedBifurcatesFromCenterCircle` must satisfy $F_{0,w}(r_0) = 0$.
2. Small-$w$ regularized upper bound and exact $\lfloor n/2 \rfloor + 1$ sharp realization
   (`martins_mereu_regularized_upper_bound`,
   `martins_mereu_regularized_first_order_disjoint_upper_bound`,
   `martins_mereu_regularized_sharp_limit_cycles`).
3. Genuine-carrier counterexample at fixed $w = 1$ with $\deg f = 2$ and three disjoint bifurcating
   regularized limit-cycle families (`erratum_martins_mereu_fixed_w_counterexample`).

## Main declarations

* `Papers.«arxiv-2307.09599».regularized_bifurcation_radius_root`
* `Papers.«arxiv-2307.09599».martins_mereu_regularized_upper_bound`
* `Papers.«arxiv-2307.09599».martins_mereu_regularized_first_order_disjoint_upper_bound`
* `Papers.«arxiv-2307.09599».martins_mereu_regularized_sharp_limit_cycles`
* `Papers.«arxiv-2307.09599».erratum_martins_mereu_fixed_w_counterexample`

## Source correspondence

* `main.tex` (`arXiv:2307.09599`), `\eqref{miranda-syst2}` and
  Theorem 1 `\label{martins-mereu}` (`main.tex:90-102`).

-/

public section

noncomputable section

open Filter MeasureTheory Metric Polynomial Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2307_09599

/-! ### 1. Necessary Condition on Bifurcation Radii and Martins–Mereu Theorem -/

/-- Any positive radius $r_0 > 0$ from which a family of regularized limit cycles
`RegularizedBifurcatesFromCenterCircle f g w r₀ Γ` bifurcates must be a zero of
`regularizedAveragedFunc f g w`. -/
theorem regularized_bifurcation_radius_root {f g : ℝ[X]} {w r₀ : ℝ}
    {Γ : ℝ → Set (ℝ × ℝ)} (hw : 0 < w) (hr₀ : 0 < r₀)
    (hbif : RegularizedBifurcatesFromCenterCircle f g w r₀ Γ) :
    regularizedAveragedFunc f g w r₀ = 0 := by
  by_contra hne
  let η : ℝ := |regularizedAveragedFunc f g w r₀|
  have hη : 0 < η := abs_pos.mpr hne
  let rmin : ℝ := r₀ / 2; let rmax : ℝ := 3 * r₀ / 2
  obtain ⟨ε₁, hε₁, MA, hMA, MdA, hMdA, L, hL, _, _, hε₁_le, hMA_bd, hMdA_lip, hcart_bd, hang_bd,
    hlip_rhs, _⟩ := exists_reg_annulus_bounds f g hw (rmax := rmax) (half_pos hr₀)
      (by dsimp [rmin, rmax]; linarith)
  let MR : ℝ := MA ^ 2 / (rmin / 2)
  let δ : ℝ := min (r₀ / 4) (η / (4 * (MdA + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_rmin : δ ≤ r₀ / 4 := min_le_left _ _
  obtain ⟨ε₀, hε₀, hΓ_spec⟩ := hbif δ hδ
  let ε : ℝ := min (ε₁ / 2) (min (ε₀ / 2) (η / (4 * (MR + 1))))
  have hε_pos : 0 < ε := lt_min (half_pos hε₁) (lt_min (half_pos hε₀) (by positivity))
  have hε_1 : |ε| < ε₁ := by
    rw [abs_of_pos hε_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hε₁)
  have hε_0 : |ε| < ε₀ := by
    rw [abs_of_pos hε_pos]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε₀)
  obtain ⟨hΓ_lc, hΓ_close⟩ := hΓ_spec ε (abs_pos.mpr hε_pos.ne') hε_0
  have hΓ_sub : Γ ε ⊆ {p : ℝ × ℝ | rmin ^ 2 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < rmax ^ 2} :=
    fun p hp ↦ by
      have hc := abs_lt.mp (hΓ_close p hp)
      have hp_lo : rmin < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by dsimp [rmin]; linarith
      have hp_hi : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) < rmax := by dsimp [rmax]; linarith
      have hsq : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
        Real.sq_sqrt (by positivity)
      change rmin ^ 2 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < rmax ^ 2; rw [← hsq]
      exact ⟨sq_lt_sq.mpr (by
          rw [abs_of_pos (half_pos hr₀), abs_of_pos ((half_pos hr₀).trans hp_lo)]; exact hp_lo),
        sq_lt_sq.mpr (by rw [abs_of_pos ((half_pos hr₀).trans hp_lo),
          abs_of_pos ((half_pos hr₀).trans (hp_lo.trans hp_hi))]; exact hp_hi)⟩
  obtain ⟨ρ, hρ_sol, hρ_mem, hρ_range⟩ := regPeriodicOrbit_in_annulus_eq_radial_range hw
    (half_pos hr₀) (by dsimp [rmin, rmax]; linarith) hε₁ hε₁_le hMA hL hε_1 hMA_bd hcart_bd
    (fun ε' r θ hε' hr ↦ (hang_bd ε' r θ hε' hr).1) hlip_rhs hΓ_lc.1 hΓ_sub
  have hρ_close : ∀ θ : ℝ, |ρ θ - r₀| ≤ δ := fun θ ↦ by
    have hp_mem : polarToCart (ρ θ) θ ∈ Γ ε := hρ_range ▸ ⟨θ, rfl⟩
    have hc := hΓ_close _ hp_mem
    have hnorm : Real.sqrt ((polarToCart (ρ θ) θ).1 ^ 2 + (polarToCart (ρ θ) θ).2 ^ 2) = ρ θ := by
      simp only [polarToCart_apply]
      rw [show (ρ θ * Real.cos θ) ^ 2 + (ρ θ * Real.sin θ) ^ 2 =
        (ρ θ) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) by ring, Real.cos_sq_add_sin_sq, mul_one,
        Real.sqrt_sq ((half_pos hr₀).trans (hρ_mem θ).1).le]
    rw [hnorm] at hc; exact hc.le
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by positivity
  have hr₀_box : r₀ ∈ Set.Icc rmin rmax := by dsimp [rmin, rmax]; exact ⟨by linarith, by linarith⟩
  have hρ_box : ∀ θ : ℝ, ρ θ ∈ Set.Icc rmin rmax := fun θ ↦ Set.Ioo_subset_Icc_self (hρ_mem θ)
  have hG_cont : Continuous (fun θ ↦ regularizedThetaReparamRHS f g w ε (ρ θ) θ) :=
    (reg_continuousOn_thetaReparamRHS hw (half_pos hr₀)
      fun r hr θ ↦ by linarith [(hang_bd ε r θ hε_1 hr).1]).comp_continuous
      (hρ_sol.1.prodMk continuous_id) fun θ ↦ ⟨hρ_box θ, Set.mem_univ _⟩
  have hF_c : Continuous (fun θ ↦ regularizedAvgIntegrand f g w (ρ θ) θ) := by
    simp_rw [regularizedAvgIntegrand_apply]
    exact Real.continuous_sin.mul
      ((reg_continuous_perturbation f g hw).comp (hρ_sol.1.prodMk continuous_id))
  have hFr₀_c : Continuous (fun θ ↦ regularizedAvgIntegrand f g w r₀ θ) := by
    simp_rw [regularizedAvgIntegrand_apply]
    exact Real.continuous_sin.mul
      ((reg_continuous_perturbation f g hw).comp (continuous_const.prodMk continuous_id))
  have hR_c : Continuous (fun θ ↦ regularizedRemainder f g w ε (ρ θ) θ) := by
    have hpc := (reg_continuous_perturbation f g hw).comp (hρ_sol.1.prodMk continuous_id)
    simp_rw [regularizedRemainder_apply]
    exact (((Real.continuous_sin.mul Real.continuous_cos).mul (hpc.pow 2)).neg).div
      (hρ_sol.1.add ((continuous_const.mul Real.continuous_cos).mul hpc))
      fun θ ↦ (hang_bd ε (ρ θ) θ hε_1 (hρ_box θ)).2.2.2.2
  have hftc : ∫ θ in (0 : ℝ)..T, regularizedThetaReparamRHS f g w ε (ρ θ) θ = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hρ_sol.1.continuousOn
      (fun θ _ ↦ hρ_sol.2.1 θ) (hG_cont.intervalIntegrable 0 T)
    have hp := hρ_sol.2.2 0; rw [zero_add] at hp; rw [h, hp, sub_self]
  have hcongr : (∫ θ in (0 : ℝ)..T, regularizedThetaReparamRHS f g w ε (ρ θ) θ) =
      ε * (∫ θ in (0 : ℝ)..T, regularizedAvgIntegrand f g w (ρ θ) θ) +
        ε ^ 2 * (∫ θ in (0 : ℝ)..T, regularizedRemainder f g w ε (ρ θ) θ) := by
    have hc : (∫ θ in (0 : ℝ)..T, regularizedThetaReparamRHS f g w ε (ρ θ) θ) =
        ∫ θ in (0 : ℝ)..T, (ε * regularizedAvgIntegrand f g w (ρ θ) θ +
          ε ^ 2 * regularizedRemainder f g w ε (ρ θ) θ) :=
      intervalIntegral.integral_congr fun θ _ ↦
        regularizedThetaReparamRHS_eq_firstOrder_add_remainder
          ((half_pos hr₀).trans (hρ_mem θ).1).ne' (hang_bd ε (ρ θ) θ hε_1 (hρ_box θ)).2.2.2.2
    rw [hc, intervalIntegral.integral_add ((hF_c.intervalIntegrable 0 T).const_mul ε)
      ((hR_c.intervalIntegrable 0 T).const_mul (ε ^ 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have havg_sum : (1 / T) * (∫ θ in (0 : ℝ)..T, regularizedAvgIntegrand f g w (ρ θ) θ) +
      ε * ((1 / T) * (∫ θ in (0 : ℝ)..T, regularizedRemainder f g w ε (ρ θ) θ)) = 0 := by
    have hmul : ε * T ≠ 0 := mul_ne_zero hε_pos.ne' hT.ne'
    have hz : ε * (∫ θ in (0 : ℝ)..T, regularizedAvgIntegrand f g w (ρ θ) θ) +
        ε ^ 2 * (∫ θ in (0 : ℝ)..T, regularizedRemainder f g w ε (ρ θ) θ) = 0 :=
      hcongr.symm.trans hftc
    calc _ = (1 / (ε * T)) * (ε * (∫ θ in (0 : ℝ)..T, regularizedAvgIntegrand f g w (ρ θ) θ) +
            ε ^ 2 * (∫ θ in (0 : ℝ)..T, regularizedRemainder f g w ε (ρ θ) θ)) := by
          field_simp [hε_pos.ne', hT.ne']
      _ = 0 := by rw [hz, mul_zero]
  have hF_diff : |(1 / T) * (∫ θ in (0 : ℝ)..T, regularizedAvgIntegrand f g w (ρ θ) θ) -
      regularizedAveragedFunc f g w r₀| ≤ MdA * δ := by
    rw [regularizedAveragedFunc_def, ← mul_sub,
      ← intervalIntegral.integral_sub (hF_c.intervalIntegrable 0 T) (hFr₀_c.intervalIntegrable 0 T),
      abs_mul, abs_of_nonneg (one_div_nonneg.mpr hT.le), ← Real.norm_eq_abs]
    have hnb := intervalIntegral.norm_integral_le_of_norm_le_const (C := MdA * δ) (a := 0) (b := T)
      (f := fun θ ↦ regularizedAvgIntegrand f g w (ρ θ) θ - regularizedAvgIntegrand f g w r₀ θ)
      fun θ _ ↦ by
        rw [Real.norm_eq_abs, regularizedAvgIntegrand_apply, regularizedAvgIntegrand_apply,
          ← mul_sub, abs_mul]
        calc |Real.sin θ| * |regularizedPerturbation f g w (ρ θ) θ -
              regularizedPerturbation f g w r₀ θ|
            ≤ 1 * (MdA * |ρ θ - r₀|) := mul_le_mul (Real.abs_sin_le_one θ)
              (hMdA_lip θ (ρ θ) (hρ_box θ) r₀ hr₀_box) (abs_nonneg _) zero_le_one
          _ ≤ MdA * δ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left (hρ_close θ) hMdA
    rw [sub_zero, abs_of_nonneg hT.le] at hnb
    calc (1 / T) * ‖∫ θ in (0 : ℝ)..T, _‖ ≤ (1 / T) * (MdA * δ * T) :=
          mul_le_mul_of_nonneg_left hnb (one_div_nonneg.mpr hT.le)
      _ = MdA * δ := by field_simp [hT.ne']
  have hR_bd : |ε * ((1 / T) * (∫ θ in (0 : ℝ)..T, regularizedRemainder f g w ε (ρ θ) θ))| ≤
      ε * MR := by
    rw [abs_mul, abs_of_pos hε_pos, abs_mul, abs_of_nonneg (one_div_nonneg.mpr hT.le),
      ← Real.norm_eq_abs]
    have hnb := intervalIntegral.norm_integral_le_of_norm_le_const (C := MR) (a := 0) (b := T)
      (f := fun θ ↦ regularizedRemainder f g w ε (ρ θ) θ) fun θ _ ↦ by
        rw [Real.norm_eq_abs]
        exact regularizedRemainder_bound (half_pos hr₀) hMA_bd
          (fun r' hr' θ' ↦ (hang_bd ε r' θ' hε_1 hr').2.2.2.1) (hρ_box θ)
    rw [sub_zero, abs_of_nonneg hT.le] at hnb
    calc ε * ((1 / T) * ‖∫ θ in (0 : ℝ)..T, _‖) ≤ ε * ((1 / T) * (MR * T)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnb (one_div_nonneg.mpr hT.le))
            hε_pos.le
      _ = ε * MR := by field_simp [hT.ne']
  have hMdA_lt : MdA * δ < η / 4 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (MdA + 1))).mp
      (min_le_right (r₀ / 4) (η / (4 * (MdA + 1))))
    nlinarith only [h1, hMdA, hδ.le, hη]
  have hMR_lt : ε * MR < η / 4 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (MR + 1))).mp
      ((min_le_right (ε₁ / 2) _).trans (min_le_right (ε₀ / 2) (η / (4 * (MR + 1)))))
    have hMR_nn : 0 ≤ MR := by positivity
    nlinarith only [h1, hMR_nn, hε_pos.le, hη]
  have htri : η ≤ |(1 / T) * (∫ θ in (0 : ℝ)..T, regularizedAvgIntegrand f g w (ρ θ) θ) -
      regularizedAveragedFunc f g w r₀| +
      |(1 / T) * (∫ θ in (0 : ℝ)..T, regularizedAvgIntegrand f g w (ρ θ) θ)| := by
    simpa [η, abs_sub_comm] using abs_sub_le (regularizedAveragedFunc f g w r₀)
      ((1 / T) * (∫ θ in (0 : ℝ)..T, regularizedAvgIntegrand f g w (ρ θ) θ)) 0
  have hmid : (1 / T) * (∫ θ in (0 : ℝ)..T, regularizedAvgIntegrand f g w (ρ θ) θ) =
      -(ε * ((1 / T) * (∫ θ in (0 : ℝ)..T, regularizedRemainder f g w ε (ρ θ) θ))) := by
    linarith [havg_sum]
  rw [hmid, abs_neg] at htri
  rw [hmid] at hF_diff
  linarith [htri, hF_diff, hR_bd, hMdA_lt, hMR_lt]

private lemma reg_eval_finset_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (r : ℝ) :
    (∑ i ∈ s, p i).eval r = ∑ i ∈ s, (p i).eval r := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => simp [Finset.sum_cons, ih]

private lemma reg_finset_sum_coeff {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, p i).coeff k = ∑ i ∈ s, (p i).coeff k := by
  simp

private lemma odd_polys_of_averagedPoly_eq_zero {f g : ℝ[X]} (hg : g.natDegree ≤ 1)
    (hp : averagedPoly f g = 0) :
    ∀ x : ℝ, f.eval (-x) = -f.eval x ∧ g.eval (-x) = -g.eval x := by
  have hb0 : g.coeff 0 = 0 := by
    have hodd_cont : Continuous (oddPolarIntegral f) := by
      rw [show oddPolarIntegral f = fun r ↦ ∑ i ∈ Finset.range (f.natDegree / 2 + 1),
          Real.pi * f.coeff (2 * i) * evenCosSinSqCoeff i * r ^ (2 * i + 1) from
        funext (oddPolarIntegral_eq_sum f)]
      fun_prop
    have hodd0 : oddPolarIntegral f 0 = 0 := by
      rw [oddPolarIntegral_eq_sum]; exact Finset.sum_eq_zero fun i _ ↦ by simp [pow_succ]
    have hc : ∀ r ∈ Set.Ioi (0 : ℝ), oddPolarIntegral f r = -(4 * g.coeff 0) := fun r hr ↦ by
      have h0 : averagedFunc f g r = 0 := by
        rw [averagedFunc_eq_eval_averagedPoly hr, hp, Polynomial.eval_zero]
      rw [averagedFunc_eq_odd_add_even hr, evenPolarIntegral_eq_sum] at h0
      simp only [show g.natDegree / 2 + 1 = 1 by omega, Finset.sum_range_one, mul_zero,
        pow_zero, mul_one, Nat.cast_zero, zero_add, div_one] at h0
      linarith [(mul_eq_zero.mp h0).resolve_left (one_div_ne_zero (by positivity))]
    have ht : Tendsto (oddPolarIntegral f) (𝓝[>] 0) (𝓝 (-(4 * g.coeff 0))) :=
      tendsto_const_nhds.congr'
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun r hr ↦ (hc r hr).symm)
    linarith [tendsto_nhds_unique ht
      ((hodd_cont.continuousWithinAt (s := Set.Ioi 0)).tendsto.trans (by rw [hodd0]))]
  let P_odd : ℝ[X] := ∑ i ∈ Finset.range (f.natDegree / 2 + 1),
    Polynomial.monomial (2 * i + 1) (Real.pi * f.coeff (2 * i) * evenCosSinSqCoeff i)
  have hP_pos : ∀ r : ℝ, 0 < r → P_odd.eval r = 0 := fun r hr ↦ by
    have h0 : averagedFunc f g r = 0 := by
      rw [averagedFunc_eq_eval_averagedPoly hr, hp, Polynomial.eval_zero]
    rw [averagedFunc_eq_odd_add_even hr, oddPolarIntegral_eq_sum, evenPolarIntegral_eq_sum] at h0
    simp only [show g.natDegree / 2 + 1 = 1 by omega, Finset.sum_range_one, mul_zero, pow_zero,
      mul_one, Nat.cast_zero, zero_add, div_one, hb0, add_zero] at h0
    have hsum := (mul_eq_zero.mp h0).resolve_left (one_div_ne_zero (by positivity))
    simpa [P_odd, reg_eval_finset_sum, Polynomial.eval_monomial] using hsum
  have hP_zero : P_odd = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot P_odd
      ((Set.Ioi_infinite (0 : ℝ)).mono fun r hr ↦ hP_pos r hr)
  have hf_even : ∀ i : ℕ, f.coeff (2 * i) = 0 := fun i ↦ by
    rcases le_or_gt (f.natDegree / 2 + 1) i with hi | hi
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · have hc := congrArg (fun p : ℝ[X] ↦ p.coeff (2 * i + 1)) hP_zero
      rw [Polynomial.coeff_zero, reg_finset_sum_coeff] at hc
      simp only [Polynomial.coeff_monomial, Finsupp.single_apply] at hc
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)
        (fun k _ hki ↦ by split_ifs <;> [omega; rfl])] at hc
      simp only [↓reduceIte] at hc
      exact (mul_eq_zero.mp
        ((mul_eq_zero.mp hc).resolve_right (evenCosSinSqCoeff_pos i).ne')).resolve_left
        Real.pi_ne_zero
  intro x
  refine ⟨?_, ?_⟩
  · rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul m, hf_even m]; ring
    · have ho : Odd (2 * m + 1) := ⟨m, rfl⟩
      rw [ho.neg_pow]; ring
  · have hg_eq := Polynomial.eq_X_add_C_of_natDegree_le_one hg
    rw [hg_eq, hb0]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      add_zero]
    ring

private lemma reg_perturbation_pi_sub {f g : ℝ[X]}
    (hf_odd : ∀ x, f.eval (-x) = -f.eval x) (hg_odd : ∀ x, g.eval (-x) = -g.eval x)
    (w r θ : ℝ) :
    regularizedPerturbation f g w r (Real.pi - θ) = -regularizedPerturbation f g w r θ := by
  simp only [regularizedPerturbation_apply, Real.cos_pi_sub, Real.sin_pi_sub]
  rw [show r * -Real.cos θ = -(r * Real.cos θ) by ring, hf_odd, hg_odd]
  ring

private lemma reg_thetaReparamRHS_pi_sub {f g : ℝ[X]}
    (hf_odd : ∀ x, f.eval (-x) = -f.eval x) (hg_odd : ∀ x, g.eval (-x) = -g.eval x)
    (w ε r θ : ℝ) :
    regularizedThetaReparamRHS f g w ε r (Real.pi - θ) =
      -regularizedThetaReparamRHS f g w ε r θ := by
  rw [regularizedThetaReparamRHS_apply, regularizedThetaReparamRHS_apply,
    regularizedRadialRHS_apply, regularizedRadialRHS_apply,
    regularizedAngularRHS_apply, regularizedAngularRHS_apply,
    reg_perturbation_pi_sub hf_odd hg_odd, Real.sin_pi_sub, Real.cos_pi_sub]
  rw [show -ε * Real.sin θ * -regularizedPerturbation f g w r θ =
      -(-ε * Real.sin θ * regularizedPerturbation f g w r θ) by ring,
    show -1 - ε / r * -Real.cos θ * -regularizedPerturbation f g w r θ =
      -1 - ε / r * Real.cos θ * regularizedPerturbation f g w r θ by ring, neg_div]

private lemma reg_thetaReparamRHS_add_two_pi (f g : ℝ[X]) (w ε r θ : ℝ) :
    regularizedThetaReparamRHS f g w ε r (θ + 2 * Real.pi) =
      regularizedThetaReparamRHS f g w ε r θ := by
  simp only [regularizedThetaReparamRHS_apply, regularizedRadialRHS_apply,
    regularizedAngularRHS_apply, regularizedPerturbation_apply,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma reg_thetaReparamRHS_add_int_two_pi (f g : ℝ[X]) (w ε r : ℝ) (q : ℤ) (θ : ℝ) :
    regularizedThetaReparamRHS f g w ε r (θ + (q : ℝ) * (2 * Real.pi)) =
      regularizedThetaReparamRHS f g w ε r θ :=
  (show Function.Periodic (fun s ↦ regularizedThetaReparamRHS f g w ε r s) (2 * Real.pi) from
    reg_thetaReparamRHS_add_two_pi f g w ε r).int_mul q θ

private lemma smooth_twoZonePeriodic_of_continuous_rhs {f g : ℝ[X]} {w ε rmin rmax : ℝ}
    (hw : 0 < w) (hrmin : 0 < rmin)
    (hang : ∀ r ∈ Set.Icc rmin rmax, ∀ θ : ℝ, regularizedAngularRHS f g w ε r θ ≠ 0)
    {ρ_shift : ℝ → ℝ}
    (hρs_sol : IsTwoZonePeriodicSol
      (fun ε' θ r ↦ regularizedThetaReparamRHS f g w ε' r (θ + Real.pi / 2))
      (fun ε' θ r ↦ regularizedThetaReparamRHS f g w ε' r (θ + Real.pi / 2))
      Real.pi (2 * Real.pi) ε ρ_shift)
    (hρs_mem : ∀ θ : ℝ, ρ_shift θ ∈ Set.Icc rmin rmax) :
    ∀ θ₀ : ℝ, HasDerivAt ρ_shift
      (regularizedThetaReparamRHS f g w ε (ρ_shift θ₀) (θ₀ + Real.pi / 2)) θ₀ := by
  let τ : ℝ := Real.pi; let T : ℝ := 2 * Real.pi
  let Gsh : ℝ → ℝ → ℝ → ℝ := fun ε' θ r ↦ regularizedThetaReparamRHS f g w ε' r (θ + Real.pi / 2)
  have hGsh_cont_s : Continuous (fun θ ↦ Gsh ε θ (ρ_shift θ)) :=
    (reg_continuousOn_thetaReparamRHS hw hrmin hang).comp_continuous
      (hρs_sol.1.prodMk (continuous_id.add continuous_const)) fun θ ↦ ⟨hρs_mem θ, Set.mem_univ _⟩
  have hρs_per : Function.Periodic ρ_shift T := hρs_sol.2.2.2
  have hGsh_per : ∀ (q : ℤ) (θ : ℝ), Gsh ε (θ + (q : ℝ) * T) (ρ_shift (θ + (q : ℝ) * T)) =
      Gsh ε θ (ρ_shift θ) := fun q θ ↦ by
    dsimp [Gsh]
    rw [hρs_per.int_mul q θ, show θ + (q : ℝ) * T + Real.pi / 2 =
      (θ + Real.pi / 2) + (q : ℝ) * (2 * Real.pi) by dsimp [T]; ring,
      reg_thetaReparamRHS_add_int_two_pi]
  have hρs_d_off : ∀ θ : ℝ, (∀ m : ℤ, θ ≠ (m : ℝ) * Real.pi) →
      HasDerivAt ρ_shift (Gsh ε θ (ρ_shift θ)) θ := fun θ hne ↦ by
    let m : ℤ := ⌊θ / Real.pi⌋
    have hm_lt : (m : ℝ) * Real.pi < θ :=
      lt_of_le_of_ne ((le_div_iff₀ Real.pi_pos).mp (Int.floor_le _)) (hne m).symm
    have hlt_m1 : θ < ((m : ℝ) + 1) * Real.pi :=
      (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one _)
    rcases Int.even_or_odd m with ⟨q, hqm⟩ | ⟨q, hqm⟩
    · have h_in : θ - (q : ℝ) * T ∈ Set.Ioo 0 τ := by
        have hm_cast : (m : ℝ) = (q : ℝ) + (q : ℝ) := by exact_mod_cast hqm
        rw [hm_cast] at hm_lt hlt_m1
        dsimp [τ, T]; constructor <;> linarith
      have hd := (hρs_sol.2.1 _ h_in).comp θ ((hasDerivAt_id' θ).sub_const ((q : ℝ) * T))
      have hfn : (ρ_shift ∘ fun x ↦ x - (q : ℝ) * T) = ρ_shift :=
        funext fun x ↦ hρs_per.sub_int_mul_eq (x := x) q
      rw [hfn, hρs_per.sub_int_mul_eq (x := θ) q] at hd
      refine hd.congr_deriv ?_
      have hgp := hGsh_per (-q) θ
      have hs1 : θ + ((-q : ℤ) : ℝ) * T = θ - (q : ℝ) * T := by push_cast; ring
      rw [hs1, hρs_per.sub_int_mul_eq (x := θ) q] at hgp
      rw [mul_one]; exact hgp
    · have h_in : θ - (q : ℝ) * T ∈ Set.Ioo τ T := by
        have hm_cast : (m : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hqm
        rw [hm_cast] at hm_lt hlt_m1
        dsimp [τ, T]; constructor <;> linarith
      have hd := (hρs_sol.2.2.1 _ h_in).comp θ ((hasDerivAt_id' θ).sub_const ((q : ℝ) * T))
      have hfn : (ρ_shift ∘ fun x ↦ x - (q : ℝ) * T) = ρ_shift :=
        funext fun x ↦ hρs_per.sub_int_mul_eq (x := x) q
      rw [hfn, hρs_per.sub_int_mul_eq (x := θ) q] at hd
      refine hd.congr_deriv ?_
      have hgp := hGsh_per (-q) θ
      have hs1 : θ + ((-q : ℤ) : ℝ) * T = θ - (q : ℝ) * T := by push_cast; ring
      rw [hs1, hρs_per.sub_int_mul_eq (x := θ) q] at hgp
      rw [mul_one]; exact hgp
  intro θ₀
  by_cases hm : ∃ m : ℤ, θ₀ = (m : ℝ) * Real.pi
  · obtain ⟨m, rfl⟩ := hm
    have hpi3 : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    have hnot_mult : ∀ s : ℝ, (m : ℝ) * Real.pi - 1 < s → s < (m : ℝ) * Real.pi + 1 →
        s ≠ (m : ℝ) * Real.pi → ∀ k : ℤ, s ≠ (k : ℝ) * Real.pi :=
      fun s hs1 hs2 hsm k hk ↦ by
        rcases lt_trichotomy k m with hlt | rfl | hgt
        · have hk1 : (k : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          have hkm : (k : ℝ) * Real.pi ≤ ((m : ℝ) - 1) * Real.pi :=
            mul_le_mul_of_nonneg_right hk1 Real.pi_pos.le
          linarith
        · exact hsm hk
        · have hk1 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
          have hmk : ((m : ℝ) + 1) * Real.pi ≤ (k : ℝ) * Real.pi :=
            mul_le_mul_of_nonneg_right hk1 Real.pi_pos.le
          linarith
    have hoff_lo : ∀ s ∈ Set.Ioo ((m : ℝ) * Real.pi - 1) ((m : ℝ) * Real.pi),
        HasDerivAt ρ_shift (Gsh ε s (ρ_shift s)) s := fun s hs ↦
      hρs_d_off s (hnot_mult s hs.1 (hs.2.trans (by linarith)) hs.2.ne)
    have hoff_hi : ∀ s ∈ Set.Ioo ((m : ℝ) * Real.pi) ((m : ℝ) * Real.pi + 1),
        HasDerivAt ρ_shift (Gsh ε s (ρ_shift s)) s := fun s hs ↦
      hρs_d_off s (hnot_mult s (by linarith [hs.1]) hs.2 hs.1.ne')
    have hint_base : ∀ θ ∈ Set.Icc ((m : ℝ) * Real.pi - 1) ((m : ℝ) * Real.pi),
        ρ_shift θ - ρ_shift ((m : ℝ) * Real.pi - 1) =
          ∫ s in ((m : ℝ) * Real.pi - 1)..θ, Gsh ε s (ρ_shift s) := fun θ hθ ↦
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.1 hρs_sol.1.continuousOn
        (fun s hs ↦ hoff_lo s ⟨hs.1, hs.2.trans_le hθ.2⟩)
        (hGsh_cont_s.intervalIntegrable _ _)).symm
    have hev : (fun θ ↦ ρ_shift ((m : ℝ) * Real.pi - 1) +
          ∫ s in ((m : ℝ) * Real.pi - 1)..θ, Gsh ε s (ρ_shift s)) =ᶠ[𝓝 ((m : ℝ) * Real.pi)]
        ρ_shift := by
      filter_upwards [Ioo_mem_nhds (by linarith : (m : ℝ) * Real.pi - 1 < (m : ℝ) * Real.pi)
        (by linarith : (m : ℝ) * Real.pi < (m : ℝ) * Real.pi + 1)] with θ hθ
      rcases le_or_gt θ ((m : ℝ) * Real.pi) with hle | hgt
      · linarith [hint_base θ ⟨hθ.1.le, hle⟩]
      · have h1 := hint_base ((m : ℝ) * Real.pi) ⟨by linarith, le_rfl⟩
        have h2 : ρ_shift θ - ρ_shift ((m : ℝ) * Real.pi) =
            ∫ s in ((m : ℝ) * Real.pi)..θ, Gsh ε s (ρ_shift s) :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hgt.le hρs_sol.1.continuousOn
            (fun s hs ↦ hoff_hi s ⟨hs.1, hs.2.trans hθ.2⟩)
            (hGsh_cont_s.intervalIntegrable _ _)).symm
        have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hGsh_cont_s.intervalIntegrable ((m : ℝ) * Real.pi - 1) ((m : ℝ) * Real.pi))
          (hGsh_cont_s.intervalIntegrable ((m : ℝ) * Real.pi) θ)
        linarith
    have hI : HasDerivAt (fun θ ↦ ρ_shift ((m : ℝ) * Real.pi - 1) +
          ∫ s in ((m : ℝ) * Real.pi - 1)..θ, Gsh ε s (ρ_shift s))
        (Gsh ε ((m : ℝ) * Real.pi) (ρ_shift ((m : ℝ) * Real.pi))) ((m : ℝ) * Real.pi) :=
      (intervalIntegral.integral_hasDerivAt_right (hGsh_cont_s.intervalIntegrable _ _)
        (hGsh_cont_s.stronglyMeasurableAtFilter volume _) hGsh_cont_s.continuousAt).const_add _
    exact hI.congr_of_eventuallyEq hev.symm
  · push Not at hm; exact hρs_d_off θ₀ hm

private lemma not_regularizedBifurcates_of_averagedPoly_eq_zero {f g : ℝ[X]}
    (hg : g.natDegree ≤ 1) (hp : averagedPoly f g = 0) {w r₀ : ℝ} (hw : 0 < w)
    (hr₀ : 0 < r₀) {Γ : ℝ → Set (ℝ × ℝ)}
    (hbif : RegularizedBifurcatesFromCenterCircle f g w r₀ Γ) : False := by
  have hodd := odd_polys_of_averagedPoly_eq_zero hg hp
  have hf_odd : ∀ x, f.eval (-x) = -f.eval x := fun x ↦ (hodd x).1
  have hg_odd : ∀ x, g.eval (-x) = -g.eval x := fun x ↦ (hodd x).2
  let δmax : ℝ := r₀ / 4
  have hδmax : 0 < δmax := by positivity
  let rmin : ℝ := r₀ - δmax; let rmax : ℝ := r₀ + δmax
  have hrmin : 0 < rmin := by dsimp [rmin, δmax]; linarith
  have hrmax : rmin < rmax := by dsimp [rmin, rmax, δmax]; linarith
  obtain ⟨ε₁, hε₁, MA, hMA, MdA, hMdA, L, hL, KR, hKR, hε₁_le, hMA_bd, hMdA_lip, hcart_bd,
    hang_bd, hlip_rhs, hR_lip⟩ := exists_reg_annulus_bounds f g hw hrmin hrmax
  let τ : ℝ := Real.pi; let T : ℝ := 2 * Real.pi
  have hτ : 0 < τ := Real.pi_pos
  have hτT : τ < T := by dsimp [τ, T]; linarith [Real.pi_pos]
  have hT : 0 < T := hτ.trans hτT
  let MR : ℝ := MA ^ 2 / (rmin / 2)
  have hMR_nn : 0 ≤ MR := by positivity
  let CG : ℝ := MA + ε₁ * MR
  let KG : ℝ := MdA + ε₁ * KR
  have hCG_nn : 0 ≤ CG := by positivity
  have hKG_nn : 0 ≤ KG := by positivity
  let Gsh : ℝ → ℝ → ℝ → ℝ := fun ε θ r ↦ regularizedThetaReparamRHS f g w ε r (θ + Real.pi / 2)
  let Fsh : ℝ → ℝ → ℝ := fun θ r ↦ regularizedAvgIntegrand f g w r (θ + Real.pi / 2)
  let Rsh : ℝ → ℝ → ℝ → ℝ := fun ε θ r ↦ regularizedRemainder f g w ε r (θ + Real.pi / 2)
  have hG_eq : ∀ ε θ r, |ε| < ε₁ → θ ∈ Set.Icc 0 T → r ∈ Set.Icc rmin rmax →
      Gsh ε θ r = ε * Fsh θ r + ε ^ 2 * Rsh ε θ r := fun ε θ r hε _ hr ↦
    regularizedThetaReparamRHS_eq_firstOrder_add_remainder
      (hrmin.trans_le hr.1).ne' (hang_bd ε r (θ + Real.pi / 2) hε hr).2.2.2.2
  have hG_cont : ∀ ε, |ε| < ε₁ →
      ContinuousOn (fun p : ℝ × ℝ ↦ Gsh ε p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc rmin rmax) :=
    fun ε hε ↦ (reg_continuousOn_thetaReparamRHS hw hrmin fun r hr θ ↦ by
      linarith [(hang_bd ε r θ hε hr).1]).comp
        (continuousOn_snd.prodMk (continuousOn_fst.add continuousOn_const))
        fun _ hp ↦ ⟨hp.2, Set.mem_univ _⟩
  have hF_bd : ∀ θ ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc rmin rmax, |Fsh θ r| ≤ MA := fun θ _ r hr ↦ by
    dsimp [Fsh]; rw [regularizedAvgIntegrand_apply, abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one _) (hMA_bd r (θ + Real.pi / 2) hr) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  have hR_bd : ∀ ε θ r, |ε| < ε₁ → θ ∈ Set.Icc 0 T → r ∈ Set.Icc rmin rmax →
      |Rsh ε θ r| ≤ MR := fun ε θ r hε _ hr ↦
    regularizedRemainder_bound hrmin hMA_bd (fun r' hr' θ' ↦ (hang_bd ε r' θ' hε hr').2.2.2.1) hr
  have hF_lip : ∀ θ ∈ Set.Icc 0 T, ∀ r₁ ∈ Set.Icc rmin rmax,
      ∀ r₂ ∈ Set.Icc rmin rmax, |Fsh θ r₁ - Fsh θ r₂| ≤ MdA * |r₁ - r₂| :=
    fun θ _ r₁ hr₁ r₂ hr₂ ↦ by
      dsimp [Fsh]
      rw [regularizedAvgIntegrand_apply, regularizedAvgIntegrand_apply, ← mul_sub, abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one _) (hMdA_lip (θ + Real.pi / 2) r₁ hr₁ r₂ hr₂)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hG_norm : ∀ {ε θ r}, |ε| < ε₁ → θ ∈ Set.Icc 0 T → r ∈ Set.Icc rmin rmax →
      |Gsh ε θ r| ≤ |ε| * CG := fun hε hθ hr ↦ twoZone_G_norm_le hε₁ hG_eq hF_bd hR_bd hε hθ hr
  have hG_lip : ∀ {ε θ}, |ε| < ε₁ → θ ∈ Set.Icc 0 T →
      LipschitzOnWith (Real.toNNReal (|ε| * KG)) (Gsh ε θ) (Set.Icc rmin rmax) :=
    fun hε hθ ↦ twoZone_G_lip hε₁ hMdA hKR hG_eq hF_lip
      (fun ε' θ' hε' _ ↦ hR_lip ε' (θ' + Real.pi / 2) hε') hε hθ
  let δ₁ : ℝ := δmax / 4
  have hδ₁ : 0 < δ₁ := by positivity
  obtain ⟨ε₀, hε₀, hΓ_spec⟩ := hbif δ₁ hδ₁
  let ε : ℝ := min (ε₁ / 2) (min (ε₀ / 2) (δmax / (16 * (CG * T + 1))))
  have hε_pos : 0 < ε := lt_min (half_pos hε₁) (lt_min (half_pos hε₀) (by positivity))
  have hε_1 : |ε| < ε₁ := by
    rw [abs_of_pos hε_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hε₁)
  have hε_0 : |ε| < ε₀ := by
    rw [abs_of_pos hε_pos]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε₀)
  have hε_step2_lt : 2 * (|ε| * (2 * CG) * T) < δmax / 2 := by
    have hε_le : ε ≤ δmax / (16 * (CG * T + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h1 : ε * (16 * (CG * T + 1)) ≤ δmax :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (CG * T + 1))).mp hε_le
    rw [abs_of_pos hε_pos]
    nlinarith only [h1, hε_pos, hδmax]
  have hε_step2 : |ε| * (2 * CG) * T ≤ δmax / 4 := by
    have hnn : 0 ≤ |ε| * (2 * CG) * T := by positivity
    linarith [hε_step2_lt]
  have hε_step : |ε| * CG * T ≤ δmax / 4 := by
    have hnn : 0 ≤ |ε| * CG * T := by positivity
    linarith [hε_step2]
  obtain ⟨hΓ_lc, hΓ_close⟩ := hΓ_spec ε (abs_pos.mpr hε_pos.ne') hε_0
  have hΓ_sub : Γ ε ⊆
      {p : ℝ × ℝ | rmin ^ 2 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < rmax ^ 2} :=
    fun p hp ↦ by
      have hc := abs_lt.mp (hΓ_close p hp)
      have hp_lo : rmin < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
        dsimp [rmin, δmax, δ₁] at *; linarith
      have hp_hi : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) < rmax := by
        dsimp [rmax, δmax, δ₁] at *; linarith
      have hsq : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
        Real.sq_sqrt (by positivity)
      change rmin ^ 2 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < rmax ^ 2; rw [← hsq]
      exact ⟨sq_lt_sq.mpr (by
          rw [abs_of_pos hrmin, abs_of_pos (hrmin.trans hp_lo)]; exact hp_lo),
        sq_lt_sq.mpr (by rw [abs_of_pos (hrmin.trans hp_lo),
          abs_of_pos (hrmin.trans (hp_lo.trans hp_hi))]; exact hp_hi)⟩
  obtain ⟨ρ, hρ_sol, hρ_mem, hρ_range⟩ := regPeriodicOrbit_in_annulus_eq_radial_range hw hrmin
    hrmax hε₁ hε₁_le hMA hL hε_1 hMA_bd hcart_bd
    (fun ε' r θ hε' hr ↦ (hang_bd ε' r θ hε' hr).1) hlip_rhs hΓ_lc.1 hΓ_sub
  have hρ_close : ∀ θ : ℝ, |ρ θ - r₀| ≤ δ₁ := fun θ ↦ by
    have hmem : polarToCart (ρ θ) θ ∈ Γ ε := by rw [← hρ_range]; exact ⟨θ, rfl⟩
    have hc := hΓ_close _ hmem
    have hnorm : Real.sqrt ((polarToCart (ρ θ) θ).1 ^ 2 + (polarToCart (ρ θ) θ).2 ^ 2) = ρ θ := by
      simp only [polarToCart_apply]
      rw [show (ρ θ * Real.cos θ) ^ 2 + (ρ θ * Real.sin θ) ^ 2 =
        (ρ θ) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) by ring, Real.cos_sq_add_sin_sq, mul_one,
        Real.sqrt_sq (hrmin.trans (hρ_mem θ).1).le]
    rw [hnorm] at hc; exact hc.le
  obtain ⟨γ_lc, T_lc, hT_lc, hγ_sol, hγ_per, _, hγ_range⟩ := hΓ_lc.1
  obtain ⟨W, hW_open, hΓW, hW_uniq⟩ := hΓ_lc.2
  have hΓ_cpt : IsCompact (Γ ε) := by
    have himg : Γ ε = γ_lc '' Set.Icc 0 T_lc := by
      rw [← hγ_range]; ext p; constructor
      · rintro ⟨t, rfl⟩
        let s := t - T_lc * ↑⌊t / T_lc⌋
        refine ⟨s, ⟨?_, ?_⟩, ?_⟩
        · have := (le_div_iff₀ hT_lc).mp (Int.floor_le (t / T_lc)); linarith
        · have := (div_lt_iff₀ hT_lc).mp (Int.lt_floor_add_one (t / T_lc)); linarith
        · dsimp [s]; rw [mul_comm]
          exact (show Function.Periodic γ_lc T_lc from hγ_per).sub_int_mul_eq (x := t) ⌊t / T_lc⌋
      · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
    rw [himg]
    exact isCompact_Icc.image_of_continuousOn hγ_sol.1.continuousOn
  obtain ⟨η, hη_pos, hη_thick⟩ := hΓ_cpt.exists_thickening_subset_open hW_open hΓW
  let δ_rad : ℝ := min (δmax / 4) (η / 2)
  have hδ_rad : 0 < δ_rad := lt_min (by positivity) (half_pos hη_pos)
  let s : ℝ := min (δ_rad / 2) (δ_rad / (2 * Real.exp (|ε| * KG * T) + 1))
  have hs_pos : 0 < s := lt_min (half_pos hδ_rad) (div_pos hδ_rad (by positivity))
  have hs_lt_rad : Real.exp (|ε| * KG * T) * s < δ_rad := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.exp (|ε| * KG * T) + 1)).mp
      (min_le_right (δ_rad / 2) (δ_rad / (2 * Real.exp (|ε| * KG * T) + 1)))
    have hexp_pos : 0 < Real.exp (|ε| * KG * T) := Real.exp_pos _
    nlinarith only [h1, hexp_pos, hs_pos, hδ_rad]
  let z : ℝ := ρ (Real.pi / 2) + s
  have hz_mem : z ∈ Set.Icc (r₀ - δmax / 2) (r₀ + δmax / 2) := by
    have hc := abs_le.mp (hρ_close (Real.pi / 2))
    have hs_le : s ≤ δmax / 8 := by
      have h1 : s ≤ δ_rad / 2 := min_le_left _ _
      have h2 : δ_rad ≤ δmax / 4 := min_le_left _ _
      linarith
    dsimp [z, δ₁] at *; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
  obtain ⟨ρ₁, _, hρ₁_0, hρ₁_c, hρ₁_d, hρ₁_bd, _, _, _, _⟩ := exists_twoZone_of_init hτ hτT
    hδmax hCG_nn hKG_nn hG_cont hG_cont hG_norm hG_norm hG_lip hG_lip hε_1 hz_mem hε_step
  have hρ₁_mem : ∀ θ ∈ Set.Icc 0 τ, ρ₁ θ ∈ Set.Icc rmin rmax := fun θ hθ ↦ by
    have h1 := abs_le.mp (hρ₁_bd θ hθ)
    exact ⟨by dsimp [rmin]; linarith [hz_mem.1, h1.1, hε_step],
      by dsimp [rmax]; linarith [hz_mem.2, h1.2, hε_step]⟩
  let ρ₂ : ℝ → ℝ := fun θ ↦ ρ₁ (T - θ)
  have hρ₂_τ : ρ₂ τ = ρ₁ τ := by dsimp [ρ₂, τ, T]; ring_nf
  have hρ₂_T : ρ₂ T = z := by dsimp [ρ₂]; rw [sub_self, hρ₁_0]
  have hρ₂_c : ContinuousOn ρ₂ (Set.Icc τ T) :=
    hρ₁_c.comp (continuousOn_const.sub continuousOn_id) fun θ hθ ↦ by
      dsimp [τ, T] at *; exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hρ₂_mem : ∀ θ ∈ Set.Icc τ T, ρ₂ θ ∈ Set.Icc rmin rmax := fun θ hθ ↦
    hρ₁_mem (T - θ) (by dsimp [τ, T] at *; exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
  have hGsh_sym : ∀ θ r : ℝ, Gsh ε (T - θ) r = -Gsh ε θ r := fun θ r ↦ by
    dsimp [Gsh, T]
    rw [show 2 * Real.pi - θ + Real.pi / 2 = (Real.pi - (θ + Real.pi / 2)) + 2 * Real.pi by ring,
      reg_thetaReparamRHS_add_two_pi, reg_thetaReparamRHS_pi_sub hf_odd hg_odd]
  have hρ₂_d : ∀ θ ∈ Set.Ioo τ T, HasDerivAt ρ₂ (Gsh ε θ (ρ₂ θ)) θ := fun θ hθ ↦ by
    have hsub : T - θ ∈ Set.Ioo 0 τ := by
      dsimp [τ, T] at *; exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have hd := (hρ₁_d (T - θ) hsub).comp θ ((hasDerivAt_const θ T).sub (hasDerivAt_id' θ))
    refine hd.congr_deriv ?_
    change Gsh ε (T - θ) (ρ₂ θ) * (0 - 1) = Gsh ε θ (ρ₂ θ)
    rw [hGsh_sym]; ring
  have hρ₁_bd2 : ∀ θ ∈ Set.Icc 0 τ, |ρ₁ θ - z| ≤ |ε| * (2 * CG) * T := fun θ hθ ↦
    (hρ₁_bd θ hθ).trans (by
      have hnn : 0 ≤ |ε| * CG * T := by positivity
      linarith)
  have hρ₂_bd2 : ∀ θ ∈ Set.Icc τ T, |ρ₂ θ - ρ₁ τ| ≤ |ε| * (2 * CG) * T := fun θ hθ ↦ by
    have h1 := hρ₁_bd (T - θ)
      (by dsimp [τ, T] at *; exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
    have h2 := hρ₁_bd τ ⟨hτ.le, le_rfl⟩
    calc |ρ₁ (T - θ) - ρ₁ τ| = |(ρ₁ (T - θ) - z) - (ρ₁ τ - z)| := by ring_nf
      _ ≤ |ρ₁ (T - θ) - z| + |ρ₁ τ - z| := abs_sub _ _
      _ ≤ |ε| * CG * T + |ε| * CG * T := add_le_add h1 h2
      _ = |ε| * (2 * CG) * T := by ring
  obtain ⟨ρ_shift, hρs_sol, hρs_0, hρs_bd⟩ := build_periodic_of_fixed hτ hτT (by positivity)
    hρ₁_0 hρ₁_c hρ₁_d hρ₁_bd2 hρ₂_τ hρ₂_c hρ₂_d hρ₂_bd2 hρ₂_T
  have hρs_mem : ∀ θ : ℝ, ρ_shift θ ∈ Set.Icc rmin rmax := fun θ ↦ by
    have h1 := abs_le.mp (hρs_bd θ)
    dsimp [rmin, rmax] at *
    exact ⟨by linarith [hz_mem.1, h1.1, hε_step2_lt],
      by linarith [hz_mem.2, h1.2, hε_step2_lt]⟩
  have hρs_eq : (∀ θ ∈ Set.Icc 0 τ, ρ_shift θ = ρ₁ θ) ∧
      (∀ θ ∈ Set.Icc τ T, ρ_shift θ = ρ₂ θ) := by
    have htwo := twoZone_init_lip hτ hτT hKG_nn hG_cont hG_cont hG_lip hG_lip hε_1
      (ρ₁ := ρ_shift) (ρ₁' := ρ₁) (ρ₂ := ρ_shift) (ρ₂' := ρ₂)
      hρs_0 hρ₁_0 hρs_sol.1.continuousOn hρ₁_c hρs_sol.2.1 hρ₁_d
      (fun θ _ ↦ hρs_mem θ) hρ₁_mem rfl hρ₂_τ hρs_sol.1.continuousOn hρ₂_c
      hρs_sol.2.2.1 hρ₂_d (fun θ _ ↦ hρs_mem θ) hρ₂_mem
    refine ⟨fun θ hθ ↦ ?_, fun θ hθ ↦ ?_⟩
    · have h := htwo.1 θ hθ; rw [sub_self, abs_zero, mul_zero] at h
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
    · have h := htwo.2 θ hθ; rw [sub_self, abs_zero, mul_zero] at h
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  let ρ_fwd : ℝ → ℝ := fun θ ↦ ρ (θ + Real.pi / 2)
  let ρ_rev : ℝ → ℝ := fun θ ↦ ρ (Real.pi / 2 - θ)
  have hρ_fwd_0 : ρ_fwd 0 = ρ (Real.pi / 2) := by dsimp [ρ_fwd]; rw [zero_add]
  have hρ_rev_0 : ρ_rev 0 = ρ (Real.pi / 2) := by dsimp [ρ_rev]; rw [sub_zero]
  have hρ_fwd_mem : ∀ θ : ℝ, ρ_fwd θ ∈ Set.Icc rmin rmax :=
    fun θ ↦ Set.Ioo_subset_Icc_self (hρ_mem _)
  have hρ_rev_mem : ∀ θ : ℝ, ρ_rev θ ∈ Set.Icc rmin rmax :=
    fun θ ↦ Set.Ioo_subset_Icc_self (hρ_mem _)
  have hρ_fwd_d : ∀ θ : ℝ, HasDerivAt ρ_fwd (Gsh ε θ (ρ_fwd θ)) θ := fun θ ↦ by
    simpa only [Function.comp_def, add_zero, mul_one, Gsh, ρ_fwd] using
      (hρ_sol.2.1 (θ + Real.pi / 2)).comp θ ((hasDerivAt_id' θ).add_const (Real.pi / 2))
  have hρ_rev_d : ∀ θ : ℝ, HasDerivAt ρ_rev (Gsh ε θ (ρ_rev θ)) θ := fun θ ↦ by
    have hd := (hρ_sol.2.1 (Real.pi / 2 - θ)).comp θ
      ((hasDerivAt_const θ (Real.pi / 2)).sub (hasDerivAt_id' θ))
    refine hd.congr_deriv ?_
    change regularizedThetaReparamRHS f g w ε (ρ_rev θ) (Real.pi / 2 - θ) * (0 - 1) =
      Gsh ε θ (ρ_rev θ)
    rw [show Real.pi / 2 - θ = Real.pi - (θ + Real.pi / 2) by ring,
      reg_thetaReparamRHS_pi_sub hf_odd hg_odd]; dsimp [Gsh]; ring
  have hρ_sym : ∀ θ ∈ Set.Icc 0 τ, ρ_fwd θ = ρ_rev θ := fun θ hθ ↦ by
    have htwo := twoZone_init_lip hτ hτT hKG_nn hG_cont hG_cont hG_lip hG_lip hε_1
      (ρ₁ := ρ_fwd) (ρ₁' := ρ_rev) (ρ₂ := ρ_fwd) (ρ₂' := ρ_rev)
      hρ_fwd_0 hρ_rev_0
      ((hρ_sol.1.comp (continuous_id.add continuous_const)).continuousOn)
      ((hρ_sol.1.comp (continuous_const.sub continuous_id)).continuousOn)
      (fun s _ ↦ hρ_fwd_d s) (fun s _ ↦ hρ_rev_d s)
      (fun s _ ↦ hρ_fwd_mem s) (fun s _ ↦ hρ_rev_mem s) rfl rfl
      ((hρ_sol.1.comp (continuous_id.add continuous_const)).continuousOn)
      ((hρ_sol.1.comp (continuous_const.sub continuous_id)).continuousOn)
      (fun s _ ↦ hρ_fwd_d s) (fun s _ ↦ hρ_rev_d s)
      (fun s _ ↦ hρ_fwd_mem s) (fun s _ ↦ hρ_rev_mem s)
    have h := htwo.1 θ hθ; rw [sub_self, abs_zero, mul_zero] at h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  have hρ₁_close : ∀ θ ∈ Set.Icc 0 τ, |ρ₁ θ - ρ_fwd θ| ≤ Real.exp (|ε| * KG * T) * s := by
    have h_ex := exists_twoZone_of_init hτ hτT hδmax hCG_nn hKG_nn hG_cont hG_cont hG_norm hG_norm
      hG_lip hG_lip hε_1 hz_mem hε_step
    obtain ⟨ρ₁', ρ₂', hρ₁'_0, hρ₁'_c, hρ₁'_d, hρ₁'_bd, hρ₂'_τ, hρ₂'_c, hρ₂'_d, hρ₂'_bd⟩ := h_ex
    have hρ₁'_mem : ∀ θ ∈ Set.Icc 0 τ, ρ₁' θ ∈ Set.Icc rmin rmax := fun θ hθ ↦ by
      have h1 := abs_le.mp (hρ₁'_bd θ hθ)
      exact ⟨by dsimp [rmin]; linarith [hz_mem.1, h1.1, hε_step],
        by dsimp [rmax]; linarith [hz_mem.2, h1.2, hε_step]⟩
    have hρ₂'_mem : ∀ θ ∈ Set.Icc τ T, ρ₂' θ ∈ Set.Icc rmin rmax := fun θ hθ ↦ by
      have h1 := abs_le.mp (hρ₁'_bd τ ⟨hτ.le, le_rfl⟩)
      have h2 := abs_le.mp (hρ₂'_bd θ hθ)
      exact ⟨by dsimp [rmin]; linarith [hz_mem.1, h1.1, h2.1, hε_step2],
        by dsimp [rmax]; linarith [hz_mem.2, h1.2, h2.2, hε_step2]⟩
    have heq_1 : ∀ θ ∈ Set.Icc 0 τ, ρ₁ θ = ρ₁' θ := by
      have htwo := twoZone_init_lip hτ hτT hKG_nn hG_cont hG_cont hG_lip hG_lip hε_1
        (ρ₁ := ρ₁) (ρ₁' := ρ₁') (ρ₂ := ρ₂) (ρ₂' := ρ₂')
        hρ₁_0 hρ₁'_0 hρ₁_c hρ₁'_c hρ₁_d hρ₁'_d hρ₁_mem hρ₁'_mem hρ₂_τ hρ₂'_τ
        hρ₂_c hρ₂'_c hρ₂_d hρ₂'_d hρ₂_mem hρ₂'_mem
      intro θ hθ; have h := htwo.1 θ hθ; rw [sub_self, abs_zero, mul_zero] at h
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
    have hgron := twoZone_init_lip hτ hτT hKG_nn hG_cont hG_cont hG_lip hG_lip hε_1
      (z₁ := z) (z₂ := ρ (Real.pi / 2))
      (ρ₁ := ρ₁') (ρ₁' := ρ_fwd) (ρ₂ := ρ₂') (ρ₂' := ρ_fwd)
      hρ₁'_0 hρ_fwd_0 hρ₁'_c
      ((hρ_sol.1.comp (continuous_id.add continuous_const)).continuousOn)
      hρ₁'_d (fun θ _ ↦ hρ_fwd_d θ) hρ₁'_mem (fun θ _ ↦ hρ_fwd_mem θ) hρ₂'_τ rfl
      hρ₂'_c ((hρ_sol.1.comp (continuous_id.add continuous_const)).continuousOn)
      hρ₂'_d (fun θ _ ↦ hρ_fwd_d θ) hρ₂'_mem (fun θ _ ↦ hρ_fwd_mem θ)
    intro θ hθ; rw [heq_1 θ hθ]
    simpa only [z, add_sub_cancel_left, abs_of_pos hs_pos] using hgron.1 θ hθ
  have hρs_close_Icc : ∀ θ ∈ Set.Icc 0 T, |ρ_shift θ - ρ_fwd θ| < δ_rad := fun θ hθ ↦ by
    rcases le_total θ τ with hle | hge
    · rw [hρs_eq.1 θ ⟨hθ.1, hle⟩]
      exact (hρ₁_close θ ⟨hθ.1, hle⟩).trans_lt hs_lt_rad
    · have hsub : T - θ ∈ Set.Icc 0 τ := by
        dsimp [τ, T] at *; exact ⟨by linarith [hθ.2], by linarith⟩
      have hper : ρ_fwd θ = ρ_rev (T - θ) := by
        have h := (show Function.Periodic ρ (2 * Real.pi) from hρ_sol.2.2) (Real.pi / 2 - (T - θ))
        dsimp [ρ_fwd, ρ_rev, T] at *
        rw [← h]; congr 1; ring
      rw [hρs_eq.2 θ ⟨hge, hθ.2⟩, show ρ₂ θ = ρ₁ (T - θ) from rfl, hper, ← hρ_sym (T - θ) hsub]
      exact (hρ₁_close (T - θ) hsub).trans_lt hs_lt_rad
  have hρs_d_all := smooth_twoZonePeriodic_of_continuous_rhs hw hrmin
    (fun r hr θ ↦ by linarith [(hang_bd ε r θ hε_1 hr).1]) hρs_sol hρs_mem
  let ρ' : ℝ → ℝ := fun θ ↦ ρ_shift (θ - Real.pi / 2)
  have hρ'_sol : IsRegularizedRadialSol f g w ε ρ' := ⟨
    hρs_sol.1.comp (continuous_id.sub continuous_const),
    fun θ ↦ by
      simpa only [Function.comp_def, sub_zero, mul_one, Gsh, sub_add_cancel] using
        (hρs_d_all (θ - Real.pi / 2)).comp θ ((hasDerivAt_id' θ).sub_const (Real.pi / 2)),
    fun θ ↦ by dsimp [ρ']; rw [show θ + 2 * Real.pi - Real.pi / 2 =
      (θ - Real.pi / 2) + T by dsimp [T]; ring]; exact hρs_sol.2.2.2 _⟩
  have hρ'_mem : ∀ θ : ℝ, ρ' θ ∈ Set.Ioo rmin rmax := fun θ ↦ by
    have h1 := abs_le.mp (hρs_bd (θ - Real.pi / 2))
    dsimp [ρ', rmin, rmax] at *
    exact ⟨by linarith [hz_mem.1, h1.1, hε_step2_lt],
      by linarith [hz_mem.2, h1.2, hε_step2_lt]⟩
  obtain ⟨hΓ'_per, _⟩ := lift_regularizedRadialSol_to_periodicOrbit hw hrmin hrmax hε_1
    (fun ε' r θ hε' hr ↦
      ⟨(hang_bd ε' r θ hε' hr).1, (hang_bd ε' r θ hε' hr).2.1, (hang_bd ε' r θ hε' hr).2.2.1⟩)
    hρ'_sol hρ'_mem
  have hΓ'_W : Set.range (fun θ ↦ polarToCart (ρ' θ) θ) ⊆ W := by
    rintro _ ⟨θ, rfl⟩
    have hmem : polarToCart (ρ θ) θ ∈ Γ ε := by rw [← hρ_range]; exact ⟨θ, rfl⟩
    refine hη_thick (Metric.mem_thickening_iff.mpr ⟨polarToCart (ρ θ) θ, hmem, ?_⟩)
    let θ_s : ℝ := θ - Real.pi / 2
    let k : ℤ := ⌊θ_s / T⌋
    let u : ℝ := θ_s - (k : ℝ) * T
    have hu_mem : u ∈ Set.Icc 0 T := ⟨by
      have := (le_div_iff₀ hT).mp (Int.floor_le (θ_s / T)); dsimp [u]; linarith, by
      have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (θ_s / T)); dsimp [u]; linarith⟩
    have hρ'_u : ρ' θ = ρ_shift u := by
      dsimp [ρ', u, θ_s]
      exact ((show Function.Periodic ρ_shift T from hρs_sol.2.2.2).sub_int_mul_eq (x := θ_s) k).symm
    have hρ_u : ρ θ = ρ_fwd u := by
      dsimp [ρ_fwd, u, θ_s]
      rw [show θ - Real.pi / 2 - (k : ℝ) * T + Real.pi / 2 = θ - (k : ℝ) * (2 * Real.pi) by
        dsimp [T]; ring]
      exact
        ((show Function.Periodic ρ (2 * Real.pi) from hρ_sol.2.2).sub_int_mul_eq (x := θ) k).symm
    have hclose : |ρ' θ - ρ θ| < δ_rad := by rw [hρ'_u, hρ_u]; exact hρs_close_Icc u hu_mem
    have hdist : dist (polarToCart (ρ' θ) θ) (polarToCart (ρ θ) θ) ≤ |ρ' θ - ρ θ| := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, polarToCart_apply, polarToCart_apply]
      exact max_le
        (by
          rw [← sub_mul, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
        (by
          rw [← sub_mul, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    exact hdist.trans_lt (lt_trans hclose (lt_of_le_of_lt (min_le_right (δmax / 4) (η / 2))
      (half_lt_self hη_pos)))
  have hΓ'_eq := hW_uniq _ hΓ'_per hΓ'_W
  have hp_in : (0, z) ∈ Γ ε := by
    rw [← hΓ'_eq]; refine ⟨Real.pi / 2, ?_⟩
    simp [polarToCart_apply, ρ', hρs_0]
  rw [← hρ_range] at hp_in
  obtain ⟨θ, hθ⟩ := hp_in
  have hfst : ρ θ * Real.cos θ = 0 := congrArg Prod.fst hθ
  have hsnd : ρ θ * Real.sin θ = z := congrArg Prod.snd hθ
  have hcos0 : Real.cos θ = 0 := (mul_eq_zero.mp hfst).resolve_left (hrmin.trans (hρ_mem θ).1).ne'
  have hz_pos : 0 < z := by dsimp [z]; linarith [hrmin.trans (hρ_mem (Real.pi / 2)).1]
  have hsin_pos : 0 < Real.sin θ := by
    have hmul : 0 < ρ θ * Real.sin θ := hsnd ▸ hz_pos
    exact (mul_pos_iff_of_pos_left (hrmin.trans (hρ_mem θ).1)).mp hmul
  have hsin_sq : Real.sin θ ^ 2 = 1 := by
    have hsc := Real.sin_sq_add_cos_sq θ
    rw [hcos0, zero_pow two_ne_zero, add_zero] at hsc; exact hsc
  have hsin1 : Real.sin θ = 1 :=
    (sq_eq_one_iff.mp hsin_sq).resolve_right (by linarith [hsin_pos])
  obtain ⟨k, rfl⟩ := Real.sin_eq_one_iff.mp hsin1
  rw [(show Function.Periodic ρ (2 * Real.pi) from hρ_sol.2.2).int_mul k (Real.pi / 2),
    Real.sin_periodic.int_mul k (Real.pi / 2), Real.sin_pi_div_two, mul_one] at hsnd
  dsimp [z] at hsnd; linarith [hs_pos]

/-- **Theorem 1 upper bound (`\label{martins-mereu}`, small-$w$ regularized form)**:
When $\deg g \le 1$, for all sufficiently small $w > 0$ at most $\lfloor \deg f / 2 \rfloor + 1$
distinct positive radii admit regularized limit-cycle families bifurcating from
`centerCircle (r i)`. (Counting distinct limiting radii aligns with Remark 1's first-order
averaging scope; see `martins_mereu_regularized_first_order_disjoint_upper_bound` for
eventually-distinct limit-cycle families at nondegenerate zeros of $F_{0,w}$.) Moreover, any
strictly monotone tuple of isolated positive zeros of $F_{0,w}$ at small $w > 0$ has length at
most $\lfloor \deg f / 2 \rfloor + 1$. -/
theorem martins_mereu_regularized_upper_bound :
    (∀ (f g : ℝ[X]), g.natDegree ≤ 1 →
      ∃ w₀ > 0, ∀ w ∈ Set.Ioo 0 w₀, ∀ (N : ℕ) (r : Fin N → ℝ) (Γ : Fin N → ℝ → Set (ℝ × ℝ)),
        Function.Injective r → (∀ i : Fin N, 0 < r i) →
        (∀ i : Fin N, RegularizedBifurcatesFromCenterCircle f g w (r i) (Γ i)) →
        N ≤ f.natDegree / 2 + 1) ∧
    (∀ (f g : ℝ[X]), g.natDegree ≤ 1 →
      ∃ w₀ > 0, ∀ w ∈ Set.Ioo 0 w₀, ∀ (N : ℕ) (r : Fin N → ℝ),
        StrictMono r → (∀ i : Fin N, 0 < r i) →
        (∀ i : Fin N, regularizedAveragedFunc f g w (r i) = 0 ∧
          ∃ δ > 0, ∀ s ∈ Set.Ioo (r i - δ) (r i + δ) \ {r i},
            regularizedAveragedFunc f g w s ≠ 0) →
        N ≤ f.natDegree / 2 + 1) := by
  refine ⟨fun f g hg ↦ ?_, fun f g hg ↦ regularizedAveragedFunc_isolated_zeros_le_of_small_w hg⟩
  by_cases hp : averagedPoly f g = 0
  · refine ⟨1, zero_lt_one, fun w hw N r Γ _ hr_pos hΓ_bif ↦ ?_⟩
    by_cases hN : N = 0
    · omega
    · exfalso
      let i₀ : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
      exact not_regularizedBifurcates_of_averagedPoly_eq_zero hg hp hw.1 (hr_pos i₀) (hΓ_bif i₀)
  · obtain ⟨w₀, hw₀, hcard⟩ := regularizedAveragedFunc_pos_zeros_card_le_of_small_w hg hp
    refine ⟨w₀, hw₀, fun w hw N r Γ hr_inj hr_pos hΓ_bif ↦ ?_⟩
    have hfin := (hcard w hw).1; have := hfin.to_subtype
    have hle : N ≤ Nat.card {x : ℝ | 0 < x ∧ regularizedAveragedFunc f g w x = 0} := by
      have hcard_le := Nat.card_le_card_of_injective
        (fun i : Fin N ↦ (⟨r i, hr_pos i,
          regularized_bifurcation_radius_root hw.1 (hr_pos i) (hΓ_bif i)⟩ :
          {x : ℝ | 0 < x ∧ regularizedAveragedFunc f g w x = 0}))
        fun _ _ h ↦ hr_inj (congrArg Subtype.val h)
      rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard_le
    exact hle.trans (hcard w hw).2

/-- **First-order regularized upper bound for distinct limit-cycle families**:
When $\deg g \le 1$, for all sufficiently small $w > 0$, any collection of $N$ eventually distinct
regularized limit-cycle families $\Gamma_i(\varepsilon)$ bifurcating from center circles of radii
$r_i > 0$ that are nondegenerate zeros of $F_{0,w}$
(`deriv (regularizedAveragedFunc f g w) (r i) ≠ 0`) has $N \le \lfloor \deg f / 2 \rfloor + 1$
(without assuming `Function.Injective r`). -/
theorem martins_mereu_regularized_first_order_disjoint_upper_bound :
    ∀ (f g : ℝ[X]), g.natDegree ≤ 1 →
      ∃ w₀ > 0, ∀ w ∈ Set.Ioo 0 w₀, ∀ (N : ℕ) (r : Fin N → ℝ) (Γ : Fin N → ℝ → Set (ℝ × ℝ)),
        (∀ i : Fin N, 0 < r i) →
        (∀ i : Fin N, RegularizedBifurcatesFromCenterCircle f g w (r i) (Γ i)) →
        (∀ i : Fin N, deriv (regularizedAveragedFunc f g w) (r i) ≠ 0) →
        (∀ i j : Fin N, i ≠ j → ∀ ε₀ > 0, ∃ ε : ℝ, 0 < |ε| ∧ |ε| < ε₀ ∧ Γ i ε ≠ Γ j ε) →
        N ≤ f.natDegree / 2 + 1 := by
  intro f g hg
  obtain ⟨w_ub, hw_ub, hub⟩ := martins_mereu_regularized_upper_bound.1 f g hg
  let Q_odd : ℝ[X] := ∑ i ∈ Finset.range (f.natDegree / 2 + 1),
    Polynomial.monomial (2 * i) (Real.pi * f.coeff (2 * i) * evenCosSinSqCoeff i)
  have hodd_eq : ∀ r : ℝ, oddPolarIntegral f r = r * Q_odd.eval r := fun r ↦ by
    rw [oddPolarIntegral_eq_sum, reg_eval_finset_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.eval_monomial, pow_succ']; ring
  obtain ⟨MQ₀, hMQ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn Q_odd.continuous.continuousOn
  let MQ : ℝ := max MQ₀ 0
  have hMQ_bd : ∀ r ∈ Set.Icc (-1 : ℝ) 1, |Q_odd.eval r| ≤ MQ := fun r hr ↦ by
    have h := hMQ₀ r hr; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  let w₁ : ℝ := if h : g.coeff 0 = 0 then 1 else min 1 (Real.pi * |g.coeff 0| / (2 * (MQ + 1)))
  have hw₁ : 0 < w₁ := by
    dsimp [w₁]; split_ifs with hb0
    · exact zero_lt_one
    · exact lt_min zero_lt_one (div_pos (mul_pos Real.pi_pos (abs_pos.mpr hb0)) (by positivity))
  refine ⟨min w_ub w₁, lt_min hw_ub hw₁, fun w hw N r Γ hr_pos hΓ_bif hd_ne hΓ_dist ↦ ?_⟩
  have hw_ub' : w ∈ Set.Ioo 0 w_ub := ⟨hw.1, hw.2.trans_le (min_le_left _ _)⟩
  have hw₁' : w ∈ Set.Ioo 0 w₁ := ⟨hw.1, hw.2.trans_le (min_le_right _ _)⟩
  have hhd_zero : ∀ a : ℝ, 0 < a → regularizedAveragedFunc f g w a = 0 →
      HasDerivAt (regularizedAveragedFunc f g w) (deriv (regularizedAveragedFunc f g w) a) a :=
    fun a ha_pos hfa ↦ by
      by_cases hb0 : g.coeff 0 = 0
      · have hev : regularizedAveragedFunc f g w =ᶠ[𝓝 a] averagedFunc f g := by
          filter_upwards [Ioi_mem_nhds ha_pos] with t (ht : 0 < t)
          rw [regularizedAveragedFunc_eq_of_deg_le_one hg hw.1, hb0,
            averagedFunc_eq_odd_add_even ht, evenPolarIntegral_eq_sum]
          simp [show g.natDegree / 2 + 1 = 1 by omega, hb0]
        exact
          ((hasDerivAt_averagedFunc ha_pos).congr_of_eventuallyEq hev).differentiableAt.hasDerivAt
      · have hw_lt_w₁ : w < min 1 (Real.pi * |g.coeff 0| / (2 * (MQ + 1))) := by
          simpa [w₁, hb0] using hw₁'.2
        have hwa : w < a := by
          by_contra hle; push Not at hle
          rw [regularizedAveragedFunc_eq_of_deg_le_one hg hw.1,
            regEvenUnitIntegral_le hw.1 ha_pos hle, hodd_eq] at hfa
          have hsum := (mul_eq_zero.mp hfa).resolve_left (one_div_ne_zero (by positivity))
          have hfac : a * (Q_odd.eval a + Real.pi * g.coeff 0 / w) = 0 := by
            convert hsum using 1; field_simp [hw.1.ne']
          have hz := (mul_eq_zero.mp hfac).resolve_left ha_pos.ne'
          have hq := hMQ_bd a ⟨by linarith, hle.trans (hw_lt_w₁.trans_le (min_le_left _ _)).le⟩
          have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (MQ + 1))).mp
            (hw_lt_w₁.trans_le (min_le_right _ _))
          have hbig : MQ < |Real.pi * g.coeff 0 / w| := by
            rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hw.1, lt_div_iff₀ hw.1]
            have hMQ_nn : 0 ≤ MQ := le_max_right _ _
            nlinarith [hw.1, hMQ_nn]
          rw [show Q_odd.eval a = -(Real.pi * g.coeff 0 / w) by linarith, abs_neg] at hq
          linarith
        exact hasDerivAt_regularizedAveragedFunc_gt hg hw.1 hwa
  have hr_inj : Function.Injective r := fun i j hr_eq ↦ by
    by_contra hij
    let a : ℝ := r i
    have ha_pos : 0 < a := hr_pos i
    have hfa : regularizedAveragedFunc f g w a = 0 :=
      regularized_bifurcation_radius_root hw.1 ha_pos (hΓ_bif i)
    obtain ⟨δ₀, hδ₀_mem, hlim⟩ := lifting_regularizedRadialSol_to_limitCycle hw.1 ha_pos hfa
      (hhd_zero a ha_pos hfa) (hd_ne i)
    obtain ⟨ε_u, hε_u, huniq_step⟩ := hlim δ₀ ⟨hδ₀_mem.1, le_rfl⟩
    obtain ⟨ε_i, hε_i, hspec_i⟩ := hΓ_bif i δ₀ hδ₀_mem.1
    obtain ⟨ε_j, hε_j, hspec_j⟩ := hΓ_bif j δ₀ hδ₀_mem.1
    obtain ⟨ε, hε_ne, hε_lt, hne_Γ⟩ := hΓ_dist i j hij (min ε_u (min ε_i ε_j))
      (lt_min hε_u (lt_min hε_i hε_j))
    have hε_u' : |ε| < ε_u := lt_of_lt_of_le hε_lt (min_le_left _ _)
    have hε_i' : |ε| < ε_i := lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _))
    have hε_j' : |ε| < ε_j := lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨Γ_uniq, _, _, huniq⟩ := huniq_step ε hε_ne hε_u'
    obtain ⟨hΓi_lc, hΓi_close⟩ := hspec_i ε hε_ne hε_i'
    obtain ⟨hΓj_lc, hΓj_close⟩ := hspec_j ε hε_ne hε_j'
    have hmem_ann : ∀ p : ℝ × ℝ, |Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - a| < δ₀ →
        (a - δ₀) ^ 2 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < (a + δ₀) ^ 2 := fun p hp ↦ by
      have hc := abs_lt.mp hp
      have hlo : 0 < a - δ₀ := by linarith [hδ₀_mem.2]
      have hp_lo : a - δ₀ < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by linarith
      have hp_hi : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) < a + δ₀ := by linarith
      rw [← Real.sq_sqrt (by positivity : 0 ≤ p.1 ^ 2 + p.2 ^ 2)]
      exact ⟨sq_lt_sq.mpr (by rw [abs_of_pos hlo, abs_of_pos (hlo.trans hp_lo)]; exact hp_lo),
        sq_lt_sq.mpr (by rw [abs_of_pos (hlo.trans hp_lo),
          abs_of_pos (hlo.trans (hp_lo.trans hp_hi))]; exact hp_hi)⟩
    have h1 := huniq (Γ i ε) hΓi_lc.1 fun p hp ↦ hmem_ann p (hΓi_close p hp)
    have h2 := huniq (Γ j ε) hΓj_lc.1 fun p hp ↦
      hmem_ann p (by simpa [a, hr_eq] using hΓj_close p hp)
    exact hne_Γ (h1.trans h2.symm)
  exact hub w hw_ub' N r Γ hr_inj hr_pos hΓ_bif

/-- **Theorem 1 sharp realization (`\label{martins-mereu}`, small-$w$ regularized form)**:
For every $n \ge 1$, there exist $f \in \mathbb{R}[X]$ of degree $n$ and linear
$g(x) = k_1 x + k_2$ ($k_1 \neq 0$, $\deg g = 1$) and $w_0 > 0$ such that for every
$w \in (0, w_0)$, the Sotomayor–Teixeira regularized system `\eqref{miranda-syst2}` admits
$N = \lfloor n/2 \rfloor + 1$ pairwise disjoint limit-cycle families $\Gamma_i(\varepsilon)$
bifurcating from positive center circles of radii $r_{w,0} < \dots < r_{w,N-1}$, and moreover
every positive bifurcation radius of `RegularizedBifurcatesFromCenterCircle f g w` lies in
`Set.range r_w` (exact count $\lfloor n/2 \rfloor + 1$). -/
theorem martins_mereu_regularized_sharp_limit_cycles {n : ℕ} (hn : 1 ≤ n) :
    ∃ (f : ℝ[X]) (k₁ k₂ : ℝ),
      f.natDegree = n ∧
      k₁ ≠ 0 ∧
      let g : ℝ[X] := Polynomial.C k₁ * Polynomial.X + Polynomial.C k₂
      g.natDegree = 1 ∧
      ∃ w₀ > 0, ∀ w ∈ Set.Ioo 0 w₀,
        ∃ (N : ℕ) (r_w : Fin N → ℝ) (Γ : Fin N → ℝ → Set (ℝ × ℝ)),
          N = n / 2 + 1 ∧
          StrictMono r_w ∧
          (∀ i : Fin N, 0 < r_w i) ∧
          (∀ i : Fin N, RegularizedBifurcatesFromCenterCircle f g w (r_w i) (Γ i)) ∧
          (∀ r' : ℝ, 0 < r' → (∃ Γ', RegularizedBifurcatesFromCenterCircle f g w r' Γ') →
            r' ∈ Set.range r_w) ∧
          ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
            (∀ i : Fin N, IsRegularizedLimitCycle f g w ε (Γ i ε)) ∧
            (∀ i j : Fin N, i ≠ j → Disjoint (Γ i ε) (Γ j ε)) := by
  obtain ⟨f, g, hf_deg, hg_deg, N, r, hN, hr_mono, hr_pos, hfa, hd, hf', _⟩ :=
    exists_polys_exact_simple_pos_roots_averagedFunc hn le_rfl
  have hg_le : g.natDegree ≤ 1 := by omega
  have hg_eq : g = Polynomial.C (g.coeff 1) * Polynomial.X + Polynomial.C (g.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hg_le
  have hk₁_ne : g.coeff 1 ≠ 0 := fun h0 ↦ by
    rw [hg_eq, h0, map_zero, zero_mul, zero_add, Polynomial.natDegree_C] at hg_deg; omega
  have hN_pos : 0 < N := by omega
  let i₀ : Fin N := ⟨0, hN_pos⟩; let iN : Fin N := ⟨N - 1, Nat.sub_lt hN_pos one_pos⟩
  have hP_ne : averagedPoly f g ≠ 0 := fun h0 ↦ by have hz := hf' i₀; simp [h0] at hz
  let rmin : ℝ := r i₀ / 4; let Rmax : ℝ := r iN + 1
  have hrmin : 0 < rmin := by dsimp [rmin]; linarith [hr_pos i₀]
  have hRmax : 2 * rmin ≤ Rmax := by
    have : r i₀ ≤ r iN := hr_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    dsimp [rmin, Rmax]; linarith [hr_pos i₀]
  have hcont_d : ∀ i : Fin N, ∃ δi > 0, ∀ x : ℝ, |x - r i| < δi →
      |(averagedPoly f g).derivative.eval x - (averagedPoly f g).derivative.eval (r i)| <
        |(averagedPoly f g).derivative.eval (r i)| / 2 := fun i ↦ by
    obtain ⟨δi, hδi, hb⟩ := Metric.continuousAt_iff.mp
      (averagedPoly f g).derivative.continuous.continuousAt
      (|(averagedPoly f g).derivative.eval (r i)| / 2) (half_pos (abs_pos.mpr (hf' i)))
    exact ⟨δi, hδi, fun x hx ↦ by simpa [Real.dist_eq] using hb (by simpa [Real.dist_eq] using hx)⟩
  choose δi hδi_pos hδi_bd using hcont_d
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  let δ_cont : ℝ := Finset.univ.inf' huniv δi / 2
  have hδ_cont : 0 < δ_cont := half_pos ((Finset.lt_inf'_iff huniv).mpr fun i _ ↦ hδi_pos i)
  let offDiag := (Finset.univ : Finset (Fin N)).offDiag
  let sep : ℝ := if h : offDiag.Nonempty then offDiag.inf' h (fun p ↦ |r p.1 - r p.2| / 3) else 1
  have hsep : 0 < sep := by
    dsimp [sep]; split_ifs with hoff
    · exact (Finset.lt_inf'_iff hoff).mpr fun p hp ↦ by
        rw [Finset.mem_offDiag] at hp
        have := abs_pos.mpr (sub_ne_zero.mpr (hr_mono.injective.ne hp.2.2))
        positivity
    · exact one_pos
  let δ : ℝ := min (min (r i₀ / 4) (1 / 2)) (min δ_cont sep)
  have hδ : 0 < δ := lt_min (lt_min (by linarith [hr_pos i₀]) (by norm_num)) (lt_min hδ_cont hsep)
  have hδ_box : ∀ i : Fin N, Set.Icc (r i - δ) (r i + δ) ⊆ Set.Icc (2 * rmin) Rmax := fun i x hx ↦
    ⟨by have : r i₀ ≤ r i := hr_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
        have : δ ≤ r i₀ / 4 := (min_le_left _ _).trans (min_le_left _ _)
        dsimp [rmin]; linarith [hx.1],
     by have : r i ≤ r iN := hr_mono.monotone (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.2))
        have : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
        dsimp [Rmax]; linarith [hx.2]⟩
  have hδ_disj : ∀ {i j : Fin N}, i < j → r i + δ < r j - δ := fun {i j} hij ↦ by
    have hmem : (i, j) ∈ offDiag :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij.ne⟩
    have hoff : offDiag.Nonempty := ⟨(i, j), hmem⟩
    have h1 : δ ≤ sep := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : sep ≤ |r i - r j| / 3 := by
      dsimp [sep]; rw [dite_eq_left hoff]; exact Finset.inf'_le _ hmem
    have hlt := hr_mono hij
    rw [abs_of_neg (sub_neg.mpr hlt)] at h2; linarith
  have hδ_deriv_bd : ∀ i : Fin N, ∀ x ∈ Set.Icc (r i - δ) (r i + δ),
      |(averagedPoly f g).derivative.eval x - (averagedPoly f g).derivative.eval (r i)| <
        |(averagedPoly f g).derivative.eval (r i)| / 2 := fun i x hx ↦
    hδi_bd i x (by
      have h1 : δ ≤ δ_cont := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : δ_cont ≤ δi i / 2 := div_le_div_of_nonneg_right
        (Finset.inf'_le δi (Finset.mem_univ i)) two_pos.le
      rw [abs_lt]; exact ⟨by linarith [hx.1, hδi_pos i], by linarith [hx.2, hδi_pos i]⟩)
  have hF₀_ends : ∀ i : Fin N,
      let f' := (averagedPoly f g).derivative.eval (r i)
      (0 < f' →
        averagedFunc f g (r i - δ) ≤ -(f' / 2) * δ ∧
        (f' / 2) * δ ≤ averagedFunc f g (r i + δ)) ∧
      (f' < 0 →
        (-f' / 2) * δ ≤ averagedFunc f g (r i - δ) ∧
        averagedFunc f g (r i + δ) ≤ (f' / 2) * δ) :=
    fun i ↦ by
      dsimp only
      let P' := (averagedPoly f g).derivative
      have hd_poly : ∀ x ∈ Set.Icc (r i - δ) (r i + δ),
          HasDerivAt (averagedFunc f g) (P'.eval x) x := fun x hx ↦
        hasDerivAt_averagedFunc ((mul_pos two_pos hrmin).trans_le (hδ_box i hx).1)
      have hint_hi : IntervalIntegrable (fun x ↦ P'.eval x) volume (r i) (r i + δ) :=
        P'.continuous.intervalIntegrable _ _
      have hint_lo : IntervalIntegrable (fun x ↦ P'.eval x) volume (r i - δ) (r i) :=
        P'.continuous.intervalIntegrable _ _
      have hftc_hi : averagedFunc f g (r i + δ) = ∫ x in (r i)..(r i + δ), P'.eval x := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
          (fun x hx ↦ (hd_poly x ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt)
          (fun x hx ↦ hd_poly x ⟨by linarith [hx.1], hx.2.le⟩) hint_hi
        rw [hfa i, sub_zero] at h; exact h.symm
      have hftc_lo : -averagedFunc f g (r i - δ) = ∫ x in (r i - δ)..(r i), P'.eval x := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
          (fun x hx ↦ (hd_poly x ⟨hx.1, by linarith [hx.2]⟩).continuousAt.continuousWithinAt)
          (fun x hx ↦ hd_poly x ⟨hx.1.le, by linarith [hx.2]⟩) hint_lo
        rw [hfa i, zero_sub] at h; exact h.symm
      refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
      · have hge : ∀ x ∈ Set.Icc (r i - δ) (r i + δ), P'.eval (r i) / 2 ≤ P'.eval x := fun x hx ↦ by
          have hb := hδ_deriv_bd i x hx; rw [abs_of_pos hpos, abs_lt] at hb; linarith
        have h1 := intervalIntegral.integral_mono_on (a := r i - δ) (b := r i) (by linarith)
          intervalIntegrable_const hint_lo fun x hx ↦ hge x ⟨hx.1, by linarith [hx.2]⟩
        have h2 := intervalIntegral.integral_mono_on (a := r i) (b := r i + δ) (by linarith)
          intervalIntegrable_const hint_hi fun x hx ↦ hge x ⟨by linarith [hx.1], hx.2⟩
        simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h1 h2
        rw [← hftc_lo] at h1; rw [← hftc_hi] at h2; exact ⟨by linarith, by linarith⟩
      · have hle : ∀ x ∈ Set.Icc (r i - δ) (r i + δ), P'.eval x ≤ P'.eval (r i) / 2 := fun x hx ↦ by
          have hb := hδ_deriv_bd i x hx; rw [abs_of_neg hneg, abs_lt] at hb; linarith
        have h1 := intervalIntegral.integral_mono_on (a := r i - δ) (b := r i) (by linarith)
          hint_lo intervalIntegrable_const fun x hx ↦ hle x ⟨hx.1, by linarith [hx.2]⟩
        have h2 := intervalIntegral.integral_mono_on (a := r i) (b := r i + δ) (by linarith)
          hint_hi intervalIntegrable_const fun x hx ↦ hle x ⟨by linarith [hx.1], hx.2⟩
        simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h1 h2
        rw [← hftc_lo] at h1; rw [← hftc_hi] at h2; exact ⟨by linarith, by linarith⟩
  obtain ⟨w_card, hw_card, hcard⟩ :=
    regularizedAveragedFunc_pos_zeros_card_le_of_small_w hg_le hP_ne
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := regularizedAveragedFunc_iteratedDeriv_converges hg_le hrmin hRmax 0
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := regularizedAveragedFunc_iteratedDeriv_converges hg_le hrmin hRmax 1
  let mf' : ℝ := Finset.univ.inf' huniv fun i ↦ |(averagedPoly f g).derivative.eval (r i)|
  have hmf' : 0 < mf' := (Finset.lt_inf'_iff huniv).mpr fun i _ ↦ abs_pos.mpr (hf' i)
  let w₀ : ℝ := min (min rmin w_card) (min (Real.sqrt ((mf' / 2 * δ) / (2 * (C₀ + 1))))
    (Real.sqrt ((mf' / 4) / (2 * (C₁ + 1)))))
  have hw₀ : 0 < w₀ := lt_min (lt_min hrmin hw_card)
    (lt_min (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)))
  refine ⟨f, g.coeff 1, g.coeff 0, hf_deg, hk₁_ne, ?_⟩
  dsimp only; rw [← hg_eq]; refine ⟨hg_deg, w₀, hw₀, fun w hw ↦ ?_⟩
  have hw_rmin : w ∈ Set.Ioo 0 rmin :=
    ⟨hw.1, hw.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hw_card' : w ∈ Set.Ioo 0 w_card :=
    ⟨hw.1, hw.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hC₀_err : C₀ * w ^ 2 < (mf' / 2) * δ := by
    have hsq := pow_lt_pow_left₀ (hw.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      hw.1.le (by norm_num : 2 ≠ 0)
    rw [Real.sq_sqrt (by positivity)] at hsq
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (C₀ + 1))).mp hsq
    nlinarith only [h1, hC₀_nn, sq_nonneg w, hmf', hδ]
  have hC₁_err : C₁ * w ^ 2 < mf' / 4 := by
    have hsq := pow_lt_pow_left₀ (hw.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      hw.1.le (by norm_num : 2 ≠ 0)
    rw [Real.sq_sqrt (by positivity)] at hsq
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (C₁ + 1))).mp hsq
    nlinarith only [h1, hC₁_nn, sq_nonneg w, hmf']
  have hex_rw : ∀ i : Fin N, ∃ r_w ∈ Set.Ioo (r i - δ) (r i + δ),
      regularizedAveragedFunc f g w r_w = 0 ∧
      HasDerivAt (regularizedAveragedFunc f g w) (deriv (regularizedAveragedFunc f g w) r_w) r_w ∧
      deriv (regularizedAveragedFunc f g w) r_w ≠ 0 := fun i ↦ by
    have hmf'_i : mf' ≤ |(averagedPoly f g).derivative.eval (r i)| :=
      Finset.inf'_le _ (Finset.mem_univ i)
    have hlo_err : |regularizedAveragedFunc f g w (r i - δ) - averagedFunc f g (r i - δ)| ≤
        C₀ * w ^ 2 := by
      simpa only [iteratedDeriv_zero] using
        hC₀ w hw_rmin (r i - δ) (hδ_box i ⟨by linarith, by linarith⟩)
    have hhi_err : |regularizedAveragedFunc f g w (r i + δ) - averagedFunc f g (r i + δ)| ≤
        C₀ * w ^ 2 := by
      simpa only [iteratedDeriv_zero] using
        hC₀ w hw_rmin (r i + δ) (hδ_box i ⟨by linarith, by linarith⟩)
    have hF_c : ContinuousOn (regularizedAveragedFunc f g w) (Set.Icc (r i - δ) (r i + δ)) :=
      (continuous_regularizedAveragedFunc f g hw.1).continuousOn
    obtain ⟨rw_i, hrw_mem, hrw_eq⟩ : ∃ rw_i ∈ Set.Ioo (r i - δ) (r i + δ),
        regularizedAveragedFunc f g w rw_i = 0 := by
      rcases lt_or_gt_of_ne (hf' i) with hneg | hpos
      · have he := (hF₀_ends i).2 hneg
        have habs_f : |(averagedPoly f g).derivative.eval (r i)| =
            -(averagedPoly f g).derivative.eval (r i) := abs_of_neg hneg
        have hhalf : mf' / 2 * δ ≤
            -((averagedPoly f g).derivative.eval (r i)) / 2 * δ := by
          rw [← habs_f]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmf'_i two_pos.le) hδ.le
        have hlo_pos : 0 < regularizedAveragedFunc f g w (r i - δ) := by
          linarith [(abs_le.mp hlo_err).1, he.1, hC₀_err, hhalf]
        have hhi_neg : regularizedAveragedFunc f g w (r i + δ) < 0 := by
          linarith [(abs_le.mp hhi_err).2, he.2, hC₀_err, hhalf]
        exact intermediate_value_Ioo' (by linarith) hF_c ⟨hhi_neg, hlo_pos⟩
      · have he := (hF₀_ends i).1 hpos
        have habs_f : |(averagedPoly f g).derivative.eval (r i)| =
            (averagedPoly f g).derivative.eval (r i) := abs_of_pos hpos
        have hhalf : mf' / 2 * δ ≤ (averagedPoly f g).derivative.eval (r i) / 2 * δ := by
          rw [← habs_f]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmf'_i two_pos.le) hδ.le
        have hlo_neg : regularizedAveragedFunc f g w (r i - δ) < 0 := by
          linarith [(abs_le.mp hlo_err).2, he.1, hC₀_err, hhalf]
        have hhi_pos : 0 < regularizedAveragedFunc f g w (r i + δ) := by
          linarith [(abs_le.mp hhi_err).1, he.2, hC₀_err, hhalf]
        exact intermediate_value_Ioo (by linarith) hF_c ⟨hlo_neg, hhi_pos⟩
    have hrw_box := hδ_box i (Set.Ioo_subset_Icc_self hrw_mem)
    have hwr : w < rw_i := hw_rmin.2.trans (by linarith [hrw_box.1, hrmin])
    have hd1 : |deriv (regularizedAveragedFunc f g w) rw_i - deriv (averagedFunc f g) rw_i| ≤
        C₁ * w ^ 2 := by
      simpa only [iteratedDeriv_one] using hC₁ w hw_rmin rw_i hrw_box
    have hd_f0 : deriv (averagedFunc f g) rw_i = (averagedPoly f g).derivative.eval rw_i :=
      (hasDerivAt_averagedFunc ((mul_pos two_pos hrmin).trans_le hrw_box.1)).deriv
    have hdb := hδ_deriv_bd i rw_i (Set.Ioo_subset_Icc_self hrw_mem)
    have hne_d : deriv (regularizedAveragedFunc f g w) rw_i ≠ 0 := fun h0 ↦ by
      rw [h0, hd_f0, zero_sub, abs_neg] at hd1
      have htri := abs_sub_abs_le_abs_sub ((averagedPoly f g).derivative.eval (r i))
        ((averagedPoly f g).derivative.eval rw_i)
      rw [abs_sub_comm] at htri; linarith [hdb, hd1, hC₁_err, hmf'_i]
    exact ⟨rw_i, hrw_mem, hrw_eq, hasDerivAt_regularizedAveragedFunc_gt hg_le hw.1 hwr, hne_d⟩
  choose r_w hrw_mem hrw_zero hrw_hd hrw_ne using hex_rw
  have hrw_mono : StrictMono r_w := fun i j hij ↦
    (hrw_mem i).2.trans ((hδ_disj hij).trans (hrw_mem j).1)
  have hrw_pos : ∀ i : Fin N, 0 < r_w i := fun i ↦
    (mul_pos two_pos hrmin).trans_le (hδ_box i (Set.Ioo_subset_Icc_self (hrw_mem i))).1
  obtain ⟨Γ, hΓ_bif, ε₀, hε₀, hΓ_disj⟩ :=
    regularized_bifurcatesFromCenterCircle_of_forall_simple_roots hw.1 hrw_mono.injective
      hrw_pos hrw_zero hrw_hd hrw_ne
  classical
  let S : Set ℝ := {x : ℝ | 0 < x ∧ regularizedAveragedFunc f g w x = 0}
  have hS_fin : S.Finite := (hcard w hw_card').1
  have hS_eq : Set.range r_w = S := by
    let Rfin : Finset ℝ := (Finset.univ : Finset (Fin N)).image r_w
    have hRfin_sub : Rfin ⊆ hS_fin.toFinset := fun x hx ↦ by
      rw [Finset.mem_image] at hx; rcases hx with ⟨i, _, rfl⟩
      exact hS_fin.mem_toFinset.mpr ⟨hrw_pos i, hrw_zero i⟩
    have hRfin_card : Rfin.card = N := by
      rw [Finset.card_image_of_injective _ hrw_mono.injective, Finset.card_fin]
    have hSfin_card : hS_fin.toFinset.card ≤ N := by
      have hcard_coe : hS_fin.toFinset.card = Nat.card S := by
        rw [← Fintype.card_coe hS_fin.toFinset, ← Nat.card_eq_fintype_card]
        exact Nat.card_congr ⟨fun x ↦ ⟨x.1, hS_fin.mem_toFinset.mp x.2⟩,
          fun x ↦ ⟨x.1, hS_fin.mem_toFinset.mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [hcard_coe]
      exact (hcard w hw_card').2.trans (by omega)
    have hfs := Finset.eq_of_subset_of_card_le hRfin_sub (hSfin_card.trans hRfin_card.symm.le)
    ext x
    rw [show x ∈ Set.range r_w ↔ x ∈ Rfin by simp [Rfin], hfs, hS_fin.mem_toFinset]
  have hN_pos' : (Finset.univ : Finset (Fin N)).Nonempty := huniv
  have hex_ε : ∀ i : Fin N, ∃ εi > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < εi →
      IsRegularizedLimitCycle f g w ε (Γ i ε) ∧
        ∀ p ∈ Γ i ε, |Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - r_w i| < 1 := fun i ↦ hΓ_bif i 1 zero_lt_one
  choose εi hεi_pos hεi_spec using hex_ε
  let ε_lc := Finset.univ.inf' hN_pos' εi
  refine ⟨N, r_w, Γ, hN, hrw_mono, hrw_pos, hΓ_bif,
    fun r' hr' ⟨Γ', hΓ'⟩ ↦ hS_eq ▸ ⟨hr', regularized_bifurcation_radius_root hw.1 hr' hΓ'⟩,
    min ε₀ ε_lc, lt_min hε₀ ((Finset.lt_inf'_iff hN_pos').mpr fun i _ ↦ hεi_pos i),
    fun ε hε_ne hε ↦ ⟨fun i ↦ (hεi_spec i ε hε_ne ((lt_of_lt_of_le hε (min_le_right _ _)).trans_le
      (Finset.inf'_le εi (Finset.mem_univ i)))).1,
      hΓ_disj ε hε_ne (lt_of_lt_of_le hε (min_le_left _ _))⟩⟩

/-! ### 2. Fixed-$w$ Counterexample to Unqualified Theorem 1 (`w = 1`, `deg f = 2`) -/

/-- **Counterexample to Theorem 1 (`\label{martins-mereu}`, `main.tex:99-101`) at fixed $w > 0$**:
Taking $w = 1$, $f_{\mathrm{ce}}(x) = (-10\pi - \frac{1}{2}) + 8 x^2$ ($\deg f_{\mathrm{ce}} = 2$),
and $g_{\mathrm{ce}}(x) = x + 10\pi$ ($\deg g_{\mathrm{ce}} = 1$), the regularized system
`\eqref{miranda-syst2}` admits $3 > \lfloor 2/2 \rfloor + 1 = 2$ pairwise disjoint limit-cycle
families bifurcating from center circles as $\varepsilon \to 0$, showing that a small-$w$
hypothesis (`0 < w < w₀`) is essential in Theorem 1 for `\eqref{miranda-syst2}`. -/
theorem erratum_martins_mereu_fixed_w_counterexample :
    ceF.natDegree = 2 ∧
    ceG.natDegree = 1 ∧
    ∃ (r : Fin 3 → ℝ) (Γ : Fin 3 → ℝ → Set (ℝ × ℝ)),
      StrictMono r ∧
      (∀ i : Fin 3, 0 < r i) ∧
      (∀ i : Fin 3, RegularizedBifurcatesFromCenterCircle ceF ceG 1 (r i) (Γ i)) ∧
      ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        (∀ i : Fin 3, IsRegularizedLimitCycle ceF ceG 1 ε (Γ i ε)) ∧
        (∀ i j : Fin 3, i ≠ j → Disjoint (Γ i ε) (Γ j ε)) := by
  obtain ⟨r, f', hr_mono, hr_pos, _, hfa, hd, hf'⟩ := ce_three_simple_pos_roots
  obtain ⟨Γ, hΓ_bif, ε₁, hε₁, hΓ_disj⟩ :=
    regularized_bifurcatesFromCenterCircle_of_forall_simple_roots
      one_pos hr_mono.injective hr_pos hfa hd hf'
  have hex_ε : ∀ i : Fin 3, ∃ εi > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < εi →
      IsRegularizedLimitCycle ceF ceG 1 ε (Γ i ε) ∧
        ∀ p ∈ Γ i ε, |Real.sqrt (p.1 ^ 2 + p.2 ^ 2) - r i| < 1 := fun i ↦ hΓ_bif i 1 zero_lt_one
  choose εi hεi_pos hεi_spec using hex_ε
  let ε_lc := Finset.univ.inf' Finset.univ_nonempty εi
  refine ⟨ceF_natDegree, ceG_natDegree, r, Γ, hr_mono, hr_pos, hΓ_bif,
    min ε₁ ε_lc, lt_min hε₁ ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hεi_pos i),
    fun ε hε_ne hε ↦ ⟨fun i ↦ (hεi_spec i ε hε_ne ((lt_of_lt_of_le hε (min_le_right _ _)).trans_le
      (Finset.inf'_le εi (Finset.mem_univ i)))).1,
      hΓ_disj ε hε_ne (lt_of_lt_of_le hε (min_le_left _ _))⟩⟩

end Papers.arxiv_2307_09599
