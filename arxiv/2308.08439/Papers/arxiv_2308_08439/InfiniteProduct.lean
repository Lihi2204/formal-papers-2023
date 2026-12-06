module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Biljana Vojvodić, Nebojša Djurić, and
Vladimir Vladičić, "On recovering Dirac operators with two delays", arXiv:2308.08439 (v1),
https://arxiv.org/abs/2308.08439. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import PaperLib.Analysis.Complex.HadamardOrderTwo

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import TauCeti.Analysis.Complex.GrowthOrder.Exponential
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Summability
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.Analysis.Meromorphic.Order

/-!
# Normalized Genus-One Infinite Products, Euler Sine/Cosine Products, and Order-One Rigidity

This module provides reusable analytic infrastructure for Lemma 3.1 of `arXiv:2308.08439v1`
(under standard Lean axioms):

* **Order-one exponential rigidity (`q₂ = 0`)**:
  `eq_zero_of_orderLE_one_canonicalProductGenusOne_fac`
  shows that if an entire function `h'` of growth order at most `1` with `h' 0 = 1` admits a
  genus-one Hadamard factorization `exp (q₂ * z ^ 2 + q₁ * z) * canonicalProductGenusOne h' z`,
  then `q₂ = 0`.
* **Euler infinite products as `tprod`s**: `sin_mul_pi_eq_tprod` and `cos_mul_pi_eq_tprod` express
  `Complex.sin (z * Real.pi)` and `Complex.cos (z * Real.pi)` as unconditionally convergent
  genus-one Weierstrass products over `{n : ℤ // n ≠ 0}` and `ℤ`.
* **Perturbed normalized genus-one products**: `multipliable_normProdFactor`,
  `hasProdLocallyUniformlyOn_normProdFactor`, `differentiable_tprod_normProdFactor`,
  `orderLE_tprod_normProdFactor`, `analyticOrderNatAt_tprod_normProdFactor`, and asymptotic ratio
  limits along rays and real lattice sequences for $\ell^2$-perturbed zero sequences.
-/

public section

noncomputable section

open Complex Filter Metric Bornology Set Topology Asymptotics
open scoped BigOperators

namespace Papers.arxiv_2308_08439

/-! ### 1. Order-One Exponential Rigidity (`q₂ = 0`) -/

private lemma exists_real_avoiding_balls_of_summable' {ι : Type*}
    (c : ι → ℂ) (ε : ι → ℝ) (hε : Summable ε) (R₀ : ℝ) :
    ∃ R : ℝ, max R₀ 0 ≤ R ∧
      R ≤ max R₀ 0 + (2 * (∑' i : ι, max (ε i) 0) + 1) ∧
      ∀ (i : ι) (z : ℂ), ‖z‖ = R → z ∉ Metric.ball (c i) (ε i) := by
  have : Countable ε.support := hε.countable_support
  have hsum_max : Summable (fun i : ι ↦ max (ε i) 0) :=
    hε.norm.of_nonneg_of_le (fun _ ↦ le_max_right _ _) fun i ↦
      max_le (le_abs_self _) (abs_nonneg _)
  set M : ℝ := ∑' i : ι, max (ε i) 0
  have hM_nn : 0 ≤ M := tsum_nonneg fun _ ↦ le_max_right _ _
  set L : ℝ := 2 * M + 1
  have hL_pos : 0 < L := by positivity
  set R₁ : ℝ := max R₀ 0
  have hmeas : ¬ (Set.Icc R₁ (R₁ + L) ⊆
      ⋃ i : ε.support, Set.Ioo (‖c i‖ - max (ε i) 0) (‖c i‖ + max (ε i) 0)) := by
    intro hsub
    have hvol := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
    rw [Real.volume_Icc, add_sub_cancel_left] at hvol
    have hunion : MeasureTheory.volume
        (⋃ i : ε.support, Set.Ioo (‖c i‖ - max (ε i) 0) (‖c i‖ + max (ε i) 0)) ≤
        ∑' i : ε.support, ENNReal.ofReal (2 * max (ε i) 0) := by
      refine (MeasureTheory.measure_iUnion_le _).trans (tsum_le_tsum fun i ↦ ?_)
      rw [Real.volume_Ioo]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    have htsum_eq :
        ∑' i : ε.support, ENNReal.ofReal (2 * max (ε i) 0) = ENNReal.ofReal (2 * M) := by
      have hsum_pos : Summable (fun i : ι ↦ 2 * max (ε i) 0) := hsum_max.mul_left 2
      have hsup : ∑' i : ε.support, (2 * max (ε (i : ι)) 0) = ∑' i : ι, (2 * max (ε i) 0) := by
        refine tsum_subtype_eq_of_support_subset (f := fun i ↦ 2 * max (ε i) 0) (s := ε.support)
          fun i hi ↦ ?_
        by_contra hi0
        rw [Function.mem_support, not_not] at hi0
        exact hi (by simp [hi0])
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg zero_le_two (le_max_right _ _))
          (hsum_pos.subtype (· ∈ ε.support)), hsup, tsum_mul_left]
    have hlt : ENNReal.ofReal (2 * M) < ENNReal.ofReal L :=
      ENNReal.ofReal_lt_ofReal_iff hL_pos |>.mpr (by dsimp [L]; linarith)
    exact lt_irrefl _ ((hvol.trans (hunion.trans_eq htsum_eq)).trans_lt hlt)
  obtain ⟨R, ⟨hR_lo, hR_hi⟩, hR_not⟩ := Set.not_subset.mp hmeas
  refine ⟨R, hR_lo, hR_hi, fun i z hz hzball ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hzball
  have htri : |R - ‖c i‖| ≤ ‖z - c i‖ := hz ▸ abs_norm_sub_norm_le z (c i)
  have hε_pos : 0 < ε i := lt_of_le_of_lt (norm_nonneg _) hzball
  have habs : |R - ‖c i‖| < max (ε i) 0 := by rw [max_eq_left hε_pos.le]; exact htri.trans_lt hzball
  rw [abs_sub_lt_iff] at habs
  exact hR_not (Set.mem_iUnion.mpr ⟨⟨i, Function.mem_support.mpr hε_pos.ne'⟩,
    by linarith, by linarith⟩)

/-- If an entire function `h` with `h 0 = 1` and growth order at most `1` admits a genus-one
Hadamard factorization `h z = exp (q₂ * z ^ 2 + q₁ * z) * canonicalProductGenusOne h z`, then the
quadratic exponent coefficient `q₂` vanishes. -/
theorem eq_zero_of_orderLE_one_canonicalProductGenusOne_fac {h : ℂ → ℂ} {q₁ q₂ : ℂ}
    (hh : Differentiable ℂ h) (hh0 : h 0 = 1) (ho : TauCeti.OrderLE h 1)
    (hfac : ∀ z : ℂ, h z = Complex.exp (q₂ * z ^ 2 + q₁ * z) *
      Complex.canonicalProductGenusOne h z) :
    q₂ = 0 := by
  have hh0_ne : h 0 ≠ 0 := by rw [hh0]; exact one_ne_zero
  set r : ℝ := 5 / 4
  set r' : ℝ := 3 / 2
  set p : ℝ := 13 / 8
  have hsum_r : Summable (fun ρ : (MeromorphicOn.divisor h Set.univ).support ↦
      (MeromorphicOn.divisor h Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r)) := by
    simpa [r] using ho.summable_divisor_mul_norm_rpow hh (p := r) (by norm_num [r])
  have han : AnalyticOnNhd ℂ h Set.univ := fun z _ ↦ hh.analyticAt z
  have hdiv_ge_one (ρ : (MeromorphicOn.divisor h Set.univ).support) :
      (1 : ℝ) ≤ (MeromorphicOn.divisor h Set.univ ρ : ℝ) := by
    have hpos : 0 < MeromorphicOn.divisor h Set.univ ρ := by
      rw [MeromorphicOn.divisor_eq_analyticOrderNatAt han.meromorphicOn
        (hh.analyticAt ρ) (mem_univ (ρ : ℂ))]
      have hne : MeromorphicOn.divisor h Set.univ ρ ≠ 0 := ρ.2
      rw [MeromorphicOn.divisor_eq_analyticOrderNatAt han.meromorphicOn
        (hh.analyticAt ρ) (mem_univ (ρ : ℂ))] at hne
      omega
    exact_mod_cast Int.add_one_le_of_lt hpos
  have hsum_eps : Summable (fun ρ : (MeromorphicOn.divisor h Set.univ).support ↦
      ‖(ρ : ℂ)‖ ^ (-r)) :=
    hsum_r.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun ρ ↦
      le_mul_of_one_le_left (Real.rpow_nonneg (norm_nonneg _) _) (hdiv_ge_one ρ)
  obtain ⟨c, hc_pos, C_P, _, hP_low⟩ :=
    Complex.exists_norm_canonicalProductGenusOne_ge_exp_neg_rpow hh hh0_ne
      (r := r) (r' := r') (by norm_num [r]) (by norm_num [r]) (by norm_num [r, r']) hsum_r
  obtain ⟨C_h, hCh_pos, hCh_O⟩ := (ho.isBigO (by norm_num [p] : (1 : ℝ) < p)).exists_pos
  obtain ⟨L₀, _, hL₀⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hCh_O.bound
  set C_h' : ℝ := max C_h 1
  have hCh'_pos : 0 < C_h' := zero_lt_one.trans_le (le_max_right _ _)
  set M_eps : ℝ := ∑' ρ : (MeromorphicOn.divisor h Set.univ).support, ‖(ρ : ℂ)‖ ^ (-r)
  set K : ℝ := (2 : ℝ) ^ p + C_P * (2 : ℝ) ^ p
  let H : ℂ → ℂ := fun z ↦ q₂ * z ^ 2 + q₁ * z
  have hH_diff : Differentiable ℂ H := by fun_prop
  have hcexp_bound : (fun w ↦ Complex.exp (H w)) =O[cobounded ℂ]
      fun w : ℂ ↦ Real.exp (K * ‖w‖ ^ p) := by
    refine IsBigO.of_bound (C_h' / c) ?_
    filter_upwards [Filter.hasBasis_cobounded_norm.eventually_iff.mpr
      ⟨max L₀ (2 * M_eps + 2), trivial, fun _ hw ↦ hw⟩] with w hw
    have hwL₀ : L₀ ≤ ‖w‖ := (le_max_left L₀ _).trans hw
    have hwM : 2 * M_eps + 2 ≤ ‖w‖ := (le_max_right L₀ _).trans hw
    obtain ⟨R, hR_lo, hR_hi, hR_avoid⟩ := exists_real_avoiding_balls_of_summable'
      (fun ρ : (MeromorphicOn.divisor h Set.univ).support ↦ (ρ : ℂ))
      (fun ρ ↦ ‖(ρ : ℂ)‖ ^ (-r)) hsum_eps (‖w‖ + 1)
    rw [max_eq_left (by positivity : (0 : ℝ) ≤ ‖w‖ + 1)] at hR_lo hR_hi
    rw [show (∑' ρ : (MeromorphicOn.divisor h Set.univ).support,
        max (‖(ρ : ℂ)‖ ^ (-r)) 0) = M_eps from
      tsum_congr fun ρ ↦ max_eq_left (Real.rpow_nonneg (norm_nonneg _) _)] at hR_hi
    have hR_w : ‖w‖ < R := by linarith
    have hR_le_2w : R ≤ 2 * ‖w‖ := by linarith
    have hR_L₀ : L₀ ≤ R := hwL₀.trans hR_w.le
    have hR_pos : 0 < R := (norm_nonneg w).trans_lt hR_w
    have hR_ge1 : 1 ≤ R := by linarith [norm_nonneg w]
    have hsph : ∀ ζ ∈ sphere (0 : ℂ) R,
        ‖Complex.exp (H ζ)‖ ≤ (C_h' / c) * Real.exp (K * ‖w‖ ^ p) := by
      intro ζ hζ
      have hζ_norm : ‖ζ‖ = R := by simpa [mem_sphere_zero_iff_norm] using hζ
      have hPζ : c * Real.exp (-C_P * R ^ r') ≤ ‖Complex.canonicalProductGenusOne h ζ‖ := by
        simpa [hζ_norm] using hP_low ζ (fun ρ ↦ hR_avoid ρ ζ hζ_norm)
      have hPζ_pos : 0 < ‖Complex.canonicalProductGenusOne h ζ‖ :=
        lt_of_lt_of_le (by positivity) hPζ
      have hhζ : ‖h ζ‖ ≤ C_h' * Real.exp (R ^ p) := by
        have hbd : ‖h ζ‖ ≤ C_h * Real.exp (R ^ p) := by
          have h1 := hL₀ (hζ_norm.symm ▸ hR_L₀)
          simpa [Real.norm_eq_abs, Real.abs_exp, hζ_norm] using h1
        exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      have hdiv : ‖Complex.exp (H ζ)‖ =
          ‖h ζ‖ / ‖Complex.canonicalProductGenusOne h ζ‖ :=
        (eq_div_iff hPζ_pos.ne').mpr (by rw [hfac ζ, norm_mul, mul_comm])
      have hRr'p : R ^ r' ≤ R ^ p :=
        Real.rpow_le_rpow_of_exponent_le hR_ge1 (by norm_num [r', p])
      have hRp_2w : R ^ p ≤ 2 ^ p * ‖w‖ ^ p := by
        rw [← Real.mul_rpow zero_le_two (norm_nonneg w)]
        exact Real.rpow_le_rpow hR_pos.le hR_le_2w (by positivity)
      rw [hdiv, div_le_iff₀ hPζ_pos]
      calc ‖h ζ‖ ≤ C_h' * Real.exp (R ^ p) := hhζ
        _ = (C_h' / c) * Real.exp (R ^ p + C_P * R ^ r') *
              (c * Real.exp (-C_P * R ^ r')) := by
            have h1 : Real.exp (R ^ p + C_P * R ^ r') * Real.exp (-C_P * R ^ r') =
                Real.exp (R ^ p) := by rw [← Real.exp_add]; congr 1; ring
            calc C_h' * Real.exp (R ^ p)
                = (C_h' / c) * c * (Real.exp (R ^ p + C_P * R ^ r') *
                    Real.exp (-C_P * R ^ r')) := by rw [div_mul_cancel₀ _ hc_pos.ne', h1]
              _ = (C_h' / c) * Real.exp (R ^ p + C_P * R ^ r') *
                    (c * Real.exp (-C_P * R ^ r')) := by ring
        _ ≤ (C_h' / c) * Real.exp (K * ‖w‖ ^ p) * ‖Complex.canonicalProductGenusOne h ζ‖ := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
              (div_nonneg hCh'_pos.le hc_pos.le)) hPζ (by positivity) (by positivity)
            calc R ^ p + C_P * R ^ r' ≤ R ^ p + C_P * R ^ p := by gcongr
              _ = (1 + C_P) * R ^ p := by ring
              _ ≤ (1 + C_P) * (2 ^ p * ‖w‖ ^ p) := by gcongr
              _ = K * ‖w‖ ^ p := by dsimp [K]; ring
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) R)
      Metric.isBounded_ball ⟨hH_diff.cexp.differentiableOn, hH_diff.cexp.continuous.continuousOn⟩
      (fun ζ hζ ↦ hsph ζ (Metric.frontier_ball_subset_sphere hζ))
      (subset_closure (by simpa [mem_ball] using hR_w))
    simpa only [Real.norm_eq_abs, Real.abs_exp] using hmax
  have hcexp_ord : TauCeti.OrderLE (fun z ↦ Complex.exp (H z)) (7 / 4 : ℝ) := by
    rw [TauCeti.orderLE_def]
    intro A' hA'
    have hpA' : p < A' := by dsimp [p]; linarith
    exact hcexp_bound.trans (TauCeti.isBigO_exp_mul_norm_rpow K hpA')
  obtain ⟨P, hP_deg, hH_eq⟩ := (TauCeti.orderLE_cexp_comp_iff hH_diff).mp hcexp_ord
  have hfloor : ⌊(7 / 4 : ℝ)⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hP_c2 : P.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  let Q : Polynomial ℂ := Polynomial.C q₂ * Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X
  have hQP_eval : Q.eval = P.eval := by
    ext z
    have hz := congrArg (fun f : ℂ → ℂ ↦ f z) hH_eq
    simpa [Q, H] using hz
  have hQP : Q = P := Polynomial.funext fun z ↦ congrArg (fun f : ℂ → ℂ ↦ f z) hQP_eval
  have hQ_c2 : Q.coeff 2 = q₂ := by simp [Q]
  rw [← hQ_c2, hQP, hP_c2]

/-! ### 2. Normalized Genus-One Factor Products and Euler Sine / Cosine Products -/

/-- The normalized genus-one factor `((λᵢ - z) / cᵢ) * exp (z / cᵢ)`. -/
def normProdFactor {ι : Type*} (lamSeq : ι → ℂ) (c : ι → ℝ) (i : ι) (z : ℂ) : ℂ :=
  ((lamSeq i - z) / (c i : ℂ)) * Complex.exp (z / (c i : ℂ))

theorem normProdFactor_def {ι : Type*} (lamSeq : ι → ℂ) (c : ι → ℝ) (i : ι) (z : ℂ) :
    normProdFactor lamSeq c i z =
      ((lamSeq i - z) / (c i : ℂ)) * Complex.exp (z / (c i : ℂ)) := by
  rfl

private lemma differentiable_normProdFactor {ι : Type*} (lamSeq : ι → ℂ) (c : ι → ℝ) (i : ι) :
    Differentiable ℂ (normProdFactor lamSeq c i) := by
  unfold normProdFactor
  fun_prop

private lemma normProdFactor_sub_one_eq {ι : Type*} (lamSeq : ι → ℂ) (c : ι → ℝ)
    (hc : ∀ i, c i ≠ 0) (i : ι) (z : ℂ) :
    normProdFactor lamSeq c i z - 1 =
      (Complex.weierstrassFactor 1 (z / (c i : ℂ)) - 1) +
        ((lamSeq i - (c i : ℂ)) / (c i : ℂ)) * Complex.exp (z / (c i : ℂ)) := by
  have hci : (c i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hc i)
  rw [normProdFactor_def, Complex.weierstrassFactor_one_left]
  field_simp [hci]
  ring

private lemma summable_norm_mul_inv_of_summable_sq {ι : Type*} {a b : ι → ℝ}
    (ha : Summable (fun i ↦ a i ^ 2)) (hb : Summable (fun i ↦ b i ^ 2)) :
    Summable (fun i ↦ |a i * b i|) := by
  have hdom : Summable (fun i ↦ (a i ^ 2 + b i ^ 2) / 2) := (ha.add hb).div_const 2
  refine hdom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun i ↦ ?_
  have h1 : |a i * b i| = |a i| * |b i| := abs_mul _ _
  have h2 := two_mul_le_add_sq |a i| |b i|
  rw [sq_abs, sq_abs] at h2
  linarith

private lemma eventually_norm_normProdFactor_sub_one_le {ι : Type*} (lamSeq : ι → ℂ)
    (c : ι → ℝ) (hc : ∀ i, c i ≠ 0)
    (hc_inv_sq : Summable (fun i ↦ (c i)⁻¹ ^ 2)) (R : ℝ) :
    ∀ᶠ i : ι in cofinite, ∀ z ∈ closedBall (0 : ℂ) R,
      ‖normProdFactor lamSeq c i z - 1‖ ≤
        (max R 0) ^ 2 * (c i)⁻¹ ^ 2 +
          Real.exp 1 * (‖lamSeq i - (c i : ℂ)‖ * |(c i)⁻¹|) := by
  have h_tend : Tendsto (fun i : ι ↦ (c i)⁻¹ ^ 2) cofinite (nhds 0) :=
    hc_inv_sq.tendsto_cofinite_zero
  set R₀ : ℝ := max R 0
  have hR₀_nn : 0 ≤ R₀ := le_max_right _ _
  have h_ev : ∀ᶠ i : ι in cofinite, R₀ * |(c i)⁻¹| ≤ 1 := by
    have hnorm_tend : Tendsto (fun i : ι ↦ |(c i)⁻¹|) cofinite (nhds 0) := by
      have h1 : Tendsto (fun i : ι ↦ ‖(c i)⁻¹‖) cofinite (nhds 0) := by
        have hsq : Tendsto (fun i : ι ↦ |(c i)⁻¹| ^ 2) cofinite (nhds 0) := by
          simpa [sq_abs] using h_tend
        have hsqrt : Tendsto (fun i : ι ↦ Real.sqrt (|(c i)⁻¹| ^ 2)) cofinite (nhds 0) := by
          rw [← Real.sqrt_zero]
          exact (Real.continuous_sqrt.tendsto 0).comp hsq
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hsqrt
        simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
      simpa [Real.norm_eq_abs] using h1
    have hmul0 : Tendsto (fun i : ι ↦ R₀ * |(c i)⁻¹|) cofinite (nhds 0) := by
      simpa using hnorm_tend.const_mul R₀
    exact hmul0.eventually_le_const (by positivity : (0 : ℝ) < 1)
  filter_upwards [h_ev] with i hi z hz
  have hzR₀ : ‖z‖ ≤ R₀ := (mem_closedBall_zero_iff.mp hz).trans (le_max_left _ _)
  have hw_le : ‖z / (c i : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv, ← abs_inv]
    exact (mul_le_mul_of_nonneg_right hzR₀ (abs_nonneg _)).trans hi
  have hE1 : ‖Complex.weierstrassFactor 1 (z / (c i : ℂ)) - 1‖ ≤ R₀ ^ 2 * (c i)⁻¹ ^ 2 := by
    have h1 := Complex.norm_weierstrassFactor_sub_one_le 1 hw_le
    simp only [Nat.reduceAdd] at h1
    have h2 : ‖z / (c i : ℂ)‖ ^ 2 ≤ R₀ ^ 2 * (c i)⁻¹ ^ 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv, mul_pow, ← abs_inv,
        sq_abs]
      gcongr
    exact h1.trans h2
  have hcexp : ‖Complex.exp (z / (c i : ℂ))‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hw_le)
  have hrem : ‖((lamSeq i - (c i : ℂ)) / (c i : ℂ)) * Complex.exp (z / (c i : ℂ))‖ ≤
      Real.exp 1 * (‖lamSeq i - (c i : ℂ)‖ * |(c i)⁻¹|) := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv, ← abs_inv,
      mul_comm (‖lamSeq i - (c i : ℂ)‖ * |(c i)⁻¹|) ‖Complex.exp _‖]
    exact mul_le_mul_of_nonneg_right hcexp (by positivity)
  rw [normProdFactor_sub_one_eq lamSeq c hc i z]
  exact (norm_add_le _ _).trans (add_le_add hE1 hrem)

/-- For any nonzero real sequence `c` with `∑ cᵢ⁻² < ∞` and any complex perturbation `lamSeq` with
`∑ ‖lamSeq i - c i‖² < ∞`, the normalized product `∏' i, ((lamSeq i - z) / c i) * exp (z / c i)`
converges unconditionally at every `z : ℂ`. -/
theorem multipliable_normProdFactor {ι : Type*} (lamSeq : ι → ℂ) (c : ι → ℝ)
    (hc : ∀ i, c i ≠ 0) (hc_inv_sq : Summable (fun i ↦ (c i)⁻¹ ^ 2))
    (hdiff_sq : Summable (fun i ↦ ‖lamSeq i - (c i : ℂ)‖ ^ 2)) (z : ℂ) :
    Multipliable (fun i : ι ↦ normProdFactor lamSeq c i z) := by
  have hsum_rem : Summable (fun i : ι ↦ ‖lamSeq i - (c i : ℂ)‖ * |(c i)⁻¹|) := by
    simpa [abs_of_nonneg (norm_nonneg _), abs_mul, abs_abs] using
      summable_norm_mul_inv_of_summable_sq hdiff_sq hc_inv_sq
  have hu : Summable (fun i : ι ↦ (max ‖z‖ 0) ^ 2 * (c i)⁻¹ ^ 2 +
      Real.exp 1 * (‖lamSeq i - (c i : ℂ)‖ * |(c i)⁻¹|)) :=
    (hc_inv_sq.mul_left _).add (hsum_rem.mul_left _)
  have hsum_norm : Summable (fun i : ι ↦ ‖normProdFactor lamSeq c i z - 1‖) := by
    refine hu.of_norm_bounded_eventually ?_
    filter_upwards [eventually_norm_normProdFactor_sub_one_le lamSeq c hc hc_inv_sq ‖z‖] with i hi
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      hi z (mem_closedBall_zero_iff.mpr le_rfl)
  simpa only [add_sub_cancel] using multipliable_one_add_of_summable hsum_norm

/-- Under `∑ cᵢ⁻² < ∞` and `∑ ‖lamSeq i - c i‖² < ∞`, the normalized infinite product converges
locally uniformly on every open disk `ball 0 R`. -/
theorem hasProdLocallyUniformlyOn_normProdFactor {ι : Type*} (lamSeq : ι → ℂ) (c : ι → ℝ)
    (hc : ∀ i, c i ≠ 0) (hc_inv_sq : Summable (fun i ↦ (c i)⁻¹ ^ 2))
    (hdiff_sq : Summable (fun i ↦ ‖lamSeq i - (c i : ℂ)‖ ^ 2)) (R : ℝ) :
    HasProdLocallyUniformlyOn (normProdFactor lamSeq c)
      (fun z ↦ ∏' i : ι, normProdFactor lamSeq c i z) (ball (0 : ℂ) R) := by
  have hsum_rem : Summable (fun i : ι ↦ ‖lamSeq i - (c i : ℂ)‖ * |(c i)⁻¹|) := by
    simpa [abs_of_nonneg (norm_nonneg _), abs_mul, abs_abs] using
      summable_norm_mul_inv_of_summable_sq hdiff_sq hc_inv_sq
  have hu : Summable (fun i : ι ↦ (max R 0) ^ 2 * (c i)⁻¹ ^ 2 +
      Real.exp 1 * (‖lamSeq i - (c i : ℂ)‖ * |(c i)⁻¹|)) :=
    (hc_inv_sq.mul_left _).add (hsum_rem.mul_left _)
  have hbd := eventually_norm_normProdFactor_sub_one_le lamSeq c hc hc_inv_sq R
  have hprod := Summable.hasProdLocallyUniformlyOn_one_add isOpen_ball hu
    (hbd.mono fun _ h z hz ↦ h z (ball_subset_closedBall hz))
    (fun i ↦ ((differentiable_normProdFactor lamSeq c i).continuous.sub
      continuous_const).continuousOn)
  have h1 : (fun i z ↦ 1 + (normProdFactor lamSeq c i z - 1)) = normProdFactor lamSeq c := by
    ext i z; ring
  have h2 : (fun z ↦ ∏' i : ι, (1 + (normProdFactor lamSeq c i z - 1))) =
      fun z ↦ ∏' i : ι, normProdFactor lamSeq c i z := by
    funext z; exact tprod_congr fun i ↦ by ring
  rwa [h1, h2] at hprod

/-- The normalized infinite product `z ↦ ∏' i, normProdFactor lamSeq c i z` is entire. -/
theorem differentiable_tprod_normProdFactor {ι : Type*} (lamSeq : ι → ℂ) (c : ι → ℝ)
    (hc : ∀ i, c i ≠ 0) (hc_inv_sq : Summable (fun i ↦ (c i)⁻¹ ^ 2))
    (hdiff_sq : Summable (fun i ↦ ‖lamSeq i - (c i : ℂ)‖ ^ 2)) :
    Differentiable ℂ (fun z ↦ ∏' i : ι, normProdFactor lamSeq c i z) := fun z ↦
  (TendstoLocallyUniformlyOn.differentiableOn
    (hasProdLocallyUniformlyOn_normProdFactor lamSeq c hc hc_inv_sq hdiff_sq (‖z‖ + 1))
    (Eventually.of_forall fun _ ↦
      (Differentiable.fun_finsetProd fun i _ ↦
        differentiable_normProdFactor lamSeq c i).differentiableOn)
    isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (by simp [mem_ball]))

private lemma norm_normProdFactor_le_exp_rpow {ι : Type*} (lamSeq : ι → ℂ) (c : ι → ℝ)
    (hc : ∀ i, c i ≠ 0) (i : ι) (z : ℂ) :
    ‖normProdFactor lamSeq c i z‖ ≤
      Real.exp (3 * |(c i)⁻¹| ^ (3 / 2 : ℝ) * ‖z‖ ^ (3 / 2 : ℝ) +
        Real.exp 1 * (‖lamSeq i - (c i : ℂ)‖ * |(c i)⁻¹|)) := by
  set w : ℂ := z / (c i : ℂ)
  set eps : ℝ := ‖lamSeq i - (c i : ℂ)‖ * |(c i)⁻¹|
  have hw_eq : ‖w‖ = |(c i)⁻¹| * ‖z‖ := by
    simp [w, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv, mul_comm]
  have hw_rpow : ‖w‖ ^ (3 / 2 : ℝ) = |(c i)⁻¹| ^ (3 / 2 : ℝ) * ‖z‖ ^ (3 / 2 : ℝ) := by
    rw [hw_eq, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
  have hsplit : normProdFactor lamSeq c i z =
      Complex.weierstrassFactor 1 w +
        ((lamSeq i - (c i : ℂ)) / (c i : ℂ)) * Complex.exp w := by
    have := normProdFactor_sub_one_eq lamSeq c hc i z
    calc normProdFactor lamSeq c i z = (normProdFactor lamSeq c i z - 1) + 1 := by ring
      _ = Complex.weierstrassFactor 1 w +
            ((lamSeq i - (c i : ℂ)) / (c i : ℂ)) * Complex.exp w := by
          rw [this]; ring
  have heps_nn : 0 ≤ eps := by positivity
  by_cases hw1 : ‖w‖ ≤ 1
  · have hE1 : ‖Complex.weierstrassFactor 1 w‖ ≤ 1 + ‖w‖ ^ (3 / 2 : ℝ) := by
      have hsub := Complex.norm_weierstrassFactor_sub_one_le 1 hw1
      simp only [Nat.reduceAdd] at hsub
      have hpow : ‖w‖ ^ (2 : ℕ) ≤ ‖w‖ ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast ‖w‖ (2 : ℕ)]
        exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hw1 (by norm_num) (by norm_num)
      have h11 : (‖(1 : ℂ)‖ : ℝ) = 1 := norm_one
      linarith [norm_le_norm_sub_add (Complex.weierstrassFactor 1 w) 1, h11]
    have hrem : ‖((lamSeq i - (c i : ℂ)) / (c i : ℂ)) * Complex.exp w‖ ≤
        Real.exp 1 * eps := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv, ← abs_inv,
        Complex.norm_exp, mul_comm eps]
      have hre : Real.exp w.re ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr ((Complex.re_le_norm w).trans hw1)
      simpa [eps, mul_comm] using mul_le_mul_of_nonneg_left hre heps_nn
    have hsum_le : ‖normProdFactor lamSeq c i z‖ ≤
        1 + (‖w‖ ^ (3 / 2 : ℝ) + Real.exp 1 * eps) := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (by linarith)
    have hexp1 : 1 + (‖w‖ ^ (3 / 2 : ℝ) + Real.exp 1 * eps) ≤
        Real.exp (‖w‖ ^ (3 / 2 : ℝ) + Real.exp 1 * eps) := by
      linarith [Real.add_one_le_exp (‖w‖ ^ (3 / 2 : ℝ) + Real.exp 1 * eps)]
    refine hsum_le.trans (hexp1.trans (Real.exp_le_exp.mpr ?_))
    rw [hw_rpow]
    have : 0 ≤ |(c i)⁻¹| ^ (3 / 2 : ℝ) * ‖z‖ ^ (3 / 2 : ℝ) := by positivity
    linarith
  · have hw1_gt : 1 ≤ ‖w‖ := le_of_not_ge hw1
    have hw_le_rpow : ‖w‖ ≤ ‖w‖ ^ (3 / 2 : ℝ) := by
      calc ‖w‖ = ‖w‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ‖w‖ ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hw1_gt (by norm_num)
    have hE1 : ‖Complex.weierstrassFactor 1 w‖ ≤ Real.exp (3 * ‖w‖ ^ (3 / 2 : ℝ)) :=
      (Complex.norm_weierstrassFactor_one_le_exp w).trans
        (Real.exp_le_exp.mpr (by linarith))
    have hrem : ‖((lamSeq i - (c i : ℂ)) / (c i : ℂ)) * Complex.exp w‖ ≤
        eps * Real.exp (3 * ‖w‖ ^ (3 / 2 : ℝ)) := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv, ← abs_inv,
        Complex.norm_exp]
      have hre : Real.exp w.re ≤ Real.exp (3 * ‖w‖ ^ (3 / 2 : ℝ)) :=
        Real.exp_le_exp.mpr ((Complex.re_le_norm w).trans (by linarith))
      simpa [eps] using mul_le_mul_of_nonneg_left hre heps_nn
    have hprod_le : ‖normProdFactor lamSeq c i z‖ ≤
        (1 + eps) * Real.exp (3 * ‖w‖ ^ (3 / 2 : ℝ)) := by
      rw [hsplit]
      calc ‖Complex.weierstrassFactor 1 w +
              ((lamSeq i - (c i : ℂ)) / (c i : ℂ)) * Complex.exp w‖
          ≤ ‖Complex.weierstrassFactor 1 w‖ +
              ‖((lamSeq i - (c i : ℂ)) / (c i : ℂ)) * Complex.exp w‖ := norm_add_le _ _
        _ ≤ Real.exp (3 * ‖w‖ ^ (3 / 2 : ℝ)) + eps * Real.exp (3 * ‖w‖ ^ (3 / 2 : ℝ)) :=
            add_le_add hE1 hrem
        _ = (1 + eps) * Real.exp (3 * ‖w‖ ^ (3 / 2 : ℝ)) := by ring
    have h1_eps : 1 + eps ≤ Real.exp (Real.exp 1 * eps) := by
      have hexp : 1 + eps ≤ Real.exp eps := by linarith [Real.add_one_le_exp eps]
      have h1e : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact hexp.trans (Real.exp_le_exp.mpr (by nlinarith))
    calc ‖normProdFactor lamSeq c i z‖
        ≤ Real.exp (Real.exp 1 * eps) * Real.exp (3 * ‖w‖ ^ (3 / 2 : ℝ)) :=
          hprod_le.trans (mul_le_mul_of_nonneg_right h1_eps (Real.exp_pos _).le)
      _ = Real.exp (3 * |(c i)⁻¹| ^ (3 / 2 : ℝ) * ‖z‖ ^ (3 / 2 : ℝ) +
            Real.exp 1 * eps) := by rw [← Real.exp_add, hw_rpow]; congr 1; ring

/-- If additionally `∑ |cᵢ⁻¹| ^ (3/2) < ∞`, the normalized infinite product has growth order at
most `3/2`. -/
theorem orderLE_tprod_normProdFactor {ι : Type*} (lamSeq : ι → ℂ) (c : ι → ℝ)
    (hc : ∀ i, c i ≠ 0) (hc_inv_sq : Summable (fun i ↦ (c i)⁻¹ ^ 2))
    (hc_inv_rpow : Summable (fun i ↦ |(c i)⁻¹| ^ (3 / 2 : ℝ)))
    (hdiff_sq : Summable (fun i ↦ ‖lamSeq i - (c i : ℂ)‖ ^ 2)) :
    TauCeti.OrderLE (fun z ↦ ∏' i : ι, normProdFactor lamSeq c i z) (3 / 2 : ℝ) := by
  have hsum_rem : Summable (fun i : ι ↦ ‖lamSeq i - (c i : ℂ)‖ * |(c i)⁻¹|) := by
    simpa [abs_of_nonneg (norm_nonneg _), abs_mul, abs_abs] using
      summable_norm_mul_inv_of_summable_sq hdiff_sq hc_inv_sq
  set K : ℝ := 3 * ∑' i : ι, |(c i)⁻¹| ^ (3 / 2 : ℝ)
  set M : ℝ := Real.exp (Real.exp 1 * ∑' i : ι, ‖lamSeq i - (c i : ℂ)‖ * |(c i)⁻¹|)
  have hbd : ∀ z : ℂ, ‖∏' i : ι, normProdFactor lamSeq c i z‖ ≤
      M * Real.exp (K * ‖z‖ ^ (3 / 2 : ℝ)) := by
    intro z
    have hm := multipliable_normProdFactor lamSeq c hc hc_inv_sq hdiff_sq z
    have hterm_sum : Summable (fun i : ι ↦
        3 * |(c i)⁻¹| ^ (3 / 2 : ℝ) * ‖z‖ ^ (3 / 2 : ℝ) +
          Real.exp 1 * (‖lamSeq i - (c i : ℂ)‖ * |(c i)⁻¹|)) :=
      ((hc_inv_rpow.mul_left 3).mul_right _).add (hsum_rem.mul_left _)
    have hfin : ∀ s : Finset ι,
        ‖∏ i ∈ s, normProdFactor lamSeq c i z‖ ≤ M * Real.exp (K * ‖z‖ ^ (3 / 2 : ℝ)) := by
      intro s
      rw [norm_prod]
      have h1 : ∏ i ∈ s, ‖normProdFactor lamSeq c i z‖ ≤
          ∏ i ∈ s, Real.exp (3 * |(c i)⁻¹| ^ (3 / 2 : ℝ) * ‖z‖ ^ (3 / 2 : ℝ) +
            Real.exp 1 * (‖lamSeq i - (c i : ℂ)‖ * |(c i)⁻¹|)) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          (fun i _ ↦ norm_normProdFactor_le_exp_rpow lamSeq c hc i z)
      rw [← Real.exp_sum] at h1
      have hsum_le : ∑ i ∈ s, (3 * |(c i)⁻¹| ^ (3 / 2 : ℝ) * ‖z‖ ^ (3 / 2 : ℝ) +
            Real.exp 1 * (‖lamSeq i - (c i : ℂ)‖ * |(c i)⁻¹|)) ≤
          K * ‖z‖ ^ (3 / 2 : ℝ) +
            Real.exp 1 * ∑' i : ι, ‖lamSeq i - (c i : ℂ)‖ * |(c i)⁻¹| := by
        have hs_le := hterm_sum.sum_le_tsum s fun i _ ↦ by positivity
        refine hs_le.trans_eq ?_
        rw [((hc_inv_rpow.mul_left 3).mul_right _).tsum_add (hsum_rem.mul_left _),
          tsum_mul_right, tsum_mul_left, tsum_mul_left]
      exact h1.trans ((Real.exp_le_exp.mpr hsum_le).trans_eq (by rw [Real.exp_add, mul_comm]))
    exact le_of_tendsto hm.hasProd.norm (Eventually.of_forall hfin)
  rw [TauCeti.orderLE_def]
  intro A hA
  have hO1 : (fun z : ℂ ↦ ∏' i : ι, normProdFactor lamSeq c i z) =O[cobounded ℂ]
      fun z : ℂ ↦ Real.exp (K * ‖z‖ ^ (3 / 2 : ℝ)) :=
    IsBigO.of_bound M (Eventually.of_forall fun z ↦ by
      simpa [Real.norm_eq_abs, Real.abs_exp] using hbd z)
  exact hO1.trans (TauCeti.isBigO_exp_mul_norm_rpow K hA)

private lemma tprod_normProdFactor_eq_prod_mul_tprod {ι : Type*}
    (lamSeq : ι → ℂ) (c : ι → ℝ) (hc : ∀ i, c i ≠ 0)
    (hc_inv_sq : Summable (fun i ↦ (c i)⁻¹ ^ 2))
    (hdiff_sq : Summable (fun i ↦ ‖lamSeq i - (c i : ℂ)‖ ^ 2))
    (s : Finset ι) (z : ℂ) :
    (∏' i : ι, normProdFactor lamSeq c i z) =
      (∏ i ∈ s, normProdFactor lamSeq c i z) *
        ∏' i : {i : ι // i ∉ s}, normProdFactor lamSeq c i z := by
  have hs : Multipliable (fun x : (s : Set ι) ↦ normProdFactor lamSeq c x.1 z) :=
    (hasProd_fintype _).multipliable
  have hsc : Multipliable (fun x : ↑((s : Set ι)ᶜ) ↦ normProdFactor lamSeq c x.1 z) :=
    multipliable_normProdFactor (fun x : ↑((s : Set ι)ᶜ) ↦ lamSeq x.1)
      (fun x : ↑((s : Set ι)ᶜ) ↦ c x.1) (fun x ↦ hc x.1)
      (hc_inv_sq.subtype _) (hdiff_sq.subtype _) z
  have hsplit :
      (∏' x : (s : Set ι), normProdFactor lamSeq c x.1 z) *
        ∏' x : ↑((s : Set ι)ᶜ), normProdFactor lamSeq c x.1 z =
        ∏' i : ι, normProdFactor lamSeq c i z :=
    Multipliable.tprod_mul_tprod_compl (f := fun i ↦ normProdFactor lamSeq c i z)
      (s := (s : Set ι)) hs hsc
  rw [← hsplit, Finset.tprod_subtype' (s := s) (fun i ↦ normProdFactor lamSeq c i z)]
  congr 1

/-- At any `w : ℂ`, if `s : Finset ι` consists of the indices where `lamSeq i = w`, then the
analytic order of vanishing of `z ↦ ∏' i, normProdFactor lamSeq c i z` at `w` equals `s.card`. -/
theorem analyticOrderNatAt_tprod_normProdFactor {ι : Type*}
    (lamSeq : ι → ℂ) (c : ι → ℝ) (hc : ∀ i, c i ≠ 0)
    (hc_inv_sq : Summable (fun i ↦ (c i)⁻¹ ^ 2))
    (hdiff_sq : Summable (fun i ↦ ‖lamSeq i - (c i : ℂ)‖ ^ 2))
    (w : ℂ) (s : Finset ι) (hs : ∀ i : ι, i ∈ s ↔ lamSeq i = w) :
    analyticOrderNatAt (fun z ↦ ∏' i : ι, normProdFactor lamSeq c i z) w = s.card := by
  classical
  let g_tail : {i : ι // i ∉ s} → ℂ → ℂ :=
    normProdFactor (fun i : {i : ι // i ∉ s} ↦ lamSeq i) (fun i : {i : ι // i ∉ s} ↦ c i)
  let P_tail : ℂ → ℂ := fun z ↦ ∏' i : {i : ι // i ∉ s}, g_tail i z
  have hc_tail : ∀ i : {i : ι // i ∉ s}, c i ≠ 0 := fun i ↦ hc i
  have hc_inv_tail : Summable (fun i : {i : ι // i ∉ s} ↦ (c (i : ι))⁻¹ ^ 2) :=
    hc_inv_sq.subtype _
  have hdiff_tail : Summable (fun i : {i : ι // i ∉ s} ↦ ‖lamSeq (i : ι) - (c (i : ι) : ℂ)‖ ^ 2) :=
    hdiff_sq.subtype _
  have hP_diff : Differentiable ℂ P_tail :=
    differentiable_tprod_normProdFactor (fun i : {i : ι // i ∉ s} ↦ lamSeq i)
      (fun i : {i : ι // i ∉ s} ↦ c i) hc_tail hc_inv_tail hdiff_tail
  have hP_ne : P_tail w ≠ 0 := by
    have hsum_rem : Summable (fun i : {i : ι // i ∉ s} ↦
        ‖lamSeq (i : ι) - (c (i : ι) : ℂ)‖ * |(c (i : ι))⁻¹|) := by
      simpa [abs_of_nonneg (norm_nonneg _), abs_mul, abs_abs] using
        summable_norm_mul_inv_of_summable_sq hdiff_tail hc_inv_tail
    have hu : Summable (fun i : {i : ι // i ∉ s} ↦ (max ‖w‖ 0) ^ 2 * (c (i : ι))⁻¹ ^ 2 +
        Real.exp 1 * (‖lamSeq (i : ι) - (c (i : ι) : ℂ)‖ * |(c (i : ι))⁻¹|)) :=
      (hc_inv_tail.mul_left _).add (hsum_rem.mul_left _)
    have hsum_norm : Summable (fun i : {i : ι // i ∉ s} ↦ ‖g_tail i w - 1‖) := by
      refine hu.of_norm_bounded_eventually ?_
      filter_upwards [eventually_norm_normProdFactor_sub_one_le
        (fun i : {i : ι // i ∉ s} ↦ lamSeq i) (fun i : {i : ι // i ∉ s} ↦ c i)
        hc_tail hc_inv_tail ‖w‖] with i hi
      simpa [g_tail, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
        hi w (mem_closedBall_zero_iff.mpr le_rfl)
    have hne : ∀ i : {i : ι // i ∉ s}, 1 + (g_tail i w - 1) ≠ 0 := by
      intro i
      rw [add_sub_cancel]
      simp only [g_tail, normProdFactor_def, mul_ne_zero_iff, div_ne_zero_iff, sub_ne_zero]
      refine ⟨⟨fun heq ↦ i.2 ((hs i).mpr heq), Complex.ofReal_ne_zero.mpr (hc i)⟩,
        Complex.exp_ne_zero _⟩
    simpa [P_tail] using tprod_one_add_ne_zero_of_summable hne hsum_norm
  have hord_factor : ∀ i ∈ s,
      analyticOrderAt (normProdFactor lamSeq c i) w = 1 := by
    intro i hi
    have hlam : lamSeq i = w := (hs i).mp hi
    have hci : (c i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hc i)
    have hfac_eq : normProdFactor lamSeq c i =
        (fun z ↦ w - z) * (fun z ↦ (c i : ℂ)⁻¹ * Complex.exp (z / (c i : ℂ))) := by
      ext z; simp [normProdFactor_def, hlam, div_eq_mul_inv]; ring
    rw [hfac_eq, analyticOrderAt_mul (by fun_prop) (by fun_prop)]
    have h1 : analyticOrderAt (fun z : ℂ ↦ w - z) w = 1 := by
      have hlin : AnalyticAt ℂ (fun z : ℂ ↦ w - z) w := by fun_prop
      have hd : deriv (fun z : ℂ ↦ w - z) w ≠ 0 := by
        have hderiv : HasDerivAt (fun z : ℂ ↦ w - z) (-1) w :=
          (hasDerivAt_id w).const_sub w
        rw [hderiv.deriv]
        norm_num
      have hcomp := analyticOrderAt_comp_of_deriv_ne_zero (f := id)
        (g := fun z : ℂ ↦ w - z) hlin hd
      simpa using hcomp
    have h2 : analyticOrderAt (fun z : ℂ ↦ (c i : ℂ)⁻¹ * Complex.exp (z / (c i : ℂ))) w = 0 :=
      (by fun_prop : AnalyticAt ℂ _ w).analyticOrderAt_eq_zero.mpr
        (mul_ne_zero (inv_ne_zero hci) (Complex.exp_ne_zero _))
    rw [h1, h2, add_zero]
  have hord_finset_gen : ∀ t : Finset ι,
      (∀ i ∈ t, analyticOrderAt (normProdFactor lamSeq c i) w = 1) →
      analyticOrderAt (fun z ↦ ∏ i ∈ t, normProdFactor lamSeq c i z) w = (t.card : ℕ∞) := by
    intro t ht
    induction t using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero]
      exact (analyticAt_const (v := (1 : ℂ))).analyticOrderAt_eq_zero.mpr one_ne_zero
    | @insert i t' hi ih =>
      have hprod_eq : (fun z ↦ ∏ j ∈ insert i t', normProdFactor lamSeq c j z) =
          normProdFactor lamSeq c i * (fun z ↦ ∏ j ∈ t', normProdFactor lamSeq c j z) := by
        ext z; exact Finset.prod_insert hi
      rw [hprod_eq, analyticOrderAt_mul ((differentiable_normProdFactor lamSeq c i).analyticAt w)
        ((Differentiable.fun_finsetProd fun j _ ↦
          differentiable_normProdFactor lamSeq c j).analyticAt w),
        ht i (Finset.mem_insert_self i t'),
        ih (fun j hj ↦ ht j (Finset.mem_insert_of_mem hj)),
        Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_comm]
  have hord_finset := hord_finset_gen s hord_factor
  have htot_eq : (fun z ↦ ∏' i : ι, normProdFactor lamSeq c i z) =
      (fun z ↦ ∏ i ∈ s, normProdFactor lamSeq c i z) * P_tail := by
    ext z
    exact tprod_normProdFactor_eq_prod_mul_tprod lamSeq c hc hc_inv_sq hdiff_sq s z
  have htot : analyticOrderAt (fun z ↦ ∏' i : ι, normProdFactor lamSeq c i z) w =
      (s.card : ℕ∞) := by
    rw [htot_eq, analyticOrderAt_mul
      ((Differentiable.fun_finsetProd fun j _ ↦
        differentiable_normProdFactor lamSeq c j).analyticAt w)
      (hP_diff.analyticAt w),
      hord_finset, (hP_diff.analyticAt w).analyticOrderAt_eq_zero.mpr hP_ne, add_zero]
  rw [analyticOrderNatAt, htot, ENat.toNat_natCast]

/-! ### 3. Euler Infinite Products for `sin (z * π)` and `cos (z * π)` -/

private lemma coe_ne_zero_real {n : {n : ℤ // n ≠ 0}} : ((n : ℤ) : ℝ) ≠ 0 :=
  Int.cast_ne_zero.mpr n.2

private lemma half_sub_real_ne_zero (n : ℤ) : (n : ℝ) - 1 / 2 ≠ 0 := by
  intro h
  have h1 : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * (n : ℝ)) = 1)
  omega

private lemma summable_inv_sq_nat_add_one :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ ^ 2) := by
  have h := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
  rw [← summable_nat_add_iff 1] at h
  refine h.congr fun k ↦ ?_
  simp [inv_pow]

private lemma summable_inv_rpow_nat_add_one :
    Summable (fun k : ℕ ↦ |((k : ℝ) + 1)⁻¹| ^ (3 / 2 : ℝ)) := by
  have h := Real.summable_nat_rpow_inv.mpr (by norm_num : 1 < (3 / 2 : ℝ))
  rw [← summable_nat_add_iff 1] at h
  refine h.congr fun k ↦ ?_
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [abs_of_pos (inv_pos.mpr hk), Real.inv_rpow hk.le, ← Real.rpow_neg hk.le]
  push_cast
  rw [Real.rpow_neg hk.le]

/-- Summability of `1 / n²` over `{n : ℤ // n ≠ 0}`. -/
theorem summable_inv_sq_int_ne_zero :
    Summable (fun n : {n : ℤ // n ≠ 0} ↦ ((n : ℤ) : ℝ)⁻¹ ^ 2) := by
  have h_int : Summable (fun n : ℤ ↦ (n : ℝ)⁻¹ ^ 2) := by
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · refine (summable_nat_add_iff 1).mp ?_
      simpa [Nat.cast_add, Nat.cast_one] using summable_inv_sq_nat_add_one
    · refine (summable_nat_add_iff 1).mp ?_
      refine summable_inv_sq_nat_add_one.congr fun k ↦ ?_
      push_cast; rw [inv_neg, neg_sq]
  exact h_int.subtype _

/-- Summability of `|1 / n| ^ (3/2)` over `{n : ℤ // n ≠ 0}`. -/
theorem summable_inv_rpow_int_ne_zero :
    Summable (fun n : {n : ℤ // n ≠ 0} ↦ |((n : ℤ) : ℝ)⁻¹| ^ (3 / 2 : ℝ)) := by
  have h_int : Summable (fun n : ℤ ↦ |(n : ℝ)⁻¹| ^ (3 / 2 : ℝ)) := by
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · refine (summable_nat_add_iff 1).mp ?_
      simpa [Nat.cast_add, Nat.cast_one] using summable_inv_rpow_nat_add_one
    · refine (summable_nat_add_iff 1).mp ?_
      refine summable_inv_rpow_nat_add_one.congr fun k ↦ ?_
      push_cast; rw [inv_neg, abs_neg]
  exact h_int.subtype _

/-- Summability of `1 / (n - 1/2)²` over `ℤ`. -/
theorem summable_inv_sq_int_sub_half :
    Summable (fun n : ℤ ↦ ((n : ℝ) - 1 / 2)⁻¹ ^ 2) := by
  have hpos : Summable (fun k : ℕ ↦ (((k : ℤ) : ℝ) - 1 / 2)⁻¹ ^ 2) := by
    have h1 : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) - 1 / 2)⁻¹ ^ 2) := by
      refine (summable_inv_sq_nat_add_one.mul_left 4).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
        fun k ↦ ?_
      have hle : ((k : ℝ) + 1) / 2 ≤ ((k + 1 : ℕ) : ℝ) - 1 / 2 := by push_cast; linarith
      have hpos1 : 0 < ((k : ℝ) + 1) / 2 := by positivity
      have hinv : (((k + 1 : ℕ) : ℝ) - 1 / 2)⁻¹ ≤ 2 * ((k : ℝ) + 1)⁻¹ :=
        (inv_anti₀ hpos1 hle).trans_eq (by field_simp)
      have hsq : (((k + 1 : ℕ) : ℝ) - 1 / 2)⁻¹ ^ 2 ≤ (2 * ((k : ℝ) + 1)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hinv 2
      linarith
    exact (summable_nat_add_iff 1).mp h1
  have hneg : Summable (fun k : ℕ ↦ (((-(k : ℤ) : ℤ) : ℝ) - 1 / 2)⁻¹ ^ 2) := by
    refine (summable_inv_sq_nat_add_one.mul_left 4).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ ?_
    have h_eq : (((-(k : ℤ) : ℤ) : ℝ) - 1 / 2)⁻¹ ^ 2 = ((k : ℝ) + 1 / 2)⁻¹ ^ 2 := by
      push_cast; rw [show -(k : ℝ) - 1 / 2 = -((k : ℝ) + 1 / 2) by ring, inv_neg, neg_sq]
    rw [h_eq]
    have hle : ((k : ℝ) + 1) / 2 ≤ (k : ℝ) + 1 / 2 := by linarith
    have hinv : ((k : ℝ) + 1 / 2)⁻¹ ≤ 2 * ((k : ℝ) + 1)⁻¹ :=
      (inv_anti₀ (by positivity) hle).trans_eq (by field_simp)
    have hsq : ((k : ℝ) + 1 / 2)⁻¹ ^ 2 ≤ (2 * ((k : ℝ) + 1)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (by positivity)) hinv 2
    linarith
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hpos, hneg⟩

/-- Summability of `|1 / (n - 1/2)| ^ (3/2)` over `ℤ`. -/
theorem summable_inv_rpow_int_sub_half :
    Summable (fun n : ℤ ↦ |((n : ℝ) - 1 / 2)⁻¹| ^ (3 / 2 : ℝ)) := by
  have hpos : Summable (fun k : ℕ ↦ |(((k : ℤ) : ℝ) - 1 / 2)⁻¹| ^ (3 / 2 : ℝ)) := by
    have h1 : Summable (fun k : ℕ ↦ |(((k + 1 : ℕ) : ℝ) - 1 / 2)⁻¹| ^ (3 / 2 : ℝ)) := by
      refine (summable_inv_rpow_nat_add_one.mul_left (2 ^ (3 / 2 : ℝ))).of_nonneg_of_le
        (fun _ ↦ by positivity) fun k ↦ ?_
      have hpos_val : 0 < ((k + 1 : ℕ) : ℝ) - 1 / 2 := by push_cast; linarith
      have hle : ((k : ℝ) + 1) / 2 ≤ ((k + 1 : ℕ) : ℝ) - 1 / 2 := by push_cast; linarith
      have hinv : |(((k + 1 : ℕ) : ℝ) - 1 / 2)⁻¹| ≤ 2 * |((k : ℝ) + 1)⁻¹| := by
        rw [abs_of_pos (inv_pos.mpr hpos_val), abs_of_pos (inv_pos.mpr (by positivity))]
        exact (inv_anti₀ (by positivity) hle).trans_eq (by field_simp)
      calc |(((k + 1 : ℕ) : ℝ) - 1 / 2)⁻¹| ^ (3 / 2 : ℝ)
          ≤ (2 * |((k : ℝ) + 1)⁻¹|) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (abs_nonneg _) hinv (by norm_num)
        _ = 2 ^ (3 / 2 : ℝ) * |((k : ℝ) + 1)⁻¹| ^ (3 / 2 : ℝ) :=
            Real.mul_rpow (by norm_num) (abs_nonneg _)
    exact (summable_nat_add_iff 1).mp h1
  have hneg : Summable (fun k : ℕ ↦ |(((-(k : ℤ) : ℤ) : ℝ) - 1 / 2)⁻¹| ^ (3 / 2 : ℝ)) := by
    refine (summable_inv_rpow_nat_add_one.mul_left (2 ^ (3 / 2 : ℝ))).of_nonneg_of_le
      (fun _ ↦ by positivity) fun k ↦ ?_
    have h_eq : |(((-(k : ℤ) : ℤ) : ℝ) - 1 / 2)⁻¹| = ((k : ℝ) + 1 / 2)⁻¹ := by
      push_cast
      rw [show -(k : ℝ) - 1 / 2 = -((k : ℝ) + 1 / 2) by ring, inv_neg, abs_neg,
        abs_of_pos (inv_pos.mpr (by positivity))]
    rw [h_eq]
    have hle : ((k : ℝ) + 1) / 2 ≤ (k : ℝ) + 1 / 2 := by linarith
    have hinv : ((k : ℝ) + 1 / 2)⁻¹ ≤ 2 * |((k : ℝ) + 1)⁻¹| := by
      rw [abs_of_pos (inv_pos.mpr (by positivity))]
      exact (inv_anti₀ (by positivity) hle).trans_eq (by field_simp)
    calc ((k : ℝ) + 1 / 2)⁻¹ ^ (3 / 2 : ℝ)
        ≤ (2 * |((k : ℝ) + 1)⁻¹|) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (inv_nonneg.mpr (by positivity)) hinv (by norm_num)
      _ = 2 ^ (3 / 2 : ℝ) * |((k : ℝ) + 1)⁻¹| ^ (3 / 2 : ℝ) :=
          Real.mul_rpow (by norm_num) (abs_nonneg _)
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hpos, hneg⟩

private def intNeZeroWindow (N : ℕ) : Finset {n : ℤ // n ≠ 0} :=
  (Finset.Icc (-(N : ℤ)) N).subtype (· ≠ 0)

private lemma tendsto_intNeZeroWindow_atTop :
    Tendsto intNeZeroWindow atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro s
  let N : ℕ := s.sup fun n ↦ n.1.natAbs
  refine ⟨N, fun M hM n hn ↦ ?_⟩
  rw [intNeZeroWindow, Finset.mem_subtype, Finset.mem_Icc]
  have hle : n.1.natAbs ≤ M :=
    (Finset.le_sup (f := fun x : {n : ℤ // n ≠ 0} ↦ x.1.natAbs) hn).trans hM
  omega

private lemma prod_intNeZeroWindow_euler (N : ℕ) (z : ℂ) :
    (∏ n ∈ intNeZeroWindow N,
      normProdFactor (fun n : {n : ℤ // n ≠ 0} ↦ (n.1 : ℂ)) (fun n ↦ (n.1 : ℝ)) n z) =
      ∏ k ∈ Finset.range N, ((1 : ℂ) - z ^ 2 / ((k : ℂ) + 1) ^ 2) := by
  induction N with
  | zero =>
    have h0 : intNeZeroWindow 0 = ∅ := by
      ext ⟨n, hn⟩
      simp only [intNeZeroWindow, Finset.mem_subtype, Finset.mem_Icc, Nat.cast_zero, neg_zero,
        Finset.notMem_empty, iff_false]
      omega
    simp [h0]
  | succ N ih =>
    have h_pos_not : (⟨(N : ℤ) + 1, by omega⟩ : {n : ℤ // n ≠ 0}) ∉ intNeZeroWindow N := by
      simp only [intNeZeroWindow, Finset.mem_subtype, Finset.mem_Icc]
      omega
    have h_neg_not : (⟨-((N : ℤ) + 1), by omega⟩ : {n : ℤ // n ≠ 0}) ∉
        insert (⟨(N : ℤ) + 1, by omega⟩ : {n : ℤ // n ≠ 0}) (intNeZeroWindow N) := by
      simp only [Finset.mem_insert, Subtype.mk.injEq, intNeZeroWindow, Finset.mem_subtype,
        Finset.mem_Icc]
      omega
    have hwin : intNeZeroWindow (N + 1) =
        insert ⟨-((N : ℤ) + 1), by omega⟩ (insert ⟨(N : ℤ) + 1, by omega⟩ (intNeZeroWindow N)) := by
      ext ⟨n, hn⟩
      simp only [intNeZeroWindow, Finset.mem_subtype, Finset.mem_Icc, Finset.mem_insert,
        Subtype.mk.injEq]
      push_cast
      omega
    rw [hwin, Finset.prod_insert h_neg_not, Finset.prod_insert h_pos_not, ih,
      Finset.prod_range_succ, mul_comm _ ((1 : ℂ) - z ^ 2 / ((N : ℂ) + 1) ^ 2), ← mul_assoc]
    congr 1
    have hN0 : ((N : ℂ) + 1) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have hneg_val : normProdFactor (fun n : {n : ℤ // n ≠ 0} ↦ (n.1 : ℂ))
        (fun n ↦ (n.1 : ℝ)) ⟨-((N : ℤ) + 1), by omega⟩ z =
        ((-((N : ℂ) + 1) - z) / -((N : ℂ) + 1)) * Complex.exp (-(z / ((N : ℂ) + 1))) := by
      have h1 : ((-((N : ℤ) + 1) : ℤ) : ℂ) = -((N : ℂ) + 1) := by push_cast; ring
      have h2 : (((-((N : ℤ) + 1) : ℤ) : ℝ) : ℂ) = -((N : ℂ) + 1) := by push_cast; ring
      rw [normProdFactor_def]; dsimp only; simp only [h1, h2, div_neg]
    have hpos_val : normProdFactor (fun n : {n : ℤ // n ≠ 0} ↦ (n.1 : ℂ))
        (fun n ↦ (n.1 : ℝ)) ⟨(N : ℤ) + 1, by omega⟩ z =
        ((((N : ℂ) + 1) - z) / ((N : ℂ) + 1)) * Complex.exp (z / ((N : ℂ) + 1)) := by
      rw [normProdFactor_def]
      push_cast
      rfl
    rw [hneg_val, hpos_val]
    calc (((-((N : ℂ) + 1) - z) / -((N : ℂ) + 1)) * Complex.exp (-(z / ((N : ℂ) + 1)))) *
          ((((N : ℂ) + 1 - z) / ((N : ℂ) + 1)) * Complex.exp (z / ((N : ℂ) + 1)))
        = (((-((N : ℂ) + 1) - z) / -((N : ℂ) + 1)) * (((N : ℂ) + 1 - z) / ((N : ℂ) + 1))) *
            (Complex.exp (-(z / ((N : ℂ) + 1))) * Complex.exp (z / ((N : ℂ) + 1))) := by ring
      _ = (((-((N : ℂ) + 1) - z) / -((N : ℂ) + 1)) * (((N : ℂ) + 1 - z) / ((N : ℂ) + 1))) * 1 := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      _ = 1 - z ^ 2 / ((N : ℂ) + 1) ^ 2 := by field_simp [hN0]; ring

/-- Euler's infinite product for `Complex.sin (z * Real.pi)` written as a genus-one `tprod` over
`{n : ℤ // n ≠ 0}`. -/
theorem sin_mul_pi_eq_tprod (z : ℂ) :
    Complex.sin (z * Real.pi) =
      -(Real.pi : ℂ) * (0 - z) *
        ∏' n : {n : ℤ // n ≠ 0},
          normProdFactor (fun n : {n : ℤ // n ≠ 0} ↦ (n.1 : ℂ)) (fun n ↦ (n.1 : ℝ)) n z := by
  have hm := multipliable_normProdFactor
    (fun n : {n : ℤ // n ≠ 0} ↦ (n.1 : ℂ)) (fun n ↦ (n.1 : ℝ))
    (fun _ ↦ coe_ne_zero_real) summable_inv_sq_int_ne_zero (by simp) z
  have ht1 : Tendsto (fun N : ℕ ↦ (Real.pi : ℂ) * z *
      ∏ k ∈ Finset.range N, ((1 : ℂ) - z ^ 2 / ((k : ℂ) + 1) ^ 2))
      atTop (nhds ((Real.pi : ℂ) * z *
        ∏' n : {n : ℤ // n ≠ 0},
          normProdFactor (fun n : {n : ℤ // n ≠ 0} ↦ (n.1 : ℂ)) (fun n ↦ (n.1 : ℝ)) n z)) := by
    have hprod := hm.hasProd.comp tendsto_intNeZeroWindow_atTop
    have hprod' : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, ((1 : ℂ) - z ^ 2 / ((k : ℂ) + 1) ^ 2))
        atTop (nhds (∏' n : {n : ℤ // n ≠ 0},
          normProdFactor (fun n : {n : ℤ // n ≠ 0} ↦ (n.1 : ℂ)) (fun n ↦ (n.1 : ℝ)) n z)) :=
      hprod.congr fun N ↦ prod_intNeZeroWindow_euler N z
    exact hprod'.const_mul ((Real.pi : ℂ) * z)
  have ht2 := Complex.tendsto_euler_sin_prod z
  have heq := tendsto_nhds_unique ht2 ht1
  rw [mul_comm z (Real.pi : ℂ)]
  simpa [mul_assoc] using heq

private def intHalfWindow (N : ℕ) : Finset ℤ :=
  Finset.Icc (-(N : ℤ) + 1) N

private lemma tendsto_intHalfWindow_atTop :
    Tendsto intHalfWindow atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro s
  let N : ℕ := (s.sup fun n : ℤ ↦ n.natAbs) + 1
  refine ⟨N, fun M hM n hn ↦ ?_⟩
  have hle : n.natAbs + 1 ≤ M := by
    have h1 := Finset.le_sup (f := fun x : ℤ ↦ x.natAbs) hn
    omega
  simp only [intHalfWindow, Finset.mem_Icc]
  omega

private lemma prod_intHalfWindow_euler (N : ℕ) (z : ℂ) :
    (∏ n ∈ intHalfWindow N,
      normProdFactor (fun n : ℤ ↦ ((n : ℂ) - 1 / 2)) (fun n ↦ (n : ℝ) - 1 / 2) n z) =
      ∏ k ∈ Finset.range N, ((1 : ℂ) - z ^ 2 / ((k : ℂ) + 1 / 2) ^ 2) := by
  induction N with
  | zero =>
    have h0 : intHalfWindow 0 = ∅ := by
      ext n; simp only [intHalfWindow, Finset.mem_Icc, Nat.cast_zero, neg_zero, zero_add,
        Finset.notMem_empty, iff_false]; omega
    simp [h0]
  | succ N ih =>
    have h_pos_not : (N : ℤ) + 1 ∉ intHalfWindow N := by
      simp only [intHalfWindow, Finset.mem_Icc]; omega
    have h_neg_not : -(N : ℤ) ∉ insert ((N : ℤ) + 1) (intHalfWindow N) := by
      simp only [Finset.mem_insert, intHalfWindow, Finset.mem_Icc]; omega
    have hwin : intHalfWindow (N + 1) =
        insert (-(N : ℤ)) (insert ((N : ℤ) + 1) (intHalfWindow N)) := by
      ext n
      simp only [intHalfWindow, Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    rw [hwin, Finset.prod_insert h_neg_not, Finset.prod_insert h_pos_not, ih,
      Finset.prod_range_succ, mul_comm _ ((1 : ℂ) - z ^ 2 / ((N : ℂ) + 1 / 2) ^ 2), ← mul_assoc]
    congr 1
    have hN0 : ((N : ℂ) + 1 / 2) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have hneg_val : normProdFactor (fun n : ℤ ↦ ((n : ℂ) - 1 / 2))
        (fun n ↦ (n : ℝ) - 1 / 2) (-(N : ℤ)) z =
        ((-((N : ℂ) + 1 / 2) - z) / -((N : ℂ) + 1 / 2)) *
          Complex.exp (-(z / ((N : ℂ) + 1 / 2))) := by
      have h1 : (((-(N : ℤ) : ℤ) : ℂ) - 1 / 2) = -((N : ℂ) + 1 / 2) := by push_cast; ring
      have h2 : ((((-(N : ℤ) : ℤ) : ℝ) - 1 / 2 : ℝ) : ℂ) = -((N : ℂ) + 1 / 2) := by
        push_cast; ring
      rw [normProdFactor_def, h1, h2]
      simp only [div_neg]
    have hpos_val : normProdFactor (fun n : ℤ ↦ ((n : ℂ) - 1 / 2))
        (fun n ↦ (n : ℝ) - 1 / 2) ((N : ℤ) + 1) z =
        ((((N : ℂ) + 1 / 2) - z) / ((N : ℂ) + 1 / 2)) * Complex.exp (z / ((N : ℂ) + 1 / 2)) := by
      have h1 : ((((N : ℤ) + 1 : ℤ) : ℂ) - 1 / 2) = ((N : ℂ) + 1 / 2) := by push_cast; ring
      have h2 : (((((N : ℤ) + 1 : ℤ) : ℝ) - 1 / 2 : ℝ) : ℂ) = ((N : ℂ) + 1 / 2) := by
        push_cast; ring
      rw [normProdFactor_def]; rw [h1, h2]
    rw [hneg_val, hpos_val]
    calc (((-((N : ℂ) + 1 / 2) - z) / -((N : ℂ) + 1 / 2)) *
            Complex.exp (-(z / ((N : ℂ) + 1 / 2)))) *
          ((((N : ℂ) + 1 / 2 - z) / ((N : ℂ) + 1 / 2)) * Complex.exp (z / ((N : ℂ) + 1 / 2)))
        = (((-((N : ℂ) + 1 / 2) - z) / -((N : ℂ) + 1 / 2)) *
            (((N : ℂ) + 1 / 2 - z) / ((N : ℂ) + 1 / 2))) *
            (Complex.exp (-(z / ((N : ℂ) + 1 / 2))) * Complex.exp (z / ((N : ℂ) + 1 / 2))) := by
          ring
      _ = (((-((N : ℂ) + 1 / 2) - z) / -((N : ℂ) + 1 / 2)) *
            (((N : ℂ) + 1 / 2 - z) / ((N : ℂ) + 1 / 2))) * 1 := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      _ = 1 - z ^ 2 / ((N : ℂ) + 1 / 2) ^ 2 := by
          have h2 : (2 * (N : ℂ) + 1) ≠ 0 := fun h ↦ hN0 (by linear_combination h / 2)
          rw [show (N : ℂ) + 1 / 2 = (2 * (N : ℂ) + 1) / 2 by ring]
          field_simp [h2]
          ring

private lemma prod_range_two_mul_euler (N : ℕ) (z : ℂ) :
    (∏ j ∈ Finset.range (2 * N), ((1 : ℂ) - (2 * z) ^ 2 / ((j : ℂ) + 1) ^ 2)) =
      (∏ k ∈ Finset.range N, ((1 : ℂ) - z ^ 2 / ((k : ℂ) + 1) ^ 2)) *
        (∏ k ∈ Finset.range N, ((1 : ℂ) - z ^ 2 / ((k : ℂ) + 1 / 2) ^ 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.prod_range_succ, Finset.prod_range_succ, ih,
      Finset.prod_range_succ, Finset.prod_range_succ]
    have h_odd : ((1 : ℂ) - (2 * z) ^ 2 / (((2 * N : ℕ) : ℂ) + 1) ^ 2) =
        ((1 : ℂ) - z ^ 2 / ((N : ℂ) + 1 / 2) ^ 2) := by
      have hne : ((N : ℂ) + 1 / 2) ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      have h_eq : (((2 * N : ℕ) : ℂ) + 1) = 2 * ((N : ℂ) + 1 / 2) := by push_cast; ring
      rw [h_eq]; field_simp [hne]
    have h_even : ((1 : ℂ) - (2 * z) ^ 2 / (((2 * N + 1 : ℕ) : ℂ) + 1) ^ 2) =
        ((1 : ℂ) - z ^ 2 / ((N : ℂ) + 1) ^ 2) := by
      have hne : ((N : ℂ) + 1) ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      have h_eq : (((2 * N + 1 : ℕ) : ℂ) + 1) = 2 * ((N : ℂ) + 1) := by push_cast; ring
      rw [h_eq]; field_simp [hne]
    rw [h_odd, h_even]
    ring

/-- Euler's infinite product for `Complex.cos (z * Real.pi)` written as a genus-one `tprod` over
`ℤ`. -/
theorem cos_mul_pi_eq_tprod (z : ℂ) :
    Complex.cos (z * Real.pi) =
      ∏' n : ℤ,
        normProdFactor (fun n : ℤ ↦ ((n : ℂ) - 1 / 2)) (fun n ↦ (n : ℝ) - 1 / 2) n z := by
  let P : ℂ → ℂ := fun w ↦
    ∏' n : ℤ, normProdFactor (fun n : ℤ ↦ ((n : ℂ) - 1 / 2)) (fun n ↦ (n : ℝ) - 1 / 2) n w
  have hP_diff : Differentiable ℂ P :=
    differentiable_tprod_normProdFactor (fun n : ℤ ↦ ((n : ℂ) - 1 / 2)) (fun n ↦ (n : ℝ) - 1 / 2)
      half_sub_real_ne_zero summable_inv_sq_int_sub_half (by simp)
  have h_away : ∀ w : ℂ, Complex.sin (Real.pi * w) ≠ 0 → Complex.cos (w * Real.pi) = P w := by
    intro w hw
    have hm := multipliable_normProdFactor
      (fun n : ℤ ↦ ((n : ℂ) - 1 / 2)) (fun n ↦ (n : ℝ) - 1 / 2)
      half_sub_real_ne_zero summable_inv_sq_int_sub_half (by simp) w
    have ht_P : Tendsto
        (fun N : ℕ ↦ ∏ k ∈ Finset.range N, ((1 : ℂ) - w ^ 2 / ((k : ℂ) + 1 / 2) ^ 2))
        atTop (nhds (P w)) :=
      (hm.hasProd.comp tendsto_intHalfWindow_atTop).congr fun N ↦ prod_intHalfWindow_euler N w
    have ht_sin : Tendsto (fun N : ℕ ↦ (Real.pi : ℂ) * (2 * w) *
        ∏ k ∈ Finset.range N, ((1 : ℂ) - w ^ 2 / ((k : ℂ) + 1) ^ 2))
        atTop (nhds (2 * Complex.sin (Real.pi * w))) := by
      have h := (Complex.tendsto_euler_sin_prod w).const_mul 2
      refine h.congr fun N ↦ ?_
      ring
    have ht_two : Tendsto (fun N : ℕ ↦ (Real.pi : ℂ) * (2 * w) *
        ∏ j ∈ Finset.range (2 * N), ((1 : ℂ) - (2 * w) ^ 2 / ((j : ℂ) + 1) ^ 2))
        atTop (nhds (Complex.sin (Real.pi * (2 * w)))) :=
      (Complex.tendsto_euler_sin_prod (2 * w)).comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
    have ht_prod : Tendsto (fun N : ℕ ↦ (Real.pi : ℂ) * (2 * w) *
        ∏ j ∈ Finset.range (2 * N), ((1 : ℂ) - (2 * w) ^ 2 / ((j : ℂ) + 1) ^ 2))
        atTop (nhds ((2 * Complex.sin (Real.pi * w)) * P w)) := by
      refine (ht_sin.mul ht_P).congr fun N ↦ ?_
      rw [prod_range_two_mul_euler]
      ring
    have heq := tendsto_nhds_unique ht_two ht_prod
    have hsin2 : Complex.sin (Real.pi * (2 * w)) =
        2 * Complex.sin (Real.pi * w) * Complex.cos (w * Real.pi) := by
      rw [show Real.pi * (2 * w) = 2 * (Real.pi * w) by ring, Complex.sin_two_mul,
        mul_comm w Real.pi]
    rw [hsin2] at heq
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hw) heq
  by_cases hsin : Complex.sin (Real.pi * z) = 0
  · have h_tend_z : Tendsto (fun t : ℝ ↦ z + (t : ℂ)) (nhdsWithin 0 {0}ᶜ) (nhds z) := by
      have hcont : Continuous (fun t : ℝ ↦ z + (t : ℂ)) := by fun_prop
      simpa only [Complex.ofReal_zero, add_zero] using
        (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have h_ev : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ, Complex.sin (Real.pi * (z + t)) ≠ 0 := by
      have h_open : {t : ℝ | 0 < |t| ∧ |t| < 1 / 2} ∈ nhdsWithin (0 : ℝ) {0}ᶜ := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨Metric.ball 0 (1 / 2), Metric.ball_mem_nhds 0 (by norm_num), fun t ⟨ht1, ht2⟩ ↦
          ⟨abs_pos.mpr ht2, by simpa [Real.dist_eq] using ht1⟩⟩
      filter_upwards [h_open] with t ⟨ht_pos, ht_lt⟩
      intro h0
      have h_sin_add : Complex.sin (Real.pi * (z + t)) =
          Complex.sin (Real.pi * z) * Complex.cos (Real.pi * t) +
            Complex.cos (Real.pi * z) * Complex.sin (Real.pi * t) := by
        rw [mul_add, Complex.sin_add]
      rw [hsin, zero_mul, zero_add] at h_sin_add
      rw [h_sin_add, mul_eq_zero] at h0
      rcases h0 with hcos | hsin_t
      · have hsq : Complex.sin (Real.pi * z) ^ 2 + Complex.cos (Real.pi * z) ^ 2 = 1 :=
          Complex.sin_sq_add_cos_sq _
        rw [hsin, hcos] at hsq; norm_num at hsq
      · have h_real : Real.sin (Real.pi * t) = 0 := by
          have := congrArg Complex.re hsin_t
          simpa [← Complex.ofReal_mul, ← Complex.ofReal_sin] using this
        rw [Real.sin_eq_zero_iff] at h_real
        obtain ⟨k, hk⟩ := h_real
        have hk_eq : (k : ℝ) = t :=
          mul_right_cancel₀ Real.pi_ne_zero (by linarith : (k : ℝ) * Real.pi = t * Real.pi)
        have h_abs : |(k : ℝ)| < 1 / 2 := hk_eq ▸ ht_lt
        have hk0 : k = 0 := by
          by_contra hne
          have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
          linarith
        subst hk0
        simp only [Int.cast_zero] at hk_eq
        rw [← hk_eq, abs_zero] at ht_pos
        exact lt_irrefl _ ht_pos
    have h_eq_ev : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ,
        Complex.cos ((z + t) * Real.pi) = P (z + t) :=
      h_ev.mono fun t ht ↦ h_away (z + t) ht
    have ht_lhs : Tendsto (fun t : ℝ ↦ Complex.cos ((z + t) * Real.pi))
        (nhdsWithin 0 {0}ᶜ) (nhds (Complex.cos (z * Real.pi))) :=
      (Complex.continuous_cos.comp (continuous_id.mul continuous_const)).continuousAt.tendsto.comp
        h_tend_z
    have ht_rhs : Tendsto (fun t : ℝ ↦ P (z + t)) (nhdsWithin 0 {0}ᶜ) (nhds (P z)) :=
      hP_diff.continuous.continuousAt.tendsto.comp h_tend_z
    exact tendsto_nhds_unique (ht_lhs.congr' h_eq_ev) ht_rhs
  · exact h_away z hsin

/-! ### 4. Ratio Convergence Along Rays and Real Lattice Sequences -/

private lemma norm_finset_prod_one_add_sub_one_le {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖(∏ i ∈ s, (1 + a i)) - 1‖ ≤ (∏ i ∈ s, (1 + ‖a i‖)) - 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    set P : ℂ := ∏ i ∈ s, (1 + a i)
    set Q : ℝ := ∏ i ∈ s, (1 + ‖a i‖)
    have hPQ : ‖P‖ ≤ Q := by
      calc ‖P‖ = ∏ i ∈ s, ‖1 + a i‖ := norm_prod _ _
        _ ≤ ∏ i ∈ s, (1 + ‖a i‖) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
            (fun i _ ↦ (norm_add_le _ _).trans_eq (by simp))
    have hQ1 : 1 ≤ Q := Finset.one_le_prod₀ fun i _ ↦ by linarith [norm_nonneg (a i)]
    calc ‖(1 + a x) * P - 1‖ = ‖a x * P + (P - 1)‖ := by ring_nf
      _ ≤ ‖a x * P‖ + ‖P - 1‖ := norm_add_le _ _
      _ ≤ ‖a x‖ * ‖P‖ + (Q - 1) := add_le_add (by rw [norm_mul]) ih
      _ ≤ ‖a x‖ * Q + (Q - 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hPQ (norm_nonneg (a x))) le_rfl
      _ = (1 + ‖a x‖) * Q - 1 := by ring

/-- If `∑' i, ‖a y i‖ → 0` along a filter `F`, then `∏' i, (1 + a y i) → 1` along `F`. -/
theorem tendsto_tprod_one_add_of_summable_norm {ι α : Type*} {F : Filter α}
    (a : α → ι → ℂ) (ha_sum : ∀ y, Summable (fun i ↦ ‖a y i‖))
    (ht : Tendsto (fun y ↦ ∑' i, ‖a y i‖) F (nhds 0)) :
    Tendsto (fun y ↦ ∏' i : ι, (1 + a y i)) F (nhds 1) := by
  have hbd : ∀ y, ‖(∏' i : ι, (1 + a y i)) - 1‖ ≤ Real.exp (∑' i, ‖a y i‖) - 1 := by
    intro y
    have hm := multipliable_one_add_of_summable (ha_sum y)
    have hfin : ∀ s : Finset ι,
        ‖(∏ i ∈ s, (1 + a y i)) - 1‖ ≤ Real.exp (∑' i, ‖a y i‖) - 1 := by
      intro s
      have h1 := norm_finset_prod_one_add_sub_one_le s (a y)
      have h2 : ∏ i ∈ s, (1 + ‖a y i‖) ≤ Real.exp (∑ i ∈ s, ‖a y i‖) := by
        rw [Real.exp_sum]
        refine Finset.prod_le_prod₀ (fun i _ ↦ by linarith [norm_nonneg (a y i)])
          (fun i _ ↦ by linarith [Real.add_one_le_exp ‖a y i‖])
      have h3 : ∑ i ∈ s, ‖a y i‖ ≤ ∑' i, ‖a y i‖ :=
        Summable.sum_le_tsum s (fun _ _ ↦ norm_nonneg _) (ha_sum y)
      linarith [Real.exp_le_exp.mpr h3]
    exact le_of_tendsto (hm.hasProd.sub_const 1).norm (Eventually.of_forall hfin)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_
  simpa using (Real.continuous_exp.tendsto 0 |>.comp ht).sub_const 1

private lemma tsum_inv_sq_add_le_of_inj {ι : Type*} (f : ι → ℝ) (m_map : ι → ℤ)
    (hm_inj : Function.Injective m_map) (α : ℝ)
    (h_dist : ∀ i : ι, |(m_map i : ℝ) - α| ≤ |f i|)
    (hα0 : 0 ≤ α) (hα2 : α ≤ 2) :
    Summable (fun i : ι ↦ (f i ^ 2 + 1)⁻¹) ∧
      ∑' i : ι, (f i ^ 2 + 1)⁻¹ ≤ 5 + 2 * ∑' k : ℕ, ((k : ℝ) + 1)⁻¹ ^ 2 := by
  have hg_sum : Summable (fun m : ℤ ↦ (((m : ℝ) - α) ^ 2 + 1)⁻¹) := by
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · have h1 : Summable (fun k : ℕ ↦ ((((k + 3 : ℕ) : ℝ) - α) ^ 2 + 1)⁻¹) := by
        refine summable_inv_sq_nat_add_one.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
        have hle : ((k : ℝ) + 1) ≤ ((k + 3 : ℕ) : ℝ) - α := by push_cast; linarith
        have hsq : ((k : ℝ) + 1) ^ 2 ≤ (((k + 3 : ℕ) : ℝ) - α) ^ 2 + 1 := by
          have : ((k : ℝ) + 1) ^ 2 ≤ (((k + 3 : ℕ) : ℝ) - α) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hle 2
          linarith
        rw [inv_pow]
        exact inv_anti₀ (by positivity) hsq
      exact (summable_nat_add_iff 3).mp h1
    · have h1 : Summable (fun k : ℕ ↦ (((-((k + 1 : ℕ) : ℤ) : ℝ) - α) ^ 2 + 1)⁻¹) := by
        refine summable_inv_sq_nat_add_one.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
        have hle : ((k : ℝ) + 1) ≤ -(((-((k + 1 : ℕ) : ℤ) : ℝ)) - α) := by push_cast; linarith
        have hsq : ((k : ℝ) + 1) ^ 2 ≤ ((-((k + 1 : ℕ) : ℤ) : ℝ) - α) ^ 2 + 1 := by
          have h2 : ((k : ℝ) + 1) ^ 2 ≤ (-(((-((k + 1 : ℕ) : ℤ) : ℝ)) - α)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hle 2
          rw [neg_sq] at h2; linarith
        rw [inv_pow]
        exact inv_anti₀ (by positivity) hsq
      refine (summable_nat_add_iff 1).mp ?_
      exact h1.congr fun k ↦ by push_cast; ring_nf
  have hf_le_g : ∀ i : ι, (f i ^ 2 + 1)⁻¹ ≤ (((m_map i : ℝ) - α) ^ 2 + 1)⁻¹ := by
    intro i
    have hsq : ((m_map i : ℝ) - α) ^ 2 ≤ f i ^ 2 := by
      rw [← sq_abs ((m_map i : ℝ) - α), ← sq_abs (f i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (h_dist i) 2
    exact inv_anti₀ (by positivity) (by linarith)
  have hf_sum : Summable (fun i : ι ↦ (f i ^ 2 + 1)⁻¹) :=
    (hg_sum.comp_injective hm_inj).of_nonneg_of_le (fun _ ↦ by positivity) hf_le_g
  have h_le1 : ∑' i : ι, (f i ^ 2 + 1)⁻¹ ≤ ∑' m : ℤ, (((m : ℝ) - α) ^ 2 + 1)⁻¹ := by
    have h1 := hf_sum.tsum_le_tsum hf_le_g (hg_sum.comp_injective hm_inj)
    have h2 := tsum_comp_le_tsum_of_inj hg_sum (fun _ ↦ by positivity) hm_inj
    exact h1.trans h2
  have h_split : ∑' m : ℤ, (((m : ℝ) - α) ^ 2 + 1)⁻¹ ≤
      5 + 2 * ∑' k : ℕ, ((k : ℝ) + 1)⁻¹ ^ 2 := by
    let S₀ : Finset ℤ := Finset.Icc (-1 : ℤ) 3
    have h_sub_sum : Summable (fun m : {m : ℤ // m ∉ S₀} ↦ ((((m : ℤ) : ℝ) - α) ^ 2 + 1)⁻¹) :=
      hg_sum.subtype _
    have hS₀_card : ∑ m ∈ S₀, (((m : ℝ) - α) ^ 2 + 1)⁻¹ ≤ 5 := by
      have hterm : ∀ m ∈ S₀, (((m : ℝ) - α) ^ 2 + 1)⁻¹ ≤ (1 : ℝ) := fun m _ ↦
        inv_le_one_of_one_le₀ (by linarith [sq_nonneg ((m : ℝ) - α)])
      calc ∑ m ∈ S₀, (((m : ℝ) - α) ^ 2 + 1)⁻¹ ≤ ∑ _ ∈ S₀, (1 : ℝ) := Finset.sum_le_sum hterm
        _ = (S₀.card : ℝ) := by simp
        _ = 5 := by simp [S₀]
    have h_eq : ∑' m : ℤ, (((m : ℝ) - α) ^ 2 + 1)⁻¹ =
        (∑ m ∈ S₀, (((m : ℝ) - α) ^ 2 + 1)⁻¹) +
          ∑' m : {m : ℤ // m ∉ S₀}, ((((m : ℤ) : ℝ) - α) ^ 2 + 1)⁻¹ :=
      (hg_sum.sum_add_tsum_subtype_compl S₀).symm
    have h_tail : ∑' m : {m : ℤ // m ∉ S₀}, ((((m : ℤ) : ℝ) - α) ^ 2 + 1)⁻¹ ≤
        2 * ∑' k : ℕ, ((k : ℝ) + 1)⁻¹ ^ 2 := by
      have hpos_tail : ∀ k : ℕ, (((((k + 4 : ℕ) : ℤ) : ℝ) - α) ^ 2 + 1)⁻¹ ≤
          ((k : ℝ) + 1)⁻¹ ^ 2 := fun k ↦ by
        have hle : ((k : ℝ) + 1) ≤ (((k + 4 : ℕ) : ℤ) : ℝ) - α := by push_cast; linarith
        have hsq : ((k : ℝ) + 1) ^ 2 ≤ (((((k + 4 : ℕ) : ℤ) : ℝ) - α) ^ 2 + 1) := by
          have := pow_le_pow_left₀ (by positivity) hle 2; linarith
        rw [inv_pow]; exact inv_anti₀ (by positivity) hsq
      have hneg_tail : ∀ k : ℕ, ((((-((k + 2 : ℕ) : ℤ) : ℝ) - α) ^ 2 + 1)⁻¹) ≤
          ((k : ℝ) + 1)⁻¹ ^ 2 := fun k ↦ by
        have hle : ((k : ℝ) + 1) ≤ -((((-((k + 2 : ℕ) : ℤ) : ℝ)) - α)) := by push_cast; linarith
        have hsq : ((k : ℝ) + 1) ^ 2 ≤ ((-((k + 2 : ℕ) : ℤ) : ℝ) - α) ^ 2 + 1 := by
          have h2 := pow_le_pow_left₀ (by positivity) hle 2; rw [neg_sq] at h2; linarith
        rw [inv_pow]; exact inv_anti₀ (by positivity) hsq
      let emb : {m : ℤ // m ∉ S₀} → ℕ ⊕ ℕ := fun m ↦
        if 4 ≤ (m : ℤ) then Sum.inl ((m : ℤ) - 4).toNat else Sum.inr (-(m : ℤ) - 2).toNat
      have hemb_inj : Function.Injective emb := by
        rintro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ heq
        simp only [S₀, Finset.mem_Icc, not_and, not_le] at hm₁ hm₂
        by_cases h1 : 4 ≤ m₁ <;> by_cases h2 : 4 ≤ m₂ <;> simp only [emb, h1, h2, ↓reduceIte] at heq
        · simp only [Sum.inl.injEq] at heq; ext; dsimp only; omega
        · simp at heq
        · simp at heq
        · simp only [Sum.inr.injEq] at heq
          have hm1' : m₁ ≤ -2 := by omega
          have hm2' : m₂ ≤ -2 := by omega
          ext; dsimp only; omega
      let g_sum : ℕ ⊕ ℕ → ℝ := Sum.elim (fun k ↦ ((k : ℝ) + 1)⁻¹ ^ 2) (fun k ↦ ((k : ℝ) + 1)⁻¹ ^ 2)
      have hg_sum2 : Summable g_sum :=
        Summable.sum (f := g_sum) summable_inv_sq_nat_add_one summable_inv_sq_nat_add_one
      have h_le_emb : ∀ m : {m : ℤ // m ∉ S₀},
          ((((m : ℤ) : ℝ) - α) ^ 2 + 1)⁻¹ ≤ g_sum (emb m) := by
        rintro ⟨m, hm⟩
        simp only [S₀, Finset.mem_Icc, not_and, not_le] at hm
        by_cases h4 : 4 ≤ m
        · simp only [emb, h4, ↓reduceIte, g_sum, Sum.elim_inl]
          have hm_eq : m = ((m - 4).toNat + 4 : ℕ) := by omega
          have h_cast : (m : ℝ) = (((m - 4).toNat + 4 : ℕ) : ℤ) := by exact_mod_cast hm_eq
          rw [h_cast]
          exact hpos_tail (m - 4).toNat
        · simp only [emb, h4, ↓reduceIte, g_sum, Sum.elim_inr]
          have hm_neg : m ≤ -2 := by omega
          have hm_eq : m = -((-m - 2).toNat + 2 : ℕ) := by omega
          have h_cast : (m : ℝ) = -(((-m - 2).toNat + 2 : ℕ) : ℤ) := by exact_mod_cast hm_eq
          rw [h_cast]
          exact hneg_tail (-m - 2).toNat
      have h1 := (h_sub_sum.tsum_le_tsum h_le_emb (hg_sum2.comp_injective hemb_inj)).trans
        (tsum_comp_le_tsum_of_inj hg_sum2
          (fun x ↦ by rcases x with k | k <;> dsimp [g_sum] <;> positivity) hemb_inj)
      have h2 : ∑' x : ℕ ⊕ ℕ, g_sum x = 2 * ∑' k : ℕ, ((k : ℝ) + 1)⁻¹ ^ 2 := by
        rw [Summable.tsum_sum (f := g_sum) summable_inv_sq_nat_add_one summable_inv_sq_nat_add_one]
        dsimp [g_sum]; ring
      exact h1.trans_eq h2
    linarith
  exact ⟨hf_sum, h_le1.trans h_split⟩

private lemma tendsto_sum_norm_div_of_inv_sq_bound {ι α : Type*} {F : Filter α}
    (varkappa : ι → ℂ) (hv : Summable (fun i : ι ↦ ‖varkappa i‖ ^ 2))
    (denom : α → ι → ℂ) (M : ℝ) (hM_pos : 0 < M)
    (h_inv_bd : ∀ᶠ y in F,
      Summable (fun i : ι ↦ ‖denom y i‖⁻¹ ^ 2) ∧ ∑' i : ι, ‖denom y i‖⁻¹ ^ 2 ≤ M)
    (h_fin : ∀ S : Finset ι,
      Tendsto (fun y ↦ ∑ i ∈ S, ‖varkappa i / denom y i‖) F (nhds 0)) :
    Tendsto (fun y ↦ ∑' i : ι, ‖varkappa i / denom y i‖) F (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / (2 * M)
  have hη_pos : 0 < η := by positivity
  let δ : ℝ := ε * η / 2
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨S, hS_tail⟩ :=
    ((tendsto_tsum_compl_atTop_zero fun i : ι ↦ ‖varkappa i‖ ^ 2).eventually
      (gt_mem_nhds hδ_pos)).exists
  have h_fin_ev : ∀ᶠ y in F, ∑ i ∈ S, ‖varkappa i / denom y i‖ < ε / 2 :=
    (h_fin S).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [h_inv_bd, h_fin_ev] with y ⟨hinv_sum, hinv_le⟩ hfin_lt
  have hsum_y : Summable (fun i : ι ↦ ‖varkappa i / denom y i‖) := by
    refine ((hv.add hinv_sum).div_const 2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_
    rw [norm_div, div_eq_mul_inv]
    have h2 := two_mul_le_add_sq ‖varkappa i‖ ‖denom y i‖⁻¹
    linarith
  have h_split : ∑' i : ι, ‖varkappa i / denom y i‖ =
      (∑ i ∈ S, ‖varkappa i / denom y i‖) +
        ∑' i : {i : ι // i ∉ S}, ‖varkappa (i : ι) / denom y (i : ι)‖ :=
    (hsum_y.sum_add_tsum_subtype_compl S).symm
  have h_tail_le : ∑' i : {i : ι // i ∉ S}, ‖varkappa (i : ι) / denom y (i : ι)‖ ≤
      (1 / (2 * η)) * (∑' i : {i : ι // i ∉ S}, ‖varkappa (i : ι)‖ ^ 2) + (η / 2) * M := by
    have hv_sub : Summable (fun i : {i : ι // i ∉ S} ↦ (1 / (2 * η)) * ‖varkappa (i : ι)‖ ^ 2) :=
      (hv.subtype _).mul_left _
    have hinv_sub : Summable (fun i : {i : ι // i ∉ S} ↦ (η / 2) * ‖denom y (i : ι)‖⁻¹ ^ 2) :=
      (hinv_sum.subtype _).mul_left _
    have hterm : ∀ i : {i : ι // i ∉ S},
        ‖varkappa (i : ι) / denom y (i : ι)‖ ≤
          (1 / (2 * η)) * ‖varkappa (i : ι)‖ ^ 2 + (η / 2) * ‖denom y (i : ι)‖⁻¹ ^ 2 := by
      intro i
      rw [norm_div, div_eq_mul_inv]
      set a := ‖varkappa (i : ι)‖
      set b := ‖denom y (i : ι)‖⁻¹
      have h2 := two_mul_le_add_sq (a / Real.sqrt η) (b * Real.sqrt η)
      have hsq1 : (a / Real.sqrt η) ^ 2 = a ^ 2 / η := by rw [div_pow, Real.sq_sqrt hη_pos.le]
      have hsq2 : (b * Real.sqrt η) ^ 2 = b ^ 2 * η := by rw [mul_pow, Real.sq_sqrt hη_pos.le]
      have hmul : a / Real.sqrt η * (b * Real.sqrt η) = a * b := by
        have hs0 : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη_pos).ne'
        field_simp [hs0]
      have h2' : 2 * (a * b) ≤ (1 / η) * a ^ 2 + η * b ^ 2 := by
        rw [hsq1, hsq2, mul_assoc, hmul] at h2
        calc 2 * (a * b) ≤ a ^ 2 / η + b ^ 2 * η := h2
          _ = (1 / η) * a ^ 2 + η * b ^ 2 := by ring
      have hdiv : (1 / (2 * η)) * a ^ 2 + (η / 2) * b ^ 2 =
          (1 / 2) * ((1 / η) * a ^ 2 + η * b ^ 2) := by ring
      linarith
    have h1 := (hsum_y.subtype _).tsum_le_tsum hterm (hv_sub.add hinv_sub)
    rw [hv_sub.tsum_add hinv_sub, tsum_mul_left, tsum_mul_left] at h1
    have h_inv_tsum : ∑' i : {i : ι // i ∉ S}, ‖denom y (i : ι)‖⁻¹ ^ 2 ≤ M := by
      have h_le_full : ∑' i : {i : ι // i ∉ S}, ‖denom y (i : ι)‖⁻¹ ^ 2 ≤
          ∑' i : ι, ‖denom y i‖⁻¹ ^ 2 :=
        tsum_comp_le_tsum_of_inj hinv_sum (fun _ ↦ by positivity) Subtype.coe_injective
      exact h_le_full.trans hinv_le
    nlinarith
  have h_tot_lt : ∑' i : ι, ‖varkappa i / denom y i‖ < ε := by
    have h_tail_strict : (1 / (2 * η)) * (∑' i : {i : ι // i ∉ S}, ‖varkappa (i : ι)‖ ^ 2) +
        (η / 2) * M < ε / 2 := by
      have h_part1 : (1 / (2 * η)) * (∑' i : {i : ι // i ∉ S}, ‖varkappa (i : ι)‖ ^ 2) <
          (1 / (2 * η)) * δ := by gcongr
      have h_part1_eq : (1 / (2 * η)) * δ = ε / 4 := by
        dsimp [δ]; field_simp [hη_pos.ne']; ring
      have h_part2_eq : (η / 2) * M = ε / 4 := by
        dsimp [η]; field_simp [hM_pos.ne']; ring
      linarith
    rw [h_split]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)]
  exact h_tot_lt

/-- Along any ray `lam = d * y` with `|d.im| = 1`, if `∑ ‖varkappa i‖² < ∞` and `c : ι → ℝ` embeds
injectively into shifted integers (covering `{n : ℤ // n ≠ 0}` and `ℤ`), then
`∑' i, ‖varkappa i / (c i - d * y)‖ → 0` as `y → +∞`. -/
theorem tendsto_sum_norm_div_sub_ray {ι : Type*} (c : ι → ℝ) (m_shift : ι → ℤ)
    (hm_inj : Function.Injective m_shift) (δ : ℝ) (_hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1)
    (hc_eq : ∀ i : ι, c i = (m_shift i : ℝ) - δ)
    {varkappa : ι → ℂ} (hv : Summable (fun i : ι ↦ ‖varkappa i‖ ^ 2))
    {d : ℂ} (hd : |d.im| = 1) :
    (∀ y : ℝ, 1 ≤ y → Summable (fun i : ι ↦ ‖varkappa i / ((c i : ℂ) - d * y)‖)) ∧
    Tendsto (fun y : ℝ ↦ ∑' i : ι, ‖varkappa i / ((c i : ℂ) - d * y)‖) atTop (nhds 0) := by
  let M : ℝ := 5 + 2 * ∑' k : ℕ, ((k : ℝ) + 1)⁻¹ ^ 2
  have hM_pos : 0 < M := by positivity
  have h_inv_bd : ∀ y : ℝ, 1 ≤ y →
      Summable (fun i : ι ↦ ‖(c i : ℂ) - d * y‖⁻¹ ^ 2) ∧
        ∑' i : ι, ‖(c i : ℂ) - d * y‖⁻¹ ^ 2 ≤ M := by
    intro y hy
    let k₀ : ℤ := Int.floor (d.re * y + δ)
    let α : ℝ := (d.re * y + δ) - (k₀ : ℝ)
    have hα0 : 0 ≤ α := sub_nonneg.mpr (Int.floor_le _)
    have hα2 : α ≤ 2 := by linarith [Int.lt_floor_add_one (d.re * y + δ)]
    let m_map : ι → ℤ := fun i ↦ m_shift i - k₀
    have hm_map_inj : Function.Injective m_map := fun a b h ↦
      hm_inj (by dsimp [m_map] at h; omega)
    let f : ι → ℝ := fun i ↦ c i - d.re * y
    have h_dist : ∀ i : ι, |(m_map i : ℝ) - α| ≤ |f i| := fun i ↦ by
      have heq1 : (m_map i : ℝ) - α = c i - d.re * y := by
        simp only [m_map, Int.cast_sub, α, hc_eq]; ring
      exact le_of_eq (congrArg abs heq1)
    obtain ⟨hf_sum, hf_le⟩ := tsum_inv_sq_add_le_of_inj f m_map hm_map_inj α h_dist hα0 hα2
    have hnorm_sq : ∀ i : ι, ‖(c i : ℂ) - d * y‖⁻¹ ^ 2 ≤ (f i ^ 2 + 1)⁻¹ := fun i ↦ by
      have hre : ((c i : ℂ) - d * y).re = c i - d.re * y := by simp
      have him : ((c i : ℂ) - d * y).im = -(d.im * y) := by simp
      have hsq_eq : ‖(c i : ℂ) - d * y‖ ^ 2 = (c i - d.re * y) ^ 2 + y ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
        have hdim_sq : d.im ^ 2 = 1 := by rw [← sq_abs, hd]; norm_num
        nlinarith [hdim_sq]
      rw [inv_pow, hsq_eq]
      have hle_den : f i ^ 2 + 1 ≤ (c i - d.re * y) ^ 2 + y ^ 2 := by
        dsimp [f]; nlinarith [hy]
      exact inv_anti₀ (by positivity) hle_den
    refine ⟨(hf_sum.of_nonneg_of_le (fun _ ↦ by positivity) hnorm_sq), ?_⟩
    exact (Summable.tsum_le_tsum hnorm_sq (hf_sum.of_nonneg_of_le (fun _ ↦ by positivity) hnorm_sq)
      hf_sum).trans hf_le
  have hsum_all : ∀ y : ℝ, 1 ≤ y → Summable (fun i : ι ↦ ‖varkappa i / ((c i : ℂ) - d * y)‖) := by
    intro y hy
    have hinv := (h_inv_bd y hy).1
    refine ((hv.add hinv).div_const 2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_
    rw [norm_div, div_eq_mul_inv]
    have h2 := two_mul_le_add_sq ‖varkappa i‖ ‖(c i : ℂ) - d * y‖⁻¹
    linarith
  refine ⟨hsum_all, tendsto_sum_norm_div_of_inv_sq_bound varkappa hv
    (fun (y : ℝ) i ↦ (c i : ℂ) - d * (y : ℂ)) M hM_pos ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    exact h_inv_bd y hy
  · intro S
    have hbound : Tendsto (fun y : ℝ ↦ (∑ i ∈ S, ‖varkappa i‖) / y) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      ?_ hbound
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [norm_div]
    have hden : y ≤ ‖(c i : ℂ) - d * y‖ := by
      have habs_im : |((c i : ℂ) - d * y).im| = y := by
        simp [abs_mul, hd, abs_of_pos hy]
      calc y = |((c i : ℂ) - d * y).im| := habs_im.symm
        _ ≤ ‖(c i : ℂ) - d * y‖ := Complex.abs_im_le_norm _
    exact div_le_div_of_nonneg_left (norm_nonneg _) hy hden

/-- Along the real sequence `lam_k = k + shift`, if `c i - shift = m_shift i - 1/2` for an
injective `m_shift : ι → ℤ` and `∑ ‖varkappa i‖² < ∞`, then
`∑' i, ‖varkappa i / (c i - (k + shift))‖ → 0` as `k → ∞`. -/
theorem tendsto_sum_norm_div_sub_real {ι : Type*} (c : ι → ℝ) (m_shift : ι → ℤ)
    (hm_inj : Function.Injective m_shift) (shift : ℝ)
    (hc_eq : ∀ i : ι, c i - shift = (m_shift i : ℝ) - 1 / 2)
    {varkappa : ι → ℂ} (hv : Summable (fun i : ι ↦ ‖varkappa i‖ ^ 2)) :
    (∀ k : ℕ, Summable (fun i : ι ↦ ‖varkappa i / ((c i : ℂ) - ((k : ℝ) + shift))‖)) ∧
    Tendsto (fun k : ℕ ↦ ∑' i : ι, ‖varkappa i / ((c i : ℂ) - ((k : ℝ) + shift))‖)
      atTop (nhds 0) := by
  let M : ℝ := (∑' m : ℤ, ((m : ℝ) - 1 / 2)⁻¹ ^ 2) + 1
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∑' m : ℤ, ((m : ℝ) - 1 / 2)⁻¹ ^ 2 := tsum_nonneg fun _ ↦ by positivity
    linarith
  have h_inv_bd : ∀ k : ℕ,
      Summable (fun i : ι ↦ ‖(c i : ℂ) - ((k : ℝ) + shift)‖⁻¹ ^ 2) ∧
        ∑' i : ι, ‖(c i : ℂ) - ((k : ℝ) + shift)‖⁻¹ ^ 2 ≤ M := by
    intro k
    let m_map : ι → ℤ := fun i ↦ m_shift i - (k : ℤ)
    have hm_map_inj : Function.Injective m_map := fun a b h ↦
      hm_inj (by dsimp [m_map] at h; omega)
    have hnorm_eq : ∀ i : ι,
        ‖(c i : ℂ) - ((k : ℝ) + shift)‖⁻¹ ^ 2 = ((m_map i : ℝ) - 1 / 2)⁻¹ ^ 2 := by
      intro i
      have hsub : (c i : ℂ) - (((k : ℝ) : ℂ) + (shift : ℂ)) =
          (((c i - ((k : ℝ) + shift)) : ℝ) : ℂ) := by push_cast; rfl
      have hreal : c i - ((k : ℝ) + shift) = (m_map i : ℝ) - 1 / 2 := by
        have := hc_eq i
        simp only [m_map, Int.cast_sub, Int.cast_natCast]
        linarith
      rw [hsub, hreal, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs, ← inv_pow]
    have hsum_k : Summable (fun i : ι ↦ ‖(c i : ℂ) - ((k : ℝ) + shift)‖⁻¹ ^ 2) :=
      (summable_inv_sq_int_sub_half.comp_injective hm_map_inj).congr fun i ↦ (hnorm_eq i).symm
    have hle_k : ∑' i : ι, ‖(c i : ℂ) - ((k : ℝ) + shift)‖⁻¹ ^ 2 ≤ M := by
      simp only [hnorm_eq]
      have h1 := tsum_comp_le_tsum_of_inj summable_inv_sq_int_sub_half
        (fun _ ↦ sq_nonneg _) hm_map_inj
      simp only [Function.comp_def] at h1
      linarith
    exact ⟨hsum_k, hle_k⟩
  have hsum_all : ∀ k : ℕ,
      Summable (fun i : ι ↦ ‖varkappa i / ((c i : ℂ) - ((k : ℝ) + shift))‖) := by
    intro k
    have hinv := (h_inv_bd k).1
    refine ((hv.add hinv).div_const 2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_
    rw [norm_div, div_eq_mul_inv]
    have h2 := two_mul_le_add_sq ‖varkappa i‖ ‖(c i : ℂ) - ((k : ℝ) + shift)‖⁻¹
    linarith
  refine ⟨hsum_all, tendsto_sum_norm_div_of_inv_sq_bound varkappa hv
    (fun (k : ℕ) i ↦ (c i : ℂ) - ((k : ℝ) + shift)) M hM_pos (Eventually.of_forall h_inv_bd) ?_⟩
  intro S
  let C_S : ℝ := ∑ i ∈ S, ‖varkappa i‖
  let R_S : ℕ := S.sup fun i ↦ Nat.ceil |c i - shift|
  have hbound : Tendsto (fun k : ℕ ↦ C_S / ((k : ℝ) - R_S)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ (-(R_S : ℝ)) tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    ?_ hbound
  filter_upwards [eventually_ge_atTop (R_S + 1)] with k hk
  have hk_diff_pos : 0 < (k : ℝ) - R_S := by
    have : (R_S + 1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [norm_div]
  have hci : |c i - shift| ≤ (R_S : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Finset.le_sup (f := fun j ↦ Nat.ceil |c j - shift|) hi)
  have hsub_eq : ‖(c i : ℂ) - ((k : ℝ) + shift)‖ = |(c i - shift) - (k : ℝ)| := by
    have h1 : (c i : ℂ) - (((k : ℝ) : ℂ) + (shift : ℂ)) =
        (((c i - shift) - (k : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs]
  have hden : (k : ℝ) - R_S ≤ ‖(c i : ℂ) - ((k : ℝ) + shift)‖ := by
    rw [hsub_eq]
    have h1 := abs_sub_abs_le_abs_sub (k : ℝ) (c i - shift)
    rw [abs_of_nonneg (Nat.cast_nonneg k), abs_sub_comm (k : ℝ) (c i - shift)] at h1
    linarith
  exact div_le_div_of_nonneg_left (norm_nonneg _) hk_diff_pos hden

/-- Any complex affine function `z ↦ a - z` has growth order `≤ 0`. -/
theorem orderLE_const_sub_id (a : ℂ) :
    TauCeti.OrderLE (fun z : ℂ ↦ a - z) 0 := by
  refine TauCeti.orderLE_zero_of_isBigO_pow (n := 1) ?_
  refine IsBigO.of_bound 2 ?_
  filter_upwards [Filter.hasBasis_cobounded_norm.eventually_iff.mpr
    ⟨‖a‖, trivial, fun _ hz ↦ hz⟩] with z hz
  have h1 : ‖a - z‖ ≤ ‖a‖ + ‖z‖ := norm_sub_le a z
  have h2 : ‖z ^ 1‖ = ‖z‖ := by simp
  rw [h2]
  linarith

/-- Dividing a perturbed normalized product by its unperturbed counterpart yields the
`tprod` of `(1 + (lamSeq i - c i) / (c i - z))`. -/
theorem tprod_normProdFactor_div_eq {ι : Type*} (lamSeq : ι → ℂ) (c : ι → ℝ)
    (hc : ∀ i, c i ≠ 0) (hc_inv_sq : Summable (fun i ↦ (c i)⁻¹ ^ 2))
    (hdiff_sq : Summable (fun i ↦ ‖lamSeq i - (c i : ℂ)‖ ^ 2))
    {z : ℂ} (hz : ∀ i, (c i : ℂ) - z ≠ 0)
    (hprod_ne : (∏' i : ι, normProdFactor (fun i ↦ (c i : ℂ)) c i z) ≠ 0) :
    (∏' i : ι, normProdFactor lamSeq c i z) /
        (∏' i : ι, normProdFactor (fun i ↦ (c i : ℂ)) c i z) =
      ∏' i : ι, (1 + (lamSeq i - (c i : ℂ)) / ((c i : ℂ) - z)) := by
  have hm1 := multipliable_normProdFactor lamSeq c hc hc_inv_sq hdiff_sq z
  have hm2 := multipliable_normProdFactor (fun i ↦ (c i : ℂ)) c hc hc_inv_sq (by simp) z
  rw [← hm1.tprod_div₀ hm2 hprod_ne]
  refine tprod_congr fun i ↦ ?_
  have hci : (c i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hc i)
  have hzi : (c i : ℂ) - z ≠ 0 := hz i
  have hexp : Complex.exp (z / (c i : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  simp only [normProdFactor_def]
  field_simp [hci, hzi, hexp]
  ring

end Papers.arxiv_2308_08439
