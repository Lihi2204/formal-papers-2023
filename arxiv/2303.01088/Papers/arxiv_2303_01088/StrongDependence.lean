module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhijun Ning, Zhongquan Tan, "The asymptotic
   relation between the first crossing point and the last exit time of Gaussian order statistics
   sequences", arXiv:2303.01088, https://arxiv.org/abs/2303.01088. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01088.Defs
public import Papers.arxiv_2303_01088.EquicorrelatedLimits
public import PaperLib.Probability.Gaussian.OrderStatComparison
public import PaperLib.Probability.Gaussian.PolyaKernel
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Strongly Dependent Limits for Gaussian Order Statistics

Formalizes Theorem 2.2 (parts 1 and 2, joint and marginal limits) and Corollary 2.1 (part 2) of
Ning and Tan, *"The asymptotic relation between the first crossing point and the last exit time
of Gaussian order statistics sequences"* (`arXiv:2303.01088v1`). All results use standard Lean
axioms.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_01088

public section

/-! ### 1. Asymptotic Estimates for Strong-Dependence Thresholds and Discrete Tail Sums -/

private noncomputable def strongU (d r : ℕ) (γ a β : ℝ) : ℝ :=
  (normB d r β (normRho γ β) + Real.sqrt (normRho γ β) * a) * β⁻¹

private theorem tendsto_log_inv_nhdsGT_sd : Tendsto (fun β : ℝ ↦ Real.log β⁻¹) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

private theorem tendsto_zero_of_eventually_le_mul {α : Type*} {l : Filter α} {f : α → ℝ}
    {C : ℝ} (hC : 0 < C) (hnn : ∀ᶠ x in l, 0 ≤ f x)
    (hle : ∀ η : ℝ, 0 < η → ∀ᶠ x in l, f x ≤ C * η) : Tendsto f l (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hnn, hle (ε / (2 * C)) (by positivity)] with x hx0 hxu
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]
  have : C * (ε / (2 * C)) = ε / 2 := by field_simp [hC.ne']
  linarith

private theorem tendsto_of_trunc_and_comp {f g h : ℝ → ℝ} {L : ℝ}
    (htrunc : Tendsto (fun β ↦ |f β - g β|) (𝓝[>] 0) (𝓝 0))
    (hcomp : Tendsto (fun β ↦ |g β - h β|) (𝓝[>] 0) (𝓝 0))
    (hlim : Tendsto h (𝓝[>] 0) (𝓝 L)) : Tendsto f (𝓝[>] 0) (𝓝 L) := by
  rw [Metric.tendsto_nhds] at htrunc hcomp hlim ⊢; intro ε hε
  filter_upwards [htrunc (ε / 3) (by positivity), hcomp (ε / 3) (by positivity),
    hlim (ε / 3) (by positivity)] with β h1 h2 h3
  rw [Real.dist_eq, sub_zero, abs_abs] at h1 h2; rw [Real.dist_eq] at h3 ⊢
  linarith [abs_sub_le (f β) (g β) L, abs_sub_le (g β) (h β) L]

private theorem normRho_pos_lt_half {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 < normRho γ β ∧ normRho γ β < 1 / 2 := by
  filter_upwards [eventually_log_inv_eq_abs_log,
    tendsto_log_inv_nhdsGT_sd.eventually_gt_atTop (2 * γ)] with β hL hL2
  rw [normRho_apply, ← hL]
  exact ⟨div_pos hγ (by linarith), (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩

private theorem normRho_bdd_pos {γ : ℝ} (hγ : 0 < γ) :
    ∃ c < 1, ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 < normRho γ β ∧ normRho γ β < c :=
  ⟨1 / 2, by norm_num, normRho_pos_lt_half hγ⟩

private theorem inv_sqrt_mul_self {x : ℝ} (hx : 0 < x) : (Real.sqrt x)⁻¹ * x = Real.sqrt x :=
  mul_left_cancel₀ (Real.sqrt_pos.mpr hx).ne' (by
    rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hx).ne', one_mul,
      Real.mul_self_sqrt hx.le])

private theorem tendsto_normRho_zero (γ : ℝ) : Tendsto (normRho γ) (𝓝[>] 0) (𝓝 0) :=
  ((tendsto_const_nhds (x := γ)).div_atTop tendsto_log_inv_nhdsGT_sd).congr'
    (eventually_log_inv_eq_abs_log.mono fun β hL ↦ by rw [normRho_apply, hL])

private theorem tendsto_normA_h_div_sqrt_log {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d) {γ : ℝ}
    (hγ : 0 < γ) :
    Tendsto (fun β ↦ normA d r (β / Real.sqrt (1 - normRho γ β)) /
        Real.sqrt ((2 / (r : ℝ)) * Real.log β⁻¹)) (𝓝[>] 0) (𝓝 1) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hρ_bdd := normRho_bdd_half hγ
  have hh_nhds := tendsto_scaled_step hρ_bdd
  have h1m : Tendsto (fun β ↦ 1 - normRho γ β) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_normRho_zero γ)
  have hlog_rat : Tendsto (fun β ↦ Real.log (β / Real.sqrt (1 - normRho γ β))⁻¹ / Real.log β⁻¹)
      (𝓝[>] 0) (𝓝 1) := by
    have hsqrt1 : Tendsto (fun β ↦ Real.sqrt (1 - normRho γ β)) (𝓝[>] 0) (𝓝 1) := by
      simpa only [Function.comp_def, Real.sqrt_one] using
        (Real.continuous_sqrt.tendsto 1).comp h1m
    have hnum : Tendsto (fun β ↦ Real.log (Real.sqrt (1 - normRho γ β))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hsqrt1
    have hbase : Tendsto (fun β ↦ 1 + Real.log (Real.sqrt (1 - normRho γ β)) / Real.log β⁻¹)
        (𝓝[>] 0) (𝓝 1) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add (hnum.div_atTop tendsto_log_inv_nhdsGT_sd)
    refine hbase.congr' ?_; rcases hρ_bdd with ⟨_, _, hρc⟩
    filter_upwards [self_mem_nhdsWithin, hρc, tendsto_log_inv_nhdsGT_sd.eventually_gt_atTop 0]
      with β (hβ : 0 < β) hρβ hL
    have hs : 0 < Real.sqrt (1 - normRho γ β) := Real.sqrt_pos.mpr (by linarith [hρβ.2])
    rw [show (β / Real.sqrt (1 - normRho γ β))⁻¹ = Real.sqrt (1 - normRho γ β) * β⁻¹ by
        rw [inv_div, div_eq_mul_inv],
      Real.log_mul hs.ne' (inv_pos.mpr hβ).ne', add_div, div_self hL.ne']; ring
  have hprod := ((tendsto_normA_div_sqrt_log hr₁ hrd).comp hh_nhds).mul
    (by simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp hlog_rat)
  rw [one_mul] at hprod; refine hprod.congr' ?_
  filter_upwards [tendsto_log_inv_nhdsGT_sd.eventually_gt_atTop 0,
    (tendsto_log_inv_nhdsGT_sd.comp hh_nhds).eventually_gt_atTop 0] with β hL hLh
  dsimp only [Function.comp_def] at hLh ⊢
  have h2r : 0 < 2 / (r : ℝ) := by positivity
  rw [Real.sqrt_div hLh.le, Real.sqrt_mul h2r.le, Real.sqrt_mul h2r.le, div_mul_div_comm,
    mul_right_comm _ (Real.sqrt (Real.log (β / Real.sqrt (1 - normRho γ β))⁻¹)),
    mul_div_mul_right _ _ (Real.sqrt_pos.mpr hLh).ne']

private theorem strong_t0_asymptotics {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d) {γ : ℝ} (hγ : 0 < γ)
    (a : ℝ) :
    let t₀ : ℝ → ℝ := fun β ↦ β * strongU d r γ a β
    Tendsto (fun β ↦ t₀ β / Real.sqrt ((2 / (r : ℝ)) * Real.log β⁻¹)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto t₀ (𝓝[>] 0) atTop ∧ Tendsto (fun β ↦ β * t₀ β) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun β ↦ ((r : ℝ) / 2) * (t₀ β) ^ 2 / Real.log β⁻¹) (𝓝[>] 0) (𝓝 1) ∧
    ∃ C₁ > 0, ∀ᶠ β in 𝓝[>] (0 : ℝ),
      Real.exp (-((r : ℝ) / 2) * (t₀ β) ^ 2) ≤ C₁ * β * (Real.sqrt (Real.log β⁻¹)) ^ (r + 1) := by
  intro t₀
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2r_pos : (0 : ℝ) < 2 / (r : ℝ) := by positivity
  have hch_pos : (0 : ℝ) < (Nat.choose d r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrd)
  let h : ℝ → ℝ := fun β ↦ β / Real.sqrt (1 - normRho γ β)
  have hρ_bdd := normRho_bdd_half hγ; have hh_nhds := tendsto_scaled_step hρ_bdd
  have hρ0 := tendsto_normRho_zero γ
  have h1m : Tendsto (fun β ↦ Real.sqrt (1 - normRho γ β)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun β ↦ 1 - normRho γ β) (𝓝[>] 0) (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hρ0
    simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp h1
  have hsqrtρ : Tendsto (fun β ↦ Real.sqrt (normRho γ β)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hρ0
  have hsqrtL : Tendsto (fun β ↦ Real.sqrt ((2 / (r : ℝ)) * Real.log β⁻¹)) (𝓝[>] 0) atTop :=
    Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop h2r_pos tendsto_log_inv_nhdsGT_sd)
  have hA_rat := tendsto_normA_h_div_sqrt_log hr₁ hrd hγ
  have ht₀_eq : ∀ᶠ β in 𝓝[>] (0 : ℝ),
      t₀ β = Real.sqrt (1 - normRho γ β) * normA d r (h β) + Real.sqrt (normRho γ β) * a := by
    filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
    dsimp only [t₀, strongU, h]; rw [normB_apply]; field_simp [hβ.ne']
  have ht₀_rat : Tendsto (fun β ↦ t₀ β / Real.sqrt ((2 / (r : ℝ)) * Real.log β⁻¹))
      (𝓝[>] 0) (𝓝 1) := by
    have h1 := (h1m.mul hA_rat).add
      ((hsqrtρ.mul (tendsto_const_nhds (x := a))).div_atTop hsqrtL)
    simp only [one_mul, add_zero] at h1
    exact h1.congr' (ht₀_eq.mono fun β heq ↦ by
      dsimp only [h] at heq ⊢; rw [heq, add_div, mul_div_assoc, mul_div_assoc])
  have ht₀_top : Tendsto t₀ (𝓝[>] 0) atTop :=
    (Filter.Tendsto.pos_mul_atTop zero_lt_one ht₀_rat hsqrtL).congr'
      (hsqrtL.eventually_gt_atTop 0 |>.mono fun _ hL ↦ div_mul_cancel₀ _ hL.ne')
  have hβt₀ : Tendsto (fun β ↦ β * t₀ β) (𝓝[>] 0) (𝓝 0) := by
    have hlim := ((h1m.mul h1m).mul ((tendsto_beta_mul_normA_zero hr₁ hrd).comp hh_nhds)).add
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul
        (hsqrtρ.mul (tendsto_const_nhds (x := a))))
    simp only [mul_zero, zero_mul, add_zero] at hlim
    refine hlim.congr' ?_; rcases hρ_bdd with ⟨_, _, hρc⟩
    filter_upwards [ht₀_eq, hρc] with β heq hρβ
    have hs : Real.sqrt (1 - normRho γ β) ≠ 0 := (Real.sqrt_pos.mpr (by linarith [hρβ.2])).ne'
    rw [heq, mul_add]; dsimp only [Function.comp_def, h]; congr 1; field_simp [hs]
  have hsq_rat : Tendsto (fun β ↦ ((r : ℝ) / 2) * (t₀ β) ^ 2 / Real.log β⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hsq := ht₀_rat.pow 2; rw [one_pow] at hsq
    refine hsq.congr' (tendsto_log_inv_nhdsGT_sd.eventually_gt_atTop 0 |>.mono fun β hL ↦ ?_)
    rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hr_pos.ne', hL.ne']
  refine ⟨ht₀_rat, ht₀_top, hβt₀, hsq_rat, ?_⟩
  let C₀ : ℝ := (Nat.choose d r : ℝ) * (2 * Real.pi) ^ (-(r : ℝ) / 2) * (r : ℝ)⁻¹
  have hC₀_pos : 0 < C₀ := by positivity
  have hpref := tendsto_normA_prefactor hr₁ hrd hh_nhds
  have hA_top : Tendsto (fun β ↦ normA d r (h β)) (𝓝[>] 0) atTop :=
    (tendsto_normA_atTop hr₁ hrd).comp hh_nhds
  have hρA_lim : Tendsto (fun β ↦ normRho γ β * (normA d r (h β)) ^ 2)
      (𝓝[>] 0) (𝓝 (2 / (r : ℝ) * γ)) := by
    have h1 := ((tendsto_const_nhds (x := 2 / (r : ℝ))).mul
      (tendsto_normRho_mul_abs_log γ)).mul (hA_rat.pow 2)
    simp only [one_pow, mul_one] at h1; refine h1.congr' ?_
    filter_upwards [eventually_log_inv_eq_abs_log,
      tendsto_log_inv_nhdsGT_sd.eventually_gt_atTop 0] with β hL hLpos
    dsimp only [h]
    have hL' : Real.log (1 / β) ≠ 0 := by rw [one_div]; exact hLpos.ne'
    rw [← hL, div_pow, Real.sq_sqrt (by positivity)]; field_simp [hr_pos.ne', hLpos.ne', hL']
  have hsqrtρA_lim : Tendsto (fun β ↦ Real.sqrt (normRho γ β) * normA d r (h β))
      (𝓝[>] 0) (𝓝 (Real.sqrt (2 / (r : ℝ) * γ))) := by
    refine ((Real.continuous_sqrt.tendsto _).comp hρA_lim).congr' ?_
    rcases hρ_bdd with ⟨_, _, hρc⟩
    filter_upwards [hρc, hA_top.eventually_gt_atTop 0] with β hρβ hAp
    dsimp only [Function.comp_def]; rw [Real.sqrt_mul hρβ.1, Real.sqrt_sq hAp.le]
  let M₀ : ℝ := γ + (r : ℝ) * (Real.sqrt (2 / (r : ℝ) * γ) + 1) * |a| + 2
  refine ⟨Real.exp M₀ * (4 / C₀) * (2 * Real.sqrt (2 / (r : ℝ))) ^ (r + 1), by positivity, ?_⟩
  rcases hρ_bdd with ⟨c, hc1, hρc⟩
  filter_upwards [self_mem_nhdsWithin, hρc, hA_top.eventually_gt_atTop 0,
    tendsto_log_inv_nhdsGT_sd.eventually_gt_atTop 0, ht₀_eq,
    h1m.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)),
    hA_rat.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
    hpref.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
    hρA_lim.eventually (Iio_mem_nhds (show 2 / (r : ℝ) * γ < 2 / (r : ℝ) * γ + 2 / (r : ℝ) by
      linarith)),
    hsqrtρA_lim.eventually (Iio_mem_nhds (show Real.sqrt (2 / (r : ℝ) * γ) <
      Real.sqrt (2 / (r : ℝ) * γ) + 1 by linarith))]
    with β (hβ : 0 < β) hρβ hAp hLpos heq h1m_half hA2 hpref2 hρA2 hsρA1
  set A : ℝ := normA d r (h β); set L : ℝ := Real.log β⁻¹
  have h1m_pos : 0 < 1 - normRho γ β := by linarith [hρβ.2]
  have hs1m : 0 < Real.sqrt (1 - normRho γ β) := Real.sqrt_pos.mpr h1m_pos
  have hdiff : ((r : ℝ) / 2) * A ^ 2 - ((r : ℝ) / 2) * (t₀ β) ^ 2 ≤ M₀ := by
    have hsq_t : (t₀ β) ^ 2 = (1 - normRho γ β) * A ^ 2 +
        2 * Real.sqrt (1 - normRho γ β) * (Real.sqrt (normRho γ β) * A) * a +
        normRho γ β * a ^ 2 := by
      rw [heq]; ring_nf; rw [Real.sq_sqrt h1m_pos.le, Real.sq_sqrt hρβ.1]; ring
    have h1 : ((r : ℝ) / 2) * (normRho γ β * A ^ 2) ≤ γ + 1 := by
      have := mul_le_mul_of_nonneg_left hρA2.le (show 0 ≤ (r : ℝ) / 2 by positivity)
      rwa [show (r : ℝ) / 2 * (2 / (r : ℝ) * γ + 2 / (r : ℝ)) = γ + 1 by
        field_simp [hr_pos.ne']] at this
    have h2 : -(Real.sqrt (1 - normRho γ β) * (Real.sqrt (normRho γ β) * A) * a) ≤
        (Real.sqrt (2 / (r : ℝ) * γ) + 1) * |a| := by
      have hnn : 0 ≤ Real.sqrt (normRho γ β) * A := mul_nonneg (Real.sqrt_nonneg _) hAp.le
      have habs : |Real.sqrt (1 - normRho γ β) * (Real.sqrt (normRho γ β) * A) * a| ≤
          (Real.sqrt (2 / (r : ℝ) * γ) + 1) * |a| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hs1m.le, abs_of_nonneg hnn]
        have hle1 : Real.sqrt (1 - normRho γ β) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hρβ.1])
        exact mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_left hnn hle1).trans hsρA1.le) (abs_nonneg a)
      linarith [neg_le_abs (Real.sqrt (1 - normRho γ β) * (Real.sqrt (normRho γ β) * A) * a)]
    have h3 : 0 ≤ ((r : ℝ) / 2) * (normRho γ β * a ^ 2) :=
      mul_nonneg (by positivity) (mul_nonneg hρβ.1 (sq_nonneg a))
    have hrew : ((r : ℝ) / 2) * A ^ 2 - ((r : ℝ) / 2) * (t₀ β) ^ 2 =
        ((r : ℝ) / 2) * (normRho γ β * A ^ 2) +
        (r : ℝ) * (-(Real.sqrt (1 - normRho γ β) * (Real.sqrt (normRho γ β) * A) * a)) -
        ((r : ℝ) / 2) * (normRho γ β * a ^ 2) := by rw [hsq_t]; ring
    rw [hrew]; dsimp only [M₀]; nlinarith [mul_le_mul_of_nonneg_left h2 hr_pos.le]
  have hApow : A ^ (r + 1) ≤
      (2 * Real.sqrt (2 / (r : ℝ))) ^ (r + 1) * (Real.sqrt L) ^ (r + 1) := by
    rw [← mul_pow]
    have h1 := ((div_lt_iff₀ (Real.sqrt_pos.mpr (mul_pos h2r_pos hLpos))).mp hA2).le
    rw [Real.sqrt_mul h2r_pos.le] at h1; exact pow_le_pow_left₀ hAp.le (by linarith) (r + 1)
  have hpref_le : Real.exp (-((r : ℝ) / 2) * A ^ 2) ≤ (2 / C₀) * h β * A ^ (r + 1) := by
    have hh_pos : 0 < h β := div_pos hβ hs1m
    have hpow : A ^ (-((r : ℝ) + 1)) = (A ^ (r + 1))⁻¹ := by
      rw [Real.rpow_neg hAp.le, show ((r : ℝ) + 1) = ((r + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have hpref2' : C₀ * (h β)⁻¹ * (A ^ (r + 1))⁻¹ * Real.exp (-((r : ℝ) / 2) * A ^ 2) < 2 := by
      dsimp only [C₀, h]; rw [show -((r : ℝ) / 2) = -(r : ℝ) / 2 by ring, ← hpow]; exact hpref2
    have hmul := (mul_lt_mul_of_pos_right hpref2' (mul_pos hh_pos (pow_pos hAp (r + 1)))).le
    rw [show C₀ * (h β)⁻¹ * (A ^ (r + 1))⁻¹ * Real.exp (-((r : ℝ) / 2) * A ^ 2) *
        (h β * A ^ (r + 1)) = C₀ * Real.exp (-((r : ℝ) / 2) * A ^ 2) by
      field_simp [hh_pos.ne', (pow_pos hAp (r + 1)).ne']] at hmul
    rw [show (2 / C₀) * h β * A ^ (r + 1) = (2 * (h β * A ^ (r + 1))) / C₀ by ring,
      le_div_iff₀ hC₀_pos]; linarith
  have hh_le : h β ≤ 2 * β := by dsimp only [h]; rw [div_le_iff₀ hs1m]; nlinarith
  calc Real.exp (-((r : ℝ) / 2) * (t₀ β) ^ 2)
      = Real.exp (((r : ℝ) / 2) * A ^ 2 - ((r : ℝ) / 2) * (t₀ β) ^ 2) *
          Real.exp (-((r : ℝ) / 2) * A ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp M₀ * ((2 / C₀) * (2 * β) *
          ((2 * Real.sqrt (2 / (r : ℝ))) ^ (r + 1) * (Real.sqrt L) ^ (r + 1))) := by
        refine mul_le_mul (Real.exp_le_exp.mpr hdiff) ?_ (Real.exp_nonneg _) (Real.exp_nonneg _)
        exact hpref_le.trans (mul_le_mul (mul_le_mul_of_nonneg_left hh_le (by positivity))
          hApow (pow_nonneg hAp.le _) (by positivity))
    _ = Real.exp M₀ * (4 / C₀) * (2 * Real.sqrt (2 / (r : ℝ))) ^ (r + 1) * β *
          (Real.sqrt L) ^ (r + 1) := by ring

private theorem window_single_sum_bound {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d) {γ : ℝ} (hγ : 0 < γ)
    (a : ℝ) (p : ℕ) {c : ℝ → ℝ} {c_min c_max : ℝ} (hc_min : 0 < c_min)
    (hc_bdd : ∀ᶠ β in 𝓝[>] (0 : ℝ), c_min ≤ c β ∧ c β ≤ c_max) :
    ∀ᶠ β in 𝓝[>] (0 : ℝ),
      ∑ m ∈ Finset.range (⌈strongU d r γ a β + β⁻¹⌉₊ - ⌈strongU d r γ a β⌉₊),
        ((β * ((⌈strongU d r γ a β⌉₊ + m : ℕ) : ℝ)) ^ p)⁻¹ *
          Real.exp (-c β * (β * ((⌈strongU d r γ a β⌉₊ + m : ℕ) : ℝ)) ^ 2) ≤
      (c_min * β)⁻¹ * ((β * strongU d r γ a β) ^ (p + 1))⁻¹ *
        Real.exp (-c β * (β * strongU d r γ a β) ^ 2) := by
  have ⟨_, ht₀_top, hβt₀, _, _⟩ := strong_t0_asymptotics hr₁ hrd hγ a
  have h1 : ∀ᶠ β in 𝓝[>] (0 : ℝ), 2 * max c_max 1 * (β * (β * strongU d r γ a β)) < 1 := by
    have h0 : Tendsto (fun β ↦ 2 * max c_max 1 * (β * (β * strongU d r γ a β)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := 2 * max c_max 1)).mul hβt₀
    exact h0.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [self_mem_nhdsWithin, hc_bdd, ht₀_top.eventually_gt_atTop 0, h1]
    with β (hβ : 0 < β) hcb ht₀ hsmall
  have hc_pos : 0 < c β := hc_min.trans_le hcb.1
  set u := strongU d r γ a β; set t : ℝ := β * u
  have hterm : ∀ m : ℕ, ((β * ((⌈u⌉₊ + m : ℕ) : ℝ)) ^ p)⁻¹ *
        Real.exp (-c β * (β * ((⌈u⌉₊ + m : ℕ) : ℝ)) ^ 2) ≤
      (t + (m : ℝ) * β) ^ (-(p : ℝ)) * Real.exp (-c β * (t + (m : ℝ) * β) ^ 2) := fun m ↦ by
    have hge : t + (m : ℝ) * β ≤ β * ((⌈u⌉₊ + m : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left (Nat.le_ceil u) hβ.le; dsimp only [t]; push_cast; linarith
    have htm : 0 < t + (m : ℝ) * β := by positivity
    have hpow : ((β * ((⌈u⌉₊ + m : ℕ) : ℝ)) ^ p)⁻¹ ≤ (t + (m : ℝ) * β) ^ (-(p : ℝ)) := by
      rw [Real.rpow_neg htm.le, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos htm p) (pow_le_pow_left₀ htm.le hge p)
    have hsq : (t + (m : ℝ) * β) ^ 2 ≤ (β * ((⌈u⌉₊ + m : ℕ) : ℝ)) ^ 2 := by nlinarith
    exact mul_le_mul hpow (Real.exp_le_exp.mpr (by nlinarith))
      (Real.exp_nonneg _) (Real.rpow_nonneg htm.le _)
  have hsum_le : ∑ m ∈ Finset.range (⌈u + β⁻¹⌉₊ - ⌈u⌉₊), ((β * ((⌈u⌉₊ + m : ℕ) : ℝ)) ^ p)⁻¹ *
        Real.exp (-c β * (β * ((⌈u⌉₊ + m : ℕ) : ℝ)) ^ 2) ≤
      ∑' m : ℕ, ((t / β + (m : ℝ)) * β) ^ (-(p : ℝ)) *
        Real.exp (-c β * ((t / β + (m : ℝ)) * β) ^ 2) := by
    have hrew : (fun m : ℕ ↦ ((t / β + (m : ℝ)) * β) ^ (-(p : ℝ)) *
          Real.exp (-c β * ((t / β + (m : ℝ)) * β) ^ 2)) =
        fun m : ℕ ↦ (t + (m : ℝ) * β) ^ (-(p : ℝ)) * Real.exp (-c β * (t + (m : ℝ) * β) ^ 2) := by
      ext m; rw [add_mul, div_mul_cancel₀ _ hβ.ne']
    rw [hrew]
    exact (Finset.sum_le_sum fun m _ ↦ hterm m).trans
      ((summable_pow_exp_step hβ hc_pos (Nat.cast_nonneg p) ht₀).sum_le_tsum _ fun _ _ ↦ by
        positivity)
  have hup := tsum_pow_exp_neg_sq_le (u := t / β) hβ hc_pos (Nat.cast_nonneg p) (div_pos ht₀ hβ)
  rw [div_mul_cancel₀ _ hβ.ne'] at hup
  have h2c : 2 * c β * (t / β) * β ^ 2 ≤ 1 := by
    rw [show 2 * c β * (t / β) * β ^ 2 = 2 * c β * (β * t) by field_simp [hβ.ne']]
    exact (mul_le_mul_of_nonneg_right (by linarith [hcb.2, le_max_left c_max 1])
      (by positivity)).trans (Set.mem_Iio.mp hsmall).le
  have hfac : 1 + (2 * c β * (t / β) * β ^ 2)⁻¹ ≤ (c_min * β * t)⁻¹ := by
    have h1 : 1 ≤ (2 * c β * (t / β) * β ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).mpr h2c
    have h2 : 2 * (2 * c β * (t / β) * β ^ 2)⁻¹ = (c β * β * t)⁻¹ := by
      field_simp [hc_pos.ne', hβ.ne', ht₀.ne']
    have h3 : (c β * β * t)⁻¹ ≤ (c_min * β * t)⁻¹ :=
      inv_anti₀ (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcb.1 hβ.le) ht₀.le)
    linarith
  refine (hsum_le.trans hup).trans ?_
  have hrp : t ^ (-(p : ℝ)) = (t ^ p)⁻¹ := by rw [Real.rpow_neg ht₀.le, Real.rpow_natCast]
  calc t ^ (-(p : ℝ)) * Real.exp (-c β * t ^ 2) * (1 + (2 * c β * (t / β) * β ^ 2)⁻¹)
      ≤ t ^ (-(p : ℝ)) * Real.exp (-c β * t ^ 2) * (c_min * β * t)⁻¹ :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = (c_min * β)⁻¹ * (t ^ (p + 1))⁻¹ * Real.exp (-c β * t ^ 2) := by
        rw [hrp, pow_succ]; field_simp [hc_min.ne', hβ.ne', ht₀.ne']; ring

private theorem window_single_sum_r_bound {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d) {γ : ℝ}
    (hγ : 0 < γ) (a : ℝ) {w : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 ≤ w β ∧ w β ≤ M / Real.log β⁻¹) :
    ∃ C > 0, ∀ᶠ β in 𝓝[>] (0 : ℝ),
      ∑ m ∈ Finset.range (⌈strongU d r γ a β + β⁻¹⌉₊ - ⌈strongU d r γ a β⌉₊),
        ((β * ((⌈strongU d r γ a β⌉₊ + m : ℕ) : ℝ)) ^ (r - 1))⁻¹ *
          Real.exp (-((r : ℝ) / 2 / (1 + w β)) *
            (β * ((⌈strongU d r γ a β⌉₊ + m : ℕ) : ℝ)) ^ 2) ≤
      C * Real.sqrt (Real.log β⁻¹) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have ⟨ht₀_rat, _, _, hsq_rat, C₁, hC₁, hexp_le⟩ := strong_t0_asymptotics hr₁ hrd hγ a
  have hc_bdd : ∀ᶠ β in 𝓝[>] (0 : ℝ), (r : ℝ) / 4 ≤ (r : ℝ) / 2 / (1 + w β) ∧
      (r : ℝ) / 2 / (1 + w β) ≤ (r : ℝ) / 2 := by
    filter_upwards [hw, tendsto_log_inv_nhdsGT_sd.eventually_gt_atTop (max M 1)] with β hwb hL
    have hLpos : 0 < Real.log β⁻¹ := zero_lt_one.trans_le ((le_max_right M 1).trans hL.le)
    have hw1 : w β ≤ 1 := hwb.2.trans ((div_le_one hLpos).mpr ((le_max_left M 1).trans hL.le))
    exact ⟨by rw [div_le_div_iff₀ (by norm_num) (by linarith [hwb.1])]; nlinarith,
      div_le_self (by positivity) (by linarith [hwb.1])⟩
  have hsum := window_single_sum_bound hr₁ hrd hγ a (r - 1) (c := fun β ↦ (r : ℝ) / 2 / (1 + w β))
    (c_min := (r : ℝ) / 4) (c_max := (r : ℝ) / 2) (by positivity) hc_bdd
  let c₀ : ℝ := (1 / 2) * Real.sqrt (2 / (r : ℝ))
  have hc₀_pos : 0 < c₀ := by positivity
  refine ⟨((r : ℝ) / 4)⁻¹ * (c₀ ^ r)⁻¹ * (Real.exp (2 * M) * C₁), by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hsum, hw, hexp_le,
    tendsto_log_inv_nhdsGT_sd.eventually_gt_atTop 0,
    ht₀_rat.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)),
    hsq_rat.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num))]
    with β (hβ : 0 < β) hsumβ hwb hexpβ hLpos ht_half hsq2
  set L : ℝ := Real.log β⁻¹; set t : ℝ := β * strongU d r γ a β
  have h2r : 0 < 2 / (r : ℝ) := by positivity
  have ht_ge : c₀ * Real.sqrt L ≤ t := by
    have h1 := ((lt_div_iff₀ (Real.sqrt_pos.mpr (mul_pos h2r hLpos))).mp ht_half).le
    rw [Real.sqrt_mul h2r.le] at h1; dsimp only [c₀]; linarith
  have ht_pow : (t ^ (r - 1 + 1))⁻¹ ≤ (c₀ ^ r)⁻¹ * ((Real.sqrt L) ^ r)⁻¹ := by
    rw [Nat.sub_add_cancel hr₁, ← mul_inv, ← mul_pow]
    exact inv_anti₀ (pow_pos (mul_pos hc₀_pos (Real.sqrt_pos.mpr hLpos)) r)
      (pow_le_pow_left₀ (by positivity) ht_ge r)
  have hsq_le : ((r : ℝ) / 2) * t ^ 2 ≤ 2 * L := ((div_lt_iff₀ hLpos).mp hsq2).le
  have hexp_w : Real.exp (-((r : ℝ) / 2 / (1 + w β)) * t ^ 2) ≤
      Real.exp (2 * M) * Real.exp (-((r : ℝ) / 2) * t ^ 2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have h1 : -((r : ℝ) / 2 / (1 + w β)) * t ^ 2 - (-((r : ℝ) / 2) * t ^ 2) =
        (w β / (1 + w β)) * (((r : ℝ) / 2) * t ^ 2) := by
      field_simp [show (1 + w β : ℝ) ≠ 0 by linarith [hwb.1]]; ring
    have h3 : (w β / (1 + w β)) * (((r : ℝ) / 2) * t ^ 2) ≤ (M / L) * (2 * L) :=
      mul_le_mul ((div_le_self hwb.1 (by linarith [hwb.1])).trans hwb.2) hsq_le
        (by positivity) (by positivity)
    rw [show (M / L) * (2 * L) = 2 * M by field_simp [hLpos.ne']] at h3; linarith
  refine hsumβ.trans ?_
  calc ((r : ℝ) / 4 * β)⁻¹ * (t ^ (r - 1 + 1))⁻¹ *
          Real.exp (-((r : ℝ) / 2 / (1 + w β)) * t ^ 2)
      ≤ ((r : ℝ) / 4 * β)⁻¹ * ((c₀ ^ r)⁻¹ * ((Real.sqrt L) ^ r)⁻¹) *
          (Real.exp (2 * M) * (C₁ * β * (Real.sqrt L) ^ (r + 1))) := by
        gcongr; exact hexp_w.trans (mul_le_mul_of_nonneg_left hexpβ (Real.exp_nonneg _))
    _ = ((r : ℝ) / 4)⁻¹ * (c₀ ^ r)⁻¹ * (Real.exp (2 * M) * C₁) * Real.sqrt L := by
        rw [pow_succ]; field_simp [hr_pos.ne', hβ.ne', hc₀_pos.ne', (Real.sqrt_pos.mpr hLpos).ne']

/-! ### 2. Vanishing of the Same-Window and Cross-Window Comparison Sums -/

private noncomputable def pairTerm (r : ℕ) (r_cov : ℕ → ℝ) (ρ β : ℝ) (k₁ k₂ lag : ℕ) : ℝ :=
  |r_cov lag - ρ| / ((β * (k₁ : ℝ)) * (β * (k₂ : ℝ))) ^ (r - 1) *
    Real.exp (-(r : ℝ) * ((β * (k₁ : ℝ)) ^ 2 + (β * (k₂ : ℝ)) ^ 2) /
      (2 * (1 + max |r_cov lag| ρ)))

private theorem pairTerm_nonneg (r : ℕ) (r_cov : ℕ → ℝ) (ρ β : ℝ) {k₁ k₂ lag : ℕ}
    (hβ : 0 ≤ β) : 0 ≤ pairTerm r r_cov ρ β k₁ k₂ lag := by dsimp only [pairTerm]; positivity

private theorem pairTerm_symm (r : ℕ) (r_cov : ℕ → ℝ) (ρ β : ℝ) (k₁ k₂ lag : ℕ) :
    pairTerm r r_cov ρ β k₁ k₂ lag = pairTerm r r_cov ρ β k₂ k₁ lag := by
  dsimp only [pairTerm]; rw [mul_comm (β * (k₁ : ℝ)), add_comm ((β * (k₁ : ℝ)) ^ 2)]

private noncomputable def sameWindowSum (d r : ℕ) (r_cov : ℕ → ℝ) (γ a β : ℝ) : ℝ :=
  let u := strongU d r γ a β; let N := ⌈u + β⁻¹⌉₊ - ⌈u⌉₊
  ∑ m₁ ∈ Finset.range N, ∑ m₂ ∈ (Finset.range N).filter (m₁ < ·),
    pairTerm r r_cov (normRho γ β) β (⌈u⌉₊ + m₁) (⌈u⌉₊ + m₂) (m₂ - m₁)

private noncomputable def crossWindowSum (d r : ℕ) (r_cov : ℕ → ℝ) (γ ax ay β : ℝ) : ℝ :=
  let ux := strongU d r γ ax β; let uy := strongU d r γ ay β
  ∑ m₁ ∈ Finset.range (⌈ux + β⁻¹⌉₊ - ⌈ux⌉₊), ∑ m₂ ∈ Finset.range (⌈uy + β⁻¹⌉₊ - ⌈uy⌉₊),
    pairTerm r r_cov (normRho γ β) β (⌈ux⌉₊ + m₁) (⌈uy⌉₊ + m₂) ((⌈ux⌉₊ + m₁) + (⌈uy⌉₊ + m₂))

private theorem tendsto_r_cov_zero {r_cov : ℕ → ℝ} {γ : ℝ}
    (hstrong : Tendsto (fun n : ℕ ↦ r_cov n * Real.log n) atTop (𝓝 γ)) :
    Tendsto r_cov atTop (𝓝 0) :=
  let hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  (hstrong.div_atTop hlog).congr'
    (hlog.eventually_gt_atTop 0 |>.mono fun _ hL ↦ mul_div_cancel_right₀ _ hL.ne')

private theorem pairTerm_le_diag {r : ℕ} {r_cov : ℕ → ℝ} {ρ β w : ℝ} {k₁ k₂ lag : ℕ}
    (hβ : 0 < β) (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂)
    (hw : max |r_cov lag| ρ ≤ w) (habs : |r_cov lag - ρ| ≤ 2) :
    pairTerm r r_cov ρ β k₁ k₂ lag ≤
      2 * (((β * (k₁ : ℝ)) ^ (2 * (r - 1)))⁻¹ *
        Real.exp (-((r : ℝ) / (1 + w)) * (β * (k₁ : ℝ)) ^ 2)) := by
  dsimp only [pairTerm]
  have hbk₁ : 0 < β * (k₁ : ℝ) := mul_pos hβ (Nat.cast_pos.mpr hk₁)
  have hbk_le : β * (k₁ : ℝ) ≤ β * (k₂ : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk₁₂) hβ.le
  have hpow : (((β * (k₁ : ℝ)) * (β * (k₂ : ℝ))) ^ (r - 1))⁻¹ ≤
      ((β * (k₁ : ℝ)) ^ (2 * (r - 1)))⁻¹ := by
    rw [pow_mul, sq]
    exact inv_anti₀ (pow_pos (mul_pos hbk₁ hbk₁) _)
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hbk_le hbk₁.le) _)
  have hw0 : 0 ≤ max |r_cov lag| ρ := le_trans (abs_nonneg _) (le_max_left _ _)
  have hexp : Real.exp (-(r : ℝ) * ((β * (k₁ : ℝ)) ^ 2 + (β * (k₂ : ℝ)) ^ 2) /
        (2 * (1 + max |r_cov lag| ρ))) ≤
      Real.exp (-((r : ℝ) / (1 + w)) * (β * (k₁ : ℝ)) ^ 2) := by
    apply Real.exp_le_exp.mpr
    have h1 : (r : ℝ) * (2 * (β * (k₁ : ℝ)) ^ 2) / (2 * (1 + w)) ≤
        (r : ℝ) * ((β * (k₁ : ℝ)) ^ 2 + (β * (k₂ : ℝ)) ^ 2) / (2 * (1 + max |r_cov lag| ρ)) :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg r)) (by linarith) (by linarith)
    have h2 : (r : ℝ) * (2 * (β * (k₁ : ℝ)) ^ 2) / (2 * (1 + w)) =
        ((r : ℝ) / (1 + w)) * (β * (k₁ : ℝ)) ^ 2 := by
      field_simp [show (1 + w : ℝ) ≠ 0 by linarith]
    linarith [show -(r : ℝ) * ((β * (k₁ : ℝ)) ^ 2 + (β * (k₂ : ℝ)) ^ 2) /
      (2 * (1 + max |r_cov lag| ρ)) = -((r : ℝ) * ((β * (k₁ : ℝ)) ^ 2 + (β * (k₂ : ℝ)) ^ 2) /
        (2 * (1 + max |r_cov lag| ρ))) by ring]
  rw [div_eq_mul_inv, mul_assoc]
  exact mul_le_mul habs (mul_le_mul hpow hexp (Real.exp_nonneg _) (by positivity))
    (by positivity) (by norm_num)

private theorem pairTerm_le_prod {r : ℕ} {r_cov : ℕ → ℝ} {ρ β w C : ℝ} {k₁ k₂ lag : ℕ}
    (hβ : 0 ≤ β) (hw : max |r_cov lag| ρ ≤ w) (habs : |r_cov lag - ρ| ≤ C) :
    pairTerm r r_cov ρ β k₁ k₂ lag ≤
      C * ((((β * (k₁ : ℝ)) ^ (r - 1))⁻¹ *
          Real.exp (-((r : ℝ) / 2 / (1 + w)) * (β * (k₁ : ℝ)) ^ 2)) *
        (((β * (k₂ : ℝ)) ^ (r - 1))⁻¹ *
          Real.exp (-((r : ℝ) / 2 / (1 + w)) * (β * (k₂ : ℝ)) ^ 2))) := by
  dsimp only [pairTerm]
  have hw0 : 0 ≤ max |r_cov lag| ρ := le_trans (abs_nonneg _) (le_max_left _ _)
  have hexp : Real.exp (-(r : ℝ) * ((β * (k₁ : ℝ)) ^ 2 + (β * (k₂ : ℝ)) ^ 2) /
        (2 * (1 + max |r_cov lag| ρ))) ≤
      Real.exp (-((r : ℝ) / 2 / (1 + w)) * (β * (k₁ : ℝ)) ^ 2) *
      Real.exp (-((r : ℝ) / 2 / (1 + w)) * (β * (k₂ : ℝ)) ^ 2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have h1 : (r : ℝ) * ((β * (k₁ : ℝ)) ^ 2 + (β * (k₂ : ℝ)) ^ 2) / (2 * (1 + w)) ≤
        (r : ℝ) * ((β * (k₁ : ℝ)) ^ 2 + (β * (k₂ : ℝ)) ^ 2) / (2 * (1 + max |r_cov lag| ρ)) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    have h2 : -((r : ℝ) / 2 / (1 + w)) * (β * (k₁ : ℝ)) ^ 2 +
        -((r : ℝ) / 2 / (1 + w)) * (β * (k₂ : ℝ)) ^ 2 =
        -((r : ℝ) * ((β * (k₁ : ℝ)) ^ 2 + (β * (k₂ : ℝ)) ^ 2) / (2 * (1 + w))) := by
      field_simp [show (1 + w : ℝ) ≠ 0 by linarith]; ring
    linarith [show -(r : ℝ) * ((β * (k₁ : ℝ)) ^ 2 + (β * (k₂ : ℝ)) ^ 2) /
      (2 * (1 + max |r_cov lag| ρ)) = -((r : ℝ) * ((β * (k₁ : ℝ)) ^ 2 + (β * (k₂ : ℝ)) ^ 2) /
        (2 * (1 + max |r_cov lag| ρ))) by ring]
  have hpow : (((β * (k₁ : ℝ)) * (β * (k₂ : ℝ))) ^ (r - 1))⁻¹ =
      ((β * (k₁ : ℝ)) ^ (r - 1))⁻¹ * ((β * (k₂ : ℝ)) ^ (r - 1))⁻¹ := by rw [mul_pow, mul_inv]
  have hinv_nn : 0 ≤ (((β * (k₁ : ℝ)) * (β * (k₂ : ℝ))) ^ (r - 1))⁻¹ := by rw [hpow]; positivity
  refine (show |r_cov lag - ρ| / ((β * (k₁ : ℝ)) * (β * (k₂ : ℝ))) ^ (r - 1) *
        Real.exp (-(r : ℝ) * ((β * (k₁ : ℝ)) ^ 2 + (β * (k₂ : ℝ)) ^ 2) /
          (2 * (1 + max |r_cov lag| ρ))) ≤
      C * ((((β * (k₁ : ℝ)) * (β * (k₂ : ℝ))) ^ (r - 1))⁻¹ *
        (Real.exp (-((r : ℝ) / 2 / (1 + w)) * (β * (k₁ : ℝ)) ^ 2) *
         Real.exp (-((r : ℝ) / 2 / (1 + w)) * (β * (k₂ : ℝ)) ^ 2))) by
    rw [div_eq_mul_inv, mul_assoc]
    exact mul_le_mul habs (mul_le_mul_of_nonneg_left hexp hinv_nn) (by positivity)
      ((abs_nonneg _).trans habs)).trans_eq (by rw [hpow]; ring)

private theorem card_filter_sub_le (N m₁ K : ℕ) :
    ((Finset.range N).filter fun m₂ ↦ m₁ < m₂ ∧ m₂ - m₁ ≤ K).card ≤ K := by
  simpa only [Finset.card_range] using Finset.card_le_card_of_injOn
    (s := (Finset.range N).filter fun m₂ ↦ m₁ < m₂ ∧ m₂ - m₁ ≤ K)
    (t := Finset.range K) (fun m₂ ↦ m₂ - m₁ - 1)
    (fun m₂ hm₂ ↦ by
      have := (Finset.mem_filter.mp hm₂).2; exact Finset.mem_range.mpr (by dsimp; omega))
    (fun _ ha _ hb heq ↦ by
      have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
      dsimp only at heq; omega)

private noncomputable def sameWindowSlice (d r : ℕ) (r_cov : ℕ → ℝ) (γ a : ℝ)
    (P : ℝ → ℕ → Prop) [∀ β, DecidablePred (P β)] (β : ℝ) : ℝ :=
  let u := strongU d r γ a β; let N := ⌈u + β⁻¹⌉₊ - ⌈u⌉₊
  ∑ m₁ ∈ Finset.range N, ∑ m₂ ∈ (Finset.range N).filter (fun m₂ ↦ m₁ < m₂ ∧ P β (m₂ - m₁)),
    pairTerm r r_cov (normRho γ β) β (⌈u⌉₊ + m₁) (⌈u⌉₊ + m₂) (m₂ - m₁)

private theorem sameWindowSlice_le_diag {d r : ℕ} {r_cov : ℕ → ℝ} {γ a β w : ℝ} {K : ℕ}
    {P : ℝ → ℕ → Prop} [∀ β, DecidablePred (P β)] (hβ : 0 < β) (hu : 0 < strongU d r γ a β)
    (hPK : ∀ l, P β l → l ≤ K)
    (hPw : ∀ l, 1 ≤ l → P β l → max |r_cov l| (normRho γ β) ≤ w ∧ |r_cov l - normRho γ β| ≤ 2) :
    let u := strongU d r γ a β
    sameWindowSlice d r r_cov γ a P β ≤ (K : ℝ) * (2 *
      ∑ m₁ ∈ Finset.range (⌈u + β⁻¹⌉₊ - ⌈u⌉₊),
        ((β * ((⌈u⌉₊ + m₁ : ℕ) : ℝ)) ^ (2 * (r - 1)))⁻¹ *
          Real.exp (-((r : ℝ) / (1 + w)) * (β * ((⌈u⌉₊ + m₁ : ℕ) : ℝ)) ^ 2)) := by
  intro u; set N := ⌈u + β⁻¹⌉₊ - ⌈u⌉₊
  dsimp only [sameWindowSlice]; rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun m₁ _ ↦ ?_
  have hterm : ∀ m₂ ∈ (Finset.range N).filter (fun m₂ ↦ m₁ < m₂ ∧ P β (m₂ - m₁)),
      pairTerm r r_cov (normRho γ β) β (⌈u⌉₊ + m₁) (⌈u⌉₊ + m₂) (m₂ - m₁) ≤
      2 * (((β * ((⌈u⌉₊ + m₁ : ℕ) : ℝ)) ^ (2 * (r - 1)))⁻¹ *
        Real.exp (-((r : ℝ) / (1 + w)) * (β * ((⌈u⌉₊ + m₁ : ℕ) : ℝ)) ^ 2)) := fun m₂ hm₂ ↦ by
    have hm := (Finset.mem_filter.mp hm₂).2; have h2 := hPw (m₂ - m₁) (by omega) hm.2
    exact pairTerm_le_diag hβ (Nat.add_pos_left (Nat.ceil_pos.mpr hu) m₁) (by omega) h2.1 h2.2
  have hcard : ((Finset.range N).filter (fun m₂ ↦ m₁ < m₂ ∧ P β (m₂ - m₁))).card ≤ K :=
    (Finset.card_le_card fun _ hm₂ ↦ by
      have h := Finset.mem_filter.mp hm₂
      exact Finset.mem_filter.mpr ⟨h.1, h.2.1, hPK _ h.2.2⟩).trans (card_filter_sub_le N m₁ K)
  refine (Finset.sum_le_sum hterm).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)

private theorem tendsto_sameWindow_R1 {d r : ℕ} {r_cov : ℕ → ℝ} {γ δ : ℝ}
    (hr₁ : 1 ≤ r) (hrd : r ≤ d) (hγ : 0 < γ) (hδ0 : 1 / 2 ≤ δ) (hδ1 : δ < 1)
    (hrδ : ∀ n : ℕ, 1 ≤ n → |r_cov n| ≤ δ) (a : ℝ) :
    let ε : ℝ := (1 - δ) / (2 * (1 + δ))
    Tendsto (sameWindowSlice d r r_cov γ a (fun β l ↦ l ≤ ⌊Real.exp (ε * Real.log β⁻¹)⌋₊))
      (𝓝[>] 0) (𝓝 0) := by
  intro ε; let η : ℝ := (2 / (1 + δ) - (1 + ε)) / 2
  have hη_pos : 0 < η := by dsimp [η, ε]; field_simp [show (1 + δ : ℝ) ≠ 0 by linarith]; linarith
  have ⟨_, ht₀_top, _, hsq_rat, _⟩ := strong_t0_asymptotics hr₁ hrd hγ a
  have hbound1 := window_single_sum_bound hr₁ hrd hγ a (2 * (r - 1))
    (c := fun _ ↦ (r : ℝ) / (1 + δ)) (c_min := (r : ℝ) / (1 + δ)) (c_max := (r : ℝ) / (1 + δ))
    (by positivity) (Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩)
  have hlim_up : Tendsto (fun β ↦ 2 * ((r : ℝ) / (1 + δ))⁻¹ *
      Real.exp (-η * Real.log β⁻¹)) (𝓝[>] 0) (𝓝 0) := by
    have hneg : Tendsto (fun β ↦ -η * Real.log β⁻¹) (𝓝[>] 0) atBot :=
      (tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop hη_pos tendsto_log_inv_nhdsGT_sd)).congr fun _ ↦ by
          simp only [Function.comp_def]; ring
    simpa only [Function.comp_def, mul_zero] using
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hneg)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_up
    (Filter.Eventually.mono self_mem_nhdsWithin fun β (hβ : 0 < β) ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pairTerm_nonneg _ _ _ _ hβ.le) ?_
  filter_upwards [self_mem_nhdsWithin, hbound1,
    tendsto_strong_u_pos hr₁ hrd (normRho_bdd_half hγ) a, ht₀_top.eventually_ge_atTop 1,
    tendsto_log_inv_nhdsGT_sd.eventually_gt_atTop 0, normRho_pos_lt_half hγ,
    hsq_rat.eventually (Ioi_mem_nhds (show (1 + ε + η) * (1 + δ) / 2 < 1 by
      dsimp only [η, ε]; field_simp [show (1 + δ : ℝ) ≠ 0 by linarith]; linarith))]
    with β (hβ : 0 < β) hsumβ huβ ht1 hLpos hρβ hsq_gt
  set L : ℝ := Real.log β⁻¹; set u := strongU d r γ a β
  have hR1 := sameWindowSlice_le_diag (d := d) (r := r) (r_cov := r_cov) (γ := γ) (a := a)
    (w := δ) (K := ⌊Real.exp (ε * L)⌋₊) (P := fun β l ↦ l ≤ ⌊Real.exp (ε * Real.log β⁻¹)⌋₊)
    hβ huβ (fun _ h ↦ h) (fun l hl _ ↦ ⟨max_le (hrδ l hl) (by linarith [hρβ.2]), by
      have := abs_sub_le (r_cov l) 0 (normRho γ β)
      simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg hρβ.1.le] at this
      linarith [hrδ l hl, hρβ.2]⟩)
  have htpow : ((β * u) ^ (2 * (r - 1) + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ht1)
  have harg_le : -((r : ℝ) / (1 + δ)) * (β * u) ^ 2 ≤ -(1 + ε + η) * L := by
    have h2 := mul_le_mul_of_nonneg_left ((lt_div_iff₀ hLpos).mp hsq_gt).le
      (show 0 ≤ 2 / (1 + δ) by positivity)
    have h3 : (2 / (1 + δ)) * (((1 + ε + η) * (1 + δ) / 2) * L) = (1 + ε + η) * L := by
      field_simp [show (1 + δ : ℝ) ≠ 0 by linarith]
    have h4 : (2 / (1 + δ)) * (((r : ℝ) / 2) * (β * u) ^ 2) =
        ((r : ℝ) / (1 + δ)) * (β * u) ^ 2 := by field_simp [show (1 + δ : ℝ) ≠ 0 by linarith]
    linarith
  calc sameWindowSlice d r r_cov γ a (fun β l ↦ l ≤ ⌊Real.exp (ε * Real.log β⁻¹)⌋₊) β
      ≤ Real.exp (ε * L) * (2 * (((r : ℝ) / (1 + δ) * β)⁻¹ * ((β * u) ^ (2 * (r - 1) + 1))⁻¹ *
          Real.exp (-((r : ℝ) / (1 + δ)) * (β * u) ^ 2))) := hR1.trans (mul_le_mul
          (Nat.floor_le (Real.exp_nonneg _)) (mul_le_mul_of_nonneg_left hsumβ (by norm_num))
          (by positivity) (Real.exp_nonneg _))
    _ ≤ Real.exp (ε * L) * (2 * (((r : ℝ) / (1 + δ) * β)⁻¹ * 1 *
          Real.exp (-(1 + ε + η) * L))) := by gcongr
    _ = 2 * ((r : ℝ) / (1 + δ))⁻¹ *
          (Real.exp (ε * L) * Real.exp L * Real.exp (-(1 + ε + η) * L)) := by
        rw [mul_inv, (Real.exp_log (inv_pos.mpr hβ)).symm]; ring
    _ = 2 * ((r : ℝ) / (1 + δ))⁻¹ * Real.exp (-η * L) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

private theorem tendsto_sameWindow_R2 {d r : ℕ} {r_cov : ℕ → ℝ} {γ δ M : ℝ}
    (hr₁ : 1 ≤ r) (hrd : r ≤ d) (hγ : 0 < γ) (hδ1 : δ < 1) (hM_pos : 0 < M)
    (hrδ : ∀ n : ℕ, 1 ≤ n → |r_cov n| ≤ δ) (a : ℝ)
    {L₁ : ℝ → ℕ} (hlag_π : ∀ᶠ β in 𝓝[>] (0 : ℝ), ∀ l : ℕ, L₁ β < l →
      max |r_cov l| (normRho γ β) ≤ M / Real.log β⁻¹) :
    let L₂ : ℝ → ℕ := fun β ↦ ⌊Real.exp ((1 - (Real.sqrt (Real.log β⁻¹))⁻¹) * Real.log β⁻¹)⌋₊
    Tendsto (sameWindowSlice d r r_cov γ a (fun β l ↦ L₁ β < l ∧ l ≤ L₂ β)) (𝓝[>] 0) (𝓝 0) := by
  intro L₂; have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let π : ℝ → ℝ := fun β ↦ M / Real.log β⁻¹
  have ⟨ht₀_rat, _, _, hsq_rat, C₁, hC₁, hexp_le⟩ := strong_t0_asymptotics hr₁ hrd hγ a
  have hc_bdd2 : ∀ᶠ β in 𝓝[>] (0 : ℝ), (r : ℝ) / 2 ≤ (r : ℝ) / (1 + π β) ∧
      (r : ℝ) / (1 + π β) ≤ (r : ℝ) := by
    filter_upwards [tendsto_log_inv_nhdsGT_sd.eventually_gt_atTop (max M 1)] with β hL
    have hLpos : 0 < Real.log β⁻¹ := zero_lt_one.trans_le ((le_max_right M 1).trans hL.le)
    have hπ0 : 0 ≤ π β := div_nonneg hM_pos.le hLpos.le
    have hπ1 : π β ≤ 1 := (div_le_one hLpos).mpr ((le_max_left M 1).trans hL.le)
    exact ⟨by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith,
      div_le_self (Nat.cast_nonneg r) (by linarith)⟩
  have hbound2 := window_single_sum_bound hr₁ hrd hγ a (2 * (r - 1))
    (c := fun β ↦ (r : ℝ) / (1 + π β)) (c_min := (r : ℝ) / 2) (c_max := (r : ℝ))
    (by positivity) hc_bdd2
  let c₀ : ℝ := (1 / 2) * Real.sqrt (2 / (r : ℝ)); have hc₀_pos : 0 < c₀ := by positivity
  let C₂ : ℝ := 2 * ((r : ℝ) / 2)⁻¹ * (c₀ ^ (2 * r - 1))⁻¹ * Real.exp (4 * M) * C₁ ^ 2
  have hlim2 : Tendsto (fun β ↦ C₂ * ((Real.sqrt (Real.log β⁻¹)) ^ 3 *
      Real.exp (-Real.sqrt (Real.log β⁻¹)))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using tendsto_const_nhds.mul
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
        (Real.tendsto_sqrt_atTop.comp tendsto_log_inv_nhdsGT_sd))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim2
    (Filter.Eventually.mono self_mem_nhdsWithin fun β (hβ : 0 < β) ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pairTerm_nonneg _ _ _ _ hβ.le) ?_
  filter_upwards [self_mem_nhdsWithin, hbound2,
    tendsto_strong_u_pos hr₁ hrd (normRho_bdd_half hγ) a, normRho_pos_lt_half hγ,
    hlag_π, hexp_le, tendsto_log_inv_nhdsGT_sd.eventually_gt_atTop 0,
    ht₀_rat.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)),
    hsq_rat.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num))]
    with β (hβ : 0 < β) hsumβ huβ hρβ hlagβ hexpβ hLpos ht_half hsq2
  set L : ℝ := Real.log β⁻¹; set u := strongU d r γ a β; set t : ℝ := β * u
  have hR2 := sameWindowSlice_le_diag (d := d) (r := r) (r_cov := r_cov) (γ := γ) (a := a)
    (w := π β) (K := L₂ β) (P := fun β l ↦ L₁ β < l ∧ l ≤ L₂ β) hβ huβ (fun _ h ↦ h.2)
    (fun l hl hP ↦ ⟨hlagβ l hP.1, by
      have := abs_sub_le (r_cov l) 0 (normRho γ β)
      simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg hρβ.1.le] at this
      linarith [hrδ l hl, hρβ.2]⟩)
  have h2r : 0 < 2 / (r : ℝ) := by positivity
  have ht_ge : c₀ * Real.sqrt L ≤ t := by
    have h1 := ((lt_div_iff₀ (Real.sqrt_pos.mpr (mul_pos h2r hLpos))).mp ht_half).le
    rw [Real.sqrt_mul h2r.le] at h1; dsimp only [c₀]; linarith
  have ht_pow : (t ^ (2 * (r - 1) + 1))⁻¹ ≤
      (c₀ ^ (2 * r - 1))⁻¹ * ((Real.sqrt L) ^ (2 * r - 1))⁻¹ := by
    rw [show 2 * (r - 1) + 1 = 2 * r - 1 by omega, ← mul_inv, ← mul_pow]
    exact inv_anti₀ (pow_pos (mul_pos hc₀_pos (Real.sqrt_pos.mpr hLpos)) _)
      (pow_le_pow_left₀ (by positivity) ht_ge _)
  have hsq_le : ((r : ℝ) / 2) * t ^ 2 ≤ 2 * L := ((div_lt_iff₀ hLpos).mp hsq2).le
  have hπ0 : 0 ≤ π β := div_nonneg hM_pos.le hLpos.le
  have hexp_π : Real.exp (-((r : ℝ) / (1 + π β)) * t ^ 2) ≤
      Real.exp (4 * M) * (C₁ * β * (Real.sqrt L) ^ (r + 1)) ^ 2 := by
    have h1 : Real.exp (-((r : ℝ) / (1 + π β)) * t ^ 2) ≤
        Real.exp (4 * M) * (Real.exp (-((r : ℝ) / 2) * t ^ 2)) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hrew : -((r : ℝ) / (1 + π β)) * t ^ 2 - (2 : ℕ) * (-((r : ℝ) / 2) * t ^ 2) =
          (π β / (1 + π β)) * (2 * (((r : ℝ) / 2) * t ^ 2)) := by
        push_cast; field_simp [show (1 + π β : ℝ) ≠ 0 by linarith]; ring
      have hbd : (π β / (1 + π β)) * (2 * (((r : ℝ) / 2) * t ^ 2)) ≤ (M / L) * (4 * L) :=
        mul_le_mul (div_le_self hπ0 (by linarith)) (by linarith) (by positivity) (by positivity)
      rw [show (M / L) * (4 * L) = 4 * M by field_simp [hLpos.ne']] at hbd; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_nonneg _) hexpβ 2) (Real.exp_nonneg _))
  have hβ_exp : Real.exp ((1 - (Real.sqrt L)⁻¹) * L) * β = Real.exp (-Real.sqrt L) := by
    rw [show β = Real.exp (-L) by rw [Real.exp_neg, Real.exp_log (inv_pos.mpr hβ), inv_inv],
      ← Real.exp_add, sub_mul, one_mul, inv_sqrt_mul_self hLpos]; congr 1; ring
  have hpow_simp : ((Real.sqrt L) ^ (2 * r - 1))⁻¹ * ((Real.sqrt L) ^ (r + 1)) ^ 2 =
      (Real.sqrt L) ^ 3 := by
    rw [← pow_mul, show (r + 1) * 2 = (2 * r - 1) + 3 by omega, pow_add,
      inv_mul_cancel_left₀ (pow_ne_zero _ (Real.sqrt_pos.mpr hLpos).ne')]
  calc sameWindowSlice d r r_cov γ a (fun β l ↦ L₁ β < l ∧ l ≤ L₂ β) β
      ≤ Real.exp ((1 - (Real.sqrt L)⁻¹) * L) * (2 * (((r : ℝ) / 2 * β)⁻¹ *
          (t ^ (2 * (r - 1) + 1))⁻¹ * Real.exp (-((r : ℝ) / (1 + π β)) * t ^ 2))) := hR2.trans
          (mul_le_mul (Nat.floor_le (Real.exp_nonneg _))
            (mul_le_mul_of_nonneg_left hsumβ (by norm_num))
            (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ by positivity))
            (Real.exp_nonneg _))
    _ ≤ Real.exp ((1 - (Real.sqrt L)⁻¹) * L) * (2 * (((r : ℝ) / 2 * β)⁻¹ *
          ((c₀ ^ (2 * r - 1))⁻¹ * ((Real.sqrt L) ^ (2 * r - 1))⁻¹) *
          (Real.exp (4 * M) * (C₁ * β * (Real.sqrt L) ^ (r + 1)) ^ 2))) := by gcongr
    _ = C₂ * (((Real.sqrt L) ^ (2 * r - 1))⁻¹ * ((Real.sqrt L) ^ (r + 1)) ^ 2) *
          (Real.exp ((1 - (Real.sqrt L)⁻¹) * L) * β) := by
        dsimp only [C₂]; rw [mul_pow, mul_pow, mul_inv]; field_simp [hr_pos.ne', hβ.ne']
    _ = C₂ * ((Real.sqrt L) ^ 3 * Real.exp (-Real.sqrt L)) := by rw [hpow_simp, hβ_exp]; ring

private theorem tendsto_sameWindow_R3 {d r : ℕ} {r_cov : ℕ → ℝ} {γ M : ℝ}
    (hr₁ : 1 ≤ r) (hrd : r ≤ d) (hγ : 0 < γ) (hM_pos : 0 < M)
    (hstrong : Tendsto (fun n : ℕ ↦ r_cov n * Real.log n) atTop (𝓝 γ)) (a : ℝ)
    {L₁ : ℝ → ℕ} (hlag_π : ∀ᶠ β in 𝓝[>] (0 : ℝ), ∀ l : ℕ, L₁ β < l →
      max |r_cov l| (normRho γ β) ≤ M / Real.log β⁻¹)
    (hL12_ev : ∀ᶠ β in 𝓝[>] (0 : ℝ),
      L₁ β ≤ ⌊Real.exp ((1 - (Real.sqrt (Real.log β⁻¹))⁻¹) * Real.log β⁻¹)⌋₊) :
    let L₂ : ℝ → ℕ := fun β ↦ ⌊Real.exp ((1 - (Real.sqrt (Real.log β⁻¹))⁻¹) * Real.log β⁻¹)⌋₊
    Tendsto (sameWindowSlice d r r_cov γ a (fun β l ↦ L₂ β < l)) (𝓝[>] 0) (𝓝 0) := by
  intro L₂; let π : ℝ → ℝ := fun β ↦ M / Real.log β⁻¹
  have hπ_bdd : ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 ≤ π β ∧ π β ≤ M / Real.log β⁻¹ :=
    tendsto_log_inv_nhdsGT_sd.eventually_gt_atTop 0 |>.mono fun _ hL ↦
      ⟨div_nonneg hM_pos.le hL.le, le_rfl⟩
  obtain ⟨Cs, hCs, hsingle⟩ := window_single_sum_r_bound hr₁ hrd hγ a hM_pos.le hπ_bdd
  refine tendsto_zero_of_eventually_le_mul (C := 3 * Cs ^ 2) (by positivity)
    (Filter.Eventually.mono self_mem_nhdsWithin fun β (hβ : 0 < β) ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pairTerm_nonneg _ _ _ _ hβ.le)
    fun η hη ↦ ?_
  obtain ⟨Nη, hNη⟩ := Metric.tendsto_atTop.mp hstrong η hη
  have hexp2_top : Tendsto (fun β ↦ Real.exp ((1 - (Real.sqrt (Real.log β⁻¹))⁻¹) * Real.log β⁻¹))
      (𝓝[>] 0) atTop := by
    refine Real.tendsto_exp_atTop.comp (tendsto_atTop_mono' (𝓝[>] 0) ?_
      (Tendsto.const_mul_atTop (show (0 : ℝ) < 1 / 2 by norm_num) tendsto_log_inv_nhdsGT_sd))
    filter_upwards [tendsto_log_inv_nhdsGT_sd.eventually_gt_atTop 4] with β hL4
    have hsq2 : 2 < Real.sqrt (Real.log β⁻¹) := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hinv : (Real.sqrt (Real.log β⁻¹))⁻¹ < 1 / 2 :=
      (inv_lt_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
    nlinarith
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
    hsingle, hlag_π, hL12_ev, eventually_log_inv_eq_abs_log,
    tendsto_strong_u_pos hr₁ hrd (normRho_bdd_half hγ) a,
    tendsto_log_inv_nhdsGT_sd.eventually_gt_atTop (max 16 ((4 * γ / η) ^ 2)),
    hexp2_top.eventually_ge_atTop (max (Nη : ℝ) 1)]
    with β (hβ : 0 < β) hβ_half hsingβ hlagβ hL12 hLabs huβ hLbig hexp2
  set L : ℝ := Real.log β⁻¹; set u := strongU d r γ a β; set N := ⌈u + β⁻¹⌉₊ - ⌈u⌉₊
  have hu_pos : 0 < u := huβ; have hL16 : 16 < L := lt_of_le_of_lt (le_max_left _ _) hLbig
  have hLpos : 0 < L := by linarith
  have hsq_gt4 : 4 < Real.sqrt L := by
    rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hsq_ge : 4 * γ / η < Real.sqrt L := by
    rw [← Real.sqrt_sq (show 0 ≤ 4 * γ / η by positivity)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_of_le_of_lt (le_max_right _ _) hLbig)
  have hN_le : (N : ℝ) ≤ 2 * β⁻¹ := by
    dsimp only [N]; rw [Nat.cast_sub (Nat.ceil_mono (by linarith [inv_pos.mpr hβ]))]
    have := Nat.ceil_lt_add_one (show 0 ≤ u + β⁻¹ by linarith [inv_pos.mpr hβ])
    have := Nat.le_ceil u
    have : (1 : ℝ) < β⁻¹ := (one_lt_inv₀ hβ).mpr (by linarith [hβ_half.2]); linarith
  have hterm3 : ∀ m₁ ∈ Finset.range N, ∀ m₂ ∈ (Finset.range N).filter
      (fun m₂ ↦ m₁ < m₂ ∧ L₂ β < m₂ - m₁),
      pairTerm r r_cov (normRho γ β) β (⌈u⌉₊ + m₁) (⌈u⌉₊ + m₂) (m₂ - m₁) ≤
      (3 * η / L) * ((((β * ((⌈u⌉₊ + m₁ : ℕ) : ℝ)) ^ (r - 1))⁻¹ *
          Real.exp (-((r : ℝ) / 2 / (1 + π β)) * (β * ((⌈u⌉₊ + m₁ : ℕ) : ℝ)) ^ 2)) *
        (((β * ((⌈u⌉₊ + m₂ : ℕ) : ℝ)) ^ (r - 1))⁻¹ *
          Real.exp (-((r : ℝ) / 2 / (1 + π β)) * (β * ((⌈u⌉₊ + m₂ : ℕ) : ℝ)) ^ 2))) := by
    intro m₁ _ m₂ hm₂; have hm := (Finset.mem_filter.mp hm₂).2; set l : ℕ := m₂ - m₁
    have hl_gt : Real.exp ((1 - (Real.sqrt L)⁻¹) * L) < (l : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hm.2)
    have hl_geN : Nη ≤ l := by
      exact_mod_cast ((le_max_left (Nη : ℝ) 1).trans hexp2).trans hl_gt.le
    have hl_lt : (l : ℝ) < 2 * β⁻¹ := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hm₂).1
      exact (Nat.cast_lt.mpr (by omega)).trans_le hN_le
    have hlog_lo : L - Real.sqrt L < Real.log (l : ℝ) := by
      rw [show L - Real.sqrt L = (1 - (Real.sqrt L)⁻¹) * L by
          rw [sub_mul, one_mul, inv_sqrt_mul_self hLpos],
        ← Real.log_exp ((1 - (Real.sqrt L)⁻¹) * L)]
      exact Real.log_lt_log (Real.exp_pos _) hl_gt
    have hlog_hi : Real.log (l : ℝ) < L + Real.sqrt L := by
      have h1 := Real.log_lt_log ((Real.exp_pos _).trans hl_gt) hl_lt
      rw [Real.log_mul two_ne_zero (inv_pos.mpr hβ).ne'] at h1
      linarith [Real.log_le_sub_one_of_pos two_pos]
    have hlog_half : L / 2 ≤ Real.log (l : ℝ) := by nlinarith [Real.sq_sqrt hLpos.le]
    have hlog_pos : 0 < Real.log (l : ℝ) := by linarith
    have habs_log : |Real.log (l : ℝ) - L| ≤ Real.sqrt L := abs_le.mpr ⟨by linarith, by linarith⟩
    have habs_diff : |r_cov l - normRho γ β| ≤ 3 * η / L := by
      have h1 : |r_cov l - γ / Real.log (l : ℝ)| ≤ 2 * η / L := by
        have hd := hNη l hl_geN; rw [Real.dist_eq] at hd
        rw [show r_cov l - γ / Real.log (l : ℝ) = (r_cov l * Real.log (l : ℝ) - γ) /
            Real.log (l : ℝ) by field_simp [hlog_pos.ne'], abs_div, abs_of_pos hlog_pos]
        exact (div_le_div₀ hη.le hd.le (by positivity) hlog_half).trans_eq (by ring)
      have h2 : |γ / Real.log (l : ℝ) - normRho γ β| ≤ η / L := by
        rw [normRho_apply, ← hLabs, show γ / Real.log (l : ℝ) - γ / L =
            γ * (L - Real.log (l : ℝ)) / (Real.log (l : ℝ) * L) by
              field_simp [hlog_pos.ne', hLpos.ne'],
          abs_div, abs_mul, abs_of_pos hγ, abs_sub_comm, abs_of_pos (mul_pos hlog_pos hLpos)]
        have h3 : γ * |Real.log (l : ℝ) - L| / (Real.log (l : ℝ) * L) ≤
            γ * Real.sqrt L / (L / 2 * L) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left habs_log hγ.le)
            (by positivity) (mul_le_mul_of_nonneg_right hlog_half hLpos.le)
        have h4 : γ * Real.sqrt L / (L / 2 * L) = (2 * γ / Real.sqrt L) / L := by
          rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
          have e1 : γ * Real.sqrt L * (Real.sqrt L * L) =
              γ * (Real.sqrt L * Real.sqrt L) * L := by ring
          rw [e1, Real.mul_self_sqrt hLpos.le]; ring
        have h5 : 2 * γ / Real.sqrt L ≤ η :=
          (div_le_iff₀ (Real.sqrt_pos.mpr hLpos)).mpr (by linarith [(div_lt_iff₀ hη).mp hsq_ge])
        exact h3.trans (by rw [h4]; exact div_le_div_of_nonneg_right h5 hLpos.le)
      linarith [abs_sub_le (r_cov l) (γ / Real.log (l : ℝ)) (normRho γ β),
        show 2 * η / L + η / L = 3 * η / L by ring]
    exact pairTerm_le_prod hβ.le (hlagβ l (lt_of_le_of_lt hL12 hm.2)) habs_diff
  let f : ℕ → ℝ := fun m ↦ ((β * ((⌈u⌉₊ + m : ℕ) : ℝ)) ^ (r - 1))⁻¹ *
    Real.exp (-((r : ℝ) / 2 / (1 + π β)) * (β * ((⌈u⌉₊ + m : ℕ) : ℝ)) ^ 2)
  have hf_nn : ∀ m, 0 ≤ f m := fun m ↦ by dsimp only [f]; positivity
  have hR3_le : sameWindowSlice d r r_cov γ a (fun β l ↦ L₂ β < l) β ≤
      (3 * η / L) * (∑ m ∈ Finset.range N, f m) ^ 2 := by
    dsimp only [sameWindowSlice]; rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun m₁ hm₁ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
    exact (Finset.sum_le_sum fun m₂ hm₂ ↦ hterm3 m₁ hm₁ m₂ hm₂).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m₂ _ _ ↦
        mul_nonneg (by positivity) (mul_nonneg (hf_nn m₁) (hf_nn m₂)))
  calc sameWindowSlice d r r_cov γ a (fun β l ↦ L₂ β < l) β
      ≤ (3 * η / L) * (Cs * Real.sqrt L) ^ 2 := hR3_le.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun m _ ↦ hf_nn m) hsingβ 2) (by positivity))
    _ = 3 * Cs ^ 2 * η := by rw [mul_pow, Real.sq_sqrt hLpos.le]; field_simp [hLpos.ne']

private theorem tendsto_sameWindowSum_zero {d r : ℕ} {r_cov : ℕ → ℝ} {γ : ℝ}
    (hr₁ : 1 ≤ r) (hrd : r ≤ d) (hγ : 0 < γ)
    (hstrong : Tendsto (fun n : ℕ ↦ r_cov n * Real.log n) atTop (𝓝 γ))
    {δ : ℝ} (hδ0 : 1 / 2 ≤ δ) (hδ1 : δ < 1) (hrδ : ∀ n : ℕ, 1 ≤ n → |r_cov n| ≤ δ) (a : ℝ) :
    Tendsto (sameWindowSum d r r_cov γ a) (𝓝[>] 0) (𝓝 0) := by
  let ε : ℝ := (1 - δ) / (2 * (1 + δ)); have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < 1 / 2 := (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  let L₁ : ℝ → ℕ := fun β ↦ ⌊Real.exp (ε * Real.log β⁻¹)⌋₊
  let L₂ : ℝ → ℕ := fun β ↦ ⌊Real.exp ((1 - (Real.sqrt (Real.log β⁻¹))⁻¹) * Real.log β⁻¹)⌋₊
  let M : ℝ := (γ + 1) / ε; have hM_pos : 0 < M := by positivity
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hstrong 1 zero_lt_one
  have hN₀_bdd : ∀ n ≥ N₀, |r_cov n * Real.log n| ≤ γ + 1 := fun n hn ↦ by
    have := abs_lt.mp (Real.dist_eq _ _ ▸ hN₀ n hn); exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hL12_ev : ∀ᶠ β in 𝓝[>] (0 : ℝ), L₁ β ≤ L₂ β := by
    filter_upwards [tendsto_log_inv_nhdsGT_sd.eventually_gt_atTop 4] with β hL4
    have hsq_gt2 : 2 < Real.sqrt (Real.log β⁻¹) := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    refine Nat.floor_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (by linarith)))
    have hinv : (Real.sqrt (Real.log β⁻¹))⁻¹ < 1 / 2 :=
      (inv_lt_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
    linarith
  have hlag_π : ∀ᶠ β in 𝓝[>] (0 : ℝ), ∀ l : ℕ, L₁ β < l →
      max |r_cov l| (normRho γ β) ≤ M / Real.log β⁻¹ := by
    have hexp_top : Tendsto (fun β ↦ Real.exp (ε * Real.log β⁻¹)) (𝓝[>] 0) atTop :=
      Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hε_pos tendsto_log_inv_nhdsGT_sd)
    filter_upwards [eventually_log_inv_eq_abs_log, tendsto_log_inv_nhdsGT_sd.eventually_gt_atTop 0,
      hexp_top.eventually_ge_atTop (max (N₀ : ℝ) 1)] with β hL hLpos hexp l hl
    have hl_gt : Real.exp (ε * Real.log β⁻¹) < (l : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hl)
    have hl_geN : N₀ ≤ l := by exact_mod_cast ((le_max_left (N₀ : ℝ) 1).trans hexp).trans hl_gt.le
    have hlog_ge : ε * Real.log β⁻¹ ≤ Real.log (l : ℝ) := by
      rw [← Real.log_exp (ε * Real.log β⁻¹)]; exact Real.log_le_log (Real.exp_pos _) hl_gt.le
    have hlog_pos : 0 < Real.log (l : ℝ) := (mul_pos hε_pos hLpos).trans_le hlog_ge
    refine max_le ?_ ?_
    · have h1 := hN₀_bdd l hl_geN; rw [abs_mul, abs_of_pos hlog_pos] at h1
      exact ((le_div_iff₀ hlog_pos).mpr h1).trans
        ((div_le_div_of_nonneg_left (by positivity) (mul_pos hε_pos hLpos) hlog_ge).trans_eq
          (by dsimp only [M]; rw [div_div, mul_comm ε]))
    · rw [normRho_apply, ← hL]; dsimp only [M]
      rw [div_div, div_le_div_iff₀ hLpos (mul_pos hε_pos hLpos)]
      have : γ * ε ≤ γ + 1 := by nlinarith
      nlinarith
  have hsplit : ∀ᶠ β in 𝓝[>] (0 : ℝ), sameWindowSum d r r_cov γ a β =
      sameWindowSlice d r r_cov γ a (fun β l ↦ l ≤ L₁ β) β +
      sameWindowSlice d r r_cov γ a (fun β l ↦ L₁ β < l ∧ l ≤ L₂ β) β +
      sameWindowSlice d r r_cov γ a (fun β l ↦ L₂ β < l) β := by
    filter_upwards [hL12_ev] with β hL12; dsimp only [sameWindowSum, sameWindowSlice]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    set u := strongU d r γ a β; set S := (Finset.range (⌈u + β⁻¹⌉₊ - ⌈u⌉₊)).filter (m₁ < ·)
    have hS1 : (Finset.range (⌈u + β⁻¹⌉₊ - ⌈u⌉₊)).filter (fun m₂ ↦ m₁ < m₂ ∧ m₂ - m₁ ≤ L₁ β) =
        S.filter (fun m₂ ↦ m₂ - m₁ ≤ L₁ β) := by ext m₂; simp [S, and_assoc]
    have hS2 : (Finset.range (⌈u + β⁻¹⌉₊ - ⌈u⌉₊)).filter
        (fun m₂ ↦ m₁ < m₂ ∧ L₁ β < m₂ - m₁ ∧ m₂ - m₁ ≤ L₂ β) =
        (S.filter (fun m₂ ↦ ¬ m₂ - m₁ ≤ L₁ β)).filter (fun m₂ ↦ m₂ - m₁ ≤ L₂ β) := by
      ext m₂; simp only [S, Finset.mem_filter, not_le]; tauto
    have hS3 : (Finset.range (⌈u + β⁻¹⌉₊ - ⌈u⌉₊)).filter (fun m₂ ↦ m₁ < m₂ ∧ L₂ β < m₂ - m₁) =
        (S.filter (fun m₂ ↦ ¬ m₂ - m₁ ≤ L₁ β)).filter (fun m₂ ↦ ¬ m₂ - m₁ ≤ L₂ β) := by
      ext m₂; simp only [S, Finset.mem_filter, not_le]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨⟨h1, h2⟩, lt_of_le_of_lt hL12 h3⟩, h3⟩,
        fun ⟨⟨⟨h1, h2⟩, _⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
    rw [hS1, hS2, hS3, add_assoc, Finset.sum_filter_add_sum_filter_not,
      Finset.sum_filter_add_sum_filter_not]
  have hsum := ((tendsto_sameWindow_R1 hr₁ hrd hγ hδ0 hδ1 hrδ a).add
    (tendsto_sameWindow_R2 hr₁ hrd hγ hδ1 hM_pos hrδ a hlag_π)).add
    (tendsto_sameWindow_R3 hr₁ hrd hγ hM_pos hstrong a hlag_π hL12_ev)
  simp only [add_zero] at hsum; exact hsum.congr' (hsplit.mono fun _ h ↦ h.symm)

private theorem tendsto_crossWindowSum_zero {d r : ℕ} {r_cov : ℕ → ℝ} {γ : ℝ}
    (hr₁ : 1 ≤ r) (hrd : r ≤ d) (hγ : 0 < γ)
    (hstrong : Tendsto (fun n : ℕ ↦ r_cov n * Real.log n) atTop (𝓝 γ)) (ax ay : ℝ) :
    Tendsto (crossWindowSum d r r_cov γ ax ay) (𝓝[>] 0) (𝓝 0) := by
  let w : ℝ → ℝ := fun β ↦ (γ + 1) / Real.log β⁻¹
  have hw_bdd : ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 ≤ w β ∧ w β ≤ (γ + 1) / Real.log β⁻¹ :=
    tendsto_log_inv_nhdsGT_sd.eventually_gt_atTop 0 |>.mono fun _ hL ↦
      ⟨div_nonneg (by positivity) hL.le, le_rfl⟩
  obtain ⟨Cx, hCx, hsingx⟩ := window_single_sum_r_bound hr₁ hrd hγ ax (by positivity) hw_bdd
  obtain ⟨Cy, hCy, hsingy⟩ := window_single_sum_r_bound hr₁ hrd hγ ay (by positivity) hw_bdd
  have ⟨hx_rat, hx_top, _, _, _⟩ := strong_t0_asymptotics hr₁ hrd hγ ax
  have ⟨hy_rat, _, _, _, _⟩ := strong_t0_asymptotics hr₁ hrd hγ ay
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hstrong 1 zero_lt_one
  have hN₀_bdd : ∀ n ≥ N₀, |r_cov n * Real.log n| ≤ γ + 1 := fun n hn ↦ by
    have := abs_lt.mp (Real.dist_eq _ _ ▸ hN₀ n hn); exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlog4_div : Tendsto (fun β : ℝ ↦ γ * Real.log (4 * Real.log β⁻¹) / Real.log β⁻¹)
      (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hsum : Tendsto (fun y : ℝ ↦ Real.log 4 / y + Real.log y / y) atTop (𝓝 0) := by
      simpa only [add_zero, id_eq] using (tendsto_const_nhds.div_atTop tendsto_id).add h0
    have h1 : Tendsto (fun y : ℝ ↦ Real.log (4 * y) / y) atTop (𝓝 0) :=
      hsum.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ by
        dsimp only; rw [Real.log_mul (by norm_num) hy.ne', add_div])
    simpa only [Function.comp_def, mul_zero, mul_div_assoc] using
      (tendsto_const_nhds (x := γ)).mul (h1.comp tendsto_log_inv_nhdsGT_sd)
  refine tendsto_zero_of_eventually_le_mul (C := 2 * Cx * Cy) (by positivity)
    (Filter.Eventually.mono self_mem_nhdsWithin fun β (hβ : 0 < β) ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pairTerm_nonneg _ _ _ _ hβ.le)
    fun η hη ↦ ?_
  obtain ⟨Nη, hNη⟩ := Metric.tendsto_atTop.mp hstrong η hη
  have h2r_pos : (0 : ℝ) < 2 / (r : ℝ) := by positivity
  filter_upwards [self_mem_nhdsWithin, hsingx, hsingy, eventually_log_inv_eq_abs_log,
    hx_top.eventually_ge_atTop 1, hx_rat.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
    hy_rat.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
    tendsto_log_inv_nhdsGT_sd.eventually_gt_atTop (max (8 / (r : ℝ)) 4),
    tendsto_inv_nhdsGT_zero.eventually_ge_atTop (max (max (N₀ : ℝ) (Nη : ℝ)) 2),
    hlog4_div.eventually (Iio_mem_nhds hη)]
    with β (hβ : 0 < β) hsingxβ hsingyβ hLabs hx1 hx2 hy2 hLbig hinv hlog4
  set L : ℝ := Real.log β⁻¹; set ux := strongU d r γ ax β; set uy := strongU d r γ ay β
  have hL4 : 4 < L := lt_of_le_of_lt (le_max_right _ _) hLbig; have hLpos : 0 < L := by linarith
  have h8r : 8 / (r : ℝ) < L := lt_of_le_of_lt (le_max_left _ _) hLbig
  have hu_le : ∀ v : ℝ, β * v / Real.sqrt (2 / (r : ℝ) * L) < 2 → v + β⁻¹ ≤ 2 * L * β⁻¹ := by
    intro v hv; have h1 := ((div_lt_iff₀ (Real.sqrt_pos.mpr (mul_pos h2r_pos hLpos))).mp hv).le
    have h2 : 2 * Real.sqrt (2 / (r : ℝ) * L) ≤ L := by
      have hsq : (2 * Real.sqrt (2 / (r : ℝ) * L)) ^ 2 ≤ L ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith [show 2 ^ 2 * (2 / (r : ℝ) * L) = 8 / (r : ℝ) * L by ring]
      nlinarith [Real.sqrt_nonneg (2 / (r : ℝ) * L)]
    have h4 : v ≤ L * β⁻¹ := by
      have := mul_le_mul_of_nonneg_right (h1.trans h2) (inv_pos.mpr hβ).le
      rwa [mul_comm β v, mul_inv_cancel_right₀ hβ.ne'] at this
    linarith [le_mul_of_one_le_left (inv_pos.mpr hβ).le (show (1 : ℝ) ≤ L by linarith)]
  have hux_le : ux + β⁻¹ ≤ 2 * L * β⁻¹ := hu_le ux hx2
  have huy_le : uy + β⁻¹ ≤ 2 * L * β⁻¹ := hu_le uy hy2
  have hterm : ∀ m₁ ∈ Finset.range (⌈ux + β⁻¹⌉₊ - ⌈ux⌉₊),
      ∀ m₂ ∈ Finset.range (⌈uy + β⁻¹⌉₊ - ⌈uy⌉₊),
      pairTerm r r_cov (normRho γ β) β (⌈ux⌉₊ + m₁) (⌈uy⌉₊ + m₂) ((⌈ux⌉₊ + m₁) + (⌈uy⌉₊ + m₂)) ≤
      (2 * η / L) * ((((β * ((⌈ux⌉₊ + m₁ : ℕ) : ℝ)) ^ (r - 1))⁻¹ *
          Real.exp (-((r : ℝ) / 2 / (1 + w β)) * (β * ((⌈ux⌉₊ + m₁ : ℕ) : ℝ)) ^ 2)) *
        (((β * ((⌈uy⌉₊ + m₂ : ℕ) : ℝ)) ^ (r - 1))⁻¹ *
          Real.exp (-((r : ℝ) / 2 / (1 + w β)) * (β * ((⌈uy⌉₊ + m₂ : ℕ) : ℝ)) ^ 2))) := by
    intro m₁ hm₁ m₂ hm₂; set lag : ℕ := (⌈ux⌉₊ + m₁) + (⌈uy⌉₊ + m₂)
    have hux_ge : β⁻¹ ≤ ux := by
      have := mul_le_mul_of_nonneg_right hx1 (inv_pos.mpr hβ).le
      rwa [one_mul, mul_comm β ux, mul_inv_cancel_right₀ hβ.ne'] at this
    have hlag_lo : β⁻¹ ≤ (lag : ℝ) := by
      dsimp only [lag]; push_cast
      linarith [Nat.le_ceil ux, Nat.cast_nonneg (α := ℝ) m₁,
        Nat.cast_nonneg (α := ℝ) ⌈uy⌉₊, Nat.cast_nonneg (α := ℝ) m₂]
    have hlag_hi : (lag : ℝ) ≤ 4 * L * β⁻¹ := by
      have h1 : ((⌈ux⌉₊ + m₁ : ℕ) : ℝ) < ux + β⁻¹ := Nat.lt_ceil.mp (by
        have := Finset.mem_range.mp hm₁
        have := Nat.ceil_mono (show ux ≤ ux + β⁻¹ by linarith [inv_pos.mpr hβ]); omega)
      have h2 : ((⌈uy⌉₊ + m₂ : ℕ) : ℝ) < uy + β⁻¹ := Nat.lt_ceil.mp (by
        have := Finset.mem_range.mp hm₂
        have := Nat.ceil_mono (show uy ≤ uy + β⁻¹ by linarith [inv_pos.mpr hβ]); omega)
      dsimp only [lag]; push_cast at h1 h2 ⊢; linarith
    have hlag_geN₀ : N₀ ≤ lag := by
      exact_mod_cast ((le_max_left (N₀ : ℝ) _).trans ((le_max_left _ 2).trans hinv)).trans hlag_lo
    have hlag_geNη : Nη ≤ lag := by
      exact_mod_cast ((le_max_right _ (Nη : ℝ)).trans ((le_max_left _ 2).trans hinv)).trans hlag_lo
    have hlog_lo : L ≤ Real.log (lag : ℝ) := Real.log_le_log (inv_pos.mpr hβ) hlag_lo
    have hlog_pos : 0 < Real.log (lag : ℝ) := hLpos.trans_le hlog_lo
    have hlog_hi : Real.log (lag : ℝ) ≤ L + Real.log (4 * L) := by
      have h1 := Real.log_le_log (lt_of_lt_of_le (inv_pos.mpr hβ) hlag_lo) hlag_hi
      rwa [Real.log_mul (by positivity) (inv_pos.mpr hβ).ne', add_comm] at h1
    have hw_lag : max |r_cov lag| (normRho γ β) ≤ w β := max_le
      (by have h1 := hN₀_bdd lag hlag_geN₀; rw [abs_mul, abs_of_pos hlog_pos] at h1
          exact ((le_div_iff₀ hlog_pos).mpr h1).trans
            (div_le_div_of_nonneg_left (by positivity) hLpos hlog_lo))
      (by rw [normRho_apply, ← hLabs]; exact div_le_div_of_nonneg_right (by linarith) hLpos.le)
    have habs_diff : |r_cov lag - normRho γ β| ≤ 2 * η / L := by
      have h1 : |r_cov lag - γ / Real.log (lag : ℝ)| ≤ η / L := by
        have hd := hNη lag hlag_geNη; rw [Real.dist_eq] at hd
        rw [show r_cov lag - γ / Real.log (lag : ℝ) = (r_cov lag * Real.log (lag : ℝ) - γ) /
            Real.log (lag : ℝ) by field_simp [hlog_pos.ne'], abs_div, abs_of_pos hlog_pos]
        exact div_le_div₀ hη.le hd.le hLpos hlog_lo
      have h2 : |γ / Real.log (lag : ℝ) - normRho γ β| ≤ η / L := by
        rw [normRho_apply, ← hLabs, show γ / Real.log (lag : ℝ) - γ / L =
            -(γ * (Real.log (lag : ℝ) - L) / (Real.log (lag : ℝ) * L)) by
              field_simp [hlog_pos.ne', hLpos.ne']; ring,
          abs_neg, abs_div, abs_mul, abs_of_pos hγ, abs_of_nonneg (sub_nonneg.mpr hlog_lo),
          abs_of_pos (mul_pos hlog_pos hLpos)]
        have h3 : γ * (Real.log (lag : ℝ) - L) / (Real.log (lag : ℝ) * L) ≤
            (γ * Real.log (4 * L) / L) / L := by
          rw [div_div]; exact div_le_div₀ (mul_nonneg hγ.le (Real.log_nonneg (by linarith)))
            (mul_le_mul_of_nonneg_left (by linarith) hγ.le) (mul_pos hLpos hLpos)
            (mul_le_mul_of_nonneg_right hlog_lo hLpos.le)
        exact h3.trans (div_le_div_of_nonneg_right (Set.mem_Iio.mp hlog4).le hLpos.le)
      linarith [abs_sub_le (r_cov lag) (γ / Real.log (lag : ℝ)) (normRho γ β),
        show η / L + η / L = 2 * η / L by ring]
    exact pairTerm_le_prod hβ.le hw_lag habs_diff
  let fx : ℕ → ℝ := fun m ↦ ((β * ((⌈ux⌉₊ + m : ℕ) : ℝ)) ^ (r - 1))⁻¹ *
    Real.exp (-((r : ℝ) / 2 / (1 + w β)) * (β * ((⌈ux⌉₊ + m : ℕ) : ℝ)) ^ 2)
  let fy : ℕ → ℝ := fun m ↦ ((β * ((⌈uy⌉₊ + m : ℕ) : ℝ)) ^ (r - 1))⁻¹ *
    Real.exp (-((r : ℝ) / 2 / (1 + w β)) * (β * ((⌈uy⌉₊ + m : ℕ) : ℝ)) ^ 2)
  have hsum_le : crossWindowSum d r r_cov γ ax ay β ≤
      (2 * η / L) * ((∑ m₁ ∈ Finset.range (⌈ux + β⁻¹⌉₊ - ⌈ux⌉₊), fx m₁) *
        (∑ m₂ ∈ Finset.range (⌈uy + β⁻¹⌉₊ - ⌈uy⌉₊), fy m₂)) := by
    dsimp only [crossWindowSum]; rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun m₁ hm₁ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun m₂ hm₂ ↦ hterm m₁ hm₁ m₂ hm₂
  calc crossWindowSum d r r_cov γ ax ay β
      ≤ (2 * η / L) * ((Cx * Real.sqrt L) * (Cy * Real.sqrt L)) := hsum_le.trans
          (mul_le_mul_of_nonneg_left (mul_le_mul hsingxβ hsingyβ
            (Finset.sum_nonneg fun _ _ ↦ by dsimp only [fy]; positivity) (by positivity))
            (by positivity))
    _ = 2 * Cx * Cy * η := by
        rw [mul_mul_mul_comm, Real.mul_self_sqrt hLpos.le]; field_simp [hLpos.ne']

/-! ### 3. Gaussian Comparison Between Stationary and Equicorrelated Window Probabilities -/

private theorem abs_sub_finset_probReal_le
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {d r : ℕ}
    {X : ℤ → Fin d → Ω₁ → ℝ} {P₁ : Measure Ω₁} {r_cov : ℕ → ℝ}
    {ξ : ℤ → Fin d → Ω₂ → ℝ} {U : Fin d → Ω₂ → ℝ} {P₂ : Measure Ω₂}
    (hX : IsIndepCopyGaussianArray X P₁ r_cov)
    (hξ : IsIndepCopyGaussianArray ξ P₂ (fun n ↦ if n = 0 then 1 else 0))
    (hU_meas : ∀ j : Fin d, Measurable (U j))
    (hproc : IsGaussianProcess (Sum.elim (fun p : ℤ × Fin d ↦ ξ p.1 p.2) U) P₂)
    (hU_mean : ∀ j : Fin d, ∫ ω, U j ω ∂P₂ = 0)
    (hU_cov : ∀ j k : Fin d, cov[U j, U k; P₂] = if j = k then 1 else 0)
    (hξU_cov : ∀ (i : ℤ) (l k : Fin d), cov[ξ i l, U k; P₂] = 0)
    (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    {β ρ_val δ : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ_val) (hρ1 : ρ_val < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hρδ : ρ_val ≤ δ)
    (hrδ : ∀ n : ℕ, 1 ≤ n → |r_cov n| ≤ δ) (I : Finset ℤ) (hI0 : ∀ i ∈ I, i ≠ 0) :
    |P₁.real (⋂ i ∈ I, {ω | orderStatSeq hr₁ hrd X i ω ≤ β * (i.natAbs : ℝ)}) -
     P₂.real (⋂ i ∈ I, {ω | orderStatSeq hr₁ hrd (equiCorrArray ρ_val ξ U) i ω ≤
       β * (i.natAbs : ℝ)})| ≤
      orderStatComparisonConst d r δ * (d : ℝ) *
        ∑ i ∈ I, ∑ j ∈ I.filter (i < ·),
          pairTerm r r_cov ρ_val β i.natAbs j.natAbs (j - i).natAbs := by
  classical
  have : IsProbabilityMeasure P₁ := hX.isProb; have : IsProbabilityMeasure P₂ := hξ.isProb
  let n : ℕ := I.card; let e : Fin n ↪o ℤ := I.orderEmbOfFin rfl
  have he_mem : ∀ a : Fin n, e a ∈ I := fun a ↦ Finset.orderEmbOfFin_mem I rfl a
  let Y : Ω₁ → Fin n → Fin d → ℝ := fun ω a k ↦ X (e a) k ω
  let Z : Ω₂ → Fin n → Fin d → ℝ := fun ω a k ↦ equiCorrArray ρ_val ξ U (e a) k ω
  have hY_gauss : HasGaussianLaw Y P₁ := by
    let S : Finset (ℤ × Fin d) := I ×ˢ Finset.univ
    let L : (S → ℝ) →L[ℝ] (Fin n → Fin d → ℝ) := ContinuousLinearMap.pi fun a ↦
      ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ)
        ⟨(e a, k), Finset.mem_product.mpr ⟨he_mem a, Finset.mem_univ k⟩⟩
    exact HasGaussianLaw.map_of_measurable L (hX.isGaussianProcess.hasGaussianLaw S)
      L.continuous.measurable
  have hZ_gauss : HasGaussianLaw Z P₂ := by
    let S : Finset ((ℤ × Fin d) ⊕ Fin d) :=
      (I ×ˢ Finset.univ).image Sum.inl ∪ Finset.univ.image Sum.inr
    let L : (S → ℝ) →L[ℝ] (Fin n → Fin d → ℝ) := ContinuousLinearMap.pi fun a ↦
      ContinuousLinearMap.pi fun k ↦
        Real.sqrt (1 - ρ_val) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ)
          ⟨Sum.inl (e a, k), Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨(e a, k), Finset.mem_product.mpr ⟨he_mem a, Finset.mem_univ k⟩, rfl⟩)⟩ +
        Real.sqrt ρ_val • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ)
          ⟨Sum.inr k, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)⟩
    have hEq : Z = L ∘ (fun ω (p : S) ↦ Sum.elim (fun q : ℤ × Fin d ↦ ξ q.1 q.2) U p.1 ω) := by
      ext ω a k; simp [Z, L, equiCorrArray_apply]
    rw [hEq]
    exact HasGaussianLaw.map_of_measurable L (hproc.hasGaussianLaw S) L.continuous.measurable
  have hmemξ : ∀ i k, MemLp (ξ i k) 2 P₂ := fun i k ↦
    (hξ.isGaussianProcess.hasGaussianLaw_eval (i, k)).memLp_two
  have hmemU : ∀ k, MemLp (U k) 2 P₂ := fun k ↦
    ((hproc.comp_right Sum.inr).hasGaussianLaw_eval k).memLp_two
  have hZ_eq : ∀ a k, (fun ω ↦ Z ω a k) = (fun ω ↦ Real.sqrt (1 - ρ_val) * ξ (e a) k ω) +
      (fun ω ↦ Real.sqrt ρ_val * U k ω) := fun a k ↦ by ext ω; simp [Z, equiCorrArray_apply]
  have hmeanZ : ∀ a k, ∫ ω, Z ω a k ∂P₂ = 0 := fun a k ↦ by
    have h1 : (fun ω ↦ Z ω a k) = fun ω ↦ Real.sqrt (1 - ρ_val) * ξ (e a) k ω +
        Real.sqrt ρ_val * U k ω := by ext ω; simp [Z, equiCorrArray_apply]
    rw [h1, integral_add (((hmemξ (e a) k).integrable one_le_two).const_mul _)
      (((hmemU k).integrable one_le_two).const_mul _),
      integral_const_mul, integral_const_mul, hξ.mean_zero, hU_mean]; ring
  have hcovZ : ∀ a b k l, cov[fun ω ↦ Z ω a k, fun ω ↦ Z ω b l; P₂] =
      if k = l then (if a = b then 1 else ρ_val) else 0 := fun a b k l ↦ by
    rw [hZ_eq a k, hZ_eq b l,
      covariance_add_left ((hmemξ (e a) k).const_mul _) ((hmemU k).const_mul _)
        (((hmemξ (e b) l).const_mul _).add ((hmemU l).const_mul _)),
      covariance_add_right ((hmemξ (e a) k).const_mul _) ((hmemξ (e b) l).const_mul _)
        ((hmemU l).const_mul _),
      covariance_add_right ((hmemU k).const_mul _) ((hmemξ (e b) l).const_mul _)
        ((hmemU l).const_mul _),
      covariance_const_mul_left, covariance_const_mul_right, covariance_const_mul_left,
      covariance_const_mul_right, covariance_const_mul_left, covariance_const_mul_right,
      covariance_const_mul_left, covariance_const_mul_right,
      hξU_cov, covariance_comm (U k), hξU_cov, hξ.cov_eq, hU_cov]
    simp only [mul_zero, add_zero, zero_add]
    have hs1 := Real.mul_self_sqrt (show 0 ≤ 1 - ρ_val by linarith)
    have hs2 := Real.mul_self_sqrt hρ0
    by_cases hkl : k = l
    · subst hkl; simp only [↓reduceIte, Int.natAbs_eq_zero, sub_eq_zero]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, mul_one]; nlinarith
      · have hne : e a ≠ e b := fun h ↦ hab (e.injective h)
        simp only [hab, hne, ↓reduceIte, mul_zero, zero_add, mul_one]; nlinarith
    · simp [hkl]
  have hvarY : ∀ a k, Var[fun ω ↦ Y ω a k; P₁] = 1 := fun a k ↦ by
    rw [← covariance_self (hX.measurable (e a) k).aemeasurable, hX.cov_eq]; simp [hX.corr_zero]
  have hvarZ : ∀ a k, Var[fun ω ↦ Z ω a k; P₂] = 1 := fun a k ↦ by
    have hZm : Measurable (fun ω ↦ Z ω a k) := hZ_eq a k ▸
      (measurable_const.mul (hξ.measurable (e a) k)).add (measurable_const.mul (hU_meas k))
    rw [← covariance_self hZm.aemeasurable, hcovZ]; simp
  let σ : Fin n → Fin n → ℝ := fun a b ↦ max |r_cov (e a - e b).natAbs| ρ_val
  let u : Fin n → ℝ := fun a ↦ β * ((e a).natAbs : ℝ)
  have hcomp := orderStat_gaussian_comparison_le_of_hasGaussianLaw hr₁ hrd hY_gauss hZ_gauss
    (fun a k ↦ hX.mean_zero (e a) k) hmeanZ hvarY hvarZ
    (fun a b k l hkl ↦ by rw [hX.cov_eq]; simp [hkl])
    (fun a b k l hkl ↦ by rw [hcovZ]; simp [hkl]) hδ0 hδ1
    (fun a b hab k ↦ by
      rw [hcovZ, hX.cov_eq]; simp only [hab.ne, ↓reduceIte, abs_of_nonneg hρ0]
      exact max_le (le_max_right _ _) (le_max_left _ _))
    (fun a b hab ↦ max_le (hrδ _ (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr
      (sub_ne_zero.mpr fun h ↦ hab.ne (e.injective h))))) hρδ)
    (fun a ↦ mul_pos hβ (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (hI0 (e a) (he_mem a)))))
  have he_surj : ∀ i ∈ I, ∃ a : Fin n, e a = i := fun i hi ↦
    Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin]; exact hi)
  have hset₁ : {ω | ∀ a : Fin n, TauCeti.orderStatistic ⟨d - r, by omega⟩ (Y ω a) ≤ u a} =
      ⋂ i ∈ I, {ω | orderStatSeq hr₁ hrd X i ω ≤ β * (i.natAbs : ℝ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, orderStatSeq_def, Y, u]
    exact ⟨fun h i hi ↦ by rcases he_surj i hi with ⟨a, rfl⟩; exact h a, fun h a ↦ h _ (he_mem a)⟩
  have hset₂ : {ω | ∀ a : Fin n, TauCeti.orderStatistic ⟨d - r, by omega⟩ (Z ω a) ≤ u a} =
      ⋂ i ∈ I, {ω | orderStatSeq hr₁ hrd (equiCorrArray ρ_val ξ U) i ω ≤ β * (i.natAbs : ℝ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, orderStatSeq_def, Z, u]
    exact ⟨fun h i hi ↦ by rcases he_surj i hi with ⟨a, rfl⟩; exact h a, fun h a ↦ h _ (he_mem a)⟩
  rw [hset₁, hset₂] at hcomp; refine hcomp.trans_eq ?_
  have hsum_k : ∑ k : Fin d, ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a < b),
        |cov[fun ω ↦ Y ω a k, fun ω ↦ Y ω b k; P₁] -
          cov[fun ω ↦ Z ω a k, fun ω ↦ Z ω b k; P₂]| / (u a * u b) ^ (r - 1) *
          Real.exp (-(r : ℝ) * (u a ^ 2 + u b ^ 2) / (2 * (1 + σ a b))) =
      (d : ℝ) * ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a < b),
        pairTerm r r_cov ρ_val β (e a).natAbs (e b).natAbs (e b - e a).natAbs := by
    trans ∑ _k : Fin d, ∑ a : Fin n, ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ a < b),
        pairTerm r r_cov ρ_val β (e a).natAbs (e b).natAbs (e b - e a).natAbs
    · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun b hb ↦ ?_
      have hab : a < b := (Finset.mem_filter.mp hb).2
      have hsub : (e a - e b).natAbs = (e b - e a).natAbs := by rw [← Int.natAbs_neg, neg_sub]
      rw [hX.cov_eq, hcovZ]; simp only [↓reduceIte, hab.ne, pairTerm, u, σ, hsub]
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_k, mul_assoc]; congr 2
  have hI_img : I = Finset.univ.map e.toEmbedding := by
    ext z; simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    exact ⟨he_surj z, fun ⟨a, ha⟩ ↦ ha ▸ he_mem a⟩
  have hfilt : ∀ a : Fin n,
      I.filter (e a < ·) = (Finset.univ.filter (fun b : Fin n ↦ a < b)).map e.toEmbedding :=
    fun a ↦ by
      ext z; simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding]
      exact ⟨fun ⟨hz, hlt⟩ ↦ by
        rcases he_surj z hz with ⟨b, rfl⟩; exact ⟨b, e.lt_iff_lt.mp hlt, rfl⟩,
        fun ⟨b, hab, h⟩ ↦ h ▸ ⟨he_mem b, e.lt_iff_lt.mpr hab⟩⟩
  symm; rw [Finset.sum_congr hI_img fun _ _ ↦ rfl, Finset.sum_map]
  exact Finset.sum_congr rfl fun a _ ↦ by
    change ∑ j ∈ I.filter (e a < ·), _ = _; rw [hfilt a, Finset.sum_map]; rfl

private theorem sum_negWindow_eq {d r : ℕ} (r_cov : ℕ → ℝ) (γ a β : ℝ) :
    let u := strongU d r γ a β
    let In : Finset ℤ := (Finset.range (⌈u + β⁻¹⌉₊ - ⌈u⌉₊)).image fun m ↦ -((⌈u⌉₊ + m : ℕ) : ℤ)
    ∑ i ∈ In, ∑ j ∈ In.filter (i < ·),
      pairTerm r r_cov (normRho γ β) β i.natAbs j.natAbs (j - i).natAbs =
      sameWindowSum d r r_cov γ a β := by
  intro u In; set fn : ℕ → ℤ := fun m ↦ -((⌈u⌉₊ + m : ℕ) : ℤ)
  have hfn : Function.Injective fn := fun _ _ h ↦ by
    have := Int.ofNat.inj (neg_injective h); omega
  dsimp only [In, sameWindowSum]; rw [Finset.sum_image fun _ _ _ _ h ↦ hfn h]
  have hinner : ∀ m₂ ∈ Finset.range (⌈u + β⁻¹⌉₊ - ⌈u⌉₊),
      ∑ j ∈ ((Finset.range (⌈u + β⁻¹⌉₊ - ⌈u⌉₊)).image fn).filter (fn m₂ < ·),
        pairTerm r r_cov (normRho γ β) β (fn m₂).natAbs j.natAbs (j - fn m₂).natAbs =
      ∑ m₁ ∈ (Finset.range (⌈u + β⁻¹⌉₊ - ⌈u⌉₊)).filter (· < m₂),
        pairTerm r r_cov (normRho γ β) β (⌈u⌉₊ + m₁) (⌈u⌉₊ + m₂) (m₂ - m₁) := fun m₂ _ ↦ by
    have hfilt : ((Finset.range (⌈u + β⁻¹⌉₊ - ⌈u⌉₊)).image fn).filter (fn m₂ < ·) =
        ((Finset.range (⌈u + β⁻¹⌉₊ - ⌈u⌉₊)).filter (· < m₂)).image fn := by
      ext z; simp only [Finset.mem_filter, Finset.mem_image, fn]
      exact ⟨fun ⟨⟨m₁, h1, h⟩, hlt⟩ ↦ ⟨m₁, ⟨h1, by omega⟩, h⟩,
        fun ⟨m₁, ⟨h1, hlt⟩, h⟩ ↦ ⟨⟨m₁, h1, h⟩, by omega⟩⟩
    rw [hfilt, Finset.sum_image fun _ _ _ _ h ↦ hfn h]
    refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
    have hlt : m₁ < m₂ := (Finset.mem_filter.mp hm₁).2
    rw [show (fn m₁ - fn m₂).natAbs = m₂ - m₁ by dsimp only [fn]; omega, pairTerm_symm]
    simp only [fn, Int.natAbs_neg, Int.natAbs_natCast]
  rw [Finset.sum_congr rfl hinner, Finset.sum_congr rfl fun m₂ _ ↦ Finset.sum_filter _ _,
    Finset.sum_comm, Finset.sum_congr rfl fun m₁ _ ↦ (Finset.sum_filter _ _).symm]

private theorem sum_posWindow_eq {d r : ℕ} (r_cov : ℕ → ℝ) (γ a β : ℝ) :
    let u := strongU d r γ a β
    let Ip : Finset ℤ := (Finset.range (⌈u + β⁻¹⌉₊ - ⌈u⌉₊)).image fun m ↦ ((⌈u⌉₊ + m : ℕ) : ℤ)
    ∑ i ∈ Ip, ∑ j ∈ Ip.filter (i < ·),
      pairTerm r r_cov (normRho γ β) β i.natAbs j.natAbs (j - i).natAbs =
      sameWindowSum d r r_cov γ a β := by
  intro u Ip; set fp : ℕ → ℤ := fun m ↦ ((⌈u⌉₊ + m : ℕ) : ℤ)
  have hfp : Function.Injective fp := fun _ _ h ↦ by have := Int.ofNat.inj h; omega
  dsimp only [Ip, sameWindowSum]; rw [Finset.sum_image fun _ _ _ _ h ↦ hfp h]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  have hfilt : ((Finset.range (⌈u + β⁻¹⌉₊ - ⌈u⌉₊)).image fp).filter (fp m₁ < ·) =
      ((Finset.range (⌈u + β⁻¹⌉₊ - ⌈u⌉₊)).filter (m₁ < ·)).image fp := by
    ext z; simp only [Finset.mem_filter, Finset.mem_image, fp]
    exact ⟨fun ⟨⟨m₂, h2, h⟩, hlt⟩ ↦ ⟨m₂, ⟨h2, by omega⟩, h⟩,
      fun ⟨m₂, ⟨h2, hlt⟩, h⟩ ↦ ⟨⟨m₂, h2, h⟩, by omega⟩⟩
  rw [hfilt, Finset.sum_image fun _ _ _ _ h ↦ hfp h]
  refine Finset.sum_congr rfl fun m₂ hm₂ ↦ ?_
  have hlt : m₁ < m₂ := (Finset.mem_filter.mp hm₂).2
  rw [show (fp m₂ - fp m₁).natAbs = m₂ - m₁ by dsimp only [fp]; omega]
  simp only [fp, Int.natAbs_natCast]; rfl

private theorem sum_jointWindow_eq {d r : ℕ} (r_cov : ℕ → ℝ) (γ ax ay β : ℝ)
    (hux : 0 < strongU d r γ ax β) (huy : 0 < strongU d r γ ay β) :
    let ux := strongU d r γ ax β; let uy := strongU d r γ ay β
    let In : Finset ℤ := (Finset.range (⌈ux + β⁻¹⌉₊ - ⌈ux⌉₊)).image fun m ↦ -((⌈ux⌉₊ + m : ℕ) : ℤ)
    let Ip : Finset ℤ := (Finset.range (⌈uy + β⁻¹⌉₊ - ⌈uy⌉₊)).image fun m ↦ ((⌈uy⌉₊ + m : ℕ) : ℤ)
    ∑ i ∈ In ∪ Ip, ∑ j ∈ (In ∪ Ip).filter (i < ·),
      pairTerm r r_cov (normRho γ β) β i.natAbs j.natAbs (j - i).natAbs =
      sameWindowSum d r r_cov γ ax β + sameWindowSum d r r_cov γ ay β +
        crossWindowSum d r r_cov γ ax ay β := by
  intro ux uy In Ip
  set fn : ℕ → ℤ := fun m ↦ -((⌈ux⌉₊ + m : ℕ) : ℤ); set fp : ℕ → ℤ := fun m ↦ ((⌈uy⌉₊ + m : ℕ) : ℤ)
  have hfn : Function.Injective fn := fun _ _ h ↦ by
    have := Int.ofNat.inj (neg_injective h); omega
  have hfp : Function.Injective fp := fun _ _ h ↦ by have := Int.ofNat.inj h; omega
  have hIn_neg : ∀ i ∈ In, i < 0 := fun i hi ↦ by
    rcases Finset.mem_image.mp hi with ⟨m, _, rfl⟩; have : 0 < ⌈ux⌉₊ := Nat.ceil_pos.mpr hux; omega
  have hIp_pos : ∀ j ∈ Ip, 0 < j := fun j hj ↦ by
    rcases Finset.mem_image.mp hj with ⟨m, _, rfl⟩; have : 0 < ⌈uy⌉₊ := Nat.ceil_pos.mpr huy; omega
  have hdisj : Disjoint In Ip := Finset.disjoint_left.mpr fun z h1 h2 ↦ by
    have := hIn_neg z h1; have := hIp_pos z h2; omega
  rw [Finset.sum_union hdisj]
  have h1 : ∑ i ∈ In, ∑ j ∈ (In ∪ Ip).filter (i < ·),
        pairTerm r r_cov (normRho γ β) β i.natAbs j.natAbs (j - i).natAbs =
      sameWindowSum d r r_cov γ ax β + crossWindowSum d r r_cov γ ax ay β := by
    have hf : ∀ i ∈ In, (In ∪ Ip).filter (i < ·) = In.filter (i < ·) ∪ Ip := fun i hi ↦ by
      ext j; simp only [Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨h, hlt⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨h1, hlt⟩) Or.inr,
        fun h ↦ h.elim (fun ⟨h1, hlt⟩ ↦ ⟨Or.inl h1, hlt⟩)
          (fun h2 ↦ ⟨Or.inr h2, (hIn_neg i hi).trans (hIp_pos j h2)⟩)⟩
    rw [Finset.sum_congr rfl fun i hi ↦ by
        rw [hf i hi, Finset.sum_union (Disjoint.mono_left (Finset.filter_subset _ _) hdisj)],
      Finset.sum_add_distrib, sum_negWindow_eq r_cov γ ax β]
    congr 1; dsimp only [In, Ip, crossWindowSum]; rw [Finset.sum_image fun _ _ _ _ h ↦ hfn h]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_; rw [Finset.sum_image fun _ _ _ _ h ↦ hfp h]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [show (fp m₂ - fn m₁).natAbs = (⌈ux⌉₊ + m₁) + (⌈uy⌉₊ + m₂) by dsimp only [fn, fp]; omega]
    simp only [fn, fp, Int.natAbs_neg, Int.natAbs_natCast]; rfl
  have h2 : ∑ i ∈ Ip, ∑ j ∈ (In ∪ Ip).filter (i < ·),
        pairTerm r r_cov (normRho γ β) β i.natAbs j.natAbs (j - i).natAbs =
      sameWindowSum d r r_cov γ ay β := by
    have hf : ∀ i ∈ Ip, (In ∪ Ip).filter (i < ·) = Ip.filter (i < ·) := fun i hi ↦ by
      ext j; simp only [Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨h, hlt⟩ ↦ ⟨h.elim (fun h1 ↦ absurd ((hIn_neg j h1).trans (hIp_pos i hi))
        (not_lt.mpr hlt.le)) id, hlt⟩, fun ⟨h2, hlt⟩ ↦ ⟨Or.inr h2, hlt⟩⟩
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [hf i hi]]; exact sum_posWindow_eq r_cov γ ay β
  rw [h1, h2]; ring

private theorem tendsto_window_comparison_all {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {d r : ℕ} {X : ℤ → Fin d → Ω₁ → ℝ} {P₁ : Measure Ω₁} {r_cov : ℕ → ℝ}
    {ξ : ℤ → Fin d → Ω₂ → ℝ} {U : Fin d → Ω₂ → ℝ} {P₂ : Measure Ω₂}
    (hX : IsIndepCopyGaussianArray X P₁ r_cov)
    (hξ : IsIndepCopyGaussianArray ξ P₂ (fun n ↦ if n = 0 then 1 else 0))
    (hU_meas : ∀ j : Fin d, Measurable (U j))
    (hproc : IsGaussianProcess (Sum.elim (fun p : ℤ × Fin d ↦ ξ p.1 p.2) U) P₂)
    (hU_mean : ∀ j : Fin d, ∫ ω, U j ω ∂P₂ = 0)
    (hU_cov : ∀ j k : Fin d, cov[U j, U k; P₂] = if j = k then 1 else 0)
    (hξU_cov : ∀ (i : ℤ) (l k : Fin d), cov[ξ i l, U k; P₂] = 0)
    (hr₁ : 1 ≤ r) (hrd : r ≤ d) {γ : ℝ} (hγ : 0 < γ)
    (hstrong : Tendsto (fun n : ℕ ↦ r_cov n * Real.log n) atTop (𝓝 γ)) (ax ay : ℝ) :
    let Y := fun β ↦ orderStatSeq hr₁ hrd (equiCorrArray (normRho γ β) ξ U)
    Tendsto (fun β ↦ |P₁.real (negWindowEvent β (strongU d r γ ax β) (orderStatSeq hr₁ hrd X)) -
      P₂.real (negWindowEvent β (strongU d r γ ax β) (Y β))|) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun β ↦ |P₁.real (posWindowEvent β (strongU d r γ ay β) (orderStatSeq hr₁ hrd X)) -
      P₂.real (posWindowEvent β (strongU d r γ ay β) (Y β))|) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun β ↦ |P₁.real (negWindowEvent β (strongU d r γ ax β) (orderStatSeq hr₁ hrd X) ∩
        posWindowEvent β (strongU d r γ ay β) (orderStatSeq hr₁ hrd X)) -
      P₂.real (negWindowEvent β (strongU d r γ ax β) (Y β) ∩
        posWindowEvent β (strongU d r γ ay β) (Y β))|) (𝓝[>] 0) (𝓝 0) := by
  intro Y
  obtain ⟨δ₀, _, hδ₀1, hrδ₀⟩ := exists_sup_abs_corr_lt_one (hX.isCovarianceKernel (by omega))
    hX.corr_zero (tendsto_r_cov_zero hstrong)
  let δ : ℝ := max δ₀ (1 / 2)
  have hδ_half : 1 / 2 ≤ δ := le_max_right _ _; have hδ0 : 0 ≤ δ := by linarith
  have hδ1 : δ < 1 := max_lt hδ₀1 (by norm_num)
  have hrδ : ∀ n : ℕ, 1 ≤ n → |r_cov n| ≤ δ := fun n hn ↦ (hrδ₀ n hn).trans (le_max_left _ _)
  let K : ℝ := orderStatComparisonConst d r δ * (d : ℝ)
  have hsame_x := tendsto_sameWindowSum_zero hr₁ hrd hγ hstrong hδ_half hδ1 hrδ ax
  have hsame_y := tendsto_sameWindowSum_zero hr₁ hrd hγ hstrong hδ_half hδ1 hrδ ay
  have hcross := tendsto_crossWindowSum_zero hr₁ hrd hγ hstrong ax ay
  have hbd : ∀ᶠ β in 𝓝[>] (0 : ℝ),
      |P₁.real (negWindowEvent β (strongU d r γ ax β) (orderStatSeq hr₁ hrd X)) -
        P₂.real (negWindowEvent β (strongU d r γ ax β) (Y β))| ≤
        K * sameWindowSum d r r_cov γ ax β ∧
      |P₁.real (posWindowEvent β (strongU d r γ ay β) (orderStatSeq hr₁ hrd X)) -
        P₂.real (posWindowEvent β (strongU d r γ ay β) (Y β))| ≤
        K * sameWindowSum d r r_cov γ ay β ∧
      |P₁.real (negWindowEvent β (strongU d r γ ax β) (orderStatSeq hr₁ hrd X) ∩
          posWindowEvent β (strongU d r γ ay β) (orderStatSeq hr₁ hrd X)) -
        P₂.real (negWindowEvent β (strongU d r γ ax β) (Y β) ∩
          posWindowEvent β (strongU d r γ ay β) (Y β))| ≤
        K * (sameWindowSum d r r_cov γ ax β + sameWindowSum d r r_cov γ ay β +
          crossWindowSum d r r_cov γ ax ay β) := by
    filter_upwards [self_mem_nhdsWithin, normRho_pos_lt_half hγ,
      tendsto_strong_u_pos hr₁ hrd (normRho_bdd_half hγ) ax,
      tendsto_strong_u_pos hr₁ hrd (normRho_bdd_half hγ) ay] with β (hβ : 0 < β) hρβ hux huy
    have hspX := window_finsets_spec hβ hux huy (orderStatSeq hr₁ hrd X)
    have hspY := window_finsets_spec hβ hux huy (Y β)
    set ux := strongU d r γ ax β; set uy := strongU d r γ ay β
    let In : Finset ℤ := (Finset.range (⌈ux + β⁻¹⌉₊ - ⌈ux⌉₊)).image fun m ↦ -((⌈ux⌉₊ + m : ℕ) : ℤ)
    let Ip : Finset ℤ := (Finset.range (⌈uy + β⁻¹⌉₊ - ⌈uy⌉₊)).image fun m ↦ ((⌈uy⌉₊ + m : ℕ) : ℤ)
    have hIn0 : ∀ i ∈ In, i ≠ 0 := fun i hi ↦ by
      rcases Finset.mem_image.mp hi with ⟨_, _, rfl⟩
      have : 0 < ⌈ux⌉₊ := Nat.ceil_pos.mpr hux; omega
    have hIp0 : ∀ i ∈ Ip, i ≠ 0 := fun i hi ↦ by
      rcases Finset.mem_image.mp hi with ⟨_, _, rfl⟩
      have : 0 < ⌈uy⌉₊ := Nat.ceil_pos.mpr huy; omega
    have hρ1 : normRho γ β < 1 := hρβ.2.trans (by norm_num)
    have hρδ : normRho γ β ≤ δ := hρβ.2.le.trans hδ_half
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [ux, strongU]; rw [hspX.2.2.2.1, hspY.2.2.2.1]
      exact (abs_sub_finset_probReal_le hX hξ hU_meas hproc hU_mean hU_cov hξU_cov hr₁ hrd
        hβ hρβ.1.le hρ1 hδ0 hδ1 hρδ hrδ In hIn0).trans_eq (by rw [sum_negWindow_eq r_cov γ ax β])
    · dsimp only [uy, strongU]; rw [hspX.2.2.2.2.1, hspY.2.2.2.2.1]
      exact (abs_sub_finset_probReal_le hX hξ hU_meas hproc hU_mean hU_cov hξU_cov hr₁ hrd
        hβ hρβ.1.le hρ1 hδ0 hδ1 hρδ hrδ Ip hIp0).trans_eq (by rw [sum_posWindow_eq r_cov γ ay β])
    · dsimp only [ux, uy, strongU]; rw [hspX.2.2.2.2.2, hspY.2.2.2.2.2]
      exact (abs_sub_finset_probReal_le hX hξ hU_meas hproc hU_mean hU_cov hξU_cov hr₁ hrd
        hβ hρβ.1.le hρ1 hδ0 hδ1 hρδ hrδ (In ∪ Ip)
        fun i hi ↦ (Finset.mem_union.mp hi).elim (hIn0 i) (hIp0 i)).trans_eq
        (by rw [sum_jointWindow_eq r_cov γ ax ay β hux huy])
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := K)).mul hsame_x)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (hbd.mono fun _ h ↦ h.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := K)).mul hsame_y)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (hbd.mono fun _ h ↦ h.2.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero, mul_zero] using
        (tendsto_const_nhds (x := K)).mul ((hsame_x.add hsame_y).add hcross))
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (hbd.mono fun _ h ↦ h.2.2)⟩

/-! ### 4. Theorem 2.2 (Strongly Dependent Case) and Corollary 2.1 Part 2 -/

/-- Joint limit distribution of the first crossing point and last exit time for the maximum
(`r = 1`) of `d` independent copies of a strongly dependent stationary Gaussian sequence with
`r_cov n * log n → γ > 0`. -/
theorem theorem_2_2_part1 {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ)
    (hstrong : Tendsto (fun n : ℕ ↦ r_cov n * Real.log n) atTop (𝓝 γ)) (x y : ℝ) :
    Tendsto (fun β ↦ P.real {ω | -(normUStrongOne d β (normRho γ β) x : EReal) ≤
          firstCrossing β (orderStatSeq (le_refl 1) hd X) ω ∧
        lastExit β (orderStatSeq (le_refl 1) hd X) ω ≤
          (normUStrongOne d β (normRho γ β) y : EReal)})
      (𝓝[>] 0) (𝓝 (∫ z : Fin d → ℝ, Real.exp (-(d : ℝ)⁻¹ * ∑ j : Fin d,
        (Real.exp (-Real.sqrt (2 * γ) * (x - z j)) + Real.exp (-Real.sqrt (2 * γ) * (y - z j))))
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1))) := by
  obtain ⟨_, _, _, ξ, U, hξ, hUm, hproc, hUmean, hUcov, hξU⟩ :=
    exists_iid_gaussian_array_with_common d
  exact tendsto_of_trunc_and_comp (lemma_3_4_part1 hX hd hγ x y)
    (by simpa only [normUStrongOne_apply, strongU] using (tendsto_window_comparison_all
      hX hξ hUm hproc hUmean hUcov hξU (le_refl 1) hd hγ hstrong x y).2.2)
    (lemma_3_3_part1 hξ hUm hproc hUmean hUcov hξU hd (normRho_bdd_pos hγ)
      (tendsto_normRho_mul_abs_log γ) x y)

/-- Marginal limit distribution of the first crossing point for the maximum (`r = 1`) under strong
dependence `r_cov n * log n → γ > 0`. -/
theorem theorem_2_2_part1_marginal_firstCrossing {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ)
    (hstrong : Tendsto (fun n : ℕ ↦ r_cov n * Real.log n) atTop (𝓝 γ)) (x : ℝ) :
    Tendsto (fun β ↦ P.real {ω | -(normUStrongOne d β (normRho γ β) x : EReal) ≤
        firstCrossing β (orderStatSeq (le_refl 1) hd X) ω})
      (𝓝[>] 0) (𝓝 (∫ z : Fin d → ℝ,
        Real.exp (-(d : ℝ)⁻¹ * ∑ j : Fin d, Real.exp (-Real.sqrt (2 * γ) * (x - z j)))
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1))) := by
  obtain ⟨_, _, _, ξ, U, hξ, hUm, hproc, hUmean, hUcov, hξU⟩ :=
    exists_iid_gaussian_array_with_common d
  exact tendsto_of_trunc_and_comp (lemma_3_4_part1_neg hX hd hγ x)
    (by simpa only [normUStrongOne_apply, strongU] using (tendsto_window_comparison_all
      hX hξ hUm hproc hUmean hUcov hξU (le_refl 1) hd hγ hstrong x 0).1)
    (lemma_3_3_part1_neg hξ hUm hproc hUmean hUcov hξU hd (normRho_bdd_pos hγ)
      (tendsto_normRho_mul_abs_log γ) x)

/-- Marginal limit distribution of the last exit time for the maximum (`r = 1`) under strong
dependence `r_cov n * log n → γ > 0`. -/
theorem theorem_2_2_part1_marginal_lastExit {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ)
    (hstrong : Tendsto (fun n : ℕ ↦ r_cov n * Real.log n) atTop (𝓝 γ)) (y : ℝ) :
    Tendsto (fun β ↦ P.real {ω | lastExit β (orderStatSeq (le_refl 1) hd X) ω ≤
        (normUStrongOne d β (normRho γ β) y : EReal)})
      (𝓝[>] 0) (𝓝 (∫ z : Fin d → ℝ,
        Real.exp (-(d : ℝ)⁻¹ * ∑ j : Fin d, Real.exp (-Real.sqrt (2 * γ) * (y - z j)))
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1))) := by
  obtain ⟨_, _, _, ξ, U, hξ, hUm, hproc, hUmean, hUcov, hξU⟩ :=
    exists_iid_gaussian_array_with_common d
  exact tendsto_of_trunc_and_comp (lemma_3_4_part1_pos hX hd hγ y)
    (by simpa only [normUStrongOne_apply, strongU] using (tendsto_window_comparison_all
      hX hξ hUm hproc hUmean hUcov hξU (le_refl 1) hd hγ hstrong 0 y).2.1)
    (lemma_3_3_part1_pos hξ hUm hproc hUmean hUcov hξU hd (normRho_bdd_pos hγ)
      (tendsto_normRho_mul_abs_log γ) y)

/-- Joint limit distribution of the first crossing point and last exit time for the minimum
(`r = d`) of `d` independent copies of a strongly dependent stationary Gaussian sequence with
`r_cov n * log n → γ > 0`. -/
theorem theorem_2_2_part2 {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ)
    (hstrong : Tendsto (fun n : ℕ ↦ r_cov n * Real.log n) atTop (𝓝 γ)) (x y : ℝ) :
    Tendsto (fun β ↦ P.real {ω | -(normUStrongFull d β (normRho γ β) x : EReal) ≤
          firstCrossing β (orderStatSeq hd le_rfl X) ω ∧
        lastExit β (orderStatSeq hd le_rfl X) ω ≤
          (normUStrongFull d β (normRho γ β) y : EReal)})
      (𝓝[>] 0) (𝓝 (∫ z : Fin d → ℝ,
        Real.exp (-(Real.exp (-Real.sqrt (2 * (d : ℝ)⁻¹ * γ) * (x - ∑ j : Fin d, z j)) +
          Real.exp (-Real.sqrt (2 * (d : ℝ)⁻¹ * γ) * (y - ∑ j : Fin d, z j))))
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1))) := by
  obtain ⟨_, _, _, ξ, U, hξ, hUm, hproc, hUmean, hUcov, hξU⟩ :=
    exists_iid_gaussian_array_with_common d
  exact tendsto_of_trunc_and_comp (lemma_3_4_part2 hX hd hγ x y)
    (by simpa only [normUStrongFull_apply, strongU, mul_assoc] using (tendsto_window_comparison_all
      hX hξ hUm hproc hUmean hUcov hξU hd le_rfl hγ hstrong ((d : ℝ)⁻¹ * x) ((d : ℝ)⁻¹ * y)).2.2)
    (lemma_3_3_part2 hξ hUm hproc hUmean hUcov hξU hd (normRho_bdd_pos hγ)
      (tendsto_normRho_mul_abs_log γ) x y)

/-- Marginal limit distribution of the first crossing point for the minimum (`r = d`) under strong
dependence `r_cov n * log n → γ > 0`. -/
theorem theorem_2_2_part2_marginal_firstCrossing {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ)
    (hstrong : Tendsto (fun n : ℕ ↦ r_cov n * Real.log n) atTop (𝓝 γ)) (x : ℝ) :
    Tendsto (fun β ↦ P.real {ω | -(normUStrongFull d β (normRho γ β) x : EReal) ≤
        firstCrossing β (orderStatSeq hd le_rfl X) ω})
      (𝓝[>] 0) (𝓝 (∫ z : Fin d → ℝ,
        Real.exp (-Real.exp (-Real.sqrt (2 * (d : ℝ)⁻¹ * γ) * (x - ∑ j : Fin d, z j)))
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1))) := by
  obtain ⟨_, _, _, ξ, U, hξ, hUm, hproc, hUmean, hUcov, hξU⟩ :=
    exists_iid_gaussian_array_with_common d
  exact tendsto_of_trunc_and_comp (lemma_3_4_part2_neg hX hd hγ x)
    (by simpa only [normUStrongFull_apply, strongU, mul_assoc] using (tendsto_window_comparison_all
      hX hξ hUm hproc hUmean hUcov hξU hd le_rfl hγ hstrong ((d : ℝ)⁻¹ * x) 0).1)
    (lemma_3_3_part2_neg hξ hUm hproc hUmean hUcov hξU hd (normRho_bdd_pos hγ)
      (tendsto_normRho_mul_abs_log γ) x)

/-- Marginal limit distribution of the last exit time for the minimum (`r = d`) under strong
dependence `r_cov n * log n → γ > 0`. -/
theorem theorem_2_2_part2_marginal_lastExit {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ)
    (hstrong : Tendsto (fun n : ℕ ↦ r_cov n * Real.log n) atTop (𝓝 γ)) (y : ℝ) :
    Tendsto (fun β ↦ P.real {ω | lastExit β (orderStatSeq hd le_rfl X) ω ≤
        (normUStrongFull d β (normRho γ β) y : EReal)})
      (𝓝[>] 0) (𝓝 (∫ z : Fin d → ℝ,
        Real.exp (-Real.exp (-Real.sqrt (2 * (d : ℝ)⁻¹ * γ) * (y - ∑ j : Fin d, z j)))
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1))) := by
  obtain ⟨_, _, _, ξ, U, hξ, hUm, hproc, hUmean, hUcov, hξU⟩ :=
    exists_iid_gaussian_array_with_common d
  exact tendsto_of_trunc_and_comp (lemma_3_4_part2_pos hX hd hγ y)
    (by simpa only [normUStrongFull_apply, strongU, mul_assoc] using (tendsto_window_comparison_all
      hX hξ hUm hproc hUmean hUcov hξU hd le_rfl hγ hstrong 0 ((d : ℝ)⁻¹ * y)).2.1)
    (lemma_3_3_part2_pos hξ hUm hproc hUmean hUcov hξU hd (normRho_bdd_pos hγ)
      (tendsto_normRho_mul_abs_log γ) y)

/-- Joint limit distribution of the first crossing point and last exit time for a single strongly
dependent stationary standardized Gaussian sequence (`d = 1`) with `r_cov n * log n → γ > 0`. -/
theorem corollary_2_1_part2 {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsStationaryStdGaussianSeq X P r_cov) {γ : ℝ} (hγ : 0 < γ)
    (hstrong : Tendsto (fun n : ℕ ↦ r_cov n * Real.log n) atTop (𝓝 γ)) (x y : ℝ) :
    Tendsto (fun β ↦ P.real {ω | -(normUStrongFull 1 β (normRho γ β) x : EReal) ≤
          firstCrossing β X ω ∧
        lastExit β X ω ≤ (normUStrongFull 1 β (normRho γ β) y : EReal)})
      (𝓝[>] 0) (𝓝 (∫ z : ℝ,
        Real.exp (-(Real.exp (-Real.sqrt (2 * γ) * (x - z)) +
          Real.exp (-Real.sqrt (2 * γ) * (y - z))))
        ∂(gaussianReal 0 1))) := by
  have h := theorem_2_2_part2 hX.toIndepCopyOne le_rfl hγ hstrong x y
  have hos : orderStatSeq (d := 1) (r := 1) le_rfl le_rfl (fun i _ ↦ X i) = X := by
    ext i ω; rw [orderStatSeq_full_eq_inf' le_rfl]
    exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0)) (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)
  rw [hos] at h
  let g : ℝ → ℝ := fun z ↦
    Real.exp (-(Real.exp (-Real.sqrt (2 * γ) * (x - z)) +
      Real.exp (-Real.sqrt (2 * γ) * (y - z))))
  have hg : Continuous g := by fun_prop
  have heval := (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) (0 : Fin 1)).map_eq
  have hint : (∫ z : Fin 1 → ℝ,
        Real.exp (-(Real.exp (-Real.sqrt (2 * ((1 : ℕ) : ℝ)⁻¹ * γ) * (x - ∑ j : Fin 1, z j)) +
          Real.exp (-Real.sqrt (2 * ((1 : ℕ) : ℝ)⁻¹ * γ) * (y - ∑ j : Fin 1, z j))))
        ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1)) =
      ∫ z : ℝ, g z ∂(gaussianReal 0 1) := by
    have h1 : (∫ z : ℝ, g z ∂(gaussianReal 0 1)) =
        ∫ z : Fin 1 → ℝ, g (z 0) ∂(Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) := by
      conv_lhs => rw [← heval]
      rw [integral_map (measurable_pi_apply 0).aemeasurable hg.aestronglyMeasurable]
    rw [h1]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      simp only [g, Nat.cast_one, inv_one, mul_one, Fin.sum_univ_one])
  rwa [hint] at h

end

end Papers.arxiv_2303_01088
