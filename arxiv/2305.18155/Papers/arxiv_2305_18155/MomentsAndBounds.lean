module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Dynamical
   symmetries in the non-equilibrium dynamics of the directed spherical model", arXiv:2305.18155
   (v2), https://arxiv.org/abs/2305.18155v2, DOI: https://doi.org/10.1016/j.nuclphysb.2023.116379.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18155.BrillouinIntegrals
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Auxiliary Kernel Asymptotics, Moments & Critical Temperature (`arXiv:2305.18155v2`)

Formalization of Kummer's large-argument asymptotic (13.5.1), positivity, uniform and
polynomial-decay bounds for `auxF` and `auxA`, existence and positivity of moments `A_i` and
`\mathscr{A}_i`, and positivity of the critical temperature `T_c(d)` (`eqs. (A.3), (A.7), (A.10)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open Filter MeasureTheory Set
open scoped Topology

section AsymptoticsAndMoments

private lemma continuous_confluentHypergeometric {a b : ℝ} (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -b) :
    Continuous (SpecialFunctions.confluentHypergeometric a b : ℝ → ℝ) := by
  have h := (SpecialFunctions.confluentHypergeometricSeries ℝ a b).continuousOn
  rw [SpecialFunctions.confluentHypergeometricSeries_radius_top ℝ a b hb, Metric.eball_top,
    continuousOn_univ] at h
  exact h.congr fun x => by
    rw [SpecialFunctions.confluentHypergeometric_sum_eq,
      SpecialFunctions.confluentHypergeometric_eq_tsum]

private lemma intervalIntegrable_kummerKernel {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : ℝ) :
    IntervalIntegrable
      (fun u : ℝ => Real.exp (x * u) * u ^ (a - 1) * (1 - u) ^ (b - a - 1)) volume 0 1 :=
  ((TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha (sub_pos.mpr hab) (u := 0) (v := 1)
    (by simp) (by simp)).continuousOn_mul (by fun_prop : ContinuousOn
      (fun u : ℝ => Real.exp (x * u)) (Set.uIcc 0 1))).congr fun _ _ => (mul_assoc _ _ _).symm

private lemma confluentHypergeometric_pos_of_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : ℝ) :
    0 < SpecialFunctions.confluentHypergeometric a b x := by
  rw [confluentHypergeometric_eq_beta_integral ha hab x]
  exact mul_pos (inv_pos.mpr (ProbabilityTheory.beta_pos ha (sub_pos.mpr hab)))
    (intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_kummerKernel ha hab x)
      (fun u hu => mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hu.1 _))
        (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _)) zero_lt_one)

private lemma confluentHypergeometric_le_one_of_nonpos {a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : x ≤ 0) : SpecialFunctions.confluentHypergeometric a b x ≤ 1 := by
  rw [confluentHypergeometric_eq_beta_integral ha hab x]
  have hb := ProbabilityTheory.beta_pos ha (sub_pos.mpr hab)
  refine (mul_le_mul_of_nonneg_left ((intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_kummerKernel ha hab x) (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha
      (sub_pos.mpr hab) (u := 0) (v := 1) (by simp) (by simp)) fun u hu => by
      rw [mul_assoc]; exact mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg hu.1 _)
        (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _))
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hx hu.1))).trans_eq
    (TauCeti.integral_rpow_mul_one_sub_rpow ha (sub_pos.mpr hab)))
    (inv_nonneg.mpr hb.le)).trans_eq (inv_mul_cancel₀ hb.ne')

/-- Kummer's large-negative-argument asymptotic (13.5.1): for $0 < a < b$,
$x^a \, {}_1\mathrm{F}_1(a; b; -x) \to \Gamma(b) / \Gamma(b - a)$ as $x \to +\infty$. -/
theorem tendsto_rpow_mul_confluentHypergeometric_neg {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun x : ℝ => x ^ a * SpecialFunctions.confluentHypergeometric a b (-x))
      atTop (𝓝 (Real.Gamma b / Real.Gamma (b - a))) := by
  have hb_pos : 0 < b - a := sub_pos.mpr hab
  have hlim_eq : (ProbabilityTheory.beta a (b - a))⁻¹ * Real.Gamma a =
      Real.Gamma b / Real.Gamma (b - a) := by
    rw [ProbabilityTheory.beta, add_sub_cancel]
    field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.Gamma_pos_of_pos hb_pos).ne']
  rw [show (fun x : ℝ => x ^ a * SpecialFunctions.confluentHypergeometric a b (-x)) =
      fun x : ℝ => (ProbabilityTheory.beta a (b - a))⁻¹ *
        (x ^ a * ∫ u in (0 : ℝ)..1, Real.exp (-x * u) * u ^ (a - 1) * (1 - u) ^ (b - a - 1)) by
      ext x; rw [confluentHypergeometric_eq_beta_integral ha hab (-x)]; ring, ← hlim_eq]
  refine Tendsto.const_mul _ ?_
  let φ₀ : ℝ → ℝ := fun u => u ^ (a - 1) * (1 - u) ^ (b - a - 1)
  have hφ₀_int : IntervalIntegrable φ₀ volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb_pos (u := 0) (v := 1) (by simp) (by simp)
  have hφ₀_nn {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ φ₀ u :=
    mul_nonneg (Real.rpow_nonneg hu.1 _) (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _)
  have hk (x : ℝ) : IntervalIntegrable (fun u => Real.exp (-x * u) * φ₀ u) volume 0 1 :=
    (intervalIntegrable_kummerKernel ha hab (-x)).congr fun _ _ => mul_assoc _ _ _
  have h0 : (1 / 2 : ℝ) ∈ Set.uIcc 0 1 := Set.mem_uIcc.mpr (Or.inl ⟨by norm_num, by norm_num⟩)
  have htail : Tendsto (fun x : ℝ => x ^ a * ∫ u in (1 / 2 : ℝ)..1, Real.exp (-x * u) * φ₀ u)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa only [mul_zero] using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a (2⁻¹ : ℝ)
        (by norm_num)).const_mul (∫ u in (1 / 2 : ℝ)..1, φ₀ u))) ?_ ?_ <;>
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    · exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (intervalIntegral.integral_nonneg
        (by norm_num) fun u hu => mul_nonneg (Real.exp_pos _).le
          (hφ₀_nn ⟨by linarith [hu.1], hu.2⟩))
    · have hle := intervalIntegral.integral_mono_on (by norm_num)
        ((hk x).mono_set (Set.uIcc_subset_uIcc_right h0))
        ((hφ₀_int.mono_set (Set.uIcc_subset_uIcc_right h0)).const_mul (Real.exp (-2⁻¹ * x)))
        fun u hu => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hu.1, hx]))
          (hφ₀_nn ⟨by linarith [hu.1], hu.2⟩)
      rw [intervalIntegral.integral_const_mul] at hle
      exact (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (by linarith) _)).trans_eq (by ring)
  have hmain : Tendsto (fun x : ℝ => x ^ a * ∫ u in (0 : ℝ)..(1 / 2), Real.exp (-x * u) * φ₀ u)
      atTop (𝓝 (Real.Gamma a)) := by
    let g : ℝ → ℝ → ℝ := fun x v => Real.exp (-v) * v ^ (a - 1) * (1 - v / x) ^ (b - a - 1)
    let F : ℝ → ℝ → ℝ := fun x v => (Set.Ioc 0 (x / 2)).indicator (g x) v
    let C : ℝ := max 1 ((1 / 2 : ℝ) ^ (b - a - 1))
    have hF_eq : ∀ᶠ x : ℝ in atTop,
        x ^ a * (∫ u in (0 : ℝ)..(1 / 2), Real.exp (-x * u) * φ₀ u) =
          ∫ v in Set.Ioi (0 : ℝ), F x v := (eventually_ge_atTop (1 : ℝ)).mono fun x hx => by
      have hx0 : 0 < x := by linarith
      have hcomp := intervalIntegral.integral_comp_mul_left (g x) (a := 0) (b := 1 / 2) hx0.ne'
      rw [mul_zero, smul_eq_mul, show x * (1 / 2 : ℝ) = x / 2 by ring] at hcomp
      have hcongr : x ^ a * ∫ u in (0 : ℝ)..(1 / 2), Real.exp (-x * u) * φ₀ u =
          x * ∫ u in (0 : ℝ)..(1 / 2), g x (x * u) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => ?_)
        rw [Set.uIoc_of_le (by norm_num)] at hu; dsimp only [φ₀, g]
        rw [Real.mul_rpow hx0.le hu.1.le, mul_div_cancel_left₀ _ hx0.ne', ← neg_mul x u,
          show x ^ a = x * x ^ (a - 1) by conv_lhs =>
            rw [show a = 1 + (a - 1) by ring, Real.rpow_add hx0, Real.rpow_one]]; ring
      rw [hcongr, hcomp, ← mul_assoc, mul_inv_cancel₀ hx0.ne', one_mul,
        intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Ioi]
      congr 1; ext v; by_cases hv0 : 0 < v <;> by_cases hvx : v ≤ x / 2 <;> simp [F, g, hv0, hvx]
    have hI := tendsto_integral_filter_of_dominated_convergence (F := F)
      (fun v => C * (Real.exp (-v) * v ^ (a - 1)))
      ((eventually_ge_atTop (1 : ℝ)).mono fun x hx => by
        rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc,
          Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_self_of_subset_left Set.Ioc_subset_Ioi_self]
        exact (((Real.continuous_exp.comp continuous_neg).continuousOn.mul
          (ContinuousOn.rpow_const continuousOn_id fun _ (hv : _ ∈ Set.Ioc 0 (x / 2)) =>
            Or.inl hv.1.ne')).mul
          ((continuousOn_const.sub (continuousOn_id.div_const x)).rpow_const
            fun v (hv : v ∈ Set.Ioc 0 (x / 2)) => Or.inl (by
              have hvx : v / x < 1 := (div_lt_one (by linarith)).mpr (by linarith [hv.2])
              simp only [Pi.sub_apply, id_eq]; linarith)))
          |>.aestronglyMeasurable measurableSet_Ioc)
      ((eventually_ge_atTop (1 : ℝ)).mono fun x hx =>
        ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => by
          have hpos : 0 ≤ Real.exp (-v) * v ^ (a - 1) :=
            mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hv.le _)
          by_cases hvm : v ∈ Set.Ioc 0 (x / 2)
          · have hx0 : 0 < x := by linarith
            have hvx : v / x ≤ 1 / 2 := (div_le_iff₀ hx0).mpr (by linarith [hvm.2])
            dsimp only [F, g]
            rw [Set.indicator_of_mem hvm, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg hpos (Real.rpow_nonneg (by linarith) _)), mul_comm C]
            refine mul_le_mul_of_nonneg_left (if he : 0 ≤ b - a - 1 then
              (Real.rpow_le_rpow (by linarith) (sub_le_self 1 (div_pos hvm.1 hx0).le) he).trans
                (by simp [C]) else
              (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith)).trans
                (le_max_right _ _)) hpos
          · simp only [F, Set.indicator_of_notMem hvm, norm_zero]
            exact mul_nonneg (zero_le_one.trans (le_max_left _ _)) hpos)
      ((Real.GammaIntegral_convergent ha).const_mul C)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => Tendsto.congr' (Eventually.mono
        (eventually_gt_atTop (2 * v)) fun x hx => (Set.indicator_of_mem
          (⟨Set.mem_Ioi.mp hv, by linarith⟩ : v ∈ Set.Ioc 0 (x / 2)) (g x)).symm)
        (by simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := v)).div_atTop tendsto_id)).rpow_const (p := b - a - 1)
          (Or.inl (by norm_num))).const_mul (Real.exp (-v) * v ^ (a - 1))))
    rw [← Real.Gamma_eq_integral ha] at hI; exact hI.congr' (hF_eq.mono fun _ h => h.symm)
  simpa only [add_zero] using (hmain.add htail).congr fun x => by
    rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals
      ((hk x).mono_set (Set.uIcc_subset_uIcc_left h0))
      ((hk x).mono_set (Set.uIcc_subset_uIcc_right h0))]
    exact congrArg (x ^ a * ·) (intervalIntegral.integral_congr fun _ _ => (mul_assoc _ _ _).symm)

/-- Continuity of the auxiliary kernel $f(t) = (e^{-4t} I_0(4t))^d$. -/
theorem continuous_auxF (d : ℝ) : Continuous (auxF d) :=
  (((Real.continuous_exp.comp (by fun_prop)).mul (by
    simpa [Function.comp_def] using
      (Real.continuous_besselI_natCast 0).comp (by fun_prop))).rpow_const fun _ =>
    Or.inl (mul_pos (Real.exp_pos _) (Real.besselI_zero_left_pos _)).ne').congr
    fun t => (auxF_def d t).symm

/-- Positivity $f(t) > 0$ for all $d, t \in \mathbb{R}$. -/
theorem auxF_pos (d t : ℝ) : 0 < auxF d t := by
  rw [auxF_def]
  exact Real.rpow_pos_of_pos (mul_pos (Real.exp_pos _) (Real.besselI_zero_left_pos _)) d

private lemma exp_neg_four_mul_besselI_le_one {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-4 * t) * Real.besselI 0 (4 * t) ≤ 1 := by
  have hle : ∫ x in Set.Icc (-Real.pi) Real.pi, Real.exp (-4 * t) * Real.exp (4 * t * Real.cos x) ≤
      ∫ _ in Set.Icc (-Real.pi) Real.pi, (1 : ℝ) :=
    setIntegral_mono_on ((by fun_prop : Continuous fun x : ℝ => Real.exp (-4 * t) *
        Real.exp (4 * t * Real.cos x)).continuousOn.integrableOn_compact isCompact_Icc)
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc fun x _ => by
        rw [← Real.exp_add, Real.exp_le_one_iff]; nlinarith [Real.cos_le_one x, ht]
  rw [integral_Icc_pi_exp_mul_cos, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_neg_eq_add, ← two_mul] at hle
  exact le_of_mul_le_mul_left (hle.trans_eq (mul_one _).symm) (by positivity : 0 < 2 * Real.pi)

/-- Upper bound $f(t) \le 1$ for $d \ge 0$ and $t \ge 0$. -/
theorem auxF_le_one {d : ℝ} (hd : 0 ≤ d) {t : ℝ} (ht : 0 ≤ t) : auxF d t ≤ 1 := by
  rw [auxF_def]
  exact Real.rpow_le_one (mul_pos (Real.exp_pos _) (Real.besselI_zero_left_pos _)).le
    (exp_neg_four_mul_besselI_le_one ht) hd

private lemma le_const_mul_one_add_rpow_of_tendsto {φ : ℝ → ℝ} {r L : ℝ}
    (hr : 0 ≤ r) (h1 : ∀ t : ℝ, 0 ≤ t → φ t ≤ 1)
    (hlim : Tendsto (fun t : ℝ => t ^ r * φ t) atTop (𝓝 L)) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → φ t ≤ C * (1 + t) ^ (-r) := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds _ one_pos))
  let M : ℝ := max (1 + R) 1; let C₀ : ℝ := |L| + 1
  refine ⟨max ((1 + M) ^ r) (2 ^ r * C₀), by positivity, fun t ht => ?_⟩
  by_cases htm : t ≤ M
  · have hpow : (1 : ℝ) ≤ (1 + M) ^ r * (1 + t) ^ (-r) := by
      rw [Real.rpow_neg (by linarith)]
      exact (one_le_div (Real.rpow_pos_of_pos (by linarith) _)).mpr
        (Real.rpow_le_rpow (by linarith) (by linarith) hr)
    exact (h1 t ht).trans (hpow.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (by linarith) _)))
  · push Not at htm; have ht0 : 0 < t := by linarith [le_max_right (1 + R) 1]
    by_cases hφ0 : 0 ≤ φ t
    · have hpow : t ^ r * φ t ≤ C₀ := by
        have h := hR t (by linarith [le_max_left (1 + R) 1])
        rw [Real.dist_eq, abs_lt] at h; linarith [le_abs_self L]
      have h1t : (1 + t) ^ r ≤ 2 ^ r * t ^ r := calc
        (1 + t) ^ r ≤ (2 * t) ^ r := Real.rpow_le_rpow (by linarith)
          (by linarith [le_max_right (1 + R) 1]) hr
        _ = 2 ^ r * t ^ r := Real.mul_rpow (by norm_num) ht0.le
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (by linarith) _))
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) r)]
      exact ((mul_le_mul_of_nonneg_left h1t hφ0).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hpow (by positivity))
    · exact (by linarith : φ t ≤ 0).trans (by positivity)

/-- Exact power-law asymptotic $t^{d/2} f(t) \to (8\pi)^{-d/2}$ as $t \to +\infty$. -/
theorem tendsto_auxF_rpow (d : ℝ) :
    Tendsto (fun t : ℝ => t ^ (d / 2) * auxF d t) atTop (𝓝 ((8 * Real.pi) ^ (-d / 2))) := by
  have h1 : Tendsto (fun t : ℝ => t ^ (1 / 2 : ℝ) * (Real.exp (-4 * t) * Real.besselI 0 (4 * t)))
      atTop (𝓝 ((8 * Real.pi) ^ (-1 / 2 : ℝ))) := by
    have hdiv := ((Real.tendsto_sqrt_mul_exp_neg_mul_besselI 0).comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4))).div_const
      (Real.sqrt (8 * Real.pi))
    rw [one_div, show (Real.sqrt (8 * Real.pi))⁻¹ = (8 * Real.pi) ^ (-1 / 2 : ℝ) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]; ring_nf] at hdiv
    refine hdiv.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => ?_)
    dsimp only [Function.comp_def, id_eq]
    rw [show 2 * Real.pi * (4 * t) = 8 * Real.pi * t by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow t, neg_mul]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 8 * Real.pi)).ne']
  have hpow := (Real.continuousAt_rpow_const ((8 * Real.pi) ^ (-1 / 2 : ℝ)) d
    (Or.inl (Real.rpow_pos_of_pos (by positivity) _).ne')).tendsto.comp h1
  rw [← Real.rpow_mul (by positivity), show (-1 / 2 : ℝ) * d = -d / 2 by ring] at hpow
  refine hpow.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => ?_)
  dsimp only [Function.comp_def]
  rw [auxF_def, Real.mul_rpow (Real.rpow_nonneg ht.le _)
    (mul_pos (Real.exp_pos _) (Real.besselI_zero_left_pos _)).le,
    ← Real.rpow_mul ht.le, show (1 / 2 : ℝ) * d = d / 2 by ring]

/-- Polynomial-decay upper bound $f(t) \le C (1 + t)^{-d/2}$ on $t \ge 0$ for $d \ge 0$. -/
theorem auxF_bound {d : ℝ} (hd : 0 ≤ d) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → auxF d t ≤ C * (1 + t) ^ (-d / 2) := by
  simpa [show -(d / 2) = -d / 2 by ring] using le_const_mul_one_add_rpow_of_tendsto
    (by linarith : 0 ≤ d / 2) (fun t ht => auxF_le_one hd ht) (tendsto_auxF_rpow d)

/-- Continuity of the auxiliary inhomogeneous term $A(t)$ for $\alpha > -1$. -/
theorem continuous_auxA (d : ℝ) {α : ℝ} (hα : -1 < α) : Continuous (auxA d α) :=
  ((continuous_auxF (d - 1)).congr (fun t => auxF_def (d - 1) t) |>.mul
    ((continuous_confluentHypergeometric fun kn h => by
      have : 0 ≤ (kn : ℝ) := Nat.cast_nonneg kn; linarith).comp
      (continuous_const.mul continuous_id))).congr fun t => (auxA_def d α t).symm

/-- Positivity $A(t) > 0$ for $-1 < \alpha < 0$. -/
theorem auxA_pos (d : ℝ) {α : ℝ} (hα1 : -1 < α) (hα0 : α < 0) (t : ℝ) : 0 < auxA d α t := by
  rw [auxA_def]
  exact mul_pos (Real.rpow_pos_of_pos (mul_pos (Real.exp_pos _) (Real.besselI_zero_left_pos _)) _)
    (confluentHypergeometric_pos_of_lt (by linarith) (by linarith) (-8 * t))

/-- Upper bound $A(t) \le 1$ for $d \ge 1$, $-1 < \alpha < 0$, and $t \ge 0$. -/
theorem auxA_le_one {d α : ℝ} (hd : 1 ≤ d) (hα1 : -1 < α) (hα0 : α < 0) {t : ℝ} (ht : 0 ≤ t) :
    auxA d α t ≤ 1 := by
  rw [auxA_def, ← auxF_def (d - 1) t]
  exact (mul_le_mul_of_nonneg_left (confluentHypergeometric_le_one_of_nonpos
    (by linarith) (by linarith) (by linarith)) (auxF_pos (d - 1) t).le).trans
    (by simpa using auxF_le_one (d := d - 1) (by linarith) ht)

/-- Exact power-law asymptotic of $A(t)$ as $t \to +\infty$ (eq. (A.7)). -/
theorem tendsto_auxA_rpow (d : ℝ) {α : ℝ} (hα1 : -1 < α) (hα0 : α < 0) :
    Tendsto (fun t : ℝ => t ^ ((d + α) / 2) * auxA d α t) atTop
      (𝓝 ((8 * Real.pi) ^ (-(d + α) / 2) * Real.pi ^ (α / 2) * Real.Gamma ((2 + α) / 2))) := by
  have hk : Tendsto (fun t : ℝ => t ^ ((1 + α) / 2) *
      SpecialFunctions.confluentHypergeometric ((1 + α) / 2) ((2 + α) / 2) (-8 * t)) atTop
      (𝓝 (8 ^ (-(1 + α) / 2) * Real.Gamma ((2 + α) / 2) / Real.sqrt Real.pi)) := by
    have hdiv := ((tendsto_rpow_mul_confluentHypergeometric_neg (a := (1 + α) / 2)
      (b := (2 + α) / 2) (by linarith) (by linarith)).comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 8))).div_const ((8 : ℝ) ^ ((1 + α) / 2))
    rw [show (2 + α) / 2 - (1 + α) / 2 = (1 / 2 : ℝ) by ring, Real.Gamma_one_half_eq,
      show Real.Gamma ((2 + α) / 2) / Real.sqrt Real.pi / 8 ^ ((1 + α) / 2) =
        8 ^ (-(1 + α) / 2) * Real.Gamma ((2 + α) / 2) / Real.sqrt Real.pi by
        rw [show -(1 + α) / 2 = -((1 + α) / 2) by ring, Real.rpow_neg (by norm_num)]; field_simp]
      at hdiv
    refine hdiv.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => ?_)
    simp only [Function.comp_def, id_eq, neg_mul]
    rw [Real.mul_rpow (by norm_num) ht.le]
    field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 8) ((1 + α) / 2)).ne']
  have hlim : (8 * Real.pi) ^ (-(d - 1) / 2) *
      (8 ^ (-(1 + α) / 2) * Real.Gamma ((2 + α) / 2) / Real.sqrt Real.pi) =
      (8 * Real.pi) ^ (-(d + α) / 2) * Real.pi ^ (α / 2) * Real.Gamma ((2 + α) / 2) := by
    rw [Real.mul_rpow (by norm_num) Real.pi_pos.le, Real.mul_rpow (by norm_num) Real.pi_pos.le,
      Real.sqrt_eq_rpow, div_eq_mul_inv _ (Real.pi ^ (1 / 2 : ℝ))]
    calc _ = (8 ^ (-(d - 1) / 2) * 8 ^ (-(1 + α) / 2)) *
          (Real.pi ^ (-(d - 1) / 2) * (Real.pi ^ (1 / 2 : ℝ))⁻¹) * Real.Gamma ((2 + α) / 2) := by
            ring
      _ = _ := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_neg Real.pi_pos.le,
          ← Real.rpow_add Real.pi_pos, mul_assoc (8 ^ (-(d + α) / 2)),
          ← Real.rpow_add Real.pi_pos,
          show -(d - 1) / 2 + -(1 + α) / 2 = -(d + α) / 2 by ring,
          show -(d - 1) / 2 + -(1 / 2 : ℝ) = -(d + α) / 2 + α / 2 by ring, mul_assoc]
  rw [← hlim]
  refine ((tendsto_auxF_rpow (d - 1)).mul hk).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => ?_)
  dsimp only; rw [auxA_def, ← auxF_def (d - 1) t, mul_mul_mul_comm, ← Real.rpow_add ht,
    show (d - 1) / 2 + (1 + α) / 2 = (d + α) / 2 by ring]

/-- Polynomial-decay upper bound $A(t) \le C (1 + t)^{-(d+\alpha)/2}$ on $t \ge 0$. -/
theorem auxA_bound {d α : ℝ} (hd : 1 ≤ d) (hα1 : -1 < α) (hα0 : α < 0) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → auxA d α t ≤ C * (1 + t) ^ (-(d + α) / 2) := by
  simpa [show -((d + α) / 2) = -(d + α) / 2 by ring] using
    le_const_mul_one_add_rpow_of_tendsto (by linarith : 0 ≤ (d + α) / 2)
      (fun t ht => auxA_le_one hd hα1 hα0 ht) (tendsto_auxA_rpow d hα1 hα0)

private lemma integrableOn_pow_mul_of_bound {φ : ℝ → ℝ} {γ C : ℝ} {i : ℕ}
    (hφ_cont : Continuous φ) (hφ_bd : ∀ t : ℝ, 0 ≤ t → |φ t| ≤ C * (1 + t) ^ (-γ / 2))
    (hγ : 2 * ((i : ℝ) + 1) < γ) : IntegrableOn (fun t : ℝ => t ^ i * φ t) (Set.Ioi 0) := by
  refine ((integrableOn_add_rpow_Ioi_of_lt (a := (i : ℝ) - γ / 2) (c := 0) (m := 1)
      (by linarith) (by norm_num)).const_mul C).mono'
    (((continuous_pow i).mul hφ_cont).continuousOn.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht0 : 0 < t) => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht0.le i)]
  exact (mul_le_mul (pow_le_pow_left₀ ht0.le (by linarith : t ≤ t + 1) i)
    ((hφ_bd t ht0.le).trans_eq (by rw [add_comm (1 : ℝ) t])) (abs_nonneg _)
    (pow_nonneg (by linarith : 0 ≤ t + 1) i)).trans_eq (by
      rw [mul_left_comm, ← Real.rpow_natCast (t + 1) i, ← Real.rpow_add (by linarith)]
      congr 2; ring)

private lemma setIntegral_Ioi_pos_of_pos {φ : ℝ → ℝ} (hint : IntegrableOn φ (Set.Ioi 0))
    (hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < φ t) : 0 < ∫ t in Set.Ioi (0 : ℝ), φ t :=
  (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
    (hpos t ht).le) hint).mpr <|
    lt_of_lt_of_le (by simp) (measure_mono fun t ht => ⟨(hpos t ht).ne', ht⟩)

/-- Integrability of $t^i f(t)$ on $(0, \infty)$ for $d > 2(i + 1)$. -/
theorem integrableOn_pow_mul_auxF {d : ℝ} {i : ℕ} (hd : 2 * ((i : ℝ) + 1) < d) :
    IntegrableOn (fun t : ℝ => t ^ i * auxF d t) (Set.Ioi 0) := by
  obtain ⟨C, _, hbd⟩ := auxF_bound (show 0 ≤ d by linarith [Nat.cast_nonneg (α := ℝ) i])
  exact integrableOn_pow_mul_of_bound (continuous_auxF d)
    (fun t ht => by rw [abs_of_pos (auxF_pos d t)]; exact hbd t ht) hd

/-- Positivity of the moment $A_i = \int_0^\infty t^i f(t)\,dt$ for $d > 2(i + 1)$. -/
theorem momentF_pos {d : ℝ} {i : ℕ} (hd : 2 * ((i : ℝ) + 1) < d) : 0 < momentF d i := by
  rw [momentF_def]
  exact setIntegral_Ioi_pos_of_pos (integrableOn_pow_mul_auxF hd) fun t ht =>
    mul_pos (pow_pos ht i) (auxF_pos d t)

/-- Integrability of $t^i A(t)$ on $(0, \infty)$ for $d + \alpha > 2(i + 1)$. -/
theorem integrableOn_pow_mul_auxA {d α : ℝ} {i : ℕ} (hα1 : -1 < α) (hα0 : α < 0)
    (hd : 2 * ((i : ℝ) + 1) < d + α) :
    IntegrableOn (fun t : ℝ => t ^ i * auxA d α t) (Set.Ioi 0) := by
  obtain ⟨C, _, hbd⟩ := auxA_bound (by linarith [Nat.cast_nonneg (α := ℝ) i]) hα1 hα0
  exact integrableOn_pow_mul_of_bound (continuous_auxA d hα1)
    (fun t ht => by rw [abs_of_pos (auxA_pos d hα1 hα0 t)]; exact hbd t ht) hd

/-- Positivity of the moment $\mathscr{A}_i = \int_0^\infty t^i A(t)\,dt$ for
$d + \alpha > 2(i + 1)$. -/
theorem momentA_pos {d α : ℝ} {i : ℕ} (hα1 : -1 < α) (hα0 : α < 0)
    (hd : 2 * ((i : ℝ) + 1) < d + α) : 0 < momentA d α i := by
  rw [momentA_def]
  exact setIntegral_Ioi_pos_of_pos (integrableOn_pow_mul_auxA hα1 hα0 hd) fun t ht =>
    mul_pos (pow_pos ht i) (auxA_pos d hα1 hα0 t)

/-- Positivity of the critical temperature $T_c(d) = (2 A_0)^{-1}$ for $d > 2$ (eq. (A.10)). -/
theorem criticalTemp_pos {d : ℝ} (hd : 2 < d) : 0 < criticalTemp d := by
  rw [criticalTemp_def]
  exact inv_pos.mpr (mul_pos two_pos (momentF_pos (i := 0) (by simpa using hd)))

end AsymptoticsAndMoments

end Papers.arxiv_2305_18155

end
