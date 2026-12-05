module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On blow-up
   conditions for nonlinear higher order evolution inequalities", arXiv:2309.00574,
   https://arxiv.org/abs/2309.00574, DOI: https://doi.org/10.1007/s00028-024-01027-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00574.StationaryLiouville

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Remark 1 Heat Blow-Up, Parabolic Examples 1–2, and Intended-Domain Joint Non-Vacuity

Power-law characterization of `HasInfiniteLowerIntegral`, heat-equation Dini-type blow-up without
$L^\infty$ bounds (Remark 1), general-nonlinearity temporal ODE sharpness converse at $k = 1$,
parabolic power-law and critical-logarithmic blow-up (Examples 1–2), structural positivity at zero,
and joint non-vacuity witnesses for Theorems 1–4 and Remark 3 under standard Lean axioms for
A. A. Kon'kov and A. E. Shishkov (`sn-konkov-shishkov.tex`,
`arXiv:2309.00574`).

## Source correspondence (`sn-konkov-shishkov.tex`)
- Section 1 (`\label{sec1}`, lines 410–436): Example 1, Fujita.
- Section 2, Remark 1 (`\label{R2.1}`, lines 557–610): ODE converse & heat Dini.
- Section 2, Example 1 (`\label{E2.1}`, lines 698–717): parabolic power-law.
- Section 2, Example 2 (`\label{E2.2}`, lines 719–746): critical logarithmic.

## Formalization Notes
None.
-/

public section

open Filter Finset Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ContDiff

namespace Papers.arxiv_2309_00574

/-! ### 1. Lower-Integral Power-Law Characterization and Remark 1 -/

section RemarkOne

/-- For any $q, \gamma \in \mathbb{R}$, $\zeta \mapsto \zeta^q$ satisfies
`HasInfiniteLowerIntegral γ` if and only if $q \le \gamma$. -/
theorem hasInfiniteLowerIntegral_rpow_iff {q γ : ℝ} :
    HasInfiniteLowerIntegral γ (fun ζ : ℝ ↦ ζ ^ q) ↔ q ≤ γ := by
  refine ⟨fun hinf ↦ le_of_not_gt fun hγq ↦ ?_, hasInfiniteLowerIntegral_rpow⟩
  have hint :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith : -1 < q - (1 + γ))
  have heq : (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ q / r ^ (1 + γ))) =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (q - (1 + γ))) :=
    setLIntegral_congr_fun measurableSet_Ioo fun _ hr ↦ by rw [← Real.rpow_sub hr.1]
  have hfin : (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (q - (1 + γ)))) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hr ↦
      Real.rpow_nonneg hr.1.le _)).mp hint.2
  rw [hasInfiniteLowerIntegral_iff, heq] at hinf; exact hinf.not_lt hfin

/-- Heat / second-order linear diffusion Dini blow-up (Remark 1, $k = 1, m = 2, p = 1$),
concentric ball-integral version without $L^\infty$ bounds. -/
theorem globalWeakSolution_heat_dini_trivial_of_monotone_ballIntegral
    {n : ℕ} {A : ℝ} {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (hA : 0 < A) (ha : IsAdmissibleOperator n 2 A 1 a)
    (huInit : MemLocLpSpace n 1 (uInit 0))
    (hball : HasEventuallyMonotoneNonnegBallIntegral n (uInit 0))
    (hf : IsAdmissibleNonlinearity 1 f) (ht : HasFiniteUpperTimeIntegral 1 f)
    (hsp : HasFiniteUpperSpaceIntegral 2 1 f)
    (hlow : HasInfiniteLowerIntegral (1 + 2 / (n : ℝ)) f)
    (hu : IsGlobalWeakSolution n 1 2 1 a uInit f u) : IsTrivialOnHalfSpace n u := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdim : (2 : ℝ) * (1 - 1 / (1 : ℕ)) < n := by simpa using hn_pos
  rw [← criticalExponent_heat hn] at hlow
  exact globalWeakSolution_trivial_supercritical_of_monotone_ballIntegral hn le_rfl (by norm_num)
    hA zero_lt_one hdim (sub_lt_self 1 (div_pos two_pos hn_pos)) ha
    (fun i ↦ by fin_cases i; exact huInit) hball hf ht hsp hlow hu

/-- Heat / second-order linear diffusion Dini blow-up (Remark 1, $k = 1, m = 2, p = 1$) without
$L^\infty$ assumptions on $u_0 \ge 0$ a.e. or $u$. -/
theorem globalWeakSolution_heat_dini_trivial
    {n : ℕ} {A : ℝ} {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (hA : 0 < A) (ha : IsAdmissibleOperator n 2 A 1 a)
    (huInit : MemLocLpSpace n 1 (uInit 0)) (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit 0 x)
    (hf : IsAdmissibleNonlinearity 1 f) (ht : HasFiniteUpperTimeIntegral 1 f)
    (hsp : HasFiniteUpperSpaceIntegral 2 1 f)
    (hlow : HasInfiniteLowerIntegral (1 + 2 / (n : ℝ)) f)
    (hu : IsGlobalWeakSolution n 1 2 1 a uInit f u) : IsTrivialOnHalfSpace n u :=
  globalWeakSolution_heat_dini_trivial_of_monotone_ballIntegral hn hA ha huInit
    (hasEventuallyMonotoneNonnegBallIntegral_of_ae_nonneg huInit huInit_nn) hf ht hsp hlow hu

/-- Specialization of `globalWeakSolution_heat_dini_trivial` to $-\Delta u$ (`waveCoeff n`). -/
theorem globalWeakSolution_laplacian_heat_dini_trivial
    {n : ℕ} {uInit : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (huInit : MemLocLpSpace n 1 (uInit 0))
    (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit 0 x) (hf : IsAdmissibleNonlinearity 1 f)
    (ht : HasFiniteUpperTimeIntegral 1 f) (hsp : HasFiniteUpperSpaceIntegral 2 1 f)
    (hlow : HasInfiniteLowerIntegral (1 + 2 / (n : ℝ)) f)
    (hu : IsGlobalWeakSolution n 1 2 1 (waveCoeff n) uInit f u) : IsTrivialOnHalfSpace n u :=
  globalWeakSolution_heat_dini_trivial hn zero_lt_one (isAdmissibleOperator_waveCoeff n)
    huInit huInit_nn hf ht hsp hlow hu

private lemma inv_f_max_one_cont {p : ℝ} {f : ℝ → ℝ} (hf : IsAdmissibleNonlinearity p f) :
    Continuous (fun ξ : ℝ ↦ 1 / f (max ξ 1)) :=
  continuous_const.div (hf.continuousOn.comp_continuous (continuous_id.max continuous_const)
    fun ξ ↦ zero_le_one.trans (le_max_right ξ 1)) fun ξ ↦
    (hf.pos (zero_lt_one.trans_le (le_max_right ξ 1))).ne'

private lemma integral_one_div_f_max_strictMono {p : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity p f) :
    StrictMono (fun s : ℝ ↦ ∫ ξ in (1 : ℝ)..s, 1 / f (max ξ 1)) := fun a b hab ↦ by
  have hg := inv_f_max_one_cont hf
  have hpos : ∀ ξ : ℝ, 0 < 1 / f (max ξ 1) :=
    fun ξ ↦ one_div_pos.mpr (hf.pos (zero_lt_one.trans_le (le_max_right ξ 1)))
  rw [← sub_pos, intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable 1 b)
    (hg.intervalIntegrable 1 a)]
  exact intervalIntegral.integral_pos hab hg.continuousOn (fun ξ _ ↦ (hpos ξ).le)
    ⟨a, Set.left_mem_Icc.mpr hab.le, hpos a⟩

private lemma integral_one_div_f_max_tendsto_atTop {p : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity p f) (hnt : ¬ HasFiniteUpperTimeIntegral 1 f) :
    Tendsto (fun s : ℝ ↦ ∫ ξ in (1 : ℝ)..s, 1 / f (max ξ 1)) Filter.atTop Filter.atTop := by
  let g : ℝ → ℝ := fun ξ ↦ 1 / f (max ξ 1)
  let Φ : ℝ → ℝ := fun s ↦ ∫ ξ in (1 : ℝ)..s, g ξ
  have hg := inv_f_max_one_cont hf
  have hnn : ∀ ξ : ℝ, 0 ≤ g ξ :=
    fun ξ ↦ one_div_nonneg.mpr (hf.nonneg (zero_le_one.trans (le_max_right ξ 1)))
  have hΦ := integral_one_div_f_max_strictMono hf
  by_contra hnot
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ s : ℝ, 1 ≤ s → Φ s ≤ M := by
    rw [Filter.tendsto_atTop_atTop] at hnot; push Not at hnot; rcases hnot with ⟨M, hM⟩
    exact ⟨M, fun s _ ↦ let ⟨_, hst, htM⟩ := hM s; (hΦ.monotone hst).trans htM.le⟩
  have hint : IntegrableOn g (Set.Ioi 1) volume := integrableOn_Ioi_of_intervalIntegral_norm_bounded
    M 1 (fun s ↦ hg.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) tendsto_id (by
      filter_upwards [Filter.Ici_mem_atTop (1 : ℝ)] with s hs
      dsimp only [id_eq]; rw [intervalIntegral.integral_of_le hs]
      calc ∫ ξ in Set.Ioc (1 : ℝ) s, ‖g ξ‖
          = ∫ ξ in Set.Ioc (1 : ℝ) s, g ξ :=
            setIntegral_congr_fun measurableSet_Ioc fun ξ _ ↦ Real.norm_of_nonneg (hnn ξ)
        _ = Φ s := (intervalIntegral.integral_of_le hs).symm
        _ ≤ M := hM s hs)
  have hfin : (∫⁻ ζ in Set.Ioi (1 : ℝ), ENNReal.ofReal (g ζ)) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun ζ _ ↦ hnn ζ)).mp
      hint.2
  have heq : (∫⁻ ζ in Set.Ioi (1 : ℝ),
      ENNReal.ofReal (ζ ^ ((1 : ℝ) / (1 : ℕ) - 1) / (f ζ) ^ ((1 : ℝ) / (1 : ℕ)))) =
      ∫⁻ ζ in Set.Ioi (1 : ℝ), ENNReal.ofReal (g ζ) := setLIntegral_congr_fun measurableSet_Ioi
    fun ζ hζ ↦ by simp [g, max_eq_left (Set.mem_Ioi.mp hζ).le, div_eq_mul_inv]
  exact hnt (hasFiniteUpperTimeIntegral_iff.mpr (heq ▸ hfin))

private lemma integral_one_div_f_max_tendsto_atBot {p : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity p f) :
    Tendsto (fun s : ℝ ↦ ∫ ξ in (1 : ℝ)..s, 1 / f (max ξ 1)) Filter.atBot Filter.atBot := by
  have hf1 : 0 < f 1 := hf.pos zero_lt_one
  refine tendsto_atBot_mono' Filter.atBot ?_
    ((tendsto_id.atBot_add (tendsto_const_nhds (x := (-1 : ℝ)))).atBot_div_const hf1)
  filter_upwards [Filter.Iic_mem_atBot (1 : ℝ)] with s hs
  have hc : EqOn (fun ξ : ℝ ↦ 1 / f (max ξ 1)) (fun _ ↦ 1 / f 1) (Set.uIcc s 1) := fun ξ hξ ↦ by
    simp [max_eq_right (Set.uIcc_of_le hs ▸ hξ).2]
  rw [intervalIntegral.integral_symm, intervalIntegral.integral_congr hc]
  simp [div_eq_mul_inv]; linarith

private lemma ibp_c1_time_Ioi {w w' g : ℝ → ℝ} (hw_cont : Continuous w) (hw'_cont : Continuous w')
    (hw_deriv : ∀ t : ℝ, 0 < t → HasDerivAt w (w' t) t) (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg_supp : HasCompactSupport g) :
    (∫ t in Set.Ioi (0 : ℝ), -w t * deriv g t) =
      w 0 * g 0 + ∫ t in Set.Ioi (0 : ℝ), w' t * g t := by
  obtain ⟨R, hR⟩ := hg_supp.isBounded.subset_ball (0 : ℝ)
  let R₁ : ℝ := max R 1
  have hR₁ : 0 < R₁ := zero_lt_one.trans_le (le_max_right R 1)
  have hg_zero : ∀ t, R₁ ≤ t → g t = 0 := fun t ht ↦ image_eq_zero_of_notMem_tsupport fun hm ↦
    by have hlt : |t| < R := by simpa [Real.norm_eq_abs] using hR hm
       linarith [le_max_left R 1, le_abs_self t]
  have hdg_zero : ∀ t, R₁ ≤ t → deriv g t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have hlt : |t| < R := by simpa [Real.norm_eq_abs] using hR (tsupport_deriv_subset hm)
      linarith [le_max_left R 1, le_abs_self t]
  have hdg_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := hg_cd.deriv'
  have hint1 : IntegrableOn (fun t ↦ -w t * deriv g t) (Set.Ioi 0) volume :=
    ((hw_cont.neg.mul hdg_cd.continuous).integrable_of_hasCompactSupport
      hg_supp.deriv.mul_left).integrableOn
  have hint2 : IntegrableOn (fun t ↦ w' t * g t) (Set.Ioi 0) volume :=
    ((hw'_cont.mul hg_cd.continuous).integrable_of_hasCompactSupport hg_supp.mul_left).integrableOn
  have hsplit : ∀ {h : ℝ → ℝ}, IntegrableOn h (Set.Ioi 0) volume → (∀ t, R₁ ≤ t → h t = 0) →
      (∫ t in Set.Ioi (0 : ℝ), h t) = ∫ t in (0 : ℝ)..R₁, h t := fun {h} hint hz ↦ by
    rw [intervalIntegral.integral_of_le hR₁.le, ← Set.Ioc_union_Ioi_eq_Ioi hR₁.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hR₁.le)),
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ hz t (Set.mem_Ioi.mp ht).le, add_zero]
  have hftc : (∫ t in (0 : ℝ)..R₁, (w' t * g t + w t * deriv g t)) = w R₁ * g R₁ - w 0 * g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR₁.le
      (hw_cont.mul hg_cd.continuous).continuousOn
      (fun t ht ↦ (hw_deriv t ht.1).mul (hg_cd.differentiable (by simp) t).hasDerivAt)
      (((hw'_cont.mul hg_cd.continuous).add (hw_cont.mul hdg_cd.continuous)).intervalIntegrable
        0 R₁)
  have hadd : (∫ t in (0 : ℝ)..R₁, (w' t * g t + w t * deriv g t)) =
      (∫ t in (0 : ℝ)..R₁, w' t * g t) + ∫ t in (0 : ℝ)..R₁, w t * deriv g t :=
    intervalIntegral.integral_add ((hw'_cont.mul hg_cd.continuous).intervalIntegrable 0 R₁)
      ((hw_cont.mul hdg_cd.continuous).intervalIntegrable 0 R₁)
  have hneg : (∫ t in (0 : ℝ)..R₁, -w t * deriv g t) = -∫ t in (0 : ℝ)..R₁, w t * deriv g t := by
    rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hsplit hint1 fun t ht ↦ by simp [hdg_zero t ht],
    hsplit hint2 fun t ht ↦ by simp [hg_zero t ht], hneg]
  rw [hadd, hg_zero R₁ le_rfl, mul_zero, zero_sub] at hftc; linarith

private lemma restrict_upperHalfSpace_eq_prod_loc (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)).restrict (upperHalfSpace n) =
      volume.prod (volume.restrict (Set.Ioi (0 : ℝ))) := by
  rw [upperHalfSpace_def, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

private lemma memLocLpHalfSpace_of_continuous_loc (n : ℕ) (q : ℝ≥0∞)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hu : Continuous u) : MemLocLpHalfSpace n q u := by
  rw [memLocLpHalfSpace_iff]; intro r _
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n) × ℝ)
    r).exists_bound_of_continuousOn hu.continuousOn
  have hsub : scaledCylinder n r 1 ⊆ Metric.closedBall 0 r := fun z hz ↦ by
    rcases mem_scaledCylinder.mp hz with ⟨hz1, hz2_pos, hz2_lt⟩; rw [Real.rpow_one] at hz2_lt
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le hz1.le ((abs_of_pos hz2_pos).trans_le hz2_lt.le)
  have : IsFiniteMeasure (volume.restrict (scaledCylinder n r 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_scaledCylinder_lt_top n r 1⟩
  exact (memLp_top_of_bound hu.aestronglyMeasurable C (ae_restrict_of_forall_mem
    (measurableSet_scaledCylinder n r 1) fun z hz ↦ hC z (hsub hz))).mono_exponent le_top

/-- General-nonlinearity temporal ODE sharpness converse at $k = 1$ (Remark 1):
if $f$ is an admissible nonlinearity with $p > 0$ and fails `HasFiniteUpperTimeIntegral 1 f`,
there exists a continuous profile $w \ge 1$ on $[0, \infty)$ with $w(0) = 1$ such that
$u(x, t) = w(t)$ solves $\partial_t u - \mathcal{L} u = f(|u|)$ globally with $u_0 = 1$ and
operator `porousMediumCoeff n m p`. -/
theorem exists_positive_parabolic_solution_of_not_hasFiniteUpperTimeIntegral
    {n m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : 0 < p) {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity p f) (hnt : ¬ HasFiniteUpperTimeIntegral 1 f) :
    ∃ (w : ℝ → ℝ), Continuous w ∧ (∀ t : ℝ, 0 ≤ t → 1 ≤ w t) ∧ w 0 = 1 ∧
      IsGlobalWeakEquationSolution n 1 m p (porousMediumCoeff n m p) (fun _ _ ↦ 1) f
        (fun z ↦ w z.2) ∧
      IsGlobalWeakSolution n 1 m p (porousMediumCoeff n m p) (fun _ _ ↦ 1) f
        (fun z ↦ w z.2) ∧
      (∀ z ∈ upperHalfSpace n, 0 < (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ w z.2) z) ∧
      ¬ IsTrivialOnHalfSpace n (fun z ↦ w z.2) := by
  let Φ : ℝ → ℝ := fun s ↦ ∫ ξ in (1 : ℝ)..s, 1 / f (max ξ 1)
  have hΦ_mono := integral_one_div_f_max_strictMono hf
  have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ (1 / f (max s 1)) s := fun s ↦
    let hg := inv_f_max_one_cont hf
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 1 s)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun s ↦ (hΦ_deriv s).continuousAt
  have hΦ_surj : Function.Surjective Φ := fun y ↦ by
    obtain ⟨a, ha⟩ := (integral_one_div_f_max_tendsto_atBot hf).eventually_le_atBot y |>.exists
    obtain ⟨b, hb⟩ := (integral_one_div_f_max_tendsto_atTop hf hnt).eventually_ge_atTop y |>.exists
    have hab : a ≤ b := by by_contra hba; linarith [hΦ_mono (not_le.mp hba)]
    rcases intermediate_value_Icc hab hΦ_cont.continuousOn ⟨ha, hb⟩ with ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  let e : ℝ ≃o ℝ := hΦ_mono.orderIsoOfSurjective Φ hΦ_surj
  let w : ℝ → ℝ := fun t ↦ e.symm t
  have hw_cont : Continuous w := e.symm.continuous
  have hw0 : w 0 = 1 := by
    change e.symm 0 = 1; rw [← (intervalIntegral.integral_same : Φ 1 = 0)]
    exact e.symm_apply_apply 1
  have hw_ge_one : ∀ t : ℝ, 0 ≤ t → 1 ≤ w t := fun t ht ↦ hw0 ▸ e.symm.monotone ht
  have hw_deriv : ∀ t : ℝ, 0 < t → HasDerivAt w (f (w t)) t := fun t ht ↦ by
    have hΦ_d : HasDerivAt Φ (1 / f (w t)) (w t) := by
      have := hΦ_deriv (w t); rwa [max_eq_left (hw_ge_one t ht.le)] at this
    simpa only [one_div, inv_inv] using HasDerivAt.of_local_left_inverse hw_cont.continuousAt hΦ_d
      (one_div_pos.mpr (hf.pos (zero_lt_one.trans_le (hw_ge_one t ht.le)))).ne'
      (Filter.Eventually.of_forall e.apply_symm_apply)
  have hfw_cont : Continuous (fun t : ℝ ↦ f (max (w t) 1)) :=
    hf.continuousOn.comp_continuous (hw_cont.max continuous_const) fun t ↦
      zero_le_one.trans (le_max_right (w t) 1)
  let u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦ w z.2
  have hu_cont : Continuous u := hw_cont.comp continuous_snd
  have hu1 := memLocLpHalfSpace_of_continuous_loc n 1 hu_cont
  have hup := memLocLpHalfSpace_of_continuous_loc n (ENNReal.ofReal p) hu_cont
  have huf := memLocLpHalfSpace_of_continuous_loc n 1
    (hf.continuousOn.comp_continuous hu_cont.abs fun z ↦ abs_nonneg (u z))
  have ha := isAdmissibleOperator_porousMediumCoeff (n := n) (m := m) hp
  have heq_sol :
      IsGlobalWeakEquationSolution n 1 m p (porousMediumCoeff n m p) (fun _ _ ↦ 1) f u := by
    refine isGlobalWeakEquationSolution_iff.mpr ⟨hu1, hup, huf, fun φ hφ_cd hφ_supp ↦ ?_⟩
    have hint_α : ∀ α ∈ multiIndexFinset n m, IntegrableOn (fun z ↦ (-1 : ℝ) ^ m *
        porousMediumCoeff n m p α z (u z) * spatialMultiDeriv α φ z)
        (upperHalfSpace n) volume := fun α hα ↦
      ((ha.integrableOn_mul_of_hasCompactSupport hp hα hup (continuous_spatialMultiDeriv α hφ_cd)
        (hasCompactSupport_spatialMultiDeriv α hφ_supp)).const_mul ((-1 : ℝ) ^ m)).congr
          (Filter.Eventually.of_forall fun _ ↦ by ring)
    have hspatial_zero : (∫ z in upperHalfSpace n, ∑ α ∈ multiIndexFinset n m,
        (-1 : ℝ) ^ m * porousMediumCoeff n m p α z (u z) * spatialMultiDeriv α φ z) = 0 := by
      rw [integral_finsetSum _ hint_α]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      rw [restrict_upperHalfSpace_eq_prod_loc n, integral_prod_symm _
        (by rw [← restrict_upperHalfSpace_eq_prod_loc n]; exact hint_α α hα)]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t ↦ ?_); dsimp only
      rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ (-1 : ℝ) ^ m *
            porousMediumCoeff n m p α (x, t) (u (x, t)) * spatialMultiDeriv α φ (x, t)) =
          fun x ↦ ((-1 : ℝ) ^ m * porousMediumCoeff n m p α (0, t) (w t)) *
            spatialPartialDeriv α (fun y ↦ φ (y, t)) x from
        funext fun x ↦ by simp [u, porousMediumCoeff_apply, spatialMultiDeriv_def],
        integral_const_mul, integral_spatialPartialDeriv_eq_zero
          ((mem_multiIndexFinset.mp hα).symm ▸ hm) (show ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ φ (y, t))
            from hφ_cd.comp (contDiff_id.prodMk contDiff_const))
          (HasCompactSupport.of_support_subset_isCompact (hφ_supp.image continuous_fst) fun x hx ↦
            ⟨(x, t), subset_tsupport _ hx, rfl⟩), mul_zero]; rfl
    have hint_lhs : IntegrableOn (fun z ↦ (-1 : ℝ) ^ 1 * u z * timeIteratedDeriv 1 φ z)
        (upperHalfSpace n) volume :=
      ((hu1.integrableOn_mul_of_hasCompactSupport (continuous_timeIteratedDeriv 1 hφ_cd)
        (hasCompactSupport_timeIteratedDeriv 1 hφ_supp)).const_mul ((-1 : ℝ) ^ 1)).congr
          (Filter.Eventually.of_forall fun _ ↦ by ring)
    have hint_fw : IntegrableOn (fun z ↦ f (max (w z.2) 1) * φ z) (upperHalfSpace n) volume :=
      (memLocLpHalfSpace_of_continuous_loc n 1 (hfw_cont.comp continuous_snd))
        |>.integrableOn_mul_of_hasCompactSupport hφ_cd.continuous hφ_supp
    have hlhs_prod : (∫ z in upperHalfSpace n, (-1 : ℝ) ^ 1 * u z * timeIteratedDeriv 1 φ z) =
        ∫ x, ∫ t in Set.Ioi (0 : ℝ), -w t * deriv (fun s ↦ φ (x, s)) t := by
      rw [restrict_upperHalfSpace_eq_prod_loc n,
        integral_prod _ (by rwa [← restrict_upperHalfSpace_eq_prod_loc n])]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
        setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
          simp [u, timeIteratedDeriv_def, iteratedDeriv_one])
    have hrhs_prod : (∫ z in upperHalfSpace n, f |u z| * φ z) =
        ∫ x, ∫ t in Set.Ioi (0 : ℝ), f (max (w t) 1) * φ (x, t) := by
      have hint_rhs := huf.integrableOn_mul_of_hasCompactSupport hφ_cd.continuous hφ_supp
      rw [restrict_upperHalfSpace_eq_prod_loc n,
        integral_prod _ (by rwa [← restrict_upperHalfSpace_eq_prod_loc n])]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
        setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
          have hwt1 : 1 ≤ w t := hw_ge_one t (Set.mem_Ioi.mp ht).le
          dsimp [u]; rw [abs_of_pos (zero_lt_one.trans_le hwt1), max_eq_left hwt1])
    have hint_init : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin 1,
        (-1 : ℝ) ^ (i : ℕ) * (1 : ℝ) * timeIteratedDeriv (i : ℕ) φ (x, 0)) volume :=
      integrable_finsetSum _ fun i _ ↦
        ((continuous_timeIteratedDeriv_zero_slice (i : ℕ) hφ_cd).integrable_of_hasCompactSupport
          (hasCompactSupport_timeIteratedDeriv_zero_slice (i : ℕ) hφ_supp)).const_mul _
    have hint_fw_x : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        ∫ t in Set.Ioi (0 : ℝ), f (max (w t) 1) * φ (x, t)) volume :=
      (show Integrable (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ f (max (w z.2) 1) * φ z)
        (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) by
          rwa [← restrict_upperHalfSpace_eq_prod_loc n]).integral_prod_left
    rw [hspatial_zero, sub_zero, hlhs_prod, hrhs_prod, ← integral_add hint_init hint_fw_x]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [ibp_c1_time_Ioi hw_cont hfw_cont
      (fun t ht ↦ by rw [max_eq_left (hw_ge_one t ht.le)]; exact hw_deriv t ht)
      (show ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ φ (x, s))
        from hφ_cd.comp (contDiff_const.prodMk contDiff_id))
      (HasCompactSupport.of_support_subset_isCompact (hφ_supp.image continuous_snd) fun t ht ↦
        ⟨(x, t), subset_tsupport _ ht, rfl⟩), Fin.sum_univ_one]
    simp [hw0, timeIteratedDeriv_def]
  exact ⟨w, hw_cont, hw_ge_one, hw0, heq_sol, heq_sol.isGlobalWeakSolution,
    fun z hz ↦ zero_lt_one.trans_le (hw_ge_one z.2 (mem_upperHalfSpace.mp hz).le),
    not_isTrivialOnHalfSpace_const_space_of_pos hw_cont
      ⟨1, zero_lt_one, by linarith [hw_ge_one 1 zero_le_one]⟩⟩

end RemarkOne

/-! ### 2. Example 1: Power-Law Parabolic Blow-Up ($\max(1, p) < q \le p + m / n$) -/
section ExampleOne

/-- Example 1, concentric ball-integral version. -/
theorem globalWeakSolution_parabolic_rpow_trivial_of_monotone_ballIntegral {n m : ℕ} {A p q : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p) (hq_low : max 1 p < q)
    (hq_up : q ≤ p + (m : ℝ) / n) (ha : IsAdmissibleOperator n m A p a)
    (huInit : MemLocLpSpace n 1 (uInit 0))
    (hball : HasEventuallyMonotoneNonnegBallIntegral n (uInit 0))
    (hu : IsGlobalWeakSolution n 1 m p a uInit (fun ζ ↦ ζ ^ q) u) : IsTrivialOnHalfSpace n u := by
  have hq1 : 1 < q := (le_max_left 1 p).trans_lt hq_low
  have hqp : p < q := (le_max_right 1 p).trans_lt hq_low
  have hdim : (m : ℝ) * (1 - 1 / (1 : ℕ)) < n := by simpa using (Nat.cast_pos.mpr hn : (0 : ℝ) < n)
  exact globalWeakSolution_trivial_supercritical_of_monotone_ballIntegral hn le_rfl hm hA hp hdim
    (by linarith) ha (fun i ↦ by fin_cases i; exact huInit) hball
    (isAdmissibleNonlinearity_rpow hp hq1.le hqp.le) (hasFiniteUpperTimeIntegral_rpow le_rfl hq1)
    (hasFiniteUpperSpaceIntegral_rpow hm hqp)
    (by rw [criticalExponent_time_one hn]; exact hasInfiniteLowerIntegral_rpow hq_up) hu

/-- Example 1: parabolic power-law blow-up ($u_0 \ge 0$). -/
theorem globalWeakSolution_parabolic_rpow_trivial {n m : ℕ} {A p q : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p) (hq_low : max 1 p < q)
    (hq_up : q ≤ p + (m : ℝ) / n) (ha : IsAdmissibleOperator n m A p a)
    (huInit : MemLocLpSpace n 1 (uInit 0)) (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit 0 x)
    (hu : IsGlobalWeakSolution n 1 m p a uInit (fun ζ ↦ ζ ^ q) u) : IsTrivialOnHalfSpace n u :=
  globalWeakSolution_parabolic_rpow_trivial_of_monotone_ballIntegral hn hm hA hp hq_low hq_up ha
    huInit (hasEventuallyMonotoneNonnegBallIntegral_of_ae_nonneg huInit huInit_nn) hu

/-- Example 1 evolution-equation version. -/
theorem globalWeakEquationSolution_parabolic_rpow_trivial {n m : ℕ} {A p q : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p) (hq_low : max 1 p < q)
    (hq_up : q ≤ p + (m : ℝ) / n) (ha : IsAdmissibleOperator n m A p a)
    (huInit : MemLocLpSpace n 1 (uInit 0)) (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit 0 x)
    (hu : IsGlobalWeakEquationSolution n 1 m p a uInit (fun ζ ↦ ζ ^ q) u) :
    IsTrivialOnHalfSpace n u :=
  globalWeakSolution_parabolic_rpow_trivial hn hm hA hp hq_low hq_up ha huInit huInit_nn
    hu.isGlobalWeakSolution

/-- Example 1 finite-time blow-up corollary when $u_0 \ge 0$ a.e. and $u_0 \not\equiv 0$. -/
theorem not_exists_globalWeakSolution_parabolic_rpow_of_ne_zero {n m : ℕ} {A p q : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p) (hq_low : max 1 p < q)
    (hq_up : q ≤ p + (m : ℝ) / n) (ha : IsAdmissibleOperator n m A p a)
    (huInit : MemLocLpSpace n 1 (uInit 0)) (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit 0 x)
    (huInit_ne : ¬ (uInit 0 =ᵐ[volume] 0)) : ¬ ∃ u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      IsGlobalWeakSolution n 1 m p a uInit (fun ζ ↦ ζ ^ q) u := fun ⟨u, hu⟩ ↦
  not_isGlobalWeakSolution_of_isTrivialOnHalfSpace_of_ae_nonneg_ne_zero le_rfl hp ha
    (fun i ↦ by fin_cases i; exact huInit)
    (isAdmissibleNonlinearity_rpow hp ((le_max_left 1 p).trans_lt hq_low).le
      ((le_max_right 1 p).trans_lt hq_low).le) huInit_nn huInit_ne
    (globalWeakSolution_parabolic_rpow_trivial hn hm hA hp hq_low hq_up ha huInit huInit_nn hu) hu

/-- Fujita–Hayakawa critical heat specialization ($p = 1$, $m = 2$, $1 < q \le 1 + 2 / n$). -/
theorem globalWeakSolution_heat_fujita_trivial {n : ℕ} {q : ℝ}
    {uInit : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (hq_low : 1 < q) (hq_up : q ≤ 1 + 2 / (n : ℝ))
    (huInit : MemLocLpSpace n 1 (uInit 0)) (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit 0 x)
    (hu : IsGlobalWeakSolution n 1 2 1 (waveCoeff n) uInit (fun ζ ↦ ζ ^ q) u) :
    IsTrivialOnHalfSpace n u :=
  globalWeakSolution_parabolic_rpow_trivial hn (by norm_num) zero_lt_one zero_lt_one
    (by simpa only [max_self] using hq_low) (by simpa using hq_up)
    (isAdmissibleOperator_waveCoeff n) huInit huInit_nn hu

end ExampleOne

/-! ### 3. Example 2: Critical Logarithmic Parabolic Blow-Up ($\mu \ge -1$) -/
section ExampleTwo

/-- Example 2, concentric ball-integral version. -/
theorem globalWeakSolution_parabolic_criticalLog_trivial_of_monotone_ballIntegral
    {n m : ℕ} {A p μ : ℝ} {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p) (hcrit : 1 < p + (m : ℝ) / n)
    (hμ : -1 ≤ μ) (ha : IsAdmissibleOperator n m A p a) (huInit : MemLocLpSpace n 1 (uInit 0))
    (hball : HasEventuallyMonotoneNonnegBallIntegral n (uInit 0))
    (hu : IsGlobalWeakSolution n 1 m p a uInit (criticalLogNonlinearity n m p μ) u) :
    IsTrivialOnHalfSpace n u := by
  have hdim : (m : ℝ) * (1 - 1 / (1 : ℕ)) < n := by simpa using (Nat.cast_pos.mpr hn : (0 : ℝ) < n)
  exact globalWeakSolution_trivial_supercritical_of_monotone_ballIntegral hn le_rfl hm hA hp hdim
    (by linarith) ha (fun i ↦ by fin_cases i; exact huInit) hball
    (isAdmissibleNonlinearity_criticalLogNonlinearity_neg_one hn hm hp hcrit)
    (hasFiniteUpperTimeIntegral_criticalLogNonlinearity_neg_one hcrit)
    (hasFiniteUpperSpaceIntegral_criticalLogNonlinearity_neg_one hn hm)
    (hasInfiniteLowerIntegral_criticalLogNonlinearity_neg_one hn)
    (hu.of_le_on_nonneg (continuousOn_criticalLogNonlinearity hp)
      (fun ζ _ ↦ criticalLogNonlinearity_nonneg n m p (-1) ζ)
      (fun ζ _ ↦ criticalLogNonlinearity_neg_one_le hμ ζ))

/-- Example 2: critical logarithmic parabolic blow-up. -/
theorem globalWeakSolution_parabolic_criticalLog_trivial {n m : ℕ} {A p μ : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p) (hcrit : 1 < p + (m : ℝ) / n)
    (hμ : -1 ≤ μ) (ha : IsAdmissibleOperator n m A p a) (huInit : MemLocLpSpace n 1 (uInit 0))
    (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit 0 x)
    (hu : IsGlobalWeakSolution n 1 m p a uInit (criticalLogNonlinearity n m p μ) u) :
    IsTrivialOnHalfSpace n u :=
  globalWeakSolution_parabolic_criticalLog_trivial_of_monotone_ballIntegral hn hm hA hp hcrit hμ ha
    huInit (hasEventuallyMonotoneNonnegBallIntegral_of_ae_nonneg huInit huInit_nn) hu

/-- Example 2 evolution-equation version. -/
theorem globalWeakEquationSolution_parabolic_criticalLog_trivial {n m : ℕ} {A p μ : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p) (hcrit : 1 < p + (m : ℝ) / n)
    (hμ : -1 ≤ μ) (ha : IsAdmissibleOperator n m A p a) (huInit : MemLocLpSpace n 1 (uInit 0))
    (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit 0 x)
    (hu : IsGlobalWeakEquationSolution n 1 m p a uInit (criticalLogNonlinearity n m p μ) u) :
    IsTrivialOnHalfSpace n u :=
  globalWeakSolution_parabolic_criticalLog_trivial hn hm hA hp hcrit hμ ha huInit huInit_nn
    hu.isGlobalWeakSolution

/-- Example 2 finite-time blow-up corollary when $u_0 \ge 0$ a.e. and $u_0 \not\equiv 0$. -/
theorem not_exists_globalWeakSolution_parabolic_criticalLog_of_ne_zero {n m : ℕ} {A p μ : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p) (hcrit : 1 < p + (m : ℝ) / n)
    (hμ : -1 ≤ μ) (ha : IsAdmissibleOperator n m A p a) (huInit : MemLocLpSpace n 1 (uInit 0))
    (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit 0 x) (huInit_ne : ¬ (uInit 0 =ᵐ[volume] 0)) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      IsGlobalWeakSolution n 1 m p a uInit (criticalLogNonlinearity n m p μ) u := fun ⟨u, hu⟩ ↦
  not_isGlobalWeakSolution_of_isTrivialOnHalfSpace_of_ae_nonneg_ne_zero le_rfl hp ha
    (fun i ↦ by fin_cases i; exact huInit)
    (isAdmissibleNonlinearity_criticalLogNonlinearity_neg_one hn hm hp hcrit) huInit_nn
    huInit_ne (globalWeakSolution_parabolic_criticalLog_trivial hn hm hA hp hcrit hμ ha huInit
      huInit_nn hu) (hu.of_le_on_nonneg (continuousOn_criticalLogNonlinearity hp)
      (fun ζ _ ↦ criticalLogNonlinearity_nonneg n m p (-1) ζ)
      (fun ζ _ ↦ criticalLogNonlinearity_neg_one_le hμ ζ))

end ExampleTwo

/-! ### 4. Structural Convexity Lemma and Intended-Domain Joint Non-Vacuity Suite -/
section NonVacuity

private lemma ballIntegral_signChangingTrace_pos_witness {n : ℕ} (hn : 1 ≤ n) :
    ∃ R c : ℝ, 0 < R ∧ 0 < c ∧
      ∀ ρ ∈ Set.Ioo R (2 * R), c ≤ ballIntegral n (signChangingTrace n) ρ := by
  let c₀ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hc₀_pos : 0 < c₀ :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  refine ⟨2, c₀, by norm_num, hc₀_pos, fun ρ hρ ↦ ?_⟩
  rw [ballIntegral_signChangingTrace_of_one_le (by linarith [hρ.1])]
  have _ : (2 : ℝ) ≤ ρ ^ n := (by simpa using hρ.1.le : (2 : ℝ) ≤ ρ ^ 1).trans
    (pow_le_pow_right₀ (by linarith [hρ.1]) hn)
  exact le_mul_of_one_le_right hc₀_pos.le (by linarith)

/-- Structural positivity at zero in the subcritical fast-diffusion regime ($0 < p \le 1 - m/n$). -/
theorem pos_zero_of_isAdmissibleNonlinearity_of_hasSubcriticalLowerLimit {n m : ℕ} {p : ℝ}
    {f : ℝ → ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hp : 0 < p) (hp_le : p ≤ 1 - (m : ℝ) / n)
    (hf : IsAdmissibleNonlinearity p f) (hlim : HasSubcriticalLowerLimit n m p f) : 0 < f 0 := by
  rcases hasSubcriticalLowerLimit_iff.mp hlim with ⟨μ, hμ, htend⟩
  have _ : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have _ : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hμ_lt_one : μ < 1 := hμ.trans_le ((div_le_one (hp.trans_le hp_le)).mpr hp_le)
  by_contra! hf0_le
  have hf0 : f 0 = 0 := le_antisymm hf0_le hf.nonneg_zero
  obtain ⟨r, hgt, hr⟩ :=
    ((htend.eventually_gt_atTop (f 1 + 1)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hconv : f r ≤ f 1 * r := by
    simpa only [smul_eq_mul, hf0, mul_zero, zero_add, mul_one, one_mul, mul_comm r (f 1)] using
      hf.convexOn.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
        (by linarith [hr.2]) hr.1.le (sub_add_cancel 1 r)
  have hdiv_le : f r / r ^ μ ≤ f 1 := by
    calc f r / r ^ μ ≤ (f 1 * r) / r ^ μ :=
          div_le_div_of_nonneg_right hconv (Real.rpow_nonneg hr.1.le μ)
      _ = f 1 * r ^ (1 - μ) := by rw [mul_div_assoc, Real.rpow_sub hr.1, Real.rpow_one]
      _ ≤ f 1 * 1 := mul_le_mul_of_nonneg_left
          (Real.rpow_le_one hr.1.le hr.2.le (by linarith)) (hf.nonneg zero_le_one)
      _ = f 1 := mul_one (f 1)
  linarith

/-- Intended-domain joint non-vacuity witness for Low-Dimension Theorem 1 + Remark 3. -/
theorem joint_nonvacuity_low_dim_signChangingTrace :
    ¬ (∀ᵐ x ∂volume, 0 ≤ signChangingTrace 1 x) ∧
      HasEventuallyMonotoneNonnegBallIntegral 1 (signChangingTrace 1) ∧
      (∀ i : Fin 2, MemLocLpSpace 1 1 ((![0, signChangingTrace 1] :
        Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ) i)) ∧
      IsAdmissibleOperator 1 2 1 1 (waveCoeff 1) ∧
      IsAdmissibleNonlinearity 1 (fun ζ : ℝ ↦ ζ ^ (2 : ℝ)) ∧
      HasFiniteUpperTimeIntegral 2 (fun ζ : ℝ ↦ ζ ^ (2 : ℝ)) ∧
      HasFiniteUpperSpaceIntegral 2 1 (fun ζ : ℝ ↦ ζ ^ (2 : ℝ)) ∧
      ¬ ∃ u : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ,
        IsGlobalWeakSolution 1 2 2 1 (waveCoeff 1) ![0, signChangingTrace 1]
          (fun ζ : ℝ ↦ ζ ^ (2 : ℝ)) u := by
  have ha := isAdmissibleOperator_waveCoeff 1
  have huInit : ∀ i : Fin 2, MemLocLpSpace 1 1 ((![0, signChangingTrace 1] :
      Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ) i) := fun i ↦ by
    fin_cases i
    · exact memLocLpSpace_one_iff_locallyIntegrable.mpr continuous_const.locallyIntegrable
    · exact memLocLpSpace_signChangingTrace 1
  have hmono := hasEventuallyMonotoneNonnegBallIntegral_signChangingTrace (n := 1) le_rfl
  have hf := isAdmissibleNonlinearity_rpow (q := (2 : ℝ)) zero_lt_one (by norm_num) (by norm_num)
  have ht := hasFiniteUpperTimeIntegral_rpow (k := 2) (q := (2 : ℝ)) (by norm_num) (by norm_num)
  have hsp := hasFiniteUpperSpaceIntegral_rpow (m := 2) (p := 1) (q := (2 : ℝ)) (by norm_num)
    (by norm_num)
  exact ⟨not_ae_nonneg_signChangingTrace 1, hmono, huInit, ha, hf, ht, hsp,
    not_exists_globalWeakSolution_low_dim_of_ballIntegral_pos le_rfl (by norm_num) (by norm_num)
      zero_lt_one zero_lt_one (by norm_num) ha huInit
      (by simpa using hmono.hasEventuallyNonnegBallIntegral)
      (by simpa using ballIntegral_signChangingTrace_pos_witness (n := 1) le_rfl) hf ht hsp⟩

/-- Intended-domain joint non-vacuity witness for Supercritical Theorem 2 + Example 2 + Remark 3. -/
theorem joint_nonvacuity_supercritical_criticalLog_signChangingTrace :
    ¬ (∀ᵐ x ∂volume, 0 ≤ signChangingTrace 3 x) ∧
      HasEventuallyMonotoneNonnegBallIntegral 3 (signChangingTrace 3) ∧
      MemLocLpSpace 3 1 (signChangingTrace 3) ∧
      IsAdmissibleOperator 3 2 1 1 (porousMediumCoeff 3 2 1) ∧
      IsAdmissibleNonlinearity 1 (criticalLogNonlinearity 3 2 1 (-1)) ∧
      HasFiniteUpperTimeIntegral 1 (criticalLogNonlinearity 3 2 1 (-1)) ∧
      HasFiniteUpperSpaceIntegral 2 1 (criticalLogNonlinearity 3 2 1 (-1)) ∧
      HasInfiniteLowerIntegral (criticalExponent 3 1 2 1) (criticalLogNonlinearity 3 2 1 (-1)) ∧
      ¬ ∃ u : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ,
        IsGlobalWeakSolution 3 1 2 1 (porousMediumCoeff 3 2 1) ![signChangingTrace 3]
          (criticalLogNonlinearity 3 2 1 (-1)) u := by
  have ha := isAdmissibleOperator_porousMediumCoeff (n := 3) (m := 2) (p := 1) zero_lt_one
  have hu0 := memLocLpSpace_signChangingTrace 3
  have hmono := hasEventuallyMonotoneNonnegBallIntegral_signChangingTrace (n := 3) (by norm_num)
  have hcrit : (1 : ℝ) < 1 + (2 : ℝ) / (3 : ℕ) := by norm_num
  have hf := isAdmissibleNonlinearity_criticalLogNonlinearity_neg_one (n := 3) (m := 2) (p := 1)
    (by norm_num) (by norm_num) zero_lt_one hcrit
  have ht :=
    hasFiniteUpperTimeIntegral_criticalLogNonlinearity_neg_one (n := 3) (m := 2) (p := 1) hcrit
  have hsp := hasFiniteUpperSpaceIntegral_criticalLogNonlinearity_neg_one (n := 3) (m := 2) (p := 1)
    (by norm_num) (by norm_num)
  have hlow := hasInfiniteLowerIntegral_criticalLogNonlinearity_neg_one (n := 3) (m := 2) (p := 1)
    (by norm_num)
  exact ⟨not_ae_nonneg_signChangingTrace 3, hmono, hu0, ha, hf, ht, hsp, hlow,
    not_exists_globalWeakSolution_supercritical_of_ballIntegral_pos (by norm_num) le_rfl
      (by norm_num) zero_lt_one zero_lt_one (by norm_num) (by norm_num) ha (n := 3) (k := 1)
      (m := 2) (uInit := ![signChangingTrace 3]) (fun i ↦ by fin_cases i; exact hu0)
      hmono.hasEventuallyNonnegBallIntegral
      (by simpa using ballIntegral_signChangingTrace_pos_witness (n := 3) (by norm_num))
      hf ht hsp hlow⟩

/-- Intended-domain joint non-vacuity witness for Subcritical Theorem 3 and Theorem 4. -/
theorem joint_nonvacuity_subcritical_and_pos_zero :
    IsAdmissibleOperator 3 2 1 (1 / 3) (porousMediumCoeff 3 2 (1 / 3)) ∧
      IsAdmissibleNonlinearity (1 / 3) (fun ζ : ℝ ↦ 1 + |ζ| ^ (2 : ℝ)) ∧
      HasFiniteUpperTimeIntegral 1 (fun ζ : ℝ ↦ 1 + |ζ| ^ (2 : ℝ)) ∧
      HasFiniteUpperSpaceIntegral 2 (1 / 3) (fun ζ : ℝ ↦ 1 + |ζ| ^ (2 : ℝ)) ∧
      HasSubcriticalLowerLimit 3 2 (1 / 3) (fun ζ : ℝ ↦ 1 + |ζ| ^ (2 : ℝ)) ∧
      0 < (fun ζ : ℝ ↦ 1 + |ζ| ^ (2 : ℝ)) 0 ∧
      HasEventuallyMonotoneNonnegBallIntegral 3 (signChangingTrace 3) ∧
      ¬ ∃ u : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ,
        IsGlobalWeakSolution 3 1 2 (1 / 3) (porousMediumCoeff 3 2 (1 / 3)) ![signChangingTrace 3]
          (fun ζ : ℝ ↦ 1 + |ζ| ^ (2 : ℝ)) u := by
  let f : ℝ → ℝ := fun ζ ↦ 1 + |ζ| ^ (2 : ℝ)
  have hp : (0 : ℝ) < 1 / 3 := by norm_num
  have ha := isAdmissibleOperator_porousMediumCoeff (n := 3) (m := 2) hp
  have hf_eq : Set.EqOn f (fun ζ : ℝ ↦ 1 + ζ ^ (2 : ℝ)) (Set.Ici 0) :=
    fun ζ hζ ↦ by dsimp [f]; rw [abs_of_nonneg hζ]
  have hf_comp_eq : Set.EqOn (fun ζ : ℝ ↦ f (ζ ^ (1 / (1 / 3 : ℝ))))
      (fun ζ : ℝ ↦ 1 + ζ ^ (6 : ℝ)) (Set.Ici 0) := fun ζ hζ ↦ by
    dsimp [f]; rw [abs_of_nonneg (Real.rpow_nonneg hζ _), ← Real.rpow_mul hζ]; norm_num
  have hf : IsAdmissibleNonlinearity (1 / 3) f := isAdmissibleNonlinearity_iff.mpr
    ⟨(monotoneOn_const.add fun x hx y _ hxy ↦
        Real.rpow_le_rpow hx hxy (by norm_num)).congr hf_eq.symm,
      ((convexOn_const _ (convex_Ici 0)).add (convexOn_rpow (by norm_num))).congr hf_eq.symm,
      (monotoneOn_const.add fun x hx y _ hxy ↦
        Real.rpow_le_rpow hx hxy (by norm_num)).congr hf_comp_eq.symm,
      ((convexOn_const _ (convex_Ici 0)).add (convexOn_rpow (by norm_num))).congr hf_comp_eq.symm,
      fun ζ _ ↦ by dsimp [f]; positivity⟩
  have hmono_dom : ∀ {α β : ℝ}, 0 ≤ β →
      (∫⁻ ζ in Set.Ioi (1 : ℝ), ENNReal.ofReal (ζ ^ α / (ζ ^ (2 : ℝ)) ^ β)) < ⊤ →
      (∫⁻ ζ in Set.Ioi (1 : ℝ), ENNReal.ofReal (ζ ^ α / (f ζ) ^ β)) < ⊤ := fun {α β} hβ h ↦
    lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun ζ hζ ↦ ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_left (Real.rpow_nonneg (zero_lt_one.trans hζ).le _)
        (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hζ) _) _)
        (Real.rpow_le_rpow (Real.rpow_pos_of_pos (zero_lt_one.trans hζ) _).le
          (by dsimp [f]; rw [abs_of_pos (zero_lt_one.trans hζ)]; linarith) hβ))) h
  have ht := hasFiniteUpperTimeIntegral_iff.mpr (hmono_dom (by norm_num)
    (hasFiniteUpperTimeIntegral_iff.mp
      (hasFiniteUpperTimeIntegral_rpow (k := 1) (q := (2 : ℝ)) le_rfl (by norm_num))))
  have hsp := hasFiniteUpperSpaceIntegral_iff.mpr (hmono_dom (by norm_num)
    (hasFiniteUpperSpaceIntegral_iff.mp (hasFiniteUpperSpaceIntegral_rpow (m := 2) (p := 1 / 3)
      (q := (2 : ℝ)) (by norm_num) (by norm_num))))
  have hf0 : 0 < f 0 := by dsimp [f]; norm_num
  have hmono := hasEventuallyMonotoneNonnegBallIntegral_signChangingTrace (n := 3) (by norm_num)
  exact ⟨ha, hf, ht, hsp, hasSubcriticalLowerLimit_of_pos_zero hf hf0 hp (by norm_num), hf0, hmono,
    not_exists_globalWeakSolution_of_pos_zero_of_monotone_ballIntegral (by norm_num) le_rfl
      (by norm_num) zero_lt_one hp ha (uInit := ![signChangingTrace 3])
      (fun i ↦ by fin_cases i; exact memLocLpSpace_signChangingTrace 3) hmono hf ht hsp hf0⟩

end NonVacuity
end Papers.arxiv_2309_00574
