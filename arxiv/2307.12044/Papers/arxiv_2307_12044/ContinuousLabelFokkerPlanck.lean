module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giacomo Albi and Federica Ferrarese, "Kinetic description of swarming dynamics with topological
interaction and transient leaders", arXiv:2307.12044 (2023), https://arxiv.org/abs/2307.12044.
Original paper copyright (c) 2023 Giacomo Albi and Federica Ferrarese, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_12044/README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2307_12044.ContinuousLabels
public import Papers.arxiv_2307_12044.ContinuousLabelMoments
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Probability.Independence.Integration

/-!
# Grazing-Collision Fokker–Planck Limit for Continuous Labels (`arXiv:2307.12044`)

Formalization of the grazing-collision Fokker–Planck derivation in Remark 4 (`remark_kincont`) of
Giacomo Albi and Federica Ferrarese, *Kinetic description of swarming dynamics with topological
interaction and transient leaders* (`arXiv:2307.12044`,
`AF_arxiv.tex`):

- Scaled weak continuous-label collision operator (`scaledContLabelWeakOp`) and weak
  Fokker–Planck operator (`weakContLabelFokkerPlanck`).
- Rigorous grazing-collision convergence (`tendsto_scaledContLabelWeakOp`,
  `tendsto_scaledContLabelWeakOp_fokkerPlanck`), weak-to-strong equivalence on `[0, 1]`
  (`weakContLabelFokkerPlanck_eq_strong`), and zero-perturbation pure-drift limit
  (`tendsto_scaledContLabelWeakOp_pureDrift`).
- Non-vacuity witness on a symmetric Rademacher `±1` jump model (`rademacherRV`,
  `rademacherMeasure`, `rademacherJumpMeasure`, `rademacher_tendsto_fokkerPlanck_witness`).

## Source correspondence
- `AF_arxiv.tex`, lines 711–768: Eqs. `(3.34)`, `(3.37)`.

## Source notes
Repairs Remark 4 grazing scaling (`β = ε` rather than `β = 1 / ε`) and third-order Taylor
remainder (`1 / 6` with `∂³_λ φ`); see `ContinuousLabelMoments` and
`Papers/arxiv_2307_12044/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2307_12044

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Interval

section GrazingFokkerPlanck

/-- Scaled weak continuous-label collision operator. -/
noncomputable def scaledContLabelWeakOp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ν β : ℝ) (Θ : ℝ → ℝ → Ω → ℝ) (χ : Ω → ℝ) (f φ : ℝ → ℝ) : ℝ :=
  ν * ∫ lam in (0 : ℝ)..1, (∫ lamStar in (0 : ℝ)..1,
    ∫ ω, (φ (contLabelPostJump β (Θ lamStar lam ω) lam lamStar (χ ω)) - φ lam) ∂μ) * f lam

/-- Unfolding lemma for `scaledContLabelWeakOp`. -/
theorem scaledContLabelWeakOp_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ν β : ℝ) (Θ : ℝ → ℝ → Ω → ℝ) (χ : Ω → ℝ) (f φ : ℝ → ℝ) :
    scaledContLabelWeakOp μ ν β Θ χ f φ = ν * ∫ lam in (0 : ℝ)..1, (∫ lamStar in (0 : ℝ)..1,
      ∫ ω, (φ (contLabelPostJump β (Θ lamStar lam ω) lam lamStar (χ ω)) - φ lam) ∂μ) * f lam := by
  rfl

/-- Weak Fokker–Planck operator for continuous labels with noise variance `σ^2`. -/
noncomputable def weakContLabelFokkerPlanck (νBar σSq : ℝ) (p : ℝ → ℝ → ℝ) (f φ : ℝ → ℝ) : ℝ :=
  ∫ lam in (0 : ℝ)..1,
    (νBar * (∫ lamStar in (0 : ℝ)..1, p lamStar lam * (lamStar - lam)) * deriv φ lam +
      (νBar * σSq / 2) * (∫ lamStar in (0 : ℝ)..1, p lamStar lam * (lamStar - lam) ^ 2) *
        iteratedDeriv 2 φ lam) * f lam

/-- Unfolding lemma for `weakContLabelFokkerPlanck`. -/
theorem weakContLabelFokkerPlanck_def (νBar σSq : ℝ) (p : ℝ → ℝ → ℝ) (f φ : ℝ → ℝ) :
    weakContLabelFokkerPlanck νBar σSq p f φ = ∫ lam in (0 : ℝ)..1,
      (νBar * (∫ lamStar in (0 : ℝ)..1, p lamStar lam * (lamStar - lam)) * deriv φ lam +
        (νBar * σSq / 2) * (∫ lamStar in (0 : ℝ)..1, p lamStar lam * (lamStar - lam) ^ 2) *
          iteratedDeriv 2 φ lam) * f lam := by rfl

private lemma abs_add_cube_le (a b : ℝ) : |a + b| ^ 3 ≤ 4 * (|a| ^ 3 + |b| ^ 3) :=
  (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le a b) 3).trans (by
    nlinarith [sq_nonneg (|a| - |b|),
      mul_nonneg (add_nonneg (abs_nonneg a) (abs_nonneg b)) (sq_nonneg (|a| - |b|))])

private lemma continuousOn_intervalIntegral_of_continuousOn_prod {H : ℝ → ℝ → ℝ}
    (hH : ContinuousOn (Function.uncurry H) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun lam ↦ ∫ lamStar in (0 : ℝ)..1, H lam lamStar) (Set.Icc (0 : ℝ) 1) := by
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (I ×ˢ I)).bddAbove_image hH.norm
  let μI : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hfin : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  have hcont : ContinuousOn (fun lam ↦ ∫ lamStar, H lam lamStar ∂μI) I := by
    refine continuousOn_of_dominated (bound := fun _ ↦ M) ?_ ?_ (integrable_const M) ?_
    · exact fun lam hlam ↦ ((hH.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨hlam, hx⟩).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · exact fun lam hlam ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with lamStar hls
        exact hM ⟨(lam, lamStar), ⟨hlam, Set.Ioc_subset_Icc_self hls⟩, rfl⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with lamStar hls
      exact hH.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ ⟨hx, Set.Ioc_subset_Icc_self hls⟩
  simpa only [intervalIntegral.integral_of_le zero_le_one] using hcont

private lemma scaled_noise_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} {σSq : ℝ} (hZ_meas : AEMeasurable Z μ)
    (hZ1 : ∫ ω, Z ω ∂μ = 0) (hZ2 : ∫ ω, Z ω ^ 2 ∂μ = σSq)
    (hZ3 : Integrable (fun ω ↦ |Z ω| ^ 3) μ) (s : ℝ) (hs : 0 ≤ s) :
    let Y : Ω → ℝ := fun ω ↦ 1 + s * Z ω
    Integrable Y μ ∧ Integrable (fun ω ↦ Y ω ^ 2) μ ∧
      Integrable (fun ω ↦ (1 + s * |Z ω|) ^ 3) μ ∧
      Integrable (fun ω ↦ |Y ω| ^ 3) μ ∧
      (∫ ω, Y ω ∂μ = 1) ∧ (∫ ω, Y ω ^ 2 ∂μ = 1 + s ^ 2 * σSq) ∧
      (∫ ω, |Y ω| ^ 3 ∂μ ≤ 4 * (1 + s ^ 3 * ∫ ω, |Z ω| ^ 3 ∂μ)) := by
  intro Y
  have hZ2_int := integrable_sq_of_integrable_abs_cube hZ_meas hZ3
  have hZ_int := integrable_of_integrable_sq hZ_meas hZ2_int
  have hZa := hZ_int.norm
  have hY1 : Integrable Y μ := (integrable_const 1).fun_add (hZ_int.const_mul s)
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) μ := by
    rw [show (fun ω ↦ Y ω ^ 2) = fun ω ↦ (1 + 2 * s * Z ω) + s ^ 2 * Z ω ^ 2 from
      funext fun _ ↦ by dsimp [Y]; ring]
    exact ((integrable_const 1).fun_add (hZ_int.const_mul (2 * s))).fun_add
      (hZ2_int.const_mul (s ^ 2))
  have hdom3 : Integrable (fun ω ↦ 4 * (1 + s ^ 3 * |Z ω| ^ 3)) μ :=
    ((integrable_const (1 : ℝ)).fun_add (hZ3.const_mul (s ^ 3))).const_mul 4
  have hAbs3 : Integrable (fun ω ↦ (1 + s * |Z ω|) ^ 3) μ := by
    refine hdom3.mono' ((aestronglyMeasurable_const.add (hZa.1.const_mul s)).pow 3)
      (ae_of_all _ fun ω ↦ ?_)
    have hnn : 0 ≤ 1 + s * |Z ω| := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hnn 3)]
    simpa [abs_of_nonneg hnn, abs_mul, mul_pow, abs_of_nonneg hs] using
      abs_add_cube_le 1 (s * |Z ω|)
  have hY3 : Integrable (fun ω ↦ |Y ω| ^ 3) μ := by
    refine hdom3.mono' ((hY1.1.norm).pow 3) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
    simpa [abs_mul, mul_pow, abs_of_nonneg hs] using abs_add_cube_le 1 (s * Z ω)
  have hM1 : ∫ ω, Y ω ∂μ = 1 := by
    dsimp [Y]
    rw [integral_add (integrable_const 1) (hZ_int.const_mul s), integral_const_mul,
      integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, hZ1, mul_zero,
      add_zero]
  have hM2 : ∫ ω, Y ω ^ 2 ∂μ = 1 + s ^ 2 * σSq := by
    rw [show (fun ω ↦ Y ω ^ 2) = fun ω ↦ (1 + 2 * s * Z ω) + s ^ 2 * Z ω ^ 2 from
        funext fun _ ↦ by dsimp [Y]; ring,
      integral_add ((integrable_const 1).fun_add (hZ_int.const_mul (2 * s)))
        (hZ2_int.const_mul (s ^ 2)),
      integral_add (integrable_const 1) (hZ_int.const_mul (2 * s)), integral_const_mul,
      integral_const_mul, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      one_smul, hZ1, hZ2, mul_zero, add_zero]
  have hM3 : ∫ ω, |Y ω| ^ 3 ∂μ ≤ 4 * (1 + s ^ 3 * ∫ ω, |Z ω| ^ 3 ∂μ) := by
    refine (integral_mono hY3 hdom3 fun ω ↦ ?_).trans_eq ?_
    · simpa [abs_mul, mul_pow, abs_of_nonneg hs] using abs_add_cube_le 1 (s * Z ω)
    · rw [integral_const_mul, integral_add (integrable_const 1) (hZ3.const_mul (s ^ 3)),
        integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
        integral_const_mul]
  exact ⟨hY1, hY2, hAbs3, hY3, hM1, hM2, hM3⟩

private lemma abs_taylor_step_bound {φ : ℝ → ℝ} {C₃ M₁ M₂ : ℝ} (hφ : ContDiff ℝ 3 φ)
    (hC₃ : ∀ y, |iteratedDeriv 3 φ y| ≤ C₃) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {y w B : ℝ} (hd1 : |deriv φ y| ≤ M₁) (hd2 : |iteratedDeriv 2 φ y| ≤ M₂) (hw : |w| ≤ B) :
    |φ (y + w) - φ y| ≤ M₁ * B + (1 / 2) * M₂ * B ^ 2 + (C₃ / 6) * B ^ 3 := by
  have hC₃_nn : 0 ≤ C₃ := (abs_nonneg _).trans (hC₃ 0)
  have ht1 := abs_taylor_deg2_add_le hφ hC₃ y w
  have htri : |φ (y + w) - φ y| ≤
      |φ (y + w) - (φ y + deriv φ y * w + (1 / 2) * iteratedDeriv 2 φ y * w ^ 2)| +
        |deriv φ y * w + (1 / 2) * iteratedDeriv 2 φ y * w ^ 2| := by
    rw [show φ (y + w) - φ y =
      (φ (y + w) - (φ y + deriv φ y * w + (1 / 2) * iteratedDeriv 2 φ y * w ^ 2)) +
      (deriv φ y * w + (1 / 2) * iteratedDeriv 2 φ y * w ^ 2) by ring]; exact abs_add_le _ _
  have htri2 : |deriv φ y * w + (1 / 2) * iteratedDeriv 2 φ y * w ^ 2| ≤
      M₁ * B + (1 / 2) * M₂ * B ^ 2 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul hd1 hw (abs_nonneg _) hM₁
    · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_sq, ← sq_abs w]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hd2 (by norm_num))
        (pow_le_pow_left₀ (abs_nonneg _) hw 2) (sq_nonneg _) (by positivity)
  have hpow3 : (C₃ / 6) * |w| ^ 3 ≤ (C₃ / 6) * B ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hw 3)
      (div_nonneg hC₃_nn (by norm_num : (0 : ℝ) ≤ 6))
  linarith

private lemma continuousOn_scaledTaylorStep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} {φ : ℝ → ℝ} {σSq C₃ M₁ M₂ ε : ℝ}
    (hZ_meas : AEMeasurable Z μ) (hZ1 : ∫ ω, Z ω ∂μ = 0) (hZ2 : ∫ ω, Z ω ^ 2 ∂μ = σSq)
    (hZ3 : Integrable (fun ω ↦ |Z ω| ^ 3) μ) (hφ : ContDiff ℝ 3 φ)
    (hC₃ : ∀ y, |iteratedDeriv 3 φ y| ≤ C₃) (hε : 0 < ε)
    (hM₁ : ∀ y ∈ Set.Icc (0 : ℝ) 1, |deriv φ y| ≤ M₁)
    (hM₂ : ∀ y ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv 2 φ y| ≤ M₂) :
    ContinuousOn (fun q : ℝ × ℝ ↦
        ∫ ω, (φ (q.2 + ε * (q.1 - q.2) * (1 + (1 / Real.sqrt ε) * Z ω)) - φ q.2) ∂μ)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  let sε : ℝ := 1 / Real.sqrt ε
  have hZ2_int := integrable_sq_of_integrable_abs_cube hZ_meas hZ3
  have hZa := (integrable_of_integrable_sq hZ_meas hZ2_int).norm
  have ⟨_, _, h3, _, _, _, _⟩ := scaled_noise_moments hZ_meas hZ1 hZ2 hZ3 sε (by positivity)
  have h1 : Integrable (fun ω ↦ 1 + sε * |Z ω|) μ := (integrable_const 1).fun_add (hZa.const_mul sε)
  have h2 : Integrable (fun ω ↦ (1 + sε * |Z ω|) ^ 2) μ := by
    have heq : (fun ω ↦ (1 + sε * |Z ω|) ^ 2) =
        fun ω ↦ (1 + 2 * sε * |Z ω|) + sε ^ 2 * Z ω ^ 2 :=
      funext fun ω ↦ by nlinarith [sq_abs (Z ω)]
    rw [heq]
    exact ((integrable_const 1).fun_add (hZa.const_mul (2 * sε))).fun_add
      (hZ2_int.const_mul (sε ^ 2))
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0 ⟨le_rfl, zero_le_one⟩)
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0 ⟨le_rfl, zero_le_one⟩)
  let bnd : Ω → ℝ := fun ω ↦ M₁ * (ε * (1 + sε * |Z ω|)) +
    (1 / 2) * M₂ * (ε * (1 + sε * |Z ω|)) ^ 2 + (C₃ / 6) * (ε * (1 + sε * |Z ω|)) ^ 3
  have hbnd : Integrable bnd μ :=
    ((h1.const_mul ε |>.const_mul M₁).fun_add ((h2.const_mul (ε ^ 2)).const_mul ((1 / 2) * M₂)
      |>.congr (ae_of_all _ fun ω ↦ by dsimp; ring))).fun_add
      ((h3.const_mul (ε ^ 3)).const_mul (C₃ / 6) |>.congr (ae_of_all _ fun ω ↦ by dsimp; ring))
  refine continuousOn_of_dominated (bound := bnd) ?_ ?_ hbnd ?_
  · intro q _
    have hm : AEMeasurable (fun ω ↦ q.2 + ε * (q.1 - q.2) * (1 + sε * Z ω)) μ :=
      aemeasurable_const.add ((aemeasurable_const.add (hZ_meas.const_mul sε)).const_mul _)
    exact (hφ.continuous.measurable.comp_aemeasurable hm).aestronglyMeasurable.sub
      aestronglyMeasurable_const
  · intro q hq; refine ae_of_all _ fun ω ↦ ?_; rw [Real.norm_eq_abs]
    have hdiff : |q.1 - q.2| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
    have hh : |ε * (q.1 - q.2) * (1 + sε * Z ω)| ≤ ε * (1 + sε * |Z ω|) := by
      rw [abs_mul, abs_mul, abs_of_pos hε]
      have htri := (abs_add_le 1 (sε * Z ω)).trans (by
        rw [abs_one, abs_mul, abs_of_nonneg (by positivity : 0 ≤ sε)])
      calc ε * |q.1 - q.2| * |1 + sε * Z ω| ≤ ε * 1 * (1 + sε * |Z ω|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdiff hε.le) htri (abs_nonneg _) (by positivity)
        _ = ε * (1 + sε * |Z ω|) := by ring
    exact abs_taylor_step_bound hφ hC₃ hM₁_nn hM₂_nn (hM₁ q.2 hq.2) (hM₂ q.2 hq.2) hh
  · exact ae_of_all _ fun ω ↦ ((hφ.continuous.comp (continuous_snd.add
      ((continuous_const.mul (continuous_fst.sub continuous_snd)).mul continuous_const))).sub
      (hφ.continuous.comp continuous_snd)).continuousOn

private lemma abs_scaledTaylorStep_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} {φ : ℝ → ℝ} {νBar σSq C₃ M₂ Mp ε lam lamStar pVal : ℝ}
    (hZ_meas : AEMeasurable Z μ) (hZ1 : ∫ ω, Z ω ∂μ = 0) (hZ2 : ∫ ω, Z ω ^ 2 ∂μ = σSq)
    (hZ3 : Integrable (fun ω ↦ |Z ω| ^ 3) μ) (hφ : ContDiff ℝ 3 φ)
    (hC₃ : ∀ y, |iteratedDeriv 3 φ y| ≤ C₃) (hε : 0 < ε)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hlamStar : lamStar ∈ Set.Icc (0 : ℝ) 1)
    (hp : |pVal| ≤ Mp) (hd2 : |iteratedDeriv 2 φ lam| ≤ M₂) :
    |(νBar / ε) * (pVal * ∫ ω,
        (φ (lam + ε * (lamStar - lam) * (1 + (1 / Real.sqrt ε) * Z ω)) - φ lam) ∂μ) -
      (νBar * pVal * (lamStar - lam) * deriv φ lam +
        (νBar * σSq / 2) * pVal * (lamStar - lam) ^ 2 * iteratedDeriv 2 φ lam)| ≤
      (|νBar| / 2) * Mp * M₂ * ε +
        |νBar| * Mp * (C₃ / 6) * 4 * (ε ^ 2 + Real.sqrt ε * ∫ ω, |Z ω| ^ 3 ∂μ) := by
  let sε : ℝ := 1 / Real.sqrt ε
  have ⟨hY1, hY2, _, hY3, hM1, hM2, hM3⟩ :=
    scaled_noise_moments hZ_meas hZ1 hZ2 hZ3 sε (by positivity)
  let c : ℝ := ε * (lamStar - lam)
  let Y : Ω → ℝ := fun ω ↦ 1 + sε * Z ω
  have hC₃_nn : 0 ≤ C₃ := (abs_nonneg _).trans (hC₃ 0)
  have h_int : Integrable (fun ω ↦ c * Y ω) μ := hY1.const_mul c
  have h2_int : Integrable (fun ω ↦ (c * Y ω) ^ 2) μ :=
    (hY2.const_mul (c ^ 2)).congr (ae_of_all _ fun ω ↦ by dsimp; ring)
  have h3_int : Integrable (fun ω ↦ |c * Y ω| ^ 3) μ :=
    (hY3.const_mul (|c| ^ 3)).congr (ae_of_all _ fun ω ↦ by
      change |c| ^ 3 * |Y ω| ^ 3 = |c * Y ω| ^ 3
      rw [← mul_pow, ← abs_mul])
  let rem : Ω → ℝ := fun ω ↦ φ (lam + c * Y ω) -
    (φ lam + deriv φ lam * (c * Y ω) + (1 / 2) * iteratedDeriv 2 φ lam * (c * Y ω) ^ 2)
  have hrem_int : Integrable rem μ := (h3_int.const_mul (C₃ / 6)).mono'
    ((hφ.continuous.measurable.comp_aemeasurable
      (aemeasurable_const.add h_int.aemeasurable)).aestronglyMeasurable.sub
      ((aestronglyMeasurable_const.add (h_int.1.const_mul _)).add (h2_int.1.const_mul _)))
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_taylor_deg2_add_le hφ hC₃ lam (c * Y ω))
  have hsε2 : sε ^ 2 = 1 / ε := by dsimp [sε]; rw [div_pow, one_pow, Real.sq_sqrt hε.le]
  have hG_split : ∫ ω, (φ (lam + c * Y ω) - φ lam) ∂μ =
      deriv φ lam * c + (1 / 2) * iteratedDeriv 2 φ lam * (c ^ 2 * (1 + sε ^ 2 * σSq)) +
        ∫ ω, rem ω ∂μ := by
    rw [show (fun ω ↦ φ (lam + c * Y ω) - φ lam) = fun ω ↦
        (deriv φ lam * (c * Y ω) + (1 / 2) * iteratedDeriv 2 φ lam * (c * Y ω) ^ 2) + rem ω from
        funext fun _ ↦ by dsimp [rem]; ring,
      integral_add ((h_int.const_mul _).fun_add (h2_int.const_mul _)) hrem_int,
      integral_add (h_int.const_mul _) (h2_int.const_mul _),
      show ∫ ω, deriv φ lam * (c * Y ω) ∂μ = deriv φ lam * (c * ∫ ω, Y ω ∂μ) by
        rw [integral_const_mul, integral_const_mul],
      show ∫ ω, (1 / 2) * iteratedDeriv 2 φ lam * (c * Y ω) ^ 2 ∂μ =
        (1 / 2) * iteratedDeriv 2 φ lam * (c ^ 2 * ∫ ω, Y ω ^ 2 ∂μ) by
        rw [integral_const_mul, show (fun ω ↦ (c * Y ω) ^ 2) = fun ω ↦ c ^ 2 * Y ω ^ 2 from
          funext fun _ ↦ by ring, integral_const_mul],
      hM1, hM2, mul_one]
  have hdl_bd : |lamStar - lam| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hlam.1, hlam.2, hlamStar.1, hlamStar.2]
  have hrem_bd : |∫ ω, rem ω ∂μ| ≤
      (C₃ / 6) * 4 * (ε ^ 3 + ε ^ 3 * sε ^ 3 * ∫ ω, |Z ω| ^ 3 ∂μ) := by
    have h1 : |∫ ω, rem ω ∂μ| ≤ (C₃ / 6) * ∫ ω, |c * Y ω| ^ 3 ∂μ := by
      rw [← integral_const_mul]
      exact abs_integral_le_integral_abs.trans (integral_mono hrem_int.abs (h3_int.const_mul _)
        fun ω ↦ abs_taylor_deg2_add_le hφ hC₃ lam (c * Y ω))
    have hc3 : |c| ^ 3 ≤ ε ^ 3 := by
      have : |c| ≤ ε := by
        dsimp [c]; rw [abs_mul, abs_of_pos hε]; exact mul_le_of_le_one_right hε.le hdl_bd
      exact pow_le_pow_left₀ (abs_nonneg _) this 3
    have hsε_nn : 0 ≤ sε := by positivity
    have h2 : ∫ ω, |c * Y ω| ^ 3 ∂μ ≤ ε ^ 3 * 4 * (1 + sε ^ 3 * ∫ ω, |Z ω| ^ 3 ∂μ) := by
      rw [show (fun ω ↦ |c * Y ω| ^ 3) = fun ω ↦ |c| ^ 3 * |Y ω| ^ 3 from
        funext fun _ ↦ by rw [abs_mul, mul_pow], integral_const_mul]
      have hZ3_nn : 0 ≤ ∫ ω, |Z ω| ^ 3 ∂μ := integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) 3
      have hfac_nn : 0 ≤ 4 * (1 + sε ^ 3 * ∫ ω, |Z ω| ^ 3 ∂μ) :=
        mul_nonneg (by norm_num) (add_nonneg zero_le_one (mul_nonneg (pow_nonneg hsε_nn 3) hZ3_nn))
      exact ((mul_le_mul_of_nonneg_left hM3 (pow_nonneg (abs_nonneg _) 3)).trans
        (mul_le_mul_of_nonneg_right hc3 hfac_nn)).trans_eq (by ring)
    calc |∫ ω, rem ω ∂μ| ≤ (C₃ / 6) * ∫ ω, |c * Y ω| ^ 3 ∂μ := h1
      _ ≤ (C₃ / 6) * (ε ^ 3 * 4 * (1 + sε ^ 3 * ∫ ω, |Z ω| ^ 3 ∂μ)) :=
          mul_le_mul_of_nonneg_left h2 (div_nonneg hC₃_nn (by norm_num : (0 : ℝ) ≤ 6))
      _ = (C₃ / 6) * 4 * (ε ^ 3 + ε ^ 3 * sε ^ 3 * ∫ ω, |Z ω| ^ 3 ∂μ) := by ring
  have hterm1 : |(νBar / 2) * ε * pVal * (lamStar - lam) ^ 2 * iteratedDeriv 2 φ lam| ≤
      (|νBar| / 2) * Mp * M₂ * ε := by
    have hsq : (lamStar - lam) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [hdl_bd, abs_nonneg (lamStar - lam)]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num,
      abs_of_pos hε, abs_sq]
    calc |νBar| / 2 * ε * |pVal| * (lamStar - lam) ^ 2 * |iteratedDeriv 2 φ lam|
        ≤ |νBar| / 2 * ε * Mp * 1 * M₂ := by
          have hMp_nn : 0 ≤ Mp := (abs_nonneg _).trans hp
          gcongr
      _ = (|νBar| / 2) * Mp * M₂ * ε := by ring
  have hsqrt_pow : (|νBar| / ε) * (ε ^ 3 * sε ^ 3) = |νBar| * Real.sqrt ε := by
    dsimp [sε]; have hne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    calc (|νBar| / ε) * (ε ^ 3 * (1 / Real.sqrt ε) ^ 3)
        = (|νBar| / (Real.sqrt ε) ^ 2) * (((Real.sqrt ε) ^ 2) ^ 3 * (1 / Real.sqrt ε) ^ 3) := by
            rw [Real.sq_sqrt hε.le]
      _ = |νBar| * Real.sqrt ε := by field_simp [hne]
  have hterm2 : |(νBar / ε) * pVal * ∫ ω, rem ω ∂μ| ≤
      |νBar| * Mp * (C₃ / 6) * 4 * (ε ^ 2 + Real.sqrt ε * ∫ ω, |Z ω| ^ 3 ∂μ) := by
    have hsε_nn : 0 ≤ sε := by positivity
    have hZ3_nn : 0 ≤ ∫ ω, |Z ω| ^ 3 ∂μ := integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) 3
    have hMp_nn : 0 ≤ Mp := (abs_nonneg _).trans hp
    have hpow_eq : (|νBar| / ε) * ε ^ 3 = |νBar| * ε ^ 2 := by field_simp [hε.ne']
    rw [abs_mul, abs_mul, abs_div, abs_of_pos hε]
    calc |νBar| / ε * |pVal| * |∫ ω, rem ω ∂μ|
        ≤ |νBar| / ε * Mp * ((C₃ / 6) * 4 * (ε ^ 3 + ε ^ 3 * sε ^ 3 * ∫ ω, |Z ω| ^ 3 ∂μ)) := by
            gcongr
      _ = Mp * (C₃ / 6) * 4 * ((|νBar| / ε) * ε ^ 3 +
            (|νBar| / ε) * (ε ^ 3 * sε ^ 3) * ∫ ω, |Z ω| ^ 3 ∂μ) := by ring
      _ = Mp * (C₃ / 6) * 4 * (|νBar| * ε ^ 2 + |νBar| * Real.sqrt ε * ∫ ω, |Z ω| ^ 3 ∂μ) := by
          rw [hsqrt_pow, hpow_eq]
      _ = |νBar| * Mp * (C₃ / 6) * 4 * (ε ^ 2 + Real.sqrt ε * ∫ ω, |Z ω| ^ 3 ∂μ) := by ring
  rw [show (νBar / ε) * (pVal * ∫ ω, (φ (lam + c * Y ω) - φ lam) ∂μ) -
      (νBar * pVal * (lamStar - lam) * deriv φ lam +
        (νBar * σSq / 2) * pVal * (lamStar - lam) ^ 2 * iteratedDeriv 2 φ lam) =
      (νBar / 2) * ε * pVal * (lamStar - lam) ^ 2 * iteratedDeriv 2 φ lam +
        (νBar / ε) * pVal * ∫ ω, rem ω ∂μ by
      rw [hG_split, hsε2]; dsimp [c]; field_simp [hε.ne']; ring]
  exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

private lemma weakContLabelFokkerPlanck_eq_iterated {p : ℝ → ℝ → ℝ} {f φ : ℝ → ℝ}
    (νBar σSq : ℝ) (hp : Continuous (Function.uncurry p)) :
    weakContLabelFokkerPlanck νBar σSq p f φ =
      ∫ lam in (0 : ℝ)..1,
        (∫ lamStar in (0 : ℝ)..1,
          νBar * p lamStar lam * (lamStar - lam) * deriv φ lam +
            (νBar * σSq / 2) * p lamStar lam * (lamStar - lam) ^ 2 * iteratedDeriv 2 φ lam) *
          f lam := by
  rw [weakContLabelFokkerPlanck_def]
  refine intervalIntegral.integral_congr fun lam _ ↦ ?_
  have hi1 : IntervalIntegrable (fun lamStar ↦ νBar * p lamStar lam * (lamStar - lam) *
      deriv φ lam) volume 0 1 :=
    ((((hp.comp (continuous_id.prodMk continuous_const)).const_mul νBar).mul
      (continuous_id.sub continuous_const)).mul continuous_const).continuousOn.intervalIntegrable
  have hi2 : IntervalIntegrable (fun lamStar ↦ (νBar * σSq / 2) * p lamStar lam *
      (lamStar - lam) ^ 2 * iteratedDeriv 2 φ lam) volume 0 1 :=
    ((((hp.comp (continuous_id.prodMk continuous_const)).const_mul (νBar * σSq / 2)).mul
      ((continuous_id.sub continuous_const).pow 2)).mul
      continuous_const).continuousOn.intervalIntegrable
  have h1e : (∫ lamStar in (0 : ℝ)..1, νBar * p lamStar lam * (lamStar - lam) * deriv φ lam) =
      (νBar * deriv φ lam) * ∫ lamStar in (0 : ℝ)..1, p lamStar lam * (lamStar - lam) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have h2e : (∫ lamStar in (0 : ℝ)..1, (νBar * σSq / 2) * p lamStar lam *
        (lamStar - lam) ^ 2 * iteratedDeriv 2 φ lam) =
      ((νBar * σSq / 2) * iteratedDeriv 2 φ lam) *
        ∫ lamStar in (0 : ℝ)..1, p lamStar lam * (lamStar - lam) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [intervalIntegral.integral_add hi1 hi2, h1e, h2e]; ring

/-- **Master grazing-collision Fokker–Planck limit**. -/
theorem tendsto_scaledContLabelWeakOp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} {Θ : ℝ → ℝ → Ω → ℝ} {p : ℝ → ℝ → ℝ}
    {f φ : ℝ → ℝ} {νBar σSq C₃ : ℝ}
    (hZ_meas : AEMeasurable Z μ) (hZ1 : ∫ ω, Z ω ∂μ = 0) (hZ2 : ∫ ω, Z ω ^ 2 ∂μ = σSq)
    (hZ3 : Integrable (fun ω ↦ |Z ω| ^ 3) μ)
    (hΘ_meas : ∀ lamStar ∈ Set.Icc (0 : ℝ) 1, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      AEMeasurable (Θ lamStar lam) μ)
    (hΘ01 : ∀ lamStar ∈ Set.Icc (0 : ℝ) 1, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      ∀ ω, Θ lamStar lam ω = 0 ∨ Θ lamStar lam ω = 1)
    (hInd : ∀ lamStar ∈ Set.Icc (0 : ℝ) 1, ∀ lam ∈ Set.Icc (0 : ℝ) 1, Θ lamStar lam ⟂ᵢ[μ] Z)
    (hΘ_mean : ∀ lamStar ∈ Set.Icc (0 : ℝ) 1, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      ∫ ω, Θ lamStar lam ω ∂μ = p lamStar lam)
    (hp : Continuous (Function.uncurry p)) (hf : Continuous f)
    (hφ : ContDiff ℝ 3 φ) (hC₃ : ∀ x, |iteratedDeriv 3 φ x| ≤ C₃) :
    Tendsto
      (fun ε : ℝ ↦
        scaledContLabelWeakOp μ (νBar / ε) ε Θ (fun ω ↦ (1 / Real.sqrt ε) * Z ω) f φ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (weakContLabelFokkerPlanck νBar σSq p f φ)) := by
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  obtain ⟨Mp, hMp⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (I ×ˢ I)).bddAbove_image
    hp.continuousOn.norm
  obtain ⟨Mf, hMf⟩ := (isCompact_Icc : IsCompact I).bddAbove_image hf.continuousOn.norm
  have hφ1_cont : Continuous (deriv φ) := hφ.continuous_deriv (by norm_num)
  have hφ2_cont : Continuous (iteratedDeriv 2 φ) := hφ.continuous_iteratedDeriv 2 (by norm_num)
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc : IsCompact I).bddAbove_image hφ1_cont.continuousOn.norm
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc : IsCompact I).bddAbove_image hφ2_cont.continuousOn.norm
  let c₁ : ℝ := (|νBar| / 2) * Mp * M₂ * Mf
  let c₂ : ℝ := |νBar| * Mp * (C₃ / 6) * 4 * Mf
  let c₃ : ℝ := |νBar| * Mp * (C₃ / 6) * 4 * (∫ ω, |Z ω| ^ 3 ∂μ) * Mf
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun ε : ℝ ↦ c₁ * ε + c₂ * ε ^ 2 + c₃ * Real.sqrt ε) := by fun_prop
  have hrhs : Tendsto (fun ε : ℝ ↦ c₁ * ε + c₂ * ε ^ 2 + c₃ * Real.sqrt ε)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hev : c₁ * (0 : ℝ) + c₂ * 0 ^ 2 + c₃ * Real.sqrt 0 = 0 := by simp
    simpa only [hev] using tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [Real.norm_eq_abs]
  let sε : ℝ := 1 / Real.sqrt ε
  let G : ℝ → ℝ → ℝ := fun lamStar lam ↦
    ∫ ω, (φ (lam + ε * (lamStar - lam) * (1 + sε * Z ω)) - φ lam) ∂μ
  have hG_cont : ContinuousOn (fun q : ℝ × ℝ ↦ G q.1 q.2) (I ×ˢ I) :=
    continuousOn_scaledTaylorStep hZ_meas hZ1 hZ2 hZ3 hφ hC₃ hε
      (fun y hy ↦ by simpa [Real.norm_eq_abs] using hM₁ ⟨y, hy, rfl⟩)
      (fun y hy ↦ by simpa [Real.norm_eq_abs] using hM₂ ⟨y, hy, rfl⟩)
  have hinner_eq : ∀ lam ∈ I, ∀ lamStar ∈ I,
      ∫ ω, (φ (contLabelPostJump ε (Θ lamStar lam ω) lam lamStar (sε * Z ω)) - φ lam) ∂μ =
        p lamStar lam * G lamStar lam := fun lam hlam lamStar hlamStar ↦ by
    have hpt : (fun ω ↦ φ (contLabelPostJump ε (Θ lamStar lam ω) lam lamStar (sε * Z ω)) - φ lam) =
        fun ω ↦ Θ lamStar lam ω *
          (φ (lam + ε * (lamStar - lam) * (1 + sε * Z ω)) - φ lam) := by
      funext ω; rcases hΘ01 lamStar hlamStar lam hlam ω with h0 | h1
      · simp [contLabelPostJump_def, h0]
      · simp [contLabelPostJump_def, h1]
    have hsplit := (hInd lamStar hlamStar lam hlam).integral_fun_comp_mul_comp
      (hΘ_meas lamStar hlamStar lam hlam) hZ_meas (f := id)
      (g := fun z ↦ φ (lam + ε * (lamStar - lam) * (1 + sε * z)) - φ lam)
      (by fun_prop) (by fun_prop)
    dsimp only [id_eq] at hsplit; rw [hpt, hsplit, hΘ_mean lamStar hlamStar lam hlam]
  let A : ℝ → ℝ → ℝ := fun lam lamStar ↦ (νBar / ε) * (p lamStar lam * G lamStar lam)
  let B : ℝ → ℝ → ℝ := fun lam lamStar ↦
    νBar * p lamStar lam * (lamStar - lam) * deriv φ lam +
      (νBar * σSq / 2) * p lamStar lam * (lamStar - lam) ^ 2 * iteratedDeriv 2 φ lam
  have houter_eq : scaledContLabelWeakOp μ (νBar / ε) ε Θ (fun ω ↦ sε * Z ω) f φ =
      ∫ lam in (0 : ℝ)..1, (∫ lamStar in (0 : ℝ)..1, A lam lamStar) * f lam := by
    rw [scaledContLabelWeakOp_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun lam hlam ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hlam
    have hcon : Set.EqOn
        (fun lamStar ↦ ∫ ω, (φ (contLabelPostJump ε (Θ lamStar lam ω) lam lamStar (sε * Z ω)) -
          φ lam) ∂μ) (fun lamStar ↦ p lamStar lam * G lamStar lam) (Set.uIcc 0 1) :=
      fun lamStar hls ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hls; exact hinner_eq lam hlam lamStar hls
    rw [intervalIntegral.integral_congr hcon, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  have hA_cont : ContinuousOn (Function.uncurry A) (I ×ˢ I) := continuousOn_const.mul
    ((hp.comp continuous_swap).continuousOn.fun_mul
      (hG_cont.comp (continuous_swap.continuousOn (s := I ×ˢ I)) fun q hq ↦ ⟨hq.2, hq.1⟩))
  have hB_cont : ContinuousOn (Function.uncurry B) (I ×ˢ I) := by
    have hp' : ContinuousOn (fun q : ℝ × ℝ ↦ p q.2 q.1) (I ×ˢ I) :=
      (hp.comp continuous_swap).continuousOn
    exact ((continuousOn_const.mul hp').fun_mul (continuous_snd.sub continuous_fst).continuousOn
      |>.fun_mul (hφ1_cont.comp continuous_fst).continuousOn).fun_add
      (((continuousOn_const.mul hp').fun_mul
        ((continuous_snd.sub continuous_fst).pow 2).continuousOn).fun_mul
        (hφ2_cont.comp continuous_fst).continuousOn)
  have hA_int : IntervalIntegrable (fun lam ↦ (∫ lamStar in (0 : ℝ)..1, A lam lamStar) * f lam)
      volume 0 1 := ((continuousOn_intervalIntegral_of_continuousOn_prod hA_cont).fun_mul
    hf.continuousOn).intervalIntegrable_of_Icc zero_le_one
  have hB_int : IntervalIntegrable (fun lam ↦ (∫ lamStar in (0 : ℝ)..1, B lam lamStar) * f lam)
      volume 0 1 := ((continuousOn_intervalIntegral_of_continuousOn_prod hB_cont).fun_mul
    hf.continuousOn).intervalIntegrable_of_Icc zero_le_one
  have hB_eq : weakContLabelFokkerPlanck νBar σSq p f φ =
      ∫ lam in (0 : ℝ)..1, (∫ lamStar in (0 : ℝ)..1, B lam lamStar) * f lam :=
    weakContLabelFokkerPlanck_eq_iterated νBar σSq hp
  rw [houter_eq, hB_eq, ← intervalIntegral.integral_sub hA_int hB_int]
  have houter_bd : ∀ lam ∈ Set.uIoc (0 : ℝ) 1,
      ‖(∫ lamStar in (0 : ℝ)..1, A lam lamStar) * f lam -
          (∫ lamStar in (0 : ℝ)..1, B lam lamStar) * f lam‖ ≤
        c₁ * ε + c₂ * ε ^ 2 + c₃ * Real.sqrt ε := fun lam hlam ↦ by
    rw [Set.uIoc_of_le zero_le_one] at hlam
    have hlamI : lam ∈ I := Set.Ioc_subset_Icc_self hlam
    have hAi : IntervalIntegrable (A lam) volume 0 1 :=
      (hA_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨hlamI, hx⟩).intervalIntegrable_of_Icc zero_le_one
    have hBi : IntervalIntegrable (B lam) volume 0 1 :=
      (hB_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨hlamI, hx⟩).intervalIntegrable_of_Icc zero_le_one
    have hnorm_in := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun lamStar ↦ A lam lamStar - B lam lamStar) fun lamStar hls ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hls
        have hlsI : lamStar ∈ I := Set.Ioc_subset_Icc_self hls
        rw [Real.norm_eq_abs]; dsimp only [A, B, G, sε]
        exact abs_scaledTaylorStep_sub_le (νBar := νBar) (σSq := σSq) hZ_meas hZ1 hZ2 hZ3 hφ hC₃
          hε hlamI hlsI (by simpa [Real.norm_eq_abs] using hMp ⟨(lamStar, lam), ⟨hlsI, hlamI⟩, rfl⟩)
          (by simpa [Real.norm_eq_abs] using hM₂ ⟨lam, hlamI, rfl⟩)
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, ← intervalIntegral.integral_sub hAi hBi]
    rw [show |(1 : ℝ) - 0| = 1 by norm_num, mul_one] at hnorm_in
    calc |∫ lamStar in (0 : ℝ)..1, A lam lamStar - B lam lamStar| * |f lam|
        ≤ ((|νBar| / 2) * Mp * M₂ * ε +
            |νBar| * Mp * (C₃ / 6) * 4 * (ε ^ 2 + Real.sqrt ε * ∫ ω, |Z ω| ^ 3 ∂μ)) * Mf :=
          mul_le_mul hnorm_in (by simpa [Real.norm_eq_abs] using hMf ⟨lam, hlamI, rfl⟩)
            (abs_nonneg _) (by
              have hC₃_nn : 0 ≤ C₃ := (abs_nonneg _).trans (hC₃ 0)
              have hMp_nn : 0 ≤ Mp := (norm_nonneg (p 0 0)).trans (hMp ⟨(0, 0),
                ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩)
              have hM₂_nn : 0 ≤ M₂ := (norm_nonneg (iteratedDeriv 2 φ 0)).trans
                (hM₂ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
              have hZ3_nn : 0 ≤ ∫ ω, |Z ω| ^ 3 ∂μ :=
                integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) 3
              exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
                (div_nonneg (abs_nonneg _) (by norm_num)) hMp_nn) hM₂_nn) hε.le)
                (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hMp_nn)
                  (div_nonneg hC₃_nn (by norm_num))) (by norm_num))
                  (add_nonneg (sq_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hZ3_nn))))
      _ = c₁ * ε + c₂ * ε ^ 2 + c₃ * Real.sqrt ε := by dsimp [c₁, c₂, c₃]; ring
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const houter_bd

/-- **Repaired grazing-collision Fokker–Planck weak limit** at unit variance `𝔼[Z^2] = 1`. -/
theorem tendsto_scaledContLabelWeakOp_fokkerPlanck {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} {Θ : ℝ → ℝ → Ω → ℝ} {p : ℝ → ℝ → ℝ}
    {f φ : ℝ → ℝ} {νBar C₃ : ℝ}
    (hZ_meas : AEMeasurable Z μ) (hZ1 : ∫ ω, Z ω ∂μ = 0) (hZ2 : ∫ ω, Z ω ^ 2 ∂μ = 1)
    (hZ3 : Integrable (fun ω ↦ |Z ω| ^ 3) μ)
    (hΘ_meas : ∀ lamStar ∈ Set.Icc (0 : ℝ) 1, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      AEMeasurable (Θ lamStar lam) μ)
    (hΘ01 : ∀ lamStar ∈ Set.Icc (0 : ℝ) 1, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      ∀ ω, Θ lamStar lam ω = 0 ∨ Θ lamStar lam ω = 1)
    (hInd : ∀ lamStar ∈ Set.Icc (0 : ℝ) 1, ∀ lam ∈ Set.Icc (0 : ℝ) 1, Θ lamStar lam ⟂ᵢ[μ] Z)
    (hΘ_mean : ∀ lamStar ∈ Set.Icc (0 : ℝ) 1, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      ∫ ω, Θ lamStar lam ω ∂μ = p lamStar lam)
    (hp : Continuous (Function.uncurry p)) (hf : Continuous f)
    (hφ : ContDiff ℝ 3 φ) (hC₃ : ∀ x, |iteratedDeriv 3 φ x| ≤ C₃) :
    Tendsto
      (fun ε : ℝ ↦
        scaledContLabelWeakOp μ (νBar / ε) ε Θ (fun ω ↦ (1 / Real.sqrt ε) * Z ω) f φ)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (∫ lam in (0 : ℝ)..1,
        (νBar * (∫ lamStar in (0 : ℝ)..1, p lamStar lam * (lamStar - lam)) * deriv φ lam +
          (νBar / 2) * (∫ lamStar in (0 : ℝ)..1, p lamStar lam * (lamStar - lam) ^ 2) *
            iteratedDeriv 2 φ lam) * f lam)) := by
  simpa only [weakContLabelFokkerPlanck_def, mul_one] using
    tendsto_scaledContLabelWeakOp hZ_meas hZ1 hZ2 hZ3 hΘ_meas hΘ01 hInd hΘ_mean hp hf hφ hC₃

/-- **Weak-to-strong equivalence for the continuous-label Fokker–Planck operator** on `[0, 1]`. -/
theorem weakContLabelFokkerPlanck_eq_strong (νBar : ℝ) (p : ℝ → ℝ → ℝ) (f φ : ℝ → ℝ)
    (hφ : ContDiff ℝ 2 φ) (hsupp : tsupport φ ⊆ Set.Ioo (0 : ℝ) 1)
    (hJ₁ : ContDiff ℝ 1
      (fun l ↦ f l * ∫ lamStar in (0 : ℝ)..1, (lamStar - l) * (νBar * p lamStar l)))
    (hJ₂ : ContDiff ℝ 2
      (fun l ↦ f l * ∫ lamStar in (0 : ℝ)..1, (lamStar - l) ^ 2 * (νBar * p lamStar l))) :
    weakContLabelFokkerPlanck νBar 1 p f φ =
      ∫ lam in (0 : ℝ)..1, (-deriv
        (fun l ↦ f l * ∫ lamStar in (0 : ℝ)..1, (lamStar - l) * (νBar * p lamStar l)) lam +
        (1 / 2) * iteratedDeriv 2 (fun l ↦ f l *
          ∫ lamStar in (0 : ℝ)..1, (lamStar - l) ^ 2 * (νBar * p lamStar l)) lam) * φ lam := by
  let J₁ : ℝ → ℝ := fun l ↦ f l * ∫ lamStar in (0 : ℝ)..1, (lamStar - l) * (νBar * p lamStar l)
  let J₂ : ℝ → ℝ := fun l ↦ f l * ∫ lamStar in (0 : ℝ)..1, (lamStar - l) ^ 2 * (νBar * p lamStar l)
  have h1 : ∀ lam : ℝ,
      νBar * (∫ lamStar in (0 : ℝ)..1, p lamStar lam * (lamStar - lam)) * deriv φ lam * f lam =
        J₁ lam * iteratedDeriv 1 φ lam := fun lam ↦ by
    dsimp [J₁]; rw [iteratedDeriv_one, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr (f := fun lamStar ↦ νBar * (p lamStar lam * (lamStar - lam)))
        (g := fun lamStar ↦ (lamStar - lam) * (νBar * p lamStar lam)) fun _ _ ↦ by ring]; ring
  have h2 : ∀ lam : ℝ,
      (νBar * 1 / 2) * (∫ lamStar in (0 : ℝ)..1, p lamStar lam * (lamStar - lam) ^ 2) *
          iteratedDeriv 2 φ lam * f lam = (1 / 2) * (J₂ lam * iteratedDeriv 2 φ lam) := fun lam ↦ by
    dsimp [J₂]
    rw [show (∫ lamStar in (0 : ℝ)..1, (lamStar - lam) ^ 2 * (νBar * p lamStar lam)) =
      νBar * ∫ lamStar in (0 : ℝ)..1, p lamStar lam * (lamStar - lam) ^ 2 by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring]; ring
  have hi1 : IntervalIntegrable (fun lam ↦ J₁ lam * iteratedDeriv 1 φ lam) volume 0 1 :=
    (hJ₁.continuous.mul (hφ.continuous_iteratedDeriv 1 (by norm_num))).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun lam ↦ (1 / 2) * (J₂ lam * iteratedDeriv 2 φ lam)) volume 0 1 :=
    ((hJ₂.continuous.mul (hφ.continuous_iteratedDeriv 2 le_rfl)).const_mul
      (1 / 2)).intervalIntegrable 0 1
  have hs1 : IntervalIntegrable (fun lam ↦ (-deriv J₁ lam) * φ lam) volume 0 1 :=
    ((hJ₁.continuous_deriv le_rfl).neg.mul hφ.continuous).intervalIntegrable 0 1
  have hs2 : IntervalIntegrable (fun lam ↦ ((1 / 2) * iteratedDeriv 2 J₂ lam) * φ lam)
      volume 0 1 :=
    (((hJ₂.continuous_iteratedDeriv 2 le_rfl).const_mul (1 / 2)).mul
      hφ.continuous).intervalIntegrable 0 1
  have hibp1 :=
    integral_mul_iteratedDeriv_eq_of_tsupport_subset 1 hJ₁ (hφ.of_le (by norm_num)) hsupp
  have hibp2 := integral_mul_iteratedDeriv_eq_of_tsupport_subset 2 hJ₂ hφ hsupp
  rw [iteratedDeriv_one, pow_one, neg_one_mul, ← intervalIntegral.integral_neg] at hibp1
  have hibp1' : ∫ lam in (0 : ℝ)..1, J₁ lam * iteratedDeriv 1 φ lam =
      ∫ lam in (0 : ℝ)..1, (-deriv J₁ lam) * φ lam := by simpa [neg_mul] using hibp1
  have hibp2' : (1 / 2) * ∫ lam in (0 : ℝ)..1, J₂ lam * iteratedDeriv 2 φ lam =
      ∫ lam in (0 : ℝ)..1, ((1 / 2) * iteratedDeriv 2 J₂ lam) * φ lam := by
    rw [hibp2, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [weakContLabelFokkerPlanck_def,
    show (fun lam ↦ (νBar * (∫ lamStar in (0 : ℝ)..1, p lamStar lam * (lamStar - lam)) *
      deriv φ lam + (νBar * 1 / 2) *
        (∫ lamStar in (0 : ℝ)..1, p lamStar lam * (lamStar - lam) ^ 2) *
          iteratedDeriv 2 φ lam) * f lam) =
      fun lam ↦ J₁ lam * iteratedDeriv 1 φ lam + (1 / 2) * (J₂ lam * iteratedDeriv 2 φ lam) from
      funext fun lam ↦ by rw [add_mul, h1 lam, h2 lam],
    intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    hibp1', hibp2', ← intervalIntegral.integral_add hs1 hs2]
  exact intervalIntegral.integral_congr fun lam _ ↦ by dsimp [J₁, J₂]; ring

/-- **Zero-perturbation pure-drift limit**: when `χ ≡ 0`, the diffusion term vanishes as
`ε → 0⁺` and only the drift term survives. -/
theorem tendsto_scaledContLabelWeakOp_pureDrift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Θ : ℝ → ℝ → Ω → ℝ} {p : ℝ → ℝ → ℝ}
    {f φ : ℝ → ℝ} {νBar C₃ : ℝ}
    (hΘ_meas : ∀ lamStar ∈ Set.Icc (0 : ℝ) 1, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      AEMeasurable (Θ lamStar lam) μ)
    (hΘ01 : ∀ lamStar ∈ Set.Icc (0 : ℝ) 1, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      ∀ ω, Θ lamStar lam ω = 0 ∨ Θ lamStar lam ω = 1)
    (hΘ_mean : ∀ lamStar ∈ Set.Icc (0 : ℝ) 1, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      ∫ ω, Θ lamStar lam ω ∂μ = p lamStar lam)
    (hp : Continuous (Function.uncurry p)) (hf : Continuous f)
    (hφ : ContDiff ℝ 3 φ) (hC₃ : ∀ x, |iteratedDeriv 3 φ x| ≤ C₃) :
    Tendsto
      (fun ε : ℝ ↦ scaledContLabelWeakOp μ (νBar / ε) ε Θ 0 f φ)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (∫ lam in (0 : ℝ)..1,
        (νBar * (∫ lamStar in (0 : ℝ)..1, p lamStar lam * (lamStar - lam)) * deriv φ lam) *
          f lam)) := by
  have hmain := tendsto_scaledContLabelWeakOp (Z := (0 : Ω → ℝ)) (νBar := νBar) (σSq := 0)
    aemeasurable_const (by simp) (by simp) (by simp)
    hΘ_meas hΘ01 (fun _ _ _ _ ↦ indepFun_const_right _ 0) hΘ_mean hp hf hφ hC₃
  have hchi : ∀ ε : ℝ, (fun ω : Ω ↦ (1 / Real.sqrt ε) * (0 : Ω → ℝ) ω) = (0 : Ω → ℝ) :=
    fun ε ↦ by funext ω; simp
  simpa only [hchi, weakContLabelFokkerPlanck_def, mul_zero, zero_div, zero_mul, add_zero]
    using hmain

/-- Symmetric Rademacher `±1` random variable on `Bool`. -/
def rademacherRV (b : Bool) : ℝ := if b then 1 else -1

/-- Unfolding lemma for `rademacherRV`. -/
theorem rademacherRV_def (b : Bool) : rademacherRV b = if b then 1 else -1 := by rfl

@[simp, grind =] theorem rademacherRV_true : rademacherRV true = 1 := by rfl
@[simp, grind =] theorem rademacherRV_false : rademacherRV false = -1 := by rfl

/-- Uniform probability measure on `Bool`. -/
noncomputable def rademacherMeasure : Measure Bool := Measure.uniformOfFinset Finset.univ

/-- Probability measure instance for the symmetric uniform distribution on `Bool`. -/
local instance instIsProbabilityMeasureRademacherMeasure :
    IsProbabilityMeasure rademacherMeasure := by
  refine ⟨?_⟩
  suffices h : (2 : ENNReal) / 2 = 1 by simpa [rademacherMeasure, Measure.uniformOfFinset_apply]
  exact ENNReal.div_self (by norm_num) (by norm_num)

/-- Centered mean `𝔼[Z] = 0` for the Rademacher witness. -/
theorem integral_rademacherRV : ∫ b, rademacherRV b ∂rademacherMeasure = 0 := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp [Measure.real, rademacherMeasure]

/-- Unit variance `𝔼[Z^2] = 1` for the Rademacher witness. -/
theorem integral_rademacherRV_sq : ∫ b, rademacherRV b ^ 2 ∂rademacherMeasure = 1 := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp [Measure.real, rademacherMeasure]; norm_num

/-- Finite third absolute moment for the Rademacher witness. -/
theorem integrable_rademacherRV_abs_cube :
    Integrable (fun b ↦ |rademacherRV b| ^ 3) rademacherMeasure := Integrable.of_finite

/-- Product probability measure on `Bool × ℝ` carrying Rademacher noise and an independent
`[0, 1]` uniform auxiliary coordinate. -/
noncomputable def rademacherJumpMeasure : Measure (Bool × ℝ) :=
  rademacherMeasure.prod (volume.restrict (Set.Icc (0 : ℝ) 1))

private instance instIsProbabilityMeasureUnitIcc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩

/-- Probability measure instance for `rademacherJumpMeasure`. -/
local instance instIsProbabilityMeasureRademacherJumpMeasure :
    IsProbabilityMeasure rademacherJumpMeasure := Measure.prod.instIsProbabilityMeasure _ _

/-- Rademacher noise coordinate `Z(b, u) = rademacherRV b` on `Bool × ℝ`. -/
def rademacherJumpZ : Bool × ℝ → ℝ := rademacherRV ∘ Prod.fst

/-- Independent Bernoulli(`p(λ_*, λ)`) threshold variable on `Bool × ℝ`. -/
noncomputable def rademacherBernoulliTheta (p : ℝ → ℝ → ℝ) (lamStar lam : ℝ) : Bool × ℝ → ℝ :=
  fun q ↦ if q.2 ≤ p lamStar lam then 1 else 0

/-- **Non-vacuity witness**: the concrete Rademacher `±1` jump model satisfies every
hypothesis of `tendsto_scaledContLabelWeakOp_fokkerPlanck` on `φ(λ) = λ^3`, `p(λ_*, λ) = λ_*`,
`f = 1`, `νBar = 1`. -/
theorem rademacher_tendsto_fokkerPlanck_witness :
    let p : ℝ → ℝ → ℝ := fun lamStar _ ↦ lamStar
    Tendsto
      (fun ε : ℝ ↦
        scaledContLabelWeakOp rademacherJumpMeasure (1 / ε) ε
          (rademacherBernoulliTheta p) (fun q ↦ (1 / Real.sqrt ε) * rademacherJumpZ q)
          (fun _ ↦ 1) (fun lam ↦ lam ^ 3))
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (∫ lam in (0 : ℝ)..1,
        (1 * (∫ lamStar in (0 : ℝ)..1, p lamStar lam * (lamStar - lam)) *
            deriv (fun x : ℝ ↦ x ^ 3) lam +
          (1 / 2) * (∫ lamStar in (0 : ℝ)..1, p lamStar lam * (lamStar - lam) ^ 2) *
            iteratedDeriv 2 (fun x : ℝ ↦ x ^ 3) lam) * 1)) := by
  intro p
  let μ := rademacherJumpMeasure
  have hZ_meas : AEMeasurable rademacherJumpZ μ :=
    (measurable_of_finite rademacherRV).comp measurable_fst |>.aemeasurable
  have hfst : μ.map Prod.fst = rademacherMeasure := by
    dsimp only [μ, rademacherJumpMeasure]; rw [Measure.map_fst_prod]; simp
  have hZ1 : ∫ q, rademacherJumpZ q ∂μ = 0 := by
    have hmap := (integral_map (μ := μ) measurable_fst.aemeasurable
      (measurable_of_finite rademacherRV).aestronglyMeasurable).symm
    rw [hfst] at hmap
    simpa [rademacherJumpZ] using hmap.trans integral_rademacherRV
  have hZ2 : ∫ q, rademacherJumpZ q ^ 2 ∂μ = 1 := by
    have hmap := (integral_map (μ := μ) measurable_fst.aemeasurable
      (measurable_of_finite fun b ↦ rademacherRV b ^ 2).aestronglyMeasurable).symm
    rw [hfst] at hmap
    simpa [rademacherJumpZ] using hmap.trans integral_rademacherRV_sq
  have hZ3 : Integrable (fun q ↦ |rademacherJumpZ q| ^ 3) μ := by
    refine (integrable_const (1 : ℝ)).mono' ((hZ_meas.aestronglyMeasurable.norm).pow 3)
      (ae_of_all _ fun q ↦ ?_)
    rcases hb : q.1 <;> simp [rademacherJumpZ, rademacherRV, hb]
  have hInd_coord : (Prod.snd : Bool × ℝ → ℝ) ⟂ᵢ[μ] Prod.fst :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable
      measurable_fst.aemeasurable).mpr (by
        change μ.map Prod.swap = (μ.map Prod.snd).prod (μ.map Prod.fst)
        dsimp only [μ, rademacherJumpMeasure]
        rw [Measure.map_snd_prod, Measure.map_fst_prod]
        simp only [measure_univ, one_smul]; exact Measure.prod_swap)
  have hΘ_meas : ∀ lamStar ∈ Set.Icc (0 : ℝ) 1, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      AEMeasurable (rademacherBernoulliTheta p lamStar lam) μ := fun lamStar _ lam _ ↦
    (Measurable.ite measurableSet_Iic measurable_const measurable_const).comp
      measurable_snd |>.aemeasurable
  have hΘ01 : ∀ lamStar ∈ Set.Icc (0 : ℝ) 1, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      ∀ q, rademacherBernoulliTheta p lamStar lam q = 0 ∨
        rademacherBernoulliTheta p lamStar lam q = 1 := fun lamStar _ lam _ q ↦ by
    dsimp [rademacherBernoulliTheta]; split_ifs <;> simp
  have hInd : ∀ lamStar ∈ Set.Icc (0 : ℝ) 1, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      rademacherBernoulliTheta p lamStar lam ⟂ᵢ[μ] rademacherJumpZ := fun lamStar _ lam _ ↦
    hInd_coord.comp
      (Measurable.ite measurableSet_Iic measurable_const measurable_const)
      (measurable_of_finite rademacherRV)
  have hΘ_mean : ∀ lamStar ∈ Set.Icc (0 : ℝ) 1, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      ∫ q, rademacherBernoulliTheta p lamStar lam q ∂μ = p lamStar lam := by
    intro lamStar hls lam _
    have hsnd : μ.map Prod.snd = volume.restrict (Set.Icc (0 : ℝ) 1) := by
      dsimp only [μ, rademacherJumpMeasure]; rw [Measure.map_snd_prod, measure_univ, one_smul]
    have hmap : ∫ q, rademacherBernoulliTheta p lamStar lam q ∂μ =
        ∫ u in Set.Icc (0 : ℝ) 1, (if u ≤ lamStar then (1 : ℝ) else 0) := by
      have hm := (integral_map (μ := μ) measurable_snd.aemeasurable
        (f := fun u : ℝ ↦ if u ≤ lamStar then (1 : ℝ) else 0)
        (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
        ).symm
      rw [hsnd] at hm; exact hm
    rw [hmap, show (fun u : ℝ ↦ if u ≤ lamStar then (1 : ℝ) else 0) =
        (Set.Iic lamStar).indicator (fun _ ↦ (1 : ℝ)) from funext fun u ↦ by simp [Set.indicator],
      setIntegral_indicator measurableSet_Iic, integral_const, smul_eq_mul, mul_one,
      Measure.real, Measure.restrict_apply_univ,
      show Set.Icc (0 : ℝ) 1 ∩ Set.Iic lamStar = Set.Icc 0 lamStar by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hls.2⟩, h2⟩⟩,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hls.1]
  have hC₃ : ∀ x : ℝ, |iteratedDeriv 3 (fun y : ℝ ↦ y ^ 3) x| ≤ 6 := fun x ↦ by
    rw [(cube_derivs x).2.2]; norm_num
  exact tendsto_scaledContLabelWeakOp_fokkerPlanck hZ_meas hZ1 hZ2 hZ3 hΘ_meas hΘ01 hInd hΘ_mean
    (by fun_prop) continuous_const (by fun_prop) hC₃

end GrazingFokkerPlanck

end Papers.arxiv_2307_12044
