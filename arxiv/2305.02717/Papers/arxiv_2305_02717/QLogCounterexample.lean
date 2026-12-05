module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangmei Sun, Fangqin Ye, Liuchang Zhou, "A
   Ces\`aro-like operator from Besov spaces to some spaces of analytic functions",
   arXiv:2305.02717, https://arxiv.org/abs/2305.02717v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.LogarithmicCarleson.Defs
public import PaperLib.Analysis.Complex.LogarithmicCarleson.Kernel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Non-Radial Reproducing-Kernel Counterexample (`arXiv:2305.02717`, Section 2)

Formalizes the non-radial counterexample in $\mathcal{Q}_{\log}^p$ showing that the support
assumption on $[0, 1)$ in the four-way reproducing-kernel characterization cannot be dropped for
general disc measures, together with an explicit lacunary witness in
$\mathcal{Q}_{\log}^{3/4} \setminus \mathcal{Q}_{\log}^{1/8}$.

## Main declarations

* `InQLogSpace`: membership predicate $f \in \mathcal{Q}_{\log}^p(\mathbb{D})$ requiring
  holomorphicity on $\mathbb{D}$ and $2$-logarithmic $p$-Carleson boundedness of
  $|f'(w)|^2 (1 - |w|^2)^p \, dA(w)$.
* `remark_3_unbounded_kernel`: for $0 < t < 1$, $0 < r < s < 1$ with $s = r + t$, and
  $f \in \mathcal{Q}_{\log}^s \setminus \mathcal{Q}_{\log}^t$, the induced disc measure is
  $2$-logarithmic $s$-Carleson while its four-way reproducing-kernel integral is unbounded on
  $\mathbb{D}$.
* `exists_mem_qLogSpace_diff`: explicit lacunary witness
  $f(z) = \sum_{k=0}^\infty 2^{-7k/16} z^{2^k}$ in
  $\mathcal{Q}_{\log}^{3/4} \setminus \mathcal{Q}_{\log}^{1/8}$.

## Source correspondence

In `main.tex` (`arXiv:2305.02717v1`):
* Remark 3 (lines 395–402): `InQLogSpace`, `remark_3_unbounded_kernel`,
  `exists_mem_qLogSpace_diff`.

## Formalization Notes

None.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2305_02717

/-! ### Non-Radial Kernel Failure in $\mathcal{Q}_{\log}^p$ -/

section Remark3

private lemma one_le_log_exp_div {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 ≤ Real.log (Real.exp 1 / u) := by
  rw [Real.log_div (Real.exp_ne_zero 1) hu0.ne', Real.log_exp]
  linarith [Real.log_nonpos hu0.le hu1]

/-- A holomorphic function $f \in H(\mathbb{D})$ belongs to the logarithmic Bloch/Möbius-type
space $\mathcal{Q}_{\log}^p$ ($p > 0$) iff $|f'(w)|^2 (1 - |w|^2)^p\,\mathrm{d}A(w)$ is a
$2$-logarithmic $p$-Carleson measure on the open unit disc. -/
def InQLogSpace (p : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
    Complex.IsLogCarlesonMeasure 2 p
      (Complex.diskAreaMeasure.withDensity
        (fun w : ℂ ↦ ENNReal.ofReal (‖deriv f w‖ ^ 2 * (1 - ‖w‖ ^ 2) ^ p)))

/-- For $0 < t < 1$, $0 < r < s < 1$ with $s = r + t$, and
$f \in \mathcal{Q}_{\log}^s \setminus \mathcal{Q}_{\log}^t$, the disc measure
$d\mu(w) = |f'(w)|^2 (1 - |w|^2)^s \, dA(w)$ is a $2$-logarithmic $s$-Carleson measure, yet the
reproducing-kernel integral $\int_{\mathbb{D}} \frac{(1 - |a|)^t (\log(e / (1 - |a|)))^2}
{(1 - |w|)^r |1 - a\overline{w}|^{s + t - r}} \, d\mu(w)$ is not uniformly integrable and bounded
over $a \in \mathbb{D}$. -/
theorem remark_3_unbounded_kernel {s t r : ℝ} (ht0 : 0 < t) (_ht1 : t < 1)
    (hr0 : 0 < r) (_hrs : r < s) (_hs1 : s < 1) (hs_eq : s = r + t)
    {f : ℂ → ℂ} (hf_s : InQLogSpace s f) (hf_not_t : ¬ InQLogSpace t f) :
    let μ := Complex.diskAreaMeasure.withDensity
      (fun w : ℂ ↦ ENNReal.ofReal (‖deriv f w‖ ^ 2 * (1 - ‖w‖ ^ 2) ^ s))
    Complex.IsLogCarlesonMeasure 2 s μ ∧
      ¬ ∃ C : ℝ, ∀ a ∈ ball (0 : ℂ) 1,
        IntegrableOn
          (fun w : ℂ ↦ (1 - ‖a‖) ^ t * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ 2 /
            ((1 - ‖w‖) ^ r * ‖1 - a * starRingEnd ℂ w‖ ^ (s + t - r)))
          (ball (0 : ℂ) 1) μ ∧
        ∫ w in ball (0 : ℂ) 1,
          (1 - ‖a‖) ^ t * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ 2 /
            ((1 - ‖w‖) ^ r * ‖1 - a * starRingEnd ℂ w‖ ^ (s + t - r)) ∂μ ≤ C := by
  intro μ
  refine ⟨hf_s.2, ?_⟩; rintro ⟨C, hC⟩; apply hf_not_t; refine ⟨hf_s.1, ?_⟩
  let ρ : ℝ → ℂ → ℝ := fun p w ↦ ‖deriv f w‖ ^ 2 * (1 - ‖w‖ ^ 2) ^ p
  have hρ_meas : ∀ p : ℝ, Measurable (fun w : ℂ ↦ ENNReal.ofReal (ρ p w)) := fun p ↦
    (((measurable_deriv f).norm.pow_const 2).mul
      ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const p)).ennreal_ofReal
  let μ_t : Measure ℂ := Complex.diskAreaMeasure.withDensity (fun w ↦ ENNReal.ofReal (ρ t w))
  have hsupp_t : μ_t (ball (0 : ℂ) 1)ᶜ = 0 := by
    rw [withDensity_apply _ isOpen_ball.measurableSet.compl]
    exact setLIntegral_measure_zero _ _ (ae_iff.mp Complex.ae_mem_ball_diskAreaMeasure)
  have h_wd_eq : ∀ (p : ℝ) (g : ℂ → ℝ), Measurable g →
      (IntegrableOn g (ball (0 : ℂ) 1)
          (Complex.diskAreaMeasure.withDensity (fun w ↦ ENNReal.ofReal (ρ p w))) ↔
        IntegrableOn (fun w : ℂ ↦ ρ p w * g w) (ball (0 : ℂ) 1) Complex.diskAreaMeasure) ∧
      ∫ w in ball (0 : ℂ) 1, g w
          ∂(Complex.diskAreaMeasure.withDensity (fun w ↦ ENNReal.ofReal (ρ p w))) =
        ∫ w in ball (0 : ℂ) 1, ρ p w * g w ∂Complex.diskAreaMeasure := by
    intro p g _
    have hrest :
        (Complex.diskAreaMeasure.withDensity (fun w ↦ ENNReal.ofReal (ρ p w))).restrict
          (ball (0 : ℂ) 1) =
        (Complex.diskAreaMeasure.restrict (ball (0 : ℂ) 1)).withDensity
          (fun w ↦ ENNReal.ofReal (ρ p w)) := restrict_withDensity isOpen_ball.measurableSet _
    have hae_fin : ∀ᵐ w ∂Complex.diskAreaMeasure.restrict (ball (0 : ℂ) 1),
        ENNReal.ofReal (ρ p w) < ⊤ := Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    have hae_congr : (fun w : ℂ ↦ (ENNReal.ofReal (ρ p w)).toReal • g w) =ᵐ[
        Complex.diskAreaMeasure.restrict (ball (0 : ℂ) 1)] (fun w : ℂ ↦ ρ p w * g w) := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with w hw
      have : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      dsimp [ρ]; rw [ENNReal.toReal_ofReal (by positivity)]
    refine ⟨?_, ?_⟩
    · rw [IntegrableOn, hrest, integrable_withDensity_iff_integrable_smul' (hρ_meas p) hae_fin]
      exact integrable_congr hae_congr
    · rw [hrest, integral_withDensity_eq_integral_toReal_smul (hρ_meas p) hae_fin]
      exact integral_congr_ae hae_congr
  have hfinite_t : IsFiniteMeasure μ_t := by
    refine ⟨?_⟩
    rw [show (univ : Set ℂ) = ball (0 : ℂ) 1 ∪ (ball (0 : ℂ) 1)ᶜ from (union_compl_self _).symm,
      measure_union disjoint_compl_right isOpen_ball.measurableSet.compl, hsupp_t, add_zero,
      withDensity_apply _ isOpen_ball.measurableSet]
    obtain ⟨hint_0, _⟩ := hC 0 (mem_ball_self zero_lt_one)
    let K_0 : ℂ → ℝ := fun w ↦ (1 - ‖(0 : ℂ)‖) ^ t *
      (Real.log (Real.exp 1 / (1 - ‖(0 : ℂ)‖))) ^ 2 /
      ((1 - ‖w‖) ^ r * ‖1 - (0 : ℂ) * starRingEnd ℂ w‖ ^ (s + t - r))
    have hK0_meas : Measurable K_0 :=
      measurable_const.div <| ((measurable_const.sub measurable_norm).pow_const _).mul
        (((continuous_const.sub
          (continuous_const.mul continuous_star)).norm.measurable).pow_const _)
    have hint0_area := ((h_wd_eq s K_0 hK0_meas).1).mp hint_0
    have hint_ρt : IntegrableOn (ρ t) (ball (0 : ℂ) 1) Complex.diskAreaMeasure := by
      refine (hint0_area.const_mul (2 ^ t)).mono'
        (((measurable_deriv f).norm.pow_const 2).mul
          ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const
            t)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with w hw
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr hw1
      have h1w2_ge : 1 - ‖w‖ ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      have h1w2_pos : 0 < 1 - ‖w‖ ^ 2 := lt_of_lt_of_le h1w h1w2_ge
      have hK0_val : K_0 w = 1 / (1 - ‖w‖) ^ r := by dsimp [K_0]; simp [Real.log_exp]
      have h_pow_t : (1 - ‖w‖ ^ 2) ^ t ≤ 2 ^ t * (1 - ‖w‖) ^ t := by
        rw [← Real.mul_rpow zero_le_two h1w.le]
        exact Real.rpow_le_rpow h1w2_pos.le (by nlinarith [norm_nonneg w]) ht0.le
      have h_pow_r : (1 - ‖w‖) ^ r ≤ (1 - ‖w‖ ^ 2) ^ r :=
        Real.rpow_le_rpow h1w.le h1w2_ge hr0.le
      have h_split : (1 - ‖w‖ ^ 2) ^ s = (1 - ‖w‖ ^ 2) ^ r * (1 - ‖w‖ ^ 2) ^ t := by
        rw [← Real.rpow_add h1w2_pos, hs_eq]
      have h_den_ne : (1 - ‖w‖) ^ r ≠ 0 := (Real.rpow_pos_of_pos h1w r).ne'
      dsimp [ρ]; rw [abs_of_nonneg (by positivity), hK0_val, h_split]
      calc ‖deriv f w‖ ^ 2 * (1 - ‖w‖ ^ 2) ^ t
          ≤ ‖deriv f w‖ ^ 2 * (2 ^ t * (1 - ‖w‖) ^ t) := by gcongr
        _ = 2 ^ t * (‖deriv f w‖ ^ 2 * ((1 - ‖w‖) ^ r * (1 - ‖w‖) ^ t) * (1 / (1 - ‖w‖) ^ r)) := by
            field_simp [h_den_ne]
        _ ≤ 2 ^ t * (‖deriv f w‖ ^ 2 * ((1 - ‖w‖ ^ 2) ^ r * (1 - ‖w‖ ^ 2) ^ t) *
              (1 / (1 - ‖w‖) ^ r)) := by gcongr
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ρt
      (ae_restrict_of_forall_mem isOpen_ball.measurableSet fun w hw ↦ by
        have : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        have : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
        dsimp [ρ]; positivity)]
    exact ENNReal.ofReal_lt_top
  rw [Complex.isLogCarlesonMeasure_iff_kernel zero_le_two (by linarith) ht0 hsupp_t]
  refine ⟨2 ^ t * max C 0, fun a ha ↦ ?_⟩
  obtain ⟨hint_a, hbound_a⟩ := hC a ha
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h1a : 0 < 1 - ‖a‖ := sub_pos.mpr ha1
  have h1a_sq_ge : 1 - ‖a‖ ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h1a_sq_pos : 0 < 1 - ‖a‖ ^ 2 := lt_of_lt_of_le h1a h1a_sq_ge
  have hlog_sq_nn : 0 ≤ Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2)) :=
    zero_le_one.trans (one_le_log_exp_div h1a_sq_pos (by nlinarith [norm_nonneg a]))
  have hlog_le : Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2)) ≤ Real.log (Real.exp 1 / (1 - ‖a‖)) :=
    Real.log_le_log (div_pos (Real.exp_pos 1) h1a_sq_pos)
      (div_le_div_of_nonneg_left (Real.exp_pos 1).le h1a h1a_sq_ge)
  let K_s : ℂ → ℝ := fun w ↦ (1 - ‖a‖) ^ t * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ 2 /
    ((1 - ‖w‖) ^ r * ‖1 - a * starRingEnd ℂ w‖ ^ (s + t - r))
  let K_t : ℂ → ℝ := fun w ↦ (1 - ‖a‖ ^ 2) ^ t / ‖1 - starRingEnd ℂ a * w‖ ^ (t + t)
  have hK_s_meas : Measurable K_s :=
    measurable_const.div <| ((measurable_const.sub measurable_norm).pow_const _).mul
      (((continuous_const.sub (continuous_const.mul continuous_star)).norm.measurable).pow_const _)
  have hK_t_meas : Measurable K_t := measurable_const.div
    (((continuous_const.sub (continuous_const.mul continuous_id)).norm.measurable).pow_const _)
  have hint_s_area := ((h_wd_eq s K_s hK_s_meas).1).mp hint_a
  have hpt : ∀ w ∈ ball (0 : ℂ) 1,
      (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2))) ^ (2 : ℝ) * (ρ t w * K_t w) ≤
        2 ^ t * (ρ s w * K_s w) := by
    intro w hw
    have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr (mem_ball_zero_iff.mp hw)
    have h1w_sq_ge : 1 - ‖w‖ ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have h1w_sq_pos : 0 < 1 - ‖w‖ ^ 2 := lt_of_lt_of_le h1w h1w_sq_ge
    have hconj : ‖1 - starRingEnd ℂ a * w‖ = ‖1 - a * starRingEnd ℂ w‖ := by
      rw [← Complex.norm_conj]; congr 1; simp
    have hnorm_pos : 0 < ‖1 - a * starRingEnd ℂ w‖ := by
      have h1 : 1 - ‖a‖ * ‖w‖ ≤ ‖1 - a * starRingEnd ℂ w‖ := by
        calc 1 - ‖a‖ * ‖w‖ = ‖(1 : ℂ)‖ - ‖a * starRingEnd ℂ w‖ := by simp
          _ ≤ ‖(1 : ℂ) - a * starRingEnd ℂ w‖ := norm_sub_norm_le _ _
      nlinarith [norm_nonneg a, norm_nonneg w, mem_ball_zero_iff.mp hw]
    have h_a_sq : (1 - ‖a‖ ^ 2) ^ t ≤ 2 ^ t * (1 - ‖a‖) ^ t := by
      rw [← Real.mul_rpow zero_le_two h1a.le]
      exact Real.rpow_le_rpow h1a_sq_pos.le (by nlinarith [norm_nonneg a]) ht0.le
    have h_log2 : (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2))) ^ (2 : ℝ) ≤
        (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ 2 := by
      rw [Real.rpow_two]; exact pow_le_pow_left₀ hlog_sq_nn hlog_le 2
    have h_w_split : (1 - ‖w‖ ^ 2) ^ s = (1 - ‖w‖ ^ 2) ^ r * (1 - ‖w‖ ^ 2) ^ t := by
      rw [← Real.rpow_add h1w_sq_pos, hs_eq]
    have h_wr : (1 - ‖w‖) ^ r ≤ (1 - ‖w‖ ^ 2) ^ r := Real.rpow_le_rpow h1w.le h1w_sq_ge hr0.le
    have h_den_ne : (1 - ‖w‖) ^ r * ‖1 - a * starRingEnd ℂ w‖ ^ (s + t - r) ≠ 0 :=
      mul_ne_zero (Real.rpow_pos_of_pos h1w r).ne' (Real.rpow_pos_of_pos hnorm_pos _).ne'
    dsimp [ρ, K_t, K_s]; rw [hconj, show t + t = s + t - r by linarith, h_w_split]
    calc (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2))) ^ (2 : ℝ) *
          (‖deriv f w‖ ^ 2 * (1 - ‖w‖ ^ 2) ^ t *
            ((1 - ‖a‖ ^ 2) ^ t / ‖1 - a * starRingEnd ℂ w‖ ^ (s + t - r)))
        ≤ (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ 2 *
            (‖deriv f w‖ ^ 2 * (1 - ‖w‖ ^ 2) ^ t *
              (2 ^ t * (1 - ‖a‖) ^ t / ‖1 - a * starRingEnd ℂ w‖ ^ (s + t - r))) := by gcongr
      _ = 2 ^ t * (‖deriv f w‖ ^ 2 * ((1 - ‖w‖) ^ r * (1 - ‖w‖ ^ 2) ^ t) *
            ((1 - ‖a‖) ^ t * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ 2 /
              ((1 - ‖w‖) ^ r * ‖1 - a * starRingEnd ℂ w‖ ^ (s + t - r)))) := by
          field_simp [h_den_ne]
      _ ≤ 2 ^ t * (‖deriv f w‖ ^ 2 * ((1 - ‖w‖ ^ 2) ^ r * (1 - ‖w‖ ^ 2) ^ t) *
            ((1 - ‖a‖) ^ t * (Real.log (Real.exp 1 / (1 - ‖a‖))) ^ 2 /
              ((1 - ‖w‖) ^ r * ‖1 - a * starRingEnd ℂ w‖ ^ (s + t - r)))) := by gcongr
  have hint_left : IntegrableOn
      (fun w : ℂ ↦ (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2))) ^ (2 : ℝ) * (ρ t w * K_t w))
      (ball (0 : ℂ) 1) Complex.diskAreaMeasure := by
    refine (hint_s_area.const_mul (2 ^ t)).mono'
      ((Measurable.const_mul ((hρ_meas t).ennreal_toReal.mul hK_t_meas)
        ((Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2))) ^ (2 : ℝ))).aestronglyMeasurable.congr ?_) ?_
    · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with w hw
      have : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      dsimp [ρ]; rw [ENNReal.toReal_ofReal (by positivity)]
    · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with w hw
      have : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      rw [Real.norm_of_nonneg (by dsimp [ρ, K_t]; positivity)]; exact hpt w hw
  rw [Complex.logCarlesonKernelIntegral_def, (h_wd_eq t K_t hK_t_meas).2, ← integral_const_mul]
  calc ∫ w in ball (0 : ℂ) 1,
        (Real.log (Real.exp 1 / (1 - ‖a‖ ^ 2))) ^ (2 : ℝ) * (ρ t w * K_t w)
        ∂Complex.diskAreaMeasure
      ≤ ∫ w in ball (0 : ℂ) 1, 2 ^ t * (ρ s w * K_s w) ∂Complex.diskAreaMeasure :=
        setIntegral_mono_on hint_left (hint_s_area.const_mul (2 ^ t)) isOpen_ball.measurableSet hpt
    _ = 2 ^ t * ∫ w in ball (0 : ℂ) 1, K_s w ∂μ := by
        rw [integral_const_mul, (h_wd_eq s K_s hK_s_meas).2]
    _ ≤ 2 ^ t * max C 0 :=
        mul_le_mul_of_nonneg_left (hbound_a.trans (le_max_left C 0)) (by positivity)

private lemma one_sub_inv_pow_ge_exp_neg_two {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (-2) ≤ (1 - 1 / (n : ℝ)) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hbase_pos : 0 < 1 - 1 / (n : ℝ) := by rw [sub_pos, div_lt_one hn_pos]; linarith
  have hinv_le : (1 - 1 / (n : ℝ))⁻¹ ≤ Real.exp (2 / (n : ℝ)) := by
    calc (1 - 1 / (n : ℝ))⁻¹ = 1 + 1 / ((n : ℝ) - 1) := by
          field_simp [hn_pos.ne', hnm1_pos.ne']; ring
      _ ≤ 1 + 2 / (n : ℝ) := by
          linarith [(show 1 / ((n : ℝ) - 1) ≤ 2 / (n : ℝ) by
            rw [div_le_div_iff₀ hnm1_pos hn_pos]; linarith)]
      _ ≤ Real.exp (2 / (n : ℝ)) := by simpa [add_comm] using Real.add_one_le_exp (2 / (n : ℝ))
  have hpow_le : ((1 - 1 / (n : ℝ)) ^ n)⁻¹ ≤ Real.exp 2 := by
    calc ((1 - 1 / (n : ℝ)) ^ n)⁻¹ = ((1 - 1 / (n : ℝ))⁻¹) ^ n := (inv_pow _ n).symm
      _ ≤ (Real.exp (2 / (n : ℝ))) ^ n := pow_le_pow_left₀ (inv_nonneg.mpr hbase_pos.le) hinv_le n
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; congr 1; field_simp [hn_pos.ne']
  calc Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
    _ ≤ (1 - 1 / (n : ℝ)) ^ n := inv_le_of_inv_le₀ (pow_pos hbase_pos n) hpow_le

private noncomputable def lacunaryQLogWitness (z : ℂ) : ℂ :=
  ∑' k : ℕ, Complex.ofReal ((2 : ℝ) ^ (-(k : ℝ) * (7 / 16 : ℝ))) * z ^ (2 ^ k)

private lemma lacunaryQLogWitness_differentiableOn_and_deriv :
    DifferentiableOn ℂ lacunaryQLogWitness (ball (0 : ℂ) 1) ∧
      ∀ w ∈ ball (0 : ℂ) 1,
        deriv lacunaryQLogWitness w =
          ∑' k : ℕ, Complex.ofReal ((2 : ℝ) ^ ((k : ℝ) * (9 / 16 : ℝ))) * w ^ (2 ^ k - 1) := by
  let F : ℕ → ℂ → ℂ :=
    fun k z ↦ Complex.ofReal ((2 : ℝ) ^ (-(k : ℝ) * (7 / 16 : ℝ))) * z ^ (2 ^ k)
  have hF_deriv : ∀ (k : ℕ) (w : ℂ),
      deriv (F k) w = Complex.ofReal ((2 : ℝ) ^ ((k : ℝ) * (9 / 16 : ℝ))) * w ^ (2 ^ k - 1) := by
    intro k w
    have hd : HasDerivAt (F k)
        (Complex.ofReal ((2 : ℝ) ^ (-(k : ℝ) * (7 / 16 : ℝ))) * ((2 ^ k : ℕ) : ℂ) *
          w ^ (2 ^ k - 1)) w := by
      simpa [F, mul_assoc] using (hasDerivAt_pow (2 ^ k) w).const_mul _
    rw [hd.deriv, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 2; rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) k,
      ← Real.rpow_add zero_lt_two]; congr 1; ring
  have hball_R : ∀ {R : ℝ}, 0 < R → R < 1 →
      DifferentiableOn ℂ lacunaryQLogWitness (ball (0 : ℂ) R) ∧
        ∀ w ∈ ball (0 : ℂ) R,
          deriv lacunaryQLogWitness w =
            ∑' k : ℕ, Complex.ofReal ((2 : ℝ) ^ ((k : ℝ) * (9 / 16 : ℝ))) * w ^ (2 ^ k - 1) := by
    intro R hR0 hR1
    have hu : Summable (fun k : ℕ ↦ R ^ k) := summable_geometric_of_lt_one hR0.le hR1
    have hF_le : ∀ (k : ℕ) (w : ℂ), w ∈ ball (0 : ℂ) R → ‖F k w‖ ≤ R ^ k := by
      intro k w hw; dsimp [F]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow]
      have h1 : (2 : ℝ) ^ (-(k : ℝ) * (7 / 16 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos one_le_two
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) (by norm_num))
      have h2 : ‖w‖ ^ (2 ^ k) ≤ R ^ k :=
        (pow_le_pow_left₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw).le _).trans
          (pow_le_pow_of_le_one hR0.le hR1.le Nat.lt_two_pow_self.le)
      exact (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul _)
    refine ⟨Complex.differentiableOn_tsum_of_summable_norm hu
      (fun k ↦ ((differentiable_pow (2 ^ k)).const_mul _).differentiableOn) isOpen_ball hF_le,
      fun w hw ↦ ?_⟩
    have hsum := Complex.hasSum_deriv_of_summable_norm hu
      (fun k ↦ ((differentiable_pow (2 ^ k)).const_mul _).differentiableOn) isOpen_ball hF_le hw
    change deriv (fun z ↦ ∑' k, F k z) w = _
    rw [← hsum.tsum_eq]; exact tsum_congr fun k ↦ hF_deriv k w
  have hex_R : ∀ w ∈ ball (0 : ℂ) 1, ∃ R : ℝ, 0 < R ∧ R < 1 ∧ w ∈ ball (0 : ℂ) R := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    exact ⟨(‖w‖ + 1) / 2, by linarith [norm_nonneg w], by linarith,
      by rw [mem_ball_zero_iff]; linarith⟩
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨R, hR0, hR1, hwR⟩ := hex_R w hw
    exact ((hball_R hR0 hR1).1.differentiableAt (isOpen_ball.mem_nhds hwR)).differentiableWithinAt
  · obtain ⟨R, hR0, hR1, hwR⟩ := hex_R w hw
    exact (hball_R hR0 hR1).2 w hwR

private lemma lacunary_term_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    (2 : ℝ) ^ ((k : ℝ) * (9 / 16 : ℝ)) * r ^ (2 ^ k - 1) ≤
      (2 ^ (5 / 8 : ℝ) * (1 - r) ^ (-(5 / 8 : ℝ))) * ((2 : ℝ) ^ (-(1 / 16 : ℝ))) ^ k := by
  have hδ : 0 < 1 - r := sub_pos.mpr hr1
  have h2k_bound : (2 : ℝ) ^ k * r ^ (2 ^ k - 1) ≤ 2 * (1 - r)⁻¹ := by
    cases k with
    | zero =>
        simp only [pow_zero, one_mul, tsub_self]
        rw [← div_eq_mul_inv, le_div_iff₀ hδ]; linarith
    | succ m =>
      have hexp_ge : 2 ^ m ≤ 2 ^ (m + 1) - 1 := by
        have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; rw [pow_succ']; omega
      have hr_exp : r ≤ Real.exp (-(1 - r)) := by
        simpa [sub_eq_add_neg] using Real.add_one_le_exp (r - 1)
      have hxe : ((2 : ℝ) ^ m * (1 - r)) * Real.exp (-((2 : ℝ) ^ m * (1 - r))) ≤ 1 := by
        have h1 : (2 : ℝ) ^ m * (1 - r) ≤ Real.exp ((2 : ℝ) ^ m * (1 - r)) :=
          (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
        exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq
          (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
      calc (2 : ℝ) ^ (m + 1) * r ^ (2 ^ (m + 1) - 1)
          ≤ 2 * ((2 : ℝ) ^ m * r ^ (2 ^ m)) := by
            rw [pow_succ', mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1.le hexp_ge) (by positivity))
              zero_le_two
        _ ≤ 2 * ((2 : ℝ) ^ m * (Real.exp (-(1 - r))) ^ (2 ^ m)) := by gcongr
        _ = 2 * ((2 : ℝ) ^ m * Real.exp (-((2 : ℝ) ^ m * (1 - r)))) := by
            rw [← Real.exp_nat_mul]; congr 3; rw [Nat.cast_pow, Nat.cast_ofNat]; ring
        _ ≤ 2 * (1 - r)⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ hδ]
            linarith [show 2 * ((2 : ℝ) ^ m * Real.exp (-((2 : ℝ) ^ m * (1 - r)))) * (1 - r) =
              2 * (((2 : ℝ) ^ m * (1 - r)) * Real.exp (-((2 : ℝ) ^ m * (1 - r)))) by ring]
  have hsplit : (2 : ℝ) ^ ((k : ℝ) * (9 / 16 : ℝ)) * r ^ (2 ^ k - 1) =
      ((2 : ℝ) ^ (-(1 / 16 : ℝ))) ^ k *
        (((2 : ℝ) ^ k * r ^ (2 ^ k - 1)) ^ (5 / 8 : ℝ) * (r ^ (2 ^ k - 1)) ^ (3 / 8 : ℝ)) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 16 : ℝ))) k, ← Real.rpow_mul zero_le_two,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
      mul_assoc ((2 : ℝ) ^ ((k : ℝ) * (5 / 8 : ℝ))),
      ← Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num),
      show (5 / 8 : ℝ) + (3 / 8 : ℝ) = 1 by norm_num,
      Real.rpow_one, ← mul_assoc, ← Real.rpow_add zero_lt_two]; congr 2; ring
  have hpow58 : ((2 : ℝ) ^ k * r ^ (2 ^ k - 1)) ^ (5 / 8 : ℝ) ≤
      2 ^ (5 / 8 : ℝ) * (1 - r) ^ (-(5 / 8 : ℝ)) :=
    (Real.rpow_le_rpow (by positivity) h2k_bound (by norm_num)).trans_eq
      (by rw [Real.mul_rpow zero_le_two (by positivity), Real.inv_rpow hδ.le, Real.rpow_neg hδ.le])
  have hpow38 : (r ^ (2 ^ k - 1)) ^ (3 / 8 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity) (pow_le_one₀ hr0 hr1.le) (by norm_num)
  rw [hsplit]
  calc ((2 : ℝ) ^ (-(1 / 16 : ℝ))) ^ k *
        (((2 : ℝ) ^ k * r ^ (2 ^ k - 1)) ^ (5 / 8 : ℝ) * (r ^ (2 ^ k - 1)) ^ (3 / 8 : ℝ))
      ≤ ((2 : ℝ) ^ (-(1 / 16 : ℝ))) ^ k *
          ((2 ^ (5 / 8 : ℝ) * (1 - r) ^ (-(5 / 8 : ℝ))) * 1) := by gcongr
    _ = (2 ^ (5 / 8 : ℝ) * (1 - r) ^ (-(5 / 8 : ℝ))) * ((2 : ℝ) ^ (-(1 / 16 : ℝ))) ^ k := by ring

private lemma norm_deriv_lacunaryQLogWitness_le {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖deriv lacunaryQLogWitness w‖ ≤
      (2 ^ (5 / 8 : ℝ) * (1 - (2 : ℝ) ^ (-(1 / 16 : ℝ)))⁻¹) *
        (1 - ‖w‖) ^ (-(5 / 8 : ℝ)) := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  set q : ℝ := (2 : ℝ) ^ (-(1 / 16 : ℝ))
  have hq_pos : 0 < q := by positivity
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hterm : ∀ k : ℕ,
      ‖Complex.ofReal ((2 : ℝ) ^ ((k : ℝ) * (9 / 16 : ℝ))) * w ^ (2 ^ k - 1)‖ ≤
        (2 ^ (5 / 8 : ℝ) * (1 - ‖w‖) ^ (-(5 / 8 : ℝ))) * q ^ k := fun k ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow]
    exact lacunary_term_bound (norm_nonneg w) hw1 k
  rw [lacunaryQLogWitness_differentiableOn_and_deriv.2 w hw]
  have hsumm_rhs :
      Summable (fun k : ℕ ↦ (2 ^ (5 / 8 : ℝ) * (1 - ‖w‖) ^ (-(5 / 8 : ℝ))) * q ^ k) :=
    (summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left _
  calc ‖∑' k : ℕ, Complex.ofReal ((2 : ℝ) ^ ((k : ℝ) * (9 / 16 : ℝ))) * w ^ (2 ^ k - 1)‖
      ≤ ∑' k : ℕ, ‖Complex.ofReal ((2 : ℝ) ^ ((k : ℝ) * (9 / 16 : ℝ))) * w ^ (2 ^ k - 1)‖ :=
        norm_tsum_le_tsum_norm (hsumm_rhs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)
    _ ≤ ∑' k : ℕ, (2 ^ (5 / 8 : ℝ) * (1 - ‖w‖) ^ (-(5 / 8 : ℝ))) * q ^ k :=
        Summable.tsum_le_tsum hterm (hsumm_rhs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)
          hsumm_rhs
    _ = (2 ^ (5 / 8 : ℝ) * (1 - q)⁻¹) * (1 - ‖w‖) ^ (-(5 / 8 : ℝ)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt1]; ring

private lemma lacunaryQLogWitness_in_3_4 : InQLogSpace (3 / 4) lacunaryQLogWitness := by
  refine ⟨lacunaryQLogWitness_differentiableOn_and_deriv.1, ?_⟩
  set C₁ : ℝ := 2 ^ (5 / 8 : ℝ) * (1 - (2 : ℝ) ^ (-(1 / 16 : ℝ)))⁻¹
  have hC₁_pos : 0 < C₁ := by
    have : (2 : ℝ) ^ (-(1 / 16 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    dsimp [C₁]; positivity
  set C₂ : ℝ := C₁ ^ 2 * 2 ^ (3 / 4 : ℝ)
  have hC₂_pos : 0 < C₂ := by positivity
  have hint_56 :
      Integrable (fun w : ℂ ↦ (1 - ‖w‖) ^ (-(5 / 6 : ℝ))) Complex.diskAreaMeasure := by
    have : Fact (-1 < -(5 / 6 : ℝ)) := ⟨by norm_num⟩
    have hconst_int : Integrable (fun _ : ℂ ↦ (1 : ℝ))
        (Complex.weightedDiskAreaMeasure (-(5 / 6 : ℝ))) :=
      integrableOn_univ.mp (integrableOn_const (hs :=
        (Complex.instIsFiniteMeasureWeightedDiskAreaMeasure
          (α := -(5 / 6 : ℝ))).measure_univ_lt_top.ne))
    have hint_sq : Integrable (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ (-(5 / 6 : ℝ)))
        Complex.diskAreaMeasure := by
      simpa only [smul_eq_mul, mul_one] using
        Complex.integrable_weightedDiskAreaMeasure_iff.mp hconst_int
    refine (hint_sq.const_mul ((2 : ℝ) ^ (5 / 6 : ℝ))).mono'
      (((continuous_const.sub continuous_norm).measurable.pow_const _).aestronglyMeasurable) ?_
    filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with w hw
    have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr (mem_ball_zero_iff.mp hw)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h1w.le _)]
    calc (1 - ‖w‖) ^ (-(5 / 6 : ℝ))
        = (2 : ℝ) ^ (5 / 6 : ℝ) * (2 * (1 - ‖w‖)) ^ (-(5 / 6 : ℝ)) := by
          rw [Real.mul_rpow zero_le_two h1w.le, ← mul_assoc, ← Real.rpow_add zero_lt_two]; norm_num
      _ ≤ (2 : ℝ) ^ (5 / 6 : ℝ) * (1 - ‖w‖ ^ 2) ^ (-(5 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
            (lt_of_lt_of_le h1w (by nlinarith [norm_nonneg w])) (by nlinarith [norm_nonneg w])
            (by norm_num)) (by positivity)
  let I_56 : ℝ≥0∞ :=
    ∫⁻ w, ENNReal.ofReal ((1 - ‖w‖) ^ (-(5 / 6 : ℝ))) ∂Complex.diskAreaMeasure
  have hI_56_lt : I_56 < ⊤ := hint_56.lintegral_lt_top
  set M_56 : ℝ := max I_56.toReal 1
  have hM_56_pos : 0 < M_56 := zero_lt_one.trans_le (le_max_right _ 1)
  have hlog_sup : ∃ L : ℝ, ∀ len ∈ Ioc (0 : ℝ) 1,
      len ^ (1 / 20 : ℝ) * (Real.log (Real.exp 1 / len)) ^ 2 ≤ L := by
    have hlim : Tendsto (fun u : ℝ ↦ u ^ (2 : ℕ) * Real.exp (-(1 / 20 : ℝ) * u)) atTop (𝓝 0) := by
      have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 20) tendsto_id)).const_mul
          ((20 : ℝ) ^ 2)
      rw [mul_zero] at h2
      refine h2.congr fun u ↦ ?_
      dsimp only [Function.comp_apply, id_eq]
      rw [show -(1 / 20 : ℝ) * u = -((1 / 20 : ℝ) * u) by ring]; norm_num; ring
    obtain ⟨U, hU⟩ := (hlim.eventually (Iio_mem_nhds zero_lt_one)).exists_forall_of_atTop
    refine ⟨max (Real.exp 1) (Real.exp 2 * Real.exp (2 * U)), fun len hlen ↦ ?_⟩
    set u : ℝ := Real.log (Real.exp 1 / len)
    have hu1 : 1 ≤ u := by
      dsimp [u]; rw [Real.log_div (Real.exp_ne_zero 1) hlen.1.ne', Real.log_exp]
      linarith [Real.log_nonpos hlen.1.le hlen.2]
    have hlen_eq : len = Real.exp (1 - u) := by
      dsimp [u]; rw [Real.exp_sub, Real.exp_log (div_pos (Real.exp_pos 1) hlen.1)]
      field_simp [hlen.1.ne']
    by_cases huU : U ≤ u
    · calc len ^ (1 / 20 : ℝ) * u ^ 2
          = Real.exp (1 / 20 : ℝ) * (u ^ (2 : ℕ) * Real.exp (-(1 / 20 : ℝ) * u)) := by
            rw [hlen_eq, ← Real.exp_mul,
              show (1 - u) * (1 / 20 : ℝ) = (1 / 20 : ℝ) + -(1 / 20 : ℝ) * u by ring,
              Real.exp_add]; ring
        _ ≤ Real.exp (1 / 20 : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (hU u huU).le (Real.exp_pos _).le
        _ ≤ Real.exp 1 := by rw [mul_one]; exact Real.exp_le_exp.mpr (by norm_num)
        _ ≤ _ := le_max_left _ _
    · push Not at huU
      have hlen1 : len ^ (1 / 20 : ℝ) ≤ 1 := Real.rpow_le_one hlen.1.le hlen.2 (by norm_num)
      have hu2 : u ^ 2 ≤ (max U 1) ^ 2 :=
        pow_le_pow_left₀ (zero_le_one.trans hu1) (huU.le.trans (le_max_left U 1)) 2
      have hmax_le : (max U 1) ^ 2 ≤ Real.exp 2 * Real.exp (2 * U) := by
        have h1 : max U 1 ≤ Real.exp (max U 1) :=
          (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
        have h2 : (max U 1) ^ 2 ≤ Real.exp (2 * max U 1) :=
          (pow_le_pow_left₀ (by positivity) h1 2).trans_eq
            (by rw [← Real.exp_nat_mul]; push_cast; ring)
        have h3 : 2 * max U 1 ≤ 2 + 2 * U := by
          cases le_total U 1 with
          | inl h => rw [max_eq_right h]; linarith
          | inr h => rw [max_eq_left h]; linarith
        exact h2.trans ((Real.exp_le_exp.mpr h3).trans_eq (Real.exp_add _ _))
      exact ((mul_le_mul hlen1 hu2 (sq_nonneg u) zero_le_one).trans_eq (one_mul _)).trans
        (hmax_le.trans (le_max_right _ _))
  rcases hlog_sup with ⟨L, hL⟩
  refine ⟨max 0 (C₂ * (2 * Real.pi) ^ (2 / 5 : ℝ) * M_56 ^ (3 / 5 : ℝ) * L), fun a len hlen ↦ ?_⟩
  rw [Complex.logCarlesonRatio_def, withDensity_apply _ Complex.measurableSet_openCarlesonBox]
  have hlen0 : 0 ≤ len := hlen.1.le
  have hbox_area : Complex.diskAreaMeasure (Complex.openCarlesonBox a len) ≤
      ENNReal.ofReal (2 * Real.pi * len ^ 2) :=
    (measure_mono Complex.openCarlesonBox_subset_carlesonSquare).trans
      ((Complex.diskArea_carlesonSquare hlen0 hlen.2).trans_le (ENNReal.ofReal_le_ofReal (by
        have h1 : 1 - (1 - len) ^ 2 ≤ 2 * len := by nlinarith
        have h2 : len * (1 - (1 - len) ^ 2) ≤ 2 * len ^ 2 := by nlinarith
        have h3 : (2 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
        nlinarith [sq_nonneg len])))
  have hpt_box : ∀ w ∈ Complex.openCarlesonBox a len,
      ENNReal.ofReal (‖deriv lacunaryQLogWitness w‖ ^ 2 * (1 - ‖w‖ ^ 2) ^ (3 / 4 : ℝ)) ≤
        ENNReal.ofReal (C₂ * (1 - ‖w‖) ^ (-(1 / 2 : ℝ))) := by
    intro w hw; refine ENNReal.ofReal_le_ofReal ?_
    have hwb : w ∈ ball (0 : ℂ) 1 := Complex.openCarlesonBox_subset_ball hw
    have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr (mem_ball_zero_iff.mp hwb)
    have hd := norm_deriv_lacunaryQLogWitness_le hwb
    have h1w2 : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hrpow_nn : 0 ≤ (1 - ‖w‖ ^ 2) ^ (3 / 4 : ℝ) := Real.rpow_nonneg h1w2 _
    have hrpow_sq : (1 - ‖w‖ ^ 2) ^ (3 / 4 : ℝ) ≤ 2 ^ (3 / 4 : ℝ) * (1 - ‖w‖) ^ (3 / 4 : ℝ) := by
      rw [← Real.mul_rpow zero_le_two h1w.le]
      exact Real.rpow_le_rpow h1w2 (by nlinarith [norm_nonneg w]) (by norm_num)
    have hcombine : ((1 - ‖w‖) ^ (-(5 / 8 : ℝ))) ^ 2 * (1 - ‖w‖) ^ (3 / 4 : ℝ) =
        (1 - ‖w‖) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast ((1 - ‖w‖) ^ (-(5 / 8 : ℝ))) 2, ← Real.rpow_mul h1w.le,
        ← Real.rpow_add h1w]; congr 1; ring
    dsimp [C₂]
    calc ‖deriv lacunaryQLogWitness w‖ ^ 2 * (1 - ‖w‖ ^ 2) ^ (3 / 4 : ℝ)
        ≤ (C₁ * (1 - ‖w‖) ^ (-(5 / 8 : ℝ))) ^ 2 * (2 ^ (3 / 4 : ℝ) * (1 - ‖w‖) ^ (3 / 4 : ℝ)) := by
          gcongr
      _ = C₁ ^ 2 * 2 ^ (3 / 4 : ℝ) *
            (((1 - ‖w‖) ^ (-(5 / 8 : ℝ))) ^ 2 * (1 - ‖w‖) ^ (3 / 4 : ℝ)) := by ring
      _ = C₁ ^ 2 * 2 ^ (3 / 4 : ℝ) * (1 - ‖w‖) ^ (-(1 / 2 : ℝ)) := by rw [hcombine]
  have hholder_enn :
      ∫⁻ w in Complex.openCarlesonBox a len,
        ENNReal.ofReal ((1 - ‖w‖) ^ (-(1 / 2 : ℝ))) ∂Complex.diskAreaMeasure ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (2 / 5 : ℝ) * len ^ (4 / 5 : ℝ) * M_56 ^ (3 / 5 : ℝ)) := by
    let f_e : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal ((1 - ‖w‖) ^ (-(1 / 2 : ℝ)))
    let g_e : ℂ → ℝ≥0∞ := (Complex.openCarlesonBox a len).indicator (fun _ ↦ 1)
    have hf_m : AEMeasurable f_e Complex.diskAreaMeasure :=
      ((continuous_const.sub continuous_norm).measurable.pow_const _).ennreal_ofReal.aemeasurable
    have hg_m : AEMeasurable g_e Complex.diskAreaMeasure :=
      (measurable_const.indicator Complex.measurableSet_openCarlesonBox).aemeasurable
    have hmul := ENNReal.lintegral_mul_le_Lp_mul_Lq Complex.diskAreaMeasure
      (⟨by norm_num, by norm_num, by norm_num⟩ : Real.HolderConjugate (5 / 3 : ℝ) (5 / 2 : ℝ))
      hf_m hg_m
    have hlhs_eq : ∫⁻ w in Complex.openCarlesonBox a len,
        ENNReal.ofReal ((1 - ‖w‖) ^ (-(1 / 2 : ℝ))) ∂Complex.diskAreaMeasure =
        ∫⁻ w, f_e w * g_e w ∂Complex.diskAreaMeasure := by
      rw [← lintegral_indicator Complex.measurableSet_openCarlesonBox]
      refine lintegral_congr fun w ↦ ?_
      dsimp [f_e, g_e]; by_cases hw : w ∈ Complex.openCarlesonBox a len <;> simp [hw]
    have h1_bound : (∫⁻ w, f_e w ^ (5 / 3 : ℝ) ∂Complex.diskAreaMeasure) ^ (1 / (5 / 3 : ℝ)) ≤
        ENNReal.ofReal (M_56 ^ (3 / 5 : ℝ)) := by
      have hcongr : (fun w : ℂ ↦ f_e w ^ (5 / 3 : ℝ)) =ᵐ[Complex.diskAreaMeasure]
          (fun w : ℂ ↦ ENNReal.ofReal ((1 - ‖w‖) ^ (-(5 / 6 : ℝ)))) := by
        filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with w hw
        have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr (mem_ball_zero_iff.mp hw)
        dsimp [f_e]
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h1w.le _) (by norm_num),
          ← Real.rpow_mul h1w.le]; congr 2; norm_num
      rw [lintegral_congr_ae hcongr, show (1 : ℝ) / (5 / 3 : ℝ) = 3 / 5 by norm_num]
      calc I_56 ^ (3 / 5 : ℝ)
          ≤ (ENNReal.ofReal M_56) ^ (3 / 5 : ℝ) := by
            refine ENNReal.rpow_le_rpow ?_ (by norm_num)
            rw [← ENNReal.ofReal_toReal hI_56_lt.ne]
            exact ENNReal.ofReal_le_ofReal (le_max_left _ 1)
        _ = ENNReal.ofReal (M_56 ^ (3 / 5 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg hM_56_pos.le (by norm_num)
    have h2_bound : (∫⁻ w, g_e w ^ (5 / 2 : ℝ) ∂Complex.diskAreaMeasure) ^ (1 / (5 / 2 : ℝ)) ≤
        ENNReal.ofReal ((2 * Real.pi) ^ (2 / 5 : ℝ) * len ^ (4 / 5 : ℝ)) := by
      have hcongr : (fun w : ℂ ↦ g_e w ^ (5 / 2 : ℝ)) =
          (Complex.openCarlesonBox a len).indicator (fun _ ↦ 1) := by
        ext w; dsimp [g_e]; by_cases hw : w ∈ Complex.openCarlesonBox a len <;> simp [hw]
      rw [hcongr, lintegral_indicator Complex.measurableSet_openCarlesonBox, setLIntegral_const,
        one_mul, show (1 : ℝ) / (5 / 2 : ℝ) = 2 / 5 by norm_num]
      calc (Complex.diskAreaMeasure (Complex.openCarlesonBox a len)) ^ (2 / 5 : ℝ)
          ≤ (ENNReal.ofReal (2 * Real.pi * len ^ 2)) ^ (2 / 5 : ℝ) :=
            ENNReal.rpow_le_rpow hbox_area (by norm_num)
        _ = ENNReal.ofReal ((2 * Real.pi * len ^ 2) ^ (2 / 5 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
        _ = ENNReal.ofReal ((2 * Real.pi) ^ (2 / 5 : ℝ) * len ^ (4 / 5 : ℝ)) := by
            congr 1; rw [Real.mul_rpow (by positivity) (sq_nonneg len),
              ← Real.rpow_natCast len 2, ← Real.rpow_mul hlen0]; norm_num
    rw [hlhs_eq]
    calc ∫⁻ w, f_e w * g_e w ∂Complex.diskAreaMeasure
        ≤ (∫⁻ w, f_e w ^ (5 / 3 : ℝ) ∂Complex.diskAreaMeasure) ^ (1 / (5 / 3 : ℝ)) *
            (∫⁻ w, g_e w ^ (5 / 2 : ℝ) ∂Complex.diskAreaMeasure) ^ (1 / (5 / 2 : ℝ)) := hmul
      _ ≤ ENNReal.ofReal (M_56 ^ (3 / 5 : ℝ)) *
            ENNReal.ofReal ((2 * Real.pi) ^ (2 / 5 : ℝ) * len ^ (4 / 5 : ℝ)) := by gcongr
      _ = ENNReal.ofReal
            ((2 * Real.pi) ^ (2 / 5 : ℝ) * len ^ (4 / 5 : ℝ) * M_56 ^ (3 / 5 : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hlint_box :
      ∫⁻ w in Complex.openCarlesonBox a len,
        ENNReal.ofReal (‖deriv lacunaryQLogWitness w‖ ^ 2 * (1 - ‖w‖ ^ 2) ^ (3 / 4 : ℝ))
        ∂Complex.diskAreaMeasure ≤
      ENNReal.ofReal
        (C₂ * ((2 * Real.pi) ^ (2 / 5 : ℝ) * len ^ (4 / 5 : ℝ) * M_56 ^ (3 / 5 : ℝ))) := by
    calc _ ≤ ∫⁻ w in Complex.openCarlesonBox a len,
            ENNReal.ofReal (C₂ * (1 - ‖w‖) ^ (-(1 / 2 : ℝ))) ∂Complex.diskAreaMeasure :=
          setLIntegral_mono' Complex.measurableSet_openCarlesonBox hpt_box
      _ = ENNReal.ofReal C₂ *
            ∫⁻ w in Complex.openCarlesonBox a len,
              ENNReal.ofReal ((1 - ‖w‖) ^ (-(1 / 2 : ℝ))) ∂Complex.diskAreaMeasure := by
          simp_rw [ENNReal.ofReal_mul hC₂_pos.le]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C₂ *
            ENNReal.ofReal
              ((2 * Real.pi) ^ (2 / 5 : ℝ) * len ^ (4 / 5 : ℝ) * M_56 ^ (3 / 5 : ℝ)) := by
          gcongr
      _ = ENNReal.ofReal
            (C₂ * ((2 * Real.pi) ^ (2 / 5 : ℝ) * len ^ (4 / 5 : ℝ) * M_56 ^ (3 / 5 : ℝ))) :=
          (ENNReal.ofReal_mul hC₂_pos.le).symm
  calc _ ≤ ENNReal.ofReal
          (C₂ * ((2 * Real.pi) ^ (2 / 5 : ℝ) * len ^ (4 / 5 : ℝ) * M_56 ^ (3 / 5 : ℝ))) *
        ENNReal.ofReal ((Real.log (Real.exp 1 / len)) ^ (2 : ℝ) / len ^ (3 / 4 : ℝ)) := by gcongr
    _ = ENNReal.ofReal
          (C₂ * ((2 * Real.pi) ^ (2 / 5 : ℝ) * len ^ (4 / 5 : ℝ) * M_56 ^ (3 / 5 : ℝ)) *
            ((Real.log (Real.exp 1 / len)) ^ 2 / len ^ (3 / 4 : ℝ))) := by
        rw [Real.rpow_two, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (max 0 (C₂ * (2 * Real.pi) ^ (2 / 5 : ℝ) * M_56 ^ (3 / 5 : ℝ) * L)) := by
        refine ENNReal.ofReal_le_ofReal ((le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left
          (hL len hlen) (by positivity)).trans (le_max_right _ _)))
        have hlen_split : len ^ (4 / 5 : ℝ) / len ^ (3 / 4 : ℝ) = len ^ (1 / 20 : ℝ) := by
          rw [← Real.rpow_sub hlen.1]; norm_num
        calc C₂ * ((2 * Real.pi) ^ (2 / 5 : ℝ) * len ^ (4 / 5 : ℝ) * M_56 ^ (3 / 5 : ℝ)) *
              ((Real.log (Real.exp 1 / len)) ^ 2 / len ^ (3 / 4 : ℝ))
            = C₂ * (2 * Real.pi) ^ (2 / 5 : ℝ) * M_56 ^ (3 / 5 : ℝ) *
                ((len ^ (4 / 5 : ℝ) / len ^ (3 / 4 : ℝ)) * (Real.log (Real.exp 1 / len)) ^ 2) := by
              ring
          _ = C₂ * (2 * Real.pi) ^ (2 / 5 : ℝ) * M_56 ^ (3 / 5 : ℝ) *
                (len ^ (1 / 20 : ℝ) * (Real.log (Real.exp 1 / len)) ^ 2) := by rw [hlen_split]

private lemma circleAverage_norm_deriv_lacunaryQLogWitness_ge {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (k₀ : ℕ) :
    (2 : ℝ) ^ ((k₀ : ℝ) * (9 / 8 : ℝ)) * r ^ (2 * (2 ^ k₀ - 1)) ≤
      Real.circleAverage (fun w : ℂ ↦ ‖deriv lacunaryQLogWitness w‖ ^ 2) 0 r := by
  let g : ℝ → ℂ := fun θ ↦ deriv lacunaryQLogWitness (circleMap 0 r θ)
  let m₀ : ℕ := 2 ^ k₀ - 1
  let e : ℝ → ℂ := fun θ ↦ Complex.exp (-((m₀ : ℂ) * Complex.I * (θ : ℂ)))
  have hnorm_circle : ∀ θ : ℝ, circleMap 0 r θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]; exact hr1
  have hcoeff_eq : (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * e θ =
      Complex.ofReal ((2 : ℝ) ^ ((k₀ : ℝ) * (9 / 16 : ℝ))) * (r : ℂ) ^ m₀ := by
    let term : ℕ → ℝ → ℂ := fun k θ ↦
      (Complex.ofReal ((2 : ℝ) ^ ((k : ℝ) * (9 / 16 : ℝ))) * (circleMap 0 r θ) ^ (2 ^ k - 1)) * e θ
    have hterm_bound : ∀ k : ℕ, ∀ θ : ℝ,
        ‖term k θ‖ ≤ (2 ^ (5 / 8 : ℝ) * (1 - r) ^ (-(5 / 8 : ℝ))) *
          ((2 : ℝ) ^ (-(1 / 16 : ℝ))) ^ k := fun k θ ↦ by
      dsimp [term, e]
      rw [norm_mul, show -((m₀ : ℂ) * Complex.I * (θ : ℂ)) =
        ((-(m₀ : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), norm_pow, norm_circleMap_zero, abs_of_pos hr0]
      exact lacunary_term_bound hr0.le hr1 k
    have hq_nn : 0 ≤ (2 : ℝ) ^ (-(1 / 16 : ℝ)) := by positivity
    have hq16_lt1 : (2 : ℝ) ^ (-(1 / 16 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    have hsumm_u : Summable (fun k : ℕ ↦ (2 ^ (5 / 8 : ℝ) * (1 - r) ^ (-(5 / 8 : ℝ))) *
        ((2 : ℝ) ^ (-(1 / 16 : ℝ))) ^ k) :=
      (summable_geometric_of_lt_one hq_nn hq16_lt1).mul_left _
    have hg_eq : (fun θ : ℝ ↦ g θ * e θ) = fun θ : ℝ ↦ ∑' k : ℕ, term k θ := by
      ext θ; dsimp [g, term]
      rw [lacunaryQLogWitness_differentiableOn_and_deriv.2 _ (hnorm_circle θ), ← tsum_mul_right]
    rw [hg_eq, ← (intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ ↦ (2 ^ (5 / 8 : ℝ) * (1 - r) ^ (-(5 / 8 : ℝ))) * ((2 : ℝ) ^ (-(1 / 16 : ℝ))) ^ k)
      (fun k ↦ (by dsimp [term, e]; fun_prop : Continuous (term k)).aestronglyMeasurable)
      (fun k ↦ Eventually.of_forall fun θ _ ↦ hterm_bound k θ)
      (Eventually.of_forall fun _ _ ↦ hsumm_u) intervalIntegrable_const
      (Eventually.of_forall fun θ _ ↦
        (Summable.of_norm_bounded hsumm_u fun k ↦ hterm_bound k θ).hasSum)).tsum_eq]
    have hterm_int : ∀ k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), term k θ =
        if k = k₀ then (2 * Real.pi : ℂ) *
          (Complex.ofReal ((2 : ℝ) ^ ((k₀ : ℝ) * (9 / 16 : ℝ))) * (r : ℂ) ^ m₀)
        else 0 := by
      intro k
      have hcongr : ∀ θ : ℝ, term k θ =
          (Complex.ofReal ((2 : ℝ) ^ ((k : ℝ) * (9 / 16 : ℝ))) * (r : ℂ) ^ (2 ^ k - 1)) *
            Complex.exp (((((2 ^ k - 1 : ℕ) : ℤ) - (m₀ : ℤ)) : ℂ) * Complex.I * (θ : ℂ)) := by
        intro θ; dsimp [term, e]
        have hexp_add :
            Complex.exp ((2 ^ k - 1 : ℕ) * ((θ : ℂ) * Complex.I)) *
              Complex.exp (-((m₀ : ℂ) * Complex.I * (θ : ℂ))) =
            Complex.exp (((((2 ^ k - 1 : ℕ) : ℤ) - (m₀ : ℤ)) : ℂ) * Complex.I * (θ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [circleMap_zero, mul_pow, ← Complex.exp_nat_mul]
        calc Complex.ofReal ((2 : ℝ) ^ ((k : ℝ) * (9 / 16 : ℝ))) *
              ((r : ℂ) ^ (2 ^ k - 1) * Complex.exp ((2 ^ k - 1 : ℕ) * ((θ : ℂ) * Complex.I))) *
              Complex.exp (-((m₀ : ℂ) * Complex.I * (θ : ℂ)))
            = (Complex.ofReal ((2 : ℝ) ^ ((k : ℝ) * (9 / 16 : ℝ))) * (r : ℂ) ^ (2 ^ k - 1)) *
                (Complex.exp ((2 ^ k - 1 : ℕ) * ((θ : ℂ) * Complex.I)) *
                  Complex.exp (-((m₀ : ℂ) * Complex.I * (θ : ℂ)))) := by ring
          _ = (Complex.ofReal ((2 : ℝ) ^ ((k : ℝ) * (9 / 16 : ℝ))) * (r : ℂ) ^ (2 ^ k - 1)) *
                Complex.exp
                  (((((2 ^ k - 1 : ℕ) : ℤ) - (m₀ : ℤ)) : ℂ) * Complex.I * (θ : ℂ)) := by
              rw [hexp_add]
      simp_rw [hcongr, intervalIntegral.integral_const_mul]
      split_ifs with hk
      · subst hk
        simp only [m₀, sub_self, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
          sub_zero, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
        ring
      · have hne_int : (((2 ^ k - 1 : ℕ) : ℤ) - (m₀ : ℤ)) ≠ 0 := by
          dsimp [m₀]
          have : (2 : ℕ) ^ k ≠ 2 ^ k₀ := fun h ↦ hk (Nat.pow_right_injective le_rfl h)
          have : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_two_pow
          have : 1 ≤ (2 : ℕ) ^ k₀ := Nat.one_le_two_pow; omega
        let c : ℂ := (((2 ^ k - 1 : ℕ) : ℤ) - (m₀ : ℤ) : ℂ) * Complex.I
        have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast hne_int) Complex.I_ne_zero
        have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
            HasDerivAt (fun u : ℝ ↦ Complex.exp (c * (u : ℂ)) / c)
              (Complex.exp (c * (θ : ℂ))) θ := fun θ _ ↦ by
          have h1 : HasDerivAt (fun u : ℝ ↦ c * (u : ℂ)) c θ := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
          simpa [mul_div_cancel_right₀ _ hc] using (h1.cexp).div_const c
        have hcont : ContinuousOn (fun u : ℝ ↦ Complex.exp (c * (u : ℂ)))
            (uIcc 0 (2 * Real.pi)) :=
          (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).continuousOn
        have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (c * (θ : ℂ)) = 0 := by
          have hexp_2pi : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
            have harg : c * ((2 * Real.pi : ℝ) : ℂ) =
                ((((2 ^ k - 1 : ℕ) : ℤ) - (m₀ : ℤ)) : ℂ) * (2 * Real.pi * Complex.I) := by
              dsimp [c]; push_cast; ring
            rw [harg, ← Int.cast_sub]
            exact Complex.exp_int_mul_two_pi_mul_I (((2 ^ k - 1 : ℕ) : ℤ) - (m₀ : ℤ))
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
            Complex.ofReal_zero, mul_zero, Complex.exp_zero, hexp_2pi, sub_self]
        change _ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (c * (θ : ℂ)) = 0
        rw [hint0, mul_zero]
    simp_rw [hterm_int]
    rw [tsum_ite_eq k₀, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    have h2pi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [h2pi]
  have hnorm_ge : (2 : ℝ) ^ ((k₀ : ℝ) * (9 / 16 : ℝ)) * r ^ m₀ ≤
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g θ‖ := by
    have hnorm_lhs : ‖(2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * e θ‖ =
        (2 : ℝ) ^ ((k₀ : ℝ) * (9 / 16 : ℝ)) * r ^ m₀ := by
      rw [hcoeff_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    rw [← hnorm_lhs, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * e θ‖
        ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g θ * e θ‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by positivity)
      _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g θ‖ := by
          refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          dsimp [e]; rw [norm_mul, show -((m₀ : ℂ) * Complex.I * (θ : ℂ)) =
            ((-(m₀ : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
  set M : ℝ := (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g θ‖
  have hg_cont : Continuous g :=
    (lacunaryQLogWitness_differentiableOn_and_deriv.1.deriv
      isOpen_ball).continuousOn.comp_continuous (continuous_circleMap 0 r) hnorm_circle
  have hcs : M ^ 2 ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g θ‖ ^ 2 := by
    have hnonneg : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (‖g θ‖ - M) ^ 2 :=
      intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ sq_nonneg _
    have h1 : IntervalIntegrable (fun θ ↦ ‖g θ‖ ^ 2) volume 0 (2 * Real.pi) :=
      (hg_cont.norm.pow 2).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun θ ↦ 2 * M * ‖g θ‖) volume 0 (2 * Real.pi) :=
      (hg_cont.norm.const_mul (2 * M)).intervalIntegrable _ _
    have hexpand : ∫ θ in (0 : ℝ)..(2 * Real.pi), (‖g θ‖ - M) ^ 2 =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g θ‖ ^ 2) -
          2 * M * (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g θ‖) + (2 * Real.pi) * M ^ 2 := by
      have hsub : ∀ θ : ℝ, (‖g θ‖ - M) ^ 2 = ‖g θ‖ ^ 2 - 2 * M * ‖g θ‖ + M ^ 2 := fun _ ↦ by ring
      simp_rw [hsub]
      rw [intervalIntegral.integral_add (h1.sub h2) intervalIntegrable_const,
        intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const]; simp [smul_eq_mul, mul_comm]
    rw [hexpand, show ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g θ‖ = (2 * Real.pi) * M by
      dsimp [M]; field_simp [Real.pi_ne_zero]] at hnonneg
    rw [le_inv_mul_iff₀ (by positivity)]; nlinarith
  rw [Real.circleAverage_def, smul_eq_mul]
  have hpow_eq : ((2 : ℝ) ^ ((k₀ : ℝ) * (9 / 16 : ℝ)) * r ^ m₀) ^ 2 =
      (2 : ℝ) ^ ((k₀ : ℝ) * (9 / 8 : ℝ)) * r ^ (2 * (2 ^ k₀ - 1)) := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((k₀ : ℝ) * (9 / 16 : ℝ))) 2,
      ← Real.rpow_mul zero_le_two, ← pow_mul, mul_comm m₀ 2]; congr 2; ring
  calc (2 : ℝ) ^ ((k₀ : ℝ) * (9 / 8 : ℝ)) * r ^ (2 * (2 ^ k₀ - 1))
      = ((2 : ℝ) ^ ((k₀ : ℝ) * (9 / 16 : ℝ)) * r ^ m₀) ^ 2 := hpow_eq.symm
    _ ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) hnorm_ge 2
    _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g θ‖ ^ 2 := hcs

private lemma lacunaryQLogWitness_not_in_1_8 : ¬ InQLogSpace (1 / 8) lacunaryQLogWitness := by
  rintro ⟨_, C, hC⟩
  have hbox1 := hC 0 1 ⟨zero_lt_one, le_rfl⟩
  rw [Complex.logCarlesonRatio_def, Complex.openCarlesonBox_len_one, Real.one_rpow,
    show (Real.log (Real.exp 1 / 1)) ^ (2 : ℝ) = 1 by simp, div_one, ENNReal.ofReal_one, mul_one,
    withDensity_apply _ (isOpen_ball.measurableSet.diff (measurableSet_singleton (0 : ℂ)))] at hbox1
  have hzero_null : Complex.diskAreaMeasure ({0} : Set ℂ) = 0 := by
    rw [Complex.diskAreaMeasure_def, ← Complex.diskArea_def]
    exact measure_mono_null (singleton_subset_iff.mpr
      (show (0 : ℂ) ∈ {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ 1 - ‖z‖ = 1} from
        ⟨mem_ball_self zero_lt_one, by simp⟩))
      (Complex.diskArea_one_sub_norm_eq_zero 1)
  rw [setLIntegral_congr
    (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right hzero_null))] at hbox1
  let c₀ : ℝ := Real.exp (-4) * (1 / 2 : ℝ) ^ (9 / 8 : ℝ)
  have hc₀_pos : 0 < c₀ := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 0 / c₀)
  have hN_pos : 1 ≤ N := by
    by_contra h0; push Not at h0; have : N = 0 := by omega
    subst this; simp at hN; linarith [show 0 ≤ max C 0 / c₀ by positivity]
  have h_annulus : ∀ k : ℕ, 1 ≤ k →
      ENNReal.ofReal c₀ ≤
        ∫⁻ w in {w : ℂ | 1 - (1 / 2 : ℝ) ^ k < ‖w‖ ∧ ‖w‖ < 1 - (1 / 2 : ℝ) ^ (k + 1)},
          ENNReal.ofReal (‖deriv lacunaryQLogWitness w‖ ^ 2 * (1 - ‖w‖ ^ 2) ^ (1 / 8 : ℝ))
          ∂Complex.diskAreaMeasure := by
    intro k hk
    set r₁ : ℝ := 1 - (1 / 2 : ℝ) ^ k
    set r₂ : ℝ := 1 - (1 / 2 : ℝ) ^ (k + 1)
    have hr1_pos : 0 < r₁ := by
      dsimp [r₁]
      have : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    have hr12 : r₁ < r₂ := by
      dsimp [r₁, r₂]; have : (1 / 2 : ℝ) ^ (k + 1) < (1 / 2 : ℝ) ^ k :=
        pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self k)
      linarith
    have hr2_lt1 : r₂ < 1 := by
      dsimp [r₂]
      have : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
      linarith
    let A_k : Set ℂ := {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂}
    have hA_meas : MeasurableSet A_k :=
      (measurableSet_lt measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const)
    have hint_A : IntegrableOn
        (fun w : ℂ ↦ ‖deriv lacunaryQLogWitness w‖ ^ 2 * (1 - ‖w‖ ^ 2) ^ (1 / 8 : ℝ))
        A_k Complex.diskAreaMeasure := by
      have hcont : ContinuousOn
          (fun w : ℂ ↦ ‖deriv lacunaryQLogWitness w‖ ^ 2 * (1 - ‖w‖ ^ 2) ^ (1 / 8 : ℝ))
          (closedBall (0 : ℂ) r₂) :=
        (((lacunaryQLogWitness_differentiableOn_and_deriv.1.deriv isOpen_ball).continuousOn.mono
          (closedBall_subset_ball hr2_lt1)).norm.pow 2).mul
          ((continuous_const.sub (continuous_norm.pow 2)).continuousOn.rpow_const fun w hw ↦
            Or.inl (by
              dsimp; have := mem_closedBall_zero_iff.mp hw; nlinarith [norm_nonneg w, hr2_lt1]))
      exact (hcont.integrableOn_compact (isCompact_closedBall 0 r₂)).mono_set
        fun w hw ↦ mem_closedBall_zero_iff.mpr hw.2.le
    rw [← ofReal_integral_eq_lintegral_ofReal hint_A
      (ae_restrict_of_forall_mem hA_meas fun w hw ↦ by
        have : ‖w‖ < 1 := hw.2.trans hr2_lt1
        have : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
        positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    let f_ind : ℂ → ℝ := A_k.indicator
      (fun w : ℂ ↦ ‖deriv lacunaryQLogWitness w‖ ^ 2 * (1 - ‖w‖ ^ 2) ^ (1 / 8 : ℝ))
    have hf_int : Integrable f_ind Complex.diskAreaMeasure := hint_A.integrable_indicator hA_meas
    rw [← integral_indicator hA_meas,
      Complex.integral_diskAreaMeasure_eq_integral_circleAverage_real hf_int]
    have h_rad_ge : ∀ r ∈ Ioo r₁ r₂, c₀ * 2 ^ (k + 1) ≤ 2 * r * Real.circleAverage f_ind 0 r := by
      intro r hr
      have hr0 : 0 < r := hr1_pos.trans hr.1
      have hr1 : r < 1 := hr.2.trans hr2_lt1
      have havg_eq : Real.circleAverage f_ind 0 r =
          (1 - r ^ 2) ^ (1 / 8 : ℝ) *
            Real.circleAverage (fun w : ℂ ↦ ‖deriv lacunaryQLogWitness w‖ ^ 2) 0 r := by
        rw [← smul_eq_mul, ← Real.circleAverage_smul]
        refine Real.circleAverage_congr_sphere fun w hw ↦ ?_
        have hwn : ‖w‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr0] using hw
        dsimp [f_ind]
        rw [indicator_of_mem (show w ∈ A_k from ⟨by rw [hwn]; exact hr.1, by rw [hwn]; exact hr.2⟩),
          hwn]
        ring
      have h2k_ge2 : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hk
      have hpow_r : Real.exp (-4) ≤ r ^ (2 * (2 ^ k - 1)) := by
        have h1 : (1 - 1 / ((2 ^ k : ℕ) : ℝ)) ^ (2 ^ k) ≤ r ^ (2 ^ k) := by
          refine pow_le_pow_left₀ ?_ ?_ (2 ^ k)
          · rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ 2 ^ k)
          · dsimp [r₁] at hr; rw [one_div_pow] at hr; push_cast; linarith [hr.1]
        have h3 : Real.exp (-2) ≤ r ^ (2 ^ k - 1) :=
          (one_sub_inv_pow_ge_exp_neg_two h2k_ge2).trans
            (h1.trans (pow_le_pow_of_le_one hr0.le hr1.le (Nat.sub_le (2 ^ k) 1)))
        calc Real.exp (-4) = (Real.exp (-2)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ (r ^ (2 ^ k - 1)) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le h3 2
          _ = r ^ (2 * (2 ^ k - 1)) := by rw [← pow_mul, mul_comm]
      have h1r_rpow : (1 / 2 : ℝ) ^ (1 / 8 : ℝ) * ((1 / 2 : ℝ) ^ (1 / 8 : ℝ)) ^ k ≤
          (1 - r ^ 2) ^ (1 / 8 : ℝ) := by
        have heq : ((1 / 2 : ℝ) ^ (k + 1)) ^ (1 / 8 : ℝ) =
            (1 / 2 : ℝ) ^ (1 / 8 : ℝ) * ((1 / 2 : ℝ) ^ (1 / 8 : ℝ)) ^ k := by
          rw [pow_succ', Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / 8 : ℝ)) k,
            ← Real.rpow_natCast (1 / 2 : ℝ) k, ← Real.rpow_mul (by positivity),
            ← Real.rpow_mul (by positivity), mul_comm (k : ℝ) (1 / 8 : ℝ)]
        rw [← heq]; refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
        have : 1 - r ≤ 1 - r ^ 2 := by nlinarith
        dsimp [r₂] at hr; linarith [hr.2]
      have hr_ge_half : 1 / 2 ≤ r := by
        have : r₁ ≤ r := hr.1.le; dsimp [r₁] at this
        have : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith
      rw [havg_eq, show c₀ * 2 ^ (k + 1) = (Real.exp (-4) * (1 / 2 : ℝ) ^ (1 / 8 : ℝ)) * 2 ^ k by
        dsimp [c₀]; rw [pow_succ', show (9 / 8 : ℝ) = 1 / 8 + 1 by norm_num,
          Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_one]; ring]
      have hca := circleAverage_norm_deriv_lacunaryQLogWitness_ge hr0 hr1 k
      have h2k_le : (2 : ℝ) ^ k ≤
          (2 : ℝ) ^ ((k : ℝ) * (9 / 8 : ℝ)) * ((1 / 2 : ℝ) ^ (1 / 8 : ℝ)) ^ k := by
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / 8 : ℝ)) k,
          ← Real.rpow_mul (by positivity), one_div, Real.inv_rpow zero_le_two,
          ← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two
          (by linarith [Nat.cast_nonneg (α := ℝ) k])
      calc (Real.exp (-4) * (1 / 2 : ℝ) ^ (1 / 8 : ℝ)) * 2 ^ k
          = 1 * (((1 / 2 : ℝ) ^ (1 / 8 : ℝ)) * (2 ^ k * Real.exp (-4))) := by ring
        _ ≤ (2 * r) * (((1 / 2 : ℝ) ^ (1 / 8 : ℝ)) *
              ((2 : ℝ) ^ ((k : ℝ) * (9 / 8 : ℝ)) * ((1 / 2 : ℝ) ^ (1 / 8 : ℝ)) ^ k *
                r ^ (2 * (2 ^ k - 1)))) := by
            have : 1 ≤ 2 * r := by linarith
            gcongr
        _ = 2 * r * (((1 / 2 : ℝ) ^ (1 / 8 : ℝ) * ((1 / 2 : ℝ) ^ (1 / 8 : ℝ)) ^ k) *
              ((2 : ℝ) ^ ((k : ℝ) * (9 / 8 : ℝ)) * r ^ (2 * (2 ^ k - 1)))) := by ring
        _ ≤ 2 * r * ((1 - r ^ 2) ^ (1 / 8 : ℝ) *
              Real.circleAverage (fun w : ℂ ↦ ‖deriv lacunaryQLogWitness w‖ ^ 2) 0 r) := by
            have : 0 ≤ 1 - r ^ 2 := by nlinarith
            gcongr
    have hsub_ioo : Ioo r₁ r₂ ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo hr1_pos.le hr2_lt1.le
    have hint_r_ioo := Complex.integrableOn_radial_circleAverage hf_int
    calc c₀
        = (2 ^ (k + 1)) * (c₀ * (1 / 2 : ℝ) ^ (k + 1)) := by
          rw [one_div, inv_pow, mul_comm c₀]; field_simp [pow_ne_zero (k + 1) two_ne_zero]
      _ = ∫ _r in Ioo r₁ r₂, c₀ * 2 ^ (k + 1) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo, smul_eq_mul,
            ENNReal.toReal_ofReal (sub_pos.mpr hr12).le,
            show r₂ - r₁ = (1 / 2 : ℝ) ^ (k + 1) by dsimp [r₁, r₂]; rw [pow_succ']; ring]; ring
      _ ≤ ∫ r in Ioo r₁ r₂, 2 * r * Real.circleAverage f_ind 0 r :=
          setIntegral_mono_on
            (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
            (hint_r_ioo.mono_set hsub_ioo) measurableSet_Ioo h_rad_ge
      _ ≤ ∫ r in Ioo (0 : ℝ) 1, 2 * r * Real.circleAverage f_ind 0 r :=
          setIntegral_mono_set hint_r_ioo
            (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
              mul_nonneg (by linarith [hr.1])
                (Real.circleAverage_nonneg_of_nonneg fun w _ ↦
                  indicator_nonneg (fun u hu ↦ by
                    have : ‖u‖ < 1 := hu.2.trans hr2_lt1
                    have : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
                    positivity) w))
            (Eventually.of_forall hsub_ioo)
  let A : ℕ → Set ℂ := fun k ↦
    {w : ℂ | 1 - (1 / 2 : ℝ) ^ (k + 1) < ‖w‖ ∧ ‖w‖ < 1 - (1 / 2 : ℝ) ^ (k + 2)}
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    have hdisj_lt : ∀ {a b : ℕ}, a < b → Disjoint (A a) (A b) := fun {a b} hab ↦
      Set.disjoint_left.mpr fun w hwa hwb ↦ by
        have hpow : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ (a + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
        have hpow2 : (1 / 2 : ℝ) ^ (b + 1) ≤ (1 / 2 : ℝ) ^ (a + 2) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hab 1)
        linarith [hwa.2, hwb.1]
    intro m n hmn
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact hdisj_lt hlt
    · exact (hmn rfl).elim
    · exact (hdisj_lt hgt).symm
  have h_sum_lt : ENNReal.ofReal (N * c₀) ≤ ENNReal.ofReal C := by
    calc ENNReal.ofReal (N * c₀)
        = ∑ _k ∈ Finset.range N, ENNReal.ofReal c₀ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
      _ ≤ ∑ k ∈ Finset.range N, ∫⁻ w in A k,
            ENNReal.ofReal (‖deriv lacunaryQLogWitness w‖ ^ 2 * (1 - ‖w‖ ^ 2) ^ (1 / 8 : ℝ))
            ∂Complex.diskAreaMeasure :=
          Finset.sum_le_sum fun k _ ↦ h_annulus (k + 1) (by omega)
      _ = ∫⁻ w in ⋃ k ∈ Finset.range N, A k,
            ENNReal.ofReal (‖deriv lacunaryQLogWitness w‖ ^ 2 * (1 - ‖w‖ ^ 2) ^ (1 / 8 : ℝ))
            ∂Complex.diskAreaMeasure :=
          (lintegral_biUnion_finset (hA_disj.set_pairwise _) (fun k _ ↦
            (measurableSet_lt measurable_const measurable_norm).inter
              (measurableSet_lt measurable_norm measurable_const)) _).symm
      _ ≤ ∫⁻ w in ball (0 : ℂ) 1,
            ENNReal.ofReal (‖deriv lacunaryQLogWitness w‖ ^ 2 * (1 - ‖w‖ ^ 2) ^ (1 / 8 : ℝ))
            ∂Complex.diskAreaMeasure :=
          lintegral_mono_set (iUnion₂_subset fun k _ w hw ↦ by
            rw [mem_ball_zero_iff]
            have : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) := by positivity
            linarith [hw.2])
      _ ≤ ENNReal.ofReal C := hbox1
  have h_real_le : (N : ℝ) * c₀ ≤ C := by
    by_cases hC0 : 0 ≤ C
    · exact (ENNReal.ofReal_le_ofReal_iff hC0).mp h_sum_lt
    · push Not at hC0; rw [ENNReal.ofReal_of_nonpos hC0.le] at h_sum_lt
      have : (N : ℝ) * c₀ ≤ 0 := ENNReal.ofReal_eq_zero.mp (le_antisymm h_sum_lt bot_le)
      have : 0 < (N : ℝ) * c₀ := by positivity
      linarith
  have hN_gt : max C 0 < (N : ℝ) * c₀ := (div_lt_iff₀ hc₀_pos).mp hN
  linarith [le_max_left C 0]

/-- There exists a holomorphic function $f \in H(\mathbb{D})$ belonging to
$\mathcal{Q}_{\log}^{3/4} \setminus \mathcal{Q}_{\log}^{1/8}$ (explicitly, the lacunary series
$f(z) = \sum_{k=0}^\infty 2^{-7k/16} z^{2^k}$), showing that the hypotheses of
`remark_3_unbounded_kernel` are jointly satisfied for $s = 3/4$, $t = 1/8$, $r = 5/8$. -/
theorem exists_mem_qLogSpace_diff :
    ∃ f : ℂ → ℂ, InQLogSpace (3 / 4) f ∧ ¬ InQLogSpace (1 / 8) f :=
  ⟨lacunaryQLogWitness, lacunaryQLogWitness_in_3_4, lacunaryQLogWitness_not_in_1_8⟩

end Remark3

end Papers.arxiv_2305_02717
