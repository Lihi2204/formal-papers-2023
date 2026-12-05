module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ala' Alalabi, Kirsten Morris, "Boundary
   Control and Observer Design Via Backstepping for a Coupled Parabolic-Elliptic System",
   arXiv:2309.00093, https://arxiv.org/abs/2309.00093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00093.WellPosedness.BoundaryControl
public import Papers.arxiv_2309_00093.WellPosedness.Operators
public import Papers.arxiv_2309_00093.WellPosedness.Stability

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Boundary Input–Output Map and Shift Compatibility

This module establishes the boundary-to-boundary Volterra input–output operator and cocycle shift
law across all four endpoint configurations (`ctrlAtOne obsAtOne : Bool`) for Alalabi and Morris
(2023, `arXiv:2309.00093v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_00093.ioKernel`, `summable_ioKernel`, `integrableOn_ioKernel`
* `Papers.arxiv_2309_00093.ioMap`, `norm_ioMap_le`, `ioMap_causal`, `output_mildState_shift`

## Source correspondence

* `autosam.tex` (`arXiv:2309.00093v1`): `\label{C0 generator}`
  (bounded causal input-output map and shift cocycle for `\eqref{1}`--`\eqref{4}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2309_00093

/-! ### 4.3 Boundary-to-boundary kernel and causal input–output map `𝔽_T` -/

private lemma memLp_Ioo_cwp (a b : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Set.Ioo a b)) :=
  ContinuousOn.memLp_restrict_of_subset_isCompact hf.continuousOn
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

private lemma setIntegral_Ioo_eq_interval_cwp {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Ioo a b, f x = ∫ x in a..b, f x := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le hab]

private lemma ae_imp_of_ae_restrict_Ioo_cwp {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Set.Ioo a b)] g) :
    ∀ᵐ x, x ∈ Ι a b → f x = g x := by
  rw [uIoc_of_le hab, ← ae_restrict_iff' measurableSet_Ioc,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact h

/-- Boundary-to-boundary Green's kernel `K(τ) = ± ∑' n, e_n(x₀) e_n(x₁) exp(λ_n τ)` for `τ > 0`. -/
@[expose] def ioKernel (ρ α β γ : ℝ) (ctrlAtOne obsAtOne : Bool) (τ : ℝ) : ℝ :=
  if 0 < τ then bdrySign ctrlAtOne * ∑' n : ℕ,
    cosineMode n (bdryVal obsAtOne) * cosineMode n (bdryVal ctrlAtOne) *
      Real.exp (coupledEigenvalue ρ α β γ n * τ) else 0

theorem ioKernel_def (ρ α β γ : ℝ) (ctrlAtOne obsAtOne : Bool) (τ : ℝ) :
    ioKernel ρ α β γ ctrlAtOne obsAtOne τ =
      if 0 < τ then bdrySign ctrlAtOne * ∑' n : ℕ,
        cosineMode n (bdryVal obsAtOne) * cosineMode n (bdryVal ctrlAtOne) *
          Real.exp (coupledEigenvalue ρ α β γ n * τ) else 0 := rfl

theorem summable_ioKernel (ρ α β γ : ℝ) (obsAtOne ctrlAtOne : Bool) {τ : ℝ} (hτ : 0 < τ) :
    Summable fun n : ℕ => cosineMode n (bdryVal obsAtOne) * cosineMode n (bdryVal ctrlAtOne) *
      Real.exp (coupledEigenvalue ρ α β γ n * τ) := by
  obtain ⟨M, _, hM⟩ := exists_upper_bound_coupledEigenvalue ρ α β γ
  have hgeom : Summable fun n : ℕ => 2 * Real.exp (M * τ) * (Real.exp (-Real.pi ^ 2 * τ)) ^ n :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by
        rw [neg_mul, neg_lt_zero]
        exact mul_pos (sq_pos_of_pos Real.pi_pos) hτ))).mul_left _
  refine (summable_nat_add_iff 1).mp (Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr hgeom)
    fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hmode : |cosineMode (n + 1) (bdryVal obsAtOne)| *
      |cosineMode (n + 1) (bdryVal ctrlAtOne)| ≤ 2 := by
    calc |cosineMode (n + 1) (bdryVal obsAtOne)| * |cosineMode (n + 1) (bdryVal ctrlAtOne)|
        ≤ Real.sqrt 2 * Real.sqrt 2 := mul_le_mul (abs_cosineMode_le _ _) (abs_cosineMode_le _ _)
          (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = 2 := Real.mul_self_sqrt zero_le_two
  have hn_ge : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by norm_cast; omega
    nlinarith
  have hexp : Real.exp (coupledEigenvalue ρ α β γ (n + 1) * τ) ≤
      Real.exp (M * τ) * (Real.exp (-Real.pi ^ 2 * τ)) ^ (n + 1) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hlam := hM (n + 1)
    rw [mul_pow] at hlam
    nlinarith [mul_le_mul_of_nonneg_left hn_ge (mul_nonneg (sq_nonneg Real.pi) hτ.le)]
  calc |cosineMode (n + 1) _| * |cosineMode (n + 1) _| *
        Real.exp (coupledEigenvalue ρ α β γ (n + 1) * τ)
      ≤ 2 * (Real.exp (M * τ) * (Real.exp (-Real.pi ^ 2 * τ)) ^ (n + 1)) :=
        mul_le_mul hmode hexp (Real.exp_pos _).le zero_le_two
    _ = 2 * Real.exp (M * τ) * (Real.exp (-Real.pi ^ 2 * τ)) ^ (n + 1) := by ring

theorem abs_ioKernel_le (ρ α β γ : ℝ) (ctrlAtOne obsAtOne : Bool) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ n : ℕ, coupledEigenvalue ρ α β γ n ≤ M - ((n : ℝ) * Real.pi) ^ 2)
    {T τ : ℝ} (hτ0 : 0 < τ) (hτT : τ ≤ T) :
    |ioKernel ρ α β γ ctrlAtOne obsAtOne τ| ≤
      2 * Real.exp (M * T) * (1 + 1 / Real.sqrt (Real.pi * τ)) := by
  rw [ioKernel, ite_eq_left_iff.mpr fun h => absurd hτ0 h, abs_mul]
  have hbs : |bdrySign ctrlAtOne| = 1 := abs_bdrySign ctrlAtOne
  rw [hbs, one_mul]
  have hs := summable_ioKernel ρ α β γ obsAtOne ctrlAtOne hτ0
  let g : ℝ → ℝ := fun x => Real.exp (-(Real.pi ^ 2 * τ) * x ^ 2)
  have hg_anti : AntitoneOn g (Set.Ici 0) := fun x hx y hy hxy => by
    dsimp only [g]; refine Real.exp_le_exp.mpr ?_
    nlinarith [mul_nonneg (sq_nonneg Real.pi) hτ0.le,
      pow_le_pow_left₀ (Set.mem_Ici.mp hx) hxy 2]
  have hg_int : IntegrableOn g (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq (by positivity [Real.pi_pos, hτ0])).integrableOn
  have htsum_g : ∑' n : ℕ, g ((n + 1 : ℕ)) ≤ 1 / Real.sqrt (Real.pi * τ) := by
    have h1 := hg_anti.tsum_add_one_le_integral hg_int fun t _ => (Real.exp_pos _).le
    have h2 : ∫ x in Set.Ioi (0 : ℝ), g x ≤ ∫ x : ℝ, g x :=
      setIntegral_le_integral (integrable_exp_neg_mul_sq (by positivity [Real.pi_pos, hτ0]))
        (ae_of_all _ fun _ => (Real.exp_pos _).le)
    have h3 : ∫ x : ℝ, g x = Real.sqrt (Real.pi / (Real.pi ^ 2 * τ)) := integral_gaussian _
    have h4 : Real.sqrt (Real.pi / (Real.pi ^ 2 * τ)) = 1 / Real.sqrt (Real.pi * τ) := by
      rw [show Real.pi / (Real.pi ^ 2 * τ) = (Real.pi * τ)⁻¹ by field_simp [Real.pi_ne_zero],
        Real.sqrt_inv, one_div]
    exact h1.trans (h2.trans_eq (h3.trans h4))
  have hsum_term : ∀ n : ℕ,
      |cosineMode n (bdryVal obsAtOne) * cosineMode n (bdryVal ctrlAtOne) *
        Real.exp (coupledEigenvalue ρ α β γ n * τ)| ≤
        2 * Real.exp (M * T) * (if n = 0 then 1 else g n) := fun n => by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hmode : |cosineMode n (bdryVal obsAtOne)| * |cosineMode n (bdryVal ctrlAtOne)| ≤ 2 := by
      calc |cosineMode n _| * |cosineMode n _| ≤ Real.sqrt 2 * Real.sqrt 2 :=
            mul_le_mul (abs_cosineMode_le _ _) (abs_cosineMode_le _ _)
              (abs_nonneg _) (Real.sqrt_nonneg _)
        _ = 2 := Real.mul_self_sqrt zero_le_two
    by_cases hn : n = 0
    · subst hn
      have hexp : Real.exp (coupledEigenvalue ρ α β γ 0 * τ) ≤ Real.exp (M * T) := by
        refine Real.exp_le_exp.mpr ?_
        have hlam := hM 0
        simp only [Nat.cast_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, sub_zero] at hlam
        exact (mul_le_mul_of_nonneg_right hlam hτ0.le).trans (mul_le_mul_of_nonneg_left hτT hM0)
      simpa only [↓reduceIte, mul_one] using mul_le_mul hmode hexp (Real.exp_pos _).le zero_le_two
    · have hexp : Real.exp (coupledEigenvalue ρ α β γ n * τ) ≤ Real.exp (M * T) * g n := by
        dsimp only [g]; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hlam := hM n
        have hMT : M * τ ≤ M * T := mul_le_mul_of_nonneg_left hτT hM0
        nlinarith [hτ0]
      simp only [hn, ↓reduceIte]
      exact (mul_le_mul hmode hexp (Real.exp_pos _).le zero_le_two).trans_eq (by ring)
  have hs_succ : Summable fun n : ℕ => if n + 1 = 0 then 1 else g ((n + 1 : ℕ)) := by
    have hgeom : Summable fun n : ℕ => (Real.exp (-Real.pi ^ 2 * τ)) ^ n :=
      summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by
          rw [neg_mul, neg_lt_zero]
          exact mul_pos (sq_pos_of_pos Real.pi_pos) hτ0))
    refine Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun n => ?_) hgeom
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    dsimp only [g]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by norm_cast; omega
      have h2 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by norm_cast; omega
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hn (mul_nonneg (sq_pos_of_pos Real.pi_pos).le hτ0.le)]
  have hs_raw : Summable fun n : ℕ => if n = 0 then 1 else g n :=
    (summable_nat_add_iff 1).mp hs_succ
  have hs_bound : Summable fun n : ℕ => 2 * Real.exp (M * T) * (if n = 0 then 1 else g n) :=
    hs_raw.mul_left _
  have hts1 := (norm_tsum_le_tsum_norm hs.norm).trans
    (Summable.tsum_le_tsum (fun n => by simpa [Real.norm_eq_abs] using hsum_term n)
      hs.norm hs_bound)
  rw [tsum_mul_left, hs_raw.tsum_eq_zero_add] at hts1
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at hts1
  exact hts1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl htsum_g) (by positivity))

theorem measurable_ioKernel (ρ α β γ : ℝ) (ctrlAtOne obsAtOne : Bool) :
    Measurable (ioKernel ρ α β γ ctrlAtOne obsAtOne) := by
  let S_N (N : ℕ) (τ : ℝ) : ℝ := if 0 < τ then bdrySign ctrlAtOne *
    ∑ n ∈ Finset.range N, cosineMode n (bdryVal obsAtOne) * cosineMode n (bdryVal ctrlAtOne) *
      Real.exp (coupledEigenvalue ρ α β γ n * τ) else 0
  refine measurable_of_tendsto_metrizable (f := S_N) (fun N => ?_) (tendsto_pi_nhds.mpr fun τ => ?_)
  · refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact measurable_const.mul (Finset.measurable_sum _ fun _ _ =>
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).measurable)
  · by_cases hτ : 0 < τ
    · simp only [S_N, ioKernel, hτ, ↓reduceIte]
      exact tendsto_const_nhds.mul
        (summable_ioKernel ρ α β γ obsAtOne ctrlAtOne hτ).hasSum.tendsto_sum_nat
    · simp [S_N, ioKernel, hτ]

theorem integrableOn_ioKernel (ρ α β γ : ℝ) (ctrlAtOne obsAtOne : Bool) (T : ℝ) :
    IntegrableOn (ioKernel ρ α β γ ctrlAtOne obsAtOne) (Set.Ioo (0 : ℝ) T) := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Set.Ioo_eq_empty_of_le hT]; exact integrableOn_empty
  · obtain ⟨M, hM0, hM⟩ := exists_upper_bound_coupledEigenvalue ρ α β γ
    let C := 2 * Real.exp (M * T)
    let bound (τ : ℝ) : ℝ := C * (1 + (1 / Real.sqrt Real.pi) * τ ^ (-(1 / 2 : ℝ)))
    have hb_int : IntegrableOn bound (Set.Ioo (0 : ℝ) T) := by
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      change IntegrableOn bound (Set.Ioc (0 : ℝ) T)
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      have hrpow : IntervalIntegrable (fun τ : ℝ => τ ^ (-(1 / 2 : ℝ))) volume 0 T :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
      exact ((intervalIntegrable_const).add (hrpow.const_mul _)).const_mul C
    refine hb_int.mono' (measurable_ioKernel ρ α β γ ctrlAtOne obsAtOne).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    rw [Real.norm_eq_abs]
    have hsqrt : 1 / Real.sqrt (Real.pi * τ) = (1 / Real.sqrt Real.pi) * τ ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_eq_rpow τ, Real.rpow_neg hτ.1.le]
      field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos, (Real.rpow_pos_of_pos hτ.1 (1 / 2)).ne']
    exact (abs_ioKernel_le ρ α β γ ctrlAtOne obsAtOne hM0 hM hτ.1 hτ.2.le).trans_eq
      (by dsimp only [bound, C]; rw [hsqrt])

private lemma lintegral_ioKernel_sub_le (ρ α β γ : ℝ) (ctrlAtOne obsAtOne : Bool)
    {t T : ℝ} (htT : t ≤ T) :
    ∫⁻ s in Set.Ioo (0 : ℝ) t, (‖ioKernel ρ α β γ ctrlAtOne obsAtOne (t - s)‖₊ : ℝ≥0∞) ≤
      ENNReal.ofReal (∫ τ in Set.Ioo (0 : ℝ) T, |ioKernel ρ α β γ ctrlAtOne obsAtOne τ|) := by
  let K := ioKernel ρ α β γ ctrlAtOne obsAtOne
  have hm : Measurable (fun τ => (‖K τ‖₊ : ℝ≥0∞)) :=
    (measurable_ioKernel ρ α β γ ctrlAtOne obsAtOne).nnNorm.coe_nnreal_ennreal
  have heq : ∫⁻ s in Set.Ioo (0 : ℝ) t, (‖K (t - s)‖₊ : ℝ≥0∞) =
      ∫⁻ τ in Set.Ioo (0 : ℝ) t, (‖K τ‖₊ : ℝ≥0∞) := by
    have hcomp := (volume.measurePreserving_sub_left t).setLIntegral_comp_preimage_emb
      (measurableEmbedding_subLeft t) (fun τ => (‖K τ‖₊ : ℝ≥0∞)) (Set.Ioo (0 : ℝ) t)
    have hpre : (fun s : ℝ => t - s) ⁻¹' Set.Ioo (0 : ℝ) t = Set.Ioo (0 : ℝ) t := by
      ext s; simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hpre] at hcomp; exact hcomp
  rw [heq]
  have hmono : ∫⁻ τ in Set.Ioo (0 : ℝ) t, (‖K τ‖₊ : ℝ≥0∞) ≤
      ∫⁻ τ in Set.Ioo (0 : ℝ) T, (‖K τ‖₊ : ℝ≥0∞) :=
    lintegral_mono' (Measure.restrict_mono (Set.Ioo_subset_Ioo (le_refl 0) htT) le_rfl) le_rfl
  refine hmono.trans_eq ?_
  have hint : IntegrableOn (fun τ => |K τ|) (Set.Ioo (0 : ℝ) T) :=
    (integrableOn_ioKernel ρ α β γ ctrlAtOne obsAtOne T).abs
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => abs_nonneg _)]
  exact lintegral_congr fun τ => by rw [← Real.eNorm_eq_ofReal_abs]; rfl

private lemma integrable_and_cs_of_lintegral {t : ℝ} {K u : ℝ → ℝ}
    (hKm : Measurable K) (hum : Measurable u)
    (hKa : ∫⁻ s in Set.Ioo (0 : ℝ) t, (‖K (t - s)‖₊ : ℝ≥0∞) < ⊤)
    (hKu : ∫⁻ s in Set.Ioo (0 : ℝ) t, (‖K (t - s)‖₊ : ℝ≥0∞) * (‖u s‖₊ : ℝ≥0∞) ^ 2 < ⊤) :
    IntegrableOn (fun s => K (t - s) * u s) (Set.Ioo (0 : ℝ) t) ∧
      (∫ s in Set.Ioo (0 : ℝ) t, |K (t - s)| * |u s|) ^ 2 ≤
        (∫ s in Set.Ioo (0 : ℝ) t, |K (t - s)|) *
          (∫ s in Set.Ioo (0 : ℝ) t, |K (t - s)| * (u s) ^ 2) := by
  let μ := volume.restrict (Set.Ioo (0 : ℝ) t)
  have hnn : ∀ x : ℝ, (‖x‖₊ : ℝ≥0∞) = ENNReal.ofReal |x| := fun x => by
    rw [← Real.eNorm_eq_ofReal_abs]; rfl
  have h1 : Integrable (fun s => |K (t - s)|) μ := by
    refine ⟨(continuous_abs.measurable.comp
      (hKm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable, ?_⟩
    simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_abs, ← hnn] using hKa
  have h2 : Integrable (fun s => |K (t - s)| * (u s) ^ 2) μ := by
    refine ⟨((continuous_abs.measurable.comp
      (hKm.comp (measurable_const.sub measurable_id))).mul (hum.pow_const 2)).aestronglyMeasurable,
      ?_⟩
    have hrew : (fun s => ‖|K (t - s)| * (u s) ^ 2‖ₑ) =
        fun s => (‖K (t - s)‖₊ : ℝ≥0∞) * (‖u s‖₊ : ℝ≥0∞) ^ 2 := by
      ext s
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_abs, abs_of_nonneg (sq_nonneg (u s)),
        ENNReal.ofReal_mul (abs_nonneg _), ← sq_abs (u s), ENNReal.ofReal_pow (abs_nonneg _),
        ← hnn, ← hnn]
    rw [HasFiniteIntegral, hrew]; exact hKu
  have hprod : Integrable (fun s => K (t - s) * u s) μ := by
    refine (h1.add h2).mono' ((hKm.comp (measurable_const.sub measurable_id)).mul
      hum).aestronglyMeasurable (ae_of_all _ fun s => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul]
    have hle : |u s| ≤ 1 + (u s) ^ 2 := by nlinarith [sq_nonneg (|u s| - 1), sq_abs (u s)]
    nlinarith [abs_nonneg (K (t - s))]
  have habs : Integrable (fun s => |K (t - s)| * |u s|) μ :=
    hprod.abs.congr (ae_of_all _ fun s => abs_mul _ _)
  let a := ∫ s, |K (t - s)| ∂μ
  let b := ∫ s, |K (t - s)| * (u s) ^ 2 ∂μ
  let c := ∫ s, |K (t - s)| * |u s| ∂μ
  have ha0 : 0 ≤ a := integral_nonneg fun _ => abs_nonneg _
  have hc0 : 0 ≤ c := integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hquad : ∀ r : ℝ, 0 ≤ a * r ^ 2 - 2 * c * r + b := fun r => by
    have hfun : (fun s => |K (t - s)| * (r - |u s|) ^ 2) =
        fun s => (r ^ 2 * |K (t - s)| - 2 * r * (|K (t - s)| * |u s|)) +
          |K (t - s)| * (u s) ^ 2 := by
      ext s; rw [← sq_abs (u s)]; ring
    have hint0 : 0 ≤ ∫ s, |K (t - s)| * (r - |u s|) ^ 2 ∂μ :=
      integral_nonneg fun s => mul_nonneg (abs_nonneg _) (sq_nonneg _)
    have hint_rhs : ∫ s, (r ^ 2 * |K (t - s)| - 2 * r * (|K (t - s)| * |u s|) +
        |K (t - s)| * (u s) ^ 2) ∂μ = r ^ 2 * a - 2 * r * c + b := by
      have h12 := integral_sub (h1.const_mul (r ^ 2)) (habs.const_mul (2 * r))
      have h123 := integral_add ((h1.const_mul (r ^ 2)).sub (habs.const_mul (2 * r))) h2
      dsimp only [Pi.add_apply, Pi.sub_apply] at h12 h123
      rw [h123, h12, integral_const_mul, integral_const_mul]
    have hint_eq : ∫ s, |K (t - s)| * (r - |u s|) ^ 2 ∂μ = r ^ 2 * a - 2 * r * c + b :=
      (integral_congr_ae (ae_of_all _ fun s => congrFun hfun s)).trans hint_rhs
    linarith
  refine ⟨hprod, ?_⟩
  rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
  · have hc_zero : c = 0 := by
      by_contra hc_ne
      have hbad := hquad ((b + 1) / (2 * c))
      have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_ne)
      have ha_z : a = 0 := ha_eq.symm
      rw [ha_z, zero_mul, zero_sub] at hbad
      have hsimp : 2 * c * ((b + 1) / (2 * c)) = b + 1 := by field_simp [hc_pos.ne']
      linarith
    have ha_z : a = 0 := ha_eq.symm
    dsimp only [a, b, c] at ha_z hc_zero
    rw [ha_z, hc_zero]; norm_num
  · have hq := hquad (c / a)
    have hsimp : a * (c / a) ^ 2 - 2 * c * (c / a) + b = b - c ^ 2 / a := by
      field_simp [ha_pos.ne']; ring
    rw [hsimp] at hq
    have hc_le : c ^ 2 / a ≤ b := sub_nonneg.mp hq
    rwa [div_le_iff₀ ha_pos, mul_comm] at hc_le

private lemma ioMap_raw_prop (ρ α β γ : ℝ) (ctrlAtOne obsAtOne : Bool) (T : ℝ)
    (u : L2Time T) :
    let K := ioKernel ρ α β γ ctrlAtOne obsAtOne
    let K₁ := ∫ τ in Set.Ioo (0 : ℝ) T, |K τ|
    let raw (t : ℝ) : ℝ := ∫ s in Set.Ioo (0 : ℝ) t, K (t - s) * u s
    (∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) T),
        IntegrableOn (fun s => K (t - s) * u s) (Set.Ioo (0 : ℝ) t)) ∧
      MemLp raw 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) ∧
      eLpNorm raw 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) ≤
        ENNReal.ofReal K₁ * eLpNorm (u : ℝ → ℝ) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) := by
  let K := ioKernel ρ α β γ ctrlAtOne obsAtOne
  let K₁ := ∫ τ in Set.Ioo (0 : ℝ) T, |K τ|
  let μT := volume.restrict (Set.Ioo (0 : ℝ) T)
  have hnn : ∀ x : ℝ, (‖x‖₊ : ℝ≥0∞) = ENNReal.ofReal |x| := fun x => by
    rw [← Real.eNorm_eq_ofReal_abs]; rfl
  have hKm : Measurable K := measurable_ioKernel ρ α β γ ctrlAtOne obsAtOne
  let u_m : ℝ → ℝ := (Lp.aestronglyMeasurable u).mk (u : ℝ → ℝ)
  have hum : Measurable u_m := (Lp.aestronglyMeasurable u).measurable_mk
  have hu_ae : (u : ℝ → ℝ) =ᵐ[μT] u_m := (Lp.aestronglyMeasurable u).ae_eq_mk
  let g (t s : ℝ) : ℝ≥0∞ :=
    if s < t then (‖K (t - s)‖₊ : ℝ≥0∞) * (‖u_m s‖₊ : ℝ≥0∞) ^ 2 else 0
  have hg_meas : Measurable (Function.uncurry g) := by
    refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
    exact ((hKm.comp (measurable_fst.sub measurable_snd)).nnNorm.coe_nnreal_ennreal).mul
      (((hum.comp measurable_snd).nnNorm.coe_nnreal_ennreal).pow_const 2)
  have hK₁0 : 0 ≤ K₁ := setIntegral_nonneg measurableSet_Ioo fun _ _ => abs_nonneg _
  have hlin_s : ∀ s ∈ Set.Ioo (0 : ℝ) T,
      ∫⁻ t, g t s ∂μT ≤ ENNReal.ofReal K₁ * (‖u_m s‖₊ : ℝ≥0∞) ^ 2 := fun s hs => by
    have hae : (fun t => g t s) =ᵐ[μT]
        (Set.Ioo s T).indicator (fun t => (‖K (t - s)‖₊ : ℝ≥0∞) * (‖u_m s‖₊ : ℝ≥0∞) ^ 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hiff : s < t ↔ t ∈ Set.Ioo s T := ⟨fun h => ⟨h, ht.2⟩, fun h => h.1⟩
      simp only [g, Set.indicator_apply, hiff]
    have hm_sub : Measurable (fun t : ℝ => (‖K (t - s)‖₊ : ℝ≥0∞)) :=
      (hKm.comp (measurable_id.sub measurable_const)).nnNorm.coe_nnreal_ennreal
    rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left (Set.Ioo_subset_Ioo_left hs.1.le),
      lintegral_mul_const _ hm_sub]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    have hm : Measurable (fun τ => (‖K τ‖₊ : ℝ≥0∞)) := hKm.nnNorm.coe_nnreal_ennreal
    have heq : ∫⁻ t in Set.Ioo s T, (‖K (t - s)‖₊ : ℝ≥0∞) =
        ∫⁻ τ in Set.Ioo 0 (T - s), (‖K τ‖₊ : ℝ≥0∞) := by
      have hcomp := (measurePreserving_sub_right volume s).setLIntegral_comp_preimage_emb
        (measurableEmbedding_subRight s) (fun τ => (‖K τ‖₊ : ℝ≥0∞)) (Set.Ioo 0 (T - s))
      have hpre : (fun t : ℝ => t - s) ⁻¹' Set.Ioo 0 (T - s) = Set.Ioo s T := by
        ext t; simp only [Set.mem_preimage, Set.mem_Ioo]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [hpre] at hcomp; exact hcomp
    rw [heq]
    have hmono : ∫⁻ τ in Set.Ioo 0 (T - s), (‖K τ‖₊ : ℝ≥0∞) ≤
        ∫⁻ τ in Set.Ioo 0 T, (‖K τ‖₊ : ℝ≥0∞) :=
      lintegral_mono' (Measure.restrict_mono (Set.Ioo_subset_Ioo (le_refl 0)
        (by linarith [hs.1])) le_rfl) le_rfl
    refine hmono.trans_eq ?_
    have hint := (integrableOn_ioKernel ρ α β γ ctrlAtOne obsAtOne T).abs
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => abs_nonneg _)]
    exact lintegral_congr fun τ => by rw [← hnn]
  have hu_lint_eq : ∫⁻ s, (‖u_m s‖₊ : ℝ≥0∞) ^ 2 ∂μT =
      ∫⁻ s, ‖(u : ℝ → ℝ) s‖ₑ ^ (2 : ℝ) ∂μT := by
    refine lintegral_congr_ae (hu_ae.symm.mono fun s hs => ?_)
    dsimp only
    rw [hs, ENNReal.rpow_two]; rfl
  have hu_lt : ∫⁻ s, (‖u_m s‖₊ : ℝ≥0∞) ^ 2 ∂μT < ⊤ := by
    rw [hu_lint_eq]
    have hlt := (Lp.memLp u).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable u)] at hlt
    simp only [ENNReal.toReal_ofNat] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp hlt
  have hswap : ∫⁻ t, ∫⁻ s, g t s ∂μT ∂μT ≤
      ENNReal.ofReal K₁ * ∫⁻ s, (‖u_m s‖₊ : ℝ≥0∞) ^ 2 ∂μT := by
    rw [lintegral_lintegral_swap hg_meas.aemeasurable]
    have hae_s : (fun s => ∫⁻ t, g t s ∂μT) ≤ᵐ[μT]
        fun s => ENNReal.ofReal K₁ * (‖u_m s‖₊ : ℝ≥0∞) ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact hlin_s s hs
    exact (lintegral_mono_ae hae_s).trans_eq
      (lintegral_const_mul _ (hum.nnNorm.coe_nnreal_ennreal.pow_const 2))
  have hae_lt : ∀ᵐ t ∂μT, ∫⁻ s, g t s ∂μT < ⊤ :=
    ae_lt_top (Measurable.lintegral_prod_right' hg_meas)
      ((hswap.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_lt)).ne)
  have hinner_eq : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      ∫⁻ s, g t s ∂μT =
        ∫⁻ s in Set.Ioo (0 : ℝ) t, (‖K (t - s)‖₊ : ℝ≥0∞) * (‖u_m s‖₊ : ℝ≥0∞) ^ 2 :=
    fun t ht => by
      have hae : (fun s => g t s) =ᵐ[μT]
          (Set.Ioo (0 : ℝ) t).indicator
            (fun s => (‖K (t - s)‖₊ : ℝ≥0∞) * (‖u_m s‖₊ : ℝ≥0∞) ^ 2) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hiff : s < t ↔ s ∈ Set.Ioo (0 : ℝ) t := ⟨fun h => ⟨hs.1, h⟩, fun h => h.2⟩
        simp only [g, Set.indicator_apply, hiff]
      rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_self_of_subset_left (Set.Ioo_subset_Ioo (le_refl 0) ht.2.le)]
  have hraw_eq : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      ∫ s in Set.Ioo (0 : ℝ) t, K (t - s) * u s =
        ∫ s in Set.Ioo (0 : ℝ) t, K (t - s) * u_m s := fun t ht => by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hsub := ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ioo (le_refl 0) ht.2.le) hu_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hsub] with s hs hs_mem
    rw [hs hs_mem]
  have hae_prop : ∀ᵐ t ∂μT,
      IntegrableOn (fun s => K (t - s) * u s) (Set.Ioo (0 : ℝ) t) ∧
      ‖∫ s in Set.Ioo (0 : ℝ) t, K (t - s) * u s‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal K₁ * ∫⁻ s, g t s ∂μT := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_lt] with t ht hlt
    have hKu : ∫⁻ s in Set.Ioo (0 : ℝ) t,
        (‖K (t - s)‖₊ : ℝ≥0∞) * (‖u_m s‖₊ : ℝ≥0∞) ^ 2 < ⊤ := (hinner_eq t ht) ▸ hlt
    have hKa : ∫⁻ s in Set.Ioo (0 : ℝ) t, (‖K (t - s)‖₊ : ℝ≥0∞) < ⊤ :=
      (lintegral_ioKernel_sub_le ρ α β γ ctrlAtOne obsAtOne ht.2.le).trans_lt
        ENNReal.ofReal_lt_top
    obtain ⟨hint_m, hcs⟩ := integrable_and_cs_of_lintegral hKm hum hKa hKu
    have hint_u : IntegrableOn (fun s => K (t - s) * u s) (Set.Ioo (0 : ℝ) t) := by
      refine hint_m.congr_fun_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Set.Ioo_subset_Ioo (le_refl 0) ht.2.le) hu_ae] with s hs
      rw [hs]
    refine ⟨hint_u, ?_⟩
    rw [hraw_eq t ht]
    have hnorm_le : |∫ s in Set.Ioo (0 : ℝ) t, K (t - s) * u_m s| ≤
        ∫ s in Set.Ioo (0 : ℝ) t, |K (t - s)| * |u_m s| := by
      simpa only [Real.norm_eq_abs, abs_mul] using
        norm_integral_le_integral_norm (fun s => K (t - s) * u_m s)
          (μ := volume.restrict (Set.Ioo (0 : ℝ) t))
    have hsq_le : (∫ s in Set.Ioo (0 : ℝ) t, K (t - s) * u_m s) ^ 2 ≤
        K₁ * ∫ s in Set.Ioo (0 : ℝ) t, |K (t - s)| * (u_m s) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hnorm_le 2
      rw [sq_abs] at h1
      have hK_mono : ∫ s in Set.Ioo (0 : ℝ) t, |K (t - s)| ≤ K₁ := by
        have hKa' : ∫⁻ s in Set.Ioo (0 : ℝ) t, ENNReal.ofReal |K (t - s)| ≤
            ENNReal.ofReal K₁ := by
          simpa only [← hnn] using lintegral_ioKernel_sub_le ρ α β γ ctrlAtOne obsAtOne ht.2.le
        have hint_sub : IntegrableOn (fun s => |K (t - s)|) (Set.Ioo (0 : ℝ) t) := by
          refine ⟨(continuous_abs.measurable.comp
            (hKm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable, ?_⟩
          simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_abs, ← hnn] using hKa
        rw [← ofReal_integral_eq_lintegral_ofReal hint_sub (ae_of_all _ fun _ => abs_nonneg _)]
          at hKa'
        exact (ENNReal.ofReal_le_ofReal_iff hK₁0).mp hKa'
      have hcs' := hcs.trans (mul_le_mul_of_nonneg_right hK_mono
        (setIntegral_nonneg measurableSet_Ioo fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)))
      exact h1.trans hcs'
    have hint_b : IntegrableOn (fun s => |K (t - s)| * (u_m s) ^ 2) (Set.Ioo (0 : ℝ) t) := by
      refine ⟨((continuous_abs.measurable.comp
        (hKm.comp (measurable_const.sub measurable_id))).mul
        (hum.pow_const 2)).aestronglyMeasurable, ?_⟩
      have hrew : (fun s => ‖|K (t - s)| * (u_m s) ^ 2‖ₑ) =
          fun s => (‖K (t - s)‖₊ : ℝ≥0∞) * (‖u_m s‖₊ : ℝ≥0∞) ^ 2 := by
        ext s
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_abs, abs_of_nonneg (sq_nonneg (u_m s)),
          ENNReal.ofReal_mul (abs_nonneg _), ← sq_abs (u_m s), ENNReal.ofReal_pow (abs_nonneg _),
          ← hnn, ← hnn]
      rw [HasFiniteIntegral, hrew]; exact hKu
    have hofReal := ENNReal.ofReal_le_ofReal hsq_le
    have hL : ‖∫ s in Set.Ioo (0 : ℝ) t, K (t - s) * u_m s‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal ((∫ s in Set.Ioo (0 : ℝ) t, K (t - s) * u_m s) ^ 2) := by
      rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have hR : ENNReal.ofReal (K₁ * ∫ s in Set.Ioo (0 : ℝ) t, |K (t - s)| * (u_m s) ^ 2) =
        ENNReal.ofReal K₁ * ∫⁻ s, g t s ∂μT := by
      rw [ENNReal.ofReal_mul hK₁0,
        ofReal_integral_eq_lintegral_ofReal hint_b (ae_of_all _ fun _ =>
          mul_nonneg (abs_nonneg _) (sq_nonneg _)), hinner_eq t ht]
      congr 1; refine lintegral_congr fun s => ?_
      rw [ENNReal.ofReal_mul (abs_nonneg _), ← sq_abs (u_m s),
        ENNReal.ofReal_pow (abs_nonneg _), ← hnn, ← hnn]
    exact hL.symm ▸ hR ▸ hofReal
  have hae_meas : AEStronglyMeasurable (fun t => ∫ s in Set.Ioo (0 : ℝ) t, K (t - s) * u s) μT := by
    let F : ℝ × ℝ → ℝ := fun p => if p.2 < p.1 then K (p.1 - p.2) * u_m p.2 else 0
    have hFm : Measurable F := by
      refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
      exact (hKm.comp (measurable_fst.sub measurable_snd)).mul (hum.comp measurable_snd)
    have hprod : AEStronglyMeasurable (fun t => ∫ s, F (t, s) ∂μT) μT :=
      hFm.aestronglyMeasurable.integral_prod_right'
    refine hprod.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [hraw_eq t ht]
    have hae : (fun s => F (t, s)) =ᵐ[μT]
        (Set.Ioo (0 : ℝ) t).indicator (fun s => K (t - s) * u_m s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hiff : s < t ↔ s ∈ Set.Ioo (0 : ℝ) t := ⟨fun h => ⟨hs.1, h⟩, fun h => h.2⟩
      simp only [F, Set.indicator_apply, hiff]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left (Set.Ioo_subset_Ioo (le_refl 0) ht.2.le)]
  have hlint : ∫⁻ t, ‖∫ s in Set.Ioo (0 : ℝ) t, K (t - s) * u s‖ₑ ^ (2 : ℝ) ∂μT ≤
      ENNReal.ofReal K₁ ^ 2 * ∫⁻ s, ‖(u : ℝ → ℝ) s‖ₑ ^ (2 : ℝ) ∂μT := by
    have hmono := lintegral_mono_ae (hae_prop.mono fun _ h => h.2)
    have hcm : ∫⁻ t, ENNReal.ofReal K₁ * ∫⁻ s, g t s ∂μT ∂μT =
        ENNReal.ofReal K₁ * ∫⁻ t, ∫⁻ s, g t s ∂μT ∂μT :=
      lintegral_const_mul _ (Measurable.lintegral_prod_right' hg_meas)
    refine hmono.trans (hcm.le.trans ?_)
    calc ENNReal.ofReal K₁ * ∫⁻ t, ∫⁻ s, g t s ∂μT ∂μT
        ≤ ENNReal.ofReal K₁ * (ENNReal.ofReal K₁ * ∫⁻ s, (‖u_m s‖₊ : ℝ≥0∞) ^ 2 ∂μT) :=
          mul_le_mul_of_nonneg_left hswap zero_le
      _ = ENNReal.ofReal K₁ ^ 2 * ∫⁻ s, ‖(u : ℝ → ℝ) s‖ₑ ^ (2 : ℝ) ∂μT := by
          rw [← mul_assoc, ← sq, hu_lint_eq]
  have hel : eLpNorm (fun t => ∫ s in Set.Ioo (0 : ℝ) t, K (t - s) * u s) 2 μT ≤
      ENNReal.ofReal K₁ * eLpNorm (u : ℝ → ℝ) 2 μT := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hae_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable u)]
    simp only [ENNReal.toReal_ofNat, one_div]
    calc (∫⁻ t, ‖∫ s in Set.Ioo (0 : ℝ) t, K (t - s) * u s‖ₑ ^ (2 : ℝ) ∂μT) ^ (2⁻¹ : ℝ)
        ≤ (ENNReal.ofReal K₁ ^ 2 * ∫⁻ s, ‖(u : ℝ → ℝ) s‖ₑ ^ (2 : ℝ) ∂μT) ^ (2⁻¹ : ℝ) :=
          ENNReal.rpow_le_rpow hlint (by positivity)
      _ = (ENNReal.ofReal K₁ ^ (2 : ℝ)) ^ (2⁻¹ : ℝ) *
            (∫⁻ s, ‖(u : ℝ → ℝ) s‖ₑ ^ (2 : ℝ) ∂μT) ^ (2⁻¹ : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.rpow_two]
      _ = ENNReal.ofReal K₁ * (∫⁻ s, ‖(u : ℝ → ℝ) s‖ₑ ^ (2 : ℝ) ∂μT) ^ (2⁻¹ : ℝ) := by
          rw [← ENNReal.rpow_mul, show (2 : ℝ) * 2⁻¹ = 1 by norm_num, ENNReal.rpow_one]
  exact ⟨hae_prop.mono fun _ h => h.1,
    hel.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp u).eLpNorm_lt_top), hel⟩

private noncomputable def ioLinear (ρ α β γ : ℝ) (ctrlAtOne obsAtOne : Bool) (T : ℝ) :
    L2Time T →ₗ[ℝ] L2Time T where
  toFun u := (ioMap_raw_prop ρ α β γ ctrlAtOne obsAtOne T u).2.1.toLp
    (fun t => ∫ s in Set.Ioo (0 : ℝ) t, ioKernel ρ α β γ ctrlAtOne obsAtOne (t - s) * u s)
  map_add' u v := by
    let K := ioKernel ρ α β γ ctrlAtOne obsAtOne
    apply Lp.ext
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      (ioMap_raw_prop ρ α β γ ctrlAtOne obsAtOne T (u + v)).2.1.coeFn_toLp,
      (ioMap_raw_prop ρ α β γ ctrlAtOne obsAtOne T u).2.1.coeFn_toLp,
      (ioMap_raw_prop ρ α β γ ctrlAtOne obsAtOne T v).2.1.coeFn_toLp,
      (ioMap_raw_prop ρ α β γ ctrlAtOne obsAtOne T u).1,
      (ioMap_raw_prop ρ α β γ ctrlAtOne obsAtOne T v).1,
      Lp.coeFn_add ((ioMap_raw_prop ρ α β γ ctrlAtOne obsAtOne T u).2.1.toLp _)
        ((ioMap_raw_prop ρ α β γ ctrlAtOne obsAtOne T v).2.1.toLp _)]
      with t ht huv hu hv hiu hiv hadd
    rw [hadd, Pi.add_apply, huv, hu, hv]
    have hcongr : ∫ s in Set.Ioo (0 : ℝ) t, K (t - s) * ((u + v : L2Time T) : ℝ → ℝ) s =
        ∫ s in Set.Ioo (0 : ℝ) t, (K (t - s) * u s + K (t - s) * v s) := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      have hsub := ae_restrict_of_ae_restrict_of_subset
        (Set.Ioo_subset_Ioo (le_refl (0 : ℝ)) ht.2.le) (Lp.coeFn_add u v)
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hsub] with s hs hs_mem
      rw [hs hs_mem, Pi.add_apply, mul_add]
    rw [hcongr, integral_add hiu hiv]
  map_smul' c u := by
    let K := ioKernel ρ α β γ ctrlAtOne obsAtOne
    apply Lp.ext
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      (ioMap_raw_prop ρ α β γ ctrlAtOne obsAtOne T (c • u)).2.1.coeFn_toLp,
      (ioMap_raw_prop ρ α β γ ctrlAtOne obsAtOne T u).2.1.coeFn_toLp,
      Lp.coeFn_smul c ((ioMap_raw_prop ρ α β γ ctrlAtOne obsAtOne T u).2.1.toLp _)]
      with t ht hcu hu hsm
    rw [RingHom.id_apply, hsm, Pi.smul_apply, smul_eq_mul, hcu, hu]
    have hcongr : ∫ s in Set.Ioo (0 : ℝ) t, K (t - s) * ((c • u : L2Time T) : ℝ → ℝ) s =
        ∫ s in Set.Ioo (0 : ℝ) t, c * (K (t - s) * u s) := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      have hsub := ae_restrict_of_ae_restrict_of_subset
        (Set.Ioo_subset_Ioo (le_refl (0 : ℝ)) ht.2.le) (Lp.coeFn_smul c u)
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hsub] with s hs hs_mem
      rw [hs hs_mem, Pi.smul_apply, smul_eq_mul]; ring
    rw [hcongr, integral_const_mul]

/-- Causal Volterra input–output operator `𝔽_T : L^2(0, T) →L[ℝ] L^2(0, T)` mapping boundary
control input `u` to the zero-state Dirichlet boundary observation
`(𝔽_T u)(t) = ∫_0^t K(t - s) u(s) ds`. -/
def ioMap (ρ α β γ : ℝ) (ctrlAtOne obsAtOne : Bool) (T : ℝ) : L2Time T →L[ℝ] L2Time T :=
  let K₁ := ∫ τ in Set.Ioo (0 : ℝ) T, |ioKernel ρ α β γ ctrlAtOne obsAtOne τ|
  LinearMap.mkContinuous (ioLinear ρ α β γ ctrlAtOne obsAtOne T) K₁ fun u => by
    have hK₁0 : 0 ≤ K₁ := setIntegral_nonneg measurableSet_Ioo fun _ _ => abs_nonneg _
    have hp := ioMap_raw_prop ρ α β γ ctrlAtOne obsAtOne T u
    dsimp only [ioLinear, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal hK₁0,
      ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)) hp.2.2

theorem ioMap_coeFn_ae (ρ α β γ : ℝ) (ctrlAtOne obsAtOne : Bool) (T : ℝ) (u : L2Time T) :
    (ioMap ρ α β γ ctrlAtOne obsAtOne T u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)]
      fun t => ∫ s in Set.Ioo (0 : ℝ) t, ioKernel ρ α β γ ctrlAtOne obsAtOne (t - s) * u s := by
  dsimp only [ioMap, LinearMap.mkContinuous_apply, ioLinear, LinearMap.coe_mk, AddHom.coe_mk]
  exact (ioMap_raw_prop ρ α β γ ctrlAtOne obsAtOne T u).2.1.coeFn_toLp

theorem norm_ioMap_le (ρ α β γ : ℝ) (ctrlAtOne obsAtOne : Bool) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : L2Time T, ‖ioMap ρ α β γ ctrlAtOne obsAtOne T u‖ ≤ C * ‖u‖ :=
  ⟨‖ioMap ρ α β γ ctrlAtOne obsAtOne T‖, norm_nonneg _,
    fun u => (ioMap ρ α β γ ctrlAtOne obsAtOne T).le_opNorm u⟩

/-- Causality of `ioMap`: `(𝔽_T u₁)|_{(0, t₀)} = (𝔽_T u₂)|_{(0, t₀)}` whenever
`u₁ = u₂` a.e. on `(0, t₀)` (`t₀ ≤ T`). -/
theorem ioMap_causal (ρ α β γ : ℝ) (ctrlAtOne obsAtOne : Bool) {t₀ T : ℝ} (ht₀ : t₀ ≤ T)
    {u₁ u₂ : L2Time T}
    (hu : (u₁ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) t₀)] u₂) :
    (ioMap ρ α β γ ctrlAtOne obsAtOne T u₁ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) t₀)]
      ioMap ρ α β γ ctrlAtOne obsAtOne T u₂ := by
  have hsub := Set.Ioo_subset_Ioo (le_refl (0 : ℝ)) ht₀
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae_restrict_of_subset hsub (ioMap_coeFn_ae ρ α β γ ctrlAtOne obsAtOne T u₁),
    ae_restrict_of_ae_restrict_of_subset hsub (ioMap_coeFn_ae ρ α β γ ctrlAtOne obsAtOne T u₂)]
    with t ht h1 h2
  rw [h1, h2]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  have hsub2 := ae_restrict_of_ae_restrict_of_subset
    (Set.Ioo_subset_Ioo (le_refl (0 : ℝ)) ht.2.le) hu
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hsub2] with s hs hs_mem
  rw [hs hs_mem]

private lemma summable_exp_eigenvalue (ρ α β γ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Summable fun n : ℕ => Real.exp (coupledEigenvalue ρ α β γ n * τ) := by
  have hs := summable_ioKernel ρ α β γ false false hτ
  refine (summable_nat_add_iff 1).mp ?_
  have heq : (fun n : ℕ => Real.exp (coupledEigenvalue ρ α β γ (n + 1) * τ)) =
      fun n : ℕ => (1 / 2 : ℝ) *
        (cosineMode (n + 1) (bdryVal false) * cosineMode (n + 1) (bdryVal false) *
          Real.exp (coupledEigenvalue ρ α β γ (n + 1) * τ)) := by
    ext n
    have hmode : cosineMode (n + 1) (bdryVal false) * cosineMode (n + 1) (bdryVal false) = 2 := by
      rw [bdryVal_def]
      simp [cosineMode_apply_zero]
    rw [hmode]; ring
  rw [heq]
  exact ((summable_nat_add_iff 1).mpr hs).mul_left _

private lemma ae_shift_of_ae_Ioo {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (_hT₂ : 0 ≤ T₂)
    {f g : ℝ → ℝ} (h : f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (T₁ + T₂))] g) :
    (fun r => f (T₁ + r)) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T₂)] fun r => g (T₁ + r) := by
  have hsub : (fun r => T₁ + r) ⁻¹' Set.Ioo (0 : ℝ) (T₁ + T₂) ⊇ Set.Ioo (0 : ℝ) T₂ :=
    fun r hr => ⟨by linarith [hr.1, hT₁], by linarith [hr.2]⟩
  have hmp := (measurePreserving_add_left volume T₁).restrict_preimage
    (s := Set.Ioo (0 : ℝ) (T₁ + T₂)) measurableSet_Ioo
  have hq : ∀ᵐ x ∂volume.restrict ((fun r => T₁ + r) ⁻¹' Set.Ioo (0 : ℝ) (T₁ + T₂)),
      f (T₁ + x) = g (T₁ + x) :=
    (hmp.quasiMeasurePreserving.ae_eq_comp h).mono fun _ hx => hx
  exact ae_restrict_of_ae_restrict_of_subset hsub hq

private lemma ae_shift_of_ae_Ioo_prop {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (_hT₂ : 0 ≤ T₂)
    {P : ℝ → Prop} (h : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) (T₁ + T₂)), P t) :
    ∀ᵐ r ∂volume.restrict (Set.Ioo (0 : ℝ) T₂), P (T₁ + r) := by
  have hsub : (fun r => T₁ + r) ⁻¹' Set.Ioo (0 : ℝ) (T₁ + T₂) ⊇ Set.Ioo (0 : ℝ) T₂ :=
    fun r hr => ⟨by linarith [hr.1, hT₁], by linarith [hr.2]⟩
  have hmp := (measurePreserving_add_left volume T₁).restrict_preimage
    (s := Set.Ioo (0 : ℝ) (T₁ + T₂)) measurableSet_Ioo
  exact ae_restrict_of_ae_restrict_of_subset hsub (MeasureTheory.QuasiMeasurePreserving.ae
    hmp.quasiMeasurePreserving h)

/-- Output-feedthrough cocycle compatibility for `(Ψ_T, Φ_T, 𝔽_T)`: on `(0, T₂)`,
`(Ψ_{T₁+T₂} w₀ + 𝔽_{T₁+T₂} u)(T₁ + r) = (Ψ_{T₂}(w(T₁)) + 𝔽_{T₂}(σ_{T₁} u))(r)` a.e. -/
theorem output_mildState_shift (ρ α β γ : ℝ)
    (hγ : ∀ n : ℕ, γ ≠ -((n : ℝ) * Real.pi) ^ 2)
    (ctrlAtOne obsAtOne : Bool) (w₀ : L2Unit) {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (u : L2Time (T₁ + T₂)) :
    (fun r => ((outputMap ρ α β γ hγ obsAtOne (T₁ + T₂) w₀ +
        ioMap ρ α β γ ctrlAtOne obsAtOne (T₁ + T₂) u : L2Time (T₁ + T₂)) : ℝ → ℝ)
        (T₁ + r)) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T₂)]
      (outputMap ρ α β γ hγ obsAtOne T₂
          (mildState ρ α β γ hγ ctrlAtOne w₀
            (restrictL2Time (by linarith : T₁ ≤ T₁ + T₂) u) T₁) +
        ioMap ρ α β γ ctrlAtOne obsAtOne T₂
          (shiftL2Time hT₁ hT₂ le_rfl u) : L2Time T₂) := by
  let S := coupledSemigroup ρ α β γ hγ
  let K := ioKernel ρ α β γ ctrlAtOne obsAtOne
  let u₁ : L2Time T₁ := restrictL2Time (by linarith : T₁ ≤ T₁ + T₂) u
  let u₂ : L2Time T₂ := shiftL2Time hT₁ hT₂ le_rfl u
  have hΨ_shift_lp := outputMap_shift ρ α β γ hγ obsAtOne hT₁ hT₂ w₀
  have hΨ_shift : (fun r => (outputMap ρ α β γ hγ obsAtOne (T₁ + T₂) w₀ : ℝ → ℝ) (T₁ + r)) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) T₂)]
      (outputMap ρ α β γ hγ obsAtOne T₂ (S.realOperator T₁ w₀) : ℝ → ℝ) := by
    filter_upwards [shiftL2Time_coeFn_ae hT₁ hT₂ le_rfl
      (outputMap ρ α β γ hγ obsAtOne (T₁ + T₂) w₀)] with r hr
    rw [← hr, hΨ_shift_lp]
  have hΦ_coe := outputMap_coeFn_ae ρ α β γ hγ obsAtOne hT₂
    (inputMap ρ α β γ hγ ctrlAtOne T₁ u₁)
  have hio_full := ae_shift_of_ae_Ioo hT₁ hT₂
    (ioMap_coeFn_ae ρ α β γ ctrlAtOne obsAtOne (T₁ + T₂) u)
  have hadd_L := ae_shift_of_ae_Ioo hT₁ hT₂ (Lp.coeFn_add
    (outputMap ρ α β γ hγ obsAtOne (T₁ + T₂) w₀)
    (ioMap ρ α β γ ctrlAtOne obsAtOne (T₁ + T₂) u))
  have hadd_R := Lp.coeFn_add
    (outputMap ρ α β γ hγ obsAtOne T₂
      (mildState ρ α β γ hγ ctrlAtOne w₀ u₁ T₁))
    (ioMap ρ α β γ ctrlAtOne obsAtOne T₂ u₂)
  have hio_T₂ := ioMap_coeFn_ae ρ α β γ ctrlAtOne obsAtOne T₂ u₂
  have hmild : mildState ρ α β γ hγ ctrlAtOne w₀ u₁ T₁ =
      S.realOperator T₁ w₀ + inputMap ρ α β γ hγ ctrlAtOne T₁ u₁ := by
    rw [mildState_eq_of_mem_Icc (hγ := hγ) (ht0 := hT₁) (htT := le_rfl)]
    congr 2; apply Lp.ext
    filter_upwards [restrictL2Time_coeFn_ae (le_refl T₁) u₁] with s hs; rw [hs]
  have hlin_R := Lp.coeFn_add (outputMap ρ α β γ hγ obsAtOne T₂ (S.realOperator T₁ w₀))
    (outputMap ρ α β γ hγ obsAtOne T₂ (inputMap ρ α β γ hγ ctrlAtOne T₁ u₁))
  obtain ⟨M, hM0, hM⟩ := exists_upper_bound_coupledEigenvalue ρ α β γ
  have hum : MemLp (u : ℝ → ℝ) 2 (volume.restrict (Set.Ioo (0 : ℝ) (T₁ + T₂))) := Lp.memLp u
  have hu_int1 : IntegrableOn (fun s => |(u : ℝ → ℝ) s|) (Set.Ioo (0 : ℝ) T₁) :=
    ((hum.mono_measure (Measure.restrict_mono
      (Set.Ioo_subset_Ioo (le_refl 0) (le_add_of_nonneg_right hT₂)) le_rfl)).integrable
      one_le_two).norm
  have hKa_ae : ∀ᵐ r ∂volume.restrict (Set.Ioo (0 : ℝ) T₂),
      IntegrableOn (fun s => K (T₁ + r - s) * u s) (Set.Ioo (0 : ℝ) (T₁ + r)) :=
    ae_shift_of_ae_Ioo_prop hT₁ hT₂ (ioMap_raw_prop ρ α β γ ctrlAtOne obsAtOne (T₁ + T₂) u).1
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hadd_L, hadd_R, hlin_R,
    hΨ_shift, hΦ_coe, hio_full, hio_T₂, hKa_ae]
    with r hr hL hR hlin hΨs hΦc hioF hio2 hKa
  rw [hL, Pi.add_apply, hΨs, hioF, hR, Pi.add_apply, hmild,
    ContinuousLinearMap.map_add, hlin, Pi.add_apply, hΦc, hio2]
  have hsplit : ∫ s in Set.Ioo (0 : ℝ) (T₁ + r), K (T₁ + r - s) * u s =
      (∫ s in Set.Ioo (0 : ℝ) T₁, K (T₁ + r - s) * u s) +
        ∫ s in Set.Ioo T₁ (T₁ + r), K (T₁ + r - s) * u s := by
    have hKa_Ioc : IntegrableOn (fun s => K (T₁ + r - s) * u s) (Set.Ioc (0 : ℝ) (T₁ + r)) := by
      rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hU : Set.Ioc (0 : ℝ) T₁ ∪ Set.Ioc T₁ (T₁ + r) = Set.Ioc (0 : ℝ) (T₁ + r) :=
      Set.Ioc_union_Ioc_eq_Ioc hT₁ (by linarith [hr.1])
    have h1_int : IntegrableOn (fun s => K (T₁ + r - s) * u s) (Set.Ioc (0 : ℝ) T₁) :=
      hKa_Ioc.mono_set (Set.Ioc_subset_Ioc_right (by linarith [hr.1]))
    have h2_int : IntegrableOn (fun s => K (T₁ + r - s) * u s) (Set.Ioc T₁ (T₁ + r)) :=
      hKa_Ioc.mono_set (Set.Ioc_subset_Ioc_left hT₁)
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := T₁ + r)),
      Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := T₁)),
      Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := T₁) (b := T₁ + r)), ← hU]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le (le_refl T₁)) measurableSet_Ioc
      h1_int h2_int
  have hfirst : ∫ s in Set.Ioo (0 : ℝ) T₁, K (T₁ + r - s) * u s =
      ∑' n : ℕ, cosineCoeff (inputMap ρ α β γ hγ ctrlAtOne T₁ u₁) n *
        cosineMode n (bdryVal obsAtOne) * Real.exp (coupledEigenvalue ρ α β γ n * r) := by
    let F : ℕ → ℝ → ℝ := fun n s =>
      bdrySign ctrlAtOne * cosineMode n (bdryVal obsAtOne) * cosineMode n (bdryVal ctrlAtOne) *
        (Real.exp (coupledEigenvalue ρ α β γ n * (T₁ + r - s)) * u s)
    have hK_eq : Set.EqOn (fun s => K (T₁ + r - s) * u s)
        (fun s => ∑' n : ℕ, F n s) (Set.Ioo (0 : ℝ) T₁) := by
      intro s hs
      have hpos : 0 < T₁ + r - s := by linarith [hs.2, hr.1]
      simp only [K, ioKernel_def, hpos, ↓reduceIte, F, ← tsum_mul_left, ← tsum_mul_right]
      congr 1; ext n; ring
    have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Set.Ioo (0 : ℝ) T₁) := by
      intro n
      refine Integrable.mono' (hu_int1.const_mul (2 * Real.exp (M * (T₁ + T₂)))) ?_ ?_
      · refine AEStronglyMeasurable.const_mul ?_ _
        exact (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
          (hum.mono_measure (Measure.restrict_mono
            (Set.Ioo_subset_Ioo (le_refl 0) (le_add_of_nonneg_right hT₂))
            le_rfl)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hbs : |bdrySign ctrlAtOne| = 1 := abs_bdrySign ctrlAtOne
        have hpos : 0 ≤ T₁ + r - s := by linarith [hs.2, hr.1]
        have hbd_e : |cosineMode n (bdryVal obsAtOne) * cosineMode n (bdryVal ctrlAtOne)| ≤ 2 := by
          rw [abs_mul]
          calc |cosineMode n (bdryVal obsAtOne)| * |cosineMode n (bdryVal ctrlAtOne)|
              ≤ Real.sqrt 2 * Real.sqrt 2 :=
                mul_le_mul (abs_cosineMode_le _ _) (abs_cosineMode_le _ _)
                  (abs_nonneg _) (Real.sqrt_nonneg _)
            _ = 2 := Real.mul_self_sqrt zero_le_two
        have hexp_le : Real.exp (coupledEigenvalue ρ α β γ n * (T₁ + r - s)) ≤
            Real.exp (M * (T₁ + T₂)) := by
          apply Real.exp_le_exp.mpr
          have hlam : coupledEigenvalue ρ α β γ n ≤ M := by
            linarith [hM n, sq_nonneg ((n : ℝ) * Real.pi)]
          exact (mul_le_mul_of_nonneg_right hlam hpos).trans
            (mul_le_mul_of_nonneg_left (by linarith [hs.1, hr.2]) hM0)
        simp only [F, Real.norm_eq_abs, abs_mul, hbs, one_mul,
          abs_of_pos (Real.exp_pos _)]
        calc |cosineMode n (bdryVal obsAtOne)| * |cosineMode n (bdryVal ctrlAtOne)| *
              (Real.exp (coupledEigenvalue ρ α β γ n * (T₁ + r - s)) * |u s|)
            ≤ 2 * (Real.exp (M * (T₁ + T₂)) * |u s|) := by
              rw [← abs_mul]
              exact mul_le_mul hbd_e (mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _))
                (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) zero_le_two
          _ = 2 * Real.exp (M * (T₁ + T₂)) * |u s| := by ring
    have hF_sum : Summable fun n : ℕ => ∫ s in Set.Ioo (0 : ℝ) T₁, ‖F n s‖ := by
      have hexp_sum := summable_exp_eigenvalue ρ α β γ hr.1
      refine Summable.of_nonneg_of_le (fun _ =>
          setIntegral_nonneg measurableSet_Ioo fun _ _ => norm_nonneg _) (fun n => ?_)
        (hexp_sum.mul_left (2 * Real.exp (M * T₁) *
          ∫ s in Set.Ioo (0 : ℝ) T₁, |(u : ℝ → ℝ) s|))
      have hbd_pt : ∀ s ∈ Set.Ioo (0 : ℝ) T₁, ‖F n s‖ ≤
          (2 * Real.exp (M * T₁) * Real.exp (coupledEigenvalue ρ α β γ n * r)) *
            |(u : ℝ → ℝ) s| := fun s hs => by
        have hbs : |bdrySign ctrlAtOne| = 1 := abs_bdrySign ctrlAtOne
        have hbd_e : |cosineMode n (bdryVal obsAtOne) * cosineMode n (bdryVal ctrlAtOne)| ≤ 2 := by
          rw [abs_mul]
          calc |cosineMode n (bdryVal obsAtOne)| * |cosineMode n (bdryVal ctrlAtOne)|
              ≤ Real.sqrt 2 * Real.sqrt 2 :=
                mul_le_mul (abs_cosineMode_le _ _) (abs_cosineMode_le _ _)
                  (abs_nonneg _) (Real.sqrt_nonneg _)
            _ = 2 := Real.mul_self_sqrt zero_le_two
        have hexp_T₁ : Real.exp (coupledEigenvalue ρ α β γ n * (T₁ - s)) ≤
            Real.exp (M * T₁) := by
          apply Real.exp_le_exp.mpr
          have hlam : coupledEigenvalue ρ α β γ n ≤ M := by
            linarith [hM n, sq_nonneg ((n : ℝ) * Real.pi)]
          exact (mul_le_mul_of_nonneg_right hlam (by linarith [hs.2])).trans
            (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hM0)
        have hsplit_e : Real.exp (coupledEigenvalue ρ α β γ n * (T₁ + r - s)) =
            Real.exp (coupledEigenvalue ρ α β γ n * (T₁ - s)) *
              Real.exp (coupledEigenvalue ρ α β γ n * r) := by
          rw [← Real.exp_add]; congr 1; ring
        simp only [F, Real.norm_eq_abs, abs_mul, hbs, one_mul, abs_of_pos (Real.exp_pos _),
          hsplit_e]
        calc |cosineMode n _| * |cosineMode n _| *
              (Real.exp (coupledEigenvalue ρ α β γ n * (T₁ - s)) *
                Real.exp (coupledEigenvalue ρ α β γ n * r) * |u s|)
            ≤ 2 * (Real.exp (M * T₁) *
                Real.exp (coupledEigenvalue ρ α β γ n * r) * |u s|) := by
              rw [← abs_mul]
              exact mul_le_mul hbd_e (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hexp_T₁ (Real.exp_pos _).le) (abs_nonneg _))
                (by positivity) zero_le_two
          _ = (2 * Real.exp (M * T₁) * Real.exp (coupledEigenvalue ρ α β γ n * r)) * |u s| := by
              ring
      calc ∫ s in Set.Ioo (0 : ℝ) T₁, ‖F n s‖
          ≤ ∫ s in Set.Ioo (0 : ℝ) T₁,
              (2 * Real.exp (M * T₁) * Real.exp (coupledEigenvalue ρ α β γ n * r)) *
                |(u : ℝ → ℝ) s| :=
            setIntegral_mono_on (hF_int n).norm (hu_int1.const_mul _) measurableSet_Ioo hbd_pt
        _ = (2 * Real.exp (M * T₁) * Real.exp (coupledEigenvalue ρ α β γ n * r)) *
              ∫ s in Set.Ioo (0 : ℝ) T₁, |(u : ℝ → ℝ) s| := integral_const_mul _ _
        _ = 2 * Real.exp (M * T₁) * (∫ s in Set.Ioo (0 : ℝ) T₁, |(u : ℝ → ℝ) s|) *
              Real.exp (coupledEigenvalue ρ α β γ n * r) := by ring
    rw [setIntegral_congr_fun measurableSet_Ioo hK_eq,
      ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
    refine tsum_congr fun n => ?_
    rw [cosineCoeff_inputMap ρ α β γ hγ ctrlAtOne hT₁ u₁ n,
      ← setIntegral_Ioo_eq_interval_cwp hT₁]
    simp only [F, integral_const_mul]
    have hcongr : ∫ s in Set.Ioo (0 : ℝ) T₁,
        Real.exp (coupledEigenvalue ρ α β γ n * (T₁ + r - s)) * (u : ℝ → ℝ) s =
        Real.exp (coupledEigenvalue ρ α β γ n * r) *
          ∫ s in Set.Ioo (0 : ℝ) T₁,
            Real.exp (coupledEigenvalue ρ α β γ n * (T₁ - s)) * (u₁ : ℝ → ℝ) s := by
      rw [← integral_const_mul]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      have hsub_u1 := (restrictL2Time_coeFn_ae (le_add_of_nonneg_right hT₂) u).symm
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hsub_u1] with s hs hs_mem
      rw [hs hs_mem, ← mul_assoc, mul_comm (Real.exp (coupledEigenvalue ρ α β γ n * r)),
        ← Real.exp_add]
      congr 2; ring
    rw [hcongr]; ring
  have hsecond : ∫ s in Set.Ioo T₁ (T₁ + r), K (T₁ + r - s) * u s =
      ∫ s' in Set.Ioo (0 : ℝ) r, K (r - s') * u₂ s' := by
    have hsub_u2 : (fun s' => K (r - s') * (u : ℝ → ℝ) (T₁ + s')) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) r)] fun s' => K (r - s') * u₂ s' := by
      have hsub : Set.Ioo (0 : ℝ) r ⊆ Set.Ioo (0 : ℝ) T₂ :=
        Set.Ioo_subset_Ioo (le_refl 0) hr.2.le
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
        (shiftL2Time_coeFn_ae hT₁ hT₂ le_rfl u)] with s' hs'
      rw [hs']
    rw [setIntegral_Ioo_eq_interval_cwp (by linarith [hr.1] : T₁ ≤ T₁ + r)]
    have hshift := intervalIntegral.integral_comp_add_left
      (fun s => K (T₁ + r - s) * u s) T₁ (a := 0) (b := r)
    rw [add_zero] at hshift
    rw [← hshift]
    have heq_int : ∫ s' in (0 : ℝ)..r, K (T₁ + r - (T₁ + s')) * u (T₁ + s') =
        ∫ s' in Set.Ioo (0 : ℝ) r, K (r - s') * u (T₁ + s') := by
      rw [setIntegral_Ioo_eq_interval_cwp hr.1.le]
      congr 1; ext s'; ring_nf
    rw [heq_int]
    exact setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp hsub_u2)
  rw [hsplit, hfirst, hsecond]; ring

end Papers.arxiv_2309_00093

end
