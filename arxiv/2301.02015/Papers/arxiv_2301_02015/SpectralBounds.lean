module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatas Surgailis, "Scaling transition for
   singular linear random fields on $\mathbb{Z}^2$: spectral approach", arXiv:2301.02015,
   https://arxiv.org/abs/2301.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.02015/README.md.
-/

public import Papers.arxiv_2301_02015.LindebergCLT

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2301_02015.DirichletKernel
import Papers.arxiv_2301_02015.SpectralBridge

/-!
# Dirichlet $L^1$ Estimates and Spectral Criteria for `\eqref{LindX}`

Establishes $L^1([-\pi,\pi])$ bounds for Dirichlet sums $D_n(u)$ and power-weighted
$|u|^{-\upsilon/2} |D_n(u)|$, together with the $\ell^2$, bounded-spectral, and hyperbolic
spectral criteria verifying the Lindeberg condition `\eqref{LindX}` in Theorems 1–4.

## Main declarations
- `integral_norm_dirichletSum_Icc_pi_le`: $\int_{-\pi}^\pi \|D_n(v)\|\,\mathrm{d}v \le C \log(n+2)$.
- `integral_norm_dirichletSum_mul_rpow_le`:
  weighted $L^1([-\pi,\pi])$ bound for $\upsilon \in (-1, 1)$.
- `tendsto_linearWeightsSup_of_l2`: $\ell^2$ criterion for `\eqref{LindX}` when $H > (1+\gamma)/2$.
- `tendsto_linearWeightsSup_of_bdd_spectral`: bounded-spectral criterion for $H > 0$.
- `tendsto_linearWeightsSup_of_hyp`:
  hyperbolic criterion for $H > (\upsilon_1)_+/2 + \gamma (\upsilon_2)_+/2$.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: `\eqref{LindX}`, proofs of
  Theorems 1, 2, 3, and 4.

## Formalization notes
- None.
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

section DirichletL1Bounds

private lemma setIntegral_Icc_pi_even (f : ℝ → ℝ) (hf_even : ∀ u, f (-u) = f u) :
    ∫ u in Set.Icc (-Real.pi) Real.pi, f u = 2 * ∫ u in (0 : ℝ)..Real.pi, f u := by
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le Real.pi_pos.le]
  have hsplit : Set.Ioc (-Real.pi) Real.pi = Set.Ioc (-Real.pi) 0 ∪ Set.Ioc 0 Real.pi := by
    ext x; simp only [Set.mem_Ioc, Set.mem_union]
    exact ⟨fun ⟨h1, h2⟩ ↦ by
        rcases le_or_gt x 0 with hx | hx <;> [left; right] <;> exact ⟨‹_›, ‹_›⟩,
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans Real.pi_pos.le⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨by linarith [Real.pi_pos, h1], h2⟩)⟩
  have hpre1 : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ico 0 Real.pi = Set.Ioc (-Real.pi) 0 := by
    ext u; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hpre2 : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioc (-Real.pi) 0 = Set.Ico 0 Real.pi := by
    ext u; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  by_cases hf : IntegrableOn f (Set.Ioc 0 Real.pi) volume
  · have hf_neg : IntegrableOn f (Set.Ioc (-Real.pi) 0) volume := by
      have hm := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (f := f) (s := Set.Ico 0 Real.pi)
      rw [hpre1] at hm
      exact (hm.mpr (hf.congr_set_ae Ico_ae_eq_Ioc)).congr_fun
        (fun u _ ↦ hf_even u) measurableSet_Ioc
    have hleft : ∫ u in Set.Ioc (-Real.pi) 0, f u = ∫ u in Set.Ioc 0 Real.pi, f u := by
      have hm := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding f (Set.Ico 0 Real.pi)
      rw [hpre1] at hm
      calc ∫ u in Set.Ioc (-Real.pi) 0, f u = ∫ u in Set.Ioc (-Real.pi) 0, f (-u) :=
            setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ (hf_even u).symm
        _ = ∫ u in Set.Ico 0 Real.pi, f u := hm
        _ = ∫ u in Set.Ioc 0 Real.pi, f u :=
            setIntegral_congr_set (Ico_ae_eq_Ioc (μ := volume))
    rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hf_neg hf,
      hleft, two_mul]
  · have hf_neg : ¬ IntegrableOn f (Set.Ioc (-Real.pi) 0) volume := by
      intro hneg; apply hf
      have hm := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (f := f) (s := Set.Ioc (-Real.pi) 0)
      rw [hpre2] at hm
      exact ((hm.mpr hneg).congr_fun (fun u _ ↦ hf_even u) measurableSet_Ico).congr_set_ae
        (Ico_ae_eq_Ioc (μ := volume)).symm
    have hnot : ¬ IntegrableOn f (Set.Ioc (-Real.pi) Real.pi) volume := fun htot ↦
      hf (htot.mono_set (Set.Ioc_subset_Ioc_left (by linarith [Real.pi_pos])))
    rw [integral_undef hnot, integral_undef hf, mul_zero]

private lemma integrableOn_abs_rpow_Icc_pi {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun u : ℝ ↦ |u| ^ r) (Set.Icc (-Real.pi) Real.pi) volume := by
  have hpos : IntegrableOn (fun u : ℝ ↦ |u| ^ r) (Set.Ioc 0 Real.pi) volume := by
    have h0 := (intervalIntegral.intervalIntegrable_rpow' hr (a := 0) (b := Real.pi)).1
    exact h0.congr_fun (fun u hu ↦ by rw [abs_of_pos hu.1]) measurableSet_Ioc
  have hneg : IntegrableOn (fun u : ℝ ↦ |u| ^ r) (Set.Ioc (-Real.pi) 0) volume := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ico 0 Real.pi = Set.Ioc (-Real.pi) 0 := by
      ext u; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hm := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (f := fun u : ℝ ↦ |u| ^ r) (s := Set.Ico 0 Real.pi)
    rw [hpre] at hm
    exact (hm.mpr (hpos.congr_set_ae (Ico_ae_eq_Ioc (μ := volume)))).congr_fun
      (fun u _ ↦ abs_neg u ▸ rfl) measurableSet_Ioc
  have hsplit : Set.Ioc (-Real.pi) Real.pi = Set.Ioc (-Real.pi) 0 ∪ Set.Ioc 0 Real.pi := by
    ext x; simp only [Set.mem_Ioc, Set.mem_union]
    exact ⟨fun ⟨h1, h2⟩ ↦ by
        rcases le_or_gt x 0 with hx | hx
        · exact Or.inl ⟨h1, hx⟩
        · exact Or.inr ⟨hx, h2⟩,
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans Real.pi_pos.le⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨by linarith [Real.pi_pos, h1], h2⟩)⟩
  exact (hsplit ▸ hneg.union hpos).congr_set_ae (Ioc_ae_eq_Icc (μ := volume)).symm

/-- Logarithmic $L^1([-\pi, \pi])$ bound on Dirichlet sums:
$\int_{-\pi}^\pi |D_n(v)| \, \mathrm{d}v \le C \log(n + 2)$. -/
theorem integral_norm_dirichletSum_Icc_pi_le :
    ∃ C > 0, ∀ n : ℕ,
      ∫ v in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum n v‖ ≤ C * Real.log ((n : ℝ) + 2) := by
  refine ⟨4 * (Real.pi + 1), by positivity, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [dirichletSum_zero, norm_zero, integral_zero, Nat.cast_zero, zero_add]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  let maj : ℝ → ℝ := fun v ↦ (Real.pi + 1) * (n : ℝ) / (1 + (n : ℝ) * |v|)
  have hmaj_cont : Continuous maj := Continuous.div continuous_const
    (continuous_const.add (continuous_const.mul continuous_abs)) fun v ↦ by positivity
  have hle1 : ∫ v in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum n v‖ ≤
      ∫ v in Set.Icc (-Real.pi) Real.pi, maj v :=
    setIntegral_mono_on (continuous_norm_dirichletSum n).continuousOn.integrableOn_Icc
      hmaj_cont.continuousOn.integrableOn_Icc measurableSet_Icc
      fun v hv ↦ norm_dirichletSum_le_mul_div n hv
  have hsym := setIntegral_Icc_pi_even maj (fun u ↦ by simp [maj, abs_neg])
  have hcongr : ∫ v in (0 : ℝ)..Real.pi, maj v =
      ∫ v in (0 : ℝ)..Real.pi, (Real.pi + 1) * (n : ℝ) / (1 + (n : ℝ) * v) :=
    intervalIntegral.integral_congr fun v hv ↦ by
      rw [Set.uIcc_of_le Real.pi_pos.le] at hv; simp [maj, abs_of_nonneg hv.1]
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t : ℝ ↦ (Real.pi + 1) * Real.log (1 + (n : ℝ) * t))
        ((Real.pi + 1) * (n : ℝ) / (1 + (n : ℝ) * v)) v := fun v hv ↦ by
    rw [Set.uIcc_of_le Real.pi_pos.le] at hv
    have hden : 0 < 1 + (n : ℝ) * v := by nlinarith [hv.1]
    have hlog := HasDerivAt.log (((hasDerivAt_id' v).const_mul (n : ℝ)).const_add 1) hden.ne'
    simpa only [mul_one, mul_div_assoc'] using (hlog.const_mul (Real.pi + 1)).congr_deriv (by ring)
  have heval : ∫ v in (0 : ℝ)..Real.pi, (Real.pi + 1) * (n : ℝ) / (1 + (n : ℝ) * v) =
      (Real.pi + 1) * Real.log (1 + (n : ℝ) * Real.pi) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (ContinuousOn.intervalIntegrable
      (ContinuousOn.div continuousOn_const (continuousOn_const.add
        (continuousOn_const.mul continuousOn_id)) fun v hv ↦ by
        rw [Set.uIcc_of_le Real.pi_pos.le] at hv; nlinarith [hv.1]))]
    simp
  have hlog_bd : Real.log (1 + (n : ℝ) * Real.pi) ≤ 2 * Real.log ((n : ℝ) + 2) := by
    have hle := Real.log_le_log (by positivity)
      (by nlinarith [Real.pi_lt_four] : 1 + (n : ℝ) * Real.pi ≤ ((n : ℝ) + 2) ^ 2)
    rwa [Real.log_pow, Nat.cast_ofNat] at hle
  calc ∫ v in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum n v‖
      ≤ 2 * ((Real.pi + 1) * Real.log (1 + (n : ℝ) * Real.pi)) := by
        linarith [hle1, hsym, hcongr, heval]
    _ ≤ 4 * (Real.pi + 1) * Real.log ((n : ℝ) + 2) := by nlinarith [Real.pi_pos]

private lemma integrableOn_norm_dirichletSum_mul_rpow (n : ℕ) {v : ℝ} (hv2 : v < 1) :
    IntegrableOn (fun u : ℝ ↦ ‖dirichletSum n u‖ * |u| ^ (-v / 2))
      (Set.Icc (-Real.pi) Real.pi) volume := by
  have hint : IntegrableOn (fun u : ℝ ↦ |u| ^ (-v / 2)) (Set.Icc (-Real.pi) Real.pi) volume :=
    integrableOn_abs_rpow_Icc_pi (by linarith)
  exact hint.bdd_mul (continuous_norm_dirichletSum n).aestronglyMeasurable
    (.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_dirichletSum_le_nat n u)

/-- Weighted $L^1([-\pi, \pi])$ bound on Dirichlet sums for $\upsilon \in (-1, 1)$. -/
theorem integral_norm_dirichletSum_mul_rpow_le {v : ℝ} (_ : -1 < v) (hv2 : v < 1) :
    ∃ C > 0, ∀ n : ℕ,
      ∫ u in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum n u‖ * |u| ^ (-v / 2) ≤
        C * ((n : ℝ) ^ (max 0 (v / 2)) * Real.log ((n : ℝ) + 2)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := integral_norm_dirichletSum_Icc_pi_le
  by_cases hv0 : v ≤ 0
  · refine ⟨C₀ * Real.pi ^ (-v / 2), mul_pos hC₀_pos (Real.rpow_pos_of_pos Real.pi_pos _),
      fun n ↦ ?_⟩
    rw [max_eq_left (by linarith : v / 2 ≤ 0), Real.rpow_zero, one_mul]
    calc ∫ u in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum n u‖ * |u| ^ (-v / 2)
        ≤ ∫ u in Set.Icc (-Real.pi) Real.pi, Real.pi ^ (-v / 2) * ‖dirichletSum n u‖ :=
          setIntegral_mono_on (integrableOn_norm_dirichletSum_mul_rpow n hv2)
            ((continuous_norm_dirichletSum n).continuousOn.integrableOn_Icc.const_mul _)
            measurableSet_Icc fun u hu ↦ by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (abs_nonneg u) (abs_le.mpr hu) (by linarith)) (norm_nonneg _)
      _ = Real.pi ^ (-v / 2) * ∫ u in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum n u‖ :=
          integral_const_mul _ _
      _ ≤ C₀ * Real.pi ^ (-v / 2) * Real.log ((n : ℝ) + 2) := by
          nlinarith [hC₀ n, Real.rpow_nonneg Real.pi_pos.le (-v / 2)]
  · have hv_pos : 0 < v := lt_of_not_ge hv0
    have hden_pos : 0 < 1 - v / 2 := by linarith
    refine ⟨2 * ((1 - v / 2)⁻¹ + 2 * Real.pi),
      mul_pos (by positivity) (add_pos (inv_pos.mpr hden_pos) (by positivity)), fun n ↦ ?_⟩
    rw [max_eq_right (by linarith : 0 ≤ v / 2)]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [dirichletSum_zero, norm_zero, zero_mul, integral_zero, Nat.cast_zero]
      exact mul_nonneg (by positivity)
        (mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.log_nonneg (by norm_num)))
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hint_interval : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ Real.pi →
        IntervalIntegrable (fun u : ℝ ↦ ‖dirichletSum n u‖ * u ^ (-v / 2)) volume a b :=
      fun a b ha hab hbpi ↦
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
          (((integrableOn_norm_dirichletSum_mul_rpow n hv2).mono_set
            (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc
              (by linarith [Real.pi_pos, ha]) hbpi))).congr_fun
            (fun u hu ↦ by dsimp only; rw [abs_of_pos (lt_of_le_of_lt ha hu.1)]) measurableSet_Ioc)
    have hfold : ∫ u in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum n u‖ * |u| ^ (-v / 2) =
        2 * ∫ u in (0 : ℝ)..Real.pi, ‖dirichletSum n u‖ * u ^ (-v / 2) := by
      rw [setIntegral_Icc_pi_even _ fun u ↦ by
        rw [← dirichletSum_conj, RingHomIsometric.norm_map, abs_neg]]
      congr 1; exact intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le Real.pi_pos.le] at hu; rw [abs_of_nonneg hu.1]
    let c : ℝ := (n : ℝ)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hn_pos
    have hc_le_pi : c ≤ Real.pi :=
      (inv_le_one_of_one_le₀ hn1).trans (by linarith [Real.pi_gt_three])
    have hlog_ge_one : 1 ≤ Real.log ((n : ℝ) + 2) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
        (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ (n : ℝ) + 2)
    have hpart1 : ∫ u in (0 : ℝ)..c, ‖dirichletSum n u‖ * u ^ (-v / 2) ≤
        (1 - v / 2)⁻¹ * ((n : ℝ) ^ (v / 2) * Real.log ((n : ℝ) + 2)) := by
      have hmono := intervalIntegral.integral_mono_on hc_pos.le
        (hint_interval 0 c le_rfl hc_pos.le hc_le_pi)
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -v / 2)).const_mul (n : ℝ))
        fun u hu ↦ mul_le_mul_of_nonneg_right (norm_dirichletSum_le_nat n u)
          (Real.rpow_nonneg hu.1 _)
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : -1 < -v / 2)),
        Real.zero_rpow (by linarith : -v / 2 + 1 ≠ 0), sub_zero] at hmono
      have hcn : c ^ (-v / 2 + 1) = (n : ℝ) ^ (v / 2 - 1) := by
        dsimp only [c]; rw [← Real.rpow_neg_one, ← Real.rpow_mul hn_pos.le]; congr 1; ring
      have hmul_pow : (n : ℝ) ^ (v / 2 - 1) * (n : ℝ) = (n : ℝ) ^ (v / 2) := by
        conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hpow_eq : (n : ℝ) * (c ^ (-v / 2 + 1) / (-v / 2 + 1)) =
          (1 - v / 2)⁻¹ * (n : ℝ) ^ (v / 2) := by
        rw [hcn, div_eq_mul_inv, mul_left_comm, ← mul_assoc, hmul_pow,
          show -v / 2 + 1 = 1 - v / 2 by ring, mul_comm]
      rw [hpow_eq] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (Real.rpow_nonneg hn_pos.le _) hlog_ge_one)
        (inv_nonneg.mpr hden_pos.le))
    have hpart2 : ∫ u in c..Real.pi, ‖dirichletSum n u‖ * u ^ (-v / 2) ≤
        2 * Real.pi * ((n : ℝ) ^ (v / 2) * Real.log ((n : ℝ) + 2)) := by
      have hint_inv : IntervalIntegrable (fun u : ℝ ↦ (Real.pi * (n : ℝ) ^ (v / 2)) * u⁻¹)
          volume c Real.pi :=
        ((ContinuousOn.inv₀ continuousOn_id fun u hu ↦ by
          rw [Set.uIcc_of_le hc_le_pi] at hu
          exact (lt_of_lt_of_le hc_pos hu.1).ne').intervalIntegrable).const_mul _
      have hmono := intervalIntegral.integral_mono_on hc_le_pi
        (hint_interval c Real.pi hc_pos.le hc_le_pi le_rfl) hint_inv fun u hu ↦ by
          have hu_pos : 0 < u := lt_of_lt_of_le hc_pos hu.1
          have hD : ‖dirichletSum n u‖ ≤ Real.pi / u := by
            simpa [abs_of_pos hu_pos] using
              norm_dirichletSum_le_pi_div n ⟨by linarith [Real.pi_pos], hu.2⟩ hu_pos.ne'
          have hrpow : u ^ (-v / 2) ≤ (n : ℝ) ^ (v / 2) := by
            have hinv : c ^ (-v / 2) = (n : ℝ) ^ (v / 2) := by
              dsimp only [c]; rw [← Real.rpow_neg_one, ← Real.rpow_mul hn_pos.le]; congr 1; ring
            rw [← hinv]; exact Real.rpow_le_rpow_of_nonpos hc_pos hu.1 (by linarith)
          calc ‖dirichletSum n u‖ * u ^ (-v / 2) ≤ (Real.pi / u) * (n : ℝ) ^ (v / 2) :=
                mul_le_mul hD hrpow (Real.rpow_nonneg hu_pos.le _)
                  (div_nonneg Real.pi_pos.le hu_pos.le)
            _ = (Real.pi * (n : ℝ) ^ (v / 2)) * u⁻¹ := by ring
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hc_pos Real.pi_pos] at hmono
      have hlog_div : Real.log (Real.pi / c) ≤ 2 * Real.log ((n : ℝ) + 2) := by
        rw [show Real.pi / c = Real.pi * n by simp [c, div_inv_eq_mul]]
        have hle := Real.log_le_log (mul_pos Real.pi_pos hn_pos)
          (by nlinarith [Real.pi_lt_four] : Real.pi * n ≤ ((n : ℝ) + 2) ^ 2)
        rwa [Real.log_pow, Nat.cast_ofNat] at hle
      calc ∫ u in c..Real.pi, ‖dirichletSum n u‖ * u ^ (-v / 2)
          ≤ Real.pi * (n : ℝ) ^ (v / 2) * Real.log (Real.pi / c) := hmono
        _ ≤ Real.pi * (n : ℝ) ^ (v / 2) * (2 * Real.log ((n : ℝ) + 2)) := by gcongr
        _ = 2 * Real.pi * ((n : ℝ) ^ (v / 2) * Real.log ((n : ℝ) + 2)) := by ring
    rw [hfold, ← intervalIntegral.integral_add_adjacent_intervals
      (hint_interval 0 c le_rfl hc_pos.le hc_le_pi)
      (hint_interval c Real.pi hc_pos.le hc_le_pi le_rfl)]
    linarith

end DirichletL1Bounds

section SpectralCriteria

private lemma rectIndexSet_card_le (b₁ b₂ : ℝ) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    ((rectIndexSet b₁ b₂).card : ℝ) ≤ b₁ * b₂ := by
  rw [rectIndexSet_def, Finset.card_product, Nat.cast_mul]
  have h1D : ∀ b : ℝ, 0 ≤ b → ((intInterval1To b).card : ℝ) ≤ b := fun b hb ↦ by
    rw [intInterval1To_def, Int.card_Icc]
    have hsub : (⌊b⌋ + 1 - 1).toNat = ⌊b⌋.toNat := by congr 1; ring
    have hcast : ((⌊b⌋.toNat : ℕ) : ℝ) = (⌊b⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hb)
    rw [hsub]
    exact hcast ▸ Int.floor_le b
  exact mul_le_mul (h1D b₁ hb₁) (h1D b₂ hb₂) (Nat.cast_nonneg _) hb₁

/-- Sufficient $\ell^2$ criterion for `\eqref{LindX}` when $H > (1 + \gamma)/2$. -/
theorem tendsto_linearWeightsSup_of_l2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (X : LinearRandomField2D P) {gamma H : ℝ}
    (_ : 0 < gamma) (hH : (1 + gamma) / 2 < H) {d : ℝ → ℝ}
    (hd : ∀ᶠ lam in atTop, lam ^ H ≤ d lam) (x : PosQuad) :
    Tendsto (fun lam ↦ (d lam)⁻¹ * LinearWeightsSup X.a lam gamma x) atTop (𝓝 0) := by
  let C : ℝ := Real.sqrt (x.1.1 * x.1.2) * Real.sqrt (∑' s : ℤ × ℤ, X.a s ^ 2)
  have hbound : ∀ᶠ lam : ℝ in atTop,
      ‖(d lam)⁻¹ * LinearWeightsSup X.a lam gamma x‖ ≤ C * lam ^ ((1 + gamma) / 2 - H) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hd] with lam hlam hd_lam
    have hlam_H : 0 < lam ^ H := Real.rpow_pos_of_pos hlam H
    have hd_pos : 0 < d lam := lt_of_lt_of_le hlam_H hd_lam
    have hL_nn : 0 ≤ LinearWeightsSup X.a lam gamma x :=
      linearWeightsSup_nonneg X.summable_a_sq lam gamma x
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hd_pos.le) hL_nn)]
    have hL_le : LinearWeightsSup X.a lam gamma x ≤ C * lam ^ ((1 + gamma) / 2) := by
      rw [linearWeightsSup_def]
      refine ciSup_le fun u ↦ (abs_sum_rectIndexSet_a_le_cs X.a X.summable_a_sq _ _ u).trans ?_
      have hcard := rectIndexSet_card_le (lam * x.1.1) (lam ^ gamma * x.1.2)
        (mul_pos hlam x.2.1).le (mul_pos (Real.rpow_pos_of_pos hlam gamma) x.2.2).le
      rw [show (lam * x.1.1) * (lam ^ gamma * x.1.2) = (x.1.1 * x.1.2) * lam ^ (1 + gamma) by
        rw [Real.rpow_add hlam, Real.rpow_one]; ring] at hcard
      have hsqrt : Real.sqrt ((rectIndexSet (lam * x.1.1) (lam ^ gamma * x.1.2)).card : ℝ) ≤
          Real.sqrt (x.1.1 * x.1.2) * lam ^ ((1 + gamma) / 2) := by
        refine (Real.sqrt_le_sqrt hcard).trans_eq ?_
        rw [Real.sqrt_mul (mul_pos x.2.1 x.2.2).le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hlam.le, mul_one_div]
      exact (mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)).trans_eq
        (by dsimp only [C]; ring)
    calc (d lam)⁻¹ * LinearWeightsSup X.a lam gamma x
        ≤ lam ^ (-H) * (C * lam ^ ((1 + gamma) / 2)) := by
          refine mul_le_mul ?_ hL_le hL_nn (Real.rpow_nonneg hlam.le _)
          rw [Real.rpow_neg hlam.le]; exact (inv_le_inv₀ hd_pos hlam_H).mpr hd_lam
      _ = C * (lam ^ (-H) * lam ^ ((1 + gamma) / 2)) := by ring
      _ = C * lam ^ ((1 + gamma) / 2 - H) := by
          rw [← Real.rpow_add hlam, neg_add_eq_sub]
  have hrpow0 : Tendsto (fun lam : ℝ ↦ C * lam ^ ((1 + gamma) / 2 - H)) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (sub_pos.mpr hH)).const_mul C
    rw [mul_zero] at h1
    exact h1.congr fun lam ↦ by rw [neg_sub]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hrpow0 (.of_forall fun _ ↦ norm_nonneg _) hbound)

private lemma tendsto_rpow_log_prod_div {a₁ a₂ gamma H : ℝ} (hgamma : 0 < gamma)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hH : a₁ + gamma * a₂ < H)
    {x : PosQuad} {C : ℝ} (hC : 0 ≤ C) {d : ℝ → ℝ} (hd : ∀ᶠ lam in atTop, lam ^ H ≤ d lam)
    {f : ℝ → ℝ} (hf_nn : ∀ᶠ lam in atTop, 0 ≤ f lam)
    (hf_le : ∀ᶠ lam in atTop,
      f lam ≤ C * ((⌊lam * x.1.1⌋.toNat : ℝ) ^ a₁ *
          Real.log ((⌊lam * x.1.1⌋.toNat : ℝ) + 2)) *
        ((⌊lam ^ gamma * x.1.2⌋.toNat : ℝ) ^ a₂ *
          Real.log ((⌊lam ^ gamma * x.1.2⌋.toNat : ℝ) + 2))) :
    Tendsto (fun lam ↦ (d lam)⁻¹ * f lam) atTop (𝓝 0) := by
  let δ : ℝ := (H - (a₁ + gamma * a₂)) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hH)
  let C' : ℝ := C * x.1.1 ^ a₁ * x.1.2 ^ a₂
  have hlog_div : Tendsto (fun t : ℝ ↦ Real.log t * t ^ (-δ)) atTop (𝓝 0) := by
    refine ((isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.rpow_neg ht.le, div_eq_mul_inv]
  have hfac1 : Tendsto (fun lam : ℝ ↦
      (Real.log (x.1.1 + 2) + Real.log lam) * lam ^ (-δ)) atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop hδ).const_mul (Real.log (x.1.1 + 2))).add hlog_div
    rw [mul_zero, add_zero] at h1
    exact h1.congr fun lam ↦ by ring
  have hfac2 : Tendsto (fun lam : ℝ ↦
      (Real.log (x.1.2 + 2) + gamma * Real.log lam) * lam ^ (-δ)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun lam : ℝ ↦ Real.log lam * lam ^ (-δ)) atTop (𝓝 0) := hlog_div
    have h1 := ((tendsto_rpow_neg_atTop hδ).const_mul (Real.log (x.1.2 + 2))).add
      (h2.const_mul gamma)
    rw [mul_zero, mul_zero, add_zero] at h1
    exact h1.congr fun lam ↦ by ring
  have h_ev1 : ∀ᶠ lam : ℝ in atTop, 1 ≤ lam := eventually_ge_atTop 1
  have h_ev2 : ∀ᶠ lam : ℝ in atTop, 1 ≤ lam * x.1.1 := by
    filter_upwards [eventually_ge_atTop (1 / x.1.1)] with lam hlam
    exact (div_le_iff₀ x.2.1).mp hlam |>.trans_eq (by ring)
  have h_ev3 : ∀ᶠ lam : ℝ in atTop, 1 ≤ lam ^ gamma * x.1.2 := by
    filter_upwards [(tendsto_rpow_atTop hgamma).eventually (eventually_ge_atTop (1 / x.1.2))] with
      lam hlam
    exact (div_le_iff₀ x.2.2).mp hlam |>.trans_eq (by ring)
  have hbound : ∀ᶠ lam : ℝ in atTop,
      ‖(d lam)⁻¹ * f lam‖ ≤ C' * ((Real.log (x.1.1 + 2) + Real.log lam) * lam ^ (-δ)) *
        ((Real.log (x.1.2 + 2) + gamma * Real.log lam) * lam ^ (-δ)) := by
    filter_upwards [hd, hf_nn, hf_le, h_ev1, h_ev2, h_ev3] with
      lam hd_lam hfnn hfle h1 h2 h3
    have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one h1
    have hlam_H : 0 < lam ^ H := Real.rpow_pos_of_pos hlam H
    have hd_pos : 0 < d lam := lt_of_lt_of_le hlam_H hd_lam
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hd_pos.le) hfnn)]
    let n₁ := ⌊lam * x.1.1⌋.toNat
    let n₂ := ⌊lam ^ gamma * x.1.2⌋.toNat
    have hn₁_le : (n₁ : ℝ) ≤ lam * x.1.1 := by
      have hnn : 0 ≤ ⌊lam * x.1.1⌋ := Int.floor_nonneg.mpr (by linarith)
      exact_mod_cast (Int.toNat_of_nonneg hnn).symm ▸ Int.floor_le _
    have hn₂_le : (n₂ : ℝ) ≤ lam ^ gamma * x.1.2 := by
      have hnn : 0 ≤ ⌊lam ^ gamma * x.1.2⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg (Real.rpow_nonneg hlam.le _) x.2.2.le)
      exact_mod_cast (Int.toNat_of_nonneg hnn).symm ▸ Int.floor_le _
    have hp1 : (n₁ : ℝ) ^ a₁ ≤ x.1.1 ^ a₁ * lam ^ a₁ := by
      calc (n₁ : ℝ) ^ a₁ ≤ (lam * x.1.1) ^ a₁ := Real.rpow_le_rpow (Nat.cast_nonneg _) hn₁_le ha₁
        _ = x.1.1 ^ a₁ * lam ^ a₁ := by rw [Real.mul_rpow hlam.le x.2.1.le, mul_comm]
    have hp2 : (n₂ : ℝ) ^ a₂ ≤ x.1.2 ^ a₂ * lam ^ (gamma * a₂) := by
      calc (n₂ : ℝ) ^ a₂ ≤ (lam ^ gamma * x.1.2) ^ a₂ :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hn₂_le ha₂
        _ = x.1.2 ^ a₂ * lam ^ (gamma * a₂) := by
            rw [Real.mul_rpow (Real.rpow_nonneg hlam.le _) x.2.2.le,
              ← Real.rpow_mul hlam.le, mul_comm]
    have hl1 : Real.log ((n₁ : ℝ) + 2) ≤ Real.log (x.1.1 + 2) + Real.log lam := by
      have harg : (n₁ : ℝ) + 2 ≤ (x.1.1 + 2) * lam := by nlinarith
      calc Real.log ((n₁ : ℝ) + 2) ≤ Real.log ((x.1.1 + 2) * lam) :=
            Real.log_le_log (by positivity) harg
        _ = Real.log (x.1.1 + 2) + Real.log lam :=
            Real.log_mul (by linarith [x.2.1]) hlam.ne'
    have hl2 : Real.log ((n₂ : ℝ) + 2) ≤ Real.log (x.1.2 + 2) + gamma * Real.log lam := by
      have hgam_ge : 1 ≤ lam ^ gamma := Real.one_le_rpow h1 hgamma.le
      have harg : (n₂ : ℝ) + 2 ≤ (x.1.2 + 2) * lam ^ gamma := by nlinarith
      calc Real.log ((n₂ : ℝ) + 2) ≤ Real.log ((x.1.2 + 2) * lam ^ gamma) :=
            Real.log_le_log (by positivity) harg
        _ = Real.log (x.1.2 + 2) + Real.log (lam ^ gamma) :=
            Real.log_mul (by linarith [x.2.2]) (Real.rpow_pos_of_pos hlam gamma).ne'
        _ = Real.log (x.1.2 + 2) + gamma * Real.log lam := by rw [Real.log_rpow hlam]
    have hlog1_nn : 0 ≤ Real.log ((n₁ : ℝ) + 2) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg n₁ : (0 : ℝ) ≤ n₁)])
    have hlog2_nn : 0 ≤ Real.log ((n₂ : ℝ) + 2) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg n₂ : (0 : ℝ) ≤ n₂)])
    have hfac_nn1 : 0 ≤ (n₁ : ℝ) ^ a₁ * Real.log ((n₁ : ℝ) + 2) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlog1_nn
    have hfac_nn2 : 0 ≤ (n₂ : ℝ) ^ a₂ * Real.log ((n₂ : ℝ) + 2) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlog2_nn
    have hmul_1 : (n₁ : ℝ) ^ a₁ * Real.log ((n₁ : ℝ) + 2) ≤
        x.1.1 ^ a₁ * lam ^ a₁ * (Real.log (x.1.1 + 2) + Real.log lam) :=
      mul_le_mul hp1 hl1 hlog1_nn
        (mul_nonneg (Real.rpow_nonneg x.2.1.le _) (Real.rpow_nonneg hlam.le _))
    have hmul_2 : (n₂ : ℝ) ^ a₂ * Real.log ((n₂ : ℝ) + 2) ≤
        x.1.2 ^ a₂ * lam ^ (gamma * a₂) * (Real.log (x.1.2 + 2) + gamma * Real.log lam) :=
      mul_le_mul hp2 hl2 hlog2_nn
        (mul_nonneg (Real.rpow_nonneg x.2.2.le _) (Real.rpow_nonneg hlam.le _))
    have hprod_le : C * ((n₁ : ℝ) ^ a₁ * Real.log ((n₁ : ℝ) + 2)) *
          ((n₂ : ℝ) ^ a₂ * Real.log ((n₂ : ℝ) + 2)) ≤
        C * (x.1.1 ^ a₁ * lam ^ a₁ * (Real.log (x.1.1 + 2) + Real.log lam)) *
          (x.1.2 ^ a₂ * lam ^ (gamma * a₂) * (Real.log (x.1.2 + 2) + gamma * Real.log lam)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmul_1 hC) hmul_2 hfac_nn2
        (mul_nonneg hC (hfac_nn1.trans hmul_1))
    have hd_inv : (d lam)⁻¹ ≤ lam ^ (-H) := by
      rw [Real.rpow_neg hlam.le]; exact (inv_le_inv₀ hd_pos hlam_H).mpr hd_lam
    have hprod_pow : lam ^ (-H) * lam ^ a₁ * lam ^ (gamma * a₂) = lam ^ (-δ) * lam ^ (-δ) := by
      rw [← Real.rpow_add hlam, ← Real.rpow_add hlam, ← Real.rpow_add hlam]
      congr 1; dsimp only [δ]; ring
    calc (d lam)⁻¹ * f lam
        ≤ lam ^ (-H) * (C * ((n₁ : ℝ) ^ a₁ * Real.log ((n₁ : ℝ) + 2)) *
            ((n₂ : ℝ) ^ a₂ * Real.log ((n₂ : ℝ) + 2))) :=
          mul_le_mul hd_inv hfle hfnn (Real.rpow_nonneg hlam.le _)
      _ ≤ lam ^ (-H) * (C * (x.1.1 ^ a₁ * lam ^ a₁ * (Real.log (x.1.1 + 2) + Real.log lam)) *
            (x.1.2 ^ a₂ * lam ^ (gamma * a₂) * (Real.log (x.1.2 + 2) + gamma * Real.log lam))) :=
          mul_le_mul_of_nonneg_left hprod_le (Real.rpow_nonneg hlam.le _)
      _ = C' * ((Real.log (x.1.1 + 2) + Real.log lam) * lam ^ (-δ)) *
            ((Real.log (x.1.2 + 2) + gamma * Real.log lam) * lam ^ (-δ)) := by
          calc _ = C * x.1.1 ^ a₁ * x.1.2 ^ a₂ *
                  (lam ^ (-H) * lam ^ a₁ * lam ^ (gamma * a₂)) *
                  (Real.log (x.1.1 + 2) + Real.log lam) *
                  (Real.log (x.1.2 + 2) + gamma * Real.log lam) := by ring
            _ = _ := by rw [hprod_pow]; ring
  have hlim_rhs : Tendsto (fun lam : ℝ ↦
      C' * ((Real.log (x.1.1 + 2) + Real.log lam) * lam ^ (-δ)) *
        ((Real.log (x.1.2 + 2) + gamma * Real.log lam) * lam ^ (-δ))) atTop (𝓝 0) := by
    simpa [mul_zero] using ((hfac1.const_mul C').mul hfac2)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim_rhs (.of_forall fun _ ↦ norm_nonneg _) hbound)

/-- Sufficient criterion for `\eqref{LindX}` when the spectral density is essentially bounded
on $\Pi^2$ and $H > 0$. -/
theorem tendsto_linearWeightsSup_of_bdd_spectral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (X : LinearRandomField2D P) {gamma H M : ℝ} (hgamma : 0 < gamma)
    (hH : 0 < H) (hf_bdd : ∀ᵐ v ∂volume.restrict piBox, X.f v ≤ M) {d : ℝ → ℝ}
    (hd : ∀ᶠ lam in atTop, lam ^ H ≤ d lam) (x : PosQuad) :
    Tendsto (fun lam ↦ (d lam)⁻¹ * LinearWeightsSup X.a lam gamma x) atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := integral_norm_dirichletSum_Icc_pi_le
  let M' := max M 0
  let C : ℝ := (Real.sqrt 2 * Real.pi)⁻¹ * Real.sqrt M' * C₀ * C₀
  refine tendsto_rpow_log_prod_div (x := x) (C := C) hgamma le_rfl le_rfl (by simpa using hH)
    (by positivity) hd
    (.of_forall fun lam ↦ linearWeightsSup_nonneg X.summable_a_sq lam gamma x) ?_
  refine .of_forall fun lam ↦ ?_
  rw [linearWeightsSup_def]
  refine ciSup_le fun u ↦ ?_
  let n₁ := ⌊lam * x.1.1⌋.toNat
  let n₂ := ⌊lam ^ gamma * x.1.2⌋.toNat
  have hint_L := integrableOn_dirichlet_prod_sqrt X.nonneg_f X.integrable_f n₁ n₂
  have hint_R : IntegrableOn (fun v : ℝ × ℝ ↦
      Real.sqrt M' * (‖dirichletSum n₁ v.1‖ * ‖dirichletSum n₂ v.2‖)) piBox volume := by
    have h1 : IntegrableOn (fun v₁ : ℝ ↦ ‖dirichletSum n₁ v₁‖)
        (Set.Icc (-Real.pi) Real.pi) volume :=
      (continuous_norm_dirichletSum n₁).continuousOn.integrableOn_Icc
    have h2 : IntegrableOn (fun v₂ : ℝ ↦ ‖dirichletSum n₂ v₂‖)
        (Set.Icc (-Real.pi) Real.pi) volume :=
      (continuous_norm_dirichletSum n₂).continuousOn.integrableOn_Icc
    have hm : Integrable (fun v : ℝ × ℝ ↦ ‖dirichletSum n₁ v.1‖ * ‖dirichletSum n₂ v.2‖)
        (volume.restrict piBox) := by
      rw [piBox_def, Measure.volume_eq_prod,
        ← Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))]
      exact h1.mul_prod h2
    exact hm.const_mul _
  have hmono : ∫ v in piBox, ‖dirichletSum n₁ v.1‖ * ‖dirichletSum n₂ v.2‖ * Real.sqrt (X.f v) ≤
      Real.sqrt M' * ((∫ v₁ in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum n₁ v₁‖) *
        (∫ v₂ in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum n₂ v₂‖)) := by
    have h1 : ∫ v in piBox, ‖dirichletSum n₁ v.1‖ * ‖dirichletSum n₂ v.2‖ * Real.sqrt (X.f v) ≤
        ∫ v in piBox, Real.sqrt M' * (‖dirichletSum n₁ v.1‖ * ‖dirichletSum n₂ v.2‖) := by
      refine integral_mono_ae hint_L hint_R ?_
      filter_upwards [hf_bdd] with v hv
      have hsq : Real.sqrt (X.f v) ≤ Real.sqrt M' := Real.sqrt_le_sqrt (hv.trans (le_max_left _ _))
      nlinarith [mul_nonneg (norm_nonneg (dirichletSum n₁ v.1)) (norm_nonneg (dirichletSum n₂ v.2))]
    have hprod_eq : ∫ v in piBox, ‖dirichletSum n₁ v.1‖ * ‖dirichletSum n₂ v.2‖ =
        (∫ v₁ in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum n₁ v₁‖) *
          (∫ v₂ in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum n₂ v₂‖) := by
      rw [piBox_def, Measure.volume_eq_prod]
      exact setIntegral_prod_mul (fun v₁ ↦ ‖dirichletSum n₁ v₁‖)
        (fun v₂ ↦ ‖dirichletSum n₂ v₂‖) (Set.Icc (-Real.pi) Real.pi) (Set.Icc (-Real.pi) Real.pi)
    rw [integral_const_mul, hprod_eq] at h1
    exact h1
  have hI₁_nn : 0 ≤ ∫ v₁ in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum n₁ v₁‖ :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
  have hI₂_nn : 0 ≤ ∫ v₂ in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum n₂ v₂‖ :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
  calc |∑ t ∈ rectIndexSet (lam * x.1.1) (lam ^ gamma * x.1.2), X.a (t - u)|
      ≤ (Real.sqrt 2 * Real.pi)⁻¹ * ∫ v in piBox,
          ‖dirichletSum n₁ v.1‖ * ‖dirichletSum n₂ v.2‖ * Real.sqrt (X.f v) :=
        abs_sum_rectIndexSet_a_le_spectral X _ _ u
    _ ≤ (Real.sqrt 2 * Real.pi)⁻¹ *
          (Real.sqrt M' * ((C₀ * Real.log ((n₁ : ℝ) + 2)) * (C₀ * Real.log ((n₂ : ℝ) + 2)))) := by
        refine mul_le_mul_of_nonneg_left (hmono.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul (hC₀ n₁) (hC₀ n₂) hI₂_nn (hI₁_nn.trans (hC₀ n₁)))
          (Real.sqrt_nonneg _))) (inv_nonneg.mpr (by positivity))
    _ = C * ((n₁ : ℝ) ^ (0 : ℝ) * Real.log ((n₁ : ℝ) + 2)) *
          ((n₂ : ℝ) ^ (0 : ℝ) * Real.log ((n₂ : ℝ) + 2)) := by
        simp [C, Real.rpow_zero]; ring

/-- Sufficient criterion for `\eqref{LindX}` under hyperbolic-type spectral bounds
$f(\mathbf{v}) \le M |v_1|^{-\upsilon_1} |v_2|^{-\upsilon_2}$ with
$\upsilon_1, \upsilon_2 \in (-1, 1)$. -/
theorem tendsto_linearWeightsSup_of_hyp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (X : LinearRandomField2D P) {gamma H v₁ v₂ M : ℝ} (hgamma : 0 < gamma)
    (hv₁_gt : -1 < v₁) (hv₁_lt : v₁ < 1) (hv₂_gt : -1 < v₂) (hv₂_lt : v₂ < 1)
    (hf_bdd : ∀ᵐ v ∂volume.restrict piBox, X.f v ≤ M * |v.1| ^ (-v₁) * |v.2| ^ (-v₂))
    (hH : max 0 (v₁ / 2) + gamma * max 0 (v₂ / 2) < H) {d : ℝ → ℝ}
    (hd : ∀ᶠ lam in atTop, lam ^ H ≤ d lam) (x : PosQuad) :
    Tendsto (fun lam ↦ (d lam)⁻¹ * LinearWeightsSup X.a lam gamma x) atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := integral_norm_dirichletSum_mul_rpow_le hv₁_gt hv₁_lt
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := integral_norm_dirichletSum_mul_rpow_le hv₂_gt hv₂_lt
  let M' := max M 0
  let C : ℝ := (Real.sqrt 2 * Real.pi)⁻¹ * Real.sqrt M' * C₁ * C₂
  refine tendsto_rpow_log_prod_div (x := x) (C := C) hgamma (le_max_left _ _) (le_max_left _ _) hH
    (by positivity) hd
    (.of_forall fun lam ↦ linearWeightsSup_nonneg X.summable_a_sq lam gamma x) ?_
  refine .of_forall fun lam ↦ ?_
  rw [linearWeightsSup_def]
  refine ciSup_le fun u ↦ ?_
  let n₁ := ⌊lam * x.1.1⌋.toNat
  let n₂ := ⌊lam ^ gamma * x.1.2⌋.toNat
  have hint_L := integrableOn_dirichlet_prod_sqrt X.nonneg_f X.integrable_f n₁ n₂
  have hint_R : IntegrableOn (fun v : ℝ × ℝ ↦
      Real.sqrt M' * ((‖dirichletSum n₁ v.1‖ * |v.1| ^ (-v₁ / 2)) *
        (‖dirichletSum n₂ v.2‖ * |v.2| ^ (-v₂ / 2)))) piBox volume := by
    have h1 := integrableOn_norm_dirichletSum_mul_rpow n₁ hv₁_lt
    have h2 := integrableOn_norm_dirichletSum_mul_rpow n₂ hv₂_lt
    have hm : Integrable (fun v : ℝ × ℝ ↦ (‖dirichletSum n₁ v.1‖ * |v.1| ^ (-v₁ / 2)) *
        (‖dirichletSum n₂ v.2‖ * |v.2| ^ (-v₂ / 2))) (volume.restrict piBox) := by
      rw [piBox_def, Measure.volume_eq_prod,
        ← Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))]
      exact h1.mul_prod h2
    exact hm.const_mul _
  have hmono : ∫ v in piBox, ‖dirichletSum n₁ v.1‖ * ‖dirichletSum n₂ v.2‖ * Real.sqrt (X.f v) ≤
      Real.sqrt M' *
        ((∫ u₁ in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum n₁ u₁‖ * |u₁| ^ (-v₁ / 2)) *
        (∫ u₂ in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum n₂ u₂‖ * |u₂| ^ (-v₂ / 2))) := by
    have h1 : ∫ v in piBox, ‖dirichletSum n₁ v.1‖ * ‖dirichletSum n₂ v.2‖ * Real.sqrt (X.f v) ≤
        ∫ v in piBox, Real.sqrt M' * ((‖dirichletSum n₁ v.1‖ * |v.1| ^ (-v₁ / 2)) *
          (‖dirichletSum n₂ v.2‖ * |v.2| ^ (-v₂ / 2))) := by
      refine integral_mono_ae hint_L hint_R ?_
      filter_upwards [hf_bdd] with v hv
      have hsq : Real.sqrt (X.f v) ≤ Real.sqrt M' * |v.1| ^ (-v₁ / 2) * |v.2| ^ (-v₂ / 2) := by
        have hle : X.f v ≤ M' * |v.1| ^ (-v₁) * |v.2| ^ (-v₂) := by
          refine hv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _))
        calc Real.sqrt (X.f v) ≤ Real.sqrt (M' * |v.1| ^ (-v₁) * |v.2| ^ (-v₂)) :=
              Real.sqrt_le_sqrt hle
          _ = Real.sqrt M' * Real.sqrt (|v.1| ^ (-v₁)) * Real.sqrt (|v.2| ^ (-v₂)) := by
              rw [Real.sqrt_mul (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg _) _)),
                Real.sqrt_mul (le_max_right _ _)]
          _ = Real.sqrt M' * |v.1| ^ (-v₁ / 2) * |v.2| ^ (-v₂ / 2) := by
              rw [Real.sqrt_eq_rpow (|v.1| ^ (-v₁)), Real.sqrt_eq_rpow (|v.2| ^ (-v₂)),
                ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
                show -v₁ * (1 / 2) = -v₁ / 2 by ring,
                show -v₂ * (1 / 2) = -v₂ / 2 by ring]
      calc ‖dirichletSum n₁ v.1‖ * ‖dirichletSum n₂ v.2‖ * Real.sqrt (X.f v)
          ≤ ‖dirichletSum n₁ v.1‖ * ‖dirichletSum n₂ v.2‖ *
              (Real.sqrt M' * |v.1| ^ (-v₁ / 2) * |v.2| ^ (-v₂ / 2)) :=
            mul_le_mul_of_nonneg_left hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = Real.sqrt M' * ((‖dirichletSum n₁ v.1‖ * |v.1| ^ (-v₁ / 2)) *
              (‖dirichletSum n₂ v.2‖ * |v.2| ^ (-v₂ / 2))) := by ring
    have hprod_eq : ∫ v in piBox, (‖dirichletSum n₁ v.1‖ * |v.1| ^ (-v₁ / 2)) *
          (‖dirichletSum n₂ v.2‖ * |v.2| ^ (-v₂ / 2)) =
        (∫ u₁ in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum n₁ u₁‖ * |u₁| ^ (-v₁ / 2)) *
          (∫ u₂ in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum n₂ u₂‖ * |u₂| ^ (-v₂ / 2)) := by
      rw [piBox_def, Measure.volume_eq_prod]
      exact setIntegral_prod_mul (fun u₁ ↦ ‖dirichletSum n₁ u₁‖ * |u₁| ^ (-v₁ / 2))
        (fun u₂ ↦ ‖dirichletSum n₂ u₂‖ * |u₂| ^ (-v₂ / 2))
        (Set.Icc (-Real.pi) Real.pi) (Set.Icc (-Real.pi) Real.pi)
    rw [integral_const_mul, hprod_eq] at h1
    exact h1
  have hI₁_nn :
      0 ≤ ∫ u₁ in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum n₁ u₁‖ * |u₁| ^ (-v₁ / 2) :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ by positivity
  have hI₂_nn :
      0 ≤ ∫ u₂ in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum n₂ u₂‖ * |u₂| ^ (-v₂ / 2) :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ by positivity
  calc |∑ t ∈ rectIndexSet (lam * x.1.1) (lam ^ gamma * x.1.2), X.a (t - u)|
      ≤ (Real.sqrt 2 * Real.pi)⁻¹ * ∫ v in piBox,
          ‖dirichletSum n₁ v.1‖ * ‖dirichletSum n₂ v.2‖ * Real.sqrt (X.f v) :=
        abs_sum_rectIndexSet_a_le_spectral X _ _ u
    _ ≤ (Real.sqrt 2 * Real.pi)⁻¹ * (Real.sqrt M' *
          ((C₁ * ((n₁ : ℝ) ^ (max 0 (v₁ / 2)) * Real.log ((n₁ : ℝ) + 2))) *
            (C₂ * ((n₂ : ℝ) ^ (max 0 (v₂ / 2)) * Real.log ((n₂ : ℝ) + 2))))) := by
        refine mul_le_mul_of_nonneg_left (hmono.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul (hC₁ n₁) (hC₂ n₂) hI₂_nn (hI₁_nn.trans (hC₁ n₁)))
          (Real.sqrt_nonneg _))) (inv_nonneg.mpr (by positivity))
    _ = C * ((n₁ : ℝ) ^ (max 0 (v₁ / 2)) * Real.log ((n₁ : ℝ) + 2)) *
          ((n₂ : ℝ) ^ (max 0 (v₂ / 2)) * Real.log ((n₂ : ℝ) + 2)) := by
        dsimp only [C]; ring

end SpectralCriteria

end Papers.arxiv_2301_02015
