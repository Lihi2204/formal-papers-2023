module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaozhou Li, "Efficient Time Discretization
   for Exploring Spatial Superconvergence of Discontinuous Galerkin Methods", arXiv:2312.09592
   (v1), https://arxiv.org/abs/2312.09592. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2312_09592.BSplineKernel.CentralBSpline
public import Papers.arxiv_2312_09592.BSplineKernel.DividedDiff
public import Papers.arxiv_2312_09592.BSplineKernel.SIAC

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Periodic Stability and Smooth Taylor Error Bounds for SIAC Post-Processing

This module re-exports the central B-spline (`BSplineKernel.CentralBSpline`),
divided-difference commutation (`BSplineKernel.DividedDiff`), and SIAC kernel/polynomial
reproduction (`BSplineKernel.SIAC`) foundations, and proves the periodic $L^2$ stability and
smooth $O(h^{r+1})$ Taylor error bounds from Section 3 of Xiaozhou Li, *Efficient Time
Discretization for Exploring Spatial Superconvergence of Discontinuous Galerkin Methods*
(`arXiv:2312.09592v1`) under standard Lean axioms.

## Main declarations

- `periodic_postProcess`, `siacKernelL1Norm`, `siacKernelL1Norm_nonneg`,
  `integral_abs_scaledSIACKernel`, `intervalIntegral_postProcess_mul_eq`.
- `intervalIntegral_postProcess_sq_le`: periodic $L^2$ stability bound
  $\|K_h * u\|_{L^2([0,L])} \le \|K\|_{L^1} \|u\|_{L^2([0,L])}$.
- `abs_sub_postProcess_le_of_contDiff`,
  `intervalIntegral_sub_postProcess_sq_le_of_contDiff`: smooth $O(h^{r+1})$ pointwise and $L^2$
  error bounds for $u \in C^{r+1}$.

## Source correspondence

`TimeDG_PP2023.tex` (Section 3, lines 153–178).
-/

@[expose] public section

namespace Papers.arxiv_2312_09592

open MeasureTheory Set Filter
open scoped Interval Topology

/-- Periodicity of `postProcess r ℓ h u` whenever `u` is `L`-periodic. -/
theorem periodic_postProcess (r ℓ : ℕ) (h : ℝ) {u : ℝ → ℝ} {L : ℝ}
    (hu : Function.Periodic u L) :
    Function.Periodic (postProcess r ℓ h u) L := by
  intro x
  simp only [postProcess_apply]
  have hcv := integral_add_right_eq_self (μ := volume)
    (fun y : ℝ ↦ scaledSIACKernel r ℓ h (x + L - y) * u y) L
  rw [← hcv]
  congr 1
  ext y
  rw [show x + L - (y + L) = x - y by ring, hu y]

/-- `L^1` norm of the SIAC kernel $K^{(r,m+1)}$: $\|K^{(r,m+1)}\|_{L^1(\mathbb{R})}
= \int_{\mathbb{R}} |K^{(r,m+1)}(z)|\,dz$. -/
noncomputable def siacKernelL1Norm (r m : ℕ) : ℝ :=
  ∫ y : ℝ, |siacKernel r (m + 1) y|

/-- Nonnegativity of `siacKernelL1Norm`. -/
theorem siacKernelL1Norm_nonneg (r m : ℕ) : 0 ≤ siacKernelL1Norm r m :=
  integral_nonneg fun _ ↦ abs_nonneg _

/-- The `L^1` norm of `scaledSIACKernel r (m + 1) h` (`h ≠ 0`) equals `siacKernelL1Norm r m`. -/
theorem integral_abs_scaledSIACKernel (r m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    ∫ y : ℝ, |scaledSIACKernel r (m + 1) h y| = siacKernelL1Norm r m := by
  have heq : (fun y : ℝ ↦ |scaledSIACKernel r (m + 1) h y|) =
      fun y ↦ (1 / |h|) * |siacKernel r (m + 1) (y / h)| := by
    ext y
    rw [scaledSIACKernel_apply, abs_mul, abs_of_nonneg (by positivity)]
  rw [heq, integral_const_mul]
  have hcv := Measure.integral_comp_div (fun w : ℝ ↦ |siacKernel r (m + 1) w|) h
  rw [smul_eq_mul] at hcv
  rw [hcv, ← mul_assoc, one_div_mul_cancel (abs_ne_zero.mpr hh), one_mul]
  rfl

private lemma quasiMeasurePreserving_sub_left (x : ℝ) :
    QuasiMeasurePreserving (fun y : ℝ ↦ x - y) volume volume := by
  have heq : (fun y : ℝ ↦ x - y) = (fun y : ℝ ↦ x + y) ∘ Neg.neg := by
    ext y; exact sub_eq_add_neg x y
  rw [heq]
  exact (measurePreserving_add_left volume x).quasiMeasurePreserving.comp
    (MeasureTheory.quasiMeasurePreserving_neg volume)

/-- Convolution against a periodic locally-integrable / bounded measurable function commutes with
periodic integration: for `L`-periodic measurable `u, v` bounded on `[0, L]`,
$\int_0^L (K_h * u)(x)\,v(x)\,dx = \int_{\mathbb{R}} K_h(z) (\int_0^L u(x - z) v(x)\,dx)\,dz$. -/
theorem intervalIntegral_postProcess_mul_eq (r m : ℕ) {h : ℝ} (hh : h ≠ 0)
    {u v : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hu_meas : AEStronglyMeasurable u volume) (hv_meas : AEStronglyMeasurable v volume)
    (hu_bdd : ∃ M : ℝ, ∀ᵐ x : ℝ, |u x| ≤ M)
    (hv_bdd : ∃ N : ℝ, ∀ x ∈ Set.Icc 0 L, |v x| ≤ N) :
    ∫ x in (0 : ℝ)..L, postProcess r (m + 1) h u x * v x =
      ∫ z : ℝ, scaledSIACKernel r (m + 1) h z *
        ∫ x in (0 : ℝ)..L, u (x - z) * v x := by
  rcases hu_bdd with ⟨M, hM⟩
  rcases hv_bdd with ⟨N, hN⟩
  have hM0 : 0 ≤ M := by
    have h_ev : ∃ x : ℝ, |u x| ≤ M := hM.exists
    rcases h_ev with ⟨x, hx⟩
    exact (abs_nonneg _).trans hx
  have hN0 : 0 ≤ N := (abs_nonneg (v 0)).trans (hN 0 ⟨le_rfl, hL.le⟩)
  have h_inner_sub : ∀ x : ℝ, postProcess r (m + 1) h u x * v x =
      ∫ z : ℝ, scaledSIACKernel r (m + 1) h z * (u (x - z) * v x) := by
    intro x
    rw [postProcess_apply]
    have h_neg :
        (∫ y : ℝ, scaledSIACKernel r (m + 1) h (x - y) * u y) =
        ∫ y : ℝ, scaledSIACKernel r (m + 1) h (x + y) * u (-y) := by
      have h1 := Measure.integral_comp_mul_left
        (fun t : ℝ ↦ scaledSIACKernel r (m + 1) h (x + t) * u (-t)) (-1)
      simpa [sub_eq_add_neg] using h1
    have hcv :
        (∫ y : ℝ, scaledSIACKernel r (m + 1) h (x - y) * u y) =
        ∫ z : ℝ, scaledSIACKernel r (m + 1) h z * u (x - z) := by
      rw [h_neg]
      have h1 := integral_add_left_eq_self (μ := volume)
        (fun z : ℝ ↦ scaledSIACKernel r (m + 1) h z * u (x - z)) x
      have heq : (fun y : ℝ ↦ scaledSIACKernel r (m + 1) h (x + y) * u (-y)) =
          fun y ↦ scaledSIACKernel r (m + 1) h (x + y) * u (x - (x + y)) := by
        ext y; ring_nf
      rw [heq]
      exact h1
    rw [hcv, ← integral_mul_const]
    congr 1; ext z; ring
  simp_rw [h_inner_sub]
  rw [intervalIntegral.integral_of_le hL.le]
  let F : ℝ × ℝ → ℝ := fun p ↦ scaledSIACKernel r (m + 1) h p.2 * (u (p.1 - p.2) * v p.1)
  have hqmp : QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.1 - p.2)
      ((volume.restrict (Set.Ioc 0 L)).prod volume) volume :=
    QuasiMeasurePreserving.prod_of_right (measurable_fst.sub measurable_snd).aemeasurable
      (ae_of_all _ quasiMeasurePreserving_sub_left)
  have hF_meas : AEStronglyMeasurable F ((volume.restrict (Set.Ioc 0 L)).prod volume) := by
    have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ scaledSIACKernel r (m + 1) h p.2)
        ((volume.restrict (Set.Ioc 0 L)).prod volume) :=
      ((measurable_siacKernel r (m + 1)).comp
        (measurable_id.div_const h)).const_mul (1 / |h|) |>.comp measurable_snd
        |>.aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ u (p.1 - p.2))
        ((volume.restrict (Set.Ioc 0 L)).prod volume) :=
      hu_meas.comp_quasiMeasurePreserving hqmp
    have hm3 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ v p.1)
        ((volume.restrict (Set.Ioc 0 L)).prod volume) :=
      hv_meas.restrict.comp_fst
    exact hm1.mul (hm2.mul hm3)
  have hF_int : Integrable F ((volume.restrict (Set.Ioc 0 L)).prod volume) := by
    have h_dom : Integrable (fun p : ℝ × ℝ ↦ (M * N) * |scaledSIACKernel r (m + 1) h p.2|)
        ((volume.restrict (Set.Ioc 0 L)).prod volume) := by
      have h1 : Integrable (fun _ : ℝ ↦ (M * N : ℝ)) (volume.restrict (Set.Ioc 0 L)) :=
        integrableOn_const (by simp)
      have h2 : Integrable (fun z : ℝ ↦ |scaledSIACKernel r (m + 1) h z|) volume :=
        (integrable_scaledSIACKernel r m hh).abs
      simpa [mul_comm, mul_left_comm, mul_assoc] using h1.mul_prod h2
    refine h_dom.mono' hF_meas ?_
    have h_ae1 : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc 0 L)).prod volume),
        p.1 ∈ Set.Icc 0 L :=
      (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Set.Ioc 0 L))
        (ν := volume)).ae (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hx ↦
          Set.Ioc_subset_Icc_self hx)
    have h_ae2 : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc 0 L)).prod volume),
        |u (p.1 - p.2)| ≤ M :=
      hqmp.ae hM
    filter_upwards [h_ae1, h_ae2] with p hp1 hp2
    rw [Real.norm_eq_abs]
    dsimp only [F]
    rw [abs_mul, abs_mul]
    calc |scaledSIACKernel r (m + 1) h p.2| * (|u (p.1 - p.2)| * |v p.1|)
        ≤ |scaledSIACKernel r (m + 1) h p.2| * (M * N) := by
          gcongr
          · exact hN p.1 hp1
      _ = (M * N) * |scaledSIACKernel r (m + 1) h p.2| := by ring
  change ∫ x in Set.Ioc 0 L, (∫ z : ℝ, F (x, z)) = _
  rw [← integral_prod _ hF_int, integral_prod_symm _ hF_int]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp [F]
  rw [integral_const_mul, intervalIntegral.integral_of_le hL.le]

/-- Periodic $L^2$ stability of SIAC post-processing:
$\int_0^L |(K_h^{(r,m+1)} * u)(x)|^2\,dx \le \|K^{(r,m+1)}\|_{L^1}^2 \int_0^L |u(x)|^2\,dx$
for bounded `L`-periodic measurable `u` (`h ≠ 0`, `L > 0`). -/
theorem intervalIntegral_postProcess_sq_le (r m : ℕ) {h : ℝ} (hh : h ≠ 0)
    {u : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hu_per : Function.Periodic u L)
    (hu_meas : AEStronglyMeasurable u volume)
    (hu_bdd : ∃ M : ℝ, ∀ x : ℝ, |u x| ≤ M) :
    ∫ x in (0 : ℝ)..L, (postProcess r (m + 1) h u x) ^ 2 ≤
      (siacKernelL1Norm r m) ^ 2 * ∫ x in (0 : ℝ)..L, (u x) ^ 2 := by
  rcases hu_bdd with ⟨M, hM⟩
  have hM0 : 0 ≤ M := (abs_nonneg (u 0)).trans (hM 0)
  let Knorm : ℝ := siacKernelL1Norm r m
  have hK0 : 0 ≤ Knorm := siacKernelL1Norm_nonneg r m
  have h_abs_u_star : ∀ x : ℝ, |postProcess r (m + 1) h u x| ≤ M * Knorm := fun x ↦ by
    rw [postProcess_apply]
    have hint : Integrable (fun y : ℝ ↦ |scaledSIACKernel r (m + 1) h (x - y)| * M) := by
      have h1 : Integrable (fun y : ℝ ↦ |scaledSIACKernel r (m + 1) h (x - y)|) := by
        have := (integrable_scaledSIACKernel r m hh).abs.comp_sub_right x
        have hneg : (fun y : ℝ ↦ |scaledSIACKernel r (m + 1) h (-(y - x))|) =
            fun y ↦ |scaledSIACKernel r (m + 1) h (x - y)| := by
          ext y; ring_nf
        have hev : (fun y : ℝ ↦ |scaledSIACKernel r (m + 1) h (-(y - x))|) =
            fun y ↦ |scaledSIACKernel r (m + 1) h (y - x)| := by
          ext y; rw [scaledSIACKernel_neg r (Nat.succ_pos m)]
        rwa [← hneg, hev]
      exact h1.mul_const M
    have h_bnd : ∫ y : ℝ, |scaledSIACKernel r (m + 1) h (x - y) * u y| ≤
        ∫ y : ℝ, |scaledSIACKernel r (m + 1) h (x - y)| * M := by
      refine integral_mono ?_ hint fun y ↦ ?_
      · refine hint.mono' ?_ ?_
        · have hm1 : AEStronglyMeasurable
              (fun y : ℝ ↦ scaledSIACKernel r (m + 1) h (x - y)) volume :=
            (((measurable_siacKernel r (m + 1)).comp
              (((measurable_const : Measurable fun _ : ℝ ↦ x).sub measurable_id).div_const
                h)).const_mul (1 / |h|)).aestronglyMeasurable
          exact continuous_abs.comp_aestronglyMeasurable (hm1.mul hu_meas)
        · refine ae_of_all _ fun y ↦ ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _), abs_mul]
          exact mul_le_mul_of_nonneg_left (hM y) (abs_nonneg _)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hM y) (abs_nonneg _)
    have h_cv : ∫ y : ℝ, |scaledSIACKernel r (m + 1) h (x - y)| * M = M * Knorm := by
      rw [integral_mul_const]
      have h_neg :
          (∫ y : ℝ, |scaledSIACKernel r (m + 1) h (x - y)|) =
          ∫ y : ℝ, |scaledSIACKernel r (m + 1) h (x + y)| := by
        have h1 := Measure.integral_comp_mul_left
          (fun t : ℝ ↦ |scaledSIACKernel r (m + 1) h (x + t)|) (-1)
        simpa [sub_eq_add_neg] using h1
      have h1 : ∫ y : ℝ, |scaledSIACKernel r (m + 1) h (x - y)| =
          ∫ z : ℝ, |scaledSIACKernel r (m + 1) h z| := by
        rw [h_neg]
        exact integral_add_left_eq_self (μ := volume)
          (fun z ↦ |scaledSIACKernel r (m + 1) h z|) x
      rw [h1, integral_abs_scaledSIACKernel r m hh]
      ring
    exact (abs_integral_le_integral_abs).trans (h_bnd.trans h_cv.le)
  rcases eq_or_lt_of_le hK0 with hK_zero | hK_pos
  · have hu_star_zero : ∀ x : ℝ, (postProcess r (m + 1) h u x) ^ 2 = 0 := fun x ↦ by
      have hx := h_abs_u_star x
      rw [← hK_zero, mul_zero, abs_nonpos_iff] at hx
      rw [hx]; norm_num
    simp_rw [hu_star_zero]
    rw [intervalIntegral.integral_zero]
    exact mul_nonneg (sq_nonneg _)
      (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)
  have hu_star_meas : AEStronglyMeasurable (postProcess r (m + 1) h u) volume := by
    have hm_prod : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ scaledSIACKernel r (m + 1) h (p.1 - p.2) * u p.2)
        (volume.prod volume) := by
      have hm1 : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ scaledSIACKernel r (m + 1) h (p.1 - p.2))
          (volume.prod volume) :=
        (((measurable_siacKernel r (m + 1)).comp
          ((measurable_fst.sub measurable_snd).div_const h)).const_mul
            (1 / |h|)).aestronglyMeasurable
      exact hm1.mul hu_meas.comp_snd
    exact hm_prod.integral_prod_right'
  have h_lhs_eq : ∫ x in (0 : ℝ)..L, (postProcess r (m + 1) h u x) ^ 2 =
      ∫ z : ℝ, scaledSIACKernel r (m + 1) h z *
        ∫ x in (0 : ℝ)..L, u (x - z) * postProcess r (m + 1) h u x := by
    have heq_sq : (fun x : ℝ ↦ (postProcess r (m + 1) h u x) ^ 2) =
        fun x ↦ postProcess r (m + 1) h u x * postProcess r (m + 1) h u x := by
      ext x; ring
    rw [heq_sq]
    exact intervalIntegral_postProcess_mul_eq r m hh hL hu_meas hu_star_meas
      ⟨M, ae_of_all _ hM⟩ ⟨M * Knorm, fun x _ ↦ h_abs_u_star x⟩
  let A_sq : ℝ := ∫ x in (0 : ℝ)..L, (u x) ^ 2
  let B_sq : ℝ := ∫ x in (0 : ℝ)..L, (postProcess r (m + 1) h u x) ^ 2
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ postProcess r (m + 1) h u x ^ 2) volume 0 L := by
    refine (intervalIntegrable_const (c := (M * Knorm) ^ 2)).mono_fun'
      (hu_star_meas.pow 2).restrict (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h_abs_u_star x) 2
  have h_young : ∀ z : ℝ,
      |∫ x in (0 : ℝ)..L, u (x - z) * postProcess r (m + 1) h u x| ≤
        (Knorm / 2) * A_sq + (1 / (2 * Knorm)) * B_sq := by
    intro z
    have h_per_shift : ∫ x in (0 : ℝ)..L, (u (x - z)) ^ 2 = A_sq := by
      have h1 : (fun x : ℝ ↦ u (x - z) ^ 2) = fun x ↦ (fun t ↦ (u t) ^ 2) (x + -z) := by
        ext x; ring_nf
      have hu2_per : Function.Periodic (fun t : ℝ ↦ (u t) ^ 2) L := fun t ↦ by
        dsimp only; rw [hu_per t]
      rw [h1, intervalIntegral.integral_comp_add_right (fun t ↦ (u t) ^ 2) (-z), zero_add,
        add_comm L (-z), hu2_per.intervalIntegral_add_eq (-z) 0, zero_add]
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ u (x - z) ^ 2) volume 0 L := by
      refine (intervalIntegrable_const (c := M ^ 2)).mono_fun' ?_ (ae_of_all _ fun x ↦ ?_)
      · exact ((hu_meas.comp_quasiMeasurePreserving
          (measurePreserving_sub_right volume z).quasiMeasurePreserving).pow 2).restrict
      · dsimp only
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM (x - z)) 2
    have hint_prod : IntervalIntegrable
        (fun x : ℝ ↦ |u (x - z) * postProcess r (m + 1) h u x|) volume 0 L := by
      refine ((hint1.const_mul (Knorm / 2)).add (hint2.const_mul (1 / (2 * Knorm)))).mono_fun' ?_
        (ae_of_all _ fun x ↦ ?_)
      · exact (continuous_abs.comp_aestronglyMeasurable
          ((hu_meas.comp_quasiMeasurePreserving
            (measurePreserving_sub_right volume z).quasiMeasurePreserving).mul
              hu_star_meas)).restrict
      · dsimp only
        have h_amgm : |u (x - z) * postProcess r (m + 1) h u x| ≤
            Knorm / 2 * u (x - z) ^ 2 + 1 / (2 * Knorm) * postProcess r (m + 1) h u x ^ 2 := by
          have hsq : 0 ≤ (Knorm * |u (x - z)| - |postProcess r (m + 1) h u x|) ^ 2 := sq_nonneg _
          have hK_ne : Knorm ≠ 0 := hK_pos.ne'
          rw [abs_mul, ← sq_abs (u (x - z)), ← sq_abs (postProcess r (m + 1) h u x)]
          have h_id : Knorm / 2 * |u (x - z)| ^ 2 +
              1 / (2 * Knorm) * |postProcess r (m + 1) h u x| ^ 2 -
              |u (x - z)| * |postProcess r (m + 1) h u x| =
              (Knorm * |u (x - z)| - |postProcess r (m + 1) h u x|) ^ 2 / (2 * Knorm) := by
            field_simp [hK_ne]; ring
          have hdiv0 : 0 ≤ (Knorm * |u (x - z)| - |postProcess r (m + 1) h u x|) ^ 2 /
              (2 * Knorm) := div_nonneg hsq (by positivity)
          linarith
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
        exact h_amgm
    have h_abs_int : |∫ x in (0 : ℝ)..L, u (x - z) * postProcess r (m + 1) h u x| ≤
        ∫ x in (0 : ℝ)..L, |u (x - z) * postProcess r (m + 1) h u x| :=
      intervalIntegral.abs_integral_le_integral_abs hL.le
    have h_mono : (∫ x in (0 : ℝ)..L, |u (x - z) * postProcess r (m + 1) h u x|) ≤
        ∫ x in (0 : ℝ)..L,
          (Knorm / 2 * u (x - z) ^ 2 + 1 / (2 * Knorm) * postProcess r (m + 1) h u x ^ 2) := by
      refine intervalIntegral.integral_mono_on hL.le hint_prod
        ((hint1.const_mul _).add (hint2.const_mul _)) fun x _ ↦ ?_
      have hsq : 0 ≤ (Knorm * |u (x - z)| - |postProcess r (m + 1) h u x|) ^ 2 := sq_nonneg _
      have hK_ne : Knorm ≠ 0 := hK_pos.ne'
      rw [abs_mul, ← sq_abs (u (x - z)), ← sq_abs (postProcess r (m + 1) h u x)]
      have h_id : Knorm / 2 * |u (x - z)| ^ 2 +
          1 / (2 * Knorm) * |postProcess r (m + 1) h u x| ^ 2 -
          |u (x - z)| * |postProcess r (m + 1) h u x| =
          (Knorm * |u (x - z)| - |postProcess r (m + 1) h u x|) ^ 2 / (2 * Knorm) := by
        field_simp [hK_ne]; ring
      linarith [div_nonneg hsq (by positivity : 0 ≤ 2 * Knorm)]
    rw [intervalIntegral.integral_add (hint1.const_mul _) (hint2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      h_per_shift] at h_mono
    exact h_abs_int.trans h_mono
  let C_rhs : ℝ := (Knorm / 2) * A_sq + (1 / (2 * Knorm)) * B_sq
  have h_bound : B_sq ≤ Knorm * C_rhs := by
    change ∫ x in (0 : ℝ)..L, (postProcess r (m + 1) h u x) ^ 2 ≤ _
    rw [h_lhs_eq]
    have hint_rhs : Integrable (fun z : ℝ ↦ |scaledSIACKernel r (m + 1) h z| * C_rhs) :=
      (integrable_scaledSIACKernel r m hh).abs.mul_const C_rhs
    have h_int_le :
        (∫ z : ℝ, scaledSIACKernel r (m + 1) h z *
            ∫ x in (0 : ℝ)..L, u (x - z) * postProcess r (m + 1) h u x) ≤
        ∫ z : ℝ, |scaledSIACKernel r (m + 1) h z| * C_rhs := by
      refine integral_mono ?_ hint_rhs fun z ↦ ?_
      · refine hint_rhs.mono' ?_ (ae_of_all _ fun z ↦ ?_)
        · have hm1 : AEStronglyMeasurable (fun z : ℝ ↦ scaledSIACKernel r (m + 1) h z) volume :=
            (((measurable_siacKernel r (m + 1)).comp (measurable_id.div_const h)).const_mul
              (1 / |h|)).aestronglyMeasurable
          have hm2_prod : AEStronglyMeasurable
              (fun p : ℝ × ℝ ↦ u (p.2 - p.1) * postProcess r (m + 1) h u p.2)
              (volume.prod (volume.restrict (Set.Ioc 0 L))) := by
            have hqmp : QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.2 - p.1)
                (volume.prod (volume.restrict (Set.Ioc 0 L))) volume :=
              QuasiMeasurePreserving.prod_of_left (measurable_snd.sub measurable_fst).aemeasurable
                (ae_of_all _ quasiMeasurePreserving_sub_left)
            exact (hu_meas.comp_quasiMeasurePreserving hqmp).mul hu_star_meas.restrict.comp_snd
          have hm2 : AEStronglyMeasurable
              (fun z : ℝ ↦ ∫ x in (0 : ℝ)..L, u (x - z) * postProcess r (m + 1) h u x) volume := by
            simp_rw [intervalIntegral.integral_of_le hL.le]
            exact hm2_prod.integral_prod_right'
          exact hm1.mul hm2
        · rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (h_young z) (abs_nonneg _)
      · calc scaledSIACKernel r (m + 1) h z *
                ∫ x in (0 : ℝ)..L, u (x - z) * postProcess r (m + 1) h u x
            ≤ |scaledSIACKernel r (m + 1) h z *
                ∫ x in (0 : ℝ)..L, u (x - z) * postProcess r (m + 1) h u x| := le_abs_self _
          _ = |scaledSIACKernel r (m + 1) h z| *
                |∫ x in (0 : ℝ)..L, u (x - z) * postProcess r (m + 1) h u x| := abs_mul _ _
          _ ≤ |scaledSIACKernel r (m + 1) h z| * C_rhs :=
                mul_le_mul_of_nonneg_left (h_young z) (abs_nonneg _)
    rwa [integral_mul_const, integral_abs_scaledSIACKernel r m hh] at h_int_le
  have hK_ne : Knorm ≠ 0 := hK_pos.ne'
  have h_alg : Knorm * C_rhs = (Knorm ^ 2 / 2) * A_sq + B_sq / 2 := by
    dsimp [C_rhs]
    field_simp [hK_ne]
  change B_sq ≤ Knorm ^ 2 * A_sq
  linarith [h_bound, h_alg]

/-- Smooth pointwise error bound for SIAC post-processing:
for `h > 0`, `r : ℕ`, `m : ℕ`, and `u ∈ C^{r+1}` with $|u^{(r+1)}(y)| \le M$ everywhere,
$|u(x) - (K_h^{(r,m+1)} * u)(x)| \le \frac{M \cdot C_{r,m}}{(r+1)!} h^{r+1}$,
where $C_{r,m} = \int_{\mathbb{R}} |K^{(r,m+1)}(z)| \cdot |z|^{r+1}\,dz$. -/
theorem abs_sub_postProcess_le_of_contDiff (r m : ℕ) {h : ℝ} (hh : 0 < h)
    {u : ℝ → ℝ} (hu : ContDiff ℝ (r + 1) u) {M : ℝ}
    (hM : ∀ y : ℝ, |iteratedDeriv (r + 1) u y| ≤ M) (x : ℝ) :
    |u x - postProcess r (m + 1) h u x| ≤
      (M * ∫ z : ℝ, |siacKernel r (m + 1) z| * |z| ^ (r + 1)) / ((r + 1).factorial : ℝ) *
        h ^ (r + 1) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  let P : Polynomial ℝ := ∑ k ∈ Finset.range (r + 1),
    Polynomial.C (iteratedDeriv k u x / (k.factorial : ℝ)) * (Polynomial.X - Polynomial.C x) ^ k
  have hP_deg : P.natDegree ≤ r := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun k hk ↦ ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    have h1 : ((Polynomial.X - Polynomial.C x : Polynomial ℝ) ^ k).natDegree ≤ k :=
      (Polynomial.natDegree_pow_le).trans (by simp)
    exact h1.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hP_eval : ∀ y : ℝ, P.eval y = taylorWithinEval u r Set.univ x y := by
    intro y
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDerivWithin_univ, smul_eq_mul]
    ring
  have hP_x : P.eval x = u x := by
    rw [hP_eval, taylorWithinEval_self]
  have h_post_P : postProcess r (m + 1) h (fun y ↦ P.eval y) x = u x := by
    rw [postProcess_poly_eq r m hh.ne' P hP_deg x, hP_x]
  have h_diff_eq : u x - postProcess r (m + 1) h u x =
      ∫ y : ℝ, scaledSIACKernel r (m + 1) h (x - y) * (P.eval y - u y) := by
    rw [← h_post_P, postProcess_apply, postProcess_apply, ← integral_sub]
    · refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); ring
    · let R : ℝ := |x| + |h| * (((r + m + 1 : ℕ) : ℝ) / 2) + 1
      have hsupp : ∀ y ∉ Set.Icc (-R) R,
          scaledSIACKernel r (m + 1) h (x - y) * P.eval y = 0 := by
        intro y hy
        have hy_gt : R < |y| := by by_contra hle; rw [not_lt, abs_le] at hle; exact hy hle
        have hgt : |h| * (((r + m + 1 : ℕ) : ℝ) / 2) < |x - y| := by
          have htri := abs_sub_abs_le_abs_sub y x
          rw [abs_sub_comm y x] at htri
          dsimp [R] at hy_gt; linarith
        rw [scaledSIACKernel_eq_zero_of_abs_gt r m hh.ne' hgt, zero_mul]
      have h_bdd : ∃ C : ℝ, ∀ y ∈ Set.Icc (-R) R, |P.eval y| ≤ C := by
        have hc := (isCompact_Icc (a := -R) (b := R)).bddAbove_image
          P.continuous.abs.continuousOn
        rcases hc with ⟨C, hC⟩
        exact ⟨max C 0, fun y hy ↦ (hC ⟨y, hy, rfl⟩).trans (le_max_left _ _)⟩
      rcases h_bdd with ⟨C, hC⟩
      have h_kern_int : Integrable (fun y : ℝ ↦ scaledSIACKernel r (m + 1) h (x - y)) := by
        have := (integrable_scaledSIACKernel r m hh.ne').comp_sub_right x
        have hneg : (fun y : ℝ ↦ scaledSIACKernel r (m + 1) h (-(y - x))) =
            fun y ↦ scaledSIACKernel r (m + 1) h (x - y) := by ext y; ring_nf
        have hev : (fun y : ℝ ↦ scaledSIACKernel r (m + 1) h (-(y - x))) =
            fun y ↦ scaledSIACKernel r (m + 1) h (y - x) := by
          ext y; rw [scaledSIACKernel_neg r (Nat.succ_pos m)]
        rwa [← hneg, hev]
      refine IntegrableOn.integrable_of_forall_notMem_eq_zero ?_ hsupp
      refine (h_kern_int.abs.const_mul C).integrableOn.mono' ?_ ?_
      · exact (((((measurable_siacKernel r (m + 1)).comp
          (((measurable_const : Measurable fun _ : ℝ ↦ x).sub measurable_id).div_const
            h)).const_mul (1 / |h|)).mul P.continuous.measurable)).aestronglyMeasurable
      · rw [ae_restrict_iff' measurableSet_Icc]
        refine ae_of_all _ fun y hy ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        calc |scaledSIACKernel r (m + 1) h (x - y)| * |P.eval y|
            ≤ |scaledSIACKernel r (m + 1) h (x - y)| * C := by
              gcongr; exact hC y hy
          _ = C * |scaledSIACKernel r (m + 1) h (x - y)| := mul_comm _ _
    · let R : ℝ := |x| + |h| * (((r + m + 1 : ℕ) : ℝ) / 2) + 1
      have hsupp : ∀ y ∉ Set.Icc (-R) R,
          scaledSIACKernel r (m + 1) h (x - y) * u y = 0 := by
        intro y hy
        have hy_gt : R < |y| := by by_contra hle; rw [not_lt, abs_le] at hle; exact hy hle
        have hgt : |h| * (((r + m + 1 : ℕ) : ℝ) / 2) < |x - y| := by
          have htri := abs_sub_abs_le_abs_sub y x
          rw [abs_sub_comm y x] at htri
          dsimp [R] at hy_gt; linarith
        rw [scaledSIACKernel_eq_zero_of_abs_gt r m hh.ne' hgt, zero_mul]
      have h_bdd : ∃ C : ℝ, ∀ y ∈ Set.Icc (-R) R, |u y| ≤ C := by
        have hc := (isCompact_Icc (a := -R) (b := R)).bddAbove_image
          hu.continuous.abs.continuousOn
        rcases hc with ⟨C, hC⟩
        exact ⟨max C 0, fun y hy ↦ (hC ⟨y, hy, rfl⟩).trans (le_max_left _ _)⟩
      rcases h_bdd with ⟨C, hC⟩
      have h_kern_int : Integrable (fun y : ℝ ↦ scaledSIACKernel r (m + 1) h (x - y)) := by
        have := (integrable_scaledSIACKernel r m hh.ne').comp_sub_right x
        have hneg : (fun y : ℝ ↦ scaledSIACKernel r (m + 1) h (-(y - x))) =
            fun y ↦ scaledSIACKernel r (m + 1) h (x - y) := by ext y; ring_nf
        have hev : (fun y : ℝ ↦ scaledSIACKernel r (m + 1) h (-(y - x))) =
            fun y ↦ scaledSIACKernel r (m + 1) h (y - x) := by
          ext y; rw [scaledSIACKernel_neg r (Nat.succ_pos m)]
        rwa [← hneg, hev]
      refine IntegrableOn.integrable_of_forall_notMem_eq_zero ?_ hsupp
      refine (h_kern_int.abs.const_mul C).integrableOn.mono' ?_ ?_
      · exact (((((measurable_siacKernel r (m + 1)).comp
          (((measurable_const : Measurable fun _ : ℝ ↦ x).sub measurable_id).div_const
            h)).const_mul (1 / |h|)).mul hu.continuous.measurable)).aestronglyMeasurable
      · rw [ae_restrict_iff' measurableSet_Icc]
        refine ae_of_all _ fun y hy ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        calc |scaledSIACKernel r (m + 1) h (x - y)| * |u y|
            ≤ |scaledSIACKernel r (m + 1) h (x - y)| * C := by
              gcongr; exact hC y hy
          _ = C * |scaledSIACKernel r (m + 1) h (x - y)| := mul_comm _ _
  have h_rem : ∀ y : ℝ, |P.eval y - u y| ≤ M * |x - y| ^ (r + 1) / ((r + 1).factorial : ℝ) := by
    intro y
    by_cases hyx : x = y
    · subst hyx
      rw [hP_x, sub_self, abs_zero]
      positivity
    · obtain ⟨ξ, _, hξ_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hyx hu.contDiffOn
      have htaylor_eq : taylorWithinEval u r (Set.uIcc x y) x y = P.eval y := by
        rw [hP_eval, taylor_within_apply, taylor_within_apply]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [iteratedDerivWithin_univ]
        congr 1
        refine iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hyx) ?_ Set.left_mem_uIcc
        exact hu.contDiffAt.of_le
          (by exact_mod_cast le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (Nat.le_succ r))
      rw [htaylor_eq] at hξ_eq
      rw [abs_sub_comm, hξ_eq, abs_div, abs_mul, abs_pow, Nat.abs_cast, abs_sub_comm y x]
      gcongr
      exact hM ξ
  rw [h_diff_eq]
  have h_dom_int : Integrable (fun y : ℝ ↦
      |scaledSIACKernel r (m + 1) h (x - y)| *
        (M * |x - y| ^ (r + 1) / ((r + 1).factorial : ℝ))) := by
    have h_kern_z : Integrable (fun z : ℝ ↦
        |scaledSIACKernel r (m + 1) h z| * (M * |z| ^ (r + 1) / ((r + 1).factorial : ℝ))) := by
      have heq_z : (fun z : ℝ ↦
          |scaledSIACKernel r (m + 1) h z| * (M * |z| ^ (r + 1) / ((r + 1).factorial : ℝ))) =
          fun z ↦ (M * h ^ (r + 1) / ((r + 1).factorial : ℝ)) *
            ((1 / |h|) * |siacKernel r (m + 1) (z / h)| * |z / h| ^ (r + 1)) := by
        ext z
        rw [scaledSIACKernel_apply, abs_mul, abs_of_nonneg (by positivity), abs_div,
          abs_of_pos hh, div_pow]
        have hhne : h ^ (r + 1) ≠ 0 := pow_ne_zero _ hh.ne'
        field_simp [hhne]
      rw [heq_z]
      refine Integrable.const_mul ?_ _
      have h_base : Integrable (fun w : ℝ ↦ |siacKernel r (m + 1) w| * |w| ^ (r + 1)) :=
        integrable_abs_siacKernel_mul_abs_pow r m (r + 1)
      have h_div := h_base.comp_div hh.ne'
      have heq_div : (fun z : ℝ ↦ (1 / |h|) * |siacKernel r (m + 1) (z / h)| * |z / h| ^ (r + 1)) =
          fun z ↦ (1 / |h|) * (|siacKernel r (m + 1) (z / h)| * |z / h| ^ (r + 1)) := by
        ext z; ring
      rw [heq_div]
      exact h_div.const_mul (1 / |h|)
    have hcv := h_kern_z.comp_sub_right x
    have h_even_dom : (fun y : ℝ ↦
        |scaledSIACKernel r (m + 1) h (x - y)| *
          (M * |x - y| ^ (r + 1) / ((r + 1).factorial : ℝ))) =
        fun y ↦ |scaledSIACKernel r (m + 1) h (y - x)| *
          (M * |y - x| ^ (r + 1) / ((r + 1).factorial : ℝ)) := by
      ext y
      have h1 : x - y = -(y - x) := by ring
      rw [h1, scaledSIACKernel_neg r (Nat.succ_pos m), abs_neg]
    rwa [h_even_dom]
  have h_abs_le : |∫ y : ℝ, scaledSIACKernel r (m + 1) h (x - y) * (P.eval y - u y)| ≤
      ∫ y : ℝ, |scaledSIACKernel r (m + 1) h (x - y)| *
        (M * |x - y| ^ (r + 1) / ((r + 1).factorial : ℝ)) := by
    refine (abs_integral_le_integral_abs).trans ?_
    refine integral_mono ?_ h_dom_int fun y ↦ ?_
    · refine h_dom_int.mono' ?_ ?_
      · have hm1 : AEStronglyMeasurable
            (fun y : ℝ ↦ scaledSIACKernel r (m + 1) h (x - y)) volume :=
          (((measurable_siacKernel r (m + 1)).comp
            (((measurable_const : Measurable fun _ : ℝ ↦ x).sub measurable_id).div_const
              h)).const_mul (1 / |h|)).aestronglyMeasurable
        have hm2 : AEStronglyMeasurable (fun y : ℝ ↦ P.eval y - u y) volume :=
          (P.continuous.sub hu.continuous).measurable.aestronglyMeasurable
        exact continuous_abs.comp_aestronglyMeasurable (hm1.mul hm2)
      · refine ae_of_all _ fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _), abs_mul]
        exact mul_le_mul_of_nonneg_left (h_rem y) (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h_rem y) (abs_nonneg _)
  have h_eval_int :
      (∫ y : ℝ, |scaledSIACKernel r (m + 1) h (x - y)| *
          (M * |x - y| ^ (r + 1) / ((r + 1).factorial : ℝ))) =
      (M * ∫ z : ℝ, |siacKernel r (m + 1) z| * |z| ^ (r + 1)) / ((r + 1).factorial : ℝ) *
        h ^ (r + 1) := by
    have h_neg :
        (∫ y : ℝ, |scaledSIACKernel r (m + 1) h (x - y)| *
          (M * |x - y| ^ (r + 1) / ((r + 1).factorial : ℝ))) =
        ∫ y : ℝ, |scaledSIACKernel r (m + 1) h (x + y)| *
          (M * |x + y| ^ (r + 1) / ((r + 1).factorial : ℝ)) := by
      have h1 := Measure.integral_comp_mul_left
        (fun t : ℝ ↦ |scaledSIACKernel r (m + 1) h (x + t)| *
          (M * |x + t| ^ (r + 1) / ((r + 1).factorial : ℝ))) (-1)
      simpa [sub_eq_add_neg] using h1
    have hsub :
        (∫ y : ℝ, |scaledSIACKernel r (m + 1) h (x - y)| *
          (M * |x - y| ^ (r + 1) / ((r + 1).factorial : ℝ))) =
        ∫ z : ℝ, |scaledSIACKernel r (m + 1) h z| *
          (M * |z| ^ (r + 1) / ((r + 1).factorial : ℝ)) := by
      rw [h_neg]
      exact integral_add_left_eq_self (μ := volume)
        (fun z : ℝ ↦ |scaledSIACKernel r (m + 1) h z| *
          (M * |z| ^ (r + 1) / ((r + 1).factorial : ℝ))) x
    rw [hsub]
    have heq_z : (fun z : ℝ ↦ |scaledSIACKernel r (m + 1) h z| *
          (M * |z| ^ (r + 1) / ((r + 1).factorial : ℝ))) =
        fun z ↦ (M * h ^ (r + 1) / ((r + 1).factorial : ℝ)) *
          ((1 / |h|) * (|siacKernel r (m + 1) (z / h)| * |z / h| ^ (r + 1))) := by
      ext z
      rw [scaledSIACKernel_apply, abs_mul, abs_of_nonneg (by positivity), abs_div,
        abs_of_pos hh, div_pow]
      have hhne : h ^ (r + 1) ≠ 0 := pow_ne_zero _ hh.ne'
      field_simp [hhne]
    rw [heq_z, integral_const_mul, integral_const_mul]
    have hcv := Measure.integral_comp_div
      (fun w : ℝ ↦ |siacKernel r (m + 1) w| * |w| ^ (r + 1)) h
    rw [smul_eq_mul] at hcv
    rw [hcv, ← mul_assoc (1 / |h|) |h|, one_div_mul_cancel (abs_ne_zero.mpr hh.ne'), one_mul]
    ring
  exact h_abs_le.trans h_eval_int.le

/-- Smooth $L^2$ error bound on `[0, L]` (`0 ≤ L`) for SIAC post-processing:
$\int_0^L |u(x) - (K_h^{(r,m+1)} * u)(x)|^2\,dx \le
L \cdot \left(\frac{M \cdot C_{r,m}}{(r+1)!} h^{r+1}\right)^2$. -/
theorem intervalIntegral_sub_postProcess_sq_le_of_contDiff (r m : ℕ) {h : ℝ} (hh : 0 < h)
    {u : ℝ → ℝ} (hu : ContDiff ℝ (r + 1) u) {L : ℝ} (hL : 0 ≤ L) {M : ℝ}
    (hM : ∀ y : ℝ, |iteratedDeriv (r + 1) u y| ≤ M) :
    ∫ x in (0 : ℝ)..L, (u x - postProcess r (m + 1) h u x) ^ 2 ≤
      L * ((M * ∫ z : ℝ, |siacKernel r (m + 1) z| * |z| ^ (r + 1)) /
        ((r + 1).factorial : ℝ) * h ^ (r + 1)) ^ 2 := by
  let B : ℝ := (M * ∫ z : ℝ, |siacKernel r (m + 1) z| * |z| ^ (r + 1)) /
    ((r + 1).factorial : ℝ) * h ^ (r + 1)
  have hB0 : 0 ≤ B := by
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    have hI0 : 0 ≤ ∫ z : ℝ, |siacKernel r (m + 1) z| * |z| ^ (r + 1) :=
      integral_nonneg fun z ↦ mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _)
    dsimp [B]
    positivity
  have h_pt : ∀ x : ℝ, (u x - postProcess r (m + 1) h u x) ^ 2 ≤ B ^ 2 := fun x ↦ by
    have h1 := abs_sub_postProcess_le_of_contDiff r m hh hu hM x
    have h2 : |u x - postProcess r (m + 1) h u x| ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    simpa [sq_abs] using h2
  have h_meas : AEStronglyMeasurable (fun x : ℝ ↦ (u x - postProcess r (m + 1) h u x) ^ 2)
      (volume.restrict (Set.uIoc 0 L)) := by
    have hm1 : AEStronglyMeasurable u volume := hu.continuous.measurable.aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (postProcess r (m + 1) h u) volume := by
      have hm_prod : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ scaledSIACKernel r (m + 1) h (p.1 - p.2) * u p.2)
          (volume.prod volume) := by
        have hkm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ scaledSIACKernel r (m + 1) h (p.1 - p.2))
            (volume.prod volume) :=
          (((measurable_siacKernel r (m + 1)).comp
            ((measurable_fst.sub measurable_snd).div_const h)).const_mul
              (1 / |h|)).aestronglyMeasurable
        exact hkm.mul hm1.comp_snd
      exact hm_prod.integral_prod_right'
    exact ((hm1.sub hm2).pow 2).restrict
  have h_int : IntervalIntegrable (fun x : ℝ ↦ (u x - postProcess r (m + 1) h u x) ^ 2)
      volume 0 L := by
    refine (intervalIntegrable_const (c := B ^ 2)).mono_fun' h_meas ?_
    refine ae_of_all _ fun x ↦ ?_
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact h_pt x
  calc ∫ x in (0 : ℝ)..L, (u x - postProcess r (m + 1) h u x) ^ 2
      ≤ ∫ _ in (0 : ℝ)..L, B ^ 2 :=
        intervalIntegral.integral_mono_on hL h_int intervalIntegrable_const fun x _ ↦ h_pt x
    _ = L * B ^ 2 := by simp [smul_eq_mul]

end Papers.arxiv_2312_09592
