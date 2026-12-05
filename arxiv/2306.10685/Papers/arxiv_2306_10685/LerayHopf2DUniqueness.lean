module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dixi Wang, Cheng Yu, "Learning operators
   for identifying weak solutions to the Navier-Stokes equations", arXiv:2306.10685,
   https://arxiv.org/abs/2306.10685. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2306_10685.GalerkinLipschitz

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Uniqueness of 2D Periodic Weak Navier-Stokes Solutions (`arXiv:2306.10685`)

This module proves uniqueness of 2D periodic weak Navier-Stokes solutions in
$L^2(0, T; V) \cap L^\infty(0, T; H)$ (`Remark 3.2`, `lop83.tex:983-990`) via modal projection,
triangular Fubini identities, and an integral Gronwall argument under standard Lean axioms:

* `lerayHopf2D_unique`: any two 2D weak Navier-Stokes solutions sharing the same initial datum
  $u_0 \in H$ agree almost everywhere on $(0, T]$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real UnitAddTorus

namespace Papers.arxiv_2306_10685

section Uniqueness

private theorem intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | @insert k s hk ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert k s, f i x) = fun x ↦ f k x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert hk
    rw [hfun]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert k s, f i x) = fun x ↦ f k x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert hk
    rw [hfun, Finset.sum_insert hk, intervalIntegral.integral_add
      (hf k (Finset.mem_insert_self k s))
      (intervalIntegrable_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem norm_toL2_le_two (v : V 2) : ‖v.toL2‖ ≤ ‖v‖ := by
  have h := UnitAddTorus.PeriodicSolenoidalH1.norm_toL2_le v
  rwa [div_self Real.two_pi_pos.ne', one_mul] at h

private theorem continuous_stokesConvective_triple :
    Continuous (fun p : V 2 × V 2 × V 2 ↦ UnitAddTorus.stokesConvective p.1 p.2.1 p.2.2) := by
  obtain ⟨C, hC, hbound⟩ :=
    UnitAddTorus.exists_stokesConvective_norm_bound (d := 2) (by norm_num) (2 * Real.pi)
  rw [Metric.continuous_iff]
  intro ⟨u, v, w⟩ ε hε
  let M : ℝ := C * ((‖u‖ + 1) * (‖v‖ + 1) + (‖u‖ + 1) * (‖w‖ + 1) + (‖v‖ + 1) * (‖w‖ + 1)) + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min one_pos (div_pos hε hM), fun ⟨u', v', w'⟩ hdist ↦ ?_⟩
  have hdu : ‖u' - u‖ < min 1 (ε / M) := by
    rw [← dist_eq_norm]; exact lt_of_le_of_lt (le_max_left _ _) hdist
  have hdv : ‖v' - v‖ < min 1 (ε / M) := by
    rw [← dist_eq_norm]
    exact lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hdist
  have hdw : ‖w' - w‖ < min 1 (ε / M) := by
    rw [← dist_eq_norm]
    exact lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hdist
  have hu' : ‖u'‖ ≤ ‖u‖ + 1 := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub u' u 0
    have h2 : ‖u'‖ ≤ ‖u' - u‖ + ‖u‖ := by simpa using norm_add_le (u' - u) u
    linarith [hdu.trans_le (min_le_left _ _)]
  have hv' : ‖v'‖ ≤ ‖v‖ + 1 := by
    have h2 : ‖v'‖ ≤ ‖v' - v‖ + ‖v‖ := by simpa using norm_add_le (v' - v) v
    linarith [hdv.trans_le (min_le_left _ _)]
  have hsplit : UnitAddTorus.stokesConvective u' v' w' - UnitAddTorus.stokesConvective u v w =
      UnitAddTorus.stokesConvective (u' - u) v' w' +
      UnitAddTorus.stokesConvective u (v' - v) w' +
      UnitAddTorus.stokesConvective u v (w' - w) := by
    rw [UnitAddTorus.stokesConvective_sub_left (by norm_num),
      UnitAddTorus.stokesConvective_sub_mid (by norm_num),
      UnitAddTorus.stokesConvective_sub_right (by norm_num)]
    ring
  have hw' : ‖w'‖ ≤ ‖w‖ + 1 := by
    have h2 : ‖w'‖ ≤ ‖w' - w‖ + ‖w‖ := by simpa using norm_add_le (w' - w) w
    linarith [hdw.trans_le (min_le_left _ _)]
  rw [Real.dist_eq, hsplit]
  have h1 := hbound (u' - u) v' w'
  have h2 := hbound u (v' - v) w'
  have h3 := hbound u v (w' - w)
  have ht1 : |UnitAddTorus.stokesConvective (u' - u) v' w'| ≤
      C * (‖v‖ + 1) * (‖w‖ + 1) * ‖u' - u‖ := by
    calc |UnitAddTorus.stokesConvective (u' - u) v' w'|
        ≤ C * ‖u' - u‖ * ‖v'‖ * ‖w'‖ := h1
      _ = C * (‖v'‖ * ‖w'‖) * ‖u' - u‖ := by ring
      _ ≤ C * ((‖v‖ + 1) * (‖w‖ + 1)) * ‖u' - u‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul hv' hw' (norm_nonneg _) (by positivity)) hC.le) (norm_nonneg _)
      _ = _ := by ring
  have ht2 : |UnitAddTorus.stokesConvective u (v' - v) w'| ≤
      C * (‖u‖ + 1) * (‖w‖ + 1) * ‖v' - v‖ := by
    calc |UnitAddTorus.stokesConvective u (v' - v) w'|
        ≤ C * ‖u‖ * ‖v' - v‖ * ‖w'‖ := h2
      _ = C * (‖u‖ * ‖w'‖) * ‖v' - v‖ := by ring
      _ ≤ C * ((‖u‖ + 1) * (‖w‖ + 1)) * ‖v' - v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul (by linarith) hw' (norm_nonneg _) (by positivity)) hC.le) (norm_nonneg _)
      _ = _ := by ring
  have ht3 : |UnitAddTorus.stokesConvective u v (w' - w)| ≤
      C * (‖u‖ + 1) * (‖v‖ + 1) * ‖w' - w‖ := by
    calc |UnitAddTorus.stokesConvective u v (w' - w)|
        ≤ C * ‖u‖ * ‖v‖ * ‖w' - w‖ := h3
      _ ≤ C * (‖u‖ + 1) * (‖v‖ + 1) * ‖w' - w‖ := by
          have hmul : ‖u‖ * ‖v‖ ≤ (‖u‖ + 1) * (‖v‖ + 1) :=
            mul_le_mul (by linarith) (by linarith) (norm_nonneg _) (by positivity)
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul hC.le)
            (norm_nonneg (w' - w))
          linarith
  have habs : |UnitAddTorus.stokesConvective (u' - u) v' w' +
      UnitAddTorus.stokesConvective u (v' - v) w' +
      UnitAddTorus.stokesConvective u v (w' - w)| ≤
      |UnitAddTorus.stokesConvective (u' - u) v' w'| +
      |UnitAddTorus.stokesConvective u (v' - v) w'| +
      |UnitAddTorus.stokesConvective u v (w' - w)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  let δ := min 1 (ε / M)
  have hδ : δ ≤ ε / M := min_le_right _ _
  calc |UnitAddTorus.stokesConvective (u' - u) v' w' +
        UnitAddTorus.stokesConvective u (v' - v) w' +
        UnitAddTorus.stokesConvective u v (w' - w)|
      ≤ C * (‖v‖ + 1) * (‖w‖ + 1) * δ + C * (‖u‖ + 1) * (‖w‖ + 1) * δ +
          C * (‖u‖ + 1) * (‖v‖ + 1) * δ := by
        have h1' : C * (‖v‖ + 1) * (‖w‖ + 1) * ‖u' - u‖ ≤ C * (‖v‖ + 1) * (‖w‖ + 1) * δ :=
          mul_le_mul_of_nonneg_left hdu.le (by positivity)
        have h2' : C * (‖u‖ + 1) * (‖w‖ + 1) * ‖v' - v‖ ≤ C * (‖u‖ + 1) * (‖w‖ + 1) * δ :=
          mul_le_mul_of_nonneg_left hdv.le (by positivity)
        have h3' : C * (‖u‖ + 1) * (‖v‖ + 1) * ‖w' - w‖ ≤ C * (‖u‖ + 1) * (‖v‖ + 1) * δ :=
          mul_le_mul_of_nonneg_left hdw.le (by positivity)
        linarith
    _ = (M - 1) * δ := by dsimp only [M]; ring
    _ < M * δ := by nlinarith [lt_min one_pos (div_pos hε hM)]
    _ ≤ M * (ε / M) := mul_le_mul_of_nonneg_left hδ hM.le
    _ = ε := mul_div_cancel₀ ε hM.ne'

private theorem integral_mul_integral_Ioc {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioc 0 T) volume) (hg : IntegrableOn g (Set.Ioc 0 T) volume) :
    ∫ r in (0 : ℝ)..T, (∫ s in (0 : ℝ)..r, f s) * g r =
      ∫ s in (0 : ℝ)..T, f s * (∫ r in s..T, g r) := by
  let μ : Measure ℝ := Measure.restrict volume (Set.Ioc 0 T)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  have hS : MeasurableSet S := isClosed_le continuous_fst continuous_snd |>.measurableSet
  have hprod : Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (μ.prod μ) := hf.mul_prod hg
  have hF : Integrable (S.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2)) (μ.prod μ) :=
    hprod.indicator hS
  have h1 := MeasureTheory.integral_prod (S.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2)) hF
  have h2 := MeasureTheory.integral_prod_symm (S.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2)) hF
  have hEq : ∫ r, (∫ s, S.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (s, r) ∂μ) ∂μ =
      ∫ s, (∫ r, S.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (s, r) ∂μ) ∂μ :=
    h2.symm.trans h1
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
  have hL : ∫ r, (∫ s, S.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (s, r) ∂μ) ∂μ =
      ∫ r in Set.Ioc 0 T, (∫ s in (0 : ℝ)..r, f s) * g r := by
    refine setIntegral_congr_ae measurableSet_Ioc (Filter.Eventually.of_forall fun r hr ↦ ?_)
    have hinner : ∫ s, S.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (s, r) ∂μ =
        (∫ s in Set.Ioc 0 r, f s) * g r := by
      have hind : (fun s ↦ S.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (s, r)) =
          (Set.Iic r).indicator (fun s ↦ f s * g r) := by
        ext s; simp only [Set.indicator, S, Set.mem_ofPred_eq, Set.mem_Iic]
      rw [hind, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        show Set.Iic r ∩ Set.Ioc 0 T = Set.Ioc 0 r by
          ext s; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
          constructor
          · intro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
          · intro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hr.2⟩,
        integral_mul_const]
    rw [hinner, intervalIntegral.integral_of_le hr.1.le]
  have hR : ∫ s, (∫ r, S.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (s, r) ∂μ) ∂μ =
      ∫ s in Set.Ioc 0 T, f s * (∫ r in s..T, g r) := by
    refine setIntegral_congr_ae measurableSet_Ioc (Filter.Eventually.of_forall fun s hs ↦ ?_)
    have hinner : ∫ r, S.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (s, r) ∂μ =
        f s * (∫ r in Set.Ioc s T, g r) := by
      have hind : (fun r ↦ S.indicator (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (s, r)) =
          (Set.Ici s).indicator (fun r ↦ f s * g r) := by
        ext r; simp only [Set.indicator, S, Set.mem_ofPred_eq, Set.mem_Ici]
      rw [hind, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        show Set.Ici s ∩ Set.Ioc 0 T = Set.Icc s T by
          ext r; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
          constructor
          · intro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
          · intro ⟨h1, h2⟩; exact ⟨h1, lt_of_lt_of_le hs.1 h1, h2⟩,
        integral_Icc_eq_integral_Ioc, integral_const_mul]
    rw [hinner, intervalIntegral.integral_of_le hs.2]
  rw [← hL, ← hR]; exact hEq

private theorem sq_intervalIntegral_eq_two_mul {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioc 0 t) volume) :
    (∫ s in (0 : ℝ)..t, f s) ^ 2 = 2 * ∫ r in (0 : ℝ)..t, (∫ s in (0 : ℝ)..r, f s) * f r := by
  have hfub := integral_mul_integral_Ioc ht hf hf
  have hsplit : ∫ s in (0 : ℝ)..t, f s * (∫ r in s..t, f r) =
      (∫ s in (0 : ℝ)..t, f s) ^ 2 - ∫ s in (0 : ℝ)..t, (∫ r in (0 : ℝ)..s, f r) * f s := by
    have hpt (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
        f s * (∫ r in s..t, f r) =
          f s * (∫ r in (0 : ℝ)..t, f r) - (∫ r in (0 : ℝ)..s, f r) * f s := by
      have h1 : IntervalIntegrable f volume 0 s :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).2
          (hf.mono_set (Set.Ioc_subset_Ioc_right hs.2))
      have h2 : IntervalIntegrable f volume s t :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2).2
          (hf.mono_set (Set.Ioc_subset_Ioc_left hs.1))
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      have hmul := congrArg (f s * ·) hadd
      linarith
    have hcongr : ∫ s in (0 : ℝ)..t, f s * (∫ r in s..t, f r) =
        ∫ s in (0 : ℝ)..t, (f s * (∫ r in (0 : ℝ)..t, f r) -
          (∫ r in (0 : ℝ)..s, f r) * f s) :=
      intervalIntegral.integral_congr fun s hs ↦ hpt s (by rwa [Set.uIcc_of_le ht] at hs)
    have hF_bdd : ∃ M ≥ 0, ∀ s ∈ Set.Ioc 0 t, |∫ r in (0 : ℝ)..s, f r| ≤ M := by
      refine ⟨∫ r in Set.Ioc 0 t, |f r|, integral_nonneg fun _ ↦ abs_nonneg _, fun s hs ↦ ?_⟩
      rw [intervalIntegral.integral_of_le hs.1.le]
      exact (abs_integral_le_integral_abs).trans (setIntegral_mono_set hf.abs
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc_right hs.2)))
    have hF_cont : ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, f r) (Set.Icc 0 t) := by
      rw [← Set.uIcc_of_le ht]
      exact intervalIntegral.continuousOn_primitive_interval'
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 hf) Set.left_mem_uIcc
    have hint1 : IntervalIntegrable (fun s ↦ f s * (∫ r in (0 : ℝ)..t, f r)) volume 0 t :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 hf).mul_const _
    have hint2 : IntervalIntegrable (fun s ↦ (∫ r in (0 : ℝ)..s, f r) * f s) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
      obtain ⟨M, _, hM⟩ := hF_bdd
      exact hf.bdd_mul
        ((hF_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hM s hs)
    rw [hcongr, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_mul_const, sq]
  linarith

private theorem integral_mul_pow_integral_eq {t : ℝ} (ht : 0 ≤ t) {a : ℝ → ℝ}
    (ha : IntegrableOn a (Set.Ioc 0 t) volume) (n : ℕ) :
    ∫ r in (0 : ℝ)..t, a r * (∫ s in (0 : ℝ)..r, a s) ^ n =
      (∫ s in (0 : ℝ)..t, a s) ^ (n + 1) / (n + 1 : ℝ) := by
  induction n generalizing t with
  | zero => simp
  | succ k ih =>
    have hA_cont : ContinuousOn (fun r ↦ ∫ s in (0 : ℝ)..r, a s) (Set.Icc 0 t) := by
      rw [← Set.uIcc_of_le ht]
      exact intervalIntegral.continuousOn_primitive_interval'
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 ha) Set.left_mem_uIcc
    have hA_bdd : ∃ M ≥ 0, ∀ r ∈ Set.Ioc 0 t, |(∫ s in (0 : ℝ)..r, a s) ^ k| ≤ M := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA_cont.pow k)
      exact ⟨max M 0, le_max_right _ _, fun r hr ↦
        (hM r (Set.Ioc_subset_Icc_self hr)).trans (le_max_left _ _)⟩
    have hg : IntegrableOn (fun r ↦ a r * (∫ s in (0 : ℝ)..r, a s) ^ k) (Set.Ioc 0 t) volume := by
      obtain ⟨M, _, hM⟩ := hA_bdd
      exact (ha.bdd_mul (((hA_cont.pow k).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr; exact hM r hr)
        ).congr (Filter.Eventually.of_forall fun r ↦ mul_comm _ _)
    have hfub := integral_mul_integral_Ioc ht ha hg
    have hL : ∫ r in (0 : ℝ)..t, (∫ s in (0 : ℝ)..r, a s) * (a r * (∫ s in (0 : ℝ)..r, a s) ^ k) =
        ∫ r in (0 : ℝ)..t, a r * (∫ s in (0 : ℝ)..r, a s) ^ (k + 1) :=
      intervalIntegral.integral_congr fun r _ ↦ by ring
    have hR_pt (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
        a s * (∫ r in s..t, a r * (∫ τ in (0 : ℝ)..r, a τ) ^ k) =
          a s * ((∫ τ in (0 : ℝ)..t, a τ) ^ (k + 1) / (k + 1 : ℝ)) -
            (1 / (k + 1 : ℝ)) * (a s * (∫ τ in (0 : ℝ)..s, a τ) ^ (k + 1)) := by
      have h1 : IntervalIntegrable (fun r ↦ a r * (∫ τ in (0 : ℝ)..r, a τ) ^ k) volume 0 s :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).2
          (hg.mono_set (Set.Ioc_subset_Ioc_right hs.2))
      have h2 : IntervalIntegrable (fun r ↦ a r * (∫ τ in (0 : ℝ)..r, a τ) ^ k) volume s t :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2).2
          (hg.mono_set (Set.Ioc_subset_Ioc_left hs.1))
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      have iht := ih ht ha
      have ihs := ih hs.1 (ha.mono_set (Set.Ioc_subset_Ioc_right hs.2))
      have hsub : ∫ r in s..t, a r * (∫ τ in (0 : ℝ)..r, a τ) ^ k =
          (∫ τ in (0 : ℝ)..t, a τ) ^ (k + 1) / (k + 1 : ℝ) -
            (∫ τ in (0 : ℝ)..s, a τ) ^ (k + 1) / (k + 1 : ℝ) := by linarith
      rw [hsub]; ring
    have hR : ∫ s in (0 : ℝ)..t, a s * (∫ r in s..t, a r * (∫ τ in (0 : ℝ)..r, a τ) ^ k) =
        (∫ τ in (0 : ℝ)..t, a τ) ^ (k + 2) / (k + 1 : ℝ) -
          (1 / (k + 1 : ℝ)) * ∫ s in (0 : ℝ)..t, a s * (∫ τ in (0 : ℝ)..s, a τ) ^ (k + 1) := by
      have hcongr := intervalIntegral.integral_congr (μ := volume) fun s hs ↦
        hR_pt s (by rwa [Set.uIcc_of_le ht] at hs)
      have hint1 : IntervalIntegrable (fun s ↦ a s * ((∫ τ in (0 : ℝ)..t, a τ) ^ (k + 1) /
          (k + 1 : ℝ))) volume 0 t :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 ha).mul_const _
      have hint2 : IntervalIntegrable (fun s ↦ (1 / (k + 1 : ℝ)) *
          (a s * (∫ τ in (0 : ℝ)..s, a τ) ^ (k + 1))) volume 0 t := by
        refine IntervalIntegrable.const_mul ?_ _
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA_cont.pow (k + 1))
        exact (ha.bdd_mul (((hA_cont.pow (k + 1)).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioc) (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
                                 exact hM r (Set.Ioc_subset_Icc_self hr))
          ).congr (Filter.Eventually.of_forall fun r ↦ mul_comm _ _)
      rw [hcongr, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const_mul]
      have hpow : (∫ τ in (0 : ℝ)..t, a τ) * ((∫ τ in (0 : ℝ)..t, a τ) ^ (k + 1) / (k + 1 : ℝ)) =
          (∫ τ in (0 : ℝ)..t, a τ) ^ (k + 2) / (k + 1 : ℝ) := by ring
      rw [hpow]
    rw [hL, hR] at hfub
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
    have hsolve : ((k + 2 : ℝ) / (k + 1 : ℝ)) *
        ∫ r in (0 : ℝ)..t, a r * (∫ s in (0 : ℝ)..r, a s) ^ (k + 1) =
        (∫ s in (0 : ℝ)..t, a s) ^ (k + 2) / (k + 1 : ℝ) := by
      have hfrac : (k + 2 : ℝ) / (k + 1 : ℝ) = 1 + 1 / (k + 1 : ℝ) := by field_simp [hk1]; ring
      rw [hfrac, add_mul, one_mul]
      linarith
    have hfinal : ∫ r in (0 : ℝ)..t, a r * (∫ s in (0 : ℝ)..r, a s) ^ (k + 1) =
        (∫ s in (0 : ℝ)..t, a s) ^ (k + 2) / (k + 2 : ℝ) := by
      have := congrArg (((k + 1 : ℝ) / (k + 2 : ℝ)) * ·) hsolve
      field_simp [hk1, hk2] at this ⊢
      linarith
    have hcast : ((k + 1 : ℕ) + 1 : ℝ) = (k + 2 : ℝ) := by push_cast; ring
    rw [hcast]; exact hfinal

private theorem ae_eq_zero_of_le_integral_mul {T M : ℝ}
    {a F : ℝ → ℝ} (ha_int : IntegrableOn a (Set.Ioc 0 T) volume)
    (ha_nn : ∀ s, 0 ≤ a s)
    (hF_meas : AEStronglyMeasurable F (timeMeasure T))
    (hF_nn : ∀ s, 0 ≤ F s) (hF_bdd : ∀ᵐ s ∂(timeMeasure T), F s ≤ M)
    (hgron : ∀ᵐ t ∂(timeMeasure T), F t ≤ ∫ s in (0 : ℝ)..t, a s * F s) :
    F =ᵐ[timeMeasure T] 0 := by
  have hind (n : ℕ) : ∀ᵐ t ∂(timeMeasure T),
      F t ≤ M * (∫ s in (0 : ℝ)..t, a s) ^ n / (n.factorial : ℝ) := by
    induction n with
    | zero =>
      filter_upwards [hF_bdd] with t ht
      simpa using ht
    | succ k ih =>
      have hIoc : ∀ᵐ t ∂(timeMeasure T), t ∈ Set.Ioc 0 T := by
        rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
      filter_upwards [hgron, hIoc] with t ht htIoc
      have hsub_t : Measure.restrict volume (Set.Ioc 0 t) ≤ timeMeasure T := by
        rw [timeMeasure_def]
        exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right htIoc.2) le_rfl
      have ha_t : IntegrableOn a (Set.Ioc 0 t) volume :=
        ha_int.mono_set (Set.Ioc_subset_Ioc_right htIoc.2)
      have haF : IntegrableOn (fun s ↦ a s * F s) (Set.Ioc 0 t) volume := by
        have hF_t : ∀ᵐ s ∂(Measure.restrict volume (Set.Ioc 0 t)), ‖F s‖ ≤ M := by
          have h1 : ∀ᵐ s ∂(timeMeasure T), ‖F s‖ ≤ M := by
            filter_upwards [hF_bdd] with s hs
            rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn s)]; exact hs
          exact ae_mono hsub_t h1
        have hFm : AEStronglyMeasurable F (Measure.restrict volume (Set.Ioc 0 t)) :=
          hF_meas.mono_measure hsub_t
        exact (ha_t.bdd_mul hFm hF_t).congr (Filter.Eventually.of_forall fun s ↦ mul_comm _ _)
      have hA_cont : ContinuousOn (fun s ↦ ∫ τ in (0 : ℝ)..s, a τ) (Set.Icc 0 t) := by
        rw [← Set.uIcc_of_le htIoc.1.le]
        exact intervalIntegral.continuousOn_primitive_interval'
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le htIoc.1.le).2 ha_t) Set.left_mem_uIcc
      have hA_int : IntegrableOn (fun s ↦ a s * (∫ τ in (0 : ℝ)..s,
        a τ) ^ k) (Set.Ioc 0 t) volume := by
        obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA_cont.pow k)
        exact (ha_t.bdd_mul (((hA_cont.pow k).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioc) (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                                 exact hB s (Set.Ioc_subset_Icc_self hs))
          ).congr (Filter.Eventually.of_forall fun s ↦ mul_comm _ _)
      have hmono_ae : ∀ᵐ s ∂(Measure.restrict volume (Set.Ioc 0 t)),
          a s * F s ≤ (M / (k.factorial : ℝ)) * (a s * (∫ τ in (0 : ℝ)..s, a τ) ^ k) := by
        have ih_t : ∀ᵐ s ∂(Measure.restrict volume (Set.Ioc 0 t)),
            F s ≤ M * (∫ τ in (0 : ℝ)..s, a τ) ^ k / (k.factorial : ℝ) :=
          ae_mono hsub_t ih
        filter_upwards [ih_t] with s hs
        calc a s * F s ≤ a s * (M * (∫ τ in (0 : ℝ)..s, a τ) ^ k / (k.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hs (ha_nn s)
          _ = (M / (k.factorial : ℝ)) * (a s * (∫ τ in (0 : ℝ)..s, a τ) ^ k) := by ring
      calc F t ≤ ∫ s in (0 : ℝ)..t, a s * F s := ht
        _ = ∫ s in Set.Ioc 0 t, a s * F s := intervalIntegral.integral_of_le htIoc.1.le
        _ ≤ ∫ s in Set.Ioc 0 t, (M / (k.factorial : ℝ)) * (a s * (∫ τ in (0 : ℝ)..s, a τ) ^ k) :=
            integral_mono_ae haF (hA_int.const_mul _) hmono_ae
        _ = (M / (k.factorial : ℝ)) * ∫ s in (0 : ℝ)..t, a s * (∫ τ in (0 : ℝ)..s, a τ) ^ k := by
            rw [integral_const_mul, intervalIntegral.integral_of_le htIoc.1.le]
        _ = (M / (k.factorial : ℝ)) * ((∫ s in (0 : ℝ)..t, a s) ^ (k + 1) / (k + 1 : ℝ)) := by
            rw [integral_mul_pow_integral_eq htIoc.1.le ha_t k]
        _ = M * (∫ s in (0 : ℝ)..t, a s) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; field_simp
  filter_upwards [ae_all_iff.2 hind] with t ht
  have hle0 : F t ≤ 0 := by
    have htend : Tendsto (fun n : ℕ ↦ M * ((∫ s in (0 : ℝ)..t, a s) ^ n / (n.factorial : ℝ)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (FloorSemiring.tendsto_pow_div_factorial_atTop (∫ s in (0 : ℝ)..t, a s)).const_mul M
    exact ge_of_tendsto' htend fun n ↦ by simpa only [mul_div_assoc] using ht n
  exact le_antisymm hle0 (hF_nn t)

private theorem weakNS_mode_integral_eq {ν T : ℝ} (hT : 0 < T) {u₀ : H 2} {u : ℝ → V 2}
    (hu : IsWeakNS 2 ν T u₀ u) (k : ℕ) :
    let wk := UnitAddTorus.stokesEigenbasis 2 (by norm_num) (2 * Real.pi) k
    let wkV := UnitAddTorus.stokesEigenbasisH1 2 (by norm_num) (2 * Real.pi) k
    let lam := UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) k
    let gk : ℝ → ℝ := fun s ↦ -ν * lam * ⟪(u s).toL2, wk⟫_ℝ -
      UnitAddTorus.stokesConvective (u s) (u s) wkV
    IntegrableOn gk (Set.Ioc 0 T) volume ∧
      ∀ᵐ t ∂(timeMeasure T), ⟪(u t).toL2, wk⟫_ℝ = ⟪u₀, wk⟫_ℝ + ∫ s in (0 : ℝ)..t, gk s := by
  intro wk wkV lam gk
  obtain ⟨hu_mem2, _, hu_form⟩ := (isWeakNS_iff_stokesForm 2 ν T u₀ u).1 hu
  obtain ⟨Cb, hCb, hnormb⟩ :=
    UnitAddTorus.exists_stokesConvective_norm_bound (d := 2) (by norm_num) (2 * Real.pi)
  have hgk_int : IntegrableOn gk (Set.Ioc 0 T) volume := by
    rw [IntegrableOn, ← timeMeasure_def]
    have h1 : Integrable (fun s ↦ -ν * lam * ⟪(u s).toL2, wk⟫_ℝ) (timeMeasure T) := by
      have hinner : Integrable (fun s ↦ ⟪(u s).toL2, wk⟫_ℝ) (timeMeasure T) :=
        (hu_mem2.norm.mono'
          (UnitAddTorus.PeriodicSolenoidalH1.toL2.continuous.comp_aestronglyMeasurable
            hu_mem2.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun _ ↦ norm_toL2_le_two _)).integrable_inner
          (memLp_const wk)
      exact hinner.const_mul (-ν * lam)
    have h2 : Integrable (fun s ↦ UnitAddTorus.stokesConvective (u s) (u s) wkV) (timeMeasure T)
      := by
      refine Integrable.mono' (hu_mem2.norm.integrable_sq.const_mul (Cb * ‖wkV‖))
        (continuous_stokesConvective_triple.comp_aestronglyMeasurable
          (hu_mem2.aestronglyMeasurable.prodMk
            (hu_mem2.aestronglyMeasurable.prodMk aestronglyMeasurable_const)))
        (Filter.Eventually.of_forall fun s ↦ ?_)
      rw [Real.norm_eq_abs]
      calc |UnitAddTorus.stokesConvective (u s) (u s) wkV|
          ≤ Cb * ‖u s‖ * ‖u s‖ * ‖wkV‖ := hnormb _ _ _
        _ = Cb * ‖wkV‖ * ‖u s‖ ^ 2 := by ring
    exact h1.sub h2
  refine ⟨hgk_int, ?_⟩
  let Ck : ℝ → ℝ := fun t ↦ ⟪u₀, wk⟫_ℝ + ∫ s in (0 : ℝ)..t, gk s
  let diff : ℝ → ℝ := fun t ↦ ⟪(u t).toL2, wk⟫_ℝ - Ck t
  have hCk_cont : ContinuousOn Ck (Set.Icc 0 T) := by
    rw [← Set.uIcc_of_le hT.le]
    exact continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval'
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hgk_int) Set.left_mem_uIcc)
  have hdiff_int : IntegrableOn diff (Set.Ioc 0 T) volume := by
    have h1 : IntegrableOn (fun t ↦ ⟪(u t).toL2, wk⟫_ℝ) (Set.Ioc 0 T) volume := by
      rw [IntegrableOn, ← timeMeasure_def]
      exact (hu_mem2.norm.mono'
        (UnitAddTorus.PeriodicSolenoidalH1.toL2.continuous.comp_aestronglyMeasurable
          hu_mem2.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun _ ↦ norm_toL2_le_two _)).integrable_inner (memLp_const wk)
    have h2 : IntegrableOn Ck (Set.Ioc 0 T) volume :=
      (hCk_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact h1.sub h2
  have hae_Ioo : ∀ᵐ t ∂(Measure.restrict volume (Set.Ioo 0 T)), diff t = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hdiff_int.mono_set Set.Ioo_subset_Ioc_self).locallyIntegrableOn fun ψ hψ_cd hψ_cs hψ_sub ↦ ?_
    let η : ℝ → ℝ := fun t ↦ ∫ s in t..T, ψ s
    have hη_deriv (t : ℝ) : HasDerivAt η (-ψ t) t := by
      have heq : η = fun r ↦ (∫ s in (0 : ℝ)..T, ψ s) - ∫ s in (0 : ℝ)..r, ψ s := funext fun r ↦ by
        have h1 : IntervalIntegrable ψ volume 0 r := hψ_cd.continuous.intervalIntegrable 0 r
        have h2 : IntervalIntegrable ψ volume r T := hψ_cd.continuous.intervalIntegrable r T
        dsimp only [η]
        linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
      rw [heq]
      have hd := intervalIntegral.integral_hasDerivAt_right
        (hψ_cd.continuous.intervalIntegrable (μ := volume) 0 t)
        hψ_cd.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
        hψ_cd.continuous.continuousAt
      have hsub := (hasDerivAt_const t (∫ s in (0 : ℝ)..T, ψ s)).sub hd
      rw [zero_sub] at hsub
      exact hsub
    have hη_cd : ContDiff ℝ ∞ η := by
      have heq : η = fun r ↦ (∫ s in (0 : ℝ)..T, ψ s) - ∫ s in (0 : ℝ)..r, ψ s := funext fun r ↦ by
        have h1 : IntervalIntegrable ψ volume 0 r := hψ_cd.continuous.intervalIntegrable 0 r
        have h2 : IntervalIntegrable ψ volume r T := hψ_cd.continuous.intervalIntegrable r T
        dsimp only [η]
        linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hprim_cd : ∀ n : ℕ, ContDiff ℝ n (fun r ↦ ∫ s in (0 : ℝ)..r, ψ s) := fun n ↦ by
        induction n with
        | zero =>
          simp only [Nat.cast_zero, contDiff_zero]
          exact continuous_iff_continuousAt.2 fun r ↦
            (intervalIntegral.integral_hasDerivAt_right
              (hψ_cd.continuous.intervalIntegrable (μ := volume) 0 r)
              hψ_cd.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
              hψ_cd.continuous.continuousAt).continuousAt
        | succ m _ =>
          simp only [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
          refine ⟨fun r ↦ (intervalIntegral.integral_hasDerivAt_right
            (hψ_cd.continuous.intervalIntegrable (μ := volume) 0 r)
            hψ_cd.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
            hψ_cd.continuous.continuousAt).differentiableAt, ?_⟩
          have hd_eq : deriv (fun r ↦ ∫ s in (0 : ℝ)..r, ψ s) = ψ := funext fun r ↦
            (intervalIntegral.integral_hasDerivAt_right
              (hψ_cd.continuous.intervalIntegrable (μ := volume) 0 r)
              hψ_cd.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
              hψ_cd.continuous.continuousAt).deriv
          rw [hd_eq]; exact ⟨fun h ↦ absurd h (by simp), contDiff_infty.1 hψ_cd m⟩
      rw [heq]
      exact contDiff_const.sub (contDiff_infty.2 hprim_cd)
    have hη_zero : ∃ δ > 0, ∀ t ≥ T - δ, η t = 0 := by
      by_cases hemp : (tsupport ψ).Nonempty
      · obtain ⟨b, hb_mem, hb_max⟩ := hψ_cs.isCompact.exists_isMaxOn hemp continuousOn_id
        have hb_lt : b < T := (hψ_sub hb_mem).2
        refine ⟨(T - b) / 2, by linarith, fun t ht ↦ ?_⟩
        dsimp only [η]
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
          intervalIntegral.integral_zero]
        have hsb : b < s := by
          rcases le_total t T with htT | hTt
          · rw [Set.uIcc_of_le htT] at hs; linarith [hs.1]
          · rw [Set.uIcc_of_ge hTt] at hs; linarith [hs.1]
        by_contra hne
        have hmem : s ∈ tsupport ψ := subset_tsupport ψ hne
        have hle : s ≤ b := hb_max hmem
        linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hemp
        refine ⟨T / 2, by linarith, fun t _ ↦ ?_⟩
        dsimp only [η]
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s _ ↦ ?_,
          intervalIntegral.integral_zero]
        by_contra hne
        have hmem : s ∈ tsupport ψ := subset_tsupport ψ hne
        rw [hemp] at hmem; exact hmem
    let wkRep := UnitAddTorus.stokesEigenbasisSmoothRep 2 (by norm_num) (2 * Real.pi) k
    let φ : ℝ → UnitAddTorus (Fin 2) → Fin 2 → ℝ := fun t z i ↦ η t * wkRep z i
    have hφ : IsSmoothDivFreeTestField 2 T φ := by
      rw [isSmoothDivFreeTestField_def]
      refine ⟨fun i ↦ ?_, ?_, fun t z ↦ ?_⟩
      · have hsm := (UnitAddTorus.isSmoothPeriodicTorus_iff _ _ _).1
          (UnitAddTorus.isSmoothPeriodicTorus_stokesEigenbasisSmoothRep 2 (by norm_num)
            Real.two_pi_pos.ne' k i)
        exact (hη_cd.comp contDiff_fst).mul (hsm.comp contDiff_snd)
      · obtain ⟨δ, hδ, hη0⟩ := hη_zero
        refine ⟨δ, hδ, fun t ht z ↦ funext fun i ↦ by simp [φ, hη0 t ht]⟩
      · rw [UnitAddTorus.smoothPeriodicDiv_apply]
        dsimp only [φ]
        have hterm (i : Fin 2) :
            UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ η t * wkRep w i) i z =
              η t * UnitAddTorus.scaledTorusPartDeriv 2 (2 * Real.pi) (fun w ↦ wkRep w i) i z := by
          simp only [UnitAddTorus.scaledTorusPartDeriv_apply,
            TauCeti.UnitAddTorus.torusPartDeriv_apply, deriv_const_mul_field]
          ring
        simp_rw [hterm, ← Finset.mul_sum]
        have h0 := UnitAddTorus.smoothPeriodicDiv_stokesEigenbasisSmoothRep 2 (by norm_num)
          (2 * Real.pi) k z
        rw [UnitAddTorus.smoothPeriodicDiv_apply] at h0
        rw [h0, mul_zero]
    have hfluct (t : ℝ) : hφ.fluctSliceV t = η t • wkV := by
      refine UnitAddTorus.PeriodicSolenoidalH1.toL2_injective ?_
      refine ext_inner_left ℝ fun x ↦ ?_
      have hwkV_toL2' : wkV.toL2 = wk :=
        UnitAddTorus.stokesEigenbasisH1_toL2 2 (by norm_num) (2 * Real.pi) k
      rw [hφ.inner_fluctSliceV_L2_eq x t, map_smul, hwkV_toL2',
        inner_smul_right, UnitAddTorus.PeriodicSolenoidalL2.inner_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae
        ((UnitAddTorus.stokesEigenbasis_comp_ae_eq_smoothRep 2 (by norm_num) (2 * Real.pi) k i
          ).mono fun z hz ↦ ?_)
      dsimp only [φ, wkRep]
      rw [hz, RCLike.inner_apply, RCLike.conj_to_real]; ring
    have hfluctDt (t : ℝ) : hφ.fluctDtSliceV t = (-ψ t) • wkV := by
      refine UnitAddTorus.PeriodicSolenoidalH1.toL2_injective ?_
      refine (UnitAddTorus.stokesEigenbasis 2 (by norm_num) (2 * Real.pi)).repr.injective ?_
      ext j
      simp only [HilbertBasis.repr_apply_apply]
      have hwkV_toL2' : wkV.toL2 = wk :=
        UnitAddTorus.stokesEigenbasisH1_toL2 2 (by norm_num) (2 * Real.pi) k
      rw [← UnitAddTorus.stokesEigenbasisH1_toL2 2 (by norm_num) (2 * Real.pi) j,
        hφ.inner_fluctDtSliceV_eq _ t, map_smul, hwkV_toL2',
        inner_smul_right, UnitAddTorus.PeriodicSolenoidalL2.inner_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae
        ((UnitAddTorus.stokesEigenbasis_comp_ae_eq_smoothRep 2 (by norm_num) (2 * Real.pi) k i
          ).mono fun z hz ↦ ?_)
      have hd : deriv (fun r ↦ φ r z i) t = -ψ t * wkRep z i :=
        ((hη_deriv t).mul_const (wkRep z i)).deriv
      dsimp only; rw [hd, hz, RCLike.inner_apply, RCLike.conj_to_real]; ring
    have hweak := hu_form φ hφ
    simp_rw [hfluct, hfluctDt, map_smul, inner_smul_right,
      UnitAddTorus.stokesConvective_smul_right] at hweak
    have hwkV_toL2 : wkV.toL2 = wk := UnitAddTorus.stokesEigenbasisH1_toL2 2 (by norm_num)
      (2 * Real.pi) k
    have hinner_wkV (v : V 2) : ⟪v, wkV⟫_ℝ = lam * ⟪v.toL2, wk⟫_ℝ :=
      UnitAddTorus.inner_stokesEigenbasisH1_right 2 (by norm_num) (2 * Real.pi) v k
    simp_rw [hwkV_toL2, hinner_wkV] at hweak
    have hweak' : ∫ t in (0 : ℝ)..T, ψ t * ⟪(u t).toL2, wk⟫_ℝ =
        η 0 * ⟪u₀, wk⟫_ℝ + ∫ t in (0 : ℝ)..T, gk t * η t := by
      have h1 : -(∫ t in (0 : ℝ)..T, -ψ t * ⟪(u t).toL2, wk⟫_ℝ) =
          ∫ t in (0 : ℝ)..T, ψ t * ⟪(u t).toL2, wk⟫_ℝ := by
        have : (fun t ↦ -ψ t * ⟪(u t).toL2, wk⟫_ℝ) = fun t ↦ -(ψ t * ⟪(u t).toL2, wk⟫_ℝ) := by
          ext t; ring
        rw [this, intervalIntegral.integral_neg, neg_neg]
      have hint_b : IntervalIntegrable (fun t ↦ η t *
          UnitAddTorus.stokesConvective (u t) (u t) wkV) volume 0 T := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hη_cd.continuous.continuousOn
        have hb_int : IntegrableOn (fun t ↦ UnitAddTorus.stokesConvective (u t) (u t) wkV)
            (Set.Ioc 0 T) volume := by
          rw [IntegrableOn, ← timeMeasure_def]
          refine Integrable.mono' (hu_mem2.norm.integrable_sq.const_mul (Cb * ‖wkV‖))
            (continuous_stokesConvective_triple.comp_aestronglyMeasurable
              (hu_mem2.aestronglyMeasurable.prodMk
                (hu_mem2.aestronglyMeasurable.prodMk aestronglyMeasurable_const)))
            (Filter.Eventually.of_forall fun s ↦ ?_)
          rw [Real.norm_eq_abs]
          calc |UnitAddTorus.stokesConvective (u s) (u s) wkV|
              ≤ Cb * ‖u s‖ * ‖u s‖ * ‖wkV‖ := hnormb _ _ _
            _ = Cb * ‖wkV‖ * ‖u s‖ ^ 2 := by ring
        exact hb_int.bdd_mul hη_cd.continuous.aestronglyMeasurable
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
              exact hM t (Set.Ioc_subset_Icc_self ht))
      have hint_v : IntervalIntegrable (fun t ↦ η t * (lam * ⟪(u t).toL2, wk⟫_ℝ)) volume 0 T := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hη_cd.continuous.continuousOn
        have hv_int : IntegrableOn (fun t ↦ lam * ⟪(u t).toL2, wk⟫_ℝ) (Set.Ioc 0 T) volume := by
          rw [IntegrableOn, ← timeMeasure_def]
          exact ((hu_mem2.norm.mono'
            (UnitAddTorus.PeriodicSolenoidalH1.toL2.continuous.comp_aestronglyMeasurable
              hu_mem2.aestronglyMeasurable)
            (Filter.Eventually.of_forall fun _ ↦ norm_toL2_le_two _)).integrable_inner
            (memLp_const wk)).const_mul lam
        exact hv_int.bdd_mul hη_cd.continuous.aestronglyMeasurable
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
              exact hM t (Set.Ioc_subset_Icc_self ht))
      have hcomb : (∫ t in (0 : ℝ)..T, η t * UnitAddTorus.stokesConvective (u t) (u t) wkV) +
          ν * (∫ t in (0 : ℝ)..T, η t * (lam * ⟪(u t).toL2, wk⟫_ℝ)) =
          -(∫ t in (0 : ℝ)..T, gk t * η t) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint_b
          (hint_v.const_mul ν), ← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [gk]; ring
      linarith
    have hCk_int_eq : ∫ t in (0 : ℝ)..T, ψ t * Ck t =
        η 0 * ⟪u₀, wk⟫_ℝ + ∫ s in (0 : ℝ)..T, gk s * η s := by
      have hfub := integral_mul_integral_Ioc hT.le hgk_int
        (hψ_cd.continuous.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      have h1 : IntervalIntegrable (fun t ↦ ψ t * ⟪u₀, wk⟫_ℝ) volume 0 T :=
        (hψ_cd.continuous.intervalIntegrable 0 T).mul_const _
      have h2 : IntervalIntegrable (fun t ↦ (∫ s in (0 : ℝ)..t, gk s) * ψ t) volume 0 T := by
        have hpc : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, gk s) (Set.Icc 0 T) := by
          rw [← Set.uIcc_of_le hT.le]
          exact intervalIntegral.continuousOn_primitive_interval'
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hgk_int) Set.left_mem_uIcc
        exact (hpc.mul hψ_cd.continuous.continuousOn).intervalIntegrable_of_Icc hT.le
      have hexp : (fun t ↦ ψ t * Ck t) =
          fun t ↦ ψ t * ⟪u₀, wk⟫_ℝ + (∫ s in (0 : ℝ)..t, gk s) * ψ t := by
        ext t; dsimp only [Ck]; ring
      rw [hexp, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_mul_const, hfub]
    have hzero_Ioc : ∫ t in (0 : ℝ)..T, ψ t * diff t = 0 := by
      have h1 : IntervalIntegrable (fun t ↦ ψ t * ⟪(u t).toL2, wk⟫_ℝ) volume 0 T := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_cd.continuous.continuousOn
        have hu_int : IntegrableOn (fun t ↦ ⟪(u t).toL2, wk⟫_ℝ) (Set.Ioc 0 T) volume := by
          rw [IntegrableOn, ← timeMeasure_def]
          exact (hu_mem2.norm.mono'
            (UnitAddTorus.PeriodicSolenoidalH1.toL2.continuous.comp_aestronglyMeasurable
              hu_mem2.aestronglyMeasurable)
            (Filter.Eventually.of_forall fun _ ↦ norm_toL2_le_two _)).integrable_inner
            (memLp_const wk)
        exact hu_int.bdd_mul hψ_cd.continuous.aestronglyMeasurable
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
              exact hM t (Set.Ioc_subset_Icc_self ht))
      have h2 : IntervalIntegrable (fun t ↦ ψ t * Ck t) volume 0 T :=
        (hψ_cd.continuous.continuousOn.mul hCk_cont).intervalIntegrable_of_Icc hT.le
      have hsub : (fun t ↦ ψ t * diff t) = fun t ↦ ψ t * ⟪(u t).toL2, wk⟫_ℝ - ψ t * Ck t := by
        ext t; dsimp only [diff]; ring
      rw [hsub, intervalIntegral.integral_sub h1 h2, hweak', hCk_int_eq, sub_self]
    have hsupp_eq : ∫ t, ψ t • diff t = ∫ t in (0 : ℝ)..T, ψ t * diff t := by
      rw [intervalIntegral.integral_of_le hT.le, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [smul_eq_mul, Set.indicator]
      split_ifs with ht
      · rfl
      · have hψ0 : ψ t = 0 := by
          by_contra hne
          exact ht (Set.Ioo_subset_Ioc_self (hψ_sub (subset_tsupport ψ hne)))
        rw [hψ0, zero_mul]
    rw [hsupp_eq, hzero_Ioc]
  have hIoc_eq : Measure.restrict volume (Set.Ioo 0 T) = timeMeasure T := by
    rw [timeMeasure_def]; exact Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rw [← hIoc_eq]
  exact hae_Ioo.mono fun t ht ↦ sub_eq_zero.1 ht

private theorem weakNS_diff_mode_energy_eq {ν T : ℝ} {u v : ℝ → V 2}
    (hw_mem2 : MemLp (fun s ↦ u s - v s) 2 (timeMeasure T))
    (hmode : ∀ k : ℕ,
      let wk := UnitAddTorus.stokesEigenbasis 2 (by norm_num) (2 * Real.pi) k
      let wkV := UnitAddTorus.stokesEigenbasisH1 2 (by norm_num) (2 * Real.pi) k
      let lam := UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) k
      let dk : ℝ → ℝ := fun s ↦ -ν * lam * ⟪(u s - v s).toL2, wk⟫_ℝ -
        UnitAddTorus.stokesConvective (u s) (u s) wkV +
        UnitAddTorus.stokesConvective (v s) (v s) wkV
      IntegrableOn dk (Set.Ioc 0 T) volume ∧
        ∀ᵐ t ∂(timeMeasure T), ⟪(u t - v t).toL2, wk⟫_ℝ = ∫ s in (0 : ℝ)..t, dk s)
    (m : ℕ) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    let w : ℝ → V 2 := fun s ↦ u s - v s
    let wk (k : ℕ) := UnitAddTorus.stokesEigenbasis 2 (by norm_num) (2 * Real.pi) k
    let wkV (k : ℕ) := UnitAddTorus.stokesEigenbasisH1 2 (by norm_num) (2 * Real.pi) k
    let lam (k : ℕ) := UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) k
    let dk (k : ℕ) (s : ℝ) : ℝ := -ν * lam k * ⟪(w s).toL2, wk k⟫_ℝ -
      UnitAddTorus.stokesConvective (u s) (u s) (wkV k) +
      UnitAddTorus.stokesConvective (v s) (v s) (wkV k)
    let Dk (k : ℕ) (r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, dk k s
    (1 / 2 : ℝ) * ∑ k ∈ Finset.range m, (Dk k t) ^ 2 +
        ν * ∫ s in (0 : ℝ)..t,
          ‖UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m (w s)‖ ^ 2 =
      ∫ s in (0 : ℝ)..t,
        (UnitAddTorus.stokesConvective (v s) (v s)
            (UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m (w s)) -
          UnitAddTorus.stokesConvective (u s) (u s)
            (UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m (w s))) := by
  intro w wk wkV lam dk Dk
  have hsub_t : Measure.restrict volume (Set.Ioc 0 t) ≤ timeMeasure T := by
    rw [timeMeasure_def]
    exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl
  have hsq_k (k : ℕ) : (1 / 2 : ℝ) * (Dk k t) ^ 2 =
      ∫ s in (0 : ℝ)..t, ⟪(w s).toL2, wk k⟫_ℝ * dk k s := by
    have hsq := sq_intervalIntegral_eq_two_mul ht.1.le
      ((hmode k).1.mono_set (Set.Ioc_subset_Ioc_right ht.2))
    have hcongr : ∫ s in (0 : ℝ)..t, Dk k s * dk k s =
        ∫ s in (0 : ℝ)..t, ⟪(w s).toL2, wk k⟫_ℝ * dk k s := by
      rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
      refine integral_congr_ae ?_
      have hae_t : ∀ᵐ s ∂(Measure.restrict volume (Set.Ioc 0 t)), ⟪(w s).toL2, wk k⟫_ℝ = Dk k s :=
        ae_mono hsub_t (hmode k).2
      filter_upwards [hae_t] with s hs
      rw [hs]
    dsimp only [Dk] at hcongr ⊢
    linarith
  have hint_k (k : ℕ) : IntervalIntegrable (fun s ↦ ⟪(w s).toL2,
      wk k⟫_ℝ * dk k s) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le]
    have hD_cont : ContinuousOn (Dk k) (Set.Icc 0 t) := by
      rw [← Set.uIcc_of_le ht.1.le]
      exact intervalIntegral.continuousOn_primitive_interval'
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2
          ((hmode k).1.mono_set (Set.Ioc_subset_Ioc_right ht.2))) Set.left_mem_uIcc
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hD_cont
    have hD_int : IntegrableOn (fun s ↦ Dk k s * dk k s) (Set.Ioc 0 t) volume :=
      ((hmode k).1.mono_set (Set.Ioc_subset_Ioc_right ht.2)).bdd_mul
        ((hD_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            exact hM s (Set.Ioc_subset_Icc_self hs))
    refine hD_int.congr ?_
    filter_upwards [ae_mono hsub_t (hmode k).2] with s hs
    rw [hs]
  have hsum_int : (1 / 2 : ℝ) * ∑ k ∈ Finset.range m, (Dk k t) ^ 2 =
      ∫ s in (0 : ℝ)..t, ∑ k ∈ Finset.range m, ⟪(w s).toL2, wk k⟫_ℝ * dk k s := by
    rw [Finset.mul_sum, intervalIntegral_finset_sum (Finset.range m) (fun k _ ↦ hint_k k)]
    exact Finset.sum_congr rfl fun k _ ↦ hsq_k k
  have hpt_id (s : ℝ) :
      ∑ k ∈ Finset.range m, ⟪(w s).toL2, wk k⟫_ℝ * dk k s =
        -ν * ‖UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m (w s)‖ ^ 2 +
          (UnitAddTorus.stokesConvective (v s) (v s)
              (UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m (w s)) -
            UnitAddTorus.stokesConvective (u s) (u s)
              (UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m (w s))) := by
    let Pm := UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m (w s)
    have hPm : Pm = ∑ k ∈ Finset.range m, ⟪(w s).toL2, wk k⟫_ℝ • wkV k := by
      dsimp only [Pm]; rw [UnitAddTorus.galerkinProjH1_apply_eq]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm]
    have hnormPm : ‖Pm‖ ^ 2 = ∑ k ∈ Finset.range m, lam k * ⟪(w s).toL2, wk k⟫_ℝ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hPm, sum_inner]
      refine Finset.sum_congr rfl fun k hk_mem ↦ ?_
      rw [inner_sum]
      have hterm (j : ℕ) : ⟪⟪(w s).toL2, wk k⟫_ℝ • wkV k, ⟪(w s).toL2, wk j⟫_ℝ • wkV j⟫_ℝ =
          if k = j then lam k * ⟪(w s).toL2, wk k⟫_ℝ ^ 2 else 0 := by
        rw [inner_smul_left, inner_smul_right, UnitAddTorus.inner_stokesEigenbasisH1_eq]
        split_ifs with hkj
        · subst hkj; rw [RCLike.conj_to_real]; ring
        · rw [mul_zero, mul_zero]
      simp_rw [hterm, Finset.sum_ite_eq]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hk_mem h
    have hconv_sum (a : V 2) : UnitAddTorus.stokesConvective a a Pm =
        ∑ k ∈ Finset.range m, ⟪(w s).toL2,
          wk k⟫_ℝ * UnitAddTorus.stokesConvective a a (wkV k) := by
      rw [hPm]
      have hs : ∀ S : Finset ℕ, UnitAddTorus.stokesConvective a a
          (∑ k ∈ S, ⟪(w s).toL2, wk k⟫_ℝ • wkV k) =
          ∑ k ∈ S, ⟪(w s).toL2, wk k⟫_ℝ * UnitAddTorus.stokesConvective a a (wkV k) := by
        intro S; classical
        induction S using Finset.induction_on with
        | empty => simp [UnitAddTorus.stokesConvective_zero_right]
        | @insert x S hx ih =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx,
            UnitAddTorus.stokesConvective_add_right (by norm_num),
            UnitAddTorus.stokesConvective_smul_right, ih]
      exact hs (Finset.range m)
    rw [hnormPm, hconv_sum (v s), hconv_sum (u s), Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [dk]; ring
  have hint_norm : IntervalIntegrable
      (fun s ↦ ‖UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m (w s)‖ ^ 2)
      volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le]
    have hT' : IntegrableOn (fun s ↦ ‖w s‖ ^ 2) (Set.Ioc 0 T) volume := by
      rw [IntegrableOn, ← timeMeasure_def]; exact hw_mem2.norm.integrable_sq
    refine (hT'.mono_set (Set.Ioc_subset_Ioc_right ht.2)).mono' ?_ (Filter.Eventually.of_forall
      fun s ↦ ?_)
    · exact (((UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m
        ).continuous.comp_aestronglyMeasurable
        (hw_mem2.aestronglyMeasurable.mono_measure hsub_t)).norm).pow 2
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (UnitAddTorus.norm_galerkinProjH1_le 2 (by norm_num) (2 * Real.pi) m (w s)) 2
  have hint_rhs : IntervalIntegrable (fun s ↦
      UnitAddTorus.stokesConvective (v s) (v s)
          (UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m (w s)) -
        UnitAddTorus.stokesConvective (u s) (u s)
          (UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m (w s))) volume 0 t := by
    have h1 : IntervalIntegrable (fun s ↦ ∑ k ∈ Finset.range m, ⟪(w s).toL2, wk k⟫_ℝ * dk k s)
        volume 0 t := intervalIntegrable_finset_sum (Finset.range m) fun k _ ↦ hint_k k
    have hrew : (fun s ↦ UnitAddTorus.stokesConvective (v s) (v s)
          (UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m (w s)) -
        UnitAddTorus.stokesConvective (u s) (u s)
          (UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m (w s))) =
        fun s ↦ (∑ k ∈ Finset.range m, ⟪(w s).toL2, wk k⟫_ℝ * dk k s) +
          ν * ‖UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m (w s)‖ ^ 2 := by
      ext s; linarith [hpt_id s]
    rw [hrew]; exact h1.add (hint_norm.const_mul ν)
  rw [hsum_int, intervalIntegral.integral_congr fun s _ ↦ hpt_id s,
    intervalIntegral.integral_add (hint_norm.const_mul (-ν)) hint_rhs,
    intervalIntegral.integral_const_mul]
  linarith

private theorem weakNS_diff_energy_limit_eq {ν T M C2 : ℝ} (hM_nn : 0 ≤ M) (hC2 : 0 < C2)
    {u v : ℝ → V 2} (hu_mem2 : MemLp u 2 (timeMeasure T)) (hv_mem2 : MemLp v 2 (timeMeasure T))
    (hu_bdd : ∀ᵐ s ∂(timeMeasure T), ‖(u s).toL2‖ ≤ M)
    (hv_bdd : ∀ᵐ s ∂(timeMeasure T), ‖(v s).toL2‖ ≤ M)
    (hb2 : ∀ a b c : V 2, |UnitAddTorus.stokesConvective a b c| ≤
      C2 * Real.sqrt (‖a.toL2‖ * ‖a‖) * ‖b‖ * Real.sqrt (‖c.toL2‖ * ‖c‖))
    {Dk : ℕ → ℝ → ℝ} {t : ℝ} (htIoc : t ∈ Set.Ioc 0 T)
    (ht_modes : ∀ k : ℕ, ⟪(u t - v t).toL2,
      UnitAddTorus.stokesEigenbasis 2 (by norm_num) (2 * Real.pi) k⟫_ℝ = Dk k t)
    (hmode_sum : ∀ m : ℕ,
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range m, (Dk k t) ^ 2 +
          ν * ∫ s in (0 : ℝ)..t,
            ‖UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m (u s - v s)‖ ^ 2 =
        ∫ s in (0 : ℝ)..t,
          (UnitAddTorus.stokesConvective (v s) (v s)
              (UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m (u s - v s)) -
            UnitAddTorus.stokesConvective (u s) (u s)
              (UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m (u s - v s)))) :
    (1 / 2 : ℝ) * ‖(u t - v t).toL2‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, ‖u s - v s‖ ^ 2 =
      ∫ s in (0 : ℝ)..t, -UnitAddTorus.stokesConvective (u s - v s) (u s) (u s - v s) := by
  let w : ℝ → V 2 := fun s ↦ u s - v s
  have hw_mem2 : MemLp w 2 (timeMeasure T) := hu_mem2.sub hv_mem2
  have hw_bdd : ∀ᵐ s ∂(timeMeasure T), ‖(w s).toL2‖ ≤ 2 * M := by
    filter_upwards [hu_bdd, hv_bdd] with s h1 h2
    dsimp only [w]; rw [map_sub]
    linarith [norm_sub_le (u s).toL2 (v s).toL2]
  let μt : Measure ℝ := Measure.restrict volume (Set.Ioc 0 t)
  have hsub : μt ≤ timeMeasure T := by
    rw [timeMeasure_def]; exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right htIoc.2) le_rfl
  have hlim1 : Tendsto (fun m ↦ (1 / 2 : ℝ) * ∑ k ∈ Finset.range m, (Dk k t) ^ 2) atTop
      (𝓝 ((1 / 2 : ℝ) * ‖(w t).toL2‖ ^ 2)) := by
    have heq (m : ℕ) : ∑ k ∈ Finset.range m, (Dk k t) ^ 2 =
        ‖UnitAddTorus.galerkinProj 2 (by norm_num) (2 * Real.pi) m (w t).toL2‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, UnitAddTorus.galerkinProj_apply, sum_inner]
      refine Finset.sum_congr rfl fun k hk_mem ↦ ?_
      rw [inner_sum]
      have hterm (j : ℕ) :
          ⟪⟪UnitAddTorus.stokesEigenbasis 2 (by norm_num) (2 * Real.pi) k, (w t).toL2⟫_ℝ •
              UnitAddTorus.stokesEigenbasis 2 (by norm_num) (2 * Real.pi) k,
            ⟪UnitAddTorus.stokesEigenbasis 2 (by norm_num) (2 * Real.pi) j, (w t).toL2⟫_ℝ •
              UnitAddTorus.stokesEigenbasis 2 (by norm_num) (2 * Real.pi) j⟫_ℝ =
            if k = j then (Dk k t) ^ 2 else 0 := by
        have horth : ⟪UnitAddTorus.stokesEigenbasis 2 (by norm_num) (2 * Real.pi) k,
            UnitAddTorus.stokesEigenbasis 2 (by norm_num) (2 * Real.pi) j⟫_ℝ =
            if k = j then 1 else 0 :=
          orthonormal_iff_ite.1
            (UnitAddTorus.stokesEigenbasis 2 (by norm_num) (2 * Real.pi)).orthonormal k j
        rw [inner_smul_left, inner_smul_right, horth]
        split_ifs with hkj
        · subst hkj
          rw [mul_one, RCLike.conj_to_real, real_inner_comm, ht_modes k, sq]
        · rw [mul_zero, mul_zero]
      simp_rw [hterm, Finset.sum_ite_eq]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hk_mem h).symm
    simp_rw [heq]
    exact (((UnitAddTorus.tendsto_galerkinProj 2 (by norm_num) (2 * Real.pi)
      (w t).toL2).norm).pow 2).const_mul (1 / 2 : ℝ)
  have hlim2 : Tendsto (fun m ↦ ∫ s in (0 : ℝ)..t,
        ‖UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m (w s)‖ ^ 2) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, ‖w s‖ ^ 2)) := by
    simp_rw [intervalIntegral.integral_of_le htIoc.1.le]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun s ↦ ‖w s‖ ^ 2)
      (fun m ↦ (((UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m
        ).continuous.comp_aestronglyMeasurable (hw_mem2.aestronglyMeasurable.mono_measure hsub)
        ).norm).pow 2)
      (hw_mem2.norm.integrable_sq.mono_measure hsub)
      (fun m ↦ Filter.Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (UnitAddTorus.norm_galerkinProjH1_le 2 (by norm_num) (2 * Real.pi) m (w s)) 2)
      (Filter.Eventually.of_forall fun s ↦
        ((UnitAddTorus.tendsto_galerkinProjH1 2 (by norm_num) (2 * Real.pi) (w s)).norm).pow 2)
  have hlim_rhs : Tendsto (fun m ↦ ∫ s in (0 : ℝ)..t,
        (UnitAddTorus.stokesConvective (v s) (v s)
            (UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m (w s)) -
          UnitAddTorus.stokesConvective (u s) (u s)
            (UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m (w s)))) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, -UnitAddTorus.stokesConvective (w s) (u s) (w s))) := by
    simp_rw [intervalIntegral.integral_of_le htIoc.1.le]
    let dom : ℝ → ℝ :=
      fun s ↦ C2 * Real.sqrt (2 * M ^ 2) * (‖v s‖ ^ 2 + ‖u s‖ ^ 2 + 2 * ‖w s‖ ^ 2)
    have hdom_int : Integrable dom μt :=
      (((hv_mem2.norm.integrable_sq.add hu_mem2.norm.integrable_sq).add
        (hw_mem2.norm.integrable_sq.const_mul 2)).const_mul _).mono_measure hsub
    have halg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a * Real.sqrt (a * b) ≤ a ^ 2 + b ^ 2 := by
      rcases le_total a b with hab | hba
      · calc a * Real.sqrt (a * b) ≤ b * Real.sqrt (b * b) :=
              mul_le_mul hab (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hab hb))
                (Real.sqrt_nonneg _) hb
          _ = b ^ 2 := by rw [← sq, Real.sqrt_sq hb, sq]
          _ ≤ a ^ 2 + b ^ 2 := by linarith [sq_nonneg a]
      · calc a * Real.sqrt (a * b) ≤ a * Real.sqrt (a * a) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hba ha)) ha
          _ = a ^ 2 := by rw [← sq, Real.sqrt_sq ha, sq]
          _ ≤ a ^ 2 + b ^ 2 := by linarith [sq_nonneg b]
    have hbound_one (a : V 2) (haL2 : ‖a.toL2‖ ≤ M) (m : ℕ) (s : ℝ)
        (hwL2 : ‖(w s).toL2‖ ≤ 2 * M) :
        |UnitAddTorus.stokesConvective a a
            (UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m (w s))| ≤
          C2 * Real.sqrt (2 * M ^ 2) * (‖a‖ ^ 2 + ‖w s‖ ^ 2) := by
      let Pm := UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m (w s)
      have hPmL2 : ‖Pm.toL2‖ ≤ 2 * M := by
        dsimp only [Pm]; rw [UnitAddTorus.galerkinProj_toL2]
        exact (UnitAddTorus.norm_galerkinProj_le 2 (by norm_num) (2 * Real.pi) m
          (w s).toL2).trans hwL2
      have hPmV : ‖Pm‖ ≤ ‖w s‖ :=
        UnitAddTorus.norm_galerkinProjH1_le 2 (by norm_num) (2 * Real.pi) m (w s)
      calc |UnitAddTorus.stokesConvective a a Pm|
          ≤ C2 * Real.sqrt (‖a.toL2‖ * ‖a‖) * ‖a‖ * Real.sqrt (‖Pm.toL2‖ * ‖Pm‖) := hb2 a a Pm
        _ ≤ C2 * Real.sqrt (M * ‖a‖) * ‖a‖ * Real.sqrt ((2 * M) * ‖w s‖) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right haL2 (norm_nonneg _))) hC2.le)
              (norm_nonneg _))
              (Real.sqrt_le_sqrt (mul_le_mul hPmL2 hPmV (norm_nonneg _) (by positivity)))
              (Real.sqrt_nonneg _) (by positivity)
        _ = C2 * Real.sqrt (2 * M ^ 2) * (‖a‖ * Real.sqrt (‖a‖ * ‖w s‖)) := by
            rw [Real.sqrt_mul hM_nn, Real.sqrt_mul (by positivity : 0 ≤ 2 * M),
              Real.sqrt_mul (norm_nonneg a)]
            have hM2 : Real.sqrt (2 * M ^ 2) = Real.sqrt M * Real.sqrt (2 * M) := by
              rw [← Real.sqrt_mul hM_nn]; congr 1; ring
            rw [hM2]; ring
        _ ≤ C2 * Real.sqrt (2 * M ^ 2) * (‖a‖ ^ 2 + ‖w s‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (halg (norm_nonneg a) (norm_nonneg (w s))) (by positivity)
    refine MeasureTheory.tendsto_integral_of_dominated_convergence dom ?_ hdom_int ?_ ?_
    · intro m
      have hPm_m := (UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m
        ).continuous.comp_aestronglyMeasurable (hw_mem2.aestronglyMeasurable.mono_measure hsub)
      exact (continuous_stokesConvective_triple.comp_aestronglyMeasurable
          ((hv_mem2.aestronglyMeasurable.mono_measure hsub).prodMk
            ((hv_mem2.aestronglyMeasurable.mono_measure hsub).prodMk hPm_m))).sub
        (continuous_stokesConvective_triple.comp_aestronglyMeasurable
          ((hu_mem2.aestronglyMeasurable.mono_measure hsub).prodMk
            ((hu_mem2.aestronglyMeasurable.mono_measure hsub).prodMk hPm_m)))
    · intro m
      filter_upwards [ae_mono hsub hu_bdd, ae_mono hsub hv_bdd, ae_mono hsub hw_bdd]
        with s hsu hsv hsw
      rw [Real.norm_eq_abs]
      have h1 := hbound_one (v s) hsv m s hsw
      have h2 := hbound_one (u s) hsu m s hsw
      have h3 := abs_sub
        (UnitAddTorus.stokesConvective (v s) (v s)
          (UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m (w s)))
        (UnitAddTorus.stokesConvective (u s) (u s)
          (UnitAddTorus.galerkinProjH1 2 (by norm_num) (2 * Real.pi) m (w s)))
      dsimp only [dom]; linarith
    · refine Filter.Eventually.of_forall fun s ↦ ?_
      have hconv_id : UnitAddTorus.stokesConvective (v s) (v s) (w s) -
          UnitAddTorus.stokesConvective (u s) (u s) (w s) =
          -UnitAddTorus.stokesConvective (w s) (u s) (w s) := by
        have h1 := UnitAddTorus.stokesConvective_sub_left (by norm_num) (u s) (v s) (u s) (w s)
        have h2 := UnitAddTorus.stokesConvective_sub_mid (by norm_num) (v s) (u s) (v s) (w s)
        have h3 := UnitAddTorus.stokesConvective_self (by norm_num) (v s) (w s)
        dsimp only [w] at h1 h2 h3 ⊢; linarith
      rw [← hconv_id]
      have hP := UnitAddTorus.tendsto_galerkinProjH1 2 (by norm_num) (2 * Real.pi) (w s)
      exact ((continuous_stokesConvective_triple.tendsto (v s, v s, w s)).comp
          (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hP))).sub
        ((continuous_stokesConvective_triple.tendsto (u s, u s, w s)).comp
          (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hP)))
  exact tendsto_nhds_unique ((hlim1.add (hlim2.const_mul ν)).congr hmode_sum) hlim_rhs

private theorem weakNS_diff_gronwall_step {ν T M Cs : ℝ} (hν : 0 < ν)
    {u w : ℝ → V 2} (hu_mem2 : MemLp u 2 (timeMeasure T)) (hw_mem2 : MemLp w 2 (timeMeasure T))
    (hw_bdd : ∀ᵐ s ∂(timeMeasure T), ‖(w s).toL2‖ ≤ 2 * M)
    (hbs : ∀ a b : V 2, |UnitAddTorus.stokesConvective a b a| ≤ Cs * ‖a.toL2‖ * ‖a‖ * ‖b‖)
    {t : ℝ} (htIoc : t ∈ Set.Ioc 0 T)
    (hEq_t : (1 / 2 : ℝ) * ‖(w t).toL2‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, ‖w s‖ ^ 2 =
      ∫ s in (0 : ℝ)..t, -UnitAddTorus.stokesConvective (w s) (u s) (w s)) :
    ‖(w t).toL2‖ ^ 2 ≤ ∫ s in (0 : ℝ)..t, ((Cs ^ 2 / ν) * ‖u s‖ ^ 2) * ‖(w s).toL2‖ ^ 2 := by
  let μt : Measure ℝ := Measure.restrict volume (Set.Ioc 0 t)
  have hsub : μt ≤ timeMeasure T := by
    rw [timeMeasure_def]; exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right htIoc.2) le_rfl
  have hpt_young (s : ℝ) : -UnitAddTorus.stokesConvective (w s) (u s) (w s) ≤
      (ν / 2) * ‖w s‖ ^ 2 + (Cs ^ 2 / (2 * ν)) * ‖u s‖ ^ 2 * ‖(w s).toL2‖ ^ 2 := by
    have hb := (neg_le_abs _).trans (hbs (w s) (u s))
    have hid : 2 * ν * ((ν / 2) * ‖w s‖ ^ 2 +
          (Cs ^ 2 / (2 * ν)) * ‖u s‖ ^ 2 * ‖(w s).toL2‖ ^ 2) =
        ν ^ 2 * ‖w s‖ ^ 2 + Cs ^ 2 * ‖u s‖ ^ 2 * ‖(w s).toL2‖ ^ 2 := by
      field_simp [hν.ne']
    have hmul : 2 * ν * (Cs * ‖(w s).toL2‖ * ‖w s‖ * ‖u s‖) ≤
        2 * ν * ((ν / 2) * ‖w s‖ ^ 2 + (Cs ^ 2 / (2 * ν)) * ‖u s‖ ^ 2 * ‖(w s).toL2‖ ^ 2) := by
      rw [hid]; nlinarith [sq_nonneg (ν * ‖w s‖ - Cs * ‖u s‖ * ‖(w s).toL2‖)]
    exact hb.trans (le_of_mul_le_mul_left hmul (by positivity))
  have hint_lhs : IntegrableOn (fun s ↦ -UnitAddTorus.stokesConvective (w s) (u s) (w s))
      (Set.Ioc 0 t) volume := by
    refine Integrable.mono'
      (((hu_mem2.norm.integrable_sq.const_mul (Cs ^ 2 / (2 * ν) * (2 * M) ^ 2)).add
      (hw_mem2.norm.integrable_sq.const_mul (ν / 2))).mono_measure hsub)
      (continuous_stokesConvective_triple.comp_aestronglyMeasurable
        ((hw_mem2.aestronglyMeasurable.mono_measure hsub).prodMk
          ((hu_mem2.aestronglyMeasurable.mono_measure hsub).prodMk
            (hw_mem2.aestronglyMeasurable.mono_measure hsub)))).neg ?_
    filter_upwards [ae_mono hsub hw_bdd] with s hsw
    rw [Real.norm_eq_abs, abs_neg, Pi.add_apply]
    have hb := hbs (w s) (u s)
    have hy : Cs * ‖(w s).toL2‖ * ‖w s‖ * ‖u s‖ ≤
        (ν / 2) * ‖w s‖ ^ 2 + (Cs ^ 2 / (2 * ν)) * ‖u s‖ ^ 2 * ‖(w s).toL2‖ ^ 2 := by
      have hid : 2 * ν * ((ν / 2) * ‖w s‖ ^ 2 +
            (Cs ^ 2 / (2 * ν)) * ‖u s‖ ^ 2 * ‖(w s).toL2‖ ^ 2) =
          ν ^ 2 * ‖w s‖ ^ 2 + Cs ^ 2 * ‖u s‖ ^ 2 * ‖(w s).toL2‖ ^ 2 := by
        field_simp [hν.ne']
      refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * ν)
      rw [hid]; nlinarith [sq_nonneg (ν * ‖w s‖ - Cs * ‖u s‖ * ‖(w s).toL2‖)]
    have hsq : ‖(w s).toL2‖ ^ 2 ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsw 2
    have h3 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (Cs ^ 2 / (2 * ν)) * ‖u s‖ ^ 2)
    have hmul_eq : Cs ^ 2 / (2 * ν) * (2 * M) ^ 2 * ‖u s‖ ^ 2 =
        Cs ^ 2 / (2 * ν) * ‖u s‖ ^ 2 * (2 * M) ^ 2 := by ring
    linarith
  have hint_w2 : IntegrableOn (fun s ↦ (ν / 2) * ‖w s‖ ^ 2) (Set.Ioc 0 t) volume :=
    (hw_mem2.norm.integrable_sq.const_mul (ν / 2)).mono_measure hsub
  have hint_u2w2 : IntegrableOn (fun s ↦ (Cs ^ 2 / (2 * ν)) * ‖u s‖ ^ 2 * ‖(w s).toL2‖ ^ 2)
      (Set.Ioc 0 t) volume := by
    have h1 : Integrable (fun s ↦ (Cs ^ 2 / (2 * ν)) * ‖u s‖ ^ 2) μt :=
      (hu_mem2.norm.integrable_sq.const_mul _).mono_measure hsub
    have h2 : AEStronglyMeasurable (fun s ↦ ‖(w s).toL2‖ ^ 2) μt :=
      ((UnitAddTorus.PeriodicSolenoidalH1.toL2.continuous.comp_aestronglyMeasurable
        (hw_mem2.aestronglyMeasurable.mono_measure hsub)).norm).pow 2
    have h3 : ∀ᵐ s ∂μt, ‖‖(w s).toL2‖ ^ 2‖ ≤ (2 * M) ^ 2 := by
      filter_upwards [ae_mono hsub hw_bdd] with s hsw
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hsw 2
    exact (h1.bdd_mul h2 h3).congr (Filter.Eventually.of_forall fun s ↦ mul_comm _ _)
  have hbound_int : ∫ s in (0 : ℝ)..t, -UnitAddTorus.stokesConvective (w s) (u s) (w s) ≤
      (ν / 2) * (∫ s in (0 : ℝ)..t, ‖w s‖ ^ 2) +
        (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, ((Cs ^ 2 / ν) * ‖u s‖ ^ 2) * ‖(w s).toL2‖ ^ 2) := by
    rw [intervalIntegral.integral_of_le htIoc.1.le, intervalIntegral.integral_of_le htIoc.1.le,
      intervalIntegral.integral_of_le htIoc.1.le]
    have hint_sum : IntegrableOn (fun s ↦ (ν / 2) * ‖w s‖ ^ 2 +
        (Cs ^ 2 / (2 * ν)) * ‖u s‖ ^ 2 * ‖(w s).toL2‖ ^ 2) (Set.Ioc 0 t) volume :=
      hint_w2.add hint_u2w2
    have hmono := integral_mono hint_lhs hint_sum hpt_young
    rw [integral_add hint_w2 hint_u2w2, integral_const_mul] at hmono
    have hhalf : ∫ s in Set.Ioc 0 t, (Cs ^ 2 / (2 * ν)) * ‖u s‖ ^ 2 * ‖(w s).toL2‖ ^ 2 =
        (1 / 2 : ℝ) * ∫ s in Set.Ioc 0 t, ((Cs ^ 2 / ν) * ‖u s‖ ^ 2) * ‖(w s).toL2‖ ^ 2 := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by ring)
    linarith
  have hint_w_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖w s‖ ^ 2 :=
    intervalIntegral.integral_nonneg htIoc.1.le fun _ _ ↦ sq_nonneg _
  nlinarith

/-- Uniqueness of 2D weak Navier-Stokes solutions in $L^2(0, T; V) \cap L^\infty(0, T; H)$
(`Remark 3.2`): any two weak solutions sharing the same initial datum $u_0 \in H$ agree almost
everywhere on $(0, T]$. -/
theorem lerayHopf2D_unique {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T) {u₀ : H 2}
    {u v : ℝ → V 2} (hu : IsWeakNS 2 ν T u₀ u) (hv : IsWeakNS 2 ν T u₀ v) :
    u =ᵐ[timeMeasure T] v := by
  by_cases hT0 : T = 0
  · subst hT0
    rw [Filter.EventuallyEq, timeMeasure_def, Set.Ioc_self, Measure.restrict_empty, ae_zero]
    exact Filter.eventually_bot
  have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
  obtain ⟨hu_mem2, hu_memTop, _⟩ := (isWeakNS_iff_stokesForm 2 ν T u₀ u).1 hu
  obtain ⟨hv_mem2, hv_memTop, _⟩ := (isWeakNS_iff_stokesForm 2 ν T u₀ v).1 hv
  let w : ℝ → V 2 := fun s ↦ u s - v s
  have hw_mem2 : MemLp w 2 (timeMeasure T) := hu_mem2.sub hv_mem2
  let wk (k : ℕ) := UnitAddTorus.stokesEigenbasis 2 (by norm_num) (2 * Real.pi) k
  let wkV (k : ℕ) := UnitAddTorus.stokesEigenbasisH1 2 (by norm_num) (2 * Real.pi) k
  let lam (k : ℕ) := UnitAddTorus.stokesEigenvalue 2 (by norm_num) (2 * Real.pi) k
  let dk (k : ℕ) (s : ℝ) : ℝ := -ν * lam k * ⟪(w s).toL2, wk k⟫_ℝ -
    UnitAddTorus.stokesConvective (u s) (u s) (wkV k) +
    UnitAddTorus.stokesConvective (v s) (v s) (wkV k)
  let Dk (k : ℕ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, dk k s
  have hmode (k : ℕ) : IntegrableOn (dk k) (Set.Ioc 0 T) volume ∧
      ∀ᵐ t ∂(timeMeasure T), ⟪(w t).toL2, wk k⟫_ℝ = Dk k t := by
    obtain ⟨hgu_int, hgu_ae⟩ := weakNS_mode_integral_eq hTpos hu k
    obtain ⟨hgv_int, hgv_ae⟩ := weakNS_mode_integral_eq hTpos hv k
    have hdk_eq : dk k = fun s ↦
        (-ν * lam k * ⟪(u s).toL2, wk k⟫_ℝ - UnitAddTorus.stokesConvective (u s) (u s) (wkV k)) -
        (-ν * lam k * ⟪(v s).toL2, wk k⟫_ℝ -
          UnitAddTorus.stokesConvective (v s) (v s) (wkV k)) := by
      ext s; dsimp only [dk, w]; rw [map_sub, inner_sub_left]; ring
    refine ⟨by rw [hdk_eq]; exact hgu_int.sub hgv_int, ?_⟩
    have hIoc : ∀ᵐ t ∂(timeMeasure T), t ∈ Set.Ioc 0 T := by
      rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [hgu_ae, hgv_ae, hIoc] with t htu htv htIoc
    have h1 : IntervalIntegrable (fun s ↦ -ν * lam k * ⟪(u s).toL2, wk k⟫_ℝ -
        UnitAddTorus.stokesConvective (u s) (u s) (wkV k)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le htIoc.1.le).2
        (hgu_int.mono_set (Set.Ioc_subset_Ioc_right htIoc.2))
    have h2 : IntervalIntegrable (fun s ↦ -ν * lam k * ⟪(v s).toL2, wk k⟫_ℝ -
        UnitAddTorus.stokesConvective (v s) (v s) (wkV k)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le htIoc.1.le).2
        (hgv_int.mono_set (Set.Ioc_subset_Ioc_right htIoc.2))
    dsimp only [Dk, w]
    rw [map_sub, inner_sub_left, htu, htv, hdk_eq, intervalIntegral.integral_sub h1 h2]
    ring
  have hall_ae : ∀ᵐ t ∂(timeMeasure T), ∀ k : ℕ, ⟪(w t).toL2, wk k⟫_ℝ = Dk k t :=
    ae_all_iff.2 fun k ↦ (hmode k).2
  obtain ⟨Mu, hMu⟩ : ∃ Mu : ℝ, ∀ᵐ s ∂(timeMeasure T), ‖(u s).toL2‖ ≤ Mu :=
    ⟨(eLpNormEssSup (fun s ↦ (u s).toL2) (timeMeasure T)).toReal, by
      have hlt : eLpNormEssSup (fun s ↦ (u s).toL2) (timeMeasure T) ≠ ⊤ := by
        rw [← eLpNorm_exponent_top hu_memTop.aestronglyMeasurable]
        exact hu_memTop.eLpNorm_lt_top.ne
      filter_upwards [ae_le_eLpNormEssSup (f := fun s ↦ (u s).toL2) (μ := timeMeasure T)]
        with s hs
      have h1 : ‖(u s).toL2‖ = (‖(u s).toL2‖ₑ).toReal := by
        rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
      rw [h1]
      exact ENNReal.toReal_mono hlt hs⟩
  obtain ⟨Mv, hMv⟩ : ∃ Mv : ℝ, ∀ᵐ s ∂(timeMeasure T), ‖(v s).toL2‖ ≤ Mv :=
    ⟨(eLpNormEssSup (fun s ↦ (v s).toL2) (timeMeasure T)).toReal, by
      have hlt : eLpNormEssSup (fun s ↦ (v s).toL2) (timeMeasure T) ≠ ⊤ := by
        rw [← eLpNorm_exponent_top hv_memTop.aestronglyMeasurable]
        exact hv_memTop.eLpNorm_lt_top.ne
      filter_upwards [ae_le_eLpNormEssSup (f := fun s ↦ (v s).toL2) (μ := timeMeasure T)]
        with s hs
      have h1 : ‖(v s).toL2‖ = (‖(v s).toL2‖ₑ).toReal := by
        rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
      rw [h1]
      exact ENNReal.toReal_mono hlt hs⟩
  let M : ℝ := max (max Mu Mv) 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hu_bdd : ∀ᵐ s ∂(timeMeasure T), ‖(u s).toL2‖ ≤ M :=
    hMu.mono fun s hs ↦ hs.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hv_bdd : ∀ᵐ s ∂(timeMeasure T), ‖(v s).toL2‖ ≤ M :=
    hMv.mono fun s hs ↦ hs.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hw_bdd : ∀ᵐ s ∂(timeMeasure T), ‖(w s).toL2‖ ≤ 2 * M := by
    filter_upwards [hu_bdd, hv_bdd] with s h1 h2
    dsimp only [w]; rw [map_sub]
    linarith [norm_sub_le (u s).toL2 (v s).toL2]
  obtain ⟨C2, hC2, hb2⟩ := UnitAddTorus.exists_stokesConvective_bound_two (2 * Real.pi)
  obtain ⟨Cs, _, hbs⟩ := UnitAddTorus.exists_stokesConvective_self_bound_two (2 * Real.pi)
  have hgron_ae : ∀ᵐ t ∂(timeMeasure T),
      ‖(w t).toL2‖ ^ 2 ≤ ∫ s in (0 : ℝ)..t, ((Cs ^ 2 / ν) * ‖u s‖ ^ 2) * ‖(w s).toL2‖ ^ 2 := by
    have hIoc : ∀ᵐ t ∂(timeMeasure T), t ∈ Set.Ioc 0 T := by
      rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [hall_ae, hIoc] with t ht_modes htIoc
    have hEq_t := weakNS_diff_energy_limit_eq hM_nn hC2 hu_mem2 hv_mem2 hu_bdd hv_bdd hb2 htIoc
      ht_modes (fun m ↦ weakNS_diff_mode_energy_eq hw_mem2 hmode m htIoc)
    exact weakNS_diff_gronwall_step hν hu_mem2 hw_mem2 hw_bdd hbs htIoc hEq_t
  have ha_int : IntegrableOn (fun s ↦ (Cs ^ 2 / ν) * ‖u s‖ ^ 2) (Set.Ioc 0 T) volume := by
    rw [IntegrableOn, ← timeMeasure_def]
    exact hu_mem2.norm.integrable_sq.const_mul (Cs ^ 2 / ν)
  have hF_zero := ae_eq_zero_of_le_integral_mul (M := (2 * M) ^ 2)
    ha_int (fun s ↦ by positivity)
    (((UnitAddTorus.PeriodicSolenoidalH1.toL2.continuous.comp_aestronglyMeasurable
      hw_mem2.aestronglyMeasurable).norm).pow 2)
    (fun s ↦ sq_nonneg _)
    (hw_bdd.mono fun s hs ↦ pow_le_pow_left₀ (norm_nonneg _) hs 2)
    hgron_ae
  exact hF_zero.mono fun t ht ↦ sub_eq_zero.1
    (UnitAddTorus.PeriodicSolenoidalH1.toL2_injective
      (by rw [map_zero]; exact norm_eq_zero.1 (sq_eq_zero_iff.1 ht)))

end Uniqueness

end Papers.arxiv_2306_10685
