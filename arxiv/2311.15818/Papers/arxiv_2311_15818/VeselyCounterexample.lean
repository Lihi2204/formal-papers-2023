module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Syamantak Das, Tanmoy Paul, "A study on various generalizations of Generalized centers $(GC)$ in
   Banach spaces", arXiv:2311.15818 (v1), https://arxiv.org/abs/2311.15818, DOI:
   https://doi.org/10.1080/02331934.2024.2410253#d1e328. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Papers.arxiv_2311_15818.VeselyC0Dual

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Veselý's $c_0$-Hyperplane Criterion and Erratum on `main.tex` Line 227

This module formalizes Subsection 1.3 (`main.tex` lines 227–228) of Das and Paul
(`arXiv:2311.15818v1`) directly on the canonical carrier `C₀(ℕ, ℝ)` (`ZeroAtInftyContinuousMap ℕ ℝ`)
and its dual pairing `ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ : ℓ₁(ℕ) ≃ₗᵢ[ℝ] StrongDual ℝ C₀(ℕ, ℝ)`,
establishing both the refutation of the literal hypothesis stated at `main.tex` line 227 and the
corrected Veselý (2002) theorem:

1. Under the literal condition `2‖f‖_∞ > ‖f‖₁` stated in `main.tex` line 227 (i.e.
   `∃ n₀, ∑' n, |f n| < 2 * |f n₀|`), the hyperplane `ker(dualEquiv ℝ ℕ f) ⊆ C₀(ℕ, ℝ)` actually
   satisfies `(GC)` (`hasClassGC_ker_dualEquiv_of_peak`,
   `hasClassGC_ker_dualEquiv_of_two_mul_sup_gt`), refuted explicitly by the infinite-support witness
   `f n = (1 / 3) ^ n` (`exists_infiniteSupport_two_mul_norm_sup_gt_and_hasClassGC_ker_c0`).
2. Under Veselý's actual hypothesis `2‖f‖_∞ < ‖f‖₁` (`∀ n, 2 * |f n| < ∑' k, |f k|`) and infinite
   support (Veselý, Czechoslovak Math. J. 52 (2002), 721–729), `ker(dualEquiv ℝ ℕ f) ∉ (GC)`
   (`not_hasClassGC_ker_dualEquiv_of_two_mul_lt`) and `L₁(μ, ker(dualEquiv ℝ ℕ f)) ∉ (GC)` for
   every finite nonzero measure `μ` (`not_hasClassGC_lp_one_ker_dualEquiv_of_two_mul_lt`),
   witnessed concretely by `f n = (2 / 3) ^ n`
   (`exists_infiniteSupport_two_mul_norm_sup_lt_and_not_hasClassGC_lp_one`).

## Main declarations

* Canonical `C₀(ℕ, ℝ)` theorems: `hasClassGC_ker_dualEquiv_of_peak`,
  `hasClassGC_ker_dualEquiv_of_two_mul_sup_gt`,
  `exists_infiniteSupport_two_mul_norm_sup_gt_and_hasClassGC_ker_c0`,
  `not_hasClassGC_ker_dualEquiv_of_two_mul_lt`,
  `not_hasClassGC_lp_one_ker_dualEquiv_of_two_mul_lt`,
  `exists_infiniteSupport_two_mul_norm_sup_lt_and_not_hasClassGC_lp_one`.
* Internal `c0Subspace` realization theorems: `hasClassGC_ker_c0DualPairing_of_peak`,
  `hasClassGC_ker_c0DualPairing_of_two_mul_sup_gt`,
  `exists_infiniteSupport_two_mul_norm_sup_gt_and_hasClassGC_ker`,
  `not_hasClassGC_ker_c0DualPairing_of_two_mul_lt`, `not_hasClassGC_lp_one_of_two_mul_lt`,
  `not_hasClassGC_lp_one_dirac_of_two_mul_lt`.

## Source correspondence

* `main.tex` (`arXiv:2311.15818v1`), Subsection 1.3:
  - Lines 227–228: `not_hasClassGC_ker_dualEquiv_of_two_mul_lt`,
    `not_hasClassGC_lp_one_ker_dualEquiv_of_two_mul_lt`,
    `exists_infiniteSupport_two_mul_norm_sup_lt_and_not_hasClassGC_lp_one`.

## Formalization notes

* `main.tex`, line 227 writes `$2\|f\|_\iy>\|f\|_1$` where
  Veselý (2002) requires `$2\|f\|_\iy<\|f\|_1$`. Under `$2\|f\|_\iy>\|f\|_1$` with infinite
  support, `ker(f) ∈ (GC)` holds (`hasClassGC_ker_dualEquiv_of_two_mul_sup_gt`,
  `exists_infiniteSupport_two_mul_norm_sup_gt_and_hasClassGC_ker_c0`).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2311_15818

section PeakHyperplaneGC

private lemma exists_finSup_ker_of_peak_seq (f : lp (fun _ : ℕ ↦ ℝ) 1) {n₀ : ℕ}
    (hfn₀_ne : f n₀ ≠ 0) {α β : ℝ} (hα : α = |f n₀|) (hα_pos : 0 < α)
    (hβ : (∑' n : ℕ, if n = n₀ then 0 else |f n|) = β) (hβ_lt : β < α)
    {m : ℕ} [NeZero m] (a : Fin m → LinearMap.ker (c0DualPairing f).toLinearMap)
    (r : Fin m → ℝ) (hr : ∀ i, 0 < r i)
    (w : ℕ → ℝ) {Cw : ℝ} (hCw_pos : 0 < Cw) (hw_bdd : ∀ n, |w n| ≤ Cw)
    (hsum_fw : Summable (fun n : ℕ ↦ f n * w n))
    (hw_ann : (∑' n : ℕ, f n * w n) = 0)
    (hw_ball : ∀ i n, |w n - ((a i).1.1 : ℕ → ℝ) n| ≤ r i) :
    ∃ u : LinearMap.ker (c0DualPairing f).toLinearMap, ∀ i, ‖u - a i‖ ≤ r i := by
  let H := LinearMap.ker (c0DualPairing f).toLinearMap
  have hsum_abs : Summable (fun n : ℕ ↦ |f n|) := summable_abs_of_mem_l1 f
  have hw_n₀ (i : Fin m) : |w n₀ - ((a i).1.1 : ℕ → ℝ) n₀| ≤ (β / α) * r i := by
    have hsum_ai : Summable (fun n : ℕ ↦ f n * ((a i).1.1 : ℕ → ℝ) n) :=
      summable_mul_c0 f (a i).1
    have hai_ker : (∑' n : ℕ, f n * ((a i).1.1 : ℕ → ℝ) n) = 0 :=
      mem_ker_c0DualPairing_iff.mp (a i).2
    have hsum_diff : Summable (fun n : ℕ ↦ f n * (w n - ((a i).1.1 : ℕ → ℝ) n)) :=
      (hsum_fw.sub hsum_ai).congr fun n ↦ (mul_sub (f n) (w n) (((a i).1.1 : ℕ → ℝ) n)).symm
    have hdiff_zero : (∑' n : ℕ, f n * (w n - ((a i).1.1 : ℕ → ℝ) n)) = 0 := by
      simp_rw [mul_sub]
      rw [hsum_fw.tsum_sub hsum_ai, hw_ann, hai_ker, sub_zero]
    have hsplit := hsum_diff.tsum_eq_add_tsum_ite n₀
    rw [hdiff_zero] at hsplit
    have heq : f n₀ * (w n₀ - ((a i).1.1 : ℕ → ℝ) n₀) =
        -(∑' n : ℕ, if n = n₀ then 0 else f n * (w n - ((a i).1.1 : ℕ → ℝ) n)) := by
      linarith
    have hterm_ite : Summable (fun n : ℕ ↦
        if n = n₀ then 0 else f n * (w n - ((a i).1.1 : ℕ → ℝ) n)) :=
      Summable.of_norm_bounded (hsum_abs.mul_right (r i)) fun n ↦ by
        rw [Real.norm_eq_abs]
        split_ifs
        · rw [abs_zero]; exact mul_nonneg (abs_nonneg _) (hr i).le
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw_ball i n) (abs_nonneg _)
    have hdom_ite : Summable (fun n : ℕ ↦ if n = n₀ then 0 else |f n| * r i) :=
      Summable.of_norm_bounded (hsum_abs.mul_right (r i)) fun n ↦ by
        rw [Real.norm_eq_abs]
        split_ifs
        · rw [abs_zero]; exact mul_nonneg (abs_nonneg _) (hr i).le
        · rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (hr i).le)]
    have hmul_le : α * |w n₀ - ((a i).1.1 : ℕ → ℝ) n₀| ≤ β * r i := by
      calc α * |w n₀ - ((a i).1.1 : ℕ → ℝ) n₀|
          = |f n₀ * (w n₀ - ((a i).1.1 : ℕ → ℝ) n₀)| := by rw [abs_mul, hα]
        _ = |-(∑' n : ℕ, if n = n₀ then 0 else f n * (w n - ((a i).1.1 : ℕ → ℝ) n))| := by
            rw [heq]
        _ = ‖∑' n : ℕ, if n = n₀ then 0 else f n * (w n - ((a i).1.1 : ℕ → ℝ) n)‖ := by
            rw [abs_neg, Real.norm_eq_abs]
        _ ≤ ∑' n : ℕ, ‖if n = n₀ then 0 else f n * (w n - ((a i).1.1 : ℕ → ℝ) n)‖ :=
            norm_tsum_le_tsum_norm hterm_ite.norm
        _ = ∑' n : ℕ, |if n = n₀ then 0 else f n * (w n - ((a i).1.1 : ℕ → ℝ) n)| :=
            tsum_congr fun _ ↦ Real.norm_eq_abs _
        _ ≤ ∑' n : ℕ, if n = n₀ then 0 else |f n| * r i := by
            refine Summable.tsum_le_tsum (fun n ↦ ?_) hterm_ite.abs hdom_ite
            split_ifs
            · rw [abs_zero]
            · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw_ball i n) (abs_nonneg _)
        _ = (∑' n : ℕ, if n = n₀ then 0 else |f n|) * r i := by
            rw [← tsum_mul_right]
            exact tsum_congr fun n ↦ by split_ifs <;> ring
        _ = β * r i := by rw [hβ]
    calc |w n₀ - ((a i).1.1 : ℕ → ℝ) n₀|
        ≤ (β * r i) / α := (le_div_iff₀ hα_pos).mpr (by linarith)
      _ = (β / α) * r i := by ring
  let r_min : ℝ := Finset.univ.inf' Finset.univ_nonempty r
  have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hr i
  let δ : ℝ := (1 - β / α) * r_min
  have h1ba_pos : 0 < 1 - β / α := by
    have : β / α < 1 := (div_lt_one hα_pos).mpr hβ_lt
    linarith
  have hδ_pos : 0 < δ := mul_pos h1ba_pos hr_min_pos
  have hev_a : ∀ᶠ N : ℕ in atTop, ∀ i : Fin m, |((a i).1.1 : ℕ → ℝ) N| ≤ r i := by
    rw [Filter.eventually_all]
    intro i
    exact ((mem_c0Subspace_iff.mp (a i).1.2).eventually (Metric.ball_mem_nhds 0 (hr i))).mono
      fun N hN ↦ by rw [Real.dist_eq, sub_zero] at hN; exact hN.le
  have hev_tail : ∀ᶠ N : ℕ in atTop, (∑' k : ℕ, |f (k + N)|) * Cw ≤ α * δ := by
    have hlim := (tendsto_tsum_tail_zero hsum_abs).mul_const Cw
    rw [zero_mul] at hlim
    exact (hlim.eventually (Metric.ball_mem_nhds 0 (mul_pos hα_pos hδ_pos))).mono fun N hN ↦ by
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _) hCw_pos.le)] at hN
      exact hN.le
  obtain ⟨N₀, hN₀⟩ := (hev_a.and hev_tail).exists_forall_of_atTop
  let N : ℕ := max N₀ (n₀ + 1)
  have hN_ge : N₀ ≤ N := le_max_left _ _
  have hn₀_lt_N : n₀ < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self n₀) (le_max_right _ _)
  let tail : ℝ := ∑' k : ℕ, f (k + N) * w (k + N)
  have htail_bound : |tail| / α ≤ δ := by
    rw [div_le_iff₀ hα_pos]
    have htail_sum : Summable (fun k : ℕ ↦ f (k + N) * w (k + N)) :=
      hsum_fw.comp_injective (add_left_injective N)
    have hdom : Summable (fun k : ℕ ↦ |f (k + N)| * Cw) :=
      (hsum_abs.comp_injective (add_left_injective N)).mul_right Cw
    calc |tail| = ‖∑' k : ℕ, f (k + N) * w (k + N)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖f (k + N) * w (k + N)‖ := norm_tsum_le_tsum_norm htail_sum.norm
      _ = ∑' k : ℕ, |f (k + N) * w (k + N)| := tsum_congr fun _ ↦ Real.norm_eq_abs _
      _ ≤ ∑' k : ℕ, |f (k + N)| * Cw := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_) htail_sum.abs hdom
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw_bdd (k + N)) (abs_nonneg _)
      _ = (∑' k : ℕ, |f (k + N)|) * Cw := tsum_mul_right
      _ ≤ α * δ := (hN₀ N hN_ge).2
      _ = δ * α := mul_comm _ _
  let u_seq : ℕ → ℝ := fun n ↦ if n = n₀ then w n₀ + tail / f n₀ else w n
  let u_c0 : c0Subspace := finSupC0 u_seq N
  have hu_ker : u_c0 ∈ H := by
    rw [mem_ker_c0DualPairing_finSupC0_iff]
    have hn₀_mem : n₀ ∈ Finset.range N := Finset.mem_range.mpr hn₀_lt_N
    have hsum_split : (∑ n ∈ Finset.range N, f n * u_seq n) =
        (∑ n ∈ Finset.range N, f n * w n) + tail := by
      rw [← Finset.add_sum_erase _ _ hn₀_mem,
        ← Finset.add_sum_erase _ (fun n ↦ f n * w n) hn₀_mem]
      have hrest : ∑ n ∈ (Finset.range N).erase n₀, f n * u_seq n =
          ∑ n ∈ (Finset.range N).erase n₀, f n * w n :=
        Finset.sum_congr rfl fun n hn ↦ by
          have hne : n ≠ n₀ := (Finset.mem_erase.mp hn).1
          simp [u_seq, hne]
      have h0 : f n₀ * u_seq n₀ = f n₀ * w n₀ + tail := by
        simp [u_seq, mul_add, mul_div_cancel₀ _ hfn₀_ne]
      rw [hrest, h0]; ring
    rw [hsum_split]
    exact (hsum_fw.sum_add_tsum_nat_add N).trans hw_ann
  let u : H := ⟨u_c0, hu_ker⟩
  refine ⟨u, fun i ↦ ?_⟩
  rw [← Submodule.norm_coe (u - a i), Submodule.coe_sub,
    ← Submodule.norm_coe (u_c0 - (a i).1), Submodule.coe_sub]
  refine lp.norm_le_of_forall_le (hr i).le fun n ↦ ?_
  rw [Real.norm_eq_abs, lp.coeFn_sub, Pi.sub_apply, finSupC0_apply]
  split_ifs with hn
  · by_cases hn₀ : n = n₀
    · subst n
      simp only [u_seq, ↓reduceIte]
      have htri : |w n₀ + tail / f n₀ - ((a i).1.1 : ℕ → ℝ) n₀| ≤
          |w n₀ - ((a i).1.1 : ℕ → ℝ) n₀| + |tail / f n₀| := by
        have heq : w n₀ + tail / f n₀ - ((a i).1.1 : ℕ → ℝ) n₀ =
            (w n₀ - ((a i).1.1 : ℕ → ℝ) n₀) + tail / f n₀ := by ring
        rw [heq]; exact abs_add_le _ _
      have hr_le : r_min ≤ r i := Finset.inf'_le r (Finset.mem_univ i)
      have h_sum_bound : (β / α) * r i + δ ≤ r i := by
        have h1 : (1 - β / α) * r_min ≤ (1 - β / α) * r i :=
          mul_le_mul_of_nonneg_left hr_le h1ba_pos.le
        dsimp only [δ]; linarith
      calc |w n₀ + tail / f n₀ - ((a i).1.1 : ℕ → ℝ) n₀|
          ≤ |w n₀ - ((a i).1.1 : ℕ → ℝ) n₀| + |tail / f n₀| := htri
        _ = |w n₀ - ((a i).1.1 : ℕ → ℝ) n₀| + |tail| / α := by rw [abs_div, ← hα]
        _ ≤ (β / α) * r i + δ := add_le_add (hw_n₀ i) htail_bound
        _ ≤ r i := h_sum_bound
    · simp only [u_seq, hn₀, ↓reduceIte]
      exact hw_ball i n
  · push Not at hn
    rw [zero_sub, abs_neg]
    exact (hN₀ n (hN_ge.trans hn)).1 i

private lemma nonempty_iInter_closedBall_of_forall_norm_le {X : Type*} [NormedAddCommGroup X]
    {m : ℕ} (a : Fin m → X) (r : Fin m → ℝ) (h : ∃ u : X, ∀ i, ‖u - a i‖ ≤ r i) :
    (⋂ i, Metric.closedBall (a i) (r i)).Nonempty := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u, Set.mem_iInter.mpr fun i ↦ mem_closedBall_iff_norm.mpr (hu i)⟩

private lemma bidual_coord_seq_props (f : lp (fun _ : ℕ ↦ ℝ) 1) {m : ℕ} [NeZero m]
    (a : Fin m → LinearMap.ker (c0DualPairing f).toLinearMap) (r : Fin m → ℝ)
    (hr : ∀ i, 0 < r i)
    (z : StrongDual ℝ (StrongDual ℝ (LinearMap.ker (c0DualPairing f).toLinearMap)))
    (hz : ∀ i, z ∈ Metric.closedBall
      (NormedSpace.inclusionInDoubleDual ℝ (LinearMap.ker (c0DualPairing f).toLinearMap) (a i))
      (r i)) :
    let w : ℕ → ℝ := fun n ↦
      z ((c0CoordEval n).comp (LinearMap.ker (c0DualPairing f).toLinearMap).subtypeL)
    (0 < ‖a 0‖ + r 0) ∧
    (∀ n, |w n| ≤ ‖a 0‖ + r 0) ∧
    Summable (fun n : ℕ ↦ f n * w n) ∧
    ((∑' n : ℕ, f n * w n) = 0) ∧
    (∀ i n, |w n - ((a i).1.1 : ℕ → ℝ) n| ≤ r i) := by
  let H := LinearMap.ker (c0DualPairing f).toLinearMap
  have hsub_norm : ‖H.subtypeL‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by
      rw [one_mul, Submodule.coe_subtypeL, Submodule.subtype_apply, Submodule.norm_coe]
  have he_norm (n : ℕ) : ‖(c0CoordEval n).comp H.subtypeL‖ ≤ 1 := by
    calc ‖(c0CoordEval n).comp H.subtypeL‖ ≤ ‖c0CoordEval n‖ * ‖H.subtypeL‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul (norm_c0CoordEval_le_one n) hsub_norm (norm_nonneg _) zero_le_one
      _ = 1 := mul_one _
  have hw_ball (i : Fin m) (n : ℕ) :
      |z ((c0CoordEval n).comp H.subtypeL) - ((a i).1.1 : ℕ → ℝ) n| ≤ r i := by
    have hzi : ‖z - NormedSpace.inclusionInDoubleDual ℝ H (a i)‖ ≤ r i :=
      (dist_eq_norm z _).symm.trans_le (Metric.mem_closedBall.mp (hz i))
    have hdiff : z ((c0CoordEval n).comp H.subtypeL) - ((a i).1.1 : ℕ → ℝ) n =
        (z - NormedSpace.inclusionInDoubleDual ℝ H (a i)) ((c0CoordEval n).comp H.subtypeL) := by
      rw [sub_apply, NormedSpace.dual_def]
      have he : ((c0CoordEval n).comp H.subtypeL) (a i) = ((a i).1.1 : ℕ → ℝ) n :=
        c0CoordEval_apply n (a i).1
      rw [he]
    rw [hdiff]
    calc |(z - NormedSpace.inclusionInDoubleDual ℝ H (a i)) ((c0CoordEval n).comp H.subtypeL)|
        = ‖(z - NormedSpace.inclusionInDoubleDual ℝ H (a i)) ((c0CoordEval n).comp H.subtypeL)‖ :=
            (Real.norm_eq_abs _).symm
      _ ≤ ‖z - NormedSpace.inclusionInDoubleDual ℝ H (a i)‖ *
            ‖(c0CoordEval n).comp H.subtypeL‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ r i * 1 := mul_le_mul hzi (he_norm n) (norm_nonneg _) (hr i).le
      _ = r i := mul_one _
  have hCw_pos : 0 < ‖a 0‖ + r 0 := by linarith [norm_nonneg (a 0), hr 0]
  have hw_bdd (n : ℕ) : |z ((c0CoordEval n).comp H.subtypeL)| ≤ ‖a 0‖ + r 0 := by
    have h0 := hw_ball 0 n
    have ha0 : |((a 0).1.1 : ℕ → ℝ) n| ≤ ‖a 0‖ :=
      (abs_c0Subspace_apply_le_norm (a 0).1 n).trans_eq (Submodule.norm_coe (a 0))
    have htri : |z ((c0CoordEval n).comp H.subtypeL)| ≤
        |z ((c0CoordEval n).comp H.subtypeL) - ((a 0).1.1 : ℕ → ℝ) n| +
          |((a 0).1.1 : ℕ → ℝ) n| := by
      have heq : z ((c0CoordEval n).comp H.subtypeL) =
          (z ((c0CoordEval n).comp H.subtypeL) - ((a 0).1.1 : ℕ → ℝ) n) +
            ((a 0).1.1 : ℕ → ℝ) n := by ring
      conv_lhs => rw [heq]
      exact abs_add_le _ _
    linarith
  obtain ⟨hsum_fw, hw_ann⟩ := tsum_bidual_coord_eq_zero f z
  exact ⟨hCw_pos, hw_bdd, hsum_fw, hw_ann, hw_ball⟩

/-- If `f ∈ ℓ₁(ℕ)` has a dominant coordinate `n₀` with `‖f‖₁ < 2 * |f n₀|`, then the closed
hyperplane `ker(c0DualPairing f) ⊆ c₀` belongs to class `(GC)`, refuting the literal
`2‖f‖_∞ > ‖f‖₁` hypothesis of `main.tex` line 227. -/
theorem hasClassGC_ker_c0DualPairing_of_peak (f : lp (fun _ : ℕ ↦ ℝ) 1) {n₀ : ℕ}
    (hpeak : (∑' n : ℕ, |f n|) < 2 * |f n₀|) :
    HasClassGC (LinearMap.ker (c0DualPairing f).toLinearMap) := by
  refine hasClassGC_def.mpr fun m _ a ↦
    (hasTupleDoubleDualBallIntersection_def a).mpr fun r hr ⟨z, hz⟩ ↦ ?_
  rw [Set.mem_iInter] at hz
  have hsum_abs : Summable (fun n : ℕ ↦ |f n|) := summable_abs_of_mem_l1 f
  have hα_pos : 0 < |f n₀| := by
    have : 0 ≤ ∑' n : ℕ, |f n| := tsum_nonneg fun _ ↦ abs_nonneg _
    linarith
  have hfn₀_ne : f n₀ ≠ 0 := abs_pos.mp hα_pos
  have hβ_lt_α : (∑' n : ℕ, |f n|) - |f n₀| < |f n₀| := by linarith
  have hβ_eq : (∑' n : ℕ, if n = n₀ then 0 else |f n|) = (∑' n : ℕ, |f n|) - |f n₀| := by
    have hsplit := hsum_abs.tsum_eq_add_tsum_ite n₀
    linarith
  obtain ⟨hCw_pos, hw_bdd, hsum_fw, hw_ann, hw_ball⟩ :=
    bidual_coord_seq_props f a r hr z hz
  exact nonempty_iInter_closedBall_of_forall_norm_le a r
    (exists_finSup_ker_of_peak_seq f hfn₀_ne rfl hα_pos hβ_eq hβ_lt_α a r hr
      (fun n ↦ z ((c0CoordEval n).comp (LinearMap.ker (c0DualPairing f).toLinearMap).subtypeL))
      hCw_pos hw_bdd hsum_fw hw_ann hw_ball)

/-- Reformulation of `hasClassGC_ker_c0DualPairing_of_peak` in terms of `2 * ‖f‖_∞ > ‖f‖₁`. -/
theorem hasClassGC_ker_c0DualPairing_of_two_mul_sup_gt (f : lp (fun _ : ℕ ↦ ℝ) 1)
    (hgt : ‖f‖ < 2 * sSup (Set.range fun n : ℕ ↦ |f n|)) :
    HasClassGC (LinearMap.ker (c0DualPairing f).toLinearMap) := by
  have hlt : ‖f‖ / 2 < sSup (Set.range fun n : ℕ ↦ |f n|) := by linarith
  obtain ⟨_, ⟨n₀, rfl⟩, hn₀⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlt
  refine hasClassGC_ker_c0DualPairing_of_peak f (n₀ := n₀) ?_
  rw [tsum_abs_eq_norm_l1]
  linarith

/-- Concrete counterexample to the literal `main.tex` line 227 hypothesis: `f n = (1 / 3) ^ n`
lies in `ℓ₁(ℕ)` with infinite support (`Set.univ`), satisfies `2‖f‖_∞ > ‖f‖₁` (`2 > 3 / 2`),
yet `ker(f) ⊆ c₀` belongs to `(GC)`. -/
theorem exists_infiniteSupport_two_mul_norm_sup_gt_and_hasClassGC_ker :
    ∃ f : lp (fun _ : ℕ ↦ ℝ) 1,
      {n : ℕ | f n ≠ 0}.Infinite ∧
      ‖f‖ < 2 * sSup (Set.range fun n : ℕ ↦ |f n|) ∧
      (∃ n₀ : ℕ, (∑' n : ℕ, |f n|) < 2 * |f n₀|) ∧
      HasClassGC (LinearMap.ker (c0DualPairing f).toLinearMap) := by
  have hhas : HasSum (fun n : ℕ ↦ (1 / 3 : ℝ) ^ n) (1 - 1 / 3 : ℝ)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  let f : lp (fun _ : ℕ ↦ ℝ) 1 :=
    ⟨(fun n : ℕ ↦ (1 / 3 : ℝ) ^ n : PreLp _), by
      change Memℓp (fun n : ℕ ↦ (1 / 3 : ℝ) ^ n) 1
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
      simpa [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (1 / 3 : ℝ) ^ _)] using
        hhas.summable⟩
  have hf_apply (n : ℕ) : f n = (1 / 3 : ℝ) ^ n := rfl
  have hsupp : {n : ℕ | f n ≠ 0}.Infinite := by
    have heq : {n : ℕ | f n ≠ 0} = Set.univ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hf_apply]
      positivity
    rw [heq]; exact Set.infinite_univ
  have htsum_eq : (∑' n : ℕ, |f n|) = 3 / 2 := by
    have h1 : (fun n : ℕ ↦ |f n|) = fun n : ℕ ↦ (1 / 3 : ℝ) ^ n := by
      ext n; rw [hf_apply, abs_of_pos (by positivity)]
    rw [h1, hhas.tsum_eq]; norm_num
  have hpeak : (∑' n : ℕ, |f n|) < 2 * |f 0| := by
    rw [htsum_eq, hf_apply, pow_zero, abs_one]; norm_num
  have hsup_ge : 1 ≤ sSup (Set.range fun n : ℕ ↦ |f n|) := by
    have hbdd : BddAbove (Set.range fun n : ℕ ↦ |f n|) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [hf_apply, abs_of_pos (by positivity)]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    exact le_csSup hbdd ⟨0, by simp [hf_apply]⟩
  have hnorm_lt : ‖f‖ < 2 * sSup (Set.range fun n : ℕ ↦ |f n|) := by
    rw [← tsum_abs_eq_norm_l1, htsum_eq]; linarith
  exact ⟨f, hsupp, hnorm_lt, ⟨0, hpeak⟩, hasClassGC_ker_c0DualPairing_of_peak f hpeak⟩

end PeakHyperplaneGC

section CorrectedVeselyTheorem

private lemma exists_prefix_split_of_two_mul_lt (f : lp (fun _ : ℕ ↦ ℝ) 1)
    (hsupp : {n : ℕ | f n ≠ 0}.Infinite) (hlt : ∀ n : ℕ, 2 * |f n| < ∑' k : ℕ, |f k|) :
    ∃ (P : Finset ℕ) (k₀ : ℕ), k₀ ∉ P ∧ f k₀ ≠ 0 ∧
      (∑ n ∈ P, |f n|) < (∑' k : ℕ, |f k|) / 2 ∧
      (∑' k : ℕ, |f k|) / 2 < (∑ n ∈ P, |f n|) + |f k₀| := by
  classical
  have hsum := summable_abs_of_mem_l1 f
  set S : ℝ := ∑' k : ℕ, |f k|
  have hS_pos : 0 < S := lt_of_le_of_lt (by positivity) (hlt 0)
  have hex_gt : ∃ m : ℕ, S / 2 < ∑ n ∈ Finset.range m, |f n| :=
    (hsum.hasSum.tendsto_sum_nat.eventually (lt_mem_nhds (by linarith : S / 2 < S))).exists
  let m₁ : ℕ := Nat.find hex_gt
  have hm₁_gt : S / 2 < ∑ n ∈ Finset.range m₁, |f n| := Nat.find_spec hex_gt
  have hm₁_ne_zero : m₁ ≠ 0 := by
    intro h0; rw [h0, Finset.range_zero, Finset.sum_empty] at hm₁_gt; linarith
  obtain ⟨m₀, hm₁_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm₁_ne_zero
  have hm₀_le : (∑ n ∈ Finset.range m₀, |f n|) ≤ S / 2 := by
    by_contra hgt; push Not at hgt
    exact Nat.find_min hex_gt (by omega : m₀ < m₁) hgt
  have hm₁_split : (∑ n ∈ Finset.range m₁, |f n|) = (∑ n ∈ Finset.range m₀, |f n|) + |f m₀| := by
    rw [hm₁_eq, Finset.sum_range_succ]
  rcases lt_or_eq_of_le hm₀_le with hm₀_lt | hm₀_eq
  · have hfm₀_ne : f m₀ ≠ 0 := by
      intro h0; rw [h0, abs_zero, add_zero] at hm₁_split; linarith
    exact ⟨Finset.range m₀, m₀, Finset.notMem_range_self, hfm₀_ne, hm₀_lt, by linarith⟩
  · have hex_j : ∃ j ∈ Finset.range m₀, f j ≠ 0 := by
      by_contra hall; push Not at hall
      have hsum0 : ∑ n ∈ Finset.range m₀, |f n| = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by rw [hall n hn, abs_zero]
      linarith
    obtain ⟨j, hj_range, hfj_ne⟩ := hex_j
    have hfj_pos : 0 < |f j| := abs_pos.mpr hfj_ne
    obtain ⟨K, hK⟩ :=
      eventually_atTop.mp (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds hfj_pos))
    obtain ⟨m', hm'_mem⟩ := (hsupp.sdiff (Finset.finite_toSet (Finset.range (max m₁ K)))).nonempty
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range, not_lt]
      at hm'_mem
    have hm'_ge_m₁ : m₁ ≤ m' := (le_max_left _ _).trans hm'_mem.2
    have hfm'_pos : 0 < |f m'| := abs_pos.mpr hm'_mem.1
    have hfm'_lt : |f m'| < |f j| := hK m' ((le_max_right _ _).trans hm'_mem.2)
    have hj_lt_m₀ : j < m₀ := Finset.mem_range.mp hj_range
    have hj_ne_m' : j ≠ m' := by omega
    have hm'_not_erase : m' ∉ (Finset.range m₀).erase j := fun hm ↦ by
      have := Finset.mem_range.mp (Finset.mem_of_mem_erase hm); omega
    let P : Finset ℕ := insert m' ((Finset.range m₀).erase j)
    have hP_sum : ∑ n ∈ P, |f n| = S / 2 - |f j| + |f m'| := by
      rw [Finset.sum_insert hm'_not_erase]
      have herase := Finset.add_sum_erase (Finset.range m₀) (fun n ↦ |f n|) hj_range
      linarith
    exact ⟨P, j, by simp [P, hj_ne_m'], hfj_ne,
      by rw [hP_sum]; linarith, by rw [hP_sum]; linarith⟩

/-- Veselý's 2002 theorem (`\cite{LV1}`, Czechoslovak Math. J. 52 (2002), 721–729): if
`f ∈ ℓ₁(ℕ)` has infinite support and `2‖f‖_∞ < ‖f‖₁` (`∀ n, 2 * |f n| < ∑' k, |f k|`), then the
closed hyperplane `ker(f) ⊆ c₀` fails `(GC)`. -/
theorem not_hasClassGC_ker_c0DualPairing_of_two_mul_lt (f : lp (fun _ : ℕ ↦ ℝ) 1)
    (hsupp : {n : ℕ | f n ≠ 0}.Infinite) (hlt : ∀ n : ℕ, 2 * |f n| < ∑' k : ℕ, |f k|) :
    ¬ HasClassGC (LinearMap.ker (c0DualPairing f).toLinearMap) := by
  intro hGC
  rw [hasClassGC_def] at hGC
  have hsum_abs : Summable (fun n : ℕ ↦ |f n|) := summable_abs_of_mem_l1 f
  set S : ℝ := ∑' k : ℕ, |f k|
  obtain ⟨P, k₀, hk₀_not_P, hfk₀_ne, hA_lt, hAk₀_gt⟩ :=
    exists_prefix_split_of_two_mul_lt f hsupp hlt
  set A : ℝ := ∑ n ∈ P, |f n|
  set α : ℝ := |f k₀|
  have hα_pos : 0 < α := abs_pos.mpr hfk₀_ne
  have hα_lt : α < S / 2 := by linarith [hlt k₀]
  let M₀ : ℕ := max (P.sup id + 1) (k₀ + 1)
  have hP_lt_M₀ : ∀ n ∈ P, n < M₀ := fun n hn ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)) (le_max_left _ _)
  have hk₀_lt_M₀ : k₀ < M₀ := Nat.lt_of_lt_of_le (Nat.lt_succ_self k₀) (le_max_right _ _)
  let ε₀ : ℝ := min (S / 2 - A) (S / 2 - α)
  have hε₀_pos : 0 < ε₀ := lt_min (by linarith) (by linarith)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((tendsto_tsum_tail_zero hsum_abs).eventually (gt_mem_nhds hε₀_pos))
  let N : ℕ := max M₀ N₁
  have hN_ge_M₀ : M₀ ≤ N := le_max_left _ _
  set D : ℝ := ∑' k : ℕ, |f (k + N)|
  have hD_lt_ε₀ : D < ε₀ := hN₁ N (le_max_right _ _)
  have hD_lt_A : D < S / 2 - A := hD_lt_ε₀.trans_le (min_le_left _ _)
  have hD_lt_α : D < S / 2 - α := hD_lt_ε₀.trans_le (min_le_right _ _)
  have hsum_tail_abs : Summable (fun k : ℕ ↦ |f (k + N)|) :=
    hsum_abs.comp_injective (add_left_injective N)
  have hD_pos : 0 < D := by
    obtain ⟨n_tail, hn_tail⟩ := (hsupp.sdiff (Finset.finite_toSet (Finset.range N))).nonempty
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range, not_lt]
      at hn_tail
    have hle : |f ((n_tail - N) + N)| ≤ D := hsum_tail_abs.le_tsum (n_tail - N) fun _ _ ↦
      abs_nonneg _
    rw [Nat.sub_add_cancel hn_tail.2] at hle
    exact lt_of_lt_of_le (abs_pos.mpr hn_tail.1) hle
  let L : Finset ℕ := Finset.range N \ insert k₀ P
  set C : ℝ := ∑ l ∈ L, |f l|
  have hsub_range : insert k₀ P ⊆ Finset.range N := fun n hn ↦ by
    rcases Finset.mem_insert.mp hn with rfl | hnP
    · exact Finset.mem_range.mpr (hk₀_lt_M₀.trans_le hN_ge_M₀)
    · exact Finset.mem_range.mpr ((hP_lt_M₀ n hnP).trans_le hN_ge_M₀)
  have hrange_sum : ∑ n ∈ Finset.range N, |f n| = A + α + C := by
    have hs := Finset.sum_sdiff hsub_range (f := fun n : ℕ ↦ |f n|)
    rw [Finset.sum_insert hk₀_not_P] at hs
    dsimp only [A, α, C, L] at hs ⊢; linarith
  have hS_decomp : S = A + α + C + D := by
    have hnat := hsum_abs.sum_add_tsum_nat_add N
    rw [hrange_sum] at hnat; dsimp only [S, D] at hnat ⊢; linarith
  have hC_pos : 0 < C := by
    rcases le_or_gt 0 (A - α) with h | h <;> linarith
  let lam : ℝ := (A - C - D) / α
  have hlam_abs : |lam| < 1 := by
    rw [abs_div, abs_of_pos hα_pos, div_lt_one hα_pos, abs_lt]
    constructor <;> linarith
  let c₁ : ℝ := 1 + (A - α + D) / C
  let c₂ : ℝ := 1 + (α - A + D) / C
  have hc₁_bound : |1 - c₁| ≤ 1 := by
    have heq : 1 - c₁ = -(A - α + D) / C := by dsimp only [c₁]; ring
    rw [heq, abs_div, abs_neg, abs_of_pos hC_pos, div_le_one hC_pos, abs_le]
    constructor <;> linarith
  have hc₂_bound : |1 - c₂| ≤ 1 := by
    have heq : 1 - c₂ = -(α - A + D) / C := by dsimp only [c₂]; ring
    rw [heq, abs_div, abs_neg, abs_of_pos hC_pos, div_le_one hC_pos, abs_le]
    constructor <;> linarith
  let sgn (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1
  have hsgn_mul (t : ℝ) : t * sgn t = |t| := by
    dsimp only [sgn]; split_ifs with ht
    · rw [abs_of_nonneg ht]; ring
    · push Not at ht; rw [abs_of_neg ht]; ring
  have hsgn_abs (t : ℝ) : |sgn t| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  let w_seq (n : ℕ) : ℝ :=
    if n ∈ P then -sgn (f n) else if n = k₀ then lam * sgn (f k₀) else sgn (f n)
  have hw_seq_bound (n : ℕ) : |w_seq n| ≤ 1 := by
    dsimp only [w_seq]; split_ifs
    · rw [abs_neg, hsgn_abs]
    · rw [abs_mul, hsgn_abs, mul_one]; exact hlam_abs.le
    · rw [hsgn_abs]
  let w_linf : lp (fun _ : ℕ ↦ ℝ) ⊤ := seqLInf w_seq 1 hw_seq_bound
  have hsum_fw : Summable (fun n : ℕ ↦ f n * w_linf n) :=
    Summable.of_norm_bounded hsum_abs fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, seqLInf_apply]
      exact mul_le_of_le_one_right (abs_nonneg _) (hw_seq_bound n)
  have hx_range_split (u_seq : ℕ → ℝ) :
      ∑ n ∈ Finset.range N, f n * u_seq n =
        (∑ n ∈ P, f n * u_seq n) + f k₀ * u_seq k₀ + ∑ l ∈ L, f l * u_seq l := by
    have hs := Finset.sum_sdiff hsub_range (f := fun n : ℕ ↦ f n * u_seq n)
    rw [Finset.sum_insert hk₀_not_P] at hs
    dsimp only [L] at hs ⊢; linarith
  have hw_ann : (∑' n : ℕ, f n * w_linf n) = 0 := by
    have hnat := hsum_fw.sum_add_tsum_nat_add N
    have hpref : ∑ n ∈ Finset.range N, f n * w_linf n = -D := by
      have hs := Finset.sum_sdiff hsub_range (f := fun n : ℕ ↦ f n * w_linf n)
      rw [Finset.sum_insert hk₀_not_P] at hs
      have hP : ∑ n ∈ P, f n * w_linf n = -A := by
        calc ∑ n ∈ P, f n * w_linf n = ∑ n ∈ P, -|f n| :=
              Finset.sum_congr rfl fun n hn ↦ by
                rw [seqLInf_apply]; simp only [w_seq, hn, ↓reduceIte, mul_neg, hsgn_mul]
          _ = -∑ n ∈ P, |f n| := by rw [Finset.sum_neg_distrib]
          _ = -A := rfl
      have hk : f k₀ * w_linf k₀ = A - C - D := by
        rw [seqLInf_apply]; simp only [w_seq, hk₀_not_P, ↓reduceIte]
        calc f k₀ * (lam * sgn (f k₀)) = lam * (f k₀ * sgn (f k₀)) := by ring
          _ = lam * α := by rw [hsgn_mul]
          _ = A - C - D := div_mul_cancel₀ _ hα_pos.ne'
      have hL : ∑ l ∈ L, f l * w_linf l = C :=
        Finset.sum_congr rfl fun l hl ↦ by
          have hl_not : l ≠ k₀ ∧ l ∉ P := by
            simpa [Finset.mem_insert, not_or] using (Finset.mem_sdiff.mp hl).2
          rw [seqLInf_apply]; simp only [w_seq, hl_not.1, hl_not.2, ↓reduceIte, hsgn_mul]
      dsimp only [L] at hL hs; linarith
    have htail : (∑' k : ℕ, f (k + N) * w_linf (k + N)) = D :=
      tsum_congr fun k ↦ by
        have hk_ge : M₀ ≤ k + N := hN_ge_M₀.trans (Nat.le_add_left N k)
        have hk_not_P : k + N ∉ P := fun h ↦ absurd (hP_lt_M₀ _ h) (not_lt.mpr hk_ge)
        have hk_ne_k₀ : k + N ≠ k₀ := by omega
        rw [seqLInf_apply]; simp only [w_seq, hk_not_P, hk_ne_k₀, ↓reduceIte, hsgn_mul]
    linarith
  obtain ⟨zH, hzH_ball⟩ := bidualLiftKer_exists f w_linf hw_ann
  let x₁_seq (n : ℕ) : ℝ :=
    if n ∈ P then -2 * sgn (f n) else if n = k₀ then (lam + 1) * sgn (f k₀) else c₁ * sgn (f n)
  let x₂_seq (n : ℕ) : ℝ :=
    if n ∈ P then 0 else if n = k₀ then (lam - 1) * sgn (f k₀) else c₂ * sgn (f n)
  let x₁_c0 : c0Subspace := finSupC0 x₁_seq N
  let x₂_c0 : c0Subspace := finSupC0 x₂_seq N
  let x₃_c0 : c0Subspace := 0
  have hx₁_ker : x₁_c0 ∈ LinearMap.ker (c0DualPairing f).toLinearMap := by
    rw [mem_ker_c0DualPairing_finSupC0_iff, hx_range_split]
    have hP : ∑ n ∈ P, f n * x₁_seq n = -2 * A := by
      calc ∑ n ∈ P, f n * x₁_seq n = ∑ n ∈ P, -(2 * |f n|) :=
            Finset.sum_congr rfl fun n hn ↦ by
              simp only [x₁_seq, hn, ↓reduceIte]
              calc f n * (-2 * sgn (f n)) = -(2 * (f n * sgn (f n))) := by ring
                _ = -(2 * |f n|) := by rw [hsgn_mul]
        _ = -∑ n ∈ P, 2 * |f n| := by rw [Finset.sum_neg_distrib]
        _ = -2 * A := by rw [← Finset.mul_sum]; ring
    have hk : f k₀ * x₁_seq k₀ = (A - C - D) + α := by
      simp only [x₁_seq, hk₀_not_P, ↓reduceIte]
      calc f k₀ * ((lam + 1) * sgn (f k₀)) = lam * (f k₀ * sgn (f k₀)) + f k₀ * sgn (f k₀) :=
            by ring
        _ = lam * α + α := by rw [hsgn_mul]
        _ = (A - C - D) + α := by rw [div_mul_cancel₀ _ hα_pos.ne']
    have hL : ∑ l ∈ L, f l * x₁_seq l = c₁ * C := by
      calc ∑ l ∈ L, f l * x₁_seq l = ∑ l ∈ L, c₁ * |f l| :=
            Finset.sum_congr rfl fun l hl ↦ by
              have hl_not : l ≠ k₀ ∧ l ∉ P := by
                simpa [Finset.mem_insert, not_or] using (Finset.mem_sdiff.mp hl).2
              simp only [x₁_seq, hl_not.1, hl_not.2, ↓reduceIte]
              calc f l * (c₁ * sgn (f l)) = c₁ * (f l * sgn (f l)) := by ring
                _ = c₁ * |f l| := by rw [hsgn_mul]
        _ = c₁ * C := (Finset.mul_sum _ _ _).symm
    have hc₁C : c₁ * C = C + A - α + D := by
      dsimp only [c₁]; rw [add_mul, one_mul, div_mul_cancel₀ _ hC_pos.ne']; ring
    linarith
  have hx₂_ker : x₂_c0 ∈ LinearMap.ker (c0DualPairing f).toLinearMap := by
    rw [mem_ker_c0DualPairing_finSupC0_iff, hx_range_split]
    have hP : ∑ n ∈ P, f n * x₂_seq n = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by simp [x₂_seq, hn]
    have hk : f k₀ * x₂_seq k₀ = (A - C - D) - α := by
      simp only [x₂_seq, hk₀_not_P, ↓reduceIte]
      calc f k₀ * ((lam - 1) * sgn (f k₀)) = lam * (f k₀ * sgn (f k₀)) - f k₀ * sgn (f k₀) :=
            by ring
        _ = lam * α - α := by rw [hsgn_mul]
        _ = (A - C - D) - α := by rw [div_mul_cancel₀ _ hα_pos.ne']
    have hL : ∑ l ∈ L, f l * x₂_seq l = c₂ * C := by
      calc ∑ l ∈ L, f l * x₂_seq l = ∑ l ∈ L, c₂ * |f l| :=
            Finset.sum_congr rfl fun l hl ↦ by
              have hl_not : l ≠ k₀ ∧ l ∉ P := by
                simpa [Finset.mem_insert, not_or] using (Finset.mem_sdiff.mp hl).2
              simp only [x₂_seq, hl_not.1, hl_not.2, ↓reduceIte]
              calc f l * (c₂ * sgn (f l)) = c₂ * (f l * sgn (f l)) := by ring
                _ = c₂ * |f l| := by rw [hsgn_mul]
        _ = c₂ * C := (Finset.mul_sum _ _ _).symm
    have hc₂C : c₂ * C = C + α - A + D := by
      dsimp only [c₂]; rw [add_mul, one_mul, div_mul_cancel₀ _ hC_pos.ne']; ring
    linarith
  have hx₃_ker : x₃_c0 ∈ LinearMap.ker (c0DualPairing f).toLinearMap := Submodule.zero_mem _
  let H := LinearMap.ker (c0DualPairing f).toLinearMap
  let a_tup : Fin 3 → H := ![⟨x₁_c0, hx₁_ker⟩, ⟨x₂_c0, hx₂_ker⟩, ⟨x₃_c0, hx₃_ker⟩]
  have hz_inter : (⋂ i : Fin 3,
      Metric.closedBall (NormedSpace.inclusionInDoubleDual ℝ H (a_tup i)) 1).Nonempty := by
    refine ⟨zH, Set.mem_iInter.mpr fun i ↦ ?_⟩
    fin_cases i
    · refine hzH_ball ⟨x₁_c0, hx₁_ker⟩ 1 zero_le_one fun n ↦ ?_
      rw [seqLInf_apply, finSupC0_apply]
      by_cases hn_lt : n < N
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hn_lt).elim]
        by_cases hnP : n ∈ P
        · simp only [w_seq, x₁_seq, hnP, ↓reduceIte]
          have heq : -sgn (f n) - -2 * sgn (f n) = sgn (f n) := by ring
          rw [heq, hsgn_abs]
        · by_cases hnk : n = k₀
          · subst n
            simp only [w_seq, x₁_seq, hk₀_not_P, ↓reduceIte]
            have heq : lam * sgn (f k₀) - (lam + 1) * sgn (f k₀) = -sgn (f k₀) := by ring
            rw [heq, abs_neg, hsgn_abs]
          · simp only [w_seq, x₁_seq, hnP, hnk, ↓reduceIte]
            have heq : sgn (f n) - c₁ * sgn (f n) = (1 - c₁) * sgn (f n) := by ring
            rw [heq, abs_mul, hsgn_abs, mul_one]; exact hc₁_bound
      · rw [ite_eq_right_iff.mpr fun h ↦ (hn_lt h).elim, sub_zero]; exact hw_seq_bound n
    · refine hzH_ball ⟨x₂_c0, hx₂_ker⟩ 1 zero_le_one fun n ↦ ?_
      rw [seqLInf_apply, finSupC0_apply]
      by_cases hn_lt : n < N
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hn_lt).elim]
        by_cases hnP : n ∈ P
        · simp only [w_seq, x₂_seq, hnP, ↓reduceIte, sub_zero, abs_neg, hsgn_abs, le_refl]
        · by_cases hnk : n = k₀
          · subst n
            simp only [w_seq, x₂_seq, hk₀_not_P, ↓reduceIte]
            have heq : lam * sgn (f k₀) - (lam - 1) * sgn (f k₀) = sgn (f k₀) := by ring
            rw [heq, hsgn_abs]
          · simp only [w_seq, x₂_seq, hnP, hnk, ↓reduceIte]
            have heq : sgn (f n) - c₂ * sgn (f n) = (1 - c₂) * sgn (f n) := by ring
            rw [heq, abs_mul, hsgn_abs, mul_one]; exact hc₂_bound
      · rw [ite_eq_right_iff.mpr fun h ↦ (hn_lt h).elim, sub_zero]; exact hw_seq_bound n
    · refine hzH_ball ⟨x₃_c0, hx₃_ker⟩ 1 zero_le_one fun n ↦ ?_
      have hx3n : ((x₃_c0.1 : ℕ → ℝ) n) = 0 := congrFun (lp.coeFn_zero (fun _ : ℕ ↦ ℝ) ⊤) n
      rw [seqLInf_apply, hx3n, sub_zero]; exact hw_seq_bound n
  obtain ⟨y, hy⟩ := hGC 3 a_tup (fun _ ↦ 1) (fun _ ↦ zero_lt_one) hz_inter
  rw [Set.mem_iInter] at hy
  have hy_coord (m : Fin 3) (n : ℕ) : |(y.1.1 : ℕ → ℝ) n - ((a_tup m).1.1 : ℕ → ℝ) n| ≤ 1 := by
    have hm := hy m
    rw [Metric.mem_closedBall, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm] at hm
    exact (lp.norm_apply_le_norm (p := ⊤) ENNReal.top_ne_zero (y.1.1 - (a_tup m).1.1) n).trans hm
  have hy_abs (n : ℕ) : |(y.1.1 : ℕ → ℝ) n| ≤ 1 := by
    have hx3n : (((a_tup 2).1.1 : ℕ → ℝ) n) = 0 := congrFun (lp.coeFn_zero (fun _ : ℕ ↦ ℝ) ⊤) n
    simpa [hx3n] using hy_coord 2 n
  have hy_P (n : ℕ) (hnP : n ∈ P) : (y.1.1 : ℕ → ℝ) n = -sgn (f n) := by
    have h1 := hy_coord 0 n
    have hn_lt : n < N := (hP_lt_M₀ n hnP).trans_le hN_ge_M₀
    have hx1n : ((a_tup 0).1.1 : ℕ → ℝ) n = -2 * sgn (f n) := by
      simp [a_tup, x₁_c0, finSupC0_apply, hn_lt, x₁_seq, hnP]
    have h3 := hy_abs n
    rw [hx1n, abs_le] at h1; rw [abs_le] at h3
    dsimp only [sgn] at h1 ⊢; split_ifs at h1 ⊢ <;> linarith
  have hy_k₀ : (y.1.1 : ℕ → ℝ) k₀ = lam * sgn (f k₀) := by
    have h1 := hy_coord 0 k₀
    have h2 := hy_coord 1 k₀
    have hk_lt : k₀ < N := hk₀_lt_M₀.trans_le hN_ge_M₀
    have hx1k : ((a_tup 0).1.1 : ℕ → ℝ) k₀ = (lam + 1) * sgn (f k₀) := by
      simp [a_tup, x₁_c0, finSupC0_apply, hk_lt, x₁_seq, hk₀_not_P]
    have hx2k : ((a_tup 1).1.1 : ℕ → ℝ) k₀ = (lam - 1) * sgn (f k₀) := by
      simp [a_tup, x₂_c0, finSupC0_apply, hk_lt, x₂_seq, hk₀_not_P]
    rw [hx1k, abs_le] at h1; rw [hx2k, abs_le] at h2
    dsimp only [sgn] at h1 h2 ⊢; split_ifs at h1 h2 ⊢ <;> linarith
  have hpref_le : ∑ n ∈ Finset.range N, f n * (y.1.1 : ℕ → ℝ) n ≤ -D := by
    rw [hx_range_split]
    have hP_sum : ∑ n ∈ P, f n * (y.1.1 : ℕ → ℝ) n = -A := by
      calc ∑ n ∈ P, f n * (y.1.1 : ℕ → ℝ) n = ∑ n ∈ P, -|f n| :=
            Finset.sum_congr rfl fun n hn ↦ by rw [hy_P n hn, mul_neg, hsgn_mul]
        _ = -∑ n ∈ P, |f n| := by rw [Finset.sum_neg_distrib]
        _ = -A := rfl
    have hk_val : f k₀ * (y.1.1 : ℕ → ℝ) k₀ = A - C - D := by
      rw [hy_k₀]
      calc f k₀ * (lam * sgn (f k₀)) = lam * (f k₀ * sgn (f k₀)) := by ring
        _ = lam * α := by rw [hsgn_mul]
        _ = A - C - D := div_mul_cancel₀ _ hα_pos.ne'
    have hL_le : ∑ l ∈ L, f l * (y.1.1 : ℕ → ℝ) l ≤ C :=
      Finset.sum_le_sum fun l _ ↦ by
        calc f l * (y.1.1 : ℕ → ℝ) l ≤ |f l * (y.1.1 : ℕ → ℝ) l| := le_abs_self _
          _ = |f l| * |(y.1.1 : ℕ → ℝ) l| := abs_mul _ _
          _ ≤ |f l| * 1 := mul_le_mul_of_nonneg_left (hy_abs l) (abs_nonneg _)
          _ = |f l| := mul_one _
    linarith
  have htail_lt : (∑' k : ℕ, f (k + N) * (y.1.1 : ℕ → ℝ) (k + N)) < D := by
    obtain ⟨K₀, hK₀⟩ :=
      Metric.tendsto_atTop.mp (mem_c0Subspace_iff.mp y.1.2) (1 / 2) (by norm_num)
    obtain ⟨k_star, hk_star⟩ :=
      (hsupp.sdiff (Finset.finite_toSet (Finset.range (max N K₀)))).nonempty
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range, not_lt]
      at hk_star
    have hk_ge_N : N ≤ k_star := (le_max_left _ _).trans hk_star.2
    have hy_kstar : |(y.1.1 : ℕ → ℝ) k_star| < 1 := by
      have hd := hK₀ k_star ((le_max_right _ _).trans hk_star.2)
      rw [Real.dist_eq, sub_zero] at hd; linarith
    have hsum_fy : Summable (fun n : ℕ ↦ f n * (y.1.1 : ℕ → ℝ) n) := summable_mul_c0 f y.1
    have hsum_tail_fy : Summable (fun k : ℕ ↦ f (k + N) * (y.1.1 : ℕ → ℝ) (k + N)) :=
      hsum_fy.comp_injective (add_left_injective N)
    refine hsum_tail_fy.tsum_lt_tsum (i := k_star - N) (fun k ↦ ?_) ?_ hsum_tail_abs
    · calc f (k + N) * (y.1.1 : ℕ → ℝ) (k + N)
          ≤ |f (k + N) * (y.1.1 : ℕ → ℝ) (k + N)| := le_abs_self _
        _ = |f (k + N)| * |(y.1.1 : ℕ → ℝ) (k + N)| := abs_mul _ _
        _ ≤ |f (k + N)| * 1 := mul_le_mul_of_nonneg_left (hy_abs (k + N)) (abs_nonneg _)
        _ = |f (k + N)| := mul_one _
    · rw [Nat.sub_add_cancel hk_ge_N]
      calc f k_star * (y.1.1 : ℕ → ℝ) k_star ≤ |f k_star * (y.1.1 : ℕ → ℝ) k_star| :=
            le_abs_self _
        _ = |f k_star| * |(y.1.1 : ℕ → ℝ) k_star| := abs_mul _ _
        _ < |f k_star| * 1 := mul_lt_mul_of_pos_left hy_kstar (abs_pos.mpr hk_star.1)
        _ = |f k_star| := mul_one _
  have hsum_fy : Summable (fun n : ℕ ↦ f n * (y.1.1 : ℕ → ℝ) n) := summable_mul_c0 f y.1
  have hsplit_y := hsum_fy.sum_add_tsum_nat_add N
  have hy_ker_zero : (∑' n : ℕ, f n * (y.1.1 : ℕ → ℝ) n) = 0 :=
    mem_ker_c0DualPairing_iff.mp y.2
  linarith

private lemma not_hasClassGC_lp_one_of_not_hasClassGC {Ω X : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (μ : MeasureTheory.Measure Ω) {s : Set Ω} (hs : MeasurableSet s)
    (hs_pos : 0 < μ s) (hs_top : μ s ≠ ⊤) (hX : ¬ HasClassGC X) :
    ¬ HasClassGC (MeasureTheory.Lp X 1 μ) := by
  have hμ_real_pos : 0 < μ.real s := ENNReal.toReal_pos hs_pos.ne' hs_top
  have hsmul (c : ℝ) (x : X) :
      MeasureTheory.indicatorConstLp (μ := μ) 1 hs hs_top (c • x) =
        c • MeasureTheory.indicatorConstLp (μ := μ) 1 hs hs_top x := by
    apply MeasureTheory.Lp.ext
    filter_upwards
      [MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hs_top) (c := c • x),
       MeasureTheory.Lp.coeFn_smul c (MeasureTheory.indicatorConstLp (μ := μ) 1 hs hs_top x),
       MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hs_top) (c := x)]
      with ω h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3]
    by_cases hω : ω ∈ s <;> simp [hω]
  have hnorm (x : X) :
      ‖(μ.real s)⁻¹ • MeasureTheory.indicatorConstLp (μ := μ) 1 hs hs_top x‖ = ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ_real_pos),
      MeasureTheory.norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top,
      ENNReal.toReal_one, div_one, Real.rpow_one]
    calc (μ.real s)⁻¹ * (‖x‖ * μ.real s) = ((μ.real s)⁻¹ * μ.real s) * ‖x‖ := by ring
      _ = 1 * ‖x‖ := by rw [inv_mul_cancel₀ hμ_real_pos.ne']
      _ = ‖x‖ := one_mul _
  let ι : X →L[ℝ] MeasureTheory.Lp X 1 μ :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ (μ.real s)⁻¹ • MeasureTheory.indicatorConstLp (μ := μ) 1 hs hs_top x
        map_add' := fun x y ↦ by rw [← MeasureTheory.indicatorConstLp_add, smul_add]
        map_smul' := fun c x ↦ by rw [RingHom.id_apply, hsmul, smul_comm] }
      1
      fun x ↦ by rw [one_mul]; exact (hnorm x).le
  let P : MeasureTheory.Lp X 1 μ →L[ℝ] X :=
    MeasureTheory.L1.integralCLM (α := Ω) (E := X) (μ := μ)
  have hι_norm (x : X) : ‖ι x‖ = ‖x‖ := hnorm x
  have hP_norm : ‖P‖ ≤ 1 := MeasureTheory.L1.norm_Integral_le_one
  have hPι (x : X) : P (ι x) = x := by
    change MeasureTheory.L1.integralCLM
        ((μ.real s)⁻¹ • MeasureTheory.indicatorConstLp (μ := μ) 1 hs hs_top x) = x
    rw [map_smul, ← MeasureTheory.L1.integral_eq, MeasureTheory.L1.integral_eq_integral,
      MeasureTheory.integral_indicatorConstLp hs hs_top x, inv_smul_smul₀ hμ_real_pos.ne']
  exact fun hLp ↦ hX (hasClassGC_of_oneComplemented ι P hι_norm hP_norm hPι hLp)

/-- For any measure space `(Ω, μ)` admitting a measurable set `s` of positive finite measure,
`ker(f)` is `1`-complemented in `L₁(μ, ker(f))`, so `L₁(μ, ker(f)) ∉ (GC)` under Veselý's
hypothesis `2‖f‖_∞ < ‖f‖₁` and infinite support (`main.tex` lines 227–228). -/
theorem not_hasClassGC_lp_one_of_two_mul_lt {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {s : Set Ω} (hs : MeasurableSet s)
    (hs_pos : 0 < μ s) (hs_top : μ s ≠ ⊤)
    (f : lp (fun _ : ℕ ↦ ℝ) 1) (hsupp : {n : ℕ | f n ≠ 0}.Infinite)
    (hlt : ∀ n : ℕ, 2 * |f n| < ∑' k : ℕ, |f k|) :
    ¬ HasClassGC (MeasureTheory.Lp
      (LinearMap.ker (c0DualPairing f).toLinearMap) 1 μ) := by
  have : CompleteSpace (LinearMap.ker (c0DualPairing f).toLinearMap) :=
    completeSpace_ker_c0DualPairing f
  exact not_hasClassGC_lp_one_of_not_hasClassGC μ hs hs_pos hs_top
    (not_hasClassGC_ker_c0DualPairing_of_two_mul_lt f hsupp hlt)

/-- Consequently, `L₁(δ_{()}, ker(f)) ∉ (GC)` for the Dirac probability measure on `Unit`
under Veselý's hypothesis `2‖f‖_∞ < ‖f‖₁` and infinite support (lines 227–228). -/
theorem not_hasClassGC_lp_one_dirac_of_two_mul_lt (f : lp (fun _ : ℕ ↦ ℝ) 1)
    (hsupp : {n : ℕ | f n ≠ 0}.Infinite) (hlt : ∀ n : ℕ, 2 * |f n| < ∑' k : ℕ, |f k|) :
    ¬ HasClassGC (MeasureTheory.Lp
      (LinearMap.ker (c0DualPairing f).toLinearMap) 1 (MeasureTheory.Measure.dirac ())) :=
  not_hasClassGC_lp_one_of_two_mul_lt (MeasureTheory.Measure.dirac ()) MeasurableSet.univ
    (by simp) (by simp) f hsupp hlt

end CorrectedVeselyTheorem

section CanonicalC0Theorems

/-- If `f ∈ ℓ₁(ℕ)` has a dominant coordinate `n₀` with `‖f‖₁ < 2 * |f n₀|`, then the closed
hyperplane `ker(ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ f) ⊆ C₀(ℕ, ℝ)` belongs to class `(GC)`. -/
theorem hasClassGC_ker_dualEquiv_of_peak (f : lp (fun _ : ℕ ↦ ℝ) 1) {n₀ : ℕ}
    (hpeak : (∑' n : ℕ, |f n|) < 2 * |f n₀|) :
    HasClassGC (LinearMap.ker (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ f).toLinearMap) :=
  (LinearIsometryEquiv.hasClassGC_iff (kerDualEquivIso f)).mpr
    (hasClassGC_ker_c0DualPairing_of_peak f hpeak)

/-- Refutation of the literal `2‖f‖_∞ > ‖f‖₁` hypothesis of `main.tex` line 227 directly on the
canonical carrier `C₀(ℕ, ℝ)` (`ZeroAtInftyContinuousMap ℕ ℝ`): if `‖f‖₁ < 2 * ‖f‖_∞`, then
`ker(ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ f) ∈ (GC)`. -/
theorem hasClassGC_ker_dualEquiv_of_two_mul_sup_gt (f : lp (fun _ : ℕ ↦ ℝ) 1)
    (hgt : ‖f‖ < 2 * sSup (Set.range fun n : ℕ ↦ |f n|)) :
    HasClassGC (LinearMap.ker (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ f).toLinearMap) :=
  (LinearIsometryEquiv.hasClassGC_iff (kerDualEquivIso f)).mpr
    (hasClassGC_ker_c0DualPairing_of_two_mul_sup_gt f hgt)

/-- Concrete counterexample to the literal `main.tex` line 227 hypothesis on canonical `C₀(ℕ, ℝ)`:
`f n = (1 / 3) ^ n` lies in `ℓ₁(ℕ)` with infinite support, satisfies `2‖f‖_∞ > ‖f‖₁`, yet
`ker(ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ f) ∈ (GC)`. -/
theorem exists_infiniteSupport_two_mul_norm_sup_gt_and_hasClassGC_ker_c0 :
    ∃ f : lp (fun _ : ℕ ↦ ℝ) 1,
      Infinite (Function.support (f : ℕ → ℝ)) ∧
      ‖f‖ < 2 * sSup (Set.range fun n : ℕ ↦ |f n|) ∧
      (∃ n₀ : ℕ, (∑' n : ℕ, |f n|) < 2 * |f n₀|) ∧
      HasClassGC (LinearMap.ker (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ f).toLinearMap) := by
  obtain ⟨f, hsupp, hnorm_lt, hpeak, hGC⟩ :=
    exists_infiniteSupport_two_mul_norm_sup_gt_and_hasClassGC_ker
  exact ⟨f, Set.infinite_coe_iff.mpr hsupp, hnorm_lt, hpeak,
    (LinearIsometryEquiv.hasClassGC_iff (kerDualEquivIso f)).mpr hGC⟩

/-- Repaired Veselý (2002) theorem directly on the canonical carrier `C₀(ℕ, ℝ)`: if `f ∈ ℓ₁(ℕ)`
has infinite support and `2‖f‖_∞ < ‖f‖₁` (`∀ n, 2 * |f n| < ∑' k, |f k|`), then the hyperplane
`ker(ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ f) ⊆ C₀(ℕ, ℝ)` fails `(GC)` (`main.tex` line 227). -/
theorem not_hasClassGC_ker_dualEquiv_of_two_mul_lt (f : lp (fun _ : ℕ ↦ ℝ) 1)
    (hsupp : Infinite (Function.support (f : ℕ → ℝ)))
    (hlt : ∀ n : ℕ, 2 * |f n| < ∑' k : ℕ, |f k|) :
    ¬ HasClassGC (LinearMap.ker (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ f).toLinearMap) :=
  fun hGC ↦ not_hasClassGC_ker_c0DualPairing_of_two_mul_lt f (Set.infinite_coe_iff.mp hsupp) hlt
    ((LinearIsometryEquiv.hasClassGC_iff (kerDualEquivIso f)).mp hGC)

/-- Repaired Bochner `L₁(μ, ker f) ∉ (GC)` theorem directly on the canonical carrier `C₀(ℕ, ℝ)`
for any finite nonzero measure `μ` (`main.tex` lines 227–228). -/
theorem not_hasClassGC_lp_one_ker_dualEquiv_of_two_mul_lt {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure μ] [NeZero μ]
    (f : lp (fun _ : ℕ ↦ ℝ) 1) (hsupp : Infinite (Function.support (f : ℕ → ℝ)))
    (hlt : ∀ n : ℕ, 2 * |f n| < ∑' k : ℕ, |f k|) :
    ¬ HasClassGC (MeasureTheory.Lp
      (LinearMap.ker (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ f).toLinearMap) 1 μ) := by
  have hpos : 0 < μ Set.univ := by
    rw [pos_iff_ne_zero, ne_eq, MeasureTheory.Measure.measure_univ_eq_zero]
    exact NeZero.ne μ
  have htop : μ Set.univ ≠ ⊤ := MeasureTheory.measure_ne_top μ Set.univ
  intro hGC
  exact not_hasClassGC_lp_one_of_two_mul_lt μ MeasurableSet.univ hpos htop f
    (Set.infinite_coe_iff.mp hsupp) hlt
    ((hasClassGC_lp_iff_of_linearIsometryEquiv μ 1 (kerDualEquivIso f)).mp hGC)

/-- Concrete non-vacuity witness for Veselý's repaired criterion on canonical `C₀(ℕ, ℝ)`:
`f n = (2 / 3) ^ n` lies in `ℓ₁(ℕ)` with infinite support (`Set.univ`), satisfies
`2 * ‖f‖_∞ < ‖f‖₁` (`2 < 3`), and yields `ker(dualEquiv ℝ ℕ f) ∉ (GC)` as well as
`L₁(μ, ker(dualEquiv ℝ ℕ f)) ∉ (GC)` for every finite nonzero measure `μ`. -/
theorem exists_infiniteSupport_two_mul_norm_sup_lt_and_not_hasClassGC_lp_one.{u} :
    ∃ f : lp (fun _ : ℕ ↦ ℝ) 1,
      Infinite (Function.support (f : ℕ → ℝ)) ∧
      2 * sSup (Set.range fun n : ℕ ↦ |f n|) < ‖f‖ ∧
      (∀ n : ℕ, 2 * |f n| < ∑' k : ℕ, |f k|) ∧
      ¬ HasClassGC (LinearMap.ker (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ f).toLinearMap) ∧
      (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsFiniteMeasure μ] [NeZero μ],
        ¬ HasClassGC (MeasureTheory.Lp
          (LinearMap.ker (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ f).toLinearMap) 1 μ)) := by
  have hhas : HasSum (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n) (1 - 2 / 3 : ℝ)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  let f : lp (fun _ : ℕ ↦ ℝ) 1 :=
    ⟨(fun n : ℕ ↦ (2 / 3 : ℝ) ^ n : PreLp _), by
      change Memℓp (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n) 1
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
      simpa [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (2 / 3 : ℝ) ^ _)] using
        hhas.summable⟩
  have hf_apply (n : ℕ) : f n = (2 / 3 : ℝ) ^ n := rfl
  have hsupp : Infinite (Function.support (f : ℕ → ℝ)) := by
    rw [Set.infinite_coe_iff]
    have heq : Function.support (f : ℕ → ℝ) = Set.univ := by
      ext n
      simp only [Function.mem_support, Set.mem_univ, iff_true, hf_apply]
      positivity
    rw [heq]; exact Set.infinite_univ
  have htsum_eq : (∑' n : ℕ, |f n|) = 3 := by
    have h1 : (fun n : ℕ ↦ |f n|) = fun n : ℕ ↦ (2 / 3 : ℝ) ^ n := by
      ext n; rw [hf_apply, abs_of_pos (by positivity)]
    rw [h1, hhas.tsum_eq]; norm_num
  have habs_le (n : ℕ) : |f n| ≤ 1 := by
    rw [hf_apply, abs_of_pos (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hsup_le : sSup (Set.range fun n : ℕ ↦ |f n|) ≤ 1 :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨n, rfl⟩; exact habs_le n)
  have hlt_sup : 2 * sSup (Set.range fun n : ℕ ↦ |f n|) < ‖f‖ := by
    rw [← tsum_abs_eq_norm_l1, htsum_eq]; linarith
  have hlt_all (n : ℕ) : 2 * |f n| < ∑' k : ℕ, |f k| := by
    rw [htsum_eq]; linarith [habs_le n]
  exact ⟨f, hsupp, hlt_sup, hlt_all,
    not_hasClassGC_ker_dualEquiv_of_two_mul_lt f hsupp hlt_all,
    fun μ _ _ ↦ not_hasClassGC_lp_one_ker_dualEquiv_of_two_mul_lt μ f hsupp hlt_all⟩

end CanonicalC0Theorems

end Papers.arxiv_2311_15818
