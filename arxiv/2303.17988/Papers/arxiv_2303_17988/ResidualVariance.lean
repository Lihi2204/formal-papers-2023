module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piet Groeneboom and Geurt Jongbloed, "Confidence intervals in monotone regression",
arXiv:2303.17988 (v1), https://arxiv.org/abs/2303.17988. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2303_17988.RemainderBounds

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.UniformSpace.Compact

/-!
# Consistency of the SLSE Residual Variance Estimator

This module establishes the almost-sure consistency of the pilot-smoothed residual variance
estimator $\hat\sigma_{n,0}^2 = n^{-1} \sum_{i=1}^n (Y_i - \tilde f_{n,h_0(n)}(X_i))^2$
(`SLSE.tex` eq. (18)): under the model assumptions of Theorem 1 with $f_0$
continuous on $[0, 1]$ and $h_0(n) \sim c_0 n^{-1/9}$ ($c_0 > 0$), almost surely
$$\hat\sigma_{n,0}^2 \longrightarrow \mathrm{Var}(\varepsilon_0)
  = \mathbb{E}[\varepsilon_0^2] - (\mathbb{E}[\varepsilon_0])^2.$$

## Main declarations

- `Papers.arxiv_2303_17988.tendsto_slseResidualVar_ae`: almost-sure convergence
  `slseResidualVar K (h₀ n) X Y → (∫ ω', (ε 0 ω') ^ 2 ∂P) - (∫ ω', ε 0 ω' ∂P) ^ 2`.

## Source correspondence

From `SLSE.tex` (`arXiv:2303.17988v1`), Section 3, eq. (18).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2303_17988

open ProbabilityTheory

section ResidualVarConsistency

private lemma strong_law_fin_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ}
    (hξ_int : Integrable (ξ 0) P)
    (hξ_indep : Pairwise fun i j ↦ IndepFun (ξ i) (ξ j) P)
    (hξ_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ξ i.val ω) atTop
      (𝓝 (∫ ω', ξ 0 ω' ∂P)) := by
  have hlaw := ProbabilityTheory.strong_law_ae_real ξ hξ_int hξ_indep hξ_ident
  filter_upwards [hlaw] with ω hω
  refine hω.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn0
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ ξ i ω) n, inv_mul_eq_div]

private lemma slse_eq_weighted_avg_on_Icc {K : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {h : ℝ} (hh : 0 < h) (f : ℝ → ℝ) (hf_mono : Monotone f) (u : ℝ) :
    f (u - h) ≤ (∫ x, scaledKernel K h (u - x) * f x) ∧
      (∫ x, scaledKernel K h (u - x) * f x) ≤ f (u + h) := by
  have hf_int : Integrable (fun x ↦ scaledKernel K h (u - x) * f x) volume := by
    have h_ind : (fun x ↦ scaledKernel K h (u - x) * f x) =
        (Set.Icc (u - h) (u + h)).indicator (fun x ↦ scaledKernel K h (u - x) * f x) := by
      ext x; by_cases hx : x ∈ Set.Icc (u - h) (u + h)
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, scaledKernel_eq_zero_of_not_mem_window hK hh hx, zero_mul]
    rw [h_ind]
    have hK_cont : ContinuousOn (fun x ↦ scaledKernel K h (u - x)) (Set.Icc (u - h) (u + h)) :=
      (continuous_const.mul (hK.continuous.comp
        ((continuous_const.sub continuous_id).div_const _))).continuousOn
    let M_f : ℝ := max |f (u - h)| |f (u + h)|
    have hf_on : IntegrableOn f (Set.Icc (u - h) (u + h)) := by
      refine Measure.integrableOn_of_bounded (M := M_f) measure_Icc_lt_top.ne
        hf_mono.measurable.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      have h1 : -M_f ≤ f (u - h) := by
        have := neg_abs_le (f (u - h)); linarith [le_max_left |f (u - h)| |f (u + h)|]
      have h2 : f (u + h) ≤ M_f :=
        (le_abs_self _).trans (le_max_right |f (u - h)| |f (u + h)|)
      exact ⟨h1.trans (hf_mono hx.1), (hf_mono hx.2).trans h2⟩
    exact (hf_on.mul_continuousOn hK_cont isCompact_Icc |>.congr_fun
      (fun _ _ ↦ mul_comm _ _) measurableSet_Icc).integrable_indicator measurableSet_Icc
  have hK_int : Integrable (fun x ↦ scaledKernel K h (u - x)) volume :=
    (integrable_scaledKernel hK.integrable hh).comp_sub_left u
  have hK_one : ∫ x, scaledKernel K h (u - x) = 1 := by
    have hshift : ∫ x, scaledKernel K h (u - x) = ∫ x, scaledKernel K h x := by
      simpa [sub_sub_cancel] using
        (integral_sub_left_eq_self (fun x ↦ scaledKernel K h (u - x)) volume u).symm
    rw [hshift, integral_scaledKernel K hh, hK.integral_eq_one]
  have hK_nn : ∀ x, 0 ≤ scaledKernel K h (u - x) := fun x ↦ by
    rw [scaledKernel_apply]; exact mul_nonneg (inv_nonneg.mpr hh.le) (hK.nonneg _)
  have hle : ∀ x, scaledKernel K h (u - x) * f (u - h) ≤ scaledKernel K h (u - x) * f x :=
    fun x ↦ by
      by_cases hx : x ∈ Set.Icc (u - h) (u + h)
      · exact mul_le_mul_of_nonneg_left (hf_mono hx.1) (hK_nn x)
      · rw [scaledKernel_eq_zero_of_not_mem_window hK hh hx, zero_mul, zero_mul]
  have hge : ∀ x, scaledKernel K h (u - x) * f x ≤ scaledKernel K h (u - x) * f (u + h) :=
    fun x ↦ by
      by_cases hx : x ∈ Set.Icc (u - h) (u + h)
      · exact mul_le_mul_of_nonneg_left (hf_mono hx.2) (hK_nn x)
      · rw [scaledKernel_eq_zero_of_not_mem_window hK hh hx, zero_mul, zero_mul]
  refine ⟨?_, ?_⟩
  · calc f (u - h) = (∫ x, scaledKernel K h (u - x)) * f (u - h) := by rw [hK_one, one_mul]
      _ = ∫ x, scaledKernel K h (u - x) * f (u - h) := (integral_mul_const _ _).symm
      _ ≤ ∫ x, scaledKernel K h (u - x) * f x :=
          integral_mono (hK_int.mul_const _) hf_int hle
  · calc ∫ x, scaledKernel K h (u - x) * f x
        ≤ ∫ x, scaledKernel K h (u - x) * f (u + h) :=
          integral_mono hf_int (hK_int.mul_const _) hge
      _ = (∫ x, scaledKernel K h (u - x)) * f (u + h) := integral_mul_const _ _
      _ = f (u + h) := by rw [hK_one, one_mul]

/-- Deterministic uniform consistency of `isotonicStepFun` on `[a, b] ⊆ [a', b'] ⊆ [0, 1]`
under modulus of continuity `|x - y| < η → |f₀ x - f₀ y| < δ / 2`. -/
private lemma sup_isotonicStepFun_sub_le_of_uc {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (x ε : Fin n → ℝ) {f₀ g G : ℝ → ℝ}
    {a b a' b' g_min D η δ : ℝ}
    (ha'0 : 0 ≤ a') (ha'a : a' < a) (hab : a < b) (hbb' : b < b') (hb'1 : b' ≤ 1)
    (hg_min : 0 < g_min) (_hδ : 0 < δ)
    (hx_mem : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hf₀_mono : MonotoneOn f₀ (Set.Icc (0 : ℝ) 1))
    (hf_uc : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |u - v| < η → |f₀ u - f₀ v| < δ / 2)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_ge : ∀ u ∈ Set.Icc (0 : ℝ) 1, g_min ≤ g u)
    (hG : ∀ u v, (0 : ℝ) ≤ u → u ≤ v → v ≤ 1 → G v - G u = ∫ t in u..v, g t)
    (hKS : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |(n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ x i ≤ u)).card : ℝ) - G u| ≤ D)
    (hmargin : ((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D < g_min * min (min (a - a') (b' - b)) η)
    (hnoise : ∀ i j : Fin n, i ≤ j → L ≤ j.val - i.val + 1 →
      |blockAvg (ε ∘ Tuple.sort x) i j| ≤ δ / 2) :
    ∀ u ∈ Set.Icc a b,
      |isotonicStepFun x (fun i ↦ f₀ (x i) + ε i) u - f₀ u| ≤ δ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set σ := Tuple.sort x
  set xs : Fin n → ℝ := fun k ↦ x (σ k)
  have hxs_mono : Monotone xs := Tuple.monotone_sort x
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha'0.trans ha'a.le, hab.le.trans (hbb'.le.trans hb'1)⟩
  have ha'_mem : a' ∈ Set.Icc (0 : ℝ) 1 := ⟨ha'0, ha'a.le.trans (hab.le.trans (hbb'.le.trans hb'1))⟩
  have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨ha'0.trans (ha'a.le.trans hab.le), hbb'.le.trans hb'1⟩
  have hb'_mem : b' ∈ Set.Icc (0 : ℝ) 1 := ⟨ha'0.trans (ha'a.le.trans (hab.le.trans hbb'.le)), hb'1⟩
  have hm_min1 : min (min (a - a') (b' - b)) η ≤ a - a' :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hm_min2 : min (min (a - a') (b' - b)) η ≤ b' - b :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hm_min3 : min (min (a - a') (b' - b)) η ≤ η := min_le_right _ _
  have hm1 : ((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D < g_min * (a - a') :=
    lt_of_lt_of_le hmargin (mul_le_mul_of_nonneg_left hm_min1 hg_min.le)
  have hm2 : ((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D < g_min * (b' - b) :=
    lt_of_lt_of_le hmargin (mul_le_mul_of_nonneg_left hm_min2 hg_min.le)
  have hm3 : ((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D < g_min * η :=
    lt_of_lt_of_le hmargin (mul_le_mul_of_nonneg_left hm_min3 hg_min.le)
  have hcard_a : L + 1 ≤ (Finset.univ.filter (fun i : Fin n ↦ x i ≤ a)).card := by
    have hlow := le_card_mem_Ioc_of_cdf_dist hn ha'a.le (hKS a' ha'_mem) (hKS a ha_mem)
    have hga : g_min * (a - a') ≤ G a - G a' := by
      rw [hG a' a ha'0 ha'a.le ha_mem.2]
      have hcont' : ContinuousOn g (Set.uIcc (0 : ℝ) 1) := by
        rwa [Set.uIcc_of_le (zero_le_one' ℝ)]
      have hsub : Set.uIcc a' a ⊆ Set.uIcc (0 : ℝ) 1 :=
        Set.uIcc_subset_uIcc (Set.uIcc_of_le (zero_le_one' ℝ) ▸ ha'_mem)
          (Set.uIcc_of_le (zero_le_one' ℝ) ▸ ha_mem)
      calc g_min * (a - a') = ∫ _ in a'..a, g_min := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ t in a'..a, g t :=
            intervalIntegral.integral_mono_on ha'a.le intervalIntegrable_const
              (hcont'.intervalIntegrable.mono_set hsub)
              fun t ht ↦ hg_ge t ⟨ha'_mem.1.trans ht.1, ht.2.trans ha_mem.2⟩
    have hIoc_le : (Finset.univ.filter (fun i : Fin n ↦ a' < x i ∧ x i ≤ a)).card ≤
        (Finset.univ.filter (fun i : Fin n ↦ x i ≤ a)).card :=
      Finset.card_le_card fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩
    have hreal : ((L + 1 : ℕ) : ℝ) <
        ((Finset.univ.filter (fun i : Fin n ↦ x i ≤ a)).card : ℝ) := by
      have h1 : ((L + 1 : ℕ) : ℝ) < (n : ℝ) * (G a - G a' - 2 * D) := by
        have hpos : ((L + 1 : ℕ) : ℝ) / (n : ℝ) < G a - G a' - 2 * D := by linarith
        rwa [div_lt_iff₀ hn_pos, mul_comm] at hpos
      have h2 : ((Finset.univ.filter (fun i : Fin n ↦ a' < x i ∧ x i ≤ a)).card : ℝ) ≤
          ((Finset.univ.filter (fun i : Fin n ↦ x i ≤ a)).card : ℝ) := by exact_mod_cast hIoc_le
      linarith
    exact le_of_lt (by exact_mod_cast hreal)
  have hcard_b : L + 1 ≤ (Finset.univ.filter (fun i : Fin n ↦ b < x i)).card := by
    have hlow := le_card_mem_Ioc_of_cdf_dist hn hbb'.le (hKS b hb_mem) (hKS b' hb'_mem)
    have hgb : g_min * (b' - b) ≤ G b' - G b := by
      rw [hG b b' hb_mem.1 hbb'.le hb'1]
      have hcont' : ContinuousOn g (Set.uIcc (0 : ℝ) 1) := by
        rwa [Set.uIcc_of_le (zero_le_one' ℝ)]
      have hsub : Set.uIcc b b' ⊆ Set.uIcc (0 : ℝ) 1 :=
        Set.uIcc_subset_uIcc (Set.uIcc_of_le (zero_le_one' ℝ) ▸ hb_mem)
          (Set.uIcc_of_le (zero_le_one' ℝ) ▸ hb'_mem)
      calc g_min * (b' - b) = ∫ _ in b..b', g_min := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ t in b..b', g t :=
            intervalIntegral.integral_mono_on hbb'.le intervalIntegrable_const
              (hcont'.intervalIntegrable.mono_set hsub)
              fun t ht ↦ hg_ge t ⟨hb_mem.1.trans ht.1, ht.2.trans hb'_mem.2⟩
    have hIoc_le : (Finset.univ.filter (fun i : Fin n ↦ b < x i ∧ x i ≤ b')).card ≤
        (Finset.univ.filter (fun i : Fin n ↦ b < x i)).card :=
      Finset.card_le_card fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
    have hreal : ((L + 1 : ℕ) : ℝ) <
        ((Finset.univ.filter (fun i : Fin n ↦ b < x i)).card : ℝ) := by
      have h1 : ((L + 1 : ℕ) : ℝ) < (n : ℝ) * (G b' - G b - 2 * D) := by
        have hpos : ((L + 1 : ℕ) : ℝ) / (n : ℝ) < G b' - G b - 2 * D := by linarith
        rwa [div_lt_iff₀ hn_pos, mul_comm] at hpos
      have h2 : ((Finset.univ.filter (fun i : Fin n ↦ b < x i ∧ x i ≤ b')).card : ℝ) ≤
          ((Finset.univ.filter (fun i : Fin n ↦ b < x i)).card : ℝ) := by exact_mod_cast hIoc_le
      linarith
    exact le_of_lt (by exact_mod_cast hreal)
  intro u hu
  have hu_01 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨ha_mem.1.trans hu.1, hu.2.trans hb_mem.2⟩
  set S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ xs k ≤ u)
  have hS_card_lb : L + 1 ≤ S.card := by
    have hbij : S.card = (Finset.univ.filter (fun i : Fin n ↦ x i ≤ u)).card :=
      Finset.card_bij (fun k _ ↦ σ k)
        (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ _ _ heq ↦ σ.injective heq)
        (fun i hi ↦ ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [xs, σ] using (Finset.mem_filter.mp hi).2⟩, σ.apply_symm_apply i⟩)
    rw [hbij]
    exact hcard_a.trans (Finset.card_le_card fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans hu.1⟩)
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let k : Fin n := S.max' hS_ne
  have hxsk_le : xs k ≤ u := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have hk_ge_L : L ≤ k.val := by
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin n ↦ j.val < k.val + 1) := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_le (Finset.le_max' S j hj)⟩
    have hcard_lt : (Finset.univ.filter (fun j : Fin n ↦ j.val < k.val + 1)).card ≤ k.val + 1 := by
      have hle : (Finset.univ.filter (fun j : Fin n ↦ j.val < k.val + 1)).card ≤
          (Finset.range (k.val + 1)).card :=
        Finset.card_le_card_of_injOn (fun j : Fin n ↦ j.val)
          (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ hab ↦ Fin.ext hab)
      rwa [Finset.card_range] at hle
    have := hS_card_lb.trans ((Finset.card_le_card hsub).trans hcard_lt)
    omega
  have hk_add_L : k.val + L < n := by
    have hbij : (Finset.univ.filter (fun j : Fin n ↦ u < xs j)).card =
        (Finset.univ.filter (fun i : Fin n ↦ u < x i)).card :=
      Finset.card_bij (fun j _ ↦ σ j)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ heq ↦ σ.injective heq)
        (fun i hi ↦ ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [xs, σ] using (Finset.mem_filter.mp hi).2⟩, σ.apply_symm_apply i⟩)
    have hS_compl_lb : L + 1 ≤ (Finset.univ.filter (fun j : Fin n ↦ u < xs j)).card := by
      rw [hbij]
      exact hcard_b.trans (Finset.card_le_card fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hu.2 (Finset.mem_filter.mp hi).2⟩)
    have hsub_gt : Finset.univ.filter (fun j : Fin n ↦ u < xs j) ⊆
        Finset.univ.filter (fun j : Fin n ↦ k.val < j.val) := fun j hj ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hle; push Not at hle
      linarith [hxs_mono (Fin.le_def.mpr hle), (Finset.mem_filter.mp hj).2]
    have hcard_gt :
        (Finset.univ.filter (fun j : Fin n ↦ k.val < j.val)).card ≤ n - (k.val + 1) := by
      have hle : (Finset.univ.filter (fun j : Fin n ↦ k.val < j.val)).card ≤
          (Finset.Ico (k.val + 1) n).card :=
        Finset.card_le_card_of_injOn (fun j : Fin n ↦ j.val)
          (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
          (fun _ _ _ _ hab ↦ Fin.ext hab)
      rwa [Nat.card_Ico] at hle
    have := hS_compl_lb.trans ((Finset.card_le_card hsub_gt).trans hcard_gt)
    omega
  let k1 : Fin n := ⟨k.val + 1, by omega⟩
  let kL_lo : Fin n := ⟨k.val - L, by omega⟩
  let kL_hi : Fin n := ⟨k.val + L, hk_add_L⟩
  have hu_lt_k1 : u < xs k1 := by
    by_contra hle; push Not at hle
    have := Finset.le_max' S k1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    change k.val + 1 ≤ k.val at this; omega
  have hklo_le : kL_lo ≤ k := Fin.le_def.mpr (by dsimp only [kL_lo]; omega)
  have hk_le_khi : k ≤ kL_hi := Fin.le_def.mpr (by dsimp only [kL_hi]; omega)
  have hk1_le_khi : k1 ≤ kL_hi := Fin.le_def.mpr (by dsimp only [k1, kL_hi]; omega)
  have hklo_le_k1 : kL_lo ≤ k1 := Fin.le_def.mpr (by dsimp only [kL_lo, k1]; omega)
  have hgap_lo : xs k1 - xs kL_lo ≤ (((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min := by
    have hraw := order_stat_gap_le hn hg_min hg_cont hg_ge hG hx_mem hKS hklo_le_k1
    have hval : k1.val - kL_lo.val = L + 1 := by dsimp only [k1, kL_lo]; omega
    simpa only [xs, σ, hval] using hraw
  have hgap_hi : xs kL_hi - xs k ≤ (((L : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min := by
    have hraw := order_stat_gap_le hn hg_min hg_cont hg_ge hG hx_mem hKS hk_le_khi
    have hval : kL_hi.val - k.val = L := by dsimp only [kL_hi]; omega
    simpa only [xs, σ, hval] using hraw
  have hu_sub_lo : u - xs kL_lo < η := by
    have h1 : (((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min < η := by
      rw [div_lt_iff₀ hg_min]; linarith [hm3]
    linarith
  have hi_sub_u : xs kL_hi - u < η := by
    have hL_le : (L : ℝ) / (n : ℝ) ≤ ((L + 1 : ℕ) : ℝ) / (n : ℝ) := by
      gcongr; exact_mod_cast Nat.le_succ L
    have hdiv : ((L : ℝ) / (n : ℝ) + 2 * D) / g_min ≤
        (((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min := by gcongr
    have h1 : (((L + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min < η := by
      rw [div_lt_iff₀ hg_min]; linarith [hm3]
    linarith
  have hstep_eq : isotonicStepFun x (fun i ↦ f₀ (x i) + ε i) u =
      isotonicOrdered (fun j ↦ f₀ (xs j) + (ε ∘ σ) j) k := by
    rw [isotonicStepFun_def, dite_eq_left hn, dite_eq_left hS_ne]
    exact le_antisymm
      (Finset.sup'_le _ _ fun j hj ↦ monotone_isotonicOrdered _ (Finset.le_max' S j hj))
      (Finset.le_sup' _ (Finset.max'_mem S hS_ne))
  have hfxs_mono : Monotone (fun j : Fin n ↦ f₀ (xs j)) :=
    fun _ _ hj ↦ hf₀_mono (hx_mem _) (hx_mem _) (hxs_mono hj)
  have hub_iso := isotonicOrdered_le_of_monotone hfxs_mono (ε ∘ σ) hk_le_khi
  have hlb_iso := le_isotonicOrdered_of_monotone hfxs_mono (ε ∘ σ) hklo_le
  have hnoise_hi : (Finset.univ.filter (· ≤ k)).sup' ⟨k, by simp⟩
      (fun j ↦ blockAvg (ε ∘ σ) j kL_hi) ≤ δ / 2 :=
    Finset.sup'_le _ _ fun j hj ↦ by
      have hjk : j ≤ k := (Finset.mem_filter.mp hj).2
      have hlen : L ≤ kL_hi.val - j.val + 1 := by
        have : j.val ≤ k.val := hjk; dsimp only [kL_hi]; omega
      exact (le_abs_self _).trans (hnoise j kL_hi (le_trans hjk hk_le_khi) hlen)
  have hnoise_lo : -(δ / 2) ≤ (Finset.univ.filter (k ≤ ·)).inf' ⟨k, by simp⟩
      (fun j ↦ blockAvg (ε ∘ σ) kL_lo j) :=
    Finset.le_inf' _ _ fun j hj ↦ by
      have hkj : k ≤ j := (Finset.mem_filter.mp hj).2
      have hlen : L ≤ j.val - kL_lo.val + 1 := by
        have : k.val ≤ j.val := hkj; dsimp only [kL_lo]; omega
      exact (abs_le.mp (hnoise kL_lo j (le_trans hklo_le hkj) hlen)).1
  have hf_hi : f₀ (xs kL_hi) - f₀ u ≤ δ / 2 := by
    have hdist : |xs kL_hi - u| < η := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hu_lt_k1.le.trans (hxs_mono hk1_le_khi)))]
      exact hi_sub_u
    exact (le_abs_self _).trans (le_of_lt (hf_uc (xs kL_hi) (hx_mem _) u hu_01 hdist))
  have hf_lo : f₀ u - f₀ (xs kL_lo) ≤ δ / 2 := by
    have hdist : |u - xs kL_lo| < η := by
      rw [abs_of_nonneg (sub_nonneg.mpr ((hxs_mono hklo_le).trans hxsk_le))]
      exact hu_sub_lo
    exact (le_abs_self _).trans (le_of_lt (hf_uc u hu_01 (xs kL_lo) (hx_mem _) hdist))
  rw [hstep_eq, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Uniform consistency of `isotonicStepFun` on `[2 a_n, 1 - 2 a_n]` with slow boundary decay
`a_n = (log n)^{-2}` for continuous monotone regression functions `f₀`. -/
private lemma eventually_sup_isotonicStepFun_sub_le_slow_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X ε : ℕ → Ω → ℝ} {f₀ g : ℝ → ℝ} {c : ℝ≥0} (hc : 0 < c)
    (hX_meas : ∀ i, Measurable (X i)) (hε_meas : ∀ i, Measurable (ε i))
    (hX_indep : iIndepFun X P) (hε_indep : iIndepFun ε P)
    (hXε_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) P)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (hX_map : ∀ i, P.map (X i) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u)))
    (hε_sub : ∀ i, HasSubgaussianMGF (ε i) c P)
    (hf₀_mono : MonotoneOn f₀ (Set.Icc (0 : ℝ) 1))
    (hf₀_cont : ContinuousOn f₀ (Set.Icc (0 : ℝ) 1)) :
    ∀ δ > 0, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      let an : ℝ := (Real.log n) ^ (-2 : ℝ)
      ∀ u ∈ Set.Icc (2 * an) (1 - 2 * an),
        |isotonicStepFun (fun i : Fin n ↦ X i.val ω)
            (fun i : Fin n ↦ f₀ (X i.val ω) + ε i.val ω) u - f₀ u| ≤ δ := by
  intro δ hδ
  have hc_pos : (0 : ℝ) < c := mod_cast hc
  obtain ⟨g_min, g_max, hg_min, _, hg_ge, hG_int, _, hae_Icc⟩ :=
    density_bounds_Icc hX_meas hg_cont hg_pos hX_map
  have hall_Icc : ∀ᵐ ω ∂P, ∀ i : ℕ, X i ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hae_Icc
  have hμX_eq : ∀ i, P.map (X i) = P.map (X 0) := fun i ↦ (hX_map i).trans (hX_map 0).symm
  set μX : Measure ℝ := P.map (X 0)
  have : IsProbabilityMeasure μX :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas 0).aemeasurable).mpr inferInstance
  have hKS_ae := eventually_kolmogorovSmirnov_le_ae hX_meas hX_indep hμX_eq
    (α := (2 / 5 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨η₀, hη₀_pos, hf_uc_raw⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf₀_cont) (δ / 2) (half_pos hδ)
  have hf_uc : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |x - y| < η₀ → |f₀ x - f₀ y| < δ / 2 := fun x hx y hy hxy ↦ by
    simpa [Real.dist_eq] using hf_uc_raw x hx y hy (by simpa [Real.dist_eq] using hxy)
  let an : ℕ → ℝ := fun n ↦ (Real.log n) ^ (-2 : ℝ)
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have han_zero : Tendsto an atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp hlog_top
  let Ln : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) * (g_min * an n / 2))
  let δn : ℝ := δ / 2
  let E : ℕ → Set Ω := fun n ↦
    if n < 3 then ∅ else
      {ω | ∃ i j : Fin n, i ≤ j ∧ Ln n ≤ j.val - i.val + 1 ∧
        δn ≤ |blockAvg
          (fun k : Fin n ↦ ε (Tuple.sort (fun r : Fin n ↦ X r.val ω) k).val ω) i j|}
  have hE_bound : ∀ᶠ n : ℕ in atTop,
      P.real (E n) ≤ 2 * (n : ℝ) ^ 2 *
        Real.exp (-(n : ℝ) * g_min * an n * δn ^ 2 / (4 * (c : ℝ))) := by
    filter_upwards [eventually_ge_atTop (3 : ℕ), hlog_top.eventually_ge_atTop (1 : ℝ)] with
      n hn3 hlog1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog1
    have han_pos : 0 < an n := Real.rpow_pos_of_pos hlog_pos _
    have hLn_pos : 0 < Ln n := Nat.ceil_pos.mpr (by positivity)
    have hLn_ge : (n : ℝ) * g_min * an n / 2 ≤ (Ln n : ℝ) := by
      dsimp only [Ln]
      exact (by ring : (n : ℝ) * g_min * an n / 2 = (n : ℝ) * (g_min * an n / 2)) ▸
        Nat.le_ceil _
    simp only [E, ite_eq_right (by omega : ¬ n < 3)]
    have hbad : P.real {ω | ∃ i j : Fin n, i ≤ j ∧ Ln n ≤ j.val - i.val + 1 ∧
        δn ≤ |blockAvg (fun k : Fin n ↦ ε (Tuple.sort (fun r : Fin n ↦ X r.val ω) k).val ω) i j|} ≤
        2 * (n : ℝ) ^ 2 * Real.exp (-(Ln n : ℝ) * δn ^ 2 / (2 * (c : ℝ))) := by
      let Xn : Ω → Fin n → ℝ := fun ω i ↦ X i.val ω
      let εn : Ω → Fin n → ℝ := fun ω i ↦ ε i.val ω
      have hXn_meas : Measurable Xn := Measurable.of_eval fun i ↦ hX_meas i.val
      have hεn_meas : Measurable εn := Measurable.of_eval fun i ↦ hε_meas i.val
      have hindep_n : IndepFun Xn εn P :=
        hXε_indep.comp (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply i.val)
          (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply i.val)
      let B : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
        {p | ∃ i j : Fin n, i ≤ j ∧ Ln n ≤ j.val - i.val + 1 ∧
          δn ≤ |blockAvg (fun k : Fin n ↦ p.2 (Tuple.sort p.1 k)) i j|}
      have hB_meas : MeasurableSet B := by
        have hEq : B = ⋃ σ : Equiv.Perm (Fin n),
            ({p : (Fin n → ℝ) × (Fin n → ℝ) | Tuple.sort p.1 = σ} ∩
              ⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≤ j), ⋃ (_ : Ln n ≤ j.val - i.val + 1),
                {p : (Fin n → ℝ) × (Fin n → ℝ) |
                  δn ≤ |blockAvg (fun k : Fin n ↦ p.2 (σ k)) i j|}) := by
          ext p; simp only [B, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
          exact ⟨fun ⟨i, j, hij, hlen, hge⟩ ↦ ⟨Tuple.sort p.1, rfl, i, j, hij, hlen, hge⟩,
            fun ⟨σ, hσ, i, j, hij, hlen, hge⟩ ↦ ⟨i, j, hij, hlen, hσ ▸ hge⟩⟩
        rw [hEq]
        refine MeasurableSet.iUnion fun σ ↦ ?_
        have hsort_meas : MeasurableSet {x : Fin n → ℝ | Tuple.sort x = σ} := by
          have heq : {x : Fin n → ℝ | Tuple.sort x = σ} =
              (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), {x : Fin n → ℝ | x (σ i) ≤ x (σ j)}) ∩
              (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), ⋂ (_ : σ j < σ i),
                {x : Fin n → ℝ | x (σ i) < x (σ j)}) := by
            ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
            rw [eq_comm, Tuple.eq_sort_iff]
            refine ⟨fun ⟨hmono, hstab⟩ ↦ ⟨fun i j hij ↦ hmono hij, fun i j hij hji ↦
              (hmono hij).lt_of_ne fun hEq ↦ not_le_of_gt hji (hstab hij hEq)⟩,
              fun ⟨h1, h2⟩ ↦ ⟨fun i j hij ↦ h1 i j hij, fun i j hij hEq ↦ by
                by_contra hnot; push Not at hnot; linarith [h2 i j hij hnot]⟩⟩
          rw [heq]
          exact (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
            MeasurableSet.iInter fun _ ↦
              measurableSet_le (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))).inter
            (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
              MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
                measurableSet_lt (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j)))
        refine (hsort_meas.preimage measurable_fst).inter
          (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
            MeasurableSet.iUnion fun _ ↦ ?_)
        have hbm : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
            |blockAvg (fun k : Fin n ↦ p.2 (σ k)) i j|) := by
          simp_rw [blockAvg_def]
          exact continuous_abs.measurable.comp
            ((Finset.measurable_sum (Finset.Icc i j) fun k _ ↦
              (measurable_pi_apply (σ k)).comp measurable_snd).div_const _)
        exact measurableSet_le measurable_const hbm
      have : IsProbabilityMeasure (P.map Xn) :=
        (Measure.isProbabilityMeasure_map_iff hXn_meas.aemeasurable).mpr inferInstance
      have : IsProbabilityMeasure (P.map εn) :=
        (Measure.isProbabilityMeasure_map_iff hεn_meas.aemeasurable).mpr inferInstance
      have hprod := hindep_n.map_prod_eq_prod_map_map hXn_meas.aemeasurable hεn_meas.aemeasurable
      have hslice : ∀ x : Fin n → ℝ, (P.map εn) (Prod.mk x ⁻¹' B) ≤
          ENNReal.ofReal (2 * (n : ℝ) ^ 2 * Real.exp (-(Ln n : ℝ) * δn ^ 2 / (2 * (c : ℝ)))) := by
        intro x; set σ := Tuple.sort x
        have hpre_x : εn ⁻¹' (Prod.mk x ⁻¹' B) =
            {ω | ∃ i j : Fin n, i ≤ j ∧ Ln n ≤ j.val - i.val + 1 ∧
              δn ≤ |(∑ k ∈ Finset.Icc i j, ε (σ k).val ω) / ((j.val - i.val + 1 : ℕ) : ℝ)|} := by
          ext ω; simp [B, blockAvg_def, εn, σ]
        rw [Measure.map_apply hεn_meas (hB_meas.preimage measurable_prodMk_left), hpre_x]
        have hbd := measureReal_sup_blockAvg_ge_le_of_hasSubgaussianMGF hLn_pos
          (hε_indep.precomp (Fin.val_injective.comp σ.injective))
          (fun j ↦ hε_sub (σ j).val) hc (by positivity : 0 ≤ δn)
        rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]; exact ENNReal.ofReal_le_ofReal hbd
      have hmeas_le : P ((fun ω ↦ (Xn ω, εn ω)) ⁻¹' B) ≤
          ENNReal.ofReal (2 * (n : ℝ) ^ 2 * Real.exp (-(Ln n : ℝ) * δn ^ 2 / (2 * (c : ℝ)))) := by
        rw [← Measure.map_apply (hXn_meas.prodMk hεn_meas) hB_meas, hprod,
          Measure.prod_apply hB_meas]
        calc ∫⁻ x, (P.map εn) (Prod.mk x ⁻¹' B) ∂(P.map Xn)
            ≤ ∫⁻ _x, ENNReal.ofReal (2 * (n : ℝ) ^ 2 *
                Real.exp (-(Ln n : ℝ) * δn ^ 2 / (2 * (c : ℝ)))) ∂(P.map Xn) :=
              lintegral_mono hslice
          _ = _ := by rw [lintegral_const, measure_univ, mul_one]
      rw [Measure.real]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans
        (ENNReal.toReal_ofReal (by positivity)).le
    refine hbad.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have hneg_le : -(Ln n : ℝ) ≤ -((n : ℝ) * g_min * an n / 2) := neg_le_neg hLn_ge
    calc -(Ln n : ℝ) * δn ^ 2 / (2 * (c : ℝ))
        ≤ -((n : ℝ) * g_min * an n / 2) * δn ^ 2 / (2 * (c : ℝ)) := by gcongr
      _ = -(n : ℝ) * g_min * an n * δn ^ 2 / (4 * (c : ℝ)) := by ring
  have hsum_E : Summable (fun n : ℕ ↦ P.real (E n)) := by
    have hexp_dom : ∀ᶠ n : ℕ in atTop,
        2 * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) * g_min * an n * δn ^ 2 / (4 * (c : ℝ))) ≤
          (n : ℝ) ^ (-2 : ℝ) := by
      have hratio_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (2 : ℝ))
          atTop (𝓝 0) :=
        tendsto_rpow_mul_log_rpow_zero (a := -(1 / 2 : ℝ)) (b := (2 : ℝ))
          (by norm_num) (by norm_num)
      have hconst_pos : 0 < g_min * δn ^ 2 / (4 * (c : ℝ)) :=
        div_pos (mul_pos hg_min (sq_pos_of_pos (half_pos hδ))) (by positivity)
      have hn4_lim : Tendsto (fun n : ℕ ↦
          2 * (n : ℝ) ^ (4 : ℝ) * Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
        have hc0 : Tendsto (fun n : ℕ ↦
            2 * (((n : ℝ) ^ (1 / 2 : ℝ)) ^ (8 : ℕ) * Real.exp (-((n : ℝ) ^ (1 / 2 : ℝ)))))
            atTop (𝓝 (2 * 0)) :=
          tendsto_const_nhds.mul ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).comp
            ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop))
        rw [mul_zero] at hc0
        refine hc0.congr' ?_
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) 8, ← Real.rpow_mul hn_pos.le]
        norm_num; ring
      filter_upwards [hratio_zero.eventually (gt_mem_nhds hconst_pos),
        hn4_lim.eventually (gt_mem_nhds one_pos),
        eventually_ge_atTop (3 : ℕ)] with n hr_lt hsmall hn3
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have h1 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) * g_min * an n * δn ^ 2 / (4 * (c : ℝ)) := by
        have hr_le : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (2 : ℝ) ≤
            g_min * δn ^ 2 / (4 * (c : ℝ)) := hr_lt.le
        have hmul : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (2 : ℝ) *
            ((n : ℝ) ^ (1 / 2 : ℝ) * an n) ≤
            (g_min * δn ^ 2 / (4 * (c : ℝ))) * ((n : ℝ) ^ (1 / 2 : ℝ) * an n) :=
          mul_le_mul_of_nonneg_right hr_le (by positivity)
        have hcancel : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (2 : ℝ) *
            ((n : ℝ) ^ (1 / 2 : ℝ) * an n) = 1 := by
          dsimp only [an]
          have hpow_n : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) = 1 := by
            rw [← Real.rpow_add hn_pos]; norm_num
          have hpow_l : (Real.log n) ^ (2 : ℝ) * (Real.log n) ^ (-2 : ℝ) = 1 := by
            rw [← Real.rpow_add hlog_pos]; norm_num
          calc _ = ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ)) *
                  ((Real.log n) ^ (2 : ℝ) * (Real.log n) ^ (-2 : ℝ)) := by ring
            _ = 1 := by rw [hpow_n, hpow_l, mul_one]
        have h1_le : 1 ≤ (g_min * δn ^ 2 / (4 * (c : ℝ))) * ((n : ℝ) ^ (1 / 2 : ℝ) * an n) := by
          linarith
        have hsplit : (n : ℝ) * g_min * an n * δn ^ 2 / (4 * (c : ℝ)) =
            (n : ℝ) * ((g_min * δn ^ 2 / (4 * (c : ℝ))) * ((n : ℝ) ^ (1 / 2 : ℝ) * an n)) /
              (n : ℝ) ^ (1 / 2 : ℝ) := by
          have h5 : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
          field_simp [h5, hc_pos.ne']
        rw [hsplit, le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
        have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        calc (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) * 1 := by rw [hsq, mul_one]
          _ ≤ (n : ℝ) * ((g_min * δn ^ 2 / (4 * (c : ℝ))) * ((n : ℝ) ^ (1 / 2 : ℝ) * an n)) :=
              mul_le_mul_of_nonneg_left h1_le hn_pos.le
      have hexp_le : Real.exp (-(n : ℝ) * g_min * an n * δn ^ 2 / (4 * (c : ℝ))) ≤
          Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hneg : -(n : ℝ) * g_min * an n * δn ^ 2 / (4 * (c : ℝ)) =
            -((n : ℝ) * g_min * an n * δn ^ 2 / (4 * (c : ℝ))) := by ring
        linarith
      have hn4_eq : 2 * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ)) * (n : ℝ) ^ (2 : ℝ) =
          2 * (n : ℝ) ^ (4 : ℝ) * Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ)) := by
        have h1 : (n : ℝ) ^ 2 * (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (4 : ℝ) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
        calc 2 * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ)) * (n : ℝ) ^ (2 : ℝ)
            = 2 * ((n : ℝ) ^ 2 * (n : ℝ) ^ (2 : ℝ)) * Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ)) := by ring
          _ = 2 * (n : ℝ) ^ (4 : ℝ) * Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ)) := by rw [h1]
      have hn2_inv : (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ (2 : ℝ))⁻¹ := by
        rw [← Real.rpow_neg hn_pos.le]
      rw [hn2_inv, inv_eq_one_div, le_div_iff₀ (Real.rpow_pos_of_pos hn_pos (2 : ℝ))]
      calc 2 * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) * g_min * an n * δn ^ 2 / (4 * (c : ℝ))) *
              (n : ℝ) ^ (2 : ℝ)
          ≤ 2 * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ)) * (n : ℝ) ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le (by positivity))
              (Real.rpow_nonneg hn_pos.le _)
        _ = 2 * (n : ℝ) ^ (4 : ℝ) * Real.exp (-(n : ℝ) ^ (1 / 2 : ℝ)) := hn4_eq
        _ ≤ 1 := hsmall.le
    have hdom_summ : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) :=
      Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)
    refine Summable.of_norm_bounded_eventually hdom_summ ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hE_bound, hexp_dom] with n hb hd
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact hb.trans hd
  have hE_ae := MeasureTheory.ae_eventually_notMem
    ((tsum_measure_ne_top_iff_summable_measureReal E).mpr hsum_E)
  have hmargin_ev : ∀ᶠ n : ℕ in atTop,
      0 < an n ∧ 4 * an n < 1 ∧
      ((Ln n + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(2 / 5 : ℝ)) <
        g_min * min (min (2 * an n - an n) ((1 - an n) - (1 - 2 * an n))) η₀ := by
    have hratio_small : Tendsto (fun n : ℕ ↦
        (((Ln n + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(2 / 5 : ℝ))) / an n) atTop
        (𝓝 (g_min / 2)) := by
      have hceil_err : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) * an n)) atTop (𝓝 0) := by
        have hr := (tendsto_rpow_mul_log_rpow_zero (a := -(1 : ℝ)) (b := (2 : ℝ))
          (by norm_num) (by norm_num)).const_mul 2
        rw [mul_zero] at hr
        refine hr.congr' ?_
        filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn3
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        dsimp only [an]
        rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg_one, ← Real.rpow_neg hlog_pos.le, neg_neg]
      have hks_err : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-(2 / 5 : ℝ)) / an n) atTop (𝓝 0) := by
        have hr := (tendsto_rpow_mul_log_rpow_zero (a := -(2 / 5 : ℝ)) (b := (2 : ℝ))
          (by norm_num) (by norm_num)).const_mul 2
        rw [mul_zero] at hr
        refine hr.congr' ?_
        filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn3
        have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        dsimp only [an]
        have hpow2 : (Real.log (n : ℝ) ^ (-2 : ℝ))⁻¹ = Real.log (n : ℝ) ^ 2 := by
          rw [← Real.rpow_neg hlog_pos.le]; norm_num
        rw [div_eq_mul_inv (2 * (n : ℝ) ^ (-(2 / 5 : ℝ))), hpow2, ← mul_assoc]; norm_cast
      have hup : Tendsto (fun n : ℕ ↦
          g_min / 2 + 2 / ((n : ℝ) * an n) + 2 * (n : ℝ) ^ (-(2 / 5 : ℝ)) / an n) atTop
          (𝓝 (g_min / 2 + 0 + 0)) :=
        (tendsto_const_nhds.add hceil_err).add hks_err
      rw [add_zero, add_zero] at hup
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (tendsto_const_nhds (x := g_min / 2)) hup ?_ ?_
      · filter_upwards [eventually_ge_atTop (3 : ℕ), hlog_top.eventually_ge_atTop (1 : ℝ)] with
          n hn3 hlog1
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog1
        have han_pos : 0 < an n := Real.rpow_pos_of_pos hlog_pos _
        have hLn_ge : (n : ℝ) * (g_min * an n / 2) ≤ (Ln n : ℝ) := Nat.le_ceil _
        rw [le_div_iff₀ han_pos]
        have h1 : g_min / 2 * an n ≤ ((Ln n : ℝ) + 1) / (n : ℝ) := by
          rw [le_div_iff₀ hn_pos]; linarith
        push_cast; linarith [show 0 ≤ 2 * (n : ℝ) ^ (-(2 / 5 : ℝ)) by positivity]
      · filter_upwards [eventually_ge_atTop (3 : ℕ), hlog_top.eventually_ge_atTop (1 : ℝ)] with
          n hn3 hlog1
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog1
        have han_pos : 0 < an n := Real.rpow_pos_of_pos hlog_pos _
        have hLn_lt : (Ln n : ℝ) < (n : ℝ) * (g_min * an n / 2) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        push_cast
        have hsplit : (((Ln n : ℝ) + 1) / (n : ℝ) + 2 * (n : ℝ) ^ (-(2 / 5 : ℝ))) / an n =
            ((Ln n : ℝ) + 1) / ((n : ℝ) * an n) + 2 * (n : ℝ) ^ (-(2 / 5 : ℝ)) / an n := by
          field_simp [hn_pos.ne', han_pos.ne']
        rw [hsplit]
        have hfirst : ((Ln n : ℝ) + 1) / ((n : ℝ) * an n) ≤ g_min / 2 + 2 / ((n : ℝ) * an n) := by
          rw [div_le_iff₀ (mul_pos hn_pos han_pos)]
          have h1 : (n : ℝ) * (g_min * an n / 2) = (g_min / 2) * ((n : ℝ) * an n) := by ring
          have h2 : (2 / ((n : ℝ) * an n)) * ((n : ℝ) * an n) = 2 :=
            div_mul_cancel₀ 2 (mul_pos hn_pos han_pos).ne'
          linarith [add_mul (g_min / 2) (2 / ((n : ℝ) * an n)) ((n : ℝ) * an n)]
        linarith
    filter_upwards [eventually_ge_atTop (3 : ℕ), hlog_top.eventually_ge_atTop (1 : ℝ),
      han_zero.eventually (gt_mem_nhds (lt_min (by norm_num : (0 : ℝ) < 1 / 8) hη₀_pos)),
      hratio_small.eventually (gt_mem_nhds (show g_min / 2 < g_min by linarith))] with
      n hn3 hlog1 han_small hrat_lt
    have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog1
    have han_pos : 0 < an n := Real.rpow_pos_of_pos hlog_pos _
    have han_lt_18 : an n < 1 / 8 := lt_of_lt_of_le han_small (min_le_left _ _)
    have han_lt_η₀ : an n < η₀ := lt_of_lt_of_le han_small (min_le_right _ _)
    have hmin_eq : min (min (2 * an n - an n) ((1 - an n) - (1 - 2 * an n))) η₀ = an n := by
      have h1 : 2 * an n - an n = an n := by ring
      have h2 : (1 - an n) - (1 - 2 * an n) = an n := by ring
      rw [h1, h2, min_self, min_eq_left han_lt_η₀.le]
    rw [hmin_eq, ← div_lt_iff₀ han_pos]
    exact ⟨han_pos, by linarith, hrat_lt⟩
  filter_upwards [hKS_ae, hall_Icc, hE_ae] with ω hKSω hIccω hEω
  filter_upwards [hKSω, hEω, hmargin_ev, eventually_ge_atTop (3 : ℕ)] with
    n hKSn hEn ⟨han_pos, han4, hmargin⟩ hn3 u hu
  simp only [E, ite_eq_right (by omega : ¬ n < 3), Set.mem_ofPred_eq, not_exists, not_and] at hEn
  have hn_pos_nat : 0 < n := by omega
  have hLn_pos : 0 < Ln n := Nat.ceil_pos.mpr (by positivity)
  exact sup_isotonicStepFun_sub_le_of_uc hn_pos_nat hLn_pos
    (fun i : Fin n ↦ X i.val ω) (fun i : Fin n ↦ ε i.val ω)
    (a := 2 * an n) (b := 1 - 2 * an n) (a' := an n) (b' := 1 - an n)
    (G := fun u ↦ μX.real (Set.Iic u))
    han_pos.le (by linarith) (by linarith) (by linarith) (by linarith)
    hg_min hδ (fun i ↦ hIccω i.val) hf₀_mono hf_uc hg_cont (fun u hu ↦ (hg_ge u hu).1) hG_int
    (fun x _ ↦ hKSn x) hmargin (fun i j hij hlen ↦ le_of_not_ge (hEn i j hij hlen)) hu

/-- **Almost-sure consistency of the SLSE residual variance estimator** (`SLSE.tex` eq. (18)):
under the model assumptions of Theorem 1 with $f_0$ continuous on $[0, 1]$
and $h_0(n) \sim c_0 n^{-1/9}$ ($c_0 > 0$), almost surely
$$\hat\sigma_{n,0}^2 = \frac{1}{n} \sum_{i=1}^n \bigl(Y_i - \tilde f_{n,h_0(n)}(X_i)\bigr)^2
\longrightarrow \mathrm{Var}(\varepsilon_0) =
\mathbb{E}[\varepsilon_0^2] - (\mathbb{E}[\varepsilon_0])^2.$$ -/
theorem tendsto_slseResidualVar_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K g f₀ : ℝ → ℝ} (hK : IsSmoothSymmKernel K)
    {X ε : ℕ → Ω → ℝ} {cσ : ℝ≥0} (hcσ : 0 < cσ)
    (hX_meas : ∀ i, Measurable (X i)) (hε_meas : ∀ i, Measurable (ε i))
    (hX_indep : iIndepFun X P) (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hXε_indep : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ ε i ω) P)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u)
    (hX_map : ∀ i, P.map (X i) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g u)))
    (hε_sub : ∀ i, HasSubgaussianMGF (ε i) cσ P)
    (hf₀_mono : MonotoneOn f₀ (Set.Icc (0 : ℝ) 1))
    (hf₀_cont : ContinuousOn f₀ (Set.Icc (0 : ℝ) 1))
    {c₀ : ℝ} (hc₀ : 0 < c₀) {h₀ : ℕ → ℝ}
    (hh₀_asymp : Tendsto (fun n : ℕ ↦ h₀ n / (c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)))) atTop (𝓝 1)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      slseResidualVar K (h₀ n) (fun j : Fin n ↦ X j.val ω)
        (fun j : Fin n ↦ f₀ (X j.val ω) + ε j.val ω)) atTop
      (𝓝 ((∫ ω', (ε 0 ω') ^ 2 ∂P) - (∫ ω', ε 0 ω' ∂P) ^ 2)) := by
  have hcσ_pos : (0 : ℝ) < cσ := mod_cast hcσ
  obtain ⟨_, g_max, _, hg_max, _, _, hG_slope, hae_Icc⟩ :=
    density_bounds_Icc hX_meas hg_cont hg_pos hX_map
  have hall_Icc : ∀ᵐ ω ∂P, ∀ i : ℕ, X i ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr hae_Icc
  have hμX_eq : ∀ i, P.map (X i) = P.map (X 0) := fun i ↦ (hX_map i).trans (hX_map 0).symm
  set μX : Measure ℝ := P.map (X 0)
  have : IsProbabilityMeasure μX :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas 0).aemeasurable).mpr inferInstance
  have hKS_ae := eventually_kolmogorovSmirnov_le_ae hX_meas hX_indep hμX_eq
    (α := (2 / 5 : ℝ)) (by norm_num) (by norm_num)
  have hmax_ε_ae := eventually_max_abs_subgaussian_le_ae hε_sub hcσ
  have hε0_int : Integrable (ε 0) P := (hε_sub 0).integrable
  have hε0_sq_int : Integrable (fun ω ↦ (ε 0 ω) ^ 2) P := integrable_of_subgaussian_sq (hε_sub 0)
  have hε_pw : Pairwise fun i j ↦ IndepFun (ε i) (ε j) P :=
    fun i j hij ↦ hε_indep.indepFun hij
  have hε_sq_pw : Pairwise fun i j ↦ IndepFun (fun ω ↦ (ε i ω) ^ 2) (fun ω ↦ (ε j ω) ^ 2) P :=
    fun i j hij ↦ (hε_pw hij).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hε_sq_ident : ∀ i, IdentDistrib (fun ω ↦ (ε i ω) ^ 2) (fun ω ↦ (ε 0 ω) ^ 2) P P :=
    fun i ↦ (hε_ident i).comp (measurable_id.pow_const 2)
  have hslln_1 := strong_law_fin_mean hε0_int hε_pw hε_ident
  have hslln_2 := strong_law_fin_mean hε0_sq_int hε_sq_pw hε_sq_ident
  obtain ⟨u_fmax, _, hf_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    (continuous_abs.comp_continuousOn hf₀_cont)
  let M_f : ℝ := |f₀ u_fmax|
  have hMf_nn : 0 ≤ M_f := abs_nonneg _
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_deriv
  have hM₀_nn : 0 ≤ M₀ := le_trans (abs_nonneg (K 0)) (hM₀ 0)
  have hM₁_nn : 0 ≤ M₁ := le_trans (abs_nonneg (deriv K 0)) (hM₁ 0)
  let C_K : ℝ := 1 + 2 * M₀ + M₁
  have hCK_pos : 0 < C_K := by dsimp [C_K]; linarith
  have hh₀_pos : ∀ᶠ n in atTop, 0 < h₀ n := by
    filter_upwards [hh₀_asymp.eventually (Ioi_mem_nhds zero_lt_one),
      eventually_gt_atTop 0] with n hn hn0
    have hden : 0 < c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)) := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr hn0; positivity
    exact (div_pos_iff_of_pos_right hden).mp hn
  have hh₀_ub : ∀ᶠ n : ℕ in atTop, h₀ n ≤ 2 * c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)) := by
    filter_upwards [hh₀_asymp.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2)), eventually_gt_atTop 0] with n hn hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hden : 0 < c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)) := by positivity
    rw [div_le_iff₀ hden] at hn; linarith [hn.2]
  let an : ℕ → ℝ := fun n ↦ (Real.log n) ^ (-2 : ℝ)
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have han_zero : Tendsto an atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp hlog_top
  have hh₀_le_an : ∀ᶠ n : ℕ in atTop, h₀ n ≤ an n := by
    have hr := (tendsto_rpow_mul_log_rpow_zero (a := -(1 / 9 : ℝ)) (b := (2 : ℝ))
      (by norm_num) (by norm_num)).const_mul (2 * c₀)
    rw [mul_zero] at hr
    filter_upwards [hh₀_ub, hr.eventually (gt_mem_nhds one_pos),
      eventually_ge_atTop (3 : ℕ), hlog_top.eventually_ge_atTop (1 : ℝ)] with
      n hub hr1 hn3 hlog1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog1
    have han_pos : 0 < an n := Real.rpow_pos_of_pos hlog_pos _
    have hmul : 2 * c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)) * (Real.log n) ^ (2 : ℝ) ≤ 1 := by
      have : 2 * c₀ * ((n : ℝ) ^ (-(1 / 9 : ℝ)) * (Real.log n) ^ (2 : ℝ)) < 1 := hr1
      linarith
    have h1 : 2 * c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)) ≤ an n := by
      have hcancel : (Real.log n) ^ (2 : ℝ) * an n = 1 := by
        dsimp only [an]; rw [← Real.rpow_add hlog_pos]; norm_num
      calc 2 * c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ))
          = (2 * c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ)) * (Real.log n) ^ (2 : ℝ)) * an n := by
              rw [mul_assoc _ ((Real.log n) ^ (2 : ℝ)), hcancel, mul_one]
        _ ≤ 1 * an n := mul_le_mul_of_nonneg_right hmul han_pos.le
        _ = an n := one_mul _
    exact hub.trans h1
  have hbd_rate : Tendsto (fun n : ℕ ↦
      (6 * g_max * an n + 4 * (n : ℝ) ^ (-(2 / 5 : ℝ))) *
        ((1 + C_K) * (M_f + √(6 * (cσ : ℝ)) * √(Real.log n))) ^ 2) atTop (𝓝 0) := by
    let C_B : ℝ := ((1 + C_K) * (M_f + √(6 * (cσ : ℝ)))) ^ 2
    have hCB_nn : 0 ≤ C_B := sq_nonneg _
    have ht1 : Tendsto (fun n : ℕ ↦ 6 * g_max * C_B * (Real.log n) ^ (-1 : ℝ)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp hlog_top).const_mul
        (6 * g_max * C_B)
    have ht2 : Tendsto (fun n : ℕ ↦ 4 * C_B * ((n : ℝ) ^ (-(2 / 5 : ℝ)) * (Real.log n) ^ (1 : ℝ)))
        atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_log_rpow_zero (a := -(2 / 5 : ℝ)) (b := (1 : ℝ))
        (by norm_num) (by norm_num)).const_mul (4 * C_B)
    have hsum_zero : Tendsto (fun n : ℕ ↦
        6 * g_max * C_B * (Real.log n) ^ (-1 : ℝ) +
          4 * C_B * ((n : ℝ) ^ (-(2 / 5 : ℝ)) * (Real.log n) ^ (1 : ℝ))) atTop (𝓝 0) := by
      simpa only [add_zero] using ht1.add ht2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero ?_ ?_
    · filter_upwards [eventually_ge_atTop (3 : ℕ), hlog_top.eventually_ge_atTop (1 : ℝ)] with
        n hn3 hlog1
      have hlog : 0 ≤ Real.log (n : ℝ) := zero_lt_one.trans_le hlog1 |>.le
      have han_pos : 0 < an n := Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog1) _
      positivity
    · filter_upwards [eventually_ge_atTop (3 : ℕ), hlog_top.eventually_ge_atTop (1 : ℝ)] with
        n hn3 hlog1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog1
      have hsqrt_ge1 : (1 : ℝ) ≤ √(Real.log n) := Real.one_le_sqrt.mpr hlog1
      have hsq_ub : ((1 + C_K) * (M_f + √(6 * (cσ : ℝ)) * √(Real.log n))) ^ 2 ≤
          C_B * Real.log n := by
        have hlin : (1 + C_K) * (M_f + √(6 * (cσ : ℝ)) * √(Real.log n)) ≤
            ((1 + C_K) * (M_f + √(6 * (cσ : ℝ)))) * √(Real.log n) := by
          have h1 : M_f + √(6 * (cσ : ℝ)) * √(Real.log n) ≤
              (M_f + √(6 * (cσ : ℝ))) * √(Real.log n) := by
            nlinarith [show 0 ≤ √(6 * (cσ : ℝ)) by positivity]
          calc (1 + C_K) * (M_f + √(6 * (cσ : ℝ)) * √(Real.log n))
              ≤ (1 + C_K) * ((M_f + √(6 * (cσ : ℝ))) * √(Real.log n)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = ((1 + C_K) * (M_f + √(6 * (cσ : ℝ)))) * √(Real.log n) := by ring
        calc ((1 + C_K) * (M_f + √(6 * (cσ : ℝ)) * √(Real.log n))) ^ 2
            ≤ (((1 + C_K) * (M_f + √(6 * (cσ : ℝ)))) * √(Real.log n)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hlin 2
          _ = C_B * (√(Real.log n)) ^ 2 := by dsimp only [C_B]; ring
          _ = C_B * Real.log n := by rw [Real.sq_sqrt hlog_pos.le]
      have hlog_comb : an n * Real.log n = (Real.log n) ^ (-1 : ℝ) := by
        dsimp only [an]
        calc (Real.log n) ^ (-2 : ℝ) * Real.log n
            = (Real.log n) ^ (-2 : ℝ) * (Real.log n) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (Real.log n) ^ (-1 : ℝ) := by rw [← Real.rpow_add hlog_pos]; norm_num
      calc (6 * g_max * an n + 4 * (n : ℝ) ^ (-(2 / 5 : ℝ))) *
              ((1 + C_K) * (M_f + √(6 * (cσ : ℝ)) * √(Real.log n))) ^ 2
          ≤ (6 * g_max * an n + 4 * (n : ℝ) ^ (-(2 / 5 : ℝ))) * (C_B * Real.log n) :=
            mul_le_mul_of_nonneg_left hsq_ub (by positivity)
        _ = 6 * g_max * C_B * (an n * Real.log n) +
              4 * C_B * ((n : ℝ) ^ (-(2 / 5 : ℝ)) * (Real.log n) ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = 6 * g_max * C_B * (Real.log n) ^ (-1 : ℝ) +
              4 * C_B * ((n : ℝ) ^ (-(2 / 5 : ℝ)) * (Real.log n) ^ (1 : ℝ)) := by
            rw [hlog_comb]
  let m₁ : ℝ := ∫ ω', ε 0 ω' ∂P
  let m₂ : ℝ := ∫ ω', (ε 0 ω') ^ 2 ∂P
  have hm₂_nn : 0 ≤ m₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hslow := eventually_sup_isotonicStepFun_sub_le_slow_ae hcσ
    hX_meas hε_meas hX_indep hε_indep hXε_indep hg_cont hg_pos hX_map hε_sub hf₀_mono hf₀_cont
  filter_upwards [hKS_ae, hall_Icc, hmax_ε_ae, hslln_1, hslln_2,
    ae_all_iff.mpr fun k : ℕ ↦ hslow (1 / ((k : ℝ) + 1)) (by positivity)] with
    ω hKSω hIccω hmaxω hlaw1 hlaw2 hslowω
  have hd_sq_zero : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ j : Fin n,
        (f₀ (X j.val ω) - slse K (h₀ n) (h₀ n) (fun r : Fin n ↦ X r.val ω)
          (fun r : Fin n ↦ f₀ (X r.val ω) + ε r.val ω) (X j.val ω)) ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / √(η / 2))
    let δ : ℝ := 2 / ((k : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    have hδ_sq_le : δ ^ 2 ≤ η / 2 := by
      have h1 : 2 / √(η / 2) < (k : ℝ) + 1 := hk.trans (by linarith)
      have h2 : δ ≤ √(η / 2) := by
        dsimp only [δ]; rw [div_le_iff₀ (by positivity)]
        have h3 := (div_lt_iff₀ (Real.sqrt_pos.mpr (half_pos hη))).mp h1
        linarith
      calc δ ^ 2 ≤ (√(η / 2)) ^ 2 := pow_le_pow_left₀ hδ_pos.le h2 2
        _ = η / 2 := Real.sq_sqrt (half_pos hη).le
    obtain ⟨η_f, hηf_pos, hf_uc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hf₀_cont)
      (δ / 2) (half_pos hδ_pos)
    have hh₀_zero : Tendsto h₀ atTop (𝓝 0) := by
      have hlim : Tendsto (fun n : ℕ ↦ 2 * c₀ * (n : ℝ) ^ (-(1 / 9 : ℝ))) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 9)).comp
          tendsto_natCast_atTop_atTop).const_mul (2 * c₀)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (hh₀_pos.mono fun _ h ↦ h.le) hh₀_ub
    filter_upwards [hKSω, hmaxω, hslowω k, hh₀_pos, hh₀_le_an,
      Metric.tendsto_nhds.mp hh₀_zero η_f hηf_pos,
      han_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
      hbd_rate.eventually (gt_mem_nhds (half_pos hη)),
      eventually_ge_atTop (3 : ℕ),
      hlog_top.eventually_ge_atTop (1 : ℝ)] with
      n hKSn hmaxn hslown hn₀_pos hh₀_an hh₀_ηf han_18 hbd_lt hn3 hlog1
    have hn_pos_nat : 0 < n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
    have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog1
    have han_pos : 0 < an n := Real.rpow_pos_of_pos hlog_pos _
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := hlog_pos.le
    let x_vec : Fin n → ℝ := fun j ↦ X j.val ω
    let y_vec : Fin n → ℝ := fun j ↦ f₀ (X j.val ω) + ε j.val ω
    let fhat : ℝ → ℝ := isotonicStepFun x_vec y_vec
    let ftilde : ℝ → ℝ := slse K (h₀ n) (h₀ n) x_vec y_vec
    let d : Fin n → ℝ := fun j ↦ f₀ (x_vec j) - ftilde (x_vec j)
    have h_int_bd : ∀ u ∈ Set.Icc (3 * an n) (1 - 3 * an n), |ftilde u - f₀ u| ≤ δ := by
      intro u hu
      have hu_Icc : u ∈ Set.Icc (h₀ n) (1 - h₀ n) :=
        ⟨hh₀_an.trans (by linarith [hu.1]), hu.2.trans (by linarith)⟩
      have hu_lo : u - h₀ n ∈ Set.Icc (2 * an n) (1 - 2 * an n) :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hu_hi : u + h₀ n ∈ Set.Icc (2 * an n) (1 - 2 * an n) :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hu_01 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hlo_01 : u - h₀ n ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu_lo.1], by linarith [hu_lo.2]⟩
      have hhi_01 : u + h₀ n ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu_hi.1], by linarith [hu_hi.2]⟩
      dsimp only [ftilde]
      rw [slse_eq_slseInterior_of_mem_Icc K x_vec y_vec hu_Icc, slseInterior_apply]
      have havg := slse_eq_weighted_avg_on_Icc hK hn₀_pos fhat
        (monotone_isotonicStepFun x_vec y_vec) u
      have h1 := abs_le.mp (hslown (u - h₀ n) hu_lo)
      have h2 := abs_le.mp (hslown (u + h₀ n) hu_hi)
      have hh₀_lt_ηf : h₀ n < η_f := by
        simpa [Real.dist_eq, abs_of_pos hn₀_pos] using hh₀_ηf
      have hf1 : |f₀ (u - h₀ n) - f₀ u| ≤ δ / 2 := le_of_lt (by
        simpa [Real.dist_eq] using hf_uc (u - h₀ n) hlo_01 u hu_01
          (by rw [Real.dist_eq, show u - h₀ n - u = -h₀ n by ring, abs_neg, abs_of_pos hn₀_pos]
              exact hh₀_lt_ηf))
      have hf2 : |f₀ (u + h₀ n) - f₀ u| ≤ δ / 2 := le_of_lt (by
        simpa [Real.dist_eq] using hf_uc (u + h₀ n) hhi_01 u hu_01
          (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hn₀_pos]; exact hh₀_lt_ηf))
      have h1_lo : -(1 / ((k : ℝ) + 1)) ≤ fhat (u - h₀ n) - f₀ (u - h₀ n) := h1.1
      have h2_hi : fhat (u + h₀ n) - f₀ (u + h₀ n) ≤ 1 / ((k : ℝ) + 1) := h2.2
      change |(∫ v, scaledKernel K (h₀ n) (u - v) * fhat v) - f₀ u| ≤ δ
      have havg_lo : fhat (u - h₀ n) ≤ ∫ v, scaledKernel K (h₀ n) (u - v) * fhat v := havg.1
      have havg_hi : ∫ v, scaledKernel K (h₀ n) (u - v) * fhat v ≤ fhat (u + h₀ n) := havg.2
      rw [abs_le]
      dsimp only [fhat, δ] at havg_lo havg_hi h1_lo h2_hi hf1 hf2 ⊢
      have hδ2 : 2 / ((k : ℝ) + 1) / 2 + 1 / ((k : ℝ) + 1) = 2 / ((k : ℝ) + 1) := by ring
      have hδ2_neg : -(2 / ((k : ℝ) + 1)) = -(2 / ((k : ℝ) + 1) / 2) - 1 / ((k : ℝ) + 1) := by
        ring
      exact ⟨by linarith [(abs_le.mp hf1).1, h1_lo, havg_lo, hδ2_neg],
        by linarith [(abs_le.mp hf2).2, h2_hi, havg_hi, hδ2]⟩
    let M_y : ℝ := M_f + √(6 * (cσ : ℝ)) * √(Real.log n)
    have hMy_nn : 0 ≤ M_y := by dsimp [M_y]; positivity
    have hy_bd : ∀ j : Fin n, |y_vec j| ≤ M_y := fun j ↦ by
      have hf_j : |f₀ (x_vec j)| ≤ M_f := hf_max (hIccω j.val)
      have hε_j : |ε j.val ω| ≤ √(6 * (cσ : ℝ)) * √(Real.log n) := hmaxn j
      dsimp only [y_vec, M_y]
      exact (abs_add_le _ _).trans (add_le_add hf_j hε_j)
    have hd_all_bd : ∀ j : Fin n, d j ^ 2 ≤ ((1 + C_K) * M_y) ^ 2 := fun j ↦ by
      have hft : |ftilde (x_vec j)| ≤ C_K * M_y :=
        abs_slse_le_of_abs_le hK hn₀_pos le_rfl hMy_nn hM₀ hM₁ x_vec hy_bd (hIccω j.val)
      have hf0 : |f₀ (x_vec j)| ≤ M_y := (hf_max (hIccω j.val)).trans (by
        dsimp [M_y]; linarith [show 0 ≤ √(6 * (cσ : ℝ)) * √(Real.log n) by positivity])
      have hd_abs : |d j| ≤ (1 + C_K) * M_y := by
        dsimp only [d]
        calc |f₀ (x_vec j) - ftilde (x_vec j)|
            ≤ |f₀ (x_vec j)| + |ftilde (x_vec j)| := abs_sub _ _
          _ ≤ M_y + C_K * M_y := add_le_add hf0 hft
          _ = (1 + C_K) * M_y := by ring
      calc d j ^ 2 = |d j| ^ 2 := (sq_abs _).symm
        _ ≤ ((1 + C_K) * M_y) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd_abs 2
    let S_int : Finset (Fin n) :=
      Finset.univ.filter fun j : Fin n ↦ x_vec j ∈ Set.Icc (3 * an n) (1 - 3 * an n)
    let S_bd : Finset (Fin n) :=
      Finset.univ.filter fun j : Fin n ↦ x_vec j ∉ Set.Icc (3 * an n) (1 - 3 * an n)
    have hS_bd_card : (S_bd.card : ℝ) ≤
        (n : ℝ) * (6 * g_max * an n + 4 * (n : ℝ) ^ (-(2 / 5 : ℝ))) := by
      let S_lo : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ x_vec j ≤ 3 * an n
      let S_hi : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦
        1 - 3 * an n < x_vec j ∧ x_vec j ≤ 1
      have hsub_u : S_bd ⊆ S_lo ∪ S_hi := fun j hj ↦ by
        have hmem := (Finset.mem_filter.mp hj).2
        have h01 := hIccω j.val
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
        rcases hmem with h1 | h2
        · exact Or.inl ⟨Finset.mem_univ _, h1.le⟩
        · exact Or.inr ⟨Finset.mem_univ _, h2, h01.2⟩
      have hlo_card : (S_lo.card : ℝ) ≤
          (n : ℝ) * (3 * g_max * an n + 2 * (n : ℝ) ^ (-(2 / 5 : ℝ))) := by
        have hKS_3a := abs_le.mp (hKSn (3 * an n))
        have hG0 : μX.real (Set.Iic 0) = 0 := by
          dsimp only [μX]
          rw [Measure.real, hX_map 0, withDensity_apply _ measurableSet_Iic]
          have hzero : ∫⁻ x in Set.Iic (0 : ℝ),
              ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g x) = 0 := by
            have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 :=
              ae_iff.mpr (by
                simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton, measure_singleton])
            have hae0 : (fun x : ℝ ↦ ENNReal.ofReal (Set.indicator (Set.Icc (0 : ℝ) 1) g x)) =ᵐ[
                volume.restrict (Set.Iic (0 : ℝ))] 0 := by
              filter_upwards [ae_restrict_mem measurableSet_Iic, ae_restrict_of_ae hne0] with
                x hx hx0
              have hx_neg : x < 0 := lt_of_le_of_ne hx hx0
              simp [Set.indicator_of_notMem (show x ∉ Set.Icc (0 : ℝ) 1 by simp [hx_neg])]
            rw [lintegral_congr_ae hae0]; simp
          simp [hzero]
        have hG_3a := (hG_slope 0 (3 * an n) le_rfl (by positivity) (by linarith)).2
        rw [hG0, sub_zero] at hG_3a
        have h1 : (n : ℝ)⁻¹ * (S_lo.card : ℝ) ≤
            3 * g_max * an n + 2 * (n : ℝ) ^ (-(2 / 5 : ℝ)) := by
          dsimp [S_lo, x_vec]; linarith [hKS_3a.2]
        rwa [inv_mul_le_iff₀ hn_pos] at h1
      have hhi_card : (S_hi.card : ℝ) ≤
          (n : ℝ) * (3 * g_max * an n + 2 * (n : ℝ) ^ (-(2 / 5 : ℝ))) := by
        have hc := card_mem_Ioc_le_of_cdf_dist (X := x_vec) (G := fun u ↦ μX.real (Set.Iic u))
          hn_pos_nat (by linarith : 1 - 3 * an n ≤ 1) (hKSn (1 - 3 * an n)) (hKSn 1)
        have hG_hi := (hG_slope (1 - 3 * an n) 1 (by linarith) (by linarith) le_rfl).2
        have hdiff : 1 - (1 - 3 * an n) = 3 * an n := by ring
        rw [hdiff] at hG_hi
        exact hc.trans (mul_le_mul_of_nonneg_left (by linarith) hn_pos.le)
      have hcard_le : (S_bd.card : ℝ) ≤ (S_lo.card : ℝ) + (S_hi.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub_u).trans (Finset.card_union_le S_lo S_hi)
      linarith
    have hsum_split : ∑ j : Fin n, d j ^ 2 =
        (∑ j ∈ S_int, d j ^ 2) + (∑ j ∈ S_bd, d j ^ 2) := by
      simpa [S_int, S_bd] using (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin n ↦ x_vec j ∈ Set.Icc (3 * an n) (1 - 3 * an n)) (fun j ↦ d j ^ 2)).symm
    have hint_part : (n : ℝ)⁻¹ * ∑ j ∈ S_int, d j ^ 2 ≤ η / 2 := by
      have hterm : ∀ j ∈ S_int, d j ^ 2 ≤ η / 2 := fun j hj ↦ by
        have h1 : |d j| ≤ δ := by
          dsimp only [d]; rw [abs_sub_comm]; exact h_int_bd (x_vec j) (Finset.mem_filter.mp hj).2
        calc d j ^ 2 = |d j| ^ 2 := (sq_abs _).symm
          _ ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ ≤ η / 2 := hδ_sq_le
      calc (n : ℝ)⁻¹ * ∑ j ∈ S_int, d j ^ 2
          ≤ (n : ℝ)⁻¹ * ∑ _j ∈ S_int, (η / 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hn_pos.le)
        _ = ((S_int.card : ℝ) / (n : ℝ)) * (η / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (η / 2) := by
            have hle : (S_int.card : ℝ) ≤ (n : ℝ) := by
              have : S_int.card ≤ n := by simpa using S_int.card_le_univ
              exact_mod_cast this
            exact mul_le_mul_of_nonneg_right ((div_le_one hn_pos).mpr hle) (half_pos hη).le
        _ = η / 2 := one_mul _
    have hbd_part : (n : ℝ)⁻¹ * ∑ j ∈ S_bd, d j ^ 2 < η / 2 := by
      calc (n : ℝ)⁻¹ * ∑ j ∈ S_bd, d j ^ 2
          ≤ (n : ℝ)⁻¹ * ∑ _j ∈ S_bd, ((1 + C_K) * M_y) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hd_all_bd j)
              (inv_nonneg.mpr hn_pos.le)
        _ = (n : ℝ)⁻¹ * ((S_bd.card : ℝ) * ((1 + C_K) * M_y) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ)⁻¹ * (((n : ℝ) * (6 * g_max * an n + 4 * (n : ℝ) ^ (-(2 / 5 : ℝ)))) *
              ((1 + C_K) * M_y) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS_bd_card (sq_nonneg _))
              (inv_nonneg.mpr hn_pos.le)
        _ = (6 * g_max * an n + 4 * (n : ℝ) ^ (-(2 / 5 : ℝ))) *
              ((1 + C_K) * (M_f + √(6 * (cσ : ℝ)) * √(Real.log n))) ^ 2 := by
            dsimp only [M_y]; field_simp [hn_pos.ne']
        _ < η / 2 := hbd_lt
    have htot_nonneg : 0 ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, d j ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have htot_lt : (n : ℝ)⁻¹ * ∑ j : Fin n, d j ^ 2 < η := by
      rw [hsum_split, mul_add]; linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg htot_nonneg]
    exact htot_lt
  have hd_mean_sq_zero : Tendsto (fun n : ℕ ↦
      ((n : ℝ)⁻¹ * ∑ j : Fin n,
        (f₀ (X j.val ω) - slse K (h₀ n) (h₀ n) (fun r : Fin n ↦ X r.val ω)
          (fun r : Fin n ↦ f₀ (X r.val ω) + ε r.val ω) (X j.val ω))) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd_sq_zero
      (.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ : Fin n ↦ (1 : ℝ))
      (fun j : Fin n ↦ f₀ (X j.val ω) - slse K (h₀ n) (h₀ n) (fun r : Fin n ↦ X r.val ω)
        (fun r : Fin n ↦ f₀ (X r.val ω) + ε r.val ω) (X j.val ω))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    calc ((n : ℝ)⁻¹ * ∑ j : Fin n, _) ^ 2
        = (n : ℝ)⁻¹ ^ 2 * (∑ j : Fin n, _) ^ 2 := by ring
      _ ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * ∑ j : Fin n, _) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (n : ℝ)⁻¹ * ∑ j : Fin n, _ := by field_simp [hn_pos.ne']
  have hd_mean_zero : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ j : Fin n,
        (f₀ (X j.val ω) - slse K (h₀ n) (h₀ n) (fun r : Fin n ↦ X r.val ω)
          (fun r : Fin n ↦ f₀ (X r.val ω) + ε r.val ω) (X j.val ω))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hd_mean_sq_zero
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n ↦ ?_
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hcross_sq_zero : Tendsto (fun n : ℕ ↦
      ((n : ℝ)⁻¹ * ∑ j : Fin n, ε j.val ω *
        (f₀ (X j.val ω) - slse K (h₀ n) (h₀ n) (fun r : Fin n ↦ X r.val ω)
          (fun r : Fin n ↦ f₀ (X r.val ω) + ε r.val ω) (X j.val ω))) ^ 2) atTop (𝓝 0) := by
    have hprod : Tendsto (fun n : ℕ ↦
        ((n : ℝ)⁻¹ * ∑ j : Fin n, (ε j.val ω) ^ 2) *
          ((n : ℝ)⁻¹ * ∑ j : Fin n,
            (f₀ (X j.val ω) - slse K (h₀ n) (h₀ n) (fun r : Fin n ↦ X r.val ω)
              (fun r : Fin n ↦ f₀ (X r.val ω) + ε r.val ω) (X j.val ω)) ^ 2))
        atTop (𝓝 (m₂ * 0)) := hlaw2.mul hd_sq_zero
    rw [mul_zero] at hprod
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod
      (.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun j : Fin n ↦ ε j.val ω)
      (fun j : Fin n ↦ f₀ (X j.val ω) - slse K (h₀ n) (h₀ n) (fun r : Fin n ↦ X r.val ω)
        (fun r : Fin n ↦ f₀ (X r.val ω) + ε r.val ω) (X j.val ω))
    calc ((n : ℝ)⁻¹ * ∑ j : Fin n, _) ^ 2
        = (n : ℝ)⁻¹ ^ 2 * (∑ j : Fin n, _) ^ 2 := by ring
      _ ≤ (n : ℝ)⁻¹ ^ 2 * ((∑ j : Fin n, (ε j.val ω) ^ 2) * (∑ j : Fin n, _)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((n : ℝ)⁻¹ * ∑ j : Fin n, (ε j.val ω) ^ 2) * ((n : ℝ)⁻¹ * ∑ j : Fin n, _) := by ring
  have hcross_zero : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ j : Fin n, ε j.val ω *
        (f₀ (X j.val ω) - slse K (h₀ n) (h₀ n) (fun r : Fin n ↦ X r.val ω)
          (fun r : Fin n ↦ f₀ (X r.val ω) + ε r.val ω) (X j.val ω))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hcross_sq_zero
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n ↦ ?_
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hmean_res : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ j : Fin n, slseResidual K (h₀ n) (fun r : Fin n ↦ X r.val ω)
        (fun r : Fin n ↦ f₀ (X r.val ω) + ε r.val ω) j) atTop (𝓝 m₁) := by
    have hsum := hlaw1.add hd_mean_zero
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n _
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [slseResidual_apply]; ring
  have hsq_res : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * ∑ j : Fin n, slseResidual K (h₀ n) (fun r : Fin n ↦ X r.val ω)
        (fun r : Fin n ↦ f₀ (X r.val ω) + ε r.val ω) j ^ 2) atTop (𝓝 m₂) := by
    have hsum := (hlaw2.add (hcross_zero.const_mul 2)).add hd_sq_zero
    rw [mul_zero, add_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n _
    rw [mul_left_comm 2, ← mul_add, ← mul_add]
    congr 1
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [slseResidual_apply]; ring
  have hdiff := hsq_res.sub (hmean_res.pow 2)
  refine hdiff.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn0
  exact (slseResidualVar_eq_sum_sq_sub_sq_mean K (h₀ n) hn0 _ _).symm

end ResidualVarConsistency

end Papers.arxiv_2303_17988
