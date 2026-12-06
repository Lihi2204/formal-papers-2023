/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharadwaj B V K, Pallav Kumar Baruah,
   "Oscillation criteria for higher order coupled systems", arXiv:2303.02914,
   https://arxiv.org/abs/2303.02914. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02914.Defs

import PaperLib.Topology.MetricSpace.AvramescuCompactness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Necessity of Moment Integral Conditions via Schauder Fixed Point and Avramescu Compactness

Formalization of the necessity direction of Theorem 3.2 in Bharadwaj and Baruah
(`arXiv:2303.02914v1`). Assuming two-sided sign-power growth bounds on the nonlinearities `f₁, f₂`,
if the moment integral `J_{n_{3-k}-1}[a_{3-k}](0)` and nested moment integral converge, we
construct a fixed point of the coupled tail-integral operator on
`BoundedContinuousFunction (Set.Ici T) ℝ` (`T ≥ 1`) via Schauder's fixed-point theorem
(`TauCeti.schauderFixedPoint_closedConvex_continuousOn`) and Avramescu's compactness criterion
(`BoundedContinuousFunction.isCompact_closure_of_isBounded_isEquiconvergentAtTop`). The resulting
fixed point yields a bounded proper solution `(x₁, x₂)` with `(x₁(t), x₂(t)) → (1, 0)` (for
`k = 1`) or `(0, -1)` (for `k = 2`) that is not oscillating on `[T, ∞)`, and is strictly
non-oscillating whenever `a_{3-k}` is not eventually almost-everywhere zero.

## Main declarations

* `Papers.«arxiv-2303.02914».exists_bounded_properSolution_not_isOscillatingOn_k1`: existence of a
  bounded proper solution on `[T, ∞)` (`T ≥ 1`) with `x₁ → 1`, `x₂ → 0`, and
  `¬ IsOscillatingOn T x₁ x₂` when `ConvergesMomentIntegral n₂ a₂` and
  `ConvergesNestedMomentIntegral n₁ n₂ a₁ a₂ lam₁` hold.
* `Papers.«arxiv-2303.02914».theorem2_necessity_k1`: strict non-oscillation (`IsNonOscillatingOn`)
  in the `k = 1` case when `a₂` is not almost-everywhere zero on any tail `(T', ∞)`.
* `Papers.«arxiv-2303.02914».exists_bounded_properSolution_not_isOscillatingOn`: combined `k = 1`
  and `k = 2` (via `swapSolution`) counterexample to oscillation of all bounded proper solutions.
* `Papers.«arxiv-2303.02914».theorem2_necessity`: full necessity contrapositive of Theorem 3.2
  covering both `k = 1` and `k = 2`.

## Source correspondence

* B. V. K. Bharadwaj and P. K. Baruah, *Oscillation Criteria for Higher Order Coupled Systems*,
  `arXiv:2303.02914v1` (`main.tex`):
  - Theorem 3.2 (`main.tex:420-427`, `\label{theorem2 for simp osc system}`), necessity proof
    (`main.tex:428-594`): `exists_bounded_properSolution_not_isOscillatingOn_k1`,
    `theorem2_necessity_k1`, `exists_bounded_properSolution_not_isOscillatingOn`,
    `theorem2_necessity`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2303_02914

/-! ### 1. Pointwise and Almost-Everywhere Growth Estimates -/

private lemma abs_le_of_sign_bound {s a M x lam : ℝ} (ha : 0 ≤ a) (hx : x ≠ 0)
    (hlo : a * |x| ^ lam ≤ s * Real.sign x) (hhi : s * Real.sign x ≤ M * a * |x| ^ lam) :
    |s| ≤ M * a * |x| ^ lam := by
  have hnonneg : 0 ≤ s * Real.sign x :=
    le_trans (mul_nonneg ha (Real.rpow_nonneg (abs_nonneg x) lam)) hlo
  have hsign_abs : |Real.sign x| = 1 := by
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · simp [Real.sign_of_neg hneg]
    · exact absurd rfl hx
    · simp [Real.sign_of_pos hpos]
  calc |s| = |s| * |Real.sign x| := by rw [hsign_abs, mul_one]
    _ = |s * Real.sign x| := (abs_mul s (Real.sign x)).symm
    _ = s * Real.sign x := abs_of_nonneg hnonneg
    _ ≤ M * a * |x| ^ lam := hhi

private lemma ae_abs_le_of_sign_bound_single {f : ℝ → ℝ → ℝ} {a : ℝ → ℝ} {lam M : ℝ}
    (hlam : 0 < lam) (ha_nn : ∀ t ≥ 0, 0 ≤ a t) (hf : IsCaratheodoryOn f 0)
    (hbound : ∀ t ≥ 0, ∀ x : ℝ,
      a t * |x| ^ lam ≤ f t x * Real.sign x ∧ f t x * Real.sign x ≤ M * a t * |x| ^ lam) :
    ∀ᵐ t ∂volume.restrict (Set.Ici 0), ∀ x : ℝ, |f t x| ≤ M * a t * |x| ^ lam := by
  filter_upwards [hf.2.1, ae_restrict_mem measurableSet_Ici] with t hcont ht x
  by_cases hx : x = 0
  · subst hx
    rw [abs_zero, Real.zero_rpow (ne_of_gt hlam), mul_zero]
    let u : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hu_lim : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h_rpow : Tendsto (fun k ↦ |u k| ^ lam) atTop (𝓝 0) := by
      have hc0 := (continuous_abs.rpow_const
        (fun _ ↦ Or.inr (le_of_lt hlam))).continuousAt (x := (0 : ℝ))
      simpa [Function.comp_def, Real.zero_rpow (ne_of_gt hlam)] using hc0.tendsto.comp hu_lim
    exact le_of_tendsto_of_tendsto
      ((continuous_abs.comp hcont).continuousAt.tendsto.comp hu_lim)
      (by simpa using h_rpow.const_mul (M * a t))
      (Filter.Eventually.of_forall fun k ↦ abs_le_of_sign_bound (ha_nn t ht) (by positivity)
        (hbound t ht (u k)).1 (hbound t ht (u k)).2)
  · exact abs_le_of_sign_bound (ha_nn t ht) hx (hbound t ht x).1 (hbound t ht x).2

private lemma ae_abs_le_of_satisfiesSignBounds {f₁ f₂ : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ}
    {lam₁ lam₂ M : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (ha₁_nn : ∀ t ≥ 0, 0 ≤ a₁ t) (ha₂_nn : ∀ t ≥ 0, 0 ≤ a₂ t)
    (hf₁ : IsCaratheodoryOn f₁ 0) (hf₂ : IsCaratheodoryOn f₂ 0)
    (hbounds : SatisfiesSignBounds f₁ f₂ a₁ a₂ lam₁ lam₂ M) :
    (∀ᵐ t ∂volume.restrict (Set.Ici 0), ∀ x : ℝ, |f₁ t x| ≤ M * a₁ t * |x| ^ lam₁) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ici 0), ∀ x : ℝ, |f₂ t x| ≤ M * a₂ t * |x| ^ lam₂) :=
  ⟨ae_abs_le_of_sign_bound_single hlam₁ ha₁_nn hf₁ fun t ht x ↦ (hbounds t ht x).1,
    (ae_abs_le_of_sign_bound_single hlam₂ ha₂_nn hf₂.swap_snd
      fun t ht x ↦ (hbounds t ht x).2).mono fun t ht x ↦ by simpa [abs_neg] using ht x⟩

/-! ### 2. Nested Moment Kernel, Tail Vanishing, and Integral Domination -/

private noncomputable def nestedWeight (n₁ n₂ : ℕ) (a₁ a₂ : ℝ → ℝ) (lam₁ t : ℝ) : ℝ :=
  (t ^ (n₁ - 1) / ((n₁ - 1).factorial : ℝ)) * a₁ t *
    (ODE.tailPolyIntegral (n₂ - 1) a₂ t) ^ lam₁

private lemma tailPolyIntegral_nonneg {m : ℕ} {g : ℝ → ℝ} {t : ℝ}
    (hg : ∀ r > t, 0 ≤ g r) : 0 ≤ ODE.tailPolyIntegral m g t := by
  rw [ODE.tailPolyIntegral_apply]
  refine setIntegral_nonneg measurableSet_Ioi fun r hr ↦ ?_
  have hr_sub : 0 ≤ r - t := sub_nonneg.mpr (le_of_lt hr)
  exact mul_nonneg (div_nonneg (pow_nonneg hr_sub m) (Nat.cast_nonneg _)) (hg r hr)

private lemma nestedWeight_nonneg {n₁ n₂ : ℕ} {a₁ a₂ : ℝ → ℝ} {lam₁ t : ℝ}
    (ha₁_nn : ∀ s ≥ 0, 0 ≤ a₁ s) (ha₂_nn : ∀ s ≥ 0, 0 ≤ a₂ s) (ht : 0 ≤ t) :
    0 ≤ nestedWeight n₁ n₂ a₁ a₂ lam₁ t := by
  dsimp only [nestedWeight]
  have hJ : 0 ≤ ODE.tailPolyIntegral (n₂ - 1) a₂ t :=
    tailPolyIntegral_nonneg fun r hr ↦ ha₂_nn r (le_trans ht (le_of_lt hr))
  exact mul_nonneg
    (mul_nonneg (div_nonneg (pow_nonneg ht _) (Nat.cast_nonneg _)) (ha₁_nn t ht))
    (Real.rpow_nonneg hJ lam₁)

private lemma tendsto_setIntegral_Ioi_zero {w : ℝ → ℝ}
    (hw_nn : ∀ t ≥ 0, 0 ≤ w t) (hw_int : IntegrableOn w (Set.Ioi 0)) :
    Tendsto (fun T : ℝ ↦ ∫ s in Set.Ioi T, w s) atTop (𝓝 0) := by
  have h_ind :
      Tendsto (fun T : ℝ ↦ ∫ s in Set.Ioi (0 : ℝ), (Set.Ioi T).indicator w s) atTop (𝓝 0) := by
    conv_rhs => rw [← show (∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ)) = 0 by simp]
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun (T : ℝ) (s : ℝ) ↦ (Set.Ioi T).indicator w s)
      (f := fun _ : ℝ ↦ (0 : ℝ)) (bound := w) (l := (atTop : Filter ℝ))
      (Filter.Eventually.of_forall fun (T : ℝ) ↦
        hw_int.aestronglyMeasurable.indicator measurableSet_Ioi)
      (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
        refine (ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))).mono
          fun s hs ↦ ?_
        have hs0 : 0 ≤ s := le_of_lt hs
        have hind_nn : 0 ≤ (Set.Ioi T).indicator w s :=
          Set.indicator_nonneg
            (fun r (hr : r ∈ Set.Ioi T) ↦ hw_nn r (by linarith [show T < r from hr, hT])) _
        rw [Real.norm_eq_abs, abs_of_nonneg hind_nn]
        by_cases hmem : s ∈ Set.Ioi T <;> simp [hmem, hw_nn s hs0])
      hw_int
      (by
        refine (ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))).mono
          fun s _ ↦ ?_
        refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
        filter_upwards [eventually_ge_atTop s] with (T : ℝ) hT
        simp [Set.notMem_Ioi.mpr hT])
  refine h_ind.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right hT]

private lemma locallyIntegrableOn_Ici_of_intervalIntegrable {g : ℝ → ℝ} {T : ℝ}
    (hg : ∀ a b : ℝ, T ≤ a → a ≤ b → IntervalIntegrable g volume a b) :
    LocallyIntegrableOn g (Set.Ici T) := by
  intro t ht
  refine ⟨Set.Ici T ∩ Set.Icc (t - 1) (t + 1),
    inter_mem_nhdsWithin (Set.Ici T)
      (Icc_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1)), ?_⟩
  have h_inter :
      Set.Ici T ∩ Set.Icc (t - 1) (t + 1) = Set.Icc (max (t - 1) T) (t + 1) := by
    ext s; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici, max_le_iff]; constructor
    · rintro ⟨h3, ⟨h1, h2⟩⟩; exact ⟨⟨h1, h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨h3, ⟨h1, h2⟩⟩
  rw [h_inter]
  have hle : max (t - 1) T ≤ t + 1 := max_le (by linarith) (by linarith [show T ≤ t from ht])
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp (hg _ _ (le_max_right _ _) hle)

private lemma locallyIntegrableOn_Ici_of_converges {n : ℕ} {a : ℝ → ℝ} {T : ℝ}
    (hT : 1 ≤ T) (hconv : ConvergesMomentIntegral n a) :
    LocallyIntegrableOn a (Set.Ici T) := by
  let c : ℝ := ((n - 1).factorial : ℝ)
  have hc_pos : 0 < c := Nat.cast_pos.mpr (Nat.factorial_pos _)
  intro t ht
  let U : Set ℝ := Set.Icc (max (t - 1) T) (t + 1)
  have hU_nhds : U ∈ 𝓝[Set.Ici T] t := by
    have h_eq : Set.Ici T ∩ Set.Icc (t - 1) (t + 1) = U := by
      ext s; simp only [U, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici, max_le_iff]; constructor
      · rintro ⟨h3, ⟨h1, h2⟩⟩; exact ⟨⟨h1, h3⟩, h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨h3, ⟨h1, h2⟩⟩
    rw [← h_eq]
    exact inter_mem_nhdsWithin (Set.Ici T)
      (Icc_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1))
  have hU_sub_Ici : U ⊆ Set.Ici T := fun _ hs ↦ (max_le_iff.mp hs.1).2
  have hU_sub_Ioi : U ⊆ Set.Ioi 0 := fun s hs ↦ by
    have hTs : T ≤ s := hU_sub_Ici hs
    exact Set.mem_Ioi.mpr (by linarith)
  have h_prod_int : IntegrableOn (fun s ↦ (s ^ (n - 1) / c) * a s) U :=
    hconv.mono_set hU_sub_Ioi
  have h_inv_meas : AEStronglyMeasurable (fun s : ℝ ↦ c / s ^ (n - 1)) (volume.restrict U) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Icc
    exact continuousOn_const.div ((continuous_pow _).continuousOn)
      fun s hs ↦ pow_ne_zero _ (by linarith [show 0 < s from hU_sub_Ioi hs])
  have h_inv_bdd : ∀ᵐ s ∂volume.restrict U, ‖c / s ^ (n - 1)‖ ≤ c := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hs1 : 1 ≤ s := le_trans hT (hU_sub_Ici hs)
    have hpow1 : 1 ≤ s ^ (n - 1) := one_le_pow₀ hs1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (le_of_lt hc_pos) (by positivity))]
    exact (div_le_div_of_nonneg_left (le_of_lt hc_pos) zero_lt_one hpow1).trans_eq (div_one c)
  refine ⟨U, hU_nhds, IntegrableOn.congr_fun (h_prod_int.bdd_mul h_inv_meas h_inv_bdd)
    (fun s hs ↦ ?_) measurableSet_Icc⟩
  have hpow_ne : s ^ (n - 1) ≠ 0 := pow_ne_zero _ (by linarith [show 0 < s from hU_sub_Ioi hs])
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  field_simp [hpow_ne, hc_ne]

private lemma moment_integrableOn_Ioi_of_converges {n : ℕ} {a : ℝ → ℝ} {T : ℝ}
    (hT : 1 ≤ T) (ha_nn : ∀ t ≥ 0, 0 ≤ a t) (hconv : ConvergesMomentIntegral n a) :
    IntegrableOn (fun r ↦ (r - T) ^ (n - 1) * ‖a r‖) (Set.Ioi T) := by
  have hsub : Set.Ioi T ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi (by linarith)
  have hloc := locallyIntegrableOn_Ici_of_converges hT hconv
  have hdom := (hconv.mono_set hsub).const_mul ((n - 1).factorial : ℝ)
  refine hdom.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
    (hloc.aestronglyMeasurable.norm.mono_measure
      (Measure.restrict_mono Set.Ioi_subset_Ici_self le_rfl))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hrT : 0 ≤ r - T := sub_nonneg.mpr (le_of_lt hr)
  have hr0 : 0 ≤ r := by linarith [show T < r from hr]
  have hfac : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [norm_mul, norm_norm, Real.norm_of_nonneg (pow_nonneg hrT _),
    Real.norm_of_nonneg (ha_nn r hr0)]
  calc (r - T) ^ (n - 1) * a r
      ≤ r ^ (n - 1) * a r :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hrT (by linarith) _) (ha_nn r hr0)
    _ = ((n - 1).factorial : ℝ) * ((r ^ (n - 1) / ((n - 1).factorial : ℝ)) * a r) := by
        field_simp [hfac]

private lemma sub_pow_div_factorial_le_pow {s T : ℝ} {k m : ℕ}
    (hT : 1 ≤ T) (hs : T < s) (hkm : k ≤ m) :
    (s - T) ^ k / (k.factorial : ℝ) ≤ s ^ m := by
  have hsT : 0 ≤ s - T := sub_nonneg.mpr (le_of_lt hs)
  have hs1 : 1 ≤ s := by linarith
  have hfac1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)
  calc (s - T) ^ k / (k.factorial : ℝ)
      ≤ (s - T) ^ k / 1 := div_le_div_of_nonneg_left (pow_nonneg hsT k) zero_lt_one hfac1
    _ = (s - T) ^ k := div_one _
    _ ≤ s ^ k := pow_le_pow_left₀ hsT (by linarith) k
    _ ≤ s ^ m := pow_le_pow_right₀ hs1 hkm

private lemma iteratedDerivWithin_const_Ici (c T : ℝ) (m : ℕ) :
    iteratedDerivWithin (m + 1) (fun _ : ℝ ↦ c) (Set.Ici T) = fun _ ↦ 0 := by
  ext r
  rw [iteratedDerivWithin_succ']
  have h0 : derivWithin (fun _ : ℝ ↦ c) (Set.Ici T) = fun _ ↦ 0 := by
    ext s
    exact congrFun (derivWithin_const (Set.Ici T) c) s
  simp [h0]

private lemma hasCaratheodoryDerivOn_const_add {n : ℕ} {y g : ℝ → ℝ} {T c : ℝ}
    (hy : ODE.HasCaratheodoryDerivOn n y g T) :
    ODE.HasCaratheodoryDerivOn n (fun t ↦ c + y t) g T := by
  rcases hy with ⟨hn, hcd, hint⟩
  refine ⟨hn, contDiffOn_const.add hcd, fun a b ha hab ↦ ?_⟩
  rcases hint a b ha hab with ⟨hi, heq⟩
  refine ⟨hi, ?_⟩
  have h_iter : ∀ m : ℕ, ∀ t ∈ Set.Ici T,
      iteratedDerivWithin m (fun r ↦ c + y r) (Set.Ici T) t =
        iteratedDerivWithin m (fun _ ↦ c) (Set.Ici T) t +
          iteratedDerivWithin m y (Set.Ici T) t := by
    intro m
    induction m with
    | zero => intro t _; simp
    | succ m ih =>
      intro t ht
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, iteratedDerivWithin_succ,
        derivWithin_congr (fun r hr ↦ ih r hr) (ih t ht)]
      have hd_c : HasDerivWithinAt (iteratedDerivWithin m (fun _ ↦ c) (Set.Ici T)) 0
          (Set.Ici T) t := by
        cases m with
        | zero => simpa using hasDerivWithinAt_const t (Set.Ici T) c
        | succ m' =>
          rw [iteratedDerivWithin_const_Ici]
          exact hasDerivWithinAt_const t (Set.Ici T) 0
      have hdc0 : derivWithin (iteratedDerivWithin m (fun _ ↦ c) (Set.Ici T)) (Set.Ici T) t = 0 :=
        hd_c.derivWithin (uniqueDiffOn_Ici T t ht)
      by_cases hdiff : DifferentiableWithinAt ℝ (iteratedDerivWithin m y (Set.Ici T)) (Set.Ici T) t
      · have hd_sum : HasDerivWithinAt
            (fun r ↦ iteratedDerivWithin m (fun _ ↦ c) (Set.Ici T) r +
              iteratedDerivWithin m y (Set.Ici T) r)
            (0 + derivWithin (iteratedDerivWithin m y (Set.Ici T)) (Set.Ici T) t)
            (Set.Ici T) t :=
          hd_c.add hdiff.hasDerivWithinAt
        rw [hd_sum.derivWithin (uniqueDiffOn_Ici T t ht), hdc0]
      · have hnd_sum : ¬ DifferentiableWithinAt ℝ
            (fun r ↦ iteratedDerivWithin m (fun _ ↦ c) (Set.Ici T) r +
              iteratedDerivWithin m y (Set.Ici T) r) (Set.Ici T) t := by
          intro hsum
          refine hdiff ?_
          convert hsum.sub hd_c.differentiableWithinAt using 1
          ext r; dsimp only [Pi.sub_apply]; ring
        rw [derivWithin_zero_of_not_differentiableWithinAt hnd_sum,
          derivWithin_zero_of_not_differentiableWithinAt hdiff, hdc0, zero_add]
  have h_const_eq :
      iteratedDerivWithin (n - 1) (fun _ : ℝ ↦ c) (Set.Ici T) b =
        iteratedDerivWithin (n - 1) (fun _ : ℝ ↦ c) (Set.Ici T) a := by
    cases hnm : n - 1 with
    | zero => simp
    | succ m' => rw [iteratedDerivWithin_const_Ici]
  rw [h_iter (n - 1) b (le_trans ha hab), h_iter (n - 1) a ha, h_const_eq]
  linarith

private lemma hasCaratheodoryDerivOn_congr {n : ℕ} {u₁ u₂ g₁ g₂ : ℝ → ℝ} {T : ℝ}
    (hu_eq : Set.EqOn u₁ u₂ (Set.Ici T)) (hg_eq : Set.EqOn g₁ g₂ (Set.Ici T))
    (h : ODE.HasCaratheodoryDerivOn n u₁ g₁ T) :
    ODE.HasCaratheodoryDerivOn n u₂ g₂ T := by
  rcases h with ⟨hn, hcd, hint⟩
  refine ⟨hn, hcd.congr hu_eq.symm, fun a b ha hab ↦ ?_⟩
  rcases hint a b ha hab with ⟨hi, heq⟩
  have hsub : Set.uIoc a b ⊆ Set.Ici T := by
    rw [Set.uIoc_of_le hab]
    exact fun s hs ↦ le_trans ha (le_of_lt hs.1)
  have hsub_cc : Set.uIcc a b ⊆ Set.Ici T :=
    (convex_Ici T).ordConnected.uIcc_subset ha (le_trans ha hab)
  refine ⟨hi.congr fun s hs ↦ hg_eq (hsub hs), ?_⟩
  rw [← iteratedDerivWithin_congr hu_eq (le_trans ha hab),
    ← iteratedDerivWithin_congr hu_eq ha,
    ← intervalIntegral.integral_congr fun s hs ↦ hg_eq (hsub_cc hs)]
  exact heq

/-! ### 3. Schauder Fixed-Point Operator and Avramescu Relative Compactness -/

section FixedPointOperator

private noncomputable def extOf (T : ℝ) (x : BoundedContinuousFunction (Set.Ici T) ℝ)
    (t : ℝ) : ℝ :=
  if h : T ≤ t then x ⟨t, h⟩ else 0

private lemma continuousOn_extOf (T : ℝ) (x : BoundedContinuousFunction (Set.Ici T) ℝ) :
    ContinuousOn (extOf T x) (Set.Ici T) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hdist⟩ :=
    Metric.continuousAt_iff.mp (x.continuous.continuousAt (x := ⟨t, ht⟩)) ε hε
  refine ⟨δ, hδ, fun r hrT hr_dist ↦ ?_⟩
  have hrT' : T ≤ r := hrT
  have ht' : T ≤ t := ht
  simp only [extOf, hrT', ht', ↓reduceDIte]
  exact hdist (by simpa [Subtype.dist_eq] using hr_dist)

private lemma abs_extOf_le {T : ℝ} {x : BoundedContinuousFunction (Set.Ici T) ℝ}
    (hx : ‖x‖ ≤ 2) (t : ℝ) : |extOf T x t| ≤ 2 := by
  dsimp only [extOf]
  split_ifs with ht
  · simpa [Real.norm_eq_abs] using (BoundedContinuousFunction.norm_coe_le_norm x ⟨t, ht⟩).trans hx
  · simp

private noncomputable def op₂ (n₂ : ℕ) (f₂ : ℝ → ℝ → ℝ) (T : ℝ)
    (x : BoundedContinuousFunction (Set.Ici T) ℝ) (s : ℝ) : ℝ :=
  (-1 : ℝ) ^ n₂ * ODE.tailPolyIntegral (n₂ - 1) (fun r ↦ f₂ r (extOf T x r)) s

private noncomputable def op₁Fun (n₁ n₂ : ℕ) (f₁ f₂ : ℝ → ℝ → ℝ) (T : ℝ)
    (x : BoundedContinuousFunction (Set.Ici T) ℝ) (t : ℝ) : ℝ :=
  1 + (-1 : ℝ) ^ n₁ *
    ODE.tailPolyIntegral (n₁ - 1) (fun s ↦ f₁ s (op₂ n₂ f₂ T x s)) t

variable {n₁ n₂ : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {lam₁ lam₂ M T : ℝ}
  (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hT : 1 ≤ T)
  (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hM : 1 ≤ M)
  (ha₁_nn : ∀ s ≥ 0, 0 ≤ a₁ s) (ha₂_nn : ∀ s ≥ 0, 0 ≤ a₂ s)
  (hf₁ : IsCaratheodoryOn f₁ 0) (hf₂ : IsCaratheodoryOn f₂ 0)
  (hf₁_ae : ∀ᵐ s ∂volume.restrict (Set.Ici 0), ∀ y : ℝ, |f₁ s y| ≤ M * a₁ s * |y| ^ lam₁)
  (hf₂_ae : ∀ᵐ r ∂volume.restrict (Set.Ici 0), ∀ y : ℝ, |f₂ r y| ≤ M * a₂ r * |y| ^ lam₂)
  (hconv₂ : ConvergesMomentIntegral n₂ a₂)
  (hconv_nest : ConvergesNestedMomentIntegral n₁ n₂ a₁ a₂ lam₁)

include hT hf₂ in
private lemma g₂_locallyIntegrableOn (x : BoundedContinuousFunction (Set.Ici T) ℝ) :
    LocallyIntegrableOn (fun r ↦ f₂ r (extOf T x r)) (Set.Ici T) :=
  locallyIntegrableOn_Ici_of_intervalIntegrable fun a b ha hab ↦
    (hf₂.mono_t₀ (by linarith)).intervalIntegrable_comp (continuousOn_extOf T x) ha hab

include hT hlam₂ hM ha₂_nn hf₂ hf₂_ae hconv₂ in
private lemma g₂_moment_integrableOn {x : BoundedContinuousFunction (Set.Ici T) ℝ}
    (hx : ‖x‖ ≤ 2) :
    IntegrableOn (fun r ↦ (r - T) ^ (n₂ - 1) * ‖f₂ r (extOf T x r)‖) (Set.Ioi T) := by
  have hloc := g₂_locallyIntegrableOn hT hf₂ x
  have hsub : Set.Ioi T ⊆ Set.Ici 0 := Set.Ioi_subset_Ici (by linarith)
  have hmom_a₂ := (moment_integrableOn_Ioi_of_converges hT ha₂_nn hconv₂).const_mul (M * 2 ^ lam₂)
  refine hmom_a₂.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
    (hloc.aestronglyMeasurable.norm.mono_measure
      (Measure.restrict_mono Set.Ioi_subset_Ici_self le_rfl))) ?_
  filter_upwards [(ae_restrict_of_ae_restrict_of_subset hsub hf₂_ae).and
    (ae_restrict_mem measurableSet_Ioi)] with r ⟨hfr, hr⟩
  have hrT : 0 ≤ r - T := sub_nonneg.mpr (le_of_lt hr)
  have hr0 : 0 ≤ r := by linarith [show T < r from hr]
  rw [norm_mul, norm_norm, Real.norm_of_nonneg (pow_nonneg hrT _),
    Real.norm_of_nonneg (ha₂_nn r hr0)]
  have h_f : |f₂ r (extOf T x r)| ≤ M * 2 ^ lam₂ * a₂ r := by
    calc |f₂ r (extOf T x r)|
        ≤ M * a₂ r * |extOf T x r| ^ lam₂ := hfr (extOf T x r)
      _ ≤ M * a₂ r * 2 ^ lam₂ :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) (abs_extOf_le hx r) (le_of_lt hlam₂))
          (mul_nonneg (by linarith) (ha₂_nn r hr0))
      _ = M * 2 ^ lam₂ * a₂ r := by ring
  calc (r - T) ^ (n₂ - 1) * |f₂ r (extOf T x r)|
      ≤ (r - T) ^ (n₂ - 1) * (M * 2 ^ lam₂ * a₂ r) :=
        mul_le_mul_of_nonneg_left h_f (pow_nonneg hrT _)
    _ = M * 2 ^ lam₂ * ((r - T) ^ (n₂ - 1) * a₂ r) := by ring

include hT hlam₂ hM ha₂_nn hf₂ hf₂_ae hconv₂ in
private lemma abs_op₂_le {x : BoundedContinuousFunction (Set.Ici T) ℝ}
    (hx : ‖x‖ ≤ 2) {s : ℝ} (hs : T ≤ s) :
    |op₂ n₂ f₂ T x s| ≤ M * 2 ^ lam₂ * ODE.tailPolyIntegral (n₂ - 1) a₂ s := by
  have hloc := g₂_locallyIntegrableOn hT hf₂ x
  have hmom := g₂_moment_integrableOn hT hlam₂ hM ha₂_nn hf₂ hf₂_ae hconv₂ hx
  have hint_g := ODE.tailPolyIntegral_integrableOn le_rfl hs hloc hmom
  have hint_a := ODE.tailPolyIntegral_integrableOn le_rfl hs
    (locallyIntegrableOn_Ici_of_converges hT hconv₂)
    (moment_integrableOn_Ioi_of_converges hT ha₂_nn hconv₂)
  dsimp only [op₂]
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ODE.tailPolyIntegral_apply,
    ODE.tailPolyIntegral_apply, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans
    (setIntegral_mono_ae_restrict hint_g.norm (hint_a.const_mul _) ?_)
  have hsub : Set.Ioi s ⊆ Set.Ici 0 := Set.Ioi_subset_Ici (by linarith)
  refine ((ae_restrict_of_ae_restrict_of_subset hsub hf₂_ae).and
    (ae_restrict_mem measurableSet_Ioi)).mono fun r ⟨hfr, hr⟩ ↦ ?_
  dsimp only
  have hrs : 0 ≤ r - s := sub_nonneg.mpr (le_of_lt hr)
  have hr0 : 0 ≤ r := by linarith [show s < r from hr]
  rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg hrs _) (Nat.cast_nonneg _))]
  have h_f : |f₂ r (extOf T x r)| ≤ M * 2 ^ lam₂ * a₂ r := by
    calc |f₂ r (extOf T x r)|
        ≤ M * a₂ r * |extOf T x r| ^ lam₂ := hfr (extOf T x r)
      _ ≤ M * a₂ r * 2 ^ lam₂ :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) (abs_extOf_le hx r) (le_of_lt hlam₂))
          (mul_nonneg (by linarith) (ha₂_nn r hr0))
      _ = M * 2 ^ lam₂ * a₂ r := by ring
  calc ((r - s) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ)) * |f₂ r (extOf T x r)|
      ≤ ((r - s) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ)) * (M * 2 ^ lam₂ * a₂ r) :=
        mul_le_mul_of_nonneg_left h_f (div_nonneg (pow_nonneg hrs _) (Nat.cast_nonneg _))
    _ = M * 2 ^ lam₂ * (((r - s) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ)) * a₂ r) := by ring

include hn₂ hT hlam₂ hM ha₂_nn hf₂ hf₂_ae hconv₂ in
private lemma continuousOn_op₂ {x : BoundedContinuousFunction (Set.Ici T) ℝ} (hx : ‖x‖ ≤ 2) :
    ContinuousOn (op₂ n₂ f₂ T x) (Set.Ici T) := by
  have hcd := (ODE.hasCaratheodoryDerivOn_tailPolyIntegral
    (g₂_locallyIntegrableOn hT hf₂ x)
    (g₂_moment_integrableOn hT hlam₂ hM ha₂_nn hf₂ hf₂_ae hconv₂ hx)).1
  have h_eq : (fun s ↦ (-1 : ℝ) ^ n₂ *
        ODE.tailPolyIntegral (n₂ - 1) (fun r ↦ f₂ r (extOf T x r)) s) =
      fun s ↦ (-1 : ℝ) ^ ((n₂ - 1) + 1) *
        ODE.tailPolyIntegral (n₂ - 1) (fun r ↦ f₂ r (extOf T x r)) s := by
    rw [Nat.sub_add_cancel hn₂]
  rw [show op₂ n₂ f₂ T x = _ from h_eq]
  exact hcd.2.1.continuousOn

include hn₂ hT hlam₂ hM ha₂_nn hf₁ hf₂ hf₂_ae hconv₂ in
private lemma g₁_locallyIntegrableOn {x : BoundedContinuousFunction (Set.Ici T) ℝ}
    (hx : ‖x‖ ≤ 2) :
    LocallyIntegrableOn (fun s ↦ f₁ s (op₂ n₂ f₂ T x s)) (Set.Ici T) :=
  locallyIntegrableOn_Ici_of_intervalIntegrable fun a b ha hab ↦
    (hf₁.mono_t₀ (by linarith)).intervalIntegrable_comp
      (continuousOn_op₂ hn₂ hT hlam₂ hM ha₂_nn hf₂ hf₂_ae hconv₂ hx) ha hab

include hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₂ hf₁_ae hf₂_ae hconv₂ in
private lemma ae_abs_g₁_le {x : BoundedContinuousFunction (Set.Ici T) ℝ} (hx : ‖x‖ ≤ 2) :
    ∀ᵐ s ∂volume.restrict (Set.Ici T),
      |f₁ s (op₂ n₂ f₂ T x s)| ≤
        M ^ (1 + lam₁) * 2 ^ (lam₁ * lam₂) * a₁ s *
          (ODE.tailPolyIntegral (n₂ - 1) a₂ s) ^ lam₁ := by
  have hsub : Set.Ici T ⊆ Set.Ici 0 := Set.Ici_subset_Ici.mpr (by linarith)
  filter_upwards [(ae_restrict_of_ae_restrict_of_subset hsub hf₁_ae).and
    (ae_restrict_mem measurableSet_Ici)] with s ⟨hfs, hs⟩
  have hs0 : 0 ≤ s := by linarith [show T ≤ s from hs]
  have hop2 := abs_op₂_le hT hlam₂ hM ha₂_nn hf₂ hf₂_ae hconv₂ hx hs
  have hJ_nn : 0 ≤ ODE.tailPolyIntegral (n₂ - 1) a₂ s :=
    tailPolyIntegral_nonneg fun r hr ↦ ha₂_nn r (le_trans hs0 (le_of_lt hr))
  have hM0 : 0 ≤ M := by linarith
  have hC_nn : 0 ≤ M * 2 ^ lam₂ := by positivity
  calc |f₁ s (op₂ n₂ f₂ T x s)|
      ≤ M * a₁ s * |op₂ n₂ f₂ T x s| ^ lam₁ := hfs (op₂ n₂ f₂ T x s)
    _ ≤ M * a₁ s * (M * 2 ^ lam₂ * ODE.tailPolyIntegral (n₂ - 1) a₂ s) ^ lam₁ :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) hop2 (le_of_lt hlam₁))
          (mul_nonneg hM0 (ha₁_nn s hs0))
    _ = M * a₁ s * ((M ^ lam₁ * (2 ^ lam₂) ^ lam₁) *
          (ODE.tailPolyIntegral (n₂ - 1) a₂ s) ^ lam₁) := by
        rw [Real.mul_rpow hC_nn hJ_nn, Real.mul_rpow hM0 (by positivity)]
    _ = (M * M ^ lam₁) * 2 ^ (lam₂ * lam₁) * a₁ s *
          (ODE.tailPolyIntegral (n₂ - 1) a₂ s) ^ lam₁ := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring
    _ = M ^ (1 + lam₁) * 2 ^ (lam₁ * lam₂) * a₁ s *
          (ODE.tailPolyIntegral (n₂ - 1) a₂ s) ^ lam₁ := by
        rw [Real.rpow_add (by linarith : 0 < M), Real.rpow_one, mul_comm lam₂ lam₁]

include hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae hconv₂ hconv_nest in
private lemma g₁_moment_integrableOn {x : BoundedContinuousFunction (Set.Ici T) ℝ}
    (hx : ‖x‖ ≤ 2) :
    IntegrableOn (fun s ↦ (s - T) ^ (n₁ - 1) * ‖f₁ s (op₂ n₂ f₂ T x s)‖) (Set.Ioi T) := by
  have hloc := g₁_locallyIntegrableOn hn₂ hT hlam₂ hM ha₂_nn hf₁ hf₂ hf₂_ae hconv₂ hx
  have hae := ae_abs_g₁_le hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₂ hf₁_ae hf₂_ae hconv₂ hx
  have hsub_oi : Set.Ioi T ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi (by linarith)
  have hdom := ((hconv_nest.mono_set hsub_oi).const_mul
    (((n₁ - 1).factorial : ℝ) * (M ^ (1 + lam₁) * 2 ^ (lam₁ * lam₂))))
  refine hdom.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
    (hloc.aestronglyMeasurable.norm.mono_measure
      (Measure.restrict_mono Set.Ioi_subset_Ici_self le_rfl))) ?_
  filter_upwards [(ae_restrict_of_ae_restrict_of_subset Set.Ioi_subset_Ici_self hae).and
    (ae_restrict_mem measurableSet_Ioi)] with s ⟨hfs, hs⟩
  have hsT : 0 ≤ s - T := sub_nonneg.mpr (le_of_lt hs)
  have hs0 : 0 ≤ s := by linarith [show T < s from hs]
  have hfac : ((n₁ - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hJ_nn : 0 ≤ ODE.tailPolyIntegral (n₂ - 1) a₂ s :=
    tailPolyIntegral_nonneg fun r hr ↦ ha₂_nn r (le_trans hs0 (le_of_lt hr))
  have ha1_nn := ha₁_nn s hs0
  rw [norm_mul, norm_norm, Real.norm_of_nonneg (pow_nonneg hsT _)]
  calc (s - T) ^ (n₁ - 1) * |f₁ s (op₂ n₂ f₂ T x s)|
      ≤ (s - T) ^ (n₁ - 1) *
          (M ^ (1 + lam₁) * 2 ^ (lam₁ * lam₂) * a₁ s *
            (ODE.tailPolyIntegral (n₂ - 1) a₂ s) ^ lam₁) :=
        mul_le_mul_of_nonneg_left hfs (pow_nonneg hsT _)
    _ ≤ s ^ (n₁ - 1) *
          (M ^ (1 + lam₁) * 2 ^ (lam₁ * lam₂) * a₁ s *
            (ODE.tailPolyIntegral (n₂ - 1) a₂ s) ^ lam₁) := by
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsT (by linarith) _) ?_
        positivity
    _ = ((n₁ - 1).factorial : ℝ) * (M ^ (1 + lam₁) * 2 ^ (lam₁ * lam₂)) *
          nestedWeight n₁ n₂ a₁ a₂ lam₁ s := by
        dsimp only [nestedWeight]
        field_simp [hfac]

include hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae hconv₂ hconv_nest in
private lemma abs_tailPolyIntegral_g₁_le {k : ℕ} (hk : k ≤ n₁ - 1)
    {C_poly : ℝ} (hC_poly : 0 ≤ C_poly)
    {x : BoundedContinuousFunction (Set.Ici T) ℝ} (hx : ‖x‖ ≤ 2) {t : ℝ} (ht : T ≤ t)
    (h_poly : ∀ s, t < s →
      (s - t) ^ k / (k.factorial : ℝ) ≤
        C_poly * (s ^ (n₁ - 1) / ((n₁ - 1).factorial : ℝ))) :
    |ODE.tailPolyIntegral k (fun s ↦ f₁ s (op₂ n₂ f₂ T x s)) t| ≤
      C_poly * (M ^ (1 + lam₁) * 2 ^ (lam₁ * lam₂)) *
        ∫ s in Set.Ioi t, nestedWeight n₁ n₂ a₁ a₂ lam₁ s := by
  have hloc := g₁_locallyIntegrableOn hn₂ hT hlam₂ hM ha₂_nn hf₁ hf₂ hf₂_ae hconv₂ hx
  have hmom := g₁_moment_integrableOn hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂
    hf₁_ae hf₂_ae hconv₂ hconv_nest hx
  have hint_g := ODE.tailPolyIntegral_integrableOn hk ht hloc hmom
  have hint_w : IntegrableOn (nestedWeight n₁ n₂ a₁ a₂ lam₁) (Set.Ioi t) :=
    hconv_nest.mono_set (Set.Ioi_subset_Ioi (by linarith))
  have hae := ae_abs_g₁_le hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₂ hf₁_ae hf₂_ae hconv₂ hx
  rw [ODE.tailPolyIntegral_apply, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans
    (setIntegral_mono_ae_restrict hint_g.norm (hint_w.const_mul _) ?_)
  refine ((ae_restrict_of_ae_restrict_of_subset
      (Set.Ioi_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ht)) hae).and
    (ae_restrict_mem measurableSet_Ioi)).mono fun s ⟨hfs, hs⟩ ↦ ?_
  dsimp only
  have hts : 0 ≤ s - t := sub_nonneg.mpr (le_of_lt hs)
  have hs0 : 0 ≤ s := by linarith [show t < s from hs]
  rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg hts k) (Nat.cast_nonneg _))]
  calc ((s - t) ^ k / (k.factorial : ℝ)) * |f₁ s (op₂ n₂ f₂ T x s)|
      ≤ (C_poly * (s ^ (n₁ - 1) / ((n₁ - 1).factorial : ℝ))) *
          (M ^ (1 + lam₁) * 2 ^ (lam₁ * lam₂) * a₁ s *
            (ODE.tailPolyIntegral (n₂ - 1) a₂ s) ^ lam₁) :=
        mul_le_mul (h_poly s hs) hfs (abs_nonneg _)
          (mul_nonneg hC_poly (div_nonneg (pow_nonneg hs0 _) (Nat.cast_nonneg _)))
    _ = C_poly * (M ^ (1 + lam₁) * 2 ^ (lam₁ * lam₂)) * nestedWeight n₁ n₂ a₁ a₂ lam₁ s := by
        dsimp only [nestedWeight]; ring

include hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae hconv₂ hconv_nest in
private lemma abs_tailPolyIntegral_top_g₁_le
    {x : BoundedContinuousFunction (Set.Ici T) ℝ} (hx : ‖x‖ ≤ 2) {t : ℝ} (ht : T ≤ t) :
    |ODE.tailPolyIntegral (n₁ - 1) (fun s ↦ f₁ s (op₂ n₂ f₂ T x s)) t| ≤
      M ^ (1 + lam₁) * 2 ^ (lam₁ * lam₂) *
        ∫ s in Set.Ioi t, nestedWeight n₁ n₂ a₁ a₂ lam₁ s := by
  simpa using abs_tailPolyIntegral_g₁_le hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂
    hf₁_ae hf₂_ae hconv₂ hconv_nest le_rfl zero_le_one hx ht fun s hs ↦ by
      rw [one_mul]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr (le_of_lt hs)) (by linarith [ht]) _)
        (Nat.cast_nonneg _)

include hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae hconv₂ hconv_nest in
private lemma continuousOn_op₁Fun {x : BoundedContinuousFunction (Set.Ici T) ℝ} (hx : ‖x‖ ≤ 2) :
    ContinuousOn (op₁Fun n₁ n₂ f₁ f₂ T x) (Set.Ici T) := by
  have hcd := (ODE.hasCaratheodoryDerivOn_tailPolyIntegral
    (g₁_locallyIntegrableOn hn₂ hT hlam₂ hM ha₂_nn hf₁ hf₂ hf₂_ae hconv₂ hx)
    (g₁_moment_integrableOn hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂
      hf₁_ae hf₂_ae hconv₂ hconv_nest hx)).1
  have h_eq : (fun t ↦ (-1 : ℝ) ^ n₁ *
        ODE.tailPolyIntegral (n₁ - 1) (fun s ↦ f₁ s (op₂ n₂ f₂ T x s)) t) =
      fun t ↦ (-1 : ℝ) ^ ((n₁ - 1) + 1) *
        ODE.tailPolyIntegral (n₁ - 1) (fun s ↦ f₁ s (op₂ n₂ f₂ T x s)) t := by
    rw [Nat.sub_add_cancel hn₁]
  refine continuousOn_const.add ?_
  rw [h_eq]
  exact hcd.2.1.continuousOn

include ha₁_nn ha₂_nn hconv_nest in
private lemma setIntegral_nestedWeight_Ioi_anti {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h : t₁ ≤ t₂) :
    ∫ s in Set.Ioi t₂, nestedWeight n₁ n₂ a₁ a₂ lam₁ s ≤
      ∫ s in Set.Ioi t₁, nestedWeight n₁ n₂ a₁ a₂ lam₁ s := by
  refine setIntegral_mono_set (hconv_nest.mono_set (Set.Ioi_subset_Ioi ht₁))
    ?_ (Set.Ioi_subset_Ioi h).eventuallySubset
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact nestedWeight_nonneg ha₁_nn ha₂_nn (by linarith [show t₁ < s from hs])

include hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae hconv₂ hconv_nest in
private lemma op₁Fun_bounds_of_mem
    (hT_small : M ^ (1 + lam₁) * 2 ^ (lam₁ * lam₂) *
      ∫ s in Set.Ioi T, nestedWeight n₁ n₂ a₁ a₂ lam₁ s ≤ 1 / 2)
    {x : BoundedContinuousFunction (Set.Ici T) ℝ} (hx : ‖x‖ ≤ 2) {t : ℝ} (ht : T ≤ t) :
    1 / 2 ≤ op₁Fun n₁ n₂ f₁ f₂ T x t ∧ |op₁Fun n₁ n₂ f₁ f₂ T x t| ≤ 2 := by
  have htail := abs_tailPolyIntegral_top_g₁_le hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn
    hf₁ hf₂ hf₁_ae hf₂_ae hconv₂ hconv_nest hx ht
  have hmono := setIntegral_nestedWeight_Ioi_anti ha₁_nn ha₂_nn hconv_nest (by linarith) ht
  have hdiff : |op₁Fun n₁ n₂ f₁ f₂ T x t - 1| ≤ 1 / 2 := by
    dsimp only [op₁Fun]
    rw [add_sub_cancel_left, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact htail.trans ((mul_le_mul_of_nonneg_left hmono (by positivity)).trans hT_small)
  rw [abs_le] at hdiff ⊢
  exact ⟨by linarith, ⟨by linarith, by linarith⟩⟩

include hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae hconv₂ hconv_nest in
private noncomputable def op₁BCF
    (hT_small : M ^ (1 + lam₁) * 2 ^ (lam₁ * lam₂) *
      ∫ s in Set.Ioi T, nestedWeight n₁ n₂ a₁ a₂ lam₁ s ≤ 1 / 2)
    (x : BoundedContinuousFunction (Set.Ici T) ℝ) :
    BoundedContinuousFunction (Set.Ici T) ℝ := by
  classical
  exact if hx : ‖x‖ ≤ 2 then
    BoundedContinuousFunction.mkOfBound
      ⟨fun t : Set.Ici T ↦ op₁Fun n₁ n₂ f₁ f₂ T x t,
        (continuousOn_op₁Fun hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂
          hf₁_ae hf₂_ae hconv₂ hconv_nest hx).domRestrict⟩
      4
      (fun t₁ t₂ ↦ by
        have hb : ∀ t : Set.Ici T, |op₁Fun n₁ n₂ f₁ f₂ T x t| ≤ 2 := fun t ↦
          (op₁Fun_bounds_of_mem hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae
            hconv₂ hconv_nest hT_small hx t.2).2
        rw [Real.dist_eq]
        calc |op₁Fun n₁ n₂ f₁ f₂ T x t₁ - op₁Fun n₁ n₂ f₁ f₂ T x t₂|
            ≤ |op₁Fun n₁ n₂ f₁ f₂ T x t₁| + |op₁Fun n₁ n₂ f₁ f₂ T x t₂| := abs_sub _ _
          _ ≤ 2 + 2 := add_le_add (hb t₁) (hb t₂)
          _ = 4 := by norm_num)
  else 0

include hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae hconv₂ hconv_nest in
private lemma op₁BCF_apply_of_mem
    (hT_small : M ^ (1 + lam₁) * 2 ^ (lam₁ * lam₂) *
      ∫ s in Set.Ioi T, nestedWeight n₁ n₂ a₁ a₂ lam₁ s ≤ 1 / 2)
    {x : BoundedContinuousFunction (Set.Ici T) ℝ} (hx : ‖x‖ ≤ 2) (t : Set.Ici T) :
    op₁BCF hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae
      hconv₂ hconv_nest hT_small x t = op₁Fun n₁ n₂ f₁ f₂ T x t := by
  classical
  simp only [op₁BCF, hx, ↓reduceDIte]
  rfl

include hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae hconv₂ hconv_nest in
private lemma mapsTo_op₁BCF
    (hT_small : M ^ (1 + lam₁) * 2 ^ (lam₁ * lam₂) *
      ∫ s in Set.Ioi T, nestedWeight n₁ n₂ a₁ a₂ lam₁ s ≤ 1 / 2) :
    MapsTo (op₁BCF hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae
      hconv₂ hconv_nest hT_small)
      {x : BoundedContinuousFunction (Set.Ici T) ℝ | ‖x‖ ≤ 2}
      {x : BoundedContinuousFunction (Set.Ici T) ℝ | ‖x‖ ≤ 2} := by
  intro x hx
  rw [Set.mem_ofPred_eq, BoundedContinuousFunction.norm_le (by norm_num)]
  intro t
  rw [op₁BCF_apply_of_mem hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae
    hconv₂ hconv_nest hT_small hx t, Real.norm_eq_abs]
  exact (op₁Fun_bounds_of_mem hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae
    hconv₂ hconv_nest hT_small hx t.2).2

include hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae hconv₂ hconv_nest in
private lemma isEquiconvergentAtTop_image_op₁BCF
    (hT_small : M ^ (1 + lam₁) * 2 ^ (lam₁ * lam₂) *
      ∫ s in Set.Ioi T, nestedWeight n₁ n₂ a₁ a₂ lam₁ s ≤ 1 / 2) :
    BoundedContinuousFunction.IsEquiconvergentAtTop
      ((op₁BCF hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae
        hconv₂ hconv_nest hT_small) ''
        {x : BoundedContinuousFunction (Set.Ici T) ℝ | ‖x‖ ≤ 2}) := by
  rw [BoundedContinuousFunction.isEquiconvergentAtTop_iff]
  have hlim1 : ∀ x ∈ {x : BoundedContinuousFunction (Set.Ici T) ℝ | ‖x‖ ≤ 2},
      Tendsto (op₁BCF hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae
        hconv₂ hconv_nest hT_small x) atTop (𝓝 1) := by
    intro x hx
    have htail0 : Tendsto
        (ODE.tailPolyIntegral (n₁ - 1) (fun s ↦ f₁ s (op₂ n₂ f₂ T x s))) atTop (𝓝 0) :=
      ODE.tendsto_tailPolyIntegral_atTop le_rfl
        (g₁_locallyIntegrableOn hn₂ hT hlam₂ hM ha₂_nn hf₁ hf₂ hf₂_ae hconv₂ hx)
        (g₁_moment_integrableOn hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂
          hf₁_ae hf₂_ae hconv₂ hconv_nest hx)
    have hsub : Tendsto (fun t : Set.Ici T ↦ (t : ℝ)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦
        ⟨⟨max T b, le_max_left _ _⟩, fun t ht ↦ le_trans (le_max_right _ _) ht⟩
    have h1 : Tendsto (fun t : Set.Ici T ↦ op₁Fun n₁ n₂ f₁ f₂ T x t) atTop (𝓝 1) := by
      simpa [op₁Fun] using tendsto_const_nhds.add ((htail0.comp hsub).const_mul ((-1 : ℝ) ^ n₁))
    exact h1.congr fun t ↦ (op₁BCF_apply_of_mem hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn
      hf₁ hf₂ hf₁_ae hf₂_ae hconv₂ hconv_nest hT_small hx t).symm
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨1, hlim1 x hx⟩
  · intro ε hε
    let C : ℝ := M ^ (1 + lam₁) * 2 ^ (lam₁ * lam₂)
    have hC_pos : 0 < C := by positivity
    have h_int_lim : Tendsto (fun T₀ : ℝ ↦ C * ∫ s in Set.Ioi T₀, nestedWeight n₁ n₂ a₁ a₂ lam₁ s)
        atTop (𝓝 0) := by
      simpa using (tendsto_setIntegral_Ioi_zero
        (fun s hs ↦ nestedWeight_nonneg ha₁_nn ha₂_nn hs) hconv_nest).const_mul C
    obtain ⟨T₀, hT₀_ge, hT₀_lt⟩ := ((eventually_ge_atTop T).and
      ((tendsto_order.mp h_int_lim).2 ε hε)).exists
    refine ⟨⟨T₀, hT₀_ge⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ L hL t ht
    have hL1 : L = 1 := tendsto_nhds_unique hL (hlim1 x hx)
    have ht' : T₀ ≤ (t : ℝ) := ht
    rw [hL1, op₁BCF_apply_of_mem hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae
      hconv₂ hconv_nest hT_small hx t, Real.dist_eq]
    have htail := abs_tailPolyIntegral_top_g₁_le hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn
      hf₁ hf₂ hf₁_ae hf₂_ae hconv₂ hconv_nest hx t.2
    have hmono := setIntegral_nestedWeight_Ioi_anti ha₁_nn ha₂_nn hconv_nest (by linarith) ht'
    calc |op₁Fun n₁ n₂ f₁ f₂ T x t - 1|
        = |ODE.tailPolyIntegral (n₁ - 1) (fun s ↦ f₁ s (op₂ n₂ f₂ T x s)) t| := by
          dsimp only [op₁Fun]
          rw [add_sub_cancel_left, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ ≤ C * ∫ s in Set.Ioi (t : ℝ), nestedWeight n₁ n₂ a₁ a₂ lam₁ s := htail
      _ ≤ C * ∫ s in Set.Ioi T₀, nestedWeight n₁ n₂ a₁ a₂ lam₁ s :=
          mul_le_mul_of_nonneg_left hmono (le_of_lt hC_pos)
      _ < ε := hT₀_lt

include hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae hconv₂ hconv_nest in
private lemma equicontinuous_image_op₁BCF
    (hT_small : M ^ (1 + lam₁) * 2 ^ (lam₁ * lam₂) *
      ∫ s in Set.Ioi T, nestedWeight n₁ n₂ a₁ a₂ lam₁ s ≤ 1 / 2) :
    Equicontinuous (fun (h : ((op₁BCF hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂
      hf₁_ae hf₂_ae hconv₂ hconv_nest hT_small) ''
      {x : BoundedContinuousFunction (Set.Ici T) ℝ | ‖x‖ ≤ 2}))
      (t : Set.Ici T) ↦ (h : BoundedContinuousFunction (Set.Ici T) ℝ) t) := by
  intro t₀
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  by_cases hn1_eq : n₁ = 1
  · subst hn1_eq
    let C : ℝ := M ^ (1 + lam₁) * 2 ^ (lam₁ * lam₂)
    have hC_pos : 0 < C := by positivity
    have h_int_lim : Tendsto (fun T₁ : ℝ ↦ C * ∫ s in Set.Ioi T₁, nestedWeight 1 n₂ a₁ a₂ lam₁ s)
        atTop (𝓝 0) := by
      simpa using (tendsto_setIntegral_Ioi_zero
        (fun s hs ↦ nestedWeight_nonneg ha₁_nn ha₂_nn hs) hconv_nest).const_mul C
    obtain ⟨T₁, hT₁_ge, hT₁_lt⟩ := ((eventually_ge_atTop T).and
      ((tendsto_order.mp h_int_lim).2 (ε / 2) (half_pos hε))).exists
    let F : ℝ → ℝ := fun y ↦ C * ∫ s in Set.Icc T y, nestedWeight 1 n₂ a₁ a₂ lam₁ s
    have hF_int : IntegrableOn (nestedWeight 1 n₂ a₁ a₂ lam₁) (Set.Icc T (T₁ + 1)) :=
      hconv_nest.mono_set fun s hs ↦ Set.mem_Ioi.mpr (by linarith [show T ≤ s from hs.1])
    have hF_cont : ContinuousOn F (Set.Icc T (T₁ + 1)) :=
      continuousOn_const.mul (intervalIntegral.continuousOn_primitive_Icc hF_int)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hF_cont) (ε / 2) (half_pos hε)
    refine ⟨min 1 δ₁, lt_min zero_lt_one hδ₁_pos, fun t₁ ht_dist h ↦ ?_⟩
    rcases h with ⟨_, x, hx, rfl⟩
    rw [op₁BCF_apply_of_mem le_rfl hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae
      hconv₂ hconv_nest hT_small hx t₁,
      op₁BCF_apply_of_mem le_rfl hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae
      hconv₂ hconv_nest hT_small hx t₀]
    have h_step : ∀ a b : Set.Ici T, a ≤ b → dist a b < min 1 δ₁ →
        dist (op₁Fun 1 n₂ f₁ f₂ T x a) (op₁Fun 1 n₂ f₁ f₂ T x b) < ε := by
      intro a b hab hdist
      have haT : T ≤ (a : ℝ) := a.2
      have h_int_a : IntegrableOn (fun s ↦ f₁ s (op₂ n₂ f₂ T x s)) (Set.Ioi (a : ℝ)) := by
        simpa using ODE.tailPolyIntegral_integrableOn (k := 0) (m := 0) le_rfl haT
          (g₁_locallyIntegrableOn hn₂ hT hlam₂ hM ha₂_nn hf₁ hf₂ hf₂_ae hconv₂ hx)
          (g₁_moment_integrableOn hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂
            hf₁_ae hf₂_ae hconv₂ hconv_nest hx)
      have h_sub_eq : ODE.tailPolyIntegral 0 (fun s ↦ f₁ s (op₂ n₂ f₂ T x s)) a -
          ODE.tailPolyIntegral 0 (fun s ↦ f₁ s (op₂ n₂ f₂ T x s)) b =
          ∫ s in (a : ℝ)..(b : ℝ), f₁ s (op₂ n₂ f₂ T x s) := by
        rw [ODE.tailPolyIntegral_apply, ODE.tailPolyIntegral_apply]
        simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, one_mul]
        exact intervalIntegral.integral_Ioi_sub_Ioi h_int_a hab
      have hae := ae_abs_g₁_le hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₂ hf₁_ae hf₂_ae hconv₂ hx
      have h_le_int : |∫ s in (a : ℝ)..(b : ℝ), f₁ s (op₂ n₂ f₂ T x s)| ≤
          C * ∫ s in (a : ℝ)..(b : ℝ), nestedWeight 1 n₂ a₁ a₂ lam₁ s := by
        rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
          ← integral_const_mul]
        refine (abs_integral_le_integral_abs).trans
          (setIntegral_mono_ae_restrict
            (IntegrableOn.mono_set h_int_a.norm Set.Ioc_subset_Ioi_self)
            ((hconv_nest.mono_set fun s (hs : s ∈ Set.Ioc (a : ℝ) (b : ℝ)) ↦
              Set.mem_Ioi.mpr (by linarith [show (a : ℝ) < s from hs.1, haT])).const_mul C) ?_)
        refine ((ae_restrict_of_ae_restrict_of_subset
            (fun s (hs : s ∈ Set.Ioc (a : ℝ) (b : ℝ)) ↦
              le_trans haT (le_of_lt hs.1)) hae).and
          (ae_restrict_mem measurableSet_Ioc)).mono fun s ⟨hfs, hs⟩ ↦ ?_
        dsimp only
        calc |f₁ s (op₂ n₂ f₂ T x s)|
            ≤ C * a₁ s * (ODE.tailPolyIntegral (n₂ - 1) a₂ s) ^ lam₁ := hfs
          _ = C * nestedWeight 1 n₂ a₁ a₂ lam₁ s := by
              dsimp only [nestedWeight, C]; simp; ring
      have h_diff_eq : dist (op₁Fun 1 n₂ f₁ f₂ T x a) (op₁Fun 1 n₂ f₁ f₂ T x b) =
          |∫ s in (a : ℝ)..(b : ℝ), f₁ s (op₂ n₂ f₂ T x s)| := by
        rw [Real.dist_eq]
        dsimp only [op₁Fun]
        simp only [Nat.sub_self, pow_one, neg_mul, one_mul]
        rw [show (1 + -ODE.tailPolyIntegral 0 (fun s ↦ f₁ s (op₂ n₂ f₂ T x s)) a) -
              (1 + -ODE.tailPolyIntegral 0 (fun s ↦ f₁ s (op₂ n₂ f₂ T x s)) b) =
            -(ODE.tailPolyIntegral 0 (fun s ↦ f₁ s (op₂ n₂ f₂ T x s)) a -
              ODE.tailPolyIntegral 0 (fun s ↦ f₁ s (op₂ n₂ f₂ T x s)) b) by ring,
          abs_neg, h_sub_eq]
      rw [h_diff_eq]
      by_cases hb_le : (b : ℝ) ≤ T₁ + 1
      · have ha_mem : (a : ℝ) ∈ Set.Icc T (T₁ + 1) := ⟨haT, le_trans hab hb_le⟩
        have hb_mem : (b : ℝ) ∈ Set.Icc T (T₁ + 1) := ⟨b.2, hb_le⟩
        have hw_int_Ta : IntervalIntegrable (nestedWeight 1 n₂ a₁ a₂ lam₁) volume T (a : ℝ) :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le haT).mpr
            (hconv_nest.mono_set fun s hs ↦
              Set.mem_Ioi.mpr (by linarith [show T ≤ s from hs.1]))
        have hw_int_ab' :
            IntervalIntegrable (nestedWeight 1 n₂ a₁ a₂ lam₁) volume (a : ℝ) (b : ℝ) :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
            (hconv_nest.mono_set fun s hs ↦
              Set.mem_Ioi.mpr (by linarith [show (a : ℝ) ≤ s from hs.1, haT]))
        have hF_sub : C * ∫ s in (a : ℝ)..(b : ℝ), nestedWeight 1 n₂ a₁ a₂ lam₁ s =
            F b - F a := by
          dsimp only [F]
          rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le haT, ← intervalIntegral.integral_of_le b.2,
            ← mul_sub, ← intervalIntegral.integral_add_adjacent_intervals hw_int_Ta hw_int_ab']
          ring
        have hF_lt : |F b - F a| < ε / 2 :=
          hδ₁ (b : ℝ) hb_mem (a : ℝ) ha_mem
            (by rw [dist_comm]; exact lt_of_lt_of_le hdist (min_le_right _ _))
        have h_nn : 0 ≤ F b - F a := by
          rw [← hF_sub]
          refine mul_nonneg (le_of_lt hC_pos) ?_
          rw [intervalIntegral.integral_of_le hab]
          exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦
            nestedWeight_nonneg ha₁_nn ha₂_nn (by linarith [show (a : ℝ) < s from hs.1, haT])
        rw [abs_of_nonneg h_nn] at hF_lt
        linarith
      · push Not at hb_le
        have hab' : (a : ℝ) ≤ (b : ℝ) := hab
        have hba_lt : (b : ℝ) - (a : ℝ) < 1 := by
          have h0 : dist a b < 1 := lt_of_lt_of_le hdist (min_le_left _ _)
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab')] at h0
          linarith
        have ha_gt : T₁ < (a : ℝ) := by linarith
        have h_ioi : ∫ s in (a : ℝ)..(b : ℝ), nestedWeight 1 n₂ a₁ a₂ lam₁ s ≤
            ∫ s in Set.Ioi T₁, nestedWeight 1 n₂ a₁ a₂ lam₁ s := by
          rw [intervalIntegral.integral_of_le hab]
          refine setIntegral_mono_set (hconv_nest.mono_set (Set.Ioi_subset_Ioi (by linarith)))
            ?_ (Filter.Eventually.of_forall fun s (hs : s ∈ Set.Ioc (a : ℝ) (b : ℝ)) ↦
              lt_trans ha_gt hs.1)
          filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Set.Ioi T₁))]
            with s hs
          exact nestedWeight_nonneg ha₁_nn ha₂_nn (by linarith [show T₁ < s from hs])
        linarith [mul_le_mul_of_nonneg_left h_ioi (le_of_lt hC_pos)]
    rcases le_total t₁ t₀ with hle | hle
    · rw [dist_comm]
      exact h_step t₁ t₀ hle ht_dist
    · exact h_step t₀ t₁ hle (by rwa [dist_comm])
  · have hn1_ge2 : 2 ≤ n₁ := by omega
    let K : ℝ := ((n₁ - 1).factorial : ℝ)
    have hK_pos : 0 < K := Nat.cast_pos.mpr (Nat.factorial_pos _)
    refine ⟨(2 / K) * ε, by positivity, fun t₁ ht_dist h ↦ ?_⟩
    rcases h with ⟨_, x, hx, rfl⟩
    rw [op₁BCF_apply_of_mem hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae
      hconv₂ hconv_nest hT_small hx t₁,
      op₁BCF_apply_of_mem hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae
      hconv₂ hconv_nest hT_small hx t₀]
    have hloc := g₁_locallyIntegrableOn hn₂ hT hlam₂ hM ha₂_nn hf₁ hf₂ hf₂_ae hconv₂ hx
    have hmom := g₁_moment_integrableOn hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂
      hf₁_ae hf₂_ae hconv₂ hconv_nest hx
    have hderiv : ∀ t ∈ Set.Ici T,
        HasDerivWithinAt (op₁Fun n₁ n₂ f₁ f₂ T x)
          ((-1 : ℝ) ^ n₁ *
            (-ODE.tailPolyIntegral (n₁ - 2) (fun s ↦ f₁ s (op₂ n₂ f₂ T x s)) t))
          (Set.Ici T) t := by
      intro t ht
      have hd0 := ODE.hasDerivWithinAt_tailPolyIntegral (by omega : 1 ≤ n₁ - 1) ht hloc hmom
      have hsub2 : n₁ - 1 - 1 = n₁ - 2 := by omega
      rw [hsub2] at hd0
      exact (hd0.const_mul ((-1 : ℝ) ^ n₁)).const_add 1
    have hbound_deriv : ∀ t ∈ Set.Ici T,
        ‖(-1 : ℝ) ^ n₁ *
          (-ODE.tailPolyIntegral (n₁ - 2) (fun s ↦ f₁ s (op₂ n₂ f₂ T x s)) t)‖ ≤ K / 2 := by
      intro t ht
      have ht' : T ≤ t := ht
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_neg]
      have htail := abs_tailPolyIntegral_g₁_le hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn
        hf₁ hf₂ hf₁_ae hf₂_ae hconv₂ hconv_nest (by omega : n₁ - 2 ≤ n₁ - 1)
        (le_of_lt hK_pos) hx ht fun s hs ↦ by
          have h1 : (s - t) ^ (n₁ - 2) / ((n₁ - 2).factorial : ℝ) ≤ s ^ (n₁ - 1) :=
            (div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (sub_nonneg.mpr (le_of_lt hs)) (by linarith) _)
              (Nat.cast_nonneg _)).trans
              (sub_pow_div_factorial_le_pow hT (by linarith [show t < s from hs])
                (by omega : n₁ - 2 ≤ n₁ - 1))
          have h2 : K * (s ^ (n₁ - 1) / K) = s ^ (n₁ - 1) := by field_simp [ne_of_gt hK_pos]
          dsimp only [K] at h2 ⊢
          linarith
      have hmono := setIntegral_nestedWeight_Ioi_anti ha₁_nn ha₂_nn hconv_nest (by linarith) ht'
      calc |ODE.tailPolyIntegral (n₁ - 2) (fun s ↦ f₁ s (op₂ n₂ f₂ T x s)) t|
          ≤ K * (M ^ (1 + lam₁) * 2 ^ (lam₁ * lam₂)) *
              ∫ s in Set.Ioi t, nestedWeight n₁ n₂ a₁ a₂ lam₁ s := htail
        _ ≤ K * (M ^ (1 + lam₁) * 2 ^ (lam₁ * lam₂) *
              ∫ s in Set.Ioi T, nestedWeight n₁ n₂ a₁ a₂ lam₁ s) := by
            rw [mul_assoc K]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hmono (by positivity)) (le_of_lt hK_pos)
        _ ≤ K * (1 / 2) := mul_le_mul_of_nonneg_left hT_small (le_of_lt hK_pos)
        _ = K / 2 := by ring
    have hlip := (convex_Ici T).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound_deriv
      t₀.2 t₁.2
    have hdist_r : |(t₁ : ℝ) - (t₀ : ℝ)| = dist t₁ t₀ := by
      rw [Subtype.dist_eq, Real.dist_eq]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← Real.dist_eq, dist_comm, hdist_r] at hlip
    have hmul := mul_lt_mul_of_pos_left ht_dist (half_pos hK_pos)
    have hcancel : (K / 2) * ((2 / K) * ε) = ε := by field_simp [ne_of_gt hK_pos]
    linarith

include hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae hconv₂ hconv_nest in
private lemma isCompact_closure_image_op₁BCF
    (hT_small : M ^ (1 + lam₁) * 2 ^ (lam₁ * lam₂) *
      ∫ s in Set.Ioi T, nestedWeight n₁ n₂ a₁ a₂ lam₁ s ≤ 1 / 2) :
    IsCompact (closure
      ((op₁BCF hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae
        hconv₂ hconv_nest hT_small) ''
        {x : BoundedContinuousFunction (Set.Ici T) ℝ | ‖x‖ ≤ 2})) := by
  have hbdd : Bornology.IsBounded
      ((op₁BCF hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae
        hconv₂ hconv_nest hT_small) ''
        {x : BoundedContinuousFunction (Set.Ici T) ℝ | ‖x‖ ≤ 2}) := by
    refine (Metric.isBounded_closedBall
      (x := (0 : BoundedContinuousFunction (Set.Ici T) ℝ)) (r := 2)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact mapsTo_op₁BCF hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae
      hconv₂ hconv_nest hT_small hx
  exact BoundedContinuousFunction.isCompact_closure_of_isBounded_isEquiconvergentAtTop
    (equicontinuous_image_op₁BCF hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂
      hf₁_ae hf₂_ae hconv₂ hconv_nest hT_small)
    hbdd
    (isEquiconvergentAtTop_image_op₁BCF hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂
      hf₁_ae hf₂_ae hconv₂ hconv_nest hT_small)

include hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae hconv₂ hconv_nest in
private lemma tendsto_op₁BCF_eval_of_tendsto
    (hT_small : M ^ (1 + lam₁) * 2 ^ (lam₁ * lam₂) *
      ∫ s in Set.Ioi T, nestedWeight n₁ n₂ a₁ a₂ lam₁ s ≤ 1 / 2)
    {u : ℕ → BoundedContinuousFunction (Set.Ici T) ℝ}
    {x : BoundedContinuousFunction (Set.Ici T) ℝ}
    (hu : ∀ k : ℕ, ‖u k‖ ≤ 2) (hx : ‖x‖ ≤ 2) (hlim : Tendsto u atTop (𝓝 x))
    (t : Set.Ici T) :
    Tendsto (fun k ↦ op₁BCF hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae
      hconv₂ hconv_nest hT_small (u k) t) atTop
      (𝓝 (op₁BCF hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae
        hconv₂ hconv_nest hT_small x t)) := by
  have hop2_lim : ∀ s ≥ T, Tendsto (fun k ↦ op₂ n₂ f₂ T (u k) s) atTop (𝓝 (op₂ n₂ f₂ T x s)) := by
    intro s hs
    let bound₂ : ℝ → ℝ := fun r ↦
      ((r - s) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ)) * (M * 2 ^ lam₂ * a₂ r)
    have hbound₂_int : IntegrableOn bound₂ (Set.Ioi s) :=
      IntegrableOn.congr_fun
        ((ODE.tailPolyIntegral_integrableOn le_rfl hs
          (locallyIntegrableOn_Ici_of_converges hT hconv₂)
          (moment_integrableOn_Ioi_of_converges hT ha₂_nn hconv₂)).const_mul (M * 2 ^ lam₂))
        (fun r _ ↦ by dsimp only [bound₂]; ring) measurableSet_Ioi
    have h_int_lim : Tendsto
        (fun k ↦ ∫ r in Set.Ioi s, ((r - s) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ)) *
          f₂ r (extOf T (u k) r)) atTop
        (𝓝 (∫ r in Set.Ioi s, ((r - s) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ)) *
          f₂ r (extOf T x r))) := by
      refine tendsto_integral_of_dominated_convergence bound₂
        (fun k ↦ (ODE.tailPolyIntegral_integrableOn le_rfl hs
          (g₂_locallyIntegrableOn hT hf₂ (u k))
          (g₂_moment_integrableOn hT hlam₂ hM ha₂_nn hf₂ hf₂_ae hconv₂
            (hu k))).aestronglyMeasurable)
        hbound₂_int
        (fun k ↦ by
          have hsub : Set.Ioi s ⊆ Set.Ici 0 := Set.Ioi_subset_Ici (by linarith)
          filter_upwards [(ae_restrict_of_ae_restrict_of_subset hsub hf₂_ae).and
            (ae_restrict_mem measurableSet_Ioi)] with r ⟨hfr, hr⟩
          have hrs : 0 ≤ r - s := sub_nonneg.mpr (le_of_lt hr)
          have hr0 : 0 ≤ r := by linarith [show s < r from hr]
          dsimp only [bound₂]
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (div_nonneg (pow_nonneg hrs _) (Nat.cast_nonneg _))]
          have h_f : |f₂ r (extOf T (u k) r)| ≤ M * 2 ^ lam₂ * a₂ r := by
            calc |f₂ r (extOf T (u k) r)|
                ≤ M * a₂ r * |extOf T (u k) r| ^ lam₂ := hfr (extOf T (u k) r)
              _ ≤ M * a₂ r * 2 ^ lam₂ :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (abs_nonneg _) (abs_extOf_le (hu k) r) (le_of_lt hlam₂))
                  (mul_nonneg (by linarith) (ha₂_nn r hr0))
              _ = M * 2 ^ lam₂ * a₂ r := by ring
          exact mul_le_mul_of_nonneg_left h_f (div_nonneg (pow_nonneg hrs _) (Nat.cast_nonneg _)))
        (by
          have hsub : Set.Ioi s ⊆ Set.Ici 0 := Set.Ioi_subset_Ici (by linarith)
          filter_upwards [(ae_restrict_of_ae_restrict_of_subset hsub hf₂.2.1).and
            (ae_restrict_mem measurableSet_Ioi)] with r ⟨hcont, hr⟩
          have hrT : T ≤ r := by linarith [show s < r from hr]
          have heval : Tendsto (fun k ↦ extOf T (u k) r) atTop (𝓝 (extOf T x r)) := by
            simp only [extOf, hrT, ↓reduceDIte]
            rw [tendsto_iff_norm_sub_tendsto_zero]
            exact squeeze_zero (fun _ ↦ norm_nonneg _)
              (fun k ↦ BoundedContinuousFunction.norm_coe_le_norm (u k - x) ⟨r, hrT⟩)
              (tendsto_iff_norm_sub_tendsto_zero.mp hlim)
          exact ((hcont.tendsto (extOf T x r)).comp heval).const_mul _)
    simpa [op₂, ODE.tailPolyIntegral_apply] using h_int_lim.const_mul ((-1 : ℝ) ^ n₂)
  let bound₁ : ℝ → ℝ := fun s ↦
    M ^ (1 + lam₁) * 2 ^ (lam₁ * lam₂) * nestedWeight n₁ n₂ a₁ a₂ lam₁ s
  have hbound₁_int : IntegrableOn bound₁ (Set.Ioi (t : ℝ)) :=
    (hconv_nest.mono_set (Set.Ioi_subset_Ioi (by linarith [show T ≤ (t : ℝ) from t.2]))).const_mul _
  have h_int1_lim : Tendsto
      (fun k ↦ ∫ s in Set.Ioi (t : ℝ), ((s - t) ^ (n₁ - 1) / ((n₁ - 1).factorial : ℝ)) *
        f₁ s (op₂ n₂ f₂ T (u k) s)) atTop
      (𝓝 (∫ s in Set.Ioi (t : ℝ), ((s - t) ^ (n₁ - 1) / ((n₁ - 1).factorial : ℝ)) *
        f₁ s (op₂ n₂ f₂ T x s))) := by
    refine tendsto_integral_of_dominated_convergence bound₁
      (fun k ↦ (ODE.tailPolyIntegral_integrableOn le_rfl t.2
        (g₁_locallyIntegrableOn hn₂ hT hlam₂ hM ha₂_nn hf₁ hf₂ hf₂_ae hconv₂ (hu k))
        (g₁_moment_integrableOn hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂
          hf₁_ae hf₂_ae hconv₂ hconv_nest (hu k))).aestronglyMeasurable)
      hbound₁_int
      (fun k ↦ by
        have hae := ae_abs_g₁_le hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₂ hf₁_ae hf₂_ae hconv₂ (hu k)
        filter_upwards [(ae_restrict_of_ae_restrict_of_subset
            (Set.Ioi_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr t.2)) hae).and
          (ae_restrict_mem measurableSet_Ioi)] with s ⟨hfs, hs⟩
        have hts : 0 ≤ s - t := sub_nonneg.mpr (le_of_lt hs)
        have hs0 : 0 ≤ s := by linarith [show T ≤ (t : ℝ) from t.2, show (t : ℝ) < s from hs]
        have h_poly : (s - t) ^ (n₁ - 1) / ((n₁ - 1).factorial : ℝ) ≤
            s ^ (n₁ - 1) / ((n₁ - 1).factorial : ℝ) :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ hts (by linarith [show T ≤ (t : ℝ) from t.2]) _)
            (Nat.cast_nonneg _)
        dsimp only [bound₁]
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (div_nonneg (pow_nonneg hts _) (Nat.cast_nonneg _))]
        calc ((s - t) ^ (n₁ - 1) / ((n₁ - 1).factorial : ℝ)) * |f₁ s (op₂ n₂ f₂ T (u k) s)|
            ≤ (s ^ (n₁ - 1) / ((n₁ - 1).factorial : ℝ)) *
                (M ^ (1 + lam₁) * 2 ^ (lam₁ * lam₂) * a₁ s *
                  (ODE.tailPolyIntegral (n₂ - 1) a₂ s) ^ lam₁) :=
              mul_le_mul h_poly hfs (abs_nonneg _)
                (div_nonneg (pow_nonneg hs0 _) (Nat.cast_nonneg _))
          _ = M ^ (1 + lam₁) * 2 ^ (lam₁ * lam₂) * nestedWeight n₁ n₂ a₁ a₂ lam₁ s := by
              dsimp only [nestedWeight]; ring)
      (by
        have hsub : Set.Ioi (t : ℝ) ⊆ Set.Ici 0 :=
          Set.Ioi_subset_Ici (by linarith [show T ≤ (t : ℝ) from t.2])
        filter_upwards [(ae_restrict_of_ae_restrict_of_subset hsub hf₁.2.1).and
          (ae_restrict_mem measurableSet_Ioi)] with s ⟨hcont, hs⟩
        have hsT : T ≤ s := by linarith [show T ≤ (t : ℝ) from t.2, show (t : ℝ) < s from hs]
        exact ((hcont.tendsto (op₂ n₂ f₂ T x s)).comp (hop2_lim s hsT)).const_mul _)
  have h_op1_lim : Tendsto (fun k ↦ op₁Fun n₁ n₂ f₁ f₂ T (u k) t) atTop
      (𝓝 (op₁Fun n₁ n₂ f₁ f₂ T x t)) := by
    simpa [op₁Fun, ODE.tailPolyIntegral_apply] using
      tendsto_const_nhds.add (h_int1_lim.const_mul ((-1 : ℝ) ^ n₁))
  exact (h_op1_lim.congr' (Filter.Eventually.of_forall fun k ↦
    (op₁BCF_apply_of_mem hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae
      hconv₂ hconv_nest hT_small (hu k) t).symm)).trans
    (by rw [op₁BCF_apply_of_mem hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae
      hconv₂ hconv_nest hT_small hx t])

include hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae hconv₂ hconv_nest in
private lemma continuousOn_op₁BCF
    (hT_small : M ^ (1 + lam₁) * 2 ^ (lam₁ * lam₂) *
      ∫ s in Set.Ioi T, nestedWeight n₁ n₂ a₁ a₂ lam₁ s ≤ 1 / 2) :
    ContinuousOn
      (op₁BCF hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae
        hconv₂ hconv_nest hT_small)
      {x : BoundedContinuousFunction (Set.Ici T) ℝ | ‖x‖ ≤ 2} := by
  let S₁ := op₁BCF hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hf₁_ae hf₂_ae
    hconv₂ hconv_nest hT_small
  let X₁ : Set (BoundedContinuousFunction (Set.Ici T) ℝ) :=
    {x : BoundedContinuousFunction (Set.Ici T) ℝ | ‖x‖ ≤ 2}
  have hKcpt := isCompact_closure_image_op₁BCF hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂
    hf₁_ae hf₂_ae hconv₂ hconv_nest hT_small
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro u x hlim
  rw [tendsto_subtype_rng] at hlim
  change Tendsto (fun k ↦ S₁ (u k)) atTop (𝓝 (S₁ x))
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hsub_exists⟩ := hnot
  let φ : ℕ → ℕ := Nat.rec (hsub_exists 0).choose fun _ prev ↦ (hsub_exists (prev + 1)).choose
  have hφ_step : ∀ m : ℕ, φ m < φ (m + 1) := fun m ↦
    Nat.lt_of_succ_le (hsub_exists (φ m + 1)).choose_spec.1
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ hφ_step
  have hφ_dist : ∀ m : ℕ, ε ≤ dist (S₁ (u (φ m))) (S₁ x) := by
    intro m
    cases m with
    | zero => exact (hsub_exists 0).choose_spec.2
    | succ m => exact (hsub_exists (φ m + 1)).choose_spec.2
  have hmem_cl : ∀ m : ℕ, S₁ (u (φ m)) ∈ closure (S₁ '' X₁) := fun m ↦
    subset_closure (mem_image_of_mem S₁ (u (φ m)).2)
  obtain ⟨y, _, ψ, hψ_strict, hψ_lim⟩ := hKcpt.tendsto_subseq hmem_cl
  have hy_eq : y = S₁ x := by
    ext t
    have h1 : Tendsto (fun m ↦ S₁ (u (φ (ψ m))) t) atTop (𝓝 (y t)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun m ↦ BoundedContinuousFunction.norm_coe_le_norm (S₁ (u (φ (ψ m))) - y) t)
        (tendsto_iff_norm_sub_tendsto_zero.mp hψ_lim)
    have h2 : Tendsto (fun m ↦ S₁ (u (φ (ψ m))) t) atTop (𝓝 ((S₁ x) t)) :=
      (tendsto_op₁BCF_eval_of_tendsto hn₁ hn₂ hT hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂
        hf₁_ae hf₂_ae hconv₂ hconv_nest hT_small (fun k ↦ (u k).2) x.2 hlim t).comp
        (hφ_strict.comp hψ_strict).tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  rw [hy_eq] at hψ_lim
  have hdist_lim : Tendsto (fun m ↦ dist (S₁ (u (φ (ψ m)))) (S₁ x)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hψ_lim
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hdist_lim ε hε
  have hm' := hm m le_rfl
  have h_le := hφ_dist (ψ m)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hm'
  linarith

end FixedPointOperator

/-! ### 4. Main Necessity Theorems (Theorem 3.2) -/

private lemma exists_fixedPoint_solution_k1
    {n₁ n₂ : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {lam₁ lam₂ M : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hM : 1 ≤ M)
    (ha₁_nn : ∀ t ≥ 0, 0 ≤ a₁ t) (ha₂_nn : ∀ t ≥ 0, 0 ≤ a₂ t)
    (hf₁ : IsCaratheodoryOn f₁ 0) (hf₂ : IsCaratheodoryOn f₂ 0)
    (hbounds : SatisfiesSignBounds f₁ f₂ a₁ a₂ lam₁ lam₂ M)
    (hconv₂ : ConvergesMomentIntegral n₂ a₂)
    (hconv_nest : ConvergesNestedMomentIntegral n₁ n₂ a₁ a₂ lam₁) :
    ∃ T ≥ (1 : ℝ), ∃ x₁ x₂ : ℝ → ℝ,
      IsProperSolution n₁ n₂ f₁ f₂ T x₁ x₂ ∧
      (∃ B : ℝ, ∀ t ≥ T, |x₁ t| ≤ B ∧ |x₂ t| ≤ B) ∧
      (∀ t ≥ T, 1 / 2 ≤ x₁ t) ∧
      (∀ t ≥ T, x₂ t = (-1 : ℝ) ^ n₂ *
        ODE.tailPolyIntegral (n₂ - 1) (fun r ↦ f₂ r (x₁ r)) t) ∧
      Tendsto x₁ atTop (𝓝 1) ∧
      Tendsto x₂ atTop (𝓝 0) := by
  obtain ⟨hf₁_ae, hf₂_ae⟩ :=
    ae_abs_le_of_satisfiesSignBounds hlam₁ hlam₂ ha₁_nn ha₂_nn hf₁ hf₂ hbounds
  let C : ℝ := M ^ (1 + lam₁) * 2 ^ (lam₁ * lam₂)
  have hC_pos : 0 < C := by positivity
  have h_lim : Tendsto (fun T : ℝ ↦ C * ∫ s in Set.Ioi T, nestedWeight n₁ n₂ a₁ a₂ lam₁ s)
      atTop (𝓝 0) := by
    simpa using (tendsto_setIntegral_Ioi_zero
      (fun s hs ↦ nestedWeight_nonneg ha₁_nn ha₂_nn hs) hconv_nest).const_mul C
  obtain ⟨T, hT_ge1, hT_lt⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((tendsto_order.mp h_lim).2 (1 / 2) (by norm_num))).exists
  have hT_small : C * ∫ s in Set.Ioi T, nestedWeight n₁ n₂ a₁ a₂ lam₁ s ≤ 1 / 2 := le_of_lt hT_lt
  let X₁ : Set (BoundedContinuousFunction (Set.Ici T) ℝ) :=
    {x : BoundedContinuousFunction (Set.Ici T) ℝ | ‖x‖ ≤ 2}
  have hX₁_closed : IsClosed X₁ := isClosed_le continuous_norm continuous_const
  have hX₁_conv : Convex ℝ X₁ := by
    intro x hx y hy a b ha hb hab
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by simp [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * 2 + b * 2 := by gcongr
      _ = 2 := by linear_combination 2 * hab
  have hX₁_ne : X₁.Nonempty := ⟨0, by simp [X₁]⟩
  let S₁ := op₁BCF hn₁ hn₂ hT_ge1 hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂
    hf₁_ae hf₂_ae hconv₂ hconv_nest hT_small
  obtain ⟨x₁_star, hx₁_mem, hx₁_fix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    hX₁_closed hX₁_conv hX₁_ne
    (continuousOn_op₁BCF hn₁ hn₂ hT_ge1 hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂
      hf₁_ae hf₂_ae hconv₂ hconv_nest hT_small)
    (mapsTo_op₁BCF hn₁ hn₂ hT_ge1 hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂
      hf₁_ae hf₂_ae hconv₂ hconv_nest hT_small)
    (isCompact_closure_image_op₁BCF hn₁ hn₂ hT_ge1 hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂
      hf₁_ae hf₂_ae hconv₂ hconv_nest hT_small)
  let x₁ : ℝ → ℝ := extOf T x₁_star
  let x₂ : ℝ → ℝ := op₂ n₂ f₂ T x₁_star
  have hx₁_eq_op1 : Set.EqOn (op₁Fun n₁ n₂ f₁ f₂ T x₁_star) x₁ (Set.Ici T) := fun t ht ↦ by
    have hfix_t := DFunLike.congr_fun hx₁_fix ⟨t, ht⟩
    rw [op₁BCF_apply_of_mem hn₁ hn₂ hT_ge1 hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂
      hf₁_ae hf₂_ae hconv₂ hconv_nest hT_small hx₁_mem ⟨t, ht⟩] at hfix_t
    have ht' : T ≤ t := ht
    simpa only [x₁, extOf, ht', ↓reduceDIte] using hfix_t
  have hx₁_ge_half : ∀ t ≥ T, 1 / 2 ≤ x₁ t := fun t ht ↦ by
    rw [← hx₁_eq_op1 ht]
    exact (op₁Fun_bounds_of_mem hn₂ hT_ge1 hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂
      hf₁_ae hf₂_ae hconv₂ hconv_nest hT_small hx₁_mem ht).1
  have hsol : IsSolution n₁ n₂ f₁ f₂ T x₁ x₂ := by
    rw [isSolution_iff]
    have hcd1 := (ODE.hasCaratheodoryDerivOn_tailPolyIntegral
      (g₁_locallyIntegrableOn hn₂ hT_ge1 hlam₂ hM ha₂_nn hf₁ hf₂ hf₂_ae hconv₂ hx₁_mem)
      (g₁_moment_integrableOn hn₂ hT_ge1 hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂
        hf₁_ae hf₂_ae hconv₂ hconv_nest hx₁_mem)).1
    have hcd2 := (ODE.hasCaratheodoryDerivOn_tailPolyIntegral
      (g₂_locallyIntegrableOn hT_ge1 hf₂ x₁_star)
      (g₂_moment_integrableOn hT_ge1 hlam₂ hM ha₂_nn hf₂ hf₂_ae hconv₂ hx₁_mem)).1
    rw [Nat.sub_add_cancel hn₁] at hcd1
    rw [Nat.sub_add_cancel hn₂] at hcd2
    exact ⟨hasCaratheodoryDerivOn_congr hx₁_eq_op1 (fun _ _ ↦ rfl)
      (hasCaratheodoryDerivOn_const_add hcd1), hcd2⟩
  have hx₂_lim : Tendsto x₂ atTop (𝓝 0) := by
    have htail2 := ODE.tendsto_tailPolyIntegral_atTop le_rfl
      (g₂_locallyIntegrableOn hT_ge1 hf₂ x₁_star)
      (g₂_moment_integrableOn hT_ge1 hlam₂ hM ha₂_nn hf₂ hf₂_ae hconv₂ hx₁_mem)
    change Tendsto
      (fun t ↦ (-1 : ℝ) ^ n₂ * ODE.tailPolyIntegral (n₂ - 1) (fun r ↦ f₂ r (extOf T x₁_star r)) t)
      atTop (𝓝 0)
    simpa only [mul_zero] using htail2.const_mul ((-1 : ℝ) ^ n₂)
  have hx₁_lim : Tendsto x₁ atTop (𝓝 1) := by
    have htail1 := ODE.tendsto_tailPolyIntegral_atTop le_rfl
      (g₁_locallyIntegrableOn hn₂ hT_ge1 hlam₂ hM ha₂_nn hf₁ hf₂ hf₂_ae hconv₂ hx₁_mem)
      (g₁_moment_integrableOn hn₂ hT_ge1 hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂
        hf₁_ae hf₂_ae hconv₂ hconv_nest hx₁_mem)
    have hop1_lim : Tendsto (op₁Fun n₁ n₂ f₁ f₂ T x₁_star) atTop (𝓝 1) := by
      change Tendsto
        (fun t ↦ 1 + (-1 : ℝ) ^ n₁ *
          ODE.tailPolyIntegral (n₁ - 1) (fun s ↦ f₁ s (op₂ n₂ f₂ T x₁_star s)) t)
        atTop (𝓝 1)
      simpa only [mul_zero, add_zero] using
        tendsto_const_nhds.add (htail1.const_mul ((-1 : ℝ) ^ n₁))
    exact hop1_lim.congr' ((eventually_ge_atTop T).mono fun t ht ↦ hx₁_eq_op1 ht)
  have hbdd : ∃ B : ℝ, ∀ t ≥ T, |x₁ t| ≤ B ∧ |x₂ t| ≤ B := by
    obtain ⟨T₂', hT₂_le⟩ := Metric.tendsto_atTop.mp hx₂_lim 1 zero_lt_one
    obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuousOn_op₂ hn₂ hT_ge1 hlam₂ hM ha₂_nn hf₂ hf₂_ae hconv₂ hx₁_mem).mono
        Set.Icc_subset_Ici_self)
    refine ⟨max 2 (max 1 R₂), fun t ht ↦ ⟨(abs_extOf_le hx₁_mem t).trans (le_max_left _ _), ?_⟩⟩
    by_cases ht2 : t ≤ max T T₂'
    · exact (by simpa [Real.norm_eq_abs] using hR₂ t ⟨ht, ht2⟩ : |x₂ t| ≤ R₂).trans
        ((le_max_right 1 R₂).trans (le_max_right 2 _))
    · push Not at ht2
      have h0 := hT₂_le t (le_trans (le_max_right T T₂') (le_of_lt ht2))
      rw [Real.dist_eq, sub_zero] at h0
      exact (le_of_lt h0).trans ((le_max_left 1 R₂).trans (le_max_right 2 _))
  refine ⟨T, hT_ge1, x₁, x₂, ⟨hsol, fun t ht ↦ ⟨t, le_rfl, ?_⟩⟩, hbdd, hx₁_ge_half,
    fun t _ ↦ rfl, hx₁_lim, hx₂_lim⟩
  have := hx₁_ge_half t ht
  rw [abs_of_nonneg (by linarith)]
  linarith [abs_nonneg (x₂ t)]

/-- Existence of a bounded proper solution on `[T, ∞)` (`T ≥ 1`) with `x₁(t) → 1`, `x₂(t) → 0`,
and `¬ IsOscillatingOn T x₁ x₂` when `ConvergesMomentIntegral n₂ a₂` and
`ConvergesNestedMomentIntegral n₁ n₂ a₁ a₂ lam₁` hold (`k = 1` case of Theorem 3.2). -/
theorem exists_bounded_properSolution_not_isOscillatingOn_k1
    {n₁ n₂ : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {lam₁ lam₂ M : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hM : 1 ≤ M)
    (ha₁_nn : ∀ t ≥ 0, 0 ≤ a₁ t) (ha₂_nn : ∀ t ≥ 0, 0 ≤ a₂ t)
    (hf₁ : IsCaratheodoryOn f₁ 0) (hf₂ : IsCaratheodoryOn f₂ 0)
    (hbounds : SatisfiesSignBounds f₁ f₂ a₁ a₂ lam₁ lam₂ M)
    (hconv₂ : ConvergesMomentIntegral n₂ a₂)
    (hconv_nest : ConvergesNestedMomentIntegral n₁ n₂ a₁ a₂ lam₁) :
    ∃ T ≥ (1 : ℝ), ∃ x₁ x₂ : ℝ → ℝ,
      IsProperSolution n₁ n₂ f₁ f₂ T x₁ x₂ ∧
      (∃ B : ℝ, ∀ t ≥ T, |x₁ t| ≤ B ∧ |x₂ t| ≤ B) ∧
      ¬ IsOscillatingOn T x₁ x₂ ∧
      Tendsto x₁ atTop (𝓝 1) ∧
      Tendsto x₂ atTop (𝓝 0) := by
  obtain ⟨T, hT, x₁, x₂, hprop, hbdd, hx₁_half, _, hx₁_lim, hx₂_lim⟩ :=
    exists_fixedPoint_solution_k1 hn₁ hn₂ hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂
      hbounds hconv₂ hconv_nest
  refine ⟨T, hT, x₁, x₂, hprop, hbdd, fun hosc ↦ ?_, hx₁_lim, hx₂_lim⟩
  obtain ⟨t, ht, hxt⟩ := hosc.1 T le_rfl
  have := hx₁_half t ht
  linarith

/-- Necessity direction of Theorem 3.2 (`k = 1`): when `a₂` is not almost-everywhere zero on any
tail `(T', ∞)`, convergence of the moment integral `J_{n₂-1}[a₂](0)` and nested moment integral
yields a bounded proper **non-oscillating** solution `(x₁, x₂)` on `[T, ∞)` (`T ≥ 1`) with
`x₁(t) → 1` and `x₂(t) → 0`. -/
theorem theorem2_necessity_k1
    {n₁ n₂ : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {lam₁ lam₂ M : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hM : 1 ≤ M)
    (ha₁_nn : ∀ t ≥ 0, 0 ≤ a₁ t) (ha₂_nn : ∀ t ≥ 0, 0 ≤ a₂ t)
    (hf₁ : IsCaratheodoryOn f₁ 0) (hf₂ : IsCaratheodoryOn f₂ 0)
    (hbounds : SatisfiesSignBounds f₁ f₂ a₁ a₂ lam₁ lam₂ M)
    (hconv₂ : ConvergesMomentIntegral n₂ a₂)
    (hconv_nest : ConvergesNestedMomentIntegral n₁ n₂ a₁ a₂ lam₁)
    (ha₂_nontriv : ∀ T' ≥ 0, ¬ (a₂ =ᵐ[volume.restrict (Set.Ioi T')] 0)) :
    ∃ T ≥ (1 : ℝ), ∃ x₁ x₂ : ℝ → ℝ,
      IsProperSolution n₁ n₂ f₁ f₂ T x₁ x₂ ∧
      (∃ B : ℝ, ∀ t ≥ T, |x₁ t| ≤ B ∧ |x₂ t| ≤ B) ∧
      IsNonOscillatingOn T x₁ x₂ ∧
      Tendsto x₁ atTop (𝓝 1) ∧
      Tendsto x₂ atTop (𝓝 0) := by
  obtain ⟨T, hT, x₁, x₂, hprop, hbdd, hx₁_half, hx₂_eq, hx₁_lim, hx₂_lim⟩ :=
    exists_fixedPoint_solution_k1 hn₁ hn₂ hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂
      hbounds hconv₂ hconv_nest
  refine ⟨T, hT, x₁, x₂, hprop, hbdd, ⟨T, le_rfl, fun t ht ↦ ⟨?_, ?_⟩⟩, hx₁_lim, hx₂_lim⟩
  · have := hx₁_half t ht
    linarith
  · have h_int_a₂ : IntegrableOn
        (fun r ↦ ((r - t) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ)) * a₂ r) (Set.Ioi t) :=
      ODE.tailPolyIntegral_integrableOn le_rfl (by linarith)
        (locallyIntegrableOn_Ici_of_converges hT hconv₂)
        (moment_integrableOn_Ioi_of_converges hT ha₂_nn hconv₂)
    have h_nn_a₂ : 0 ≤ᵐ[volume.restrict (Set.Ioi t)]
        fun r ↦ ((r - t) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ)) * a₂ r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg
        (div_nonneg (pow_nonneg (sub_nonneg.mpr (le_of_lt hr)) _) (Nat.cast_nonneg _))
        (ha₂_nn r (by linarith [show T ≤ t from ht, show t < r from hr]))
    have hJ_pos : 0 < ODE.tailPolyIntegral (n₂ - 1) a₂ t := by
      rw [ODE.tailPolyIntegral_apply]
      refine lt_of_le_of_ne (integral_nonneg_of_ae h_nn_a₂) (Ne.symm fun h0 ↦ ?_)
      rw [integral_eq_zero_iff_of_nonneg_ae h_nn_a₂ h_int_a₂] at h0
      refine ha₂_nontriv t (by linarith) ?_
      filter_upwards [h0, ae_restrict_mem measurableSet_Ioi] with r hr0 hr
      have hcoeff_pos : 0 < (r - t) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ) :=
        div_pos (pow_pos (sub_pos.mpr hr) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
      exact (mul_eq_zero.mp hr0).resolve_left (ne_of_gt hcoeff_pos)
    have h_f₂_loc : LocallyIntegrableOn (fun r ↦ f₂ r (x₁ r)) (Set.Ici T) :=
      locallyIntegrableOn_Ici_of_intervalIntegrable fun a b ha hab ↦
        (hf₂.mono_t₀ (by linarith)).intervalIntegrable_comp hprop.1.continuousOn_fst ha hab
    have h_int_f₂ : IntegrableOn
        (fun r ↦ ((r - t) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ)) * (-f₂ r (x₁ r))) (Set.Ioi t) := by
      let B₀ := max (Classical.choose hbdd) 2
      have hB₀_nn : 0 ≤ B₀ := le_trans (by norm_num) (le_max_right _ _)
      refine (h_int_a₂.const_mul (M * B₀ ^ lam₂)).mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul
          (h_f₂_loc.neg.aestronglyMeasurable.mono_measure
            (Measure.restrict_mono (Set.Ioi_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ht))
              le_rfl))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hrT : T ≤ r := by linarith [show T ≤ t from ht, show t < r from hr]
      have hr0 : 0 ≤ r := by linarith
      have hx_pos : 0 < x₁ r := by linarith [hx₁_half r hrT]
      obtain ⟨hlo, hhi⟩ := (hbounds r hr0 (x₁ r)).2
      rw [Real.sign_of_pos hx_pos, mul_one] at hlo hhi
      have hneg_nn : 0 ≤ -f₂ r (x₁ r) :=
        le_trans (mul_nonneg (ha₂_nn r hr0) (Real.rpow_nonneg (abs_nonneg _) _)) hlo
      have hx_le : |x₁ r| ≤ B₀ := ((Classical.choose_spec hbdd) r hrT).1.trans (le_max_left _ _)
      have hcoeff_nn : 0 ≤ (r - t) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ) :=
        div_nonneg (pow_nonneg (sub_nonneg.mpr (le_of_lt hr)) _) (Nat.cast_nonneg _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcoeff_nn, abs_of_nonneg hneg_nn]
      have hneg_le : -f₂ r (x₁ r) ≤ M * B₀ ^ lam₂ * a₂ r := by
        calc -f₂ r (x₁ r) ≤ M * a₂ r * |x₁ r| ^ lam₂ := hhi
          _ ≤ M * a₂ r * B₀ ^ lam₂ := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) hx_le (le_of_lt hlam₂))
              (mul_nonneg (by linarith) (ha₂_nn r hr0))
          _ = M * B₀ ^ lam₂ * a₂ r := by ring
      calc ((r - t) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ)) * (-f₂ r (x₁ r))
          ≤ ((r - t) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ)) * (M * B₀ ^ lam₂ * a₂ r) :=
            mul_le_mul_of_nonneg_left hneg_le hcoeff_nn
        _ = M * B₀ ^ lam₂ * (((r - t) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ)) * a₂ r) := by ring
    have h_tail_neg_pos : 0 < ODE.tailPolyIntegral (n₂ - 1) (fun r ↦ -f₂ r (x₁ r)) t := by
      have h_le_int : (1 / 2 : ℝ) ^ lam₂ * ODE.tailPolyIntegral (n₂ - 1) a₂ t ≤
          ODE.tailPolyIntegral (n₂ - 1) (fun r ↦ -f₂ r (x₁ r)) t := by
        rw [ODE.tailPolyIntegral_apply, ODE.tailPolyIntegral_apply, ← integral_const_mul]
        refine setIntegral_mono_on (h_int_a₂.const_mul ((1 / 2 : ℝ) ^ lam₂)) h_int_f₂
          measurableSet_Ioi fun r hr ↦ ?_
        have hrT : T ≤ r := by linarith [show T ≤ t from ht, show t < r from hr]
        have hr0 : 0 ≤ r := by linarith
        have hx_pos : 0 < x₁ r := by linarith [hx₁_half r hrT]
        have hlo := (hbounds r hr0 (x₁ r)).2.1
        rw [Real.sign_of_pos hx_pos, mul_one] at hlo
        have hrpow : (1 / 2 : ℝ) ^ lam₂ ≤ |x₁ r| ^ lam₂ :=
          Real.rpow_le_rpow (by norm_num)
            (by rw [abs_of_pos hx_pos]; exact hx₁_half r hrT) (le_of_lt hlam₂)
        have hcoeff_nn : 0 ≤ (r - t) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ) :=
          div_nonneg (pow_nonneg (sub_nonneg.mpr (le_of_lt hr)) _) (Nat.cast_nonneg _)
        calc (1 / 2 : ℝ) ^ lam₂ * (((r - t) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ)) * a₂ r)
            = ((r - t) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ)) * (a₂ r * (1 / 2 : ℝ) ^ lam₂) := by
              ring
          _ ≤ ((r - t) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ)) * (a₂ r * |x₁ r| ^ lam₂) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hrpow (ha₂_nn r hr0)) hcoeff_nn
          _ ≤ ((r - t) ^ (n₂ - 1) / ((n₂ - 1).factorial : ℝ)) * (-f₂ r (x₁ r)) :=
              mul_le_mul_of_nonneg_left hlo hcoeff_nn
      exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (by norm_num) lam₂) hJ_pos) h_le_int
    have h_tail_eq_neg : ODE.tailPolyIntegral (n₂ - 1) (fun r ↦ -f₂ r (x₁ r)) t =
        -ODE.tailPolyIntegral (n₂ - 1) (fun r ↦ f₂ r (x₁ r)) t := by
      rw [ODE.tailPolyIntegral_apply, ODE.tailPolyIntegral_apply, ← integral_neg]
      congr 1; ext r; ring
    rw [hx₂_eq t ht]
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) fun hzero ↦ ?_
    rw [hzero, neg_zero] at h_tail_eq_neg
    linarith

private lemma satisfiesSignBounds_swap_alt {f₁ f₂ : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ}
    {lam₁ lam₂ M : ℝ} (h : SatisfiesSignBounds f₁ f₂ a₁ a₂ lam₁ lam₂ M) :
    SatisfiesSignBounds (fun t y ↦ -f₂ t y) (fun t y ↦ f₁ t (-y)) a₂ a₁ lam₂ lam₁ M := by
  intro t ht y
  refine ⟨(h t ht y).2, ?_⟩
  have h1 := (h t ht (-y)).1
  have hsign : Real.sign (-y) = -Real.sign y := by
    rcases lt_trichotomy y 0 with hy | hy | hy <;>
      simp [Real.sign_of_neg, Real.sign_of_pos, hy]
  rw [abs_neg, hsign, show f₁ t (-y) * -Real.sign y = -f₁ t (-y) * Real.sign y by ring] at h1
  exact h1

/-- Combined necessity construction (`k = 1` or `k = 2`): if for some `k ∈ {1, 2}` both the
moment integral `J_{n_{3-k}-1}[a_{3-k}](0)` and the nested moment integral converge, then there
exists `T ≥ 1` and a bounded proper solution `(x₁, x₂)` on `[T, ∞)` that is not oscillating. -/
theorem exists_bounded_properSolution_not_isOscillatingOn
    {n₁ n₂ : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {lam₁ lam₂ M : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hM : 1 ≤ M)
    (ha₁_nn : ∀ t ≥ 0, 0 ≤ a₁ t) (ha₂_nn : ∀ t ≥ 0, 0 ≤ a₂ t)
    (hf₁ : IsCaratheodoryOn f₁ 0) (hf₂ : IsCaratheodoryOn f₂ 0)
    (hbounds : SatisfiesSignBounds f₁ f₂ a₁ a₂ lam₁ lam₂ M)
    (hconv : (ConvergesMomentIntegral n₂ a₂ ∧
        ConvergesNestedMomentIntegral n₁ n₂ a₁ a₂ lam₁) ∨
      (ConvergesMomentIntegral n₁ a₁ ∧
        ConvergesNestedMomentIntegral n₂ n₁ a₂ a₁ lam₂)) :
    ∃ T ≥ (1 : ℝ), ∃ x₁ x₂ : ℝ → ℝ,
      IsProperSolution n₁ n₂ f₁ f₂ T x₁ x₂ ∧
      (∃ B : ℝ, ∀ t ≥ T, |x₁ t| ≤ B ∧ |x₂ t| ≤ B) ∧
      ¬ IsOscillatingOn T x₁ x₂ := by
  rcases hconv with ⟨hconv₂, hconv_nest₁⟩ | ⟨hconv₁, hconv_nest₂⟩
  · obtain ⟨T, hT, x₁, x₂, hprop, hbdd, hnot, _, _⟩ :=
      exists_bounded_properSolution_not_isOscillatingOn_k1 hn₁ hn₂ hlam₁ hlam₂ hM
        ha₁_nn ha₂_nn hf₁ hf₂ hbounds hconv₂ hconv_nest₁
    exact ⟨T, hT, x₁, x₂, hprop, hbdd, hnot⟩
  · obtain ⟨T, hT, y₁, y₂, hprop, hbdd, hnot, _, _⟩ :=
      exists_bounded_properSolution_not_isOscillatingOn_k1 hn₂ hn₁ hlam₂ hlam₁ hM
        ha₂_nn ha₁_nn hf₂.swap_snd hf₁.swap_fst (satisfiesSignBounds_swap_alt hbounds)
        hconv₁ hconv_nest₂
    refine ⟨T, hT, (swapSolution y₁ y₂).1, (swapSolution y₁ y₂).2, ?_, ?_, ?_⟩
    · rw [swapSolution_fst, swapSolution_snd]
      simpa only [neg_neg] using hprop.swap
    · obtain ⟨B, hB⟩ := hbdd
      exact ⟨B, fun t ht ↦ ⟨(hB t ht).2,
        by rw [swapSolution_snd, abs_neg]; exact (hB t ht).1⟩⟩
    · rw [swapSolution_fst, swapSolution_snd, isOscillatingOn_swap_iff]
      exact hnot

/-- **Theorem 3.2 (Necessity)**: under the two-sided sign-power bounds `SatisfiesSignBounds`, if
every bounded proper solution of system (1.4) on `[T, ∞)` (`T ≥ 1`) oscillates, then for both
`k = 1` and `k = 2`, convergence of `J_{n_{3-k}-1}[a_{3-k}](0)` forces divergence of the nested
moment integral. -/
theorem theorem2_necessity
    {n₁ n₂ : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {lam₁ lam₂ M : ℝ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hM : 1 ≤ M)
    (ha₁_nn : ∀ t ≥ 0, 0 ≤ a₁ t) (ha₂_nn : ∀ t ≥ 0, 0 ≤ a₂ t)
    (hf₁ : IsCaratheodoryOn f₁ 0) (hf₂ : IsCaratheodoryOn f₂ 0)
    (hbounds : SatisfiesSignBounds f₁ f₂ a₁ a₂ lam₁ lam₂ M)
    (hall_osc : ∀ T ≥ (1 : ℝ), ∀ x₁ x₂ : ℝ → ℝ,
      IsProperSolution n₁ n₂ f₁ f₂ T x₁ x₂ →
      (∃ B : ℝ, ∀ t ≥ T, |x₁ t| ≤ B ∧ |x₂ t| ≤ B) →
      IsOscillatingOn T x₁ x₂) :
    (ConvergesMomentIntegral n₂ a₂ → DivergesNestedMomentIntegral n₁ n₂ a₁ a₂ lam₁) ∧
      (ConvergesMomentIntegral n₁ a₁ → DivergesNestedMomentIntegral n₂ n₁ a₂ a₁ lam₂) :=
  ⟨fun hconv₂ hconv_nest₁ ↦
    let ⟨T, hT, x₁, x₂, hprop, hbdd, hnot⟩ := exists_bounded_properSolution_not_isOscillatingOn
      hn₁ hn₂ hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hbounds (Or.inl ⟨hconv₂, hconv_nest₁⟩)
    hnot (hall_osc T hT x₁ x₂ hprop hbdd),
   fun hconv₁ hconv_nest₂ ↦
    let ⟨T, hT, x₁, x₂, hprop, hbdd, hnot⟩ := exists_bounded_properSolution_not_isOscillatingOn
      hn₁ hn₂ hlam₁ hlam₂ hM ha₁_nn ha₂_nn hf₁ hf₂ hbounds (Or.inr ⟨hconv₁, hconv_nest₂⟩)
    hnot (hall_osc T hT x₁ x₂ hprop hbdd)⟩

end Papers.arxiv_2303_02914
