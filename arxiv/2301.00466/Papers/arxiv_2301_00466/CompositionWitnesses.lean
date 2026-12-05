module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhiyong Sun, "A gathering of Barbalat's lemmas and their (unsung) cousins", arXiv:2301.00466
   (v1), https://arxiv.org/abs/2301.00466v1. Original paper copyright (c) 2023 Zhiyong Sun,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2301_00466.CompositionVariants

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Composition Barbalat Witnesses and Hypothesis-Sharpness Counterexamples

This module provides non-degenerate intended-domain witnesses and hypothesis-sharpness
counterexamples for Section 5 of Zhiyong Sun, *A gathering of Barbalat's lemmas and their (unsung)
cousins* (`arXiv:2301.00466v1`):

1. **Lemma 8 non-strictly-increasing witness** (`lemma8_non_strictly_increasing_witness`):
   `α s = min (s ^ 2) 1` and `f t = (1 + t)⁻¹`, showing that `α` is a half-line comparison
   function without being strictly increasing (`α 1 = 1 = α 2`), and that `f ∉ L^1([0, ∞))`
   satisfies `α ∘ f ∈ L^1([0, ∞))` and `f t → 0`.
2. **Lemma 9 2D rotating spiral witness** (`lemma9_rotating_spiral_witness_fin2`):
   `M z = ‖z‖ ^ 4 / (1 + ‖z‖ ^ 6)` and `f t = ((1 + t) ^ (-1/2) cos t, (1 + t) ^ (-1/2) sin t)`
   on `EuclideanSpace ℝ (Fin 2)`, where `M` is radially non-monotone (`r ^ 4 / (1 + r ^ 6) → 0`),
   `f ∈ L^∞ \ (L^1 ∪ L^2)`, `M ∘ f ∈ L^1`, and `f t → 0`.
3. **Sharpness of `f ∈ L^∞_n` for Lemma 9**
   (`not_tendsto_zero_of_posDef_comp_integrableOn_without_bounded_fin2`):
   `M z = ‖z‖ ^ 2 / (1 + ‖z‖ ^ 6)` and unbounded `f t = (t, 0)` satisfy `M ∘ f ∈ L^1` without
   `f t → 0`.
4. **Sharpness of `MonotoneOn α` for Lemma 8**
   (`not_tendsto_zero_of_not_monotoneOn_comp_integrableOn_real`):
   `α s = s ^ 2 / (1 + s ^ 6)` and `f t = t` satisfy `α ∘ f ∈ L^1` without `f t → 0`.

## Main declarations

* `Papers.arxiv_2301_00466.lemma8_non_strictly_increasing_witness`
* `Papers.arxiv_2301_00466.lemma9_rotating_spiral_witness_fin2`
* `Papers.arxiv_2301_00466.not_tendsto_zero_of_posDef_comp_integrableOn_without_bounded_fin2`
* `Papers.arxiv_2301_00466.not_tendsto_zero_of_not_monotoneOn_comp_integrableOn_real`

## Source correspondence

* `arXiv:2301.00466v1`, Section 5, Lemma 8 (, lines 203–205) and Lemma 9
  (lines 208–210).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_00466

open Filter MeasureTheory Set Topology

section WitnessesAndSharpness

private lemma uniformContinuousOn_Ici_of_continuousOn_of_tendsto {g : ℝ → ℝ} {L : ℝ}
    (hg_cont : ContinuousOn g (Set.Ici 0)) (hg_lim : Tendsto g atTop (𝓝 L)) :
    UniformContinuousOn g (Set.Ici 0) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hg_lim (ε / 2) (half_pos hε)
  let A : ℝ := max T 0
  have hcomp_uc : UniformContinuousOn g (Set.Icc 0 (A + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hg_cont.mono Icc_subset_Ici_self)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hcomp_uc ε hε
  refine ⟨min δ₁ 1, lt_min hδ₁_pos zero_lt_one, fun x hx y hy hxy ↦ ?_⟩
  by_cases hxA : A ≤ x ∧ A ≤ y
  · have hx_lt : dist (g x) L < ε / 2 := hT x ((le_max_left T 0).trans hxA.1)
    have hy_lt : dist (g y) L < ε / 2 := hT y ((le_max_left T 0).trans hxA.2)
    calc dist (g x) (g y) ≤ dist (g x) L + dist L (g y) := dist_triangle _ _ _
      _ = dist (g x) L + dist (g y) L := by rw [dist_comm L (g y)]
      _ < ε / 2 + ε / 2 := add_lt_add hx_lt hy_lt
      _ = ε := add_halves ε
  · have hxy_lt1 : |x - y| < 1 := by
      simpa [Real.dist_eq] using hxy.trans_le (min_le_right _ _)
    have hx_mem : x ∈ Set.Icc 0 (A + 1) := by
      refine ⟨hx, ?_⟩
      rcases le_or_gt x A with hle | hgt
      · linarith
      · have hyA : y < A := not_le.mp fun hy_ge ↦ hxA ⟨hgt.le, hy_ge⟩
        linarith [(abs_lt.mp hxy_lt1).2]
    have hy_mem : y ∈ Set.Icc 0 (A + 1) := by
      refine ⟨hy, ?_⟩
      rcases le_or_gt y A with hle | hgt
      · linarith
      · have hxA' : x < A := not_le.mp fun hx_ge ↦ hxA ⟨hx_ge, hgt.le⟩
        linarith [(abs_lt.mp hxy_lt1).1]
    exact hδ₁ x hx_mem y hy_mem (hxy.trans_le (min_le_left _ _))

private lemma uniformContinuousOn_mul_of_bdd {u v : ℝ → ℝ} {Cu Cv : ℝ}
    (hCu : 0 ≤ Cu) (hCv : 0 ≤ Cv)
    (hu_bdd : ∀ t ∈ Set.Ici (0 : ℝ), |u t| ≤ Cu)
    (hv_bdd : ∀ t ∈ Set.Ici (0 : ℝ), |v t| ≤ Cv)
    (hu_uc : UniformContinuousOn u (Set.Ici 0)) (hv_uc : UniformContinuousOn v (Set.Ici 0)) :
    UniformContinuousOn (fun t ↦ u t * v t) (Set.Ici 0) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.uniformContinuousOn_iff.mp hu_uc (ε / (2 * (Cv + 1))) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.uniformContinuousOn_iff.mp hv_uc (ε / (2 * (Cu + 1))) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hx y hy hxy ↦ ?_⟩
  have hdu : |u x - u y| < ε / (2 * (Cv + 1)) := by
    simpa [Real.dist_eq] using hδ₁ x hx y hy (hxy.trans_le (min_le_left _ _))
  have hdv : |v x - v y| < ε / (2 * (Cu + 1)) := by
    simpa [Real.dist_eq] using hδ₂ x hx y hy (hxy.trans_le (min_le_right _ _))
  rw [Real.dist_eq, show u x * v x - u y * v y = (u x - u y) * v x + u y * (v x - v y) by ring]
  have h1 : |(u x - u y) * v x| < ε / 2 := by
    rw [abs_mul]
    calc |u x - u y| * |v x| ≤ |u x - u y| * (Cv + 1) := by gcongr; linarith [hv_bdd x hx]
      _ < (ε / (2 * (Cv + 1))) * (Cv + 1) := mul_lt_mul_of_pos_right hdu (by positivity)
      _ = ε / 2 := by field_simp
  have h2 : |u y * (v x - v y)| < ε / 2 := by
    rw [abs_mul]
    calc |u y| * |v x - v y| ≤ (Cu + 1) * |v x - v y| := by gcongr; linarith [hu_bdd y hy]
      _ < (Cu + 1) * (ε / (2 * (Cu + 1))) := mul_lt_mul_of_pos_left hdv (by positivity)
      _ = ε / 2 := by field_simp
  exact (abs_add_le _ _).trans_lt (by linarith)

private lemma integrableOn_one_add_rpow_neg_two_Ici :
    IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-2 : ℝ)) (Set.Ici 0) volume := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simpa only [add_comm] using integrableOn_add_rpow_Ioi_of_lt (a := (-2 : ℝ)) (c := (0 : ℝ))
    (m := (1 : ℝ)) (by norm_num) (by norm_num)

private lemma not_integrableOn_one_add_inv_Ici :
    ¬ IntegrableOn (fun t : ℝ ↦ (1 + t)⁻¹) (Set.Ici 0) volume := by
  intro hint_inv
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ (1 + t)⁻¹) (Set.Ioi (1 : ℝ)) volume :=
    hint_inv.mono_set fun t (ht : 1 < t) ↦ zero_le_one.trans ht.le
  have hint_half : IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) * t⁻¹) (Set.Ioi (1 : ℝ)) volume := by
    have hsub_compl : Set.Ioi (1 : ℝ) ⊆ ({0} : Set ℝ)ᶜ :=
      fun t (ht : 1 < t) ↦ mem_compl_singleton_iff.mpr (zero_lt_one.trans ht).ne'
    refine Integrable.mono' hint_Ioi
      ((continuousOn_const.mul (continuousOn_inv₀.mono hsub_compl)).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := ht
    rw [Real.norm_of_nonneg (by positivity)]
    calc (1 / 2 : ℝ) * t⁻¹ = (2 * t)⁻¹ := by rw [mul_inv, one_div]
      _ ≤ (1 + t)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have hint_t_inv : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioi (1 : ℝ)) volume :=
    (show IntegrableOn _ (Set.Ioi (1 : ℝ)) volume from hint_half.const_mul (2 : ℝ)).congr_fun
      (fun t _ ↦ by dsimp only; ring) measurableSet_Ioi
  exact not_integrableOn_Ioi_inv hint_t_inv

private lemma integrableOn_sq_div_one_add_pow_six_Ici :
    IntegrableOn (fun t : ℝ ↦ t ^ 2 / (1 + t ^ 6)) (Set.Ici 0) volume := by
  have hcont : Continuous fun t : ℝ ↦ t ^ 2 / (1 + t ^ 6) :=
    (continuous_pow 2).div (continuous_const.add (continuous_pow 6)) fun t ↦ by positivity
  refine Integrable.mono' (integrableOn_one_add_rpow_neg_two_Ici.const_mul 4)
    (hcont.continuousOn.aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have ht0 : 0 ≤ t := ht
  rw [Real.norm_of_nonneg (by positivity)]
  have hpoly : t ^ 2 * (1 + t) ^ 2 ≤ 4 * (1 + t ^ 6) := by
    rcases le_or_gt t 1 with hle | hgt
    · nlinarith [show t ^ 2 ≤ 1 by nlinarith, show (1 + t) ^ 2 ≤ 4 by nlinarith,
        show (0 : ℝ) ≤ t ^ 6 by positivity]
    · have h1t : (1 + t) ^ 2 ≤ 4 * t ^ 2 := by nlinarith
      have ht46 : t ^ 4 ≤ t ^ 6 := by
        calc t ^ 4 = t ^ 4 * 1 := (mul_one _).symm
          _ ≤ t ^ 4 * t ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
          _ = t ^ 6 := by ring
      calc t ^ 2 * (1 + t) ^ 2 ≤ t ^ 2 * (4 * t ^ 2) :=
            mul_le_mul_of_nonneg_left h1t (sq_nonneg t)
        _ = 4 * t ^ 4 := by ring
        _ ≤ 4 * (1 + t ^ 6) := by linarith
  have hrpow : (1 + t) ^ (-2 : ℝ) = ((1 + t) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
      Real.rpow_natCast]
  rw [hrpow, ← div_eq_mul_inv]
  rwa [div_le_div_iff₀ (by positivity) (by positivity)]

private lemma norm_sq_equiv_symm_fin2 (a b : ℝ) :
    ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

private lemma uniformContinuousOn_equiv_symm_fin2 {u v : ℝ → ℝ}
    (hu : UniformContinuousOn u (Set.Ici 0)) (hv : UniformContinuousOn v (Set.Ici 0)) :
    UniformContinuousOn
      (fun t ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u t, v t]) (Set.Ici 0) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hu (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp hv (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hx y hy hxy ↦ ?_⟩
  have hdu : |u x - u y| < ε / 2 := by
    simpa [Real.dist_eq] using hδ₁ x hx y hy (hxy.trans_le (min_le_left _ _))
  have hdv : |v x - v y| < ε / 2 := by
    simpa [Real.dist_eq] using hδ₂ x hx y hy (hxy.trans_le (min_le_right _ _))
  rw [dist_eq_norm]
  have hsub : (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u x, v x] -
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u y, v y] =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u x - u y, v x - v y] := by
    rw [← map_sub]; congr 1; ext i; fin_cases i <;> rfl
  rw [hsub]
  have hsq : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm ![u x - u y, v x - v y]‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_equiv_symm_fin2]
    have h1 : (u x - u y) ^ 2 < (ε / 2) ^ 2 :=
      sq_lt_sq.mpr (by simpa [abs_of_pos (half_pos hε)] using hdu)
    have h2 : (v x - v y) ^ 2 < (ε / 2) ^ 2 :=
      sq_lt_sq.mpr (by simpa [abs_of_pos (half_pos hε)] using hdv)
    linarith [sq_nonneg ε]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq

/-- **Non-strictly-increasing comparison-function witness for Lemma 8**: `α s = min (s ^ 2) 1` is
a half-line comparison function (`IsHalfLineComparison α`) that fails strict monotonicity
(`α 1 = 1 = α 2`), while `f t = (1 + t)⁻¹` is nonnegative and uniformly continuous on `[0, ∞)`,
not integrable on `[0, ∞)`, satisfies `α ∘ f ∈ L^1([0, ∞))`, and converges to `0` as `t → +∞`
by `tendsto_zero_of_isHalfLineComparison_comp_integrableOn_real`. -/
theorem lemma8_non_strictly_increasing_witness :
    let α : ℝ → ℝ := fun s ↦ min (s ^ 2) 1
    let f : ℝ → ℝ := fun t ↦ (1 + t)⁻¹
    IsHalfLineComparison α ∧
      ¬ StrictMonoOn α (Set.Ici 0) ∧
      (∀ t ≥ 0, 0 ≤ f t) ∧
      UniformContinuousOn f (Set.Ici 0) ∧
      ¬ IntegrableOn f (Set.Ici 0) volume ∧
      IntegrableOn (fun t ↦ α (f t)) (Set.Ici 0) volume ∧
      Tendsto f atTop (𝓝 0) := by
  intro α f
  have hα : IsHalfLineComparison α := isHalfLineComparison_iff.mpr
    ⟨((continuous_pow 2).min continuous_const).continuousOn,
      fun s _ ↦ le_min (sq_nonneg s) zero_le_one,
      fun s _ ↦ ⟨fun h ↦ by rcases min_cases (s ^ 2) 1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp_all [α],
        fun hs ↦ by simp [α, hs]⟩,
      fun _ (hx : 0 ≤ _) _ _ hxy ↦ min_le_min_right 1 (pow_le_pow_left₀ hx hxy 2)⟩
  have hα_not_strict : ¬ StrictMonoOn α (Set.Ici 0) := by
    intro hsm
    have hlt : α 1 < α 2 :=
      hsm (by norm_num : (1 : ℝ) ∈ Set.Ici 0) (by norm_num : (2 : ℝ) ∈ Set.Ici 0) (by norm_num)
    norm_num [α] at hlt
  have hf_nonneg : ∀ t ≥ 0, 0 ≤ f t := fun t ht ↦ inv_nonneg.mpr (by linarith)
  have hf_uc : UniformContinuousOn f (Set.Ici 0) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    refine ⟨ε, hε, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy ↦ ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    have h1x : 0 < 1 + x := by linarith
    have h1y : 0 < 1 + y := by linarith
    have hdiff : f x - f y = (y - x) / ((1 + x) * (1 + y)) := by
      dsimp only [f]
      field_simp
      ring
    rw [hdiff, abs_div, abs_of_pos (mul_pos h1x h1y), abs_sub_comm]
    exact (div_le_self (abs_nonneg _) (by nlinarith)).trans_lt hxy
  have hαf_int : IntegrableOn (fun t ↦ α (f t)) (Set.Ici 0) volume := by
    have hαf_cont : ContinuousOn (fun t ↦ α (f t)) (Set.Ici 0) :=
      hα.continuousOn.comp hf_uc.continuousOn fun t ht ↦ hf_nonneg t ht
    refine Integrable.mono' integrableOn_one_add_rpow_neg_two_Ici
      (hαf_cont.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : 0 ≤ t)
    rw [Real.norm_of_nonneg (hα.nonneg (hf_nonneg t ht))]
    calc α (f t) ≤ f t ^ 2 := min_le_left _ _
      _ = (1 + t) ^ (-2 : ℝ) := by
        dsimp only [f]
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
          Real.rpow_natCast, inv_pow]
  have hf_lim : Tendsto f atTop (𝓝 0) :=
    tendsto_zero_of_isHalfLineComparison_comp_integrableOn_real
      hα hf_nonneg hf_uc hαf_int
  exact ⟨hα, hα_not_strict, hf_nonneg, hf_uc, not_integrableOn_one_add_inv_Ici, hαf_int, hf_lim⟩

/-- **Non-degenerate 2D rotating spiral witness**: on `EuclideanSpace ℝ (Fin 2)`, let
`M z = ‖z‖ ^ 4 / (1 + ‖z‖ ^ 6)` and `f t = ((1 + t) ^ (-1/2) cos t, (1 + t) ^ (-1/2) sin t)`.
Then `M` is continuous and globally positive definite yet `r ^ 4 / (1 + r ^ 6) → 0` as `r → +∞`
(so `M` is not radially nondecreasing), `f` is uniformly continuous and bounded in the unit ball
on `[0, ∞)` yet belongs to neither `L^1([0, ∞))` nor `L^2([0, ∞))`, and `M ∘ f` is integrable on
`[0, ∞)`, yielding `f t → 0` as `t → +∞` by the positive-definite composition Barbalat theorem. -/
theorem lemma9_rotating_spiral_witness_fin2 :
    let M : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ 4 / (1 + ‖z‖ ^ 6)
    let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![((1 + t) ^ (-(1 / 2 : ℝ))) * Real.cos t, ((1 + t) ^ (-(1 / 2 : ℝ))) * Real.sin t]
    Continuous M ∧ IsPositiveDefinite M ∧
      Tendsto (fun r : ℝ ↦ r ^ 4 / (1 + r ^ 6)) atTop (𝓝 0) ∧
      UniformContinuousOn f (Set.Ici 0) ∧ IsBoundedOnHalfLine f ∧ (∀ t ≥ 0, ‖f t‖ ≤ 1) ∧
      ¬ IntegrableOn f (Set.Ici 0) volume ∧ ¬ MemLp f 2 (volume.restrict (Set.Ici 0)) ∧
      IntegrableOn (fun t ↦ M (f t)) (Set.Ici 0) volume ∧ Tendsto f atTop (𝓝 0) := by
  intro M f
  have hM_cont : Continuous M :=
    (continuous_norm.pow 4).div (continuous_const.add (continuous_norm.pow 6)) fun _ ↦ by
      positivity
  have hM_pd : IsPositiveDefinite M :=
    isPositiveDefinite_iff.mpr
      ⟨by simp [M], fun z hne ↦ div_pos (pow_pos (norm_pos_iff.mpr hne) 4) (by positivity)⟩
  have hrad_zero : Tendsto (fun r : ℝ ↦ r ^ 4 / (1 + r ^ 6)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max (ε⁻¹ + 1) 1, fun r hr ↦ ?_⟩
    have hr1 : 1 ≤ r := (le_max_right _ _).trans hr
    have hr_gt_inv : ε⁻¹ < r := by linarith [le_max_left (ε⁻¹ + 1) 1]
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hr56 : r ^ 5 ≤ r ^ 6 := by
      calc r ^ 5 = r ^ 5 * 1 := (mul_one _).symm
        _ ≤ r ^ 5 * r := mul_le_mul_of_nonneg_left hr1 (by positivity)
        _ = r ^ 6 := by ring
    have hle_inv : r ^ 4 / (1 + r ^ 6) ≤ r⁻¹ := by
      rw [← one_div, div_le_div_iff₀ (by positivity) hr_pos]; linarith
    exact hle_inv.trans_lt ((inv_lt_comm₀ hr_pos hε).mpr hr_gt_inv)
  have hnorm_sq : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ^ 2 = (1 + t)⁻¹ := fun t ht ↦ by
    have h1t_pos : 0 < 1 + t := by linarith
    rw [norm_sq_equiv_symm_fin2]
    have htrig : (((1 + t) ^ (-(1 / 2 : ℝ))) * Real.cos t) ^ 2 +
        (((1 + t) ^ (-(1 / 2 : ℝ))) * Real.sin t) ^ 2 =
        ((1 + t) ^ (-(1 / 2 : ℝ))) ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
    rw [htrig, Real.cos_sq_add_sin_sq, mul_one, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul h1t_pos.le]
    norm_num [Real.rpow_neg_one]
  have hf_le_one : ∀ t ≥ 0, ‖f t‖ ≤ 1 := fun t ht ↦ by
    have hsq : ‖f t‖ ^ 2 ≤ 1 ^ 2 := by
      rw [hnorm_sq t ht, one_pow]; exact inv_le_one_of_one_le₀ (by linarith)
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hf_bdd : IsBoundedOnHalfLine f := isBoundedOnHalfLine_iff.mpr ⟨1, hf_le_one⟩
  have hf_uc : UniformContinuousOn f (Set.Ici 0) := by
    let env : ℝ → ℝ := fun t ↦ (1 + t) ^ (-(1 / 2 : ℝ))
    have henv_cont : ContinuousOn env (Set.Ici 0) :=
      (continuousOn_const.add continuousOn_id).rpow_const fun t (ht : 0 ≤ t) ↦
        Or.inl (show (1 : ℝ) + t ≠ 0 by linarith)
    have henv_lim : Tendsto env atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨ε ^ (-2 : ℝ) + 1, fun t ht ↦ ?_⟩
      have hpos_eps : 0 < ε ^ (-2 : ℝ) := Real.rpow_pos_of_pos hε (-2)
      have ht_pos : 0 < 1 + t := by linarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
      calc env t < (ε ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_lt_rpow_of_neg hpos_eps (by linarith) (by norm_num)
        _ = ε ^ ((-2 : ℝ) * (-(1 / 2 : ℝ))) := (Real.rpow_mul hε.le _ _).symm
        _ = ε := by norm_num [Real.rpow_one]
    have henv_uc : UniformContinuousOn env (Set.Ici 0) :=
      uniformContinuousOn_Ici_of_continuousOn_of_tendsto henv_cont henv_lim
    have henv_bdd : ∀ t ∈ Set.Ici (0 : ℝ), |env t| ≤ 1 := fun t ht ↦ by
      have h1t : 1 ≤ 1 + t := by linarith [mem_Ici.mp ht]
      rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos h1t (by norm_num)
    exact uniformContinuousOn_equiv_symm_fin2
      (uniformContinuousOn_mul_of_bdd zero_le_one zero_le_one henv_bdd
        (fun t _ ↦ Real.abs_cos_le_one t) henv_uc
        Real.lipschitzWith_cos.uniformContinuous.uniformContinuousOn)
      (uniformContinuousOn_mul_of_bdd zero_le_one zero_le_one henv_bdd
        (fun t _ ↦ Real.abs_sin_le_one t) henv_uc
        Real.lipschitzWith_sin.uniformContinuous.uniformContinuousOn)
  have hnot_l2 : ¬ MemLp f 2 (volume.restrict (Set.Ici 0)) := by
    intro hf2
    have hf2' : MemLp f (ENNReal.ofReal 2) (volume.restrict (Set.Ici 0)) := by norm_num [hf2]
    have hint2 : IntegrableOn (fun t ↦ ‖f t‖ ^ (2 : ℝ)) (Set.Ici 0) volume :=
      (memLp_Ici_iff_integrableOn_rpow_of_continuousOn two_pos hf_uc.continuousOn).mp hf2'
    have hint_inv : IntegrableOn (fun t : ℝ ↦ (1 + t)⁻¹) (Set.Ici 0) volume :=
      hint2.congr_fun
        (fun t ht ↦ by
          dsimp only
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hnorm_sq t ht])
        measurableSet_Ici
    exact not_integrableOn_one_add_inv_Ici hint_inv
  have hnot_l1 : ¬ IntegrableOn f (Set.Ici 0) volume := fun hf1 ↦
    hnot_l2 (memLp_of_ge_of_memLp_of_memLp_top one_ne_zero (by norm_num)
      (memLp_one_iff_integrable.mpr hf1)
      ((isBoundedOnHalfLine_iff_memLp_top_of_continuousOn hf_uc.continuousOn).mp hf_bdd))
  have hMf_int : IntegrableOn (fun t ↦ M (f t)) (Set.Ici 0) volume := by
    refine Integrable.mono' integrableOn_one_add_rpow_neg_two_Ici
      ((hM_cont.continuousOn.comp hf_uc.continuousOn (mapsTo_univ _ _)).aestronglyMeasurable
        measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have ht0 : 0 ≤ t := ht
    rw [Real.norm_of_nonneg (hM_pd.nonneg (f t))]
    have hle4 : M (f t) ≤ ‖f t‖ ^ 4 :=
      div_le_self (by positivity) (by linarith [pow_nonneg (norm_nonneg (f t)) 6])
    have hpow4 : ‖f t‖ ^ 4 = (1 + t) ^ (-2 : ℝ) := by
      calc ‖f t‖ ^ 4 = (‖f t‖ ^ 2) ^ 2 := by ring
        _ = ((1 + t) ^ 2)⁻¹ := by rw [hnorm_sq t ht0, inv_pow]
        _ = (1 + t) ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
            Real.rpow_natCast]
    exact hpow4 ▸ hle4
  have hf_lim : Tendsto f atTop (𝓝 0) :=
    tendsto_zero_of_isPositiveDefinite_of_isBoundedOnHalfLine_euclidean
      hM_cont hM_pd hf_uc hf_bdd hMf_int
  exact ⟨hM_cont, hM_pd, hrad_zero, hf_uc, hf_bdd, hf_le_one, hnot_l1, hnot_l2, hMf_int, hf_lim⟩

/-- **Sharpness of half-line boundedness (`f ∈ L^∞_n`) for positive-definite compositions**: on
`EuclideanSpace ℝ (Fin 2)`, `M z = ‖z‖ ^ 2 / (1 + ‖z‖ ^ 6)` is continuous and globally positive
definite and `f t = (t, 0)` is uniformly continuous on `[0, ∞)` with `t ↦ M (f t)` integrable on
`[0, ∞)`, yet `f` is unbounded on `[0, ∞)` and does not tend to `0` as `t → +∞`. -/
theorem not_tendsto_zero_of_posDef_comp_integrableOn_without_bounded_fin2 :
    let M : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ 2 / (1 + ‖z‖ ^ 6)
    let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![t, 0]
    Continuous M ∧ IsPositiveDefinite M ∧ UniformContinuousOn f (Set.Ici 0) ∧
      IntegrableOn (fun t ↦ M (f t)) (Set.Ici 0) volume ∧ ¬ IsBoundedOnHalfLine f ∧
      ¬ Tendsto f atTop (𝓝 0) := by
  intro M f
  have hM_cont : Continuous M :=
    (continuous_norm.pow 2).div (continuous_const.add (continuous_norm.pow 6)) fun _ ↦ by
      positivity
  have hM_pd : IsPositiveDefinite M :=
    isPositiveDefinite_iff.mpr
      ⟨by simp [M], fun z hne ↦ div_pos (sq_pos_of_pos (norm_pos_iff.mpr hne)) (by positivity)⟩
  have hnorm_sq : ∀ t : ℝ, ‖f t‖ ^ 2 = t ^ 2 := fun t ↦ by
    dsimp only [f]; rw [norm_sq_equiv_symm_fin2, zero_pow (by decide), add_zero]
  have hf_uc : UniformContinuousOn f (Set.Ici 0) :=
    uniformContinuousOn_equiv_symm_fin2 uniformContinuous_id.uniformContinuousOn
      uniformContinuous_const.uniformContinuousOn
  have hMf_int : IntegrableOn (fun t ↦ M (f t)) (Set.Ici 0) volume := by
    refine integrableOn_sq_div_one_add_pow_six_Ici.congr_fun (fun t _ ↦ ?_) measurableSet_Ici
    have h6 : ‖f t‖ ^ 6 = t ^ 6 := by
      calc ‖f t‖ ^ 6 = (‖f t‖ ^ 2) ^ 3 := by ring
        _ = t ^ 6 := by rw [hnorm_sq t]; ring
    simp only [M, hnorm_sq t, h6]
  have hf_unbdd : ¬ IsBoundedOnHalfLine f := by
    intro hbdd
    obtain ⟨C, hC⟩ := isBoundedOnHalfLine_iff.mp hbdd
    let t₀ : ℝ := max C 0 + 1
    have ht₀_pos : 0 < t₀ := by positivity
    have hle : ‖f t₀‖ ≤ C := hC t₀ ht₀_pos.le
    have hnorm_t₀ : ‖f t₀‖ = t₀ := (sq_eq_sq₀ (norm_nonneg _) ht₀_pos.le).mp (hnorm_sq t₀)
    linarith [le_max_left C 0]
  have hf_not_lim : ¬ Tendsto f atTop (𝓝 0) := fun hlim ↦
    hf_unbdd (isBoundedOnHalfLine_def f ▸
      (bddAbove_and_memLp_top_Ici_of_continuousOn_of_tendsto hf_uc.continuousOn hlim).1)
  exact ⟨hM_cont, hM_pd, hf_uc, hMf_int, hf_unbdd, hf_not_lim⟩

/-- **Sharpness of monotonicity (`MonotoneOn α`) for comparison-function compositions**: the
function `α s = s ^ 2 / (1 + s ^ 6)` is continuous, nonnegative, and zero only at `0` on `[0, ∞)`
(failing only `MonotoneOn α (Set.Ici 0)`), and `f t = t` is nonnegative and uniformly continuous
on `[0, ∞)` with `t ↦ α (f t)` integrable on `[0, ∞)`, yet `f t` does not tend to `0` as
`t → +∞`. -/
theorem not_tendsto_zero_of_not_monotoneOn_comp_integrableOn_real :
    let α : ℝ → ℝ := fun s ↦ s ^ 2 / (1 + s ^ 6)
    let f : ℝ → ℝ := fun t ↦ t
    ContinuousOn α (Set.Ici 0) ∧ (∀ s ≥ 0, 0 ≤ α s) ∧ (∀ s ≥ 0, α s = 0 ↔ s = 0) ∧
      ¬ MonotoneOn α (Set.Ici 0) ∧ (∀ t ≥ 0, 0 ≤ f t) ∧ UniformContinuousOn f (Set.Ici 0) ∧
      IntegrableOn (fun t ↦ α (f t)) (Set.Ici 0) volume ∧ ¬ Tendsto f atTop (𝓝 0) := by
  intro α f
  have hα_cont : ContinuousOn α (Set.Ici 0) :=
    ((continuous_pow 2).div (continuous_const.add (continuous_pow 6)) fun s ↦
      show (1 : ℝ) + s ^ 6 ≠ 0 by positivity).continuousOn
  have hα_nonneg : ∀ s ≥ 0, 0 ≤ α s := fun s _ ↦ by dsimp only [α]; positivity
  have hα_zero : ∀ s ≥ 0, α s = 0 ↔ s = 0 := fun s _ ↦ by
    simp only [α, div_eq_zero_iff]
    have hden : 1 + s ^ 6 ≠ 0 := by positivity
    simp [hden]
  have hα_not_mono : ¬ MonotoneOn α (Set.Ici 0) := by
    intro hmono
    have hle : α 1 ≤ α 2 :=
      hmono (by norm_num : (1 : ℝ) ∈ Set.Ici 0) (by norm_num : (2 : ℝ) ∈ Set.Ici 0) (by norm_num)
    norm_num [α] at hle
  have hf_not_lim : ¬ Tendsto f atTop (𝓝 0) := by
    intro hlim
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num)
    let t₀ : ℝ := max T 1
    have hlt := hT t₀ (le_max_left T 1)
    have ht₀_ge : 1 ≤ t₀ := le_max_right T 1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (zero_le_one.trans ht₀_ge)] at hlt
    linarith
  exact ⟨hα_cont, hα_nonneg, hα_zero, hα_not_mono, fun _ ht ↦ ht,
    uniformContinuous_id.uniformContinuousOn, integrableOn_sq_div_one_add_pow_six_Ici, hf_not_lim⟩

end WitnessesAndSharpness

end Papers.arxiv_2301_00466
