module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Barret, Niccolò Torri,
   "Hydrodynamic limit of the Schelling model with spontaneous Glauber and Kawasaki dynamics",
   arXiv:2302.09866v2, https://arxiv.org/abs/2302.09866, DOI: https://doi.org/10.1214/24-ejp1078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09866.LimitPDELevelSet

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Local Uniqueness and Direct Mild Formulation for the Limiting Schelling PDE

Formalizes Proposition 6.4 (`\label{prop:v_t-v_0}`) in Section 6.2.2 and the deterministic `[0, 1]`-
density local well-posedness component of `\label{thm:convergence}` / `\label{eq:hydrlimit}` in
`arXiv:2302.09866v2`:

1. **Local uniqueness and measure-zero threshold level sets**
   (`exists_local_unique_isSubdiffMildSolution`, `\label{prop:v_t-v_0}`): when `v₀ ∘ torusProj` is
   `C^1` with Lipschitz gradient and regular at `±2ρ(T)`, on a positive horizon `(0, τ₀]` every
   subdifferential mild solution has measure-zero threshold level sets `{v_s = ±2ρ(T)}` on both
   `𝕋^d` and `ℝ^d`, satisfies the direct `(2β + 1)`-damped `h_∞` mild equation, and is unique.
2. **Direct `h_∞` and `g_∞` mild equation equivalence and `[0, 1]`-density local well-posedness**
   (`isSubdiffMildSolution_of_eq_schellingHInf_torusDuhamel`,
   `limitDensity_eq_schellingGInf_torusDuhamel_iff`,
   `exists_local_unique_isLimitDensityMildSolution`, `\label{eq:hydrlimit}`,
   `\label{thm:convergence}`).

All results are proved under standard Lean axioms.

## Main declarations

* `isSubdiffMildSolution_of_eq_schellingHInf_torusDuhamel`: any profile jointly continuous on
  `(0, τ] × 𝕋^d` satisfying the direct `(2β + 1)`-damped `h_∞` Duhamel equation on `[0, τ]` is a
  subdifferential mild solution.
* `exists_local_unique_isSubdiffMildSolution`: local uniqueness on `[0, τ₀]`, measure-zero
  threshold level sets on `𝕋^d` and `ℝ^d`, and equivalence with the `h_∞` mild equation
  (`\label{prop:v_t-v_0}`).
* `limitDensity_eq_schellingGInf_torusDuhamel_iff`: equivalence between the uncentered `2β`-damped
  `g_∞` mild equation and the centered `(2β + 1)`-damped `h_∞` mild equation (`v = 2u - 1`).
* `exists_local_unique_isLimitDensityMildSolution`: `[0, 1]`-density mild well-posedness and
  `2β`-damped `g_∞` Duhamel equation for `\label{eq:hydrlimit}` / `\label{thm:convergence}`.

## Source correspondence (`schelling_fin1_arxiv_fev2023_v2.tex`)

* `\label{prop:v_t-v_0}`, `\label{ints:Ist}`:
  `isSubdiffMildSolution_of_eq_schellingHInf_torusDuhamel`,
  `exists_local_unique_isSubdiffMildSolution`.
* `\label{thm:convergence}`, `\label{eq:hydrlimit}`:
  `limitDensity_eq_schellingGInf_torusDuhamel_iff`,
  `exists_local_unique_isLimitDensityMildSolution`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Real Set Topology
open scoped BigOperators ContDiff NNReal ENNReal

namespace Papers.arxiv_2302_09866

/-! ### 1. Local Uniqueness and Direct `h_∞` / `g_∞` Mild Formulation (`prop:v_t-v_0`) -/

private lemma measurable_schellingHInf' (T : ℝ) : Measurable (schellingHInf T) := by
  rw [show schellingHInf T = fun q ↦
      if q ≤ -2 * thresholdShift T then -1 else if q ≤ 2 * thresholdShift T then q else 1 from
    funext (schellingHInf_def T)]
  exact Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Iic measurable_id measurable_const)

private lemma measurable_Ioc_time_ext {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] {τ : ℝ} {F : ℝ × α → ℝ} (hF : ContinuousOn F (Ioc 0 τ ×ˢ univ)) :
    Measurable fun p : ℝ × α ↦ if p.1 ∈ Ioc 0 τ then F p else 0 := by
  set U : Set (ℝ × α) := Ioc 0 τ ×ˢ univ
  have hU : MeasurableSet U := measurableSet_Ioc.prod MeasurableSet.univ
  have hFm : Measurable (U.domRestrict F) :=
    (continuousOn_iff_continuous_domRestrict.mp hF).measurable
  intro S hS
  have h1 : MeasurableSet (U ∩ F ⁻¹' S) := by
    convert hU.subtype_image (hFm hS) using 1
    ext p; exact ⟨fun ⟨a, b⟩ ↦ ⟨⟨p, a⟩, b, rfl⟩, fun ⟨⟨_, a⟩, b, h⟩ ↦ h ▸ ⟨a, b⟩⟩
  by_cases h0 : (0 : ℝ) ∈ S
  · convert h1.union hU.compl using 1; ext p
    simp only [U, mem_preimage, mem_prod, mem_univ, and_true, mem_union, mem_inter_iff,
      mem_compl_iff]; split_ifs with hp <;> simp [hp, h0]
  · convert h1 using 1; ext p
    simp only [U, mem_preimage, mem_prod, mem_univ, and_true, mem_inter_iff]
    split_ifs with hp <;> simp [hp, h0]

/-- Any profile `v` jointly continuous on `(0, τ] × 𝕋^d` satisfying the direct `(2β + 1)`-damped
`h_∞` Duhamel equation on `[0, τ]` is a subdifferential mild solution. -/
theorem isSubdiffMildSolution_of_eq_schellingHInf_torusDuhamel {d : ℕ} {T α β τ : ℝ}
    (hT : T ∈ Icc 0 1) {v₀ : UnitAddTorus (Fin d) → ℝ} {v : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Ioc 0 τ ×ˢ univ))
    (hv_eq : ∀ t ∈ Icc 0 τ, ∀ x,
      v t x = torusDuhamel (2 * β + 1) (4 * α) v₀ (fun s y ↦ schellingHInf T (v s y)) t x) :
    IsSubdiffMildSolution T α β τ v₀ v := by
  rw [isSubdiffMildSolution_iff_exists_measurable_bounded hT]
  set w : ℝ → UnitAddTorus (Fin d) → ℝ :=
    fun s y ↦ schellingHInf T (if s ∈ Ioc 0 τ then v s y else 0)
  have hw_m : Measurable (Function.uncurry w) :=
    (measurable_schellingHInf' T).comp (measurable_Ioc_time_ext hv_cont)
  refine ⟨w, hw_m, fun t x ↦ abs_schellingHInf_le_one hT _, ?_, fun t ht x ↦ ?_⟩
  · filter_upwards [ae_fst_Ioo_prod (d := d) τ] with p hp
    have hp_Ioc : p.1 ∈ Ioc 0 τ := ⟨hp.1, hp.2.le⟩
    simp only [w, hp_Ioc, ↓reduceIte]; exact ⟨le_rfl, schellingHInf_le_schellingHInfRight hT _⟩
  · exact (hv_eq t ht x).trans (torusDuhamel_congr_pos ht.1 (fun s hs0 hst y ↦ by
      have hsI : s ∈ Ioc 0 τ := ⟨hs0, hst.trans ht.2⟩; simp only [w, hsI, ↓reduceIte]) x)

private lemma integral_sub_inv_sqrt (t : ℝ) :
    ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt t := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) t, sub_self,
    sub_zero, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
  have hexp : -(1 / 2 : ℝ) + 1 = 1 / 2 := by ring
  rw [hexp, zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]; ring

private lemma intervalIntegrable_sub_inv_sqrt (t : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t := by
  simpa only [sub_zero, sub_self] using
    (intervalIntegral.intervalIntegrable_rpow' (a := t) (b := 0)
      (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_left t

/-- Local uniqueness, measure-zero threshold level sets on both `UnitAddTorus (Fin d)` and
`EuclideanSpace ℝ (Fin d)`, and equivalence with the direct `h_∞` mild equation on `[0, τ₀]`
when `v₀ ∘ torusProj` is `C^1` with Lipschitz gradient and regular at `±2ρ(T)`. -/
theorem exists_local_unique_isSubdiffMildSolution {d : ℕ} {T α β : ℝ}
    (hT : T ∈ Icc 0 1) (hα : 0 < α) (hβ : -1 / 2 < β)
    {v₀ : UnitAddTorus (Fin d) → ℝ}
    (hv₀ : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj z)))
    {L' : ℝ≥0} (hL' : LipschitzWith L'
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj z))))
    (hreg_neg : IsRegularAtLevel (-2 * thresholdShift T) v₀)
    (hreg_pos : IsRegularAtLevel (2 * thresholdShift T) v₀) :
    ∃ τ₀ > 0, ∀ {τ : ℝ}, τ ∈ Ioc 0 τ₀ →
      (∀ {v : ℝ → UnitAddTorus (Fin d) → ℝ}, IsSubdiffMildSolution T α β τ v₀ v →
        ∀ s ∈ Icc 0 τ,
          volume {x : UnitAddTorus (Fin d) |
            v s x = 2 * thresholdShift T ∨ v s x = -2 * thresholdShift T} = 0 ∧
          volume {y : EuclideanSpace ℝ (Fin d) |
            v s (torusProj y) = 2 * thresholdShift T ∨
              v s (torusProj y) = -2 * thresholdShift T} = 0) ∧
      (∀ {v : ℝ → UnitAddTorus (Fin d) → ℝ},
        IsSubdiffMildSolution T α β τ v₀ v ↔
          ContinuousOn (Function.uncurry v) (Ioc 0 τ ×ˢ univ) ∧
          ∀ t ∈ Icc 0 τ, ∀ x,
            v t x = torusDuhamel (2 * β + 1) (4 * α) v₀
              (fun s y ↦ schellingHInf T (v s y)) t x) ∧
      (∀ {v₁ v₂ : ℝ → UnitAddTorus (Fin d) → ℝ},
        IsSubdiffMildSolution T α β τ v₀ v₁ →
        IsSubdiffMildSolution T α β τ v₀ v₂ →
        ∀ t ∈ Icc 0 τ, ∀ x, v₁ t x = v₂ t x) := by
  obtain ⟨hv₀_cont, ⟨M₀, _, hM₀⟩, -⟩ := exists_bound_and_lipschitz_periodic_c1 hv₀
  have hv₀_b : ∀ x : UnitAddTorus (Fin d), |v₀ x| ≤ M₀ := fun x ↦ by
    obtain ⟨z, rfl⟩ := surjective_torusProj d x; exact hM₀ z
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_sub_le_sqrt_of_isSubdiffMildSolution hT hα hβ zero_lt_one hv₀ hL'
  obtain ⟨τ_pos, hτp_Ioc, E_pos, hEp_pos, C_pos, hCp_pos, hEst_pos⟩ :=
    exists_horizon_level_estimates hT hα hβ (2 * thresholdShift T) hv₀ hL' hreg_pos
  obtain ⟨τ_neg, hτn_Ioc, E_neg, hEn_pos, C_neg, hCn_pos, hEst_neg⟩ :=
    exists_horizon_level_estimates hT hα hβ (-2 * thresholdShift T) hv₀ hL' hreg_neg
  set C_jump : ℝ := 4 * (C_pos + C_neg); have hCj_pos : 0 < C_jump := by positivity
  set E_min : ℝ := min E_pos E_neg; have hE_pos : 0 < E_min := lt_min hEp_pos hEn_pos
  set τ₀ : ℝ := min (min τ_pos τ_neg)
    (min (1 / 4) (min ((E_min / (2 * C₁)) ^ 2) ((1 / (4 * C_jump)) ^ 2)))
  have hτ₀_pos : 0 < τ₀ :=
    lt_min (lt_min hτp_Ioc.1 hτn_Ioc.1)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hτ₀_E : 2 * C₁ * Real.sqrt τ₀ ≤ E_min := by
    have hsq : Real.sqrt τ₀ ≤ E_min / (2 * C₁) :=
      (Real.sqrt_le_sqrt
        (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))).trans_eq
        (Real.sqrt_sq (by positivity))
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by field_simp)
  have hτ₀_jump : C_jump * Real.sqrt τ₀ ≤ 1 / 4 := by
    have hsq : Real.sqrt τ₀ ≤ 1 / (4 * C_jump) :=
      (Real.sqrt_le_sqrt
        (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))).trans_eq
        (Real.sqrt_sq (by positivity))
    exact (mul_le_mul_of_nonneg_left hsq hCj_pos.le).trans_eq (by field_simp)
  refine ⟨τ₀, hτ₀_pos, fun {τ} hτ ↦ ?_⟩
  have hτp : τ ∈ Ioc 0 τ_pos := ⟨hτ.1, hτ.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hτn : τ ∈ Ioc 0 τ_neg := ⟨hτ.1, hτ.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hτ1 : τ ∈ Ioc 0 1 := ⟨hτ.1, hτp.2.trans hτp_Ioc.2⟩
  have hτ_q : τ ≤ 1 / 4 := hτ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hnull_both {v : ℝ → UnitAddTorus (Fin d) → ℝ}
      (hv : IsSubdiffMildSolution T α β τ v₀ v) (s : ℝ) (hs : s ∈ Icc 0 τ) :
      volume {x : UnitAddTorus (Fin d) |
        v s x = 2 * thresholdShift T ∨ v s x = -2 * thresholdShift T} = 0 ∧
      volume {y : EuclideanSpace ℝ (Fin d) |
        v s (torusProj y) = 2 * thresholdShift T ∨
          v s (torusProj y) = -2 * thresholdShift T} = 0 := by
    have h1 := (hEst_pos hτp hv).1 s hs; have h2 := (hEst_neg hτn hv).1 s hs
    exact ⟨measure_union_null h1.1 h2.1, measure_union_null h1.2 h2.2⟩
  have hiff_hinf {v : ℝ → UnitAddTorus (Fin d) → ℝ} :
      IsSubdiffMildSolution T α β τ v₀ v ↔
        ContinuousOn (Function.uncurry v) (Ioc 0 τ ×ˢ univ) ∧
        ∀ t ∈ Icc 0 τ, ∀ x,
          v t x = torusDuhamel (2 * β + 1) (4 * α) v₀
            (fun s y ↦ schellingHInf T (v s y)) t x := by
    refine ⟨fun hv ↦ ⟨hv.continuousOn_Ioc hT hα hβ hv₀_cont.aestronglyMeasurable hv₀_b,
      fun t ht x ↦ ?_⟩,
      fun ⟨hvc, hveq⟩ ↦ isSubdiffMildSolution_of_eq_schellingHInf_torusDuhamel hT hvc hveq⟩
    obtain ⟨w, -, -, hw_sub, hv_eq⟩ :=
      (isSubdiffMildSolution_iff_exists_measurable_bounded hT α β τ v₀ v).mp hv
    rw [hv_eq t ht x]
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp
    · rw [torusDuhamel_def, torusDuhamel_def]; congr 1
      have hslice := ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) (Measure.ae_ae_of_ae_prod hw_sub)
      have hlt : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), s ∈ Ioo 0 t := by
        rw [← restrict_Ioo_eq_restrict_Ioc]; exact ae_restrict_mem measurableSet_Ioo
      refine intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict ?_)
      rw [uIoc_of_le ht_pos.le]
      filter_upwards [hslice, hlt] with s hs_sub hs_mem
      have hnull_s : ∀ᵐ y : UnitAddTorus (Fin d),
          ¬(v s y = 2 * thresholdShift T ∨ v s y = -2 * thresholdShift T) :=
        compl_mem_ae_iff.mpr (hnull_both hv s ⟨hs_mem.1.le, hs_mem.2.le.trans ht.2⟩).1
      refine torusDampedSemigroup_congr_ae (sub_pos.mpr hs_mem.2) ?_ x
      filter_upwards [hs_sub, hnull_s] with y hy_sub hy_ne
      push Not at hy_ne
      have heq_end : schellingHInf T (v s y) = schellingHInfRight T (v s y) := by
        rw [schellingHInf_def, schellingHInfRight_def]
        split_ifs <;> first | rfl | (exfalso; apply hy_ne.1; linarith) |
          (exfalso; apply hy_ne.2; linarith)
      linarith [hy_sub.1, hy_sub.2, heq_end]
  refine ⟨fun hv ↦ hnull_both hv, hiff_hinf, fun {v₁ v₂} hv₁ hv₂ ↦ ?_⟩
  obtain ⟨hv₁_cont, hv₁_eq⟩ := hiff_hinf.mp hv₁
  obtain ⟨hv₂_cont, hv₂_eq⟩ := hiff_hinf.mp hv₂
  set W : Set ℝ :=
    (fun p : ℝ × UnitAddTorus (Fin d) ↦ |v₁ p.1 p.2 - v₂ p.1 p.2|) '' (Icc 0 τ ×ˢ univ)
  have hW_ne : W.Nonempty := ⟨_, ⟨(0, 0), ⟨⟨le_rfl, hτ.1.le⟩, trivial⟩, rfl⟩⟩
  have hdiff_le (s : ℝ) (hs : s ∈ Icc 0 τ) (y : UnitAddTorus (Fin d)) :
      |v₁ s y - v₂ s y| ≤ 2 * C₁ * Real.sqrt τ₀ := by
    have h1 := (hC₁ hτ1 hv₁ hs).2.1 y; have h2 := (hC₁ hτ1 hv₂ hs).2.1 y
    have hsq : Real.sqrt s ≤ Real.sqrt τ₀ := Real.sqrt_le_sqrt (hs.2.trans hτ.2)
    have htri := abs_sub_le (v₁ s y) (v₀ y) (v₂ s y)
    rw [abs_sub_comm (v₀ y) (v₂ s y)] at htri; nlinarith [hC₁_pos]
  have hW_bdd : BddAbove W := ⟨2 * C₁ * Real.sqrt τ₀, by
    rintro _ ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩; exact hdiff_le s hs y⟩
  set e : ℝ := sSup W
  have he_nn : 0 ≤ e :=
    le_csSup_of_le hW_bdd ⟨(0, 0), ⟨⟨le_rfl, hτ.1.le⟩, trivial⟩, rfl⟩ (abs_nonneg _)
  have he_le_E : e ≤ E_min := (csSup_le hW_ne (by
    rintro _ ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩; exact hdiff_le s hs y)).trans hτ₀_E
  have he_half : e ≤ (1 / 2) * e := by
    refine csSup_le hW_ne ?_
    rintro _ ⟨p, ⟨ht, -⟩, rfl⟩; rcases p with ⟨t, x⟩; dsimp only at ht ⊢
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rw [hv₁.zero_eq hτ.1.le x, hv₂.zero_eq hτ.1.le x, sub_self, abs_zero]; positivity
    set lam : ℝ := 2 * β + 1; set γ : ℝ := 4 * α
    have hlam : 0 < lam := by linarith
    have hγ : 0 < γ := by positivity
    set w₁ : ℝ → UnitAddTorus (Fin d) → ℝ :=
      fun s y ↦ schellingHInf T (if s ∈ Ioc 0 τ then v₁ s y else 0)
    set w₂ : ℝ → UnitAddTorus (Fin d) → ℝ :=
      fun s y ↦ schellingHInf T (if s ∈ Ioc 0 τ then v₂ s y else 0)
    set f₁ : ℝ → UnitAddTorus (Fin d) → ℝ :=
      fun s y ↦ schellingContPart T (if s ∈ Ioc 0 τ then v₁ s y else 0)
    set f₂ : ℝ → UnitAddTorus (Fin d) → ℝ :=
      fun s y ↦ schellingContPart T (if s ∈ Ioc 0 τ then v₂ s y else 0)
    set g₁ : ℝ → UnitAddTorus (Fin d) → ℝ := fun s y ↦ w₁ s y - f₁ s y
    set g₂ : ℝ → UnitAddTorus (Fin d) → ℝ := fun s y ↦ w₂ s y - f₂ s y
    have hv₁_ext_m := measurable_Ioc_time_ext hv₁_cont
    have hv₂_ext_m := measurable_Ioc_time_ext hv₂_cont
    have hw₁_m : Measurable (Function.uncurry w₁) := (measurable_schellingHInf' T).comp hv₁_ext_m
    have hw₂_m : Measurable (Function.uncurry w₂) := (measurable_schellingHInf' T).comp hv₂_ext_m
    have hf₁_m : Measurable (Function.uncurry f₁) :=
      (lipschitzWith_schellingContPart T).continuous.measurable.comp hv₁_ext_m
    have hf₂_m : Measurable (Function.uncurry f₂) :=
      (lipschitzWith_schellingContPart T).continuous.measurable.comp hv₂_ext_m
    have hg₁_m : Measurable (Function.uncurry g₁) := hw₁_m.sub hf₁_m
    have hg₂_m : Measurable (Function.uncurry g₂) := hw₂_m.sub hf₂_m
    have h2ρ_le : 2 * thresholdShift T ≤ 1 := by linarith [thresholdShift_le_half hT]
    have hρ_nn : 0 ≤ thresholdShift T := thresholdShift_nonneg T
    have hf_b (v_in : ℝ → UnitAddTorus (Fin d) → ℝ) (s : ℝ) (y : UnitAddTorus (Fin d)) :
        |schellingContPart T (if s ∈ Ioc 0 τ then v_in s y else 0)| ≤ 1 := by
      rw [schellingContPart_def, max_def, min_def, abs_le]; split_ifs <;> constructor <;> linarith
    have hg₁_b (s : ℝ) (y : UnitAddTorus (Fin d)) : |g₁ s y| ≤ 1 :=
      (abs_sub_schellingContPart_le hT ⟨le_rfl, schellingHInf_le_schellingHInfRight hT _⟩).trans
        (by linarith)
    have hg₂_b (s : ℝ) (y : UnitAddTorus (Fin d)) : |g₂ s y| ≤ 1 :=
      (abs_sub_schellingContPart_le hT ⟨le_rfl, schellingHInf_le_schellingHInfRight hT _⟩).trans
        (by linarith)
    have hvt₁ : v₁ t x = torusDuhamel lam γ v₀ w₁ t x :=
      (hv₁_eq t ht x).trans (torusDuhamel_congr_pos ht.1 (fun s hs0 hst y ↦ by
        have hsI : s ∈ Ioc 0 τ := ⟨hs0, hst.trans ht.2⟩; simp only [w₁, hsI, ↓reduceIte]) x)
    have hvt₂ : v₂ t x = torusDuhamel lam γ v₀ w₂ t x :=
      (hv₂_eq t ht x).trans (torusDuhamel_congr_pos ht.1 (fun s hs0 hst y ↦ by
        have hsI : s ∈ Ioc 0 τ := ⟨hs0, hst.trans ht.2⟩; simp only [w₂, hsI, ↓reduceIte]) x)
    have hIw₁ := intervalIntegrable_torusDampedSemigroup (lam := lam) hγ ht.1 hw₁_m
      (fun s _ y ↦ abs_schellingHInf_le_one hT _) x
    have hIw₂ := intervalIntegrable_torusDampedSemigroup (lam := lam) hγ ht.1 hw₂_m
      (fun s _ y ↦ abs_schellingHInf_le_one hT _) x
    have hIf_sub := intervalIntegrable_torusDampedSemigroup (lam := lam) (M_g := 2) hγ ht.1
      (hf₁_m.sub hf₂_m) (fun s _ y ↦ (abs_sub _ _).trans (by linarith [hf_b v₁ s y, hf_b v₂ s y])) x
    have hIg_sub := intervalIntegrable_torusDampedSemigroup (lam := lam) (M_g := 2) hγ ht.1
      (hg₁_m.sub hg₂_m) (fun s _ y ↦ (abs_sub _ _).trans (by linarith [hg₁_b s y, hg₂_b s y])) x
    have hdecomp : v₁ t x - v₂ t x =
        (∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (f₁ s - f₂ s) x) +
          ∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (g₁ s - g₂ s) x := by
      rw [hvt₁, hvt₂, torusDuhamel_def, torusDuhamel_def, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub hIw₁ hIw₂]
      change ∫ s in (0 : ℝ)..t,
          (torusDampedSemigroup lam γ (t - s) (w₁ s) x -
            torusDampedSemigroup lam γ (t - s) (w₂ s) x) =
        (∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (fun y ↦ f₁ s y - f₂ s y) x) +
          ∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (fun y ↦ g₁ s y - g₂ s y) x
      rw [← intervalIntegral.integral_add hIf_sub hIg_sub]
      refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le ht.1]; filter_upwards with s _
      have hint_s (h : ℝ → UnitAddTorus (Fin d) → ℝ) (hm : Measurable (Function.uncurry h))
          (hb : ∀ y, |h s y| ≤ 1) : Integrable (h s) :=
        integrable_torus_of_bounded
          (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable hb
      have hw_split : w₁ s - w₂ s = (f₁ s - f₂ s) + (g₁ s - g₂ s) := by
        ext y; simp [g₁, g₂]; ring
      rw [← torusDampedSemigroup_sub hγ (hint_s w₁ hw₁_m fun y ↦ abs_schellingHInf_le_one hT _)
          (hint_s w₂ hw₂_m fun y ↦ abs_schellingHInf_le_one hT _), hw_split]
      exact torusDampedSemigroup_add_fun hγ
        ((hint_s f₁ hf₁_m (hf_b v₁ s)).sub (hint_s f₂ hf₂_m (hf_b v₂ s)))
        ((hint_s g₁ hg₁_m (hg₁_b s)).sub (hint_s g₂ hg₂_m (hg₂_b s))) x
    have hcont_part_bd :
        |∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (f₁ s - f₂ s) x| ≤ (1 / 4) * e := by
      rw [← Real.norm_eq_abs]
      have h1 : ‖∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (f₁ s - f₂ s) x‖ ≤
          ∫ _s in (0 : ℝ)..t, e := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ intervalIntegrable_const
        filter_upwards with s hs
        have hs_Ioc : s ∈ Ioc 0 τ := ⟨hs.1, hs.2.trans ht.2⟩
        have hfl (y : UnitAddTorus (Fin d)) : |(f₁ s - f₂ s) y| ≤ e := by
          simp only [Pi.sub_apply, f₁, f₂, hs_Ioc, ↓reduceIte]
          have hlip : |schellingContPart T (v₁ s y) - schellingContPart T (v₂ s y)| ≤
              |v₁ s y - v₂ s y| := by
            simpa [Real.dist_eq] using
              (lipschitzWith_schellingContPart T).dist_le_mul (v₁ s y) (v₂ s y)
          exact hlip.trans (le_csSup hW_bdd ⟨(s, y), ⟨⟨hs_Ioc.1.le, hs_Ioc.2⟩, trivial⟩, rfl⟩)
        rw [Real.norm_eq_abs]
        exact (abs_torusDampedSemigroup_le hγ (sub_nonneg.mpr hs.2) hfl x).trans
          (mul_le_of_le_one_left he_nn (Real.exp_le_one_iff.mpr (by nlinarith [hs.2])))
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (ht.2.trans hτ_q) he_nn)
    have hjump_part_bd :
        |∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (g₁ s - g₂ s) x| ≤ (1 / 4) * e := by
      rw [← Real.norm_eq_abs]
      have h1 : ‖∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (g₁ s - g₂ s) x‖ ≤
          ∫ s in (0 : ℝ)..t, 2 * (C_pos + C_neg) * e * (t - s) ^ (-(1 / 2 : ℝ)) := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_
          ((intervalIntegrable_sub_inv_sqrt t).const_mul _)
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with s hs_ne hs_mem
        simp only [mem_compl_iff, mem_singleton_iff] at hs_ne
        have hs : s ∈ Ioo 0 t := ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hs_ne⟩
        have hs_Ioc : s ∈ Ioc 0 τ := ⟨hs.1, hs.2.le.trans ht.2⟩
        have htu : 0 < t - s := sub_pos.mpr hs.2
        rw [Real.norm_eq_abs, torusDampedSemigroup_pos htu, abs_mul,
          abs_of_pos (Real.exp_pos _),
          show γ * (t - s) / 2 = 2 * α * (t - s) by dsimp only [γ]; ring]
        set S_p : Set (UnitAddTorus (Fin d)) := {y | |v₁ s y - 2 * thresholdShift T| ≤ e}
        set S_n : Set (UnitAddTorus (Fin d)) := {y | |v₁ s y + 2 * thresholdShift T| ≤ e}
        have hv₁s_cont : Continuous (v₁ s) :=
          (isOpenQuotientMap_torusProj d).isQuotientMap.continuous_iff.2
            (hC₁ hτ1 hv₁ ⟨hs.1.le, hs_Ioc.2⟩).1.continuous
        have hSp_meas : MeasurableSet S_p :=
          (isClosed_le ((hv₁s_cont.sub continuous_const).abs) continuous_const).measurableSet
        have hSn_meas : MeasurableSet S_n :=
          (isClosed_le ((hv₁s_cont.add continuous_const).abs) continuous_const).measurableSet
        have hg_pt (y : UnitAddTorus (Fin d)) :
            |(g₁ s - g₂ s) y| ≤ 2 * (S_p.indicator 1 y + S_n.indicator 1 y) := by
          rw [Pi.sub_apply]
          have hg12 : |g₁ s y - g₂ s y| ≤ 2 :=
            (abs_sub _ _).trans (by linarith [hg₁_b s y, hg₂_b s y])
          have hp_nn : 0 ≤ S_p.indicator (1 : UnitAddTorus (Fin d) → ℝ) y :=
            indicator_nonneg (fun _ _ ↦ zero_le_one) y
          have hn_nn : 0 ≤ S_n.indicator (1 : UnitAddTorus (Fin d) → ℝ) y :=
            indicator_nonneg (fun _ _ ↦ zero_le_one) y
          by_cases hyp : y ∈ S_p
          · rw [indicator_of_mem hyp, Pi.one_apply]; linarith
          · by_cases hyn : y ∈ S_n
            · rw [indicator_of_mem hyn, Pi.one_apply]; linarith
            · have heq_g : g₁ s y = g₂ s y := by
                simp only [g₁, g₂, w₁, w₂, f₁, f₂, hs_Ioc, ↓reduceIte]
                exact sub_schellingContPart_eq_of_gt_abs
                  ⟨le_rfl, schellingHInf_le_schellingHInfRight hT _⟩
                  ⟨le_rfl, schellingHInf_le_schellingHInfRight hT _⟩
                  (le_csSup hW_bdd ⟨(s, y), ⟨⟨hs.1.le, hs_Ioc.2⟩, trivial⟩, rfl⟩)
                  (not_le.mp hyp) (not_le.mp hyn)
              simp [heq_g, hyp, hyn]
        set Kx : C(UnitAddTorus (Fin d), ℝ) :=
          ⟨fun y ↦ UnitAddTorus.torusHeatKernel d (2 * α * (t - s)) (x - y),
            (UnitAddTorus.continuous_torusHeatKernel (by positivity)).comp
              (continuous_const.sub continuous_id)⟩
        have hK_ind_int (S : Set (UnitAddTorus (Fin d))) (hSm : MeasurableSet S) :
            Integrable fun y ↦ Kx y * S.indicator 1 y :=
          integrable_torus_of_bounded
            (Kx.continuous.measurable.mul (measurable_const.indicator hSm)).aestronglyMeasurable
            (M := ‖Kx‖) fun y ↦ by
              rw [abs_mul]
              have hi : |S.indicator (1 : UnitAddTorus (Fin d) → ℝ) y| ≤ 1 := by
                by_cases h : y ∈ S <;> simp [h]
              exact (mul_le_of_le_one_right (abs_nonneg _) hi).trans
                (Real.norm_eq_abs (Kx y) ▸ Kx.norm_coe_le_norm y)
        have hint_g : |∫ y : UnitAddTorus (Fin d), Kx y * (g₁ s - g₂ s) y| ≤
            2 * ((∫ y, Kx y * S_p.indicator 1 y) + ∫ y, Kx y * S_n.indicator 1 y) := by
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_of_norm_le
            (((hK_ind_int S_p hSp_meas).add (hK_ind_int S_n hSn_meas)).const_mul 2)
            (ae_of_all _ fun y ↦ ?_)).trans_eq ?_
          · have hKpos : 0 < Kx y := UnitAddTorus.torusHeatKernel_pos (by positivity) _
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos hKpos]
            exact (mul_le_mul_of_nonneg_left (hg_pt y) hKpos.le).trans_eq
              (by dsimp only [Pi.add_apply]; ring)
          · rw [integral_const_mul]
            exact congrArg (2 * ·)
              (integral_add (hK_ind_int S_p hSp_meas) (hK_ind_int S_n hSn_meas))
        have hbp : ∫ y : UnitAddTorus (Fin d), Kx y * S_p.indicator 1 y ≤
            C_pos * e * (t - s) ^ (-(1 / 2 : ℝ)) :=
          (hEst_pos hτp hv₁).2 hs.1.le hs.2 ht.2 he_nn (he_le_E.trans (min_le_left _ _)) x
        have hbn : ∫ y : UnitAddTorus (Fin d), Kx y * S_n.indicator 1 y ≤
            C_neg * e * (t - s) ^ (-(1 / 2 : ℝ)) := by
          rw [show S_n = {y | |v₁ s y - (-2 * thresholdShift T)| ≤ e} by
            ext y; simp [S_n, sub_neg_eq_add]]
          exact (hEst_neg hτn hv₁).2 hs.1.le hs.2 ht.2 he_nn (he_le_E.trans (min_le_right _ _)) x
        calc Real.exp (-lam * (t - s)) * |∫ y, Kx y * (g₁ s - g₂ s) y|
            ≤ 1 * (2 * (C_pos * e * (t - s) ^ (-(1 / 2 : ℝ)) +
                C_neg * e * (t - s) ^ (-(1 / 2 : ℝ)))) :=
              mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith))
                (hint_g.trans (by linarith)) (abs_nonneg _) zero_le_one
          _ = 2 * (C_pos + C_neg) * e * (t - s) ^ (-(1 / 2 : ℝ)) := by ring
      rw [intervalIntegral.integral_const_mul, integral_sub_inv_sqrt t] at h1
      have hsq_le : Real.sqrt t ≤ Real.sqrt τ₀ := Real.sqrt_le_sqrt (ht.2.trans hτ.2)
      calc ‖∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (g₁ s - g₂ s) x‖
          ≤ C_jump * Real.sqrt t * e := h1.trans_eq (by dsimp only [C_jump]; ring)
        _ ≤ C_jump * Real.sqrt τ₀ * e :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le hCj_pos.le) he_nn
        _ ≤ (1 / 4) * e := mul_le_mul_of_nonneg_right hτ₀_jump he_nn
    rw [hdecomp]
    exact ((abs_add_le _ _).trans (add_le_add hcont_part_bd hjump_part_bd)).trans_eq (by ring)
  have he_zero : e ≤ 0 := by linarith
  intro t ht x
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    ((le_csSup hW_bdd ⟨(t, x), ⟨ht, trivial⟩, rfl⟩).trans he_zero))

/-- Equivalence between the uncentered `2β`-damped `g_∞` mild equation and the centered
`(2β + 1)`-damped `h_∞` mild equation (`v = 2u - 1`) for bounded profiles continuous on
`(0, τ] × 𝕋^d`. -/
theorem limitDensity_eq_schellingGInf_torusDuhamel_iff {d : ℕ} (T : ℝ)
    {α β τ M₀ M_u : ℝ} (hα : 0 < α)
    {u₀ : UnitAddTorus (Fin d) → ℝ} (hu₀_m : AEStronglyMeasurable u₀) (hu₀_b : ∀ x, |u₀ x| ≤ M₀)
    {u : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Ioc 0 τ ×ˢ univ))
    (hu_b : ∀ t ∈ Icc 0 τ, ∀ x, |u t x| ≤ M_u) :
    (∀ t ∈ Icc 0 τ, ∀ x,
      u t x = torusDuhamel (2 * β) (4 * α) u₀
        (fun s y ↦ β + schellingGInf T (u s y)) t x) ↔
    (∀ t ∈ Icc 0 τ, ∀ x,
      2 * u t x - 1 = torusDuhamel (2 * β + 1) (4 * α) (fun y ↦ 2 * u₀ y - 1)
        (fun s y ↦ schellingHInf T (2 * u s y - 1)) t x) := by
  rcases lt_or_ge τ 0 with hτ_neg | hτ0
  · simp [Icc_eq_empty (not_le.mpr hτ_neg)]
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hu₀_b 0)
  set u₀' : UnitAddTorus (Fin d) → ℝ := fun x ↦ max (-M₀) (min M₀ (hu₀_m.mk u₀ x))
  have hu₀'_m : Measurable u₀' :=
    measurable_const.max (measurable_const.min hu₀_m.stronglyMeasurable_mk.measurable)
  have hu₀'_b : ∀ x, |u₀' x| ≤ M₀ := fun x ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hu₀'_ae : u₀' =ᵐ[volume] u₀ := by
    filter_upwards [hu₀_m.ae_eq_mk] with x hx
    have hb := abs_le.mp (hu₀_b x); simp only [u₀', ← hx, min_eq_right hb.2, max_eq_right hb.1]
  set v₀' : UnitAddTorus (Fin d) → ℝ := fun x ↦ 2 * u₀' x - 1
  have hv₀'_ae : v₀' =ᵐ[volume] fun x ↦ 2 * u₀ x - 1 :=
    hu₀'_ae.mono fun x hx ↦ by simp [v₀', hx]
  have hv₀'_m : Measurable v₀' := (hu₀'_m.const_mul 2).sub measurable_const
  have hv₀'_b : ∀ x, |v₀' x| ≤ 2 * M₀ + 1 := fun x ↦
    (abs_sub _ _).trans (by rw [abs_mul, abs_of_pos two_pos, abs_one]; linarith [hu₀'_b x])
  set u' : ℝ → UnitAddTorus (Fin d) → ℝ := fun s y ↦ if s ∈ Ioc 0 τ then u s y else u₀' y
  have hu'_m : Measurable (Function.uncurry u') := by
    have hsum : Function.uncurry u' =
        (fun p : ℝ × UnitAddTorus (Fin d) ↦ if p.1 ∈ Ioc 0 τ then u p.1 p.2 else 0) +
        (fun p : ℝ × UnitAddTorus (Fin d) ↦ if p.1 ∈ Ioc 0 τ then (0 : ℝ) else u₀' p.2) := by
      ext ⟨s, y⟩; dsimp only [Function.uncurry, Pi.add_apply, u']; split_ifs <;> simp
    rw [hsum]; exact (measurable_Ioc_time_ext hu_cont).add
      (Measurable.ite (measurableSet_Ioc.preimage measurable_fst) measurable_const
        (hu₀'_m.comp measurable_snd))
  have hu'_b : ∀ s y, |u' s y| ≤ max M_u M₀ := fun s y ↦ by
    simp only [u']; split_ifs with hs
    · exact (hu_b s ⟨hs.1.le, hs.2⟩ y).trans (le_max_left _ _)
    · exact (hu₀'_b y).trans (le_max_right _ _)
  set v' : ℝ → UnitAddTorus (Fin d) → ℝ := fun s y ↦ 2 * u' s y - 1
  have hv'_m : Measurable (Function.uncurry v') := (hu'_m.const_mul 2).sub measurable_const
  have hv'_b : ∀ s y, |v' s y| ≤ 2 * max M_u M₀ + 1 := fun s y ↦
    (abs_sub _ _).trans (by rw [abs_mul, abs_of_pos two_pos, abs_one]; linarith [hu'_b s y])
  set g' : ℝ → UnitAddTorus (Fin d) → ℝ := fun s y ↦ 2 * schellingGInf T (u' s y)
  have hg'_eq : ∀ s y, g' s y = schellingHInf T (v' s y) - v' s y := fun s y ↦ by
    have h := schellingHInf_eq_two_mul_schellingGInf_add T (v' s y)
    have hv : (v' s y + 1) / 2 = u' s y := by simp only [v']; ring
    rw [hv] at h; simp only [g']; linarith
  have hg'_m : Measurable (Function.uncurry g') := by
    rw [show Function.uncurry g' = fun p ↦ schellingHInf T (v' p.1 p.2) - v' p.1 p.2 from
      funext fun ⟨s, y⟩ ↦ hg'_eq s y]
    exact ((measurable_schellingHInf' T).comp hv'_m).sub hv'_m
  set M_g : ℝ := (2 * |thresholdShift T| + 1) + (2 * max M_u M₀ + 1)
  have hg'_b : ∀ s y, |g' s y| ≤ M_g := fun s y ↦ by
    rw [hg'_eq]
    have hh : |schellingHInf T (v' s y)| ≤ 2 * |thresholdShift T| + 1 := by
      rw [schellingHInf_def, abs_le]
      split_ifs <;> constructor <;>
        linarith [le_abs_self (thresholdShift T), neg_le_abs (thresholdShift T)]
    exact (abs_sub _ _).trans (add_le_add hh (hv'_b s y))
  have hshift := torusDuhamel_shift_iff (lam := 2 * β) (μ := 1) (γ := 4 * α) (τ := τ)
    (M₀ := 2 * M₀ + 1) (M_g := M_g) (M_v := 2 * max M_u M₀ + 1) (by positivity)
    hv₀'_m.aestronglyMeasurable hv₀'_b hg'_m (fun s _ y ↦ hg'_b s y) hv'_m (fun s _ y ↦ hv'_b s y)
  have hH_sum : (fun r z ↦ g' r z + 1 * v' r z) = fun r z ↦ schellingHInf T (v' r z) := by
    ext r z; linarith [hg'_eq r z]
  rw [hH_sum] at hshift
  have hcongr_u {t : ℝ} (ht : t ∈ Icc 0 τ) (hpos : 0 < t) (x : UnitAddTorus (Fin d)) :
      torusDuhamel (2 * β) (4 * α) u₀ (fun s y ↦ β + schellingGInf T (u s y)) t x =
        torusDuhamel (2 * β) (4 * α) u₀' (fun s y ↦ (2 * β + g' s y) / 2) t x := by
    rw [torusDuhamel_def, torusDuhamel_def, torusDampedSemigroup_congr_ae hpos hu₀'_ae.symm x]
    congr 1; refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le hpos.le]
    filter_upwards with s hs
    have hs_Ioc : s ∈ Ioc 0 τ := ⟨hs.1, hs.2.trans ht.2⟩
    rw [show (fun y ↦ (2 * β + g' s y) / 2) = fun y ↦ β + schellingGInf T (u s y) from
      funext fun y ↦ by simp only [g', u', hs_Ioc, ↓reduceIte]; ring]
  have hcongr_g {t : ℝ} (ht : t ∈ Icc 0 τ) (hpos : 0 < t) (x : UnitAddTorus (Fin d)) :
      torusDuhamel (2 * β) (4 * α) (fun y ↦ 2 * u₀ y - 1)
          (fun s y ↦ 2 * schellingGInf T (u s y)) t x =
        torusDuhamel (2 * β) (4 * α) v₀' g' t x := by
    rw [torusDuhamel_def, torusDuhamel_def, torusDampedSemigroup_congr_ae hpos hv₀'_ae.symm x]
    congr 1; refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le hpos.le]
    filter_upwards with s hs
    have hs_Ioc : s ∈ Ioc 0 τ := ⟨hs.1, hs.2.trans ht.2⟩
    rw [show g' s = fun y ↦ 2 * schellingGInf T (u s y) from
      funext fun y ↦ by simp only [g', u', hs_Ioc, ↓reduceIte]]
  have hcongr_H {t : ℝ} (ht : t ∈ Icc 0 τ) (hpos : 0 < t) (x : UnitAddTorus (Fin d)) :
      torusDuhamel (2 * β + 1) (4 * α) (fun y ↦ 2 * u₀ y - 1)
          (fun s y ↦ schellingHInf T (2 * u s y - 1)) t x =
        torusDuhamel (2 * β + 1) (4 * α) v₀' (fun s y ↦ schellingHInf T (v' s y)) t x := by
    rw [torusDuhamel_def, torusDuhamel_def, torusDampedSemigroup_congr_ae hpos hv₀'_ae.symm x]
    congr 1; refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le hpos.le]
    filter_upwards with s hs
    have hs_Ioc : s ∈ Ioc 0 τ := ⟨hs.1, hs.2.trans ht.2⟩
    rw [show (fun y ↦ schellingHInf T (v' s y)) = fun y ↦ schellingHInf T (2 * u s y - 1) from
      funext fun y ↦ by simp only [v', u', hs_Ioc, ↓reduceIte]]
  have hstep1 :
      (∀ t ∈ Icc 0 τ, ∀ x,
        u t x = torusDuhamel (2 * β) (4 * α) u₀
          (fun s y ↦ β + schellingGInf T (u s y)) t x) ↔
      (∀ t ∈ Icc 0 τ, ∀ x,
        2 * u t x - 1 = torusDuhamel (2 * β) (4 * α) (fun y ↦ 2 * u₀ y - 1)
          (fun s y ↦ 2 * schellingGInf T (u s y)) t x) := by
    refine forall₂_congr fun t ht ↦ forall_congr' fun x ↦ ?_
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp only [torusDuhamel_zero]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · have hun := torusDuhamel_uncenter_eq (lam := 2 * β) (γ := 4 * α) (t := t)
        (M₀ := M₀) (M_g := M_g) (by positivity) ht.1 hu₀'_m.aestronglyMeasurable hu₀'_b
        hg'_m (fun s _ y ↦ hg'_b s y) x
      rw [hcongr_u ht ht_pos x, hcongr_g ht ht_pos x, ← hun]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hstep1]
  constructor
  · intro hv t ht x
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simpa using hv 0 ⟨le_rfl, hτ0⟩ x
    · have hs := hshift.mpr (fun s hs y ↦ by
        rcases hs.1.eq_or_lt with rfl | hs_pos
        · simp [v', u', v₀']
        · have hs_Ioc : s ∈ Ioc 0 τ := ⟨hs_pos, hs.2⟩
          simp only [v', u', hs_Ioc, ↓reduceIte]
          rw [← hcongr_g hs hs_pos y]; exact hv s hs y) t ht x
      have ht_Ioc : t ∈ Ioc 0 τ := ⟨ht_pos, ht.2⟩
      simp only [v', u', ht_Ioc, ↓reduceIte] at hs
      exact hs.trans (hcongr_H ht ht_pos x).symm
  · intro hv t ht x
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simpa using hv 0 ⟨le_rfl, hτ0⟩ x
    · have hs := hshift.mp (fun s hs y ↦ by
        rcases hs.1.eq_or_lt with rfl | hs_pos
        · simp [v', u', v₀']
        · have hs_Ioc : s ∈ Ioc 0 τ := ⟨hs_pos, hs.2⟩
          simp only [v', u', hs_Ioc, ↓reduceIte]
          rw [← hcongr_H hs hs_pos y]; exact hv s hs y) t ht x
      have ht_Ioc : t ∈ Ioc 0 τ := ⟨ht_pos, ht.2⟩
      simp only [v', u', ht_Ioc, ↓reduceIte] at hs
      exact hs.trans (hcongr_g ht ht_pos x).symm

/-- Local existence, uniqueness, and `2β`-damped `g_∞` Duhamel characterization of the `[0, 1]`-
density solution `u` when `u₀ ∈ C^1(𝕋^d)` has Lipschitz gradient, takes values in `[0, 1]`, and is
regular at the two threshold levels `thresholdMin T` and `1 - thresholdMin T`. -/
theorem exists_local_unique_isLimitDensityMildSolution {d : ℕ} {T α β : ℝ}
    (hT : T ∈ Icc 0 1) (hα : 0 < α) (hβ : 0 ≤ β)
    {u₀ : UnitAddTorus (Fin d) → ℝ} (hu₀_b : ∀ x, u₀ x ∈ Icc 0 1)
    (hu₀ : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin d) ↦ u₀ (torusProj z)))
    {L' : ℝ≥0} (hL' : LipschitzWith L'
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ u₀ (torusProj z))))
    (hreg_min : IsRegularAtLevel (thresholdMin T) u₀)
    (hreg_max : IsRegularAtLevel (1 - thresholdMin T) u₀) :
    ∃ (τ₀ : ℝ) (u : ℝ → UnitAddTorus (Fin d) → ℝ), 0 < τ₀ ∧
      IsGlobalLimitDensityMildSolution T α β u₀ u ∧
      (∀ x, u 0 x = u₀ x) ∧
      (∀ t ≥ 0, ∀ x, u t x ∈ Icc 0 1) ∧
      ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ) ∧
      ∀ {τ : ℝ}, τ ∈ Ioc 0 τ₀ →
        (∀ t ∈ Icc 0 τ, ∀ x,
          u t x = torusDuhamel (2 * β) (4 * α) u₀
            (fun s y ↦ β + schellingGInf T (u s y)) t x) ∧
        (∀ {u' : ℝ → UnitAddTorus (Fin d) → ℝ},
          IsLimitDensityMildSolution T α β τ u₀ u' ↔
            ContinuousOn (Function.uncurry u') (Ioc 0 τ ×ˢ univ) ∧
            (∃ M : ℝ, ∀ t ∈ Icc 0 τ, ∀ x, |u' t x| ≤ M) ∧
            ∀ t ∈ Icc 0 τ, ∀ x,
              u' t x = torusDuhamel (2 * β) (4 * α) u₀
                (fun s y ↦ β + schellingGInf T (u' s y)) t x) ∧
        (∀ {u' : ℝ → UnitAddTorus (Fin d) → ℝ},
          IsLimitDensityMildSolution T α β τ u₀ u' →
          ∀ t ∈ Icc 0 τ, ∀ x, u' t x = u t x) := by
  have hβ' : -1 / 2 < β := by linarith
  have hu₀_cont : Continuous u₀ :=
    (isOpenQuotientMap_torusProj d).isQuotientMap.continuous_iff.2 hu₀.continuous
  have hu₀_abs : ∀ x, |u₀ x| ≤ 1 := fun x ↦ abs_le.mpr ⟨by linarith [(hu₀_b x).1], (hu₀_b x).2⟩
  set v₀ : UnitAddTorus (Fin d) → ℝ := fun x ↦ 2 * u₀ x - 1
  have hv₀_c1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj z)) :=
    (contDiff_const.mul hu₀).sub contDiff_const
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hfderiv_v₀ : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj z)) =
      (2 : ℝ) • fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ u₀ (torusProj z)) := by
    ext z w
    rw [fderiv_sub_const (1 : ℝ),
      show (fun y : EuclideanSpace ℝ (Fin d) ↦ 2 * u₀ (torusProj y)) =
        (2 : ℝ) • fun y ↦ u₀ (torusProj y) by ext y; simp,
      fderiv_const_smul_of_invertible (2 : ℝ)]; rfl
  have hL'_v₀ : LipschitzWith (2 * L')
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj z))) := by
    rw [hfderiv_v₀]
    exact LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      rw [dist_eq_norm, Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul,
        Real.norm_of_nonneg zero_le_two, NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by simpa [dist_eq_norm] using hL'.dist_le_mul z₁ z₂) zero_le_two
  obtain ⟨hreg_neg, hreg_pos⟩ :=
    (isRegularAtLevel_thresholds_iff T (u₀ := u₀)).mp ⟨hreg_min, hreg_max⟩
  obtain ⟨τ₀, hτ₀_pos, hloc⟩ := exists_local_unique_isSubdiffMildSolution
    hT hα hβ' hv₀_c1 hL'_v₀ hreg_neg hreg_pos
  obtain ⟨u, hu_glob, hu_zero, hu_Icc, -⟩ :=
    exists_globalLimitDensityMildSolution hT hα hβ hu₀_cont.aestronglyMeasurable hu₀_b
  have hu_cont_Ici : ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ) := by
    rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩; have ht₀_ge : 0 ≤ t₀ := ht₀
    obtain ⟨w, hw_m, hw_b, -, hu_duh⟩ :=
      (hu_glob (t₀ + 1) (by linarith)).exists_torusDuhamel hT hα hu₀_cont.aestronglyMeasurable hu₀_b
    have hg_m : Measurable (Function.uncurry fun s y ↦ β + (w s y + 1) / 2) :=
      measurable_const.add ((hw_m.add measurable_const).div_const 2)
    have hg_b : ∀ s ∈ Icc 0 (t₀ + 1), ∀ y, |β + (w s y + 1) / 2| ≤ β + 1 := fun s _ y ↦ by
      have hw := abs_le.mp (hw_b s y); exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hc : ContinuousOn (Function.uncurry u) (Icc 0 (t₀ + 1) ×ˢ univ) :=
      (continuousOn_torusDuhamel_Icc (lam := 2 * β + 1) (γ := 4 * α) (τ := t₀ + 1)
        (by linarith) (by positivity) hu₀_cont hg_m hg_b).congr
        (by rintro ⟨t, x⟩ ⟨ht, -⟩; exact hu_duh t ht x)
    have hnhds : Icc (0 : ℝ) (t₀ + 1) ×ˢ (univ : Set (UnitAddTorus (Fin d))) ∈
        𝓝[Ici 0 ×ˢ univ] (t₀, x₀) :=
      mem_nhdsWithin.mpr ⟨Iio (t₀ + 1) ×ˢ univ, isOpen_Iio.prod isOpen_univ,
        ⟨lt_add_one t₀, trivial⟩, fun p ⟨⟨ht_lt, _⟩, ⟨ht_ge, _⟩⟩ ↦ ⟨⟨ht_ge, ht_lt.le⟩, trivial⟩⟩
    exact (hc (t₀, x₀) ⟨⟨ht₀_ge, (lt_add_one t₀).le⟩, trivial⟩).mono_of_mem_nhdsWithin hnhds
  refine ⟨τ₀, u, hτ₀_pos, hu_glob, hu_zero, hu_Icc, hu_cont_Ici, fun {τ} hτ ↦ ?_⟩
  obtain ⟨-, hiff_v, huniq_v⟩ := hloc hτ
  have hiff_u {u' : ℝ → UnitAddTorus (Fin d) → ℝ} :
      IsLimitDensityMildSolution T α β τ u₀ u' ↔
        ContinuousOn (Function.uncurry u') (Ioc 0 τ ×ˢ univ) ∧
        (∃ M : ℝ, ∀ t ∈ Icc 0 τ, ∀ x, |u' t x| ≤ M) ∧
        ∀ t ∈ Icc 0 τ, ∀ x,
          u' t x = torusDuhamel (2 * β) (4 * α) u₀
            (fun s y ↦ β + schellingGInf T (u' s y)) t x := by
    constructor
    · intro hu'
      have hu'_cont := hu'.continuousOn_Ioc hT hα hβ' hu₀_cont.aestronglyMeasurable hu₀_abs
      have hu'_Icc : ∀ t ∈ Icc 0 τ, ∀ x, |u' t x| ≤ 1 := fun t ht x ↦ by
        have hm := hu'.mem_Icc hT hα hβ hu₀_b ht x
        exact abs_le.mpr ⟨by linarith [hm.1], hm.2⟩
      exact ⟨hu'_cont, ⟨1, hu'_Icc⟩,
        (limitDensity_eq_schellingGInf_torusDuhamel_iff T hα hu₀_cont.aestronglyMeasurable
          hu₀_abs hu'_cont hu'_Icc).mpr (hiff_v.mp hu').2⟩
    · rintro ⟨hu'_cont, ⟨M, hu'_M⟩, hu'_eq⟩
      have hv'_cont : ContinuousOn (Function.uncurry fun t x ↦ 2 * u' t x - 1)
          (Ioc 0 τ ×ˢ univ) :=
        ((continuousOn_const.mul hu'_cont).sub continuousOn_const).congr fun ⟨t, x⟩ _ ↦ rfl
      exact hiff_v.mpr ⟨hv'_cont, (limitDensity_eq_schellingGInf_torusDuhamel_iff T hα
        hu₀_cont.aestronglyMeasurable hu₀_abs hu'_cont hu'_M).mp hu'_eq⟩
  refine ⟨(hiff_u.mp (hu_glob τ hτ.1)).2.2, hiff_u, fun {u'} hu' t ht x ↦ ?_⟩
  linarith [huniq_v hu' (hu_glob τ hτ.1) t ht x]

end Papers.arxiv_2302_09866
