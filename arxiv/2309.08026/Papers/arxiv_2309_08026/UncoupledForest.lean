module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longmei Shu, Feng Fu, "Determinants of
   successful mitigation in coupled social-climate dynamics", arXiv:2309.08026 (v1),
   https://arxiv.org/abs/2309.08026v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08026.Defs
public import PaperLib.Analysis.ODE.AutonomousFlow
public import PaperLib.Analysis.ODE.GlobalRay
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Uncoupled Forest Dieback Model and Cubic Level-Set API

Formalizes the constant-growth forest dieback ODE Eq. `(forest)` and the core derivative,
concavity, and root-uniqueness API for `phiUncoupled Tv v = c` in Shu and Fu (2023),
`arXiv:2309.08026v1`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Shared scalar ODE invariance and clamped existence-uniqueness helpers:
  `nonneg_of_isGlobalODESolutionIci_mul_factor`, `le_one_of_isGlobalODESolutionIci_rhs_one_neg`,
  `existsUnique_ode_Icc_of_invariant`.
- Constant-growth ODE Eq. `(forest)`: `forestRhs_eq_zero_iff`, `forestEq_mem_Ioo`,
  `forestEq_strictMonoOn`, `hasDerivAt_forestRhs`, `deriv_forestRhs_zero`,
  `deriv_forestRhs_posEq`, `forestEq_fig1_low`, `forestEq_fig1_high`, `forestEq_robust_gt_two`,
  `forest_ode_invariant_Icc`, `existsUnique_forest_ode`, `forest_ode_tendsto_zero`,
  `forest_ode_tendsto_posEq`.
- Temperature-coupled cubic level-set API: `ambientTemp_sub_tOpt`, `forestGrowth_ambientTemp`,
  `hasDerivAt_phiUncoupled`, `deriv_phiUncoupled_eq`, `hasDerivAt_phiUncoupled_deriv`,
  `continuous_phiUncoupled`, `hasDerivAt_deriv_phiUncoupled`, `phiUncoupled_at_zero`,
  `phiUncoupled_at_one`, `phiUncoupled_gt_iff`, `strictConcaveOn_phiUncoupled`,
  `deriv_phiUncoupled_strictAntiOn`, `phiUncoupled_le_tangent`, `strictAntiOn_phiUncoupled_Tv`,
  `phiUncoupled_lt_of_le_low_thresh`, `phiUncoupled_lt_of_lt_low_thresh`,
  `phiUncoupled_sign_of_gt`, `phiUncoupled_unique_root_of_gt`.
-/

public section

namespace Papers.arxiv_2309_08026

open Real Set Filter
open scoped Topology

/-! ### Shared Scalar ODE Invariance and Clamped Existence-Uniqueness Helpers -/

/-- Forward nonnegativity on `[0, ∞)` for a global ODE solution whose RHS factors as
`w * factor w` with `factor` continuous. -/
theorem nonneg_of_isGlobalODESolutionIci_mul_factor
    (factor : ℝ → ℝ) (hfac : Continuous factor)
    {v : ℝ → ℝ} {v₀ : ℝ} (hv0 : 0 ≤ v₀)
    (hv : ODE.IsGlobalODESolutionIci (fun _ w ↦ w * factor w) v₀ v) :
    ∀ t ∈ Ici (0 : ℝ), 0 ≤ v t := by
  intro t ht
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hfac.comp_continuousOn (hv.continuousOn_Icc (t + 1)))
  let y : ℝ → ℝ := fun s ↦ -v s * Real.exp (-K * s)
  have hy_cont : ContinuousOn y (Ico (0 : ℝ) (t + 1)) :=
    ((hv.continuousOn.mono Ico_subset_Ici_self).neg).mul
      (Continuous.continuousOn (by fun_prop))
  have hy_deriv : ∀ s ∈ Ico (0 : ℝ) (t + 1),
      HasDerivWithinAt y (y s * (factor (v s) - K)) (Ici s) s := fun s hs ↦ by
    have hv_s : HasDerivWithinAt v (v s * factor (v s)) (Ici s) s :=
      hv.hasDerivWithinAt_Ici hs.1
    have he_s : HasDerivAt (fun r ↦ Real.exp (-K * r)) (-K * Real.exp (-K * s)) s := by
      have hlin : HasDerivAt (fun r ↦ -K * r) (-K) s := by
        simpa using (hasDerivAt_id s).const_mul (-K)
      simpa [mul_comm] using hlin.exp
    have hmul := (hv_s.neg).mul he_s.hasDerivWithinAt
    convert hmul using 1
    dsimp [y]
    ring
  have hy0 : y 0 ≤ 0 := by
    dsimp [y]
    rw [hv.apply_zero, mul_zero, Real.exp_zero, mul_one]
    exact neg_nonpos.mpr hv0
  have hdec : ∀ s ∈ Ico (0 : ℝ) (t + 1), 0 < y s → y s * (factor (v s) - K) ≤ 0 :=
    fun s hs hpos ↦ by
      have hleK : factor (v s) ≤ K :=
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hK s (Ico_subset_Icc_self hs))
      exact mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr hleK)
  have hyt : y t ≤ 0 :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt hy_cont hy_deriv hy0 hdec t ⟨ht, by linarith⟩
  have hexp : 0 < Real.exp (-K * t) := Real.exp_pos _
  dsimp [y] at hyt
  nlinarith

/-- Upper invariance `v t ≤ 1` on `[0, ∞)` for a global ODE solution when `f 1 < 0`. -/
theorem le_one_of_isGlobalODESolutionIci_rhs_one_neg
    (f : ℝ → ℝ) (hf1 : f 1 < 0)
    {v : ℝ → ℝ} {v₀ : ℝ} (hv0 : v₀ ≤ 1)
    (hv : ODE.IsGlobalODESolutionIci (fun _ ↦ f) v₀ v) :
    ∀ t ∈ Ici (0 : ℝ), v t ≤ 1 := by
  intro t ht
  by_contra hnot
  have hvt : 1 < v t := not_le.mp hnot
  let S : Set ℝ := {s ∈ Icc (0 : ℝ) t | v s ≤ 1}
  have hS_closed : IsClosed S :=
    (hv.continuousOn_Icc t).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht⟩, by rw [hv.apply_zero]; exact hv0⟩
  have hSbdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  let tstar : ℝ := sSup S
  have htstar_mem : tstar ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hSbdd
  have htstar_lt : tstar < t :=
    lt_of_le_of_ne htstar_mem.1.2 (fun h ↦ by linarith [h ▸ htstar_mem.2])
  have hgt_after : ∀ s ∈ Ioc tstar t, 1 < v s := fun s hs ↦ by
    by_contra hle
    exact (not_le_of_gt hs.1)
      (le_csSup hSbdd ⟨⟨htstar_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hle⟩)
  have htend_val : Tendsto v (𝓝[>] tstar) (𝓝 (v tstar)) :=
    (hv.continuousOn tstar htstar_mem.1.1).mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT htstar_lt)
        fun s hs ↦ htstar_mem.1.1.trans hs.1.le))
  have hge_one : 1 ≤ v tstar :=
    ge_of_tendsto htend_val (mem_of_superset (Ioo_mem_nhdsGT htstar_lt)
      fun s hs ↦ (hgt_after s ⟨hs.1, hs.2.le⟩).le)
  have hvtstar_eq : v tstar = 1 := le_antisymm htstar_mem.2 hge_one
  have hd : HasDerivWithinAt v (f 1) (Ioi tstar) tstar := by
    rw [← hvtstar_eq]
    exact (hv.hasDerivWithinAt_Ici htstar_mem.1.1).mono Ioi_subset_Ici_self
  have hslope : Tendsto (slope v tstar) (𝓝[>] tstar) (𝓝 (f 1)) := by
    have hs := hasDerivWithinAt_iff_tendsto_slope.mp hd
    rwa [sdiff_eq_left.mpr (by simp)] at hs
  obtain ⟨s, hs_neg, hs_Ioo⟩ :=
    ((hslope.eventually (Iio_mem_nhds hf1)).and (Ioo_mem_nhdsGT htstar_lt)).exists
  have hvs_gt : 1 < v s := hgt_after s ⟨hs_Ioo.1, hs_Ioo.2.le⟩
  have hslope_pos : 0 < slope v tstar s := by
    rw [slope_def_field, hvtstar_eq]
    exact div_pos (sub_pos.mpr hvs_gt) (sub_pos.mpr hs_Ioo.1)
  linarith

private theorem lipschitz_clamped_of_hasDerivAt (f f' : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ x ∈ Icc (0 : ℝ) 1, |f' x| ≤ K) :
    ∀ u w : ℝ,
      ‖f (projIcc (0 : ℝ) 1 zero_le_one u : ℝ) -
        f (projIcc (0 : ℝ) 1 zero_le_one w : ℝ)‖ ≤ K * ‖u - w‖ := by
  intro u w
  let u' : ℝ := (projIcc (0 : ℝ) 1 zero_le_one u : ℝ)
  let w' : ℝ := (projIcc (0 : ℝ) 1 zero_le_one w : ℝ)
  have hu' : u' ∈ Icc (0 : ℝ) 1 := (projIcc (0 : ℝ) 1 zero_le_one u).2
  have hw' : w' ∈ Icc (0 : ℝ) 1 := (projIcc (0 : ℝ) 1 zero_le_one w).2
  have hproj : |u' - w'| ≤ |u - w| := by
    rw [← Real.dist_eq u' w', ← Real.dist_eq u w]
    simpa [u', w', Subtype.dist_eq] using
      (LipschitzWith.projIcc (a := (0 : ℝ)) (b := 1) zero_le_one).dist_le_mul u w
  have hdiff : |f u' - f w'| ≤ K * |u' - w'| := by
    rcases lt_trichotomy u' w' with hlt | heq | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ hf x)
      have hcIcc : c ∈ Icc (0 : ℝ) 1 := ⟨hu'.1.trans hc.1.le, hc.2.le.trans hw'.2⟩
      have hsub : f w' - f u' = f' c * (w' - u') := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      rw [abs_sub_comm, hsub, abs_mul, abs_sub_comm w' u']
      exact mul_le_mul_of_nonneg_right (hbound c hcIcc) (abs_nonneg _)
    · simp [heq]
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt
        (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ hf x)
      have hcIcc : c ∈ Icc (0 : ℝ) 1 := ⟨hw'.1.trans hc.1.le, hc.2.le.trans hu'.2⟩
      have hsub : f u' - f w' = f' c * (u' - w') := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
      rw [hsub, abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound c hcIcc) (abs_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact hdiff.trans (mul_le_mul_of_nonneg_left hproj hK)

/-- Global existence, uniqueness, and `[0, 1]` invariance of solutions to an autonomous scalar
ODE on `[0, ∞)` from `C¹` regularity and forward invariance of `[0, 1]`. -/
theorem existsUnique_ode_Icc_of_invariant (f f' : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf'_cont : Continuous f')
    (hf0 : f 0 = 0) (hf1 : f 1 ≤ 0)
    (hinv : ∀ v₀ ∈ Icc (0 : ℝ) 1, ∀ v : ℝ → ℝ,
      ODE.IsGlobalODESolutionIci (fun _ ↦ f) v₀ v → ∀ t ∈ Ici (0 : ℝ), v t ∈ Icc (0 : ℝ) 1)
    {v₀ : ℝ} (hv0 : v₀ ∈ Icc (0 : ℝ) 1) :
    ∃ v : ℝ → ℝ,
      ODE.IsGlobalODESolutionIci (fun _ ↦ f) v₀ v ∧
      (∀ t ∈ Ici (0 : ℝ), v t ∈ Icc (0 : ℝ) 1) ∧
      ∀ w : ℝ → ℝ, ODE.IsGlobalODESolutionIci (fun _ ↦ f) v₀ w → EqOn w v (Ici 0) := by
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'_cont.continuousOn
  let K : ℝ := max K₀ 0
  have hK : 0 ≤ K := le_max_right _ _
  let fc : ℝ → ℝ := fun w ↦ f (projIcc (0 : ℝ) 1 zero_le_one w : ℝ)
  have hlip : ∀ t ∈ Ici (0 : ℝ), ∀ u w : ℝ, ‖fc u - fc w‖ ≤ K * ‖u - w‖ := fun _ _ u w ↦
    lipschitz_clamped_of_hasDerivAt f f' hf K hK (fun x hx ↦ by
      have hnx : |f' x| ≤ K₀ := by simpa [Real.norm_eq_abs] using hK₀ x hx
      exact hnx.trans (le_max_left K₀ 0)) u w
  obtain ⟨v, hv_sol, hv_uniq⟩ := ODE.existsUnique_isGlobalODESolutionIci
    (f := fun _ ↦ fc) (L := fun _ ↦ K) continuousOn_const (fun _ ↦ continuousOn_const) hlip v₀
  have hv_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ v t := by
    intro t ht
    have hneg : -v t ≤ 0 := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (hv_sol.continuousOn.neg)
      (fun s hs ↦ (hv_sol.hasDerivWithinAt_Ici hs).neg)
      (by change -v 0 ≤ 0; rw [hv_sol.apply_zero]; exact neg_nonpos.mpr hv0.1)
      (fun s _ hgt ↦ by
        change 0 < -v s at hgt
        have hle0 : v s ≤ 0 := by linarith
        have hfc0 : fc (v s) = 0 := by
          dsimp [fc]
          rw [projIcc_eq_zero.mpr hle0]
          exact hf0
        change -fc (v s) ≤ 0
        rw [hfc0, neg_zero])
      t ht
    linarith
  have hv_le1 : ∀ t ∈ Ici (0 : ℝ), v t ≤ 1 := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
    hv_sol.continuousOn
    (fun s hs ↦ hv_sol.hasDerivWithinAt_Ici hs)
    (by rw [hv_sol.apply_zero]; exact hv0.2)
    (fun s _ hgt ↦ by
      have hfc1 : fc (v s) = f 1 := by
        dsimp [fc]
        rw [projIcc_eq_one.mpr hgt.le]
        rfl
      rw [hfc1]
      exact hf1)
  have hv_Icc : ∀ t ∈ Ici (0 : ℝ), v t ∈ Icc (0 : ℝ) 1 := fun t ht ↦ ⟨hv_nonneg t ht, hv_le1 t ht⟩
  have hv_unclamped : ODE.IsGlobalODESolutionIci (fun _ ↦ f) v₀ v := by
    refine ⟨hv_sol.continuousOn, hv_sol.apply_zero, fun t ht ↦ ?_⟩
    have hproj_eq : fc (v t) = f (v t) := by
      dsimp [fc]
      exact congrArg f (congrArg Subtype.val (projIcc_of_mem zero_le_one (hv_Icc t ht)))
    dsimp only
    rw [← hproj_eq]
    exact hv_sol.hasDerivWithinAt ht
  refine ⟨v, hv_unclamped, hv_Icc, fun w hw ↦ ?_⟩
  have hw_Icc : ∀ t ∈ Ici (0 : ℝ), w t ∈ Icc (0 : ℝ) 1 := hinv v₀ hv0 w hw
  have hw_clamped : ODE.IsGlobalODESolutionIci (fun _ ↦ fc) v₀ w := by
    refine ⟨hw.continuousOn, hw.apply_zero, fun t ht ↦ ?_⟩
    have hproj_eq : f (w t) = fc (w t) := by
      dsimp [fc]
      exact (congrArg f (congrArg Subtype.val
        (projIcc_of_mem zero_le_one (hw_Icc t ht)))).symm
    dsimp only
    rw [← hproj_eq]
    exact hw.hasDerivWithinAt ht
  exact hv_uniq w hw_clamped

/-! ### 1. Constant-Growth Forest Dieback ODE -/

/-- Equilibria of `forestRhs g gamma v` when `g ≠ 0`: `v = 0` or `v = 1 - gamma / g`. -/
theorem forestRhs_eq_zero_iff (g gamma v : ℝ) (hg : g ≠ 0) :
    forestRhs g gamma v = 0 ↔ v = 0 ∨ v = 1 - gamma / g := by
  rw [forestRhs_apply]
  have hfac : g * v * (1 - v) - gamma * v = v * (g * (1 - v) - gamma) := by ring
  rw [hfac, mul_eq_zero]
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · right
      have h1 : g * (1 - v) = gamma := sub_eq_zero.mp h
      field_simp at h1 ⊢
      linarith
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · right
      field_simp
      ring

/-- For `0 < gamma < g`, the positive equilibrium `1 - gamma / g` lies strictly in `(0, 1)`. -/
theorem forestEq_mem_Ioo {g gamma : ℝ} (hgam : 0 < gamma) (hg : gamma < g) :
    1 - gamma / g ∈ Ioo (0 : ℝ) 1 := by
  have hgpos : 0 < g := hgam.trans hg
  exact ⟨sub_pos.mpr ((div_lt_one hgpos).mpr hg), sub_lt_self 1 (div_pos hgam hgpos)⟩

/-- For `gamma > 0`, the positive equilibrium `g ↦ 1 - gamma / g` is strictly increasing on
`g > 0`. -/
theorem forestEq_strictMonoOn {gamma : ℝ} (hgam : 0 < gamma) :
    StrictMonoOn (fun g ↦ 1 - gamma / g) (Ioi 0) := fun _ hg₁ _ _ hlt ↦
  sub_lt_sub_left (div_lt_div_of_pos_left hgam hg₁ hlt) 1

/-- Derivative of `forestRhs g gamma` with respect to `v`. -/
theorem hasDerivAt_forestRhs (g gamma v : ℝ) :
    HasDerivAt (forestRhs g gamma) (g * (1 - 2 * v) - gamma) v := by
  have hfn : forestRhs g gamma = fun w ↦ g * w * (1 - w) - gamma * w := by
    ext w
    exact forestRhs_apply g gamma w
  rw [hfn]
  have hd : HasDerivAt (fun w : ℝ ↦ g * w * (1 - w) - gamma * w)
      ((g * 1 * (1 - v) + g * v * (0 - 1)) - gamma * 1) v :=
    (((hasDerivAt_id v).const_mul g).fun_mul
      ((hasDerivAt_const v 1).fun_sub (hasDerivAt_id v))).fun_sub
      ((hasDerivAt_id v).const_mul gamma)
  convert hd using 1
  ring

/-- Derivative of `forestRhs g gamma` at the bare-soil equilibrium `v = 0`. -/
theorem deriv_forestRhs_zero (g gamma : ℝ) : deriv (forestRhs g gamma) 0 = g - gamma := by
  rw [(hasDerivAt_forestRhs g gamma 0).deriv]
  ring

/-- Derivative of `forestRhs g gamma` at the positive equilibrium `v = 1 - gamma / g`. -/
theorem deriv_forestRhs_posEq {g gamma : ℝ} (hg : g ≠ 0) :
    deriv (forestRhs g gamma) (1 - gamma / g) = gamma - g := by
  rw [(hasDerivAt_forestRhs g gamma (1 - gamma / g)).deriv]
  field_simp
  ring

/-- Figure 1(a): when `g = 0.3` and `gamma = 0.2`, the positive equilibrium is `v = 1 / 3`. -/
theorem forestEq_fig1_low :
    forestRhs (3 / 10) gammaParam (1 / 3) = 0 ∧
      ∀ v, forestRhs (3 / 10) gammaParam v = 0 ↔ v = 0 ∨ v = 1 / 3 := by
  have hiff : ∀ v, forestRhs (3 / 10) gammaParam v = 0 ↔ v = 0 ∨ v = 1 / 3 := by
    intro v
    rw [forestRhs_eq_zero_iff (3 / 10) gammaParam v (by norm_num), gammaParam_def]
    norm_num
  exact ⟨(hiff (1 / 3)).mpr (Or.inr rfl), hiff⟩

/-- Figure 1(b): when `g = 1.2` and `gamma = 0.2`, the positive equilibrium is `v = 5 / 6`. -/
theorem forestEq_fig1_high :
    forestRhs (6 / 5) gammaParam (5 / 6) = 0 ∧
      ∀ v, forestRhs (6 / 5) gammaParam v = 0 ↔ v = 0 ∨ v = 5 / 6 := by
  have hiff : ∀ v, forestRhs (6 / 5) gammaParam v = 0 ↔ v = 0 ∨ v = 5 / 6 := by
    intro v
    rw [forestRhs_eq_zero_iff (6 / 5) gammaParam v (by norm_num), gammaParam_def]
    norm_num
  exact ⟨(hiff (5 / 6)).mpr (Or.inr rfl), hiff⟩

/-- Figure 1(c): when `g > 2` and `gamma = 0.2`, the positive equilibrium exceeds `0.9` and is
linearly stable with eigenvalue `< -1.8`. -/
theorem forestEq_robust_gt_two {g : ℝ} (hg : 2 < g) :
    9 / 10 < 1 - gammaParam / g ∧
      deriv (forestRhs g gammaParam) (1 - gammaParam / g) < -(9 / 5) := by
  have hgam : gammaParam = (1 / 5 : ℝ) := gammaParam_def
  have h1 : (1 / 5 : ℝ) / g < 1 / 10 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have h2 : deriv (forestRhs g gammaParam) (1 - gammaParam / g) = gammaParam - g :=
    deriv_forestRhs_posEq (by linarith)
  rw [h2, hgam]
  exact ⟨by linarith, by linarith⟩

/-- Forward invariance of `[0, 1]` for any global forward solution of the constant-growth
forest dieback ODE with `gamma ≥ 0`. -/
theorem forest_ode_invariant_Icc {g gamma : ℝ} (hgam : 0 ≤ gamma)
    {v : ℝ → ℝ} {v₀ : ℝ} (hv0 : v₀ ∈ Icc (0 : ℝ) 1)
    (hv : ODE.IsGlobalODESolutionIci (fun _ ↦ forestRhs g gamma) v₀ v) :
    ∀ t ∈ Ici (0 : ℝ), v t ∈ Icc (0 : ℝ) 1 := by
  have hv_rew : ODE.IsGlobalODESolutionIci (fun _ w ↦ w * (g * (1 - w) - gamma)) v₀ v := by
    refine ⟨hv.continuousOn, hv.apply_zero, fun s hs ↦ ?_⟩
    have heq : (fun w ↦ w * (g * (1 - w) - gamma)) = forestRhs g gamma := by
      ext w; rw [forestRhs_apply]; ring
    rw [heq]
    exact hv.hasDerivWithinAt hs
  have hnonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ v t :=
    nonneg_of_isGlobalODESolutionIci_mul_factor (fun w ↦ g * (1 - w) - gamma)
      (by fun_prop) hv0.1 hv_rew
  have hle1 : ∀ t ∈ Ici (0 : ℝ), v t ≤ 1 := by
    intro t ht
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((by fun_prop : Continuous fun w ↦ -g * w - gamma).comp_continuousOn
        (hv.continuousOn_Icc (t + 1)))
    let y : ℝ → ℝ := fun s ↦ (v s - 1) * Real.exp (-K * s)
    have hy_cont : ContinuousOn y (Ico (0 : ℝ) (t + 1)) :=
      ((hv.continuousOn.mono Ico_subset_Ici_self).sub continuousOn_const).mul
        (Continuous.continuousOn (by fun_prop))
    have hy_deriv : ∀ s ∈ Ico (0 : ℝ) (t + 1),
        HasDerivWithinAt y
          (y s * (-g * v s - gamma - K) - gamma * Real.exp (-K * s)) (Ici s) s :=
      fun s hs ↦ by
        have hv_s : HasDerivWithinAt (fun r ↦ v r - 1) (forestRhs g gamma (v s)) (Ici s) s :=
          (hv.hasDerivWithinAt_Ici hs.1).sub_const 1
        have he_s : HasDerivAt (fun r ↦ Real.exp (-K * r)) (-K * Real.exp (-K * s)) s := by
          have hlin : HasDerivAt (fun r ↦ -K * r) (-K) s := by
            simpa using (hasDerivAt_id s).const_mul (-K)
          simpa [mul_comm] using hlin.exp
        have hmul := hv_s.mul he_s.hasDerivWithinAt
        convert hmul using 1
        dsimp [y]
        rw [forestRhs_apply]
        ring
    have hy0 : y 0 ≤ 0 := by
      dsimp [y]
      rw [hv.apply_zero, mul_zero, Real.exp_zero, mul_one]
      exact sub_nonpos.mpr hv0.2
    have hdec : ∀ s ∈ Ico (0 : ℝ) (t + 1),
        0 < y s → y s * (-g * v s - gamma - K) - gamma * Real.exp (-K * s) ≤ 0 :=
      fun s hs hpos ↦ by
        have hleK : -g * v s - gamma ≤ K := (le_abs_self _).trans
          (by simpa [Real.norm_eq_abs] using hK s (Ico_subset_Icc_self hs))
        have h1 : y s * (-g * v s - gamma - K) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr hleK)
        have h2 : 0 ≤ gamma * Real.exp (-K * s) := mul_nonneg hgam (Real.exp_pos _).le
        linarith
    have hyt : y t ≤ 0 :=
      ODE.le_of_hasDerivWithinAt_nonpos_of_gt hy_cont hy_deriv hy0 hdec t ⟨ht, by linarith⟩
    have hexp : 0 < Real.exp (-K * t) := Real.exp_pos _
    dsimp [y] at hyt
    nlinarith
  exact fun t ht ↦ ⟨hnonneg t ht, hle1 t ht⟩

/-- Global existence, uniqueness, and `[0, 1]` invariance of solutions to the constant-growth
forest dieback ODE on `[0, ∞)` for any growth rate `g` and `gamma ≥ 0`. -/
theorem existsUnique_forest_ode {g gamma v₀ : ℝ} (hgam : 0 ≤ gamma)
    (hv0 : v₀ ∈ Icc (0 : ℝ) 1) :
    ∃ v : ℝ → ℝ,
      ODE.IsGlobalODESolutionIci (fun _ ↦ forestRhs g gamma) v₀ v ∧
      (∀ t ∈ Ici (0 : ℝ), v t ∈ Icc (0 : ℝ) 1) ∧
      ∀ w : ℝ → ℝ, ODE.IsGlobalODESolutionIci (fun _ ↦ forestRhs g gamma) v₀ w →
        EqOn w v (Ici 0) :=
  existsUnique_ode_Icc_of_invariant (forestRhs g gamma) (fun v ↦ g * (1 - 2 * v) - gamma)
    (hasDerivAt_forestRhs g gamma) (by fun_prop)
    (by rw [forestRhs_apply]; ring)
    (by rw [forestRhs_apply]; linarith)
    (fun _ hw0 w hw ↦ forest_ode_invariant_Icc hgam hw0 hw) hv0

/-- Extinction regime for the constant-growth forest ODE: when `0 ≤ g ≤ gamma` and `0 < gamma`,
every solution starting in `[0, 1]` converges to `0` as `t → ∞`. -/
theorem forest_ode_tendsto_zero {g gamma v₀ : ℝ} (hg : 0 ≤ g) (hgam : 0 < gamma)
    (hgle : g ≤ gamma) (hv0 : v₀ ∈ Icc (0 : ℝ) 1) {v : ℝ → ℝ}
    (hv : ODE.IsGlobalODESolutionIci (fun _ ↦ forestRhs g gamma) v₀ v) :
    Tendsto v atTop (nhds 0) := by
  have hIcc := forest_ode_invariant_Icc hgam.le hv0 hv
  have hanti : AntitoneOn v (Ici (0 : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ forestRhs g gamma (v t))
      (convex_Ici 0) hv.continuousOn
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht ⊢
      exact (hv.hasDerivAt ht).hasDerivWithinAt
    · rw [interior_Ici] at ht
      have ht0 : 0 ≤ v t := (hIcc t ht.le).1
      have ht1 : v t ≤ 1 := (hIcc t ht.le).2
      rw [forestRhs_apply]
      have hfac : g * (1 - v t) - gamma ≤ 0 := by nlinarith
      nlinarith
  let L : ℝ := sInf (v '' Ici (0 : ℝ))
  have hne : (v '' Ici (0 : ℝ)).Nonempty := ⟨v 0, 0, le_rfl, rfl⟩
  have hbdd : BddBelow (v '' Ici (0 : ℝ)) := ⟨0, by rintro y ⟨t, ht, rfl⟩; exact (hIcc t ht).1⟩
  have hL_nonneg : 0 ≤ L := le_csInf hne (by rintro y ⟨t, ht, rfl⟩; exact (hIcc t ht).1)
  have hle_v : ∀ t ∈ Ici (0 : ℝ), L ≤ v t := fun t ht ↦ csInf_le hbdd ⟨t, ht, rfl⟩
  have htendL : Tendsto v atTop (nhds L) := by
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact ha.trans_le (hle_v t ht)
    · obtain ⟨y, ⟨t₀, ht₀, rfl⟩, hyb⟩ := exists_lt_of_csInf_lt hne hb
      filter_upwards [eventually_ge_atTop t₀] with t htt₀
      exact (hanti ht₀ (ht₀.trans htt₀) htt₀).trans_lt hyb
  have hL_zero : L = 0 := by
    by_contra hne0
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hne0)
    let c : ℝ := gamma - g * (1 - L)
    have hc_pos : 0 < c := by
      dsimp [c]
      rcases eq_or_lt_of_le hg with rfl | hgpos
      · linarith
      · have : 0 < g * L := mul_pos hgpos hL_pos
        linarith
    have hdec : AntitoneOn (fun s ↦ v s + L * c * s) (Ici (0 : ℝ)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun s ↦ forestRhs g gamma (v s) + L * c) (convex_Ici 0)
        (hv.continuousOn.add (Continuous.continuousOn (by fun_prop)))
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Ici] at hs ⊢
        have hd1 : HasDerivWithinAt v (forestRhs g gamma (v s)) (Ioi 0) s :=
          (hv.hasDerivAt hs).hasDerivWithinAt
        have hd2 : HasDerivWithinAt (fun r ↦ L * c * r) (L * c) (Ioi 0) s := by
          simpa using ((hasDerivAt_id s).const_mul (L * c)).hasDerivWithinAt
        exact hd1.fun_add hd2
      · rw [interior_Ici] at hs
        have hLs : L ≤ v s := hle_v s hs.le
        have hle1 : v s ≤ 1 := (hIcc s hs.le).2
        have h1 : g * (1 - v s) - gamma ≤ -c := by dsimp [c]; nlinarith
        have h2 : forestRhs g gamma (v s) ≤ -c * v s := by rw [forestRhs_apply]; nlinarith
        have h3 : -c * v s ≤ -c * L := mul_le_mul_of_nonpos_left hLs (neg_nonpos.mpr hc_pos.le)
        linarith
    let T : ℝ := (v₀ + 1) / (L * c)
    have hLc_pos : 0 < L * c := mul_pos hL_pos hc_pos
    have hT_nonneg : 0 ≤ T := div_nonneg (by linarith [hv0.1]) hLc_pos.le
    have hT_le := hdec le_rfl hT_nonneg hT_nonneg
    dsimp only at hT_le
    have hLcT : L * c * T = v₀ + 1 := by dsimp [T]; field_simp
    have hvT_nonneg : 0 ≤ v T := (hIcc T hT_nonneg).1
    rw [hv.apply_zero, mul_zero, add_zero, hLcT] at hT_le
    linarith
  rwa [hL_zero] at htendL

/-- Persistence regime for the constant-growth forest ODE: when `0 < gamma < g`, every solution
starting in `(0, 1]` remains in `(0, 1]` for all `t ≥ 0` and converges to the positive equilibrium
`1 - gamma / g` as `t → ∞`. -/
theorem forest_ode_tendsto_posEq {g gamma v₀ : ℝ} (hgam : 0 < gamma) (hg : gamma < g)
    (hv0 : v₀ ∈ Ioc (0 : ℝ) 1) {v : ℝ → ℝ}
    (hv : ODE.IsGlobalODESolutionIci (fun _ ↦ forestRhs g gamma) v₀ v) :
    (∀ t ∈ Ici (0 : ℝ), v t ∈ Ioo (0 : ℝ) 1 ∨ v t = 1) ∧
      Tendsto v atTop (nhds (1 - gamma / g)) := by
  have hIcc := forest_ode_invariant_Icc hgam.le ⟨hv0.1.le, hv0.2⟩ hv
  have hg_pos : 0 < g := hgam.trans hg
  let v_star : ℝ := 1 - gamma / g
  have hvstar_pos : 0 < v_star := (forestEq_mem_Ioo hgam hg).1
  let m : ℝ := min v₀ v_star
  have hm_pos : 0 < m := lt_min hv0.1 hvstar_pos
  have hv_ge_m : ∀ t ∈ Ici (0 : ℝ), m ≤ v t := by
    intro t ht
    have hneg : -v t ≤ -m := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      hv.continuousOn.neg
      (fun s hs ↦ (hv.hasDerivWithinAt_Ici hs).neg)
      (by change -v 0 ≤ -m; rw [hv.apply_zero]; exact neg_le_neg (min_le_left _ _))
      (fun s hs hgt ↦ by
        change -m < -v s at hgt
        have hlt_star : v s < v_star := by linarith [min_le_right v₀ v_star]
        have hpos_s : 0 ≤ v s := (hIcc s hs).1
        have hvstar_eq : g * (1 - v_star) - gamma = 0 := by
          dsimp [v_star]; field_simp; ring
        have hfac : 0 ≤ g * (1 - v s) - gamma := by nlinarith
        change -forestRhs g gamma (v s) ≤ 0
        rw [forestRhs_apply]
        nlinarith)
      t ht
    linarith
  have hmem : ∀ t ∈ Ici (0 : ℝ), v t ∈ Ioo (0 : ℝ) 1 ∨ v t = 1 := fun t ht ↦ by
    have hpos : 0 < v t := hm_pos.trans_le (hv_ge_m t ht)
    rcases (hIcc t ht).2.lt_or_eq with hlt | heq
    · exact Or.inl ⟨hpos, hlt⟩
    · exact Or.inr heq
  let E : ℝ → ℝ := fun s ↦ Real.exp (2 * g * m * s) * (v s - v_star) ^ 2
  have hE_anti : AntitoneOn E (Ici (0 : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun s ↦ 2 * g * m * Real.exp (2 * g * m * s) * (v s - v_star) ^ 2 +
        Real.exp (2 * g * m * s) * (2 * (v s - v_star) * forestRhs g gamma (v s)))
      (convex_Ici 0)
      ((Continuous.continuousOn (by fun_prop)).mul
        ((hv.continuousOn.sub continuousOn_const).pow 2))
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Ici] at hs ⊢
      have he : HasDerivWithinAt (fun r ↦ Real.exp (2 * g * m * r))
          (2 * g * m * Real.exp (2 * g * m * s)) (Ioi 0) s := by
        have hlin : HasDerivAt (fun r ↦ 2 * g * m * r) (2 * g * m) s := by
          simpa using (hasDerivAt_id s).const_mul (2 * g * m)
        simpa [mul_comm] using hlin.exp.hasDerivWithinAt
      have hv_s : HasDerivWithinAt (fun r ↦ (v r - v_star) ^ 2)
          (2 * (v s - v_star) * forestRhs g gamma (v s)) (Ioi 0) s := by
        have h1 : HasDerivAt (fun r ↦ v r - v_star) (forestRhs g gamma (v s)) s :=
          (hv.hasDerivAt hs).sub_const v_star
        simpa [mul_comm, mul_assoc] using (h1.fun_pow 2).hasDerivWithinAt
      have hmul := he.fun_mul hv_s
      convert hmul using 1
    · rw [interior_Ici] at hs
      have hms : m ≤ v s := hv_ge_m s hs.le
      have hfac : forestRhs g gamma (v s) = -g * v s * (v s - v_star) := by
        rw [forestRhs_apply]; dsimp [v_star]; field_simp; ring
      have hder : 2 * g * m * Real.exp (2 * g * m * s) * (v s - v_star) ^ 2 +
          Real.exp (2 * g * m * s) * (2 * (v s - v_star) * forestRhs g gamma (v s)) =
          2 * g * Real.exp (2 * g * m * s) * (v s - v_star) ^ 2 * (m - v s) := by
        rw [hfac]; ring
      rw [hder]
      have h1 : 0 ≤ 2 * g * Real.exp (2 * g * m * s) * (v s - v_star) ^ 2 := by positivity
      exact mul_nonpos_of_nonneg_of_nonpos h1 (sub_nonpos.mpr hms)
  have hE_bound : ∀ t ∈ Ici (0 : ℝ), (v t - v_star) ^ 2 ≤ (v₀ - v_star) ^ 2 *
      Real.exp (-(2 * g * m) * t) := fun t ht ↦ by
    have hle := hE_anti le_rfl ht ht
    dsimp [E] at hle
    rw [hv.apply_zero, mul_zero, Real.exp_zero, one_mul] at hle
    have hexp_pos : 0 < Real.exp (2 * g * m * t) := Real.exp_pos _
    rw [neg_mul, Real.exp_neg]
    calc (v t - v_star) ^ 2
        = Real.exp (2 * g * m * t) * (v t - v_star) ^ 2 * (Real.exp (2 * g * m * t))⁻¹ := by
          field_simp
      _ ≤ (v₀ - v_star) ^ 2 * (Real.exp (2 * g * m * t))⁻¹ := by gcongr
  have htend_sq : Tendsto (fun t ↦ (v t - v_star) ^ 2) atTop (nhds 0) := by
    have hrate : 0 < 2 * g * m := by positivity
    have hexp_tend : Tendsto (fun t ↦ (v₀ - v_star) ^ 2 * Real.exp (-(2 * g * m) * t))
        atTop (nhds ((v₀ - v_star) ^ 2 * 0)) := by
      refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
      exact tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate)
    rw [mul_zero] at hexp_tend
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tend
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (eventually_ge_atTop (0 : ℝ) |>.mono hE_bound)
  have htend_abs : Tendsto (fun t ↦ |v t - v_star|) atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htend_sq
    rw [Real.sqrt_zero] at hsqrt
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using hsqrt
  exact ⟨hmem, tendsto_iff_norm_sub_tendsto_zero.mpr
    (by simpa [Real.norm_eq_abs] using htend_abs)⟩

/-! ### 2. Cubic Level-Set API for `phiUncoupled` -/

/-- Relative temperature `T(v) - T_{opt} = T_v - 23 - 5 v`. -/
theorem ambientTemp_sub_tOpt (Tv v : ℝ) : ambientTemp Tv v - tOptParam = Tv - 23 - 5 * v := by
  rw [ambientTemp_apply, tOptParam_def, bareDiffParam_def]
  ring

/-- Forest growth rate evaluated at `ambientTemp Tv v`. -/
theorem forestGrowth_ambientTemp (Tv v : ℝ) :
    forestGrowth (ambientTemp Tv v) = 2 * (1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * v) ^ 2) := by
  rw [forestGrowth_apply, g0Param_def, betaParam_def, ambientTemp_sub_tOpt]
  ring

/-- First derivative of `v ↦ phiUncoupled Tv v`. -/
theorem hasDerivAt_phiUncoupled (Tv v : ℝ) :
    HasDerivAt (phiUncoupled Tv)
      (-(1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * v) ^ 2) +
        (1 / 10 : ℝ) * (1 - v) * (Tv - 23 - 5 * v)) v := by
  have hfn : phiUncoupled Tv = fun w ↦ (1 - w) * (1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * w) ^ 2) := by
    ext w
    exact phiUncoupled_apply Tv w
  rw [hfn]
  have h1 : HasDerivAt (fun w ↦ 1 - w) (0 - 1) v :=
    (hasDerivAt_const v 1).fun_sub (hasDerivAt_id v)
  have hlin : HasDerivAt (fun w ↦ Tv - 23 - 5 * w) (0 - 5 * 1) v :=
    (hasDerivAt_const v (Tv - 23)).fun_sub ((hasDerivAt_id v).const_mul 5)
  have h2 : HasDerivAt (fun w ↦ 1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * w) ^ 2)
      (0 - (1 / 100 : ℝ) * (↑2 * (Tv - 23 - 5 * v) ^ (2 - 1) * (0 - 5 * 1))) v :=
    (hasDerivAt_const v 1).fun_sub ((hlin.fun_pow 2).const_mul (1 / 100 : ℝ))
  convert h1.fun_mul h2 using 1
  norm_num
  ring

/-- Closed-form formula for `deriv (phiUncoupled Tv) v`. -/
theorem deriv_phiUncoupled_eq (Tv v : ℝ) :
    deriv (phiUncoupled Tv) v =
      -(1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * v) ^ 2) +
        (1 / 10 : ℝ) * (1 - v) * (Tv - 23 - 5 * v) :=
  (hasDerivAt_phiUncoupled Tv v).deriv

/-- `HasDerivAt` statement for `phiUncoupled Tv` with `deriv (phiUncoupled Tv) v`. -/
theorem hasDerivAt_phiUncoupled_deriv (Tv v : ℝ) :
    HasDerivAt (phiUncoupled Tv) (deriv (phiUncoupled Tv) v) v := by
  rw [deriv_phiUncoupled_eq]
  exact hasDerivAt_phiUncoupled Tv v

/-- Continuity of `v ↦ phiUncoupled Tv v` on `ℝ`. -/
theorem continuous_phiUncoupled (Tv : ℝ) : Continuous (phiUncoupled Tv) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_phiUncoupled Tv x).continuousAt

/-- Second derivative of `v ↦ phiUncoupled Tv v` (linear in `v`). -/
theorem hasDerivAt_deriv_phiUncoupled (Tv v : ℝ) :
    HasDerivAt (deriv (phiUncoupled Tv))
      ((3 / 2 : ℝ) * v - (1 / 5 : ℝ) * (Tv - 23) - 1 / 2) v := by
  have hfn : deriv (phiUncoupled Tv) = fun w ↦
      -(1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * w) ^ 2) +
        (1 / 10 : ℝ) * (1 - w) * (Tv - 23 - 5 * w) := by
    ext w
    exact deriv_phiUncoupled_eq Tv w
  rw [hfn]
  have hlin : HasDerivAt (fun w ↦ Tv - 23 - 5 * w) (0 - 5 * 1) v :=
    (hasDerivAt_const v (Tv - 23)).fun_sub ((hasDerivAt_id v).const_mul 5)
  have hA : HasDerivAt (fun w ↦ -(1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * w) ^ 2))
      (-(0 - (1 / 100 : ℝ) * (↑2 * (Tv - 23 - 5 * v) ^ (2 - 1) * (0 - 5 * 1)))) v :=
    ((hasDerivAt_const v 1).fun_sub ((hlin.fun_pow 2).const_mul (1 / 100 : ℝ))).fun_neg
  have hB : HasDerivAt (fun w ↦ (1 / 10 : ℝ) * (1 - w) * (Tv - 23 - 5 * w))
      (((1 / 10 : ℝ) * (0 - 1)) * (Tv - 23 - 5 * v) +
        (1 / 10 : ℝ) * (1 - v) * (0 - 5 * 1)) v := by
    have hleft : HasDerivAt (fun w ↦ (1 / 10 : ℝ) * (1 - w)) ((1 / 10 : ℝ) * (0 - 1)) v :=
      ((hasDerivAt_const v 1).fun_sub (hasDerivAt_id v)).const_mul (1 / 10 : ℝ)
    exact hleft.fun_mul hlin
  convert hA.fun_add hB using 1
  norm_num
  ring

/-- Value of `phiUncoupled Tv` at `v = 0`. -/
theorem phiUncoupled_at_zero (Tv : ℝ) :
    phiUncoupled Tv 0 = 1 - (1 / 100 : ℝ) * (Tv - 23) ^ 2 := by
  rw [phiUncoupled_apply]
  ring

/-- Value of `phiUncoupled Tv` at `v = 1`. -/
theorem phiUncoupled_at_one (Tv : ℝ) : phiUncoupled Tv 1 = 0 := by
  rw [phiUncoupled_apply]
  ring

/-- For `c < 1`, `c < phiUncoupled Tv 0` holds iff `Tv` lies in the open temperature interval
`(23 - √(100 (1 - c)), 23 + √(100 (1 - c)))`. -/
theorem phiUncoupled_gt_iff {Tv c : ℝ} (hc : c < 1) :
    c < phiUncoupled Tv 0 ↔
      23 - Real.sqrt (100 * (1 - c)) < Tv ∧ Tv < 23 + Real.sqrt (100 * (1 - c)) := by
  rw [phiUncoupled_at_zero]
  have hpos : 0 < 100 * (1 - c) := by linarith
  have hsq : c < 1 - (1 / 100 : ℝ) * (Tv - 23) ^ 2 ↔
      (Tv - 23) ^ 2 < (Real.sqrt (100 * (1 - c))) ^ 2 := by
    rw [Real.sq_sqrt hpos.le]
    constructor <;> intro h <;> linarith
  rw [hsq, sq_lt_sq, abs_of_nonneg (Real.sqrt_nonneg _), abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- For `Tv > 28`, `v ↦ phiUncoupled Tv v` is strictly concave on `[0, 1]`. -/
theorem strictConcaveOn_phiUncoupled {Tv : ℝ} (hTv : 28 < Tv) :
    StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (phiUncoupled Tv) := by
  refine strictConcaveOn_of_deriv2_neg' (convex_Icc 0 1)
    (continuous_phiUncoupled Tv).continuousOn (fun v hv ↦ ?_)
  change deriv (deriv (phiUncoupled Tv)) v < 0
  rw [(hasDerivAt_deriv_phiUncoupled Tv v).deriv]
  linarith [hv.2]

/-- For `Tv > 28`, `deriv (phiUncoupled Tv)` is strictly antitone on `[0, 1]`. -/
theorem deriv_phiUncoupled_strictAntiOn {Tv : ℝ} (hTv : 28 < Tv) :
    StrictAntiOn (deriv (phiUncoupled Tv)) (Icc (0 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_deriv_phiUncoupled Tv x).continuousAt).continuousOn
    (fun v hv ↦ ?_)
  rw [interior_Icc] at hv
  rw [(hasDerivAt_deriv_phiUncoupled Tv v).deriv]
  linarith [hv.2]

/-- Concave tangent upper bound on `[0, 1]` for `phiUncoupled Tv` when `28 < Tv`. -/
theorem phiUncoupled_le_tangent {Tv : ℝ} (hTv : 28 < Tv) {v₀ v : ℝ}
    (hv₀ : v₀ ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    phiUncoupled Tv v ≤ phiUncoupled Tv v₀ + deriv (phiUncoupled Tv) v₀ * (v - v₀) := by
  have hcont : ∀ s, ContinuousOn (phiUncoupled Tv) s :=
    fun _ ↦ (continuous_phiUncoupled Tv).continuousOn
  have hanti := (deriv_phiUncoupled_strictAntiOn hTv).antitoneOn
  rcases lt_trichotomy v v₀ with hlt | rfl | hgt
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (phiUncoupled Tv)
      (deriv (phiUncoupled Tv)) hlt (hcont _) (fun x _ ↦ hasDerivAt_phiUncoupled_deriv Tv x)
    have hξ_mem : ξ ∈ Icc (0 : ℝ) 1 := ⟨hv.1.trans hξ.1.le, hξ.2.le.trans hv₀.2⟩
    have hle_der : deriv (phiUncoupled Tv) v₀ ≤ deriv (phiUncoupled Tv) ξ :=
      hanti hξ_mem hv₀ hξ.2.le
    have hsub : phiUncoupled Tv v₀ - phiUncoupled Tv v =
        deriv (phiUncoupled Tv) ξ * (v₀ - v) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    nlinarith [sub_pos.mpr hlt]
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (phiUncoupled Tv)
      (deriv (phiUncoupled Tv)) hgt (hcont _) (fun x _ ↦ hasDerivAt_phiUncoupled_deriv Tv x)
    have hξ_mem : ξ ∈ Icc (0 : ℝ) 1 := ⟨hv₀.1.trans hξ.1.le, hξ.2.le.trans hv.2⟩
    have hle_der : deriv (phiUncoupled Tv) ξ ≤ deriv (phiUncoupled Tv) v₀ :=
      hanti hv₀ hξ_mem hξ.1.le
    have hsub : phiUncoupled Tv v - phiUncoupled Tv v₀ =
        deriv (phiUncoupled Tv) ξ * (v - v₀) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
    nlinarith [sub_pos.mpr hgt]

/-- For fixed `v ∈ [0, 1)`, `Tv ↦ phiUncoupled Tv v` is strictly decreasing on `[28, ∞)`. -/
theorem strictAntiOn_phiUncoupled_Tv {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) :
    StrictAntiOn (fun Tv ↦ phiUncoupled Tv v) (Ici 28) := by
  intro T₁ hT₁ T₂ _ hlt
  dsimp only
  rw [phiUncoupled_apply, phiUncoupled_apply]
  have h1v : 0 < 1 - v := sub_pos.mpr hv.2
  have hT1_ge : 28 ≤ T₁ := hT₁
  have hu₁ : 0 < T₁ - 23 - 5 * v := by linarith [hv.2]
  have hu₂ : T₁ - 23 - 5 * v < T₂ - 23 - 5 * v := by linarith
  have hsq : (T₁ - 23 - 5 * v) ^ 2 < (T₂ - 23 - 5 * v) ^ 2 :=
    sq_lt_sq' (by linarith) hu₂
  nlinarith

/-- Lower disappearance: if `0 < c` and `Tv ≤ 23 - √(100 (1 - c))`, then
`phiUncoupled Tv v < c` for every `v ∈ (0, 1]`. -/
theorem phiUncoupled_lt_of_le_low_thresh {Tv c : ℝ} (hc : 0 < c)
    (hTv : Tv ≤ 23 - Real.sqrt (100 * (1 - c))) :
    ∀ v ∈ Ioc (0 : ℝ) 1, phiUncoupled Tv v < c := by
  intro v hv
  rcases eq_or_lt_of_le hv.2 with rfl | hv_lt1
  · rwa [phiUncoupled_at_one]
  · rw [phiUncoupled_apply]
    have hsqrt_nn : 0 ≤ Real.sqrt (100 * (1 - c)) := Real.sqrt_nonneg _
    have hu_lt : Tv - 23 - 5 * v < -Real.sqrt (100 * (1 - c)) := by linarith [hv.1]
    have hsq : (Real.sqrt (100 * (1 - c))) ^ 2 < (Tv - 23 - 5 * v) ^ 2 := by nlinarith
    have h100 : 100 * (1 - c) ≤ (Real.sqrt (100 * (1 - c))) ^ 2 := by
      rcases le_or_gt 0 (100 * (1 - c)) with hnn | hneg
      · rw [Real.sq_sqrt hnn]
      · exact hneg.le.trans (sq_nonneg _)
    have hfac : 1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * v) ^ 2 < c := by linarith
    have h1v_pos : 0 < 1 - v := sub_pos.mpr hv_lt1
    have h1v_lt1 : 1 - v < 1 := by linarith [hv.1]
    rcases le_or_gt 0 (1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * v) ^ 2) with hpos | hneg
    · calc (1 - v) * (1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * v) ^ 2)
          ≤ 1 * (1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * v) ^ 2) :=
            mul_le_mul_of_nonneg_right h1v_lt1.le hpos
        _ < c := by linarith
    · exact (mul_neg_of_pos_of_neg h1v_pos hneg).trans hc

/-- Strict lower disappearance: if `0 < c` and `Tv < 23 - √(100 (1 - c))`, then
`phiUncoupled Tv v < c` for every `v ∈ [0, 1]`. -/
theorem phiUncoupled_lt_of_lt_low_thresh {Tv c : ℝ} (hc : 0 < c)
    (hTv : Tv < 23 - Real.sqrt (100 * (1 - c))) :
    ∀ v ∈ Icc (0 : ℝ) 1, phiUncoupled Tv v < c := by
  intro v hv
  rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
  · rw [phiUncoupled_at_zero]
    rcases lt_or_ge c 1 with hc1 | hc1
    · have hnot : ¬ (c < phiUncoupled Tv 0) := fun h ↦ by
        have := (phiUncoupled_gt_iff hc1).mp h
        linarith
      rw [phiUncoupled_at_zero] at hnot
      have hle : 1 - (1 / 100 : ℝ) * (Tv - 23) ^ 2 ≤ c := not_lt.mp hnot
      rcases hle.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have hsq : (Tv - 23) ^ 2 = (Real.sqrt (100 * (1 - c))) ^ 2 := by
          rw [Real.sq_sqrt (by linarith)]
          linarith
        nlinarith [Real.sqrt_nonneg (100 * (1 - c))]
    · have hsq : 0 < (Tv - 23) ^ 2 :=
        sq_pos_of_neg (by linarith [Real.sqrt_nonneg (100 * (1 - c))])
      linarith
  · exact phiUncoupled_lt_of_le_low_thresh hc hTv.le v ⟨hv_pos, hv.2⟩

private theorem phiUncoupled_atMostTwoCritical (Tv : ℝ) :
    ∀ z₁ z₂ z₃ : ℝ, z₁ < z₂ → z₂ < z₃ →
      deriv (phiUncoupled Tv) z₁ = 0 →
      deriv (phiUncoupled Tv) z₂ = 0 →
      deriv (phiUncoupled Tv) z₃ = 0 → False := by
  intro z₁ z₂ z₃ h12 h23 hz1 hz2 hz3
  have hcont : Continuous (deriv (phiUncoupled Tv)) := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_deriv_phiUncoupled Tv x).continuousAt
  obtain ⟨y₁, hy₁, _⟩ := exists_hasDerivAt_eq_zero h12 hcont.continuousOn (hz1.trans hz2.symm)
    (fun x _ ↦ hasDerivAt_deriv_phiUncoupled Tv x)
  obtain ⟨y₂, hy₂, _⟩ := exists_hasDerivAt_eq_zero h23 hcont.continuousOn (hz2.trans hz3.symm)
    (fun x _ ↦ hasDerivAt_deriv_phiUncoupled Tv x)
  linarith [hy₁.2, hy₂.1]

private theorem phiUncoupled_atMostThreeRoots (Tv c : ℝ) :
    ∀ r₁ r₂ r₃ r₄ : ℝ, r₁ < r₂ → r₂ < r₃ → r₃ < r₄ →
      phiUncoupled Tv r₁ = c → phiUncoupled Tv r₂ = c →
      phiUncoupled Tv r₃ = c → phiUncoupled Tv r₄ = c → False := by
  intro r₁ r₂ r₃ r₄ h12 h23 h34 hr1 hr2 hr3 hr4
  have hcont : ∀ s, ContinuousOn (phiUncoupled Tv) s :=
    fun _ ↦ (continuous_phiUncoupled Tv).continuousOn
  obtain ⟨z₁, hz₁, hdz₁⟩ := exists_deriv_eq_zero h12 (hcont _) (hr1.trans hr2.symm)
  obtain ⟨z₂, hz₂, hdz₂⟩ := exists_deriv_eq_zero h23 (hcont _) (hr2.trans hr3.symm)
  obtain ⟨z₃, hz₃, hdz₃⟩ := exists_deriv_eq_zero h34 (hcont _) (hr3.trans hr4.symm)
  exact phiUncoupled_atMostTwoCritical Tv z₁ z₂ z₃ (hz₁.2.trans hz₂.1) (hz₂.2.trans hz₃.1)
    hdz₁ hdz₂ hdz₃

private theorem phiUncoupled_outer_roots {Tv c : ℝ} (hc0 : 0 < c)
    (hphi0 : c < phiUncoupled Tv 0) :
    (∃ r₀ : ℝ, r₀ < 0 ∧ phiUncoupled Tv r₀ = c) ∧
      (∃ r₂ : ℝ, 1 < r₂ ∧ phiUncoupled Tv r₂ = c) := by
  have hc1 : c < 1 := by
    have hle1 : phiUncoupled Tv 0 ≤ 1 := by
      rw [phiUncoupled_at_zero]; nlinarith [sq_nonneg (Tv - 23)]
    linarith
  have hcont : ∀ s, ContinuousOn (phiUncoupled Tv) s :=
    fun _ ↦ (continuous_phiUncoupled Tv).continuousOn
  let a : ℝ := min (-1) ((Tv - 23 - 15) / 5)
  have ha_lt0 : a < 0 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ha_val : phiUncoupled Tv a < c := by
    rw [phiUncoupled_apply]
    have h1a : 2 ≤ 1 - a := by linarith [min_le_left (-1 : ℝ) ((Tv - 23 - 15) / 5)]
    have hu : 15 ≤ Tv - 23 - 5 * a := by linarith [min_le_right (-1 : ℝ) ((Tv - 23 - 15) / 5)]
    have hsq : 225 ≤ (Tv - 23 - 5 * a) ^ 2 := by nlinarith
    have hfac : 1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * a) ^ 2 ≤ -(5 / 4 : ℝ) := by linarith
    nlinarith
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := intermediate_value_Icc ha_lt0.le (hcont _) ⟨ha_val.le, hphi0.le⟩
  have hr₀_lt0 : r₀ < 0 := lt_of_le_of_ne hr₀_mem.2 (fun h ↦ by linarith [h ▸ hr₀_eq])
  let b : ℝ := max 2 ((Tv - 23 + 15) / 5)
  have hb_gt1 : 1 < b := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hb_val : c < phiUncoupled Tv b := by
    rw [phiUncoupled_apply]
    have h1b : 1 - b ≤ -1 := by linarith [le_max_left (2 : ℝ) ((Tv - 23 + 15) / 5)]
    have hu : Tv - 23 - 5 * b ≤ -15 := by linarith [le_max_right (2 : ℝ) ((Tv - 23 + 15) / 5)]
    have hsq : 225 ≤ (Tv - 23 - 5 * b) ^ 2 := by nlinarith
    have hfac : 1 - (1 / 100 : ℝ) * (Tv - 23 - 5 * b) ^ 2 ≤ -(5 / 4 : ℝ) := by linarith
    nlinarith
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := intermediate_value_Icc hb_gt1.le (hcont _)
    ⟨by rw [phiUncoupled_at_one]; exact hc0.le, hb_val.le⟩
  have hr₂_gt1 : 1 < r₂ := lt_of_le_of_ne hr₂_mem.1 (fun h ↦ by
    rw [← h, phiUncoupled_at_one] at hr₂_eq; linarith)
  exact ⟨⟨r₀, hr₀_lt0, hr₀_eq⟩, ⟨r₂, hr₂_gt1, hr₂_eq⟩⟩

/-- Sign, monotonicity-by-region, and negative derivative at the unique positive root when
`0 < c < phiUncoupled Tv 0`. -/
theorem phiUncoupled_sign_of_gt {Tv c : ℝ} (hc0 : 0 < c) (hphi0 : c < phiUncoupled Tv 0) :
    ∃ v_star ∈ Ioo (0 : ℝ) 1,
      phiUncoupled Tv v_star = c ∧
      (∀ v ∈ Ico (0 : ℝ) v_star, c < phiUncoupled Tv v) ∧
      (∀ v ∈ Ioc v_star 1, phiUncoupled Tv v < c) ∧
      deriv (phiUncoupled Tv) v_star < 0 := by
  have hcont : ∀ s, ContinuousOn (phiUncoupled Tv) s :=
    fun _ ↦ (continuous_phiUncoupled Tv).continuousOn
  obtain ⟨⟨r₀, hr₀_lt, hr₀_eq⟩, ⟨r₂, hr₂_gt, hr₂_eq⟩⟩ := phiUncoupled_outer_roots hc0 hphi0
  obtain ⟨v_star, hv_mem, hv_eq⟩ := intermediate_value_Icc' zero_le_one (hcont _)
    ⟨by rw [phiUncoupled_at_one]; exact hc0.le, hphi0.le⟩
  have hv_Ioo : v_star ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hv_mem.1 (fun h ↦ by linarith [h ▸ hv_eq]),
     lt_of_le_of_ne hv_mem.2 (fun h ↦ by rw [h, phiUncoupled_at_one] at hv_eq; linarith)⟩
  have huniq : ∀ w ∈ Icc (0 : ℝ) 1, phiUncoupled Tv w = c → w = v_star := by
    intro w hw hweq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact phiUncoupled_atMostThreeRoots Tv c r₀ w v_star r₂
        (hr₀_lt.trans_le hw.1) hlt (hv_Ioo.2.trans hr₂_gt) hr₀_eq hweq hv_eq hr₂_eq
    · exact phiUncoupled_atMostThreeRoots Tv c r₀ v_star w r₂
        (hr₀_lt.trans hv_Ioo.1) hgt (hw.2.trans_lt hr₂_gt) hr₀_eq hv_eq hweq hr₂_eq
  have hleft : ∀ v ∈ Ico (0 : ℝ) v_star, c < phiUncoupled Tv v := by
    intro v hv
    by_contra hle
    obtain ⟨w, hw_mem, hweq⟩ := intermediate_value_Icc' hv.1 (hcont _) ⟨not_lt.mp hle, hphi0.le⟩
    have hw_eq := huniq w ⟨hw_mem.1, hw_mem.2.trans (hv.2.le.trans hv_Ioo.2.le)⟩ hweq
    linarith [hw_mem.2, hv.2]
  have hright : ∀ v ∈ Ioc v_star 1, phiUncoupled Tv v < c := by
    intro v hv
    by_contra hge
    obtain ⟨w, hw_mem, hweq⟩ := intermediate_value_Icc' hv.2 (hcont _)
      ⟨by rw [phiUncoupled_at_one]; exact hc0.le, not_lt.mp hge⟩
    have hw_eq := huniq w ⟨hv_Ioo.1.le.trans (hv.1.le.trans hw_mem.1), hw_mem.2⟩ hweq
    linarith [hw_mem.1, hv.1]
  have hder_nonpos : deriv (phiUncoupled Tv) v_star ≤ 0 := by
    have hslope : Tendsto (slope (phiUncoupled Tv) v_star) (𝓝[>] v_star)
        (𝓝 (deriv (phiUncoupled Tv) v_star)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_phiUncoupled_deriv Tv v_star)).mono_left
        (nhdsWithin_mono v_star fun _ hx ↦ ne_of_gt hx)
    refine le_of_tendsto hslope (mem_of_superset (Ioo_mem_nhdsGT hv_Ioo.2) fun v hv ↦ ?_)
    change slope (phiUncoupled Tv) v_star v ≤ 0
    rw [slope_def_field, hv_eq]
    exact (div_neg_of_neg_of_pos (sub_neg.mpr (hright v ⟨hv.1, hv.2.le⟩))
      (sub_pos.mpr hv.1)).le
  have hder_ne0 : deriv (phiUncoupled Tv) v_star ≠ 0 := by
    intro h0
    obtain ⟨z₁, hz₁, hdz₁⟩ := exists_deriv_eq_zero (hr₀_lt.trans hv_Ioo.1) (hcont _)
      (hr₀_eq.trans hv_eq.symm)
    obtain ⟨z₂, hz₂, hdz₂⟩ := exists_deriv_eq_zero (hv_Ioo.2.trans hr₂_gt) (hcont _)
      (hv_eq.trans hr₂_eq.symm)
    exact phiUncoupled_atMostTwoCritical Tv z₁ v_star z₂ hz₁.2 hz₂.1 hdz₁ h0 hdz₂
  exact ⟨v_star, hv_Ioo, hv_eq, hleft, hright, lt_of_le_of_ne hder_nonpos hder_ne0⟩

/-- Unique positive root of `phiUncoupled Tv v = c` in `(0, 1)` when
`0 < c < phiUncoupled Tv 0`. -/
theorem phiUncoupled_unique_root_of_gt {Tv c : ℝ} (hc0 : 0 < c)
    (hphi0 : c < phiUncoupled Tv 0) :
    ∃! v_star ∈ Ioo (0 : ℝ) 1, phiUncoupled Tv v_star = c := by
  obtain ⟨v_star, hv_Ioo, hv_eq, hleft, hright, _⟩ := phiUncoupled_sign_of_gt hc0 hphi0
  refine ⟨v_star, ⟨hv_Ioo, hv_eq⟩, fun w ⟨hw_Ioo, hweq⟩ ↦ ?_⟩
  rcases lt_trichotomy w v_star with hlt | rfl | hgt
  · linarith [hleft w ⟨hw_Ioo.1.le, hlt⟩]
  · rfl
  · linarith [hright w ⟨hgt, hw_Ioo.2.le⟩]

end Papers.arxiv_2309_08026

end
