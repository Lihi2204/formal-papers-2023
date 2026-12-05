module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Adriana C. Briozzo,
   Stanislav N. Kharin, Targyn A. Nauryz, "Mathematical model of thermal phenomena of closure
   electrical contact with Joule heat source and nonlinear thermal coefficients",
   arXiv:2311.03165, https://arxiv.org/abs/2311.03165, DOI:
   https://doi.org/10.1016/j.ijnonlinmec.2023.104568. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2311_03165.SimilarityModel
public import Papers.arxiv_2311_03165.SpecialFun

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Solid-Phase Function Space, Integral Operator, and Contraction Moduli

Function space `StefanJoule.solidSpace ξ`, continuous extension `StefanJoule.solidExt`,
isometric shift `StefanJoule.translateSolid` / `StefanJoule.untranslateSolid`, solid-phase
fixed-point operator `StefanJoule.solidOp`, Lipschitz moduli `StefanJoule.tildeE2`,
`StefanJoule.tildeChi2`, `StefanJoule.tildeChi2Inf`, `StefanJoule.tildePhi2Rep`, and
repaired contraction threshold `StefanJoule.epsilon2Rep` / `StefanJoule.xiBar2Rep` for
Section 3 of Julieta Bollati, Adriana C. Briozzo, Stanislav N. Kharin, and Targyn A. Nauryz,
*Mathematical model of thermal phenomena of closure electrical contact with Joule heat source
and nonlinear thermal coefficients* (`arXiv:2311.03165`,
`BoBrKhaNa-Arxiv-6-11-2023-JouleSource.tex`, lines 385–396,
448–465, 541–598, 681–728, and 777–842).

## Main declarations

* **Function space and translation**: `StefanJoule.solidSet`, `StefanJoule.solidSpace`,
  `StefanJoule.solidWitness`, `StefanJoule.solidExt`, `StefanJoule.translateSolid`,
  `StefanJoule.untranslateSolid`, `StefanJoule.dist_translateSolid`,
  `StefanJoule.dist_untranslateSolid`.
* **Continuity and congruence**: `StefanJoule.chi2Inf_congr`, `StefanJoule.phi2Inf_congr`,
  `StefanJoule.continuousOn_integE2_of_continuous`,
  `StefanJoule.continuousOn_chi2_of_continuous`, `StefanJoule.continuousOn_phi2_of_continuous`,
  `StefanJoule.chi2_le_chi2Inf`, `StefanJoule.phi2_le_phi2Inf`.
* **Integral operator and moduli**: `StefanJoule.solidOp`, `StefanJoule.tildeE2`,
  `StefanJoule.tildeChi2`, `StefanJoule.tildeChi2Inf`, `StefanJoule.tildePhi2Rep`,
  `StefanJoule.epsilon2Rep`, `StefanJoule.xiBar2Rep`,
  `StefanJoule.existsUnique_epsilon2Rep_eq_one`, `StefanJoule.xiBar2Rep_gt`,
  `StefanJoule.epsilon2Rep_xiBar2Rep`, `StefanJoule.epsilon2Rep_lt_one`,
  `StefanJoule.xiBar2Rep_eq_of`.

## Source correspondence

`BoBrKhaNa-Arxiv-6-11-2023-JouleSource.tex`:
* Lines 385–396 (`\mathcal{K}` and `W`): `StefanJoule.solidSet`, `StefanJoule.solidSpace`,
  `StefanJoule.solidOp`.
* `\label{lem2}` (`\eqref{tildeE2}`, `\eqref{tildechi2}`): `StefanJoule.tildeE2`,
  `StefanJoule.tildeChi2`, `StefanJoule.tildeChi2Inf`.
* `\label{lem3}` (`\eqref{phi2tilde}`): `StefanJoule.tildePhi2Rep`.
* `\label{th2}` (`\eqref{epsilon2}`, `\eqref{condepsilon2}`): `StefanJoule.epsilon2Rep`,
  `StefanJoule.xiBar2Rep`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction NNReal Topology

namespace Papers.arxiv_2311_03165
namespace StefanJoule

/-! ### Function space, extension, and isometric translation -/

/-- The subset of bounded continuous functions on `[ξ, ∞)` vanishing at `ξ` and tending to `-1`
at `+∞`. -/
def solidSet (ξ : ℝ) : Set (Set.Ici ξ →ᵇ ℝ) :=
  {u | u ⟨ξ, le_rfl⟩ = 0 ∧
    Filter.Tendsto (fun η : ℝ ↦ u ⟨max ξ η, le_max_left ξ η⟩) Filter.atTop (𝓝 (-1))}

/-- Defining formula for `solidSet`. -/
theorem solidSet_def (ξ : ℝ) :
    solidSet ξ = {u : Set.Ici ξ →ᵇ ℝ | u ⟨ξ, le_rfl⟩ = 0 ∧
      Filter.Tendsto (fun η : ℝ ↦ u ⟨max ξ η, le_max_left ξ η⟩) Filter.atTop (𝓝 (-1))} := rfl

/-- Membership characterization for `StefanJoule.solidSet`. -/
@[simp, grind =]
theorem mem_solidSet_iff {ξ : ℝ} {u : Set.Ici ξ →ᵇ ℝ} :
    u ∈ solidSet ξ ↔ u ⟨ξ, le_rfl⟩ = 0 ∧
      Filter.Tendsto (fun η : ℝ ↦ u ⟨max ξ η, le_max_left ξ η⟩) Filter.atTop (𝓝 (-1)) :=
  Iff.rfl

/-- `solidSet ξ` is closed in the uniform metric on `Set.Ici ξ →ᵇ ℝ`. -/
theorem isClosed_solidSet (ξ : ℝ) : IsClosed (solidSet ξ) := by
  refine IsSeqClosed.isClosed fun u v hu hlim ↦ ?_
  have hev0 : Filter.Tendsto (fun n ↦ (u n) ⟨ξ, le_rfl⟩) Filter.atTop (𝓝 (v ⟨ξ, le_rfl⟩)) :=
    ((BoundedContinuousFunction.lipschitz_eval_const (α := Set.Ici ξ) (β := ℝ)
      ⟨ξ, le_rfl⟩).continuous.tendsto v).comp hlim
  have h0 : v ⟨ξ, le_rfl⟩ = 0 := tendsto_nhds_unique hev0
    (tendsto_const_nhds.congr fun n ↦ (hu n).1.symm)
  refine ⟨h0, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp (hu N).2) (ε / 2) (half_pos hε))
  refine Filter.eventually_atTop.mpr ⟨M, fun η hη ↦ ?_⟩
  have hdist1 : dist (v ⟨max ξ η, le_max_left ξ η⟩) ((u N) ⟨max ξ η, le_max_left ξ η⟩) < ε / 2 :=
    lt_of_le_of_lt (by rw [dist_comm]; exact BoundedContinuousFunction.dist_coe_le_dist _)
      (hN N le_rfl)
  have hdist2 : dist ((u N) ⟨max ξ η, le_max_left ξ η⟩) (-1) < ε / 2 := hM η hη
  exact (dist_triangle _ _ _).trans_lt (by linarith)

/-- The complete metric space of solid-phase candidate functions on `[ξ, ∞)`. -/
abbrev solidSpace (ξ : ℝ) : Type := solidSet ξ

/-- Completeness of `StefanJoule.solidSpace ξ` as a closed subspace of bounded continuous
functions. -/
instance instCompleteSpaceSolidSpace (ξ : ℝ) : CompleteSpace (solidSpace ξ) :=
  (isClosed_solidSet ξ).completeSpace_coe

/-- Explicit witness `η ↦ exp (-(η - ξ)) - 1` in `solidSpace ξ`. -/
def solidWitness (ξ : ℝ) : solidSpace ξ :=
  ⟨BoundedContinuousFunction.mkOfBound
    ⟨fun η : Set.Ici ξ ↦ Real.exp (-(η.1 - ξ)) - 1, by fun_prop⟩ 1
    fun x y ↦ by
      have hx0 : 0 < Real.exp (-(x.1 - ξ)) := Real.exp_pos _
      have hy0 : 0 < Real.exp (-(y.1 - ξ)) := Real.exp_pos _
      have hx2 : ξ ≤ x.1 := x.2
      have hy2 : ξ ≤ y.1 := y.2
      have hx1 : Real.exp (-(x.1 - ξ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hy1 : Real.exp (-(y.1 - ξ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [Real.dist_eq, abs_le]
      change -1 ≤ (Real.exp (-(x.1 - ξ)) - 1) - (Real.exp (-(y.1 - ξ)) - 1) ∧
        (Real.exp (-(x.1 - ξ)) - 1) - (Real.exp (-(y.1 - ξ)) - 1) ≤ 1
      constructor <;> linarith,
    ⟨by simp, by
      have hsub : Filter.Tendsto (fun η : ℝ ↦ -(max ξ η - ξ)) Filter.atTop Filter.atBot :=
        Filter.tendsto_neg_atTop_atBot.comp <| Filter.tendsto_atTop_atTop.mpr fun b ↦
          ⟨max ξ (b + ξ), fun η hη ↦ by
            rw [max_eq_right ((le_max_left ξ (b + ξ)).trans hη)]
            linarith [le_max_right ξ (b + ξ)]⟩
      have hlim := (Real.tendsto_exp_atBot.comp hsub).sub_const 1
      rw [zero_sub] at hlim
      simpa only [BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk,
        Function.comp_apply] using hlim⟩⟩

/-- `StefanJoule.solidSpace ξ` is inhabited by `StefanJoule.solidWitness ξ`. -/
instance instNonemptySolidSpace (ξ : ℝ) : Nonempty (solidSpace ξ) := ⟨solidWitness ξ⟩

/-- Global continuous extension of `u : solidSpace ξ` to `ℝ`, clamping `η < ξ` to `ξ`. -/
def solidExt (ξ : ℝ) (u : solidSpace ξ) : ℝ → ℝ :=
  fun η ↦ u.1 ⟨max ξ η, le_max_left ξ η⟩

/-- Defining formula for `solidExt`. -/
theorem solidExt_def (ξ : ℝ) (u : solidSpace ξ) (η : ℝ) :
    solidExt ξ u η = u.1 ⟨max ξ η, le_max_left ξ η⟩ := rfl

/-- Continuity of `solidExt ξ u` on `ℝ`. -/
@[fun_prop]
theorem continuous_solidExt (ξ : ℝ) (u : solidSpace ξ) : Continuous (solidExt ξ u) :=
  u.1.continuous.comp (Continuous.subtype_mk (continuous_const.max continuous_id) _)

/-- Restriction of `StefanJoule.solidExt ξ u` to `η ≥ ξ`. -/
@[simp, grind =]
theorem solidExt_of_mem {ξ η : ℝ} (u : solidSpace ξ) (hη : ξ ≤ η) :
    solidExt ξ u η = u.1 ⟨η, hη⟩ := by
  simp only [solidExt_def, max_eq_right hη]

/-- `solidExt ξ u` vanishes at `ξ`. -/
theorem solidExt_self (ξ : ℝ) (u : solidSpace ξ) : solidExt ξ u ξ = 0 := by
  rw [solidExt_of_mem u le_rfl]; exact u.2.1

/-- `solidExt ξ u` tends to `-1` as `η → +∞`. -/
theorem tendsto_solidExt_atTop (ξ : ℝ) (u : solidSpace ξ) :
    Filter.Tendsto (solidExt ξ u) Filter.atTop (𝓝 (-1)) :=
  u.2.2

/-- Pointwise difference bound `|solidExt ξ u η - solidExt ξ v η| ≤ dist u v`. -/
theorem abs_solidExt_sub_le (ξ : ℝ) (u v : solidSpace ξ) (η : ℝ) :
    |solidExt ξ u η - solidExt ξ v η| ≤ dist u v :=
  BoundedContinuousFunction.dist_coe_le_dist (f := u.1) (g := v.1) ⟨max ξ η, le_max_left ξ η⟩

/-- Isometric translation from `solidSpace ξ` to `solidSpace 0` via `σ ↦ ξ + σ`. -/
def translateSolid (ξ : ℝ) (u : solidSpace ξ) : solidSpace 0 :=
  ⟨BoundedContinuousFunction.mkOfBound
    ⟨fun σ : Set.Ici 0 ↦ u.1 ⟨ξ + σ.1, le_add_of_nonneg_right σ.2⟩,
      u.1.continuous.comp (Continuous.subtype_mk (continuous_const.add continuous_subtype_val) _)⟩
    (Classical.choose u.1.bounded)
    (fun x y ↦ Classical.choose_spec u.1.bounded _ _),
    ⟨by simpa using u.2.1, by
      have heq : (fun σ : ℝ ↦ u.1 ⟨ξ + max 0 σ, le_add_of_nonneg_right (le_max_left 0 σ)⟩) =ᶠ[
          Filter.atTop] fun σ : ℝ ↦ u.1 ⟨max ξ (ξ + σ), le_max_left ξ (ξ + σ)⟩ := by
        filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with σ hσ
        congr 2; rw [max_eq_right hσ, max_eq_right (le_add_of_nonneg_right hσ)]
      simp only [BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
      exact (u.2.2.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦
        ⟨b - ξ, fun σ hσ ↦ by linarith⟩)).congr' heq.symm⟩⟩

/-- Defining formula for `translateSolid`. -/
theorem translateSolid_def (ξ : ℝ) (u : solidSpace ξ) :
    ⇑(translateSolid ξ u).1 = fun σ : Set.Ici (0 : ℝ) ↦ u.1 ⟨ξ + σ.1, le_add_of_nonneg_right σ.2⟩ :=
  rfl

/-- Pointwise formula for `StefanJoule.translateSolid`. -/
@[simp, grind =]
theorem translateSolid_apply (ξ : ℝ) (u : solidSpace ξ) (σ : Set.Ici (0 : ℝ)) :
    (translateSolid ξ u).1 σ = u.1 ⟨ξ + σ.1, le_add_of_nonneg_right σ.2⟩ := rfl

/-- Inverse isometric translation from `solidSpace 0` to `solidSpace ξ` via `η ↦ η - ξ`. -/
def untranslateSolid (ξ : ℝ) (u₀ : solidSpace 0) : solidSpace ξ :=
  ⟨BoundedContinuousFunction.mkOfBound
    ⟨fun η : Set.Ici ξ ↦ u₀.1 ⟨η.1 - ξ, sub_nonneg.mpr η.2⟩,
      u₀.1.continuous.comp (Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) _)⟩
    (Classical.choose u₀.1.bounded)
    (fun x y ↦ Classical.choose_spec u₀.1.bounded _ _),
    ⟨by simpa using u₀.2.1, by
      have heq : (fun η : ℝ ↦ u₀.1 ⟨max ξ η - ξ, sub_nonneg.mpr (le_max_left ξ η)⟩) =
          fun η : ℝ ↦ u₀.1 ⟨max 0 (η - ξ), le_max_left 0 (η - ξ)⟩ := by
        ext η; congr 2; rw [← max_sub_sub_right, sub_self]
      simp only [BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
      rw [heq]
      exact u₀.2.2.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦
        ⟨b + ξ, fun η hη ↦ by linarith⟩)⟩⟩

/-- Defining formula for `untranslateSolid`. -/
theorem untranslateSolid_def (ξ : ℝ) (u₀ : solidSpace 0) :
    ⇑(untranslateSolid ξ u₀).1 = fun η : Set.Ici ξ ↦ u₀.1 ⟨η.1 - ξ, sub_nonneg.mpr η.2⟩ := rfl

/-- Pointwise formula for `StefanJoule.untranslateSolid`. -/
@[simp, grind =]
theorem untranslateSolid_apply (ξ : ℝ) (u₀ : solidSpace 0) (η : Set.Ici ξ) :
    (untranslateSolid ξ u₀).1 η = u₀.1 ⟨η.1 - ξ, sub_nonneg.mpr η.2⟩ := rfl

/-- `StefanJoule.untranslateSolid ξ` is a left inverse to `StefanJoule.translateSolid ξ`. -/
@[simp, grind =]
theorem untranslateSolid_translateSolid (ξ : ℝ) (u : solidSpace ξ) :
    untranslateSolid ξ (translateSolid ξ u) = u := by
  ext η; simp [add_sub_cancel]

/-- `StefanJoule.untranslateSolid ξ` is a right inverse to `StefanJoule.translateSolid ξ`. -/
@[simp, grind =]
theorem translateSolid_untranslateSolid (ξ : ℝ) (u₀ : solidSpace 0) :
    translateSolid ξ (untranslateSolid ξ u₀) = u₀ := by
  ext σ; simp [add_sub_cancel_left]

/-- `translateSolid ξ` preserves distance. -/
theorem dist_translateSolid (ξ : ℝ) (u v : solidSpace ξ) :
    dist (translateSolid ξ u) (translateSolid ξ v) = dist u v := by
  refine le_antisymm ?_ ?_
  · rw [Subtype.dist_eq, BoundedContinuousFunction.dist_le dist_nonneg]
    intro σ
    rw [translateSolid_apply, translateSolid_apply]
    exact BoundedContinuousFunction.dist_coe_le_dist (f := u.1) (g := v.1)
      ⟨ξ + σ.1, le_add_of_nonneg_right σ.2⟩
  · rw [Subtype.dist_eq, BoundedContinuousFunction.dist_le dist_nonneg]
    intro η
    have h := BoundedContinuousFunction.dist_coe_le_dist (f := (translateSolid ξ u).1)
      (g := (translateSolid ξ v).1) ⟨η.1 - ξ, sub_nonneg.mpr η.2⟩
    rw [← Subtype.dist_eq] at h
    simpa [add_sub_cancel] using h

/-- `untranslateSolid ξ` preserves distance. -/
theorem dist_untranslateSolid (ξ : ℝ) (u₀ v₀ : solidSpace 0) :
    dist (untranslateSolid ξ u₀) (untranslateSolid ξ v₀) = dist u₀ v₀ := by
  rw [← dist_translateSolid ξ, translateSolid_untranslateSolid, translateSolid_untranslateSolid]

/-- Shifting `solidExt ξ (untranslateSolid ξ u₀)` by `ξ` recovers `solidExt 0 u₀`. -/
theorem solidExt_untranslateSolid (ξ : ℝ) (u₀ : solidSpace 0) (σ : ℝ) :
    solidExt ξ (untranslateSolid ξ u₀) (ξ + σ) = solidExt 0 u₀ σ := by
  rw [solidExt_def, untranslateSolid_apply, solidExt_def]
  congr 2; rw [← max_sub_sub_right, sub_self, add_sub_cancel_left]

/-- Shifting `solidExt ξ u` by `ξ` equals `solidExt 0 (translateSolid ξ u)`. -/
theorem solidExt_translateSolid (ξ : ℝ) (u : solidSpace ξ) (σ : ℝ) :
    solidExt 0 (translateSolid ξ u) σ = solidExt ξ u (ξ + σ) := by
  rw [← solidExt_untranslateSolid ξ (translateSolid ξ u) σ, untranslateSolid_translateSolid]

/-- Congruence of `chi2Inf` on `[ξ, ∞)`. -/
theorem chi2Inf_congr {a : ℝ} {N₂ L₂ : ℝ → ℝ} {ξ : ℝ} {u₂ v₂ : ℝ → ℝ}
    (huv : ∀ x ∈ Set.Ici ξ, u₂ x = v₂ x) :
    chi2Inf a N₂ L₂ ξ u₂ = chi2Inf a N₂ L₂ ξ v₂ := by
  rw [chi2Inf_def, chi2Inf_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : ξ < x) ↦ ?_
  have hx' : x ∈ Set.Ici ξ := hx.le
  rw [huv x hx', integE2_congr huv hx']

/-- Congruence of `phi2Inf` on `[ξ, ∞)`. -/
theorem phi2Inf_congr {a k : ℝ} {N₂ L₂ K₂ : ℝ → ℝ} {ξ : ℝ} {u₂ v₂ : ℝ → ℝ}
    (huv : ∀ x ∈ Set.Ici ξ, u₂ x = v₂ x) :
    phi2Inf a k N₂ L₂ K₂ ξ u₂ = phi2Inf a k N₂ L₂ K₂ ξ v₂ := by
  rw [phi2Inf_def, phi2Inf_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : ξ < x) ↦ ?_
  have hx' : x ∈ Set.Ici ξ := hx.le
  rw [huv x hx', integE2_congr huv hx']
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hx'] at hs
  rw [huv s hs.1, integE2_congr huv hs.1]

private lemma intervalIntegrable_uIcc_Ioi {x₀ η : ℝ} (hx₀ : 0 < x₀) (hη : 0 < η)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi 0)) : IntervalIntegrable f volume x₀ η := by
  refine (hf.mono fun v hv ↦ ?_).intervalIntegrable
  rcases Set.mem_uIcc.mp hv with ⟨hv1, _⟩ | ⟨hv1, _⟩
  · exact lt_of_lt_of_le hx₀ hv1
  · exact lt_of_lt_of_le hη hv1

private lemma continuousOn_primitive_Ioi {x₀ : ℝ} (hx₀ : 0 < x₀) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioi 0)) : ContinuousOn (fun τ ↦ ∫ v in x₀..τ, f v) (Set.Ioi 0) :=
  fun η hη ↦ (intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_uIcc_Ioi hx₀ hη hf)
    (hf.stronglyMeasurableAtFilter isOpen_Ioi η hη)
    (hf.continuousAt (Ioi_mem_nhds hη))).continuousAt.continuousWithinAt

/-- Continuity of `StefanJoule.integE2` on `(0, ∞)` for continuous profiles. -/
theorem continuousOn_integE2_of_continuous {a : ℝ} {N₂ L₂ : ℝ → ℝ} {ξ : ℝ} {u₂ : ℝ → ℝ}
    (hξ : 0 < ξ) (hu : Continuous u₂) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂)
    (hLpos : ∀ x, 0 < L₂ x) : ContinuousOn (integE2 a N₂ L₂ ξ u₂) (Set.Ioi 0) := by
  have hf : ContinuousOn (fun v ↦ v * (N₂ (u₂ v) / L₂ (u₂ v))) (Set.Ioi 0) :=
    continuousOn_id.mul ((hcN₂.comp hu).continuousOn.div (hcL₂.comp hu).continuousOn
      fun _ _ ↦ (hLpos _).ne')
  rw [funext (integE2_def a N₂ L₂ ξ u₂)]
  exact Real.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (continuousOn_primitive_Ioi hξ hf))

/-- Continuity of `StefanJoule.chi2` on `(0, ∞)` for continuous profiles. -/
theorem continuousOn_chi2_of_continuous {a : ℝ} {N₂ L₂ : ℝ → ℝ} {ξ : ℝ} {u₂ : ℝ → ℝ}
    (hξ : 0 < ξ) (hu : Continuous u₂) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂)
    (hLpos : ∀ x, 0 < L₂ x) : ContinuousOn (chi2 a N₂ L₂ ξ u₂) (Set.Ioi 0) := by
  have hf : ContinuousOn (fun v ↦ integE2 a N₂ L₂ ξ u₂ v / (v ^ 2 * L₂ (u₂ v))) (Set.Ioi 0) :=
    (continuousOn_integE2_of_continuous hξ hu hcN₂ hcL₂ hLpos).div
      ((continuousOn_pow 2).mul (hcL₂.comp hu).continuousOn)
      fun _ hv ↦ mul_ne_zero (pow_ne_zero 2 (ne_of_gt hv)) (hLpos _).ne'
  rw [funext (chi2_def a N₂ L₂ ξ u₂)]
  exact continuousOn_primitive_Ioi hξ hf

/-- Continuity of `StefanJoule.phi2` on `(0, ∞)` for continuous profiles. -/
theorem continuousOn_phi2_of_continuous {a k : ℝ} {N₂ L₂ K₂ : ℝ → ℝ} {ξ : ℝ} {u₂ : ℝ → ℝ}
    (hξ : 0 < ξ) (hu : Continuous u₂) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂)
    (hcK₂ : Continuous K₂) (hLpos : ∀ x, 0 < L₂ x) :
    ContinuousOn (phi2 a k N₂ L₂ K₂ ξ u₂) (Set.Ioi 0) := by
  have hchi_int : ContinuousOn (fun v ↦ integE2 a N₂ L₂ ξ u₂ v / (v ^ 2 * L₂ (u₂ v)))
      (Set.Ioi 0) :=
    (continuousOn_integE2_of_continuous hξ hu hcN₂ hcL₂ hLpos).div
      ((continuousOn_pow 2).mul (hcL₂.comp hu).continuousOn)
      fun _ hv ↦ mul_ne_zero (pow_ne_zero 2 (ne_of_gt hv)) (hLpos _).ne'
  have hinner_int : ContinuousOn (fun s ↦ K₂ (u₂ s) / (s ^ 2 * integE2 a N₂ L₂ ξ u₂ s))
      (Set.Ioi 0) :=
    (hcK₂.comp hu).continuousOn.div
      ((continuousOn_pow 2).mul (continuousOn_integE2_of_continuous hξ hu hcN₂ hcL₂ hLpos))
      fun _ hs ↦ mul_ne_zero (pow_ne_zero 2 (ne_of_gt hs)) (integE2_pos _ _ _ _ _ _).ne'
  have hf : ContinuousOn (fun v ↦ integE2 a N₂ L₂ ξ u₂ v / (v ^ 2 * L₂ (u₂ v)) *
      ∫ s in ξ..v, K₂ (u₂ s) / (s ^ 2 * integE2 a N₂ L₂ ξ u₂ s)) (Set.Ioi 0) :=
    hchi_int.mul (continuousOn_primitive_Ioi hξ hinner_int)
  rw [funext (phi2_def a k N₂ L₂ K₂ ξ u₂)]
  exact continuousOn_const.mul (continuousOn_primitive_Ioi hξ hf)

/-- Upper bound `StefanJoule.chi2 ≤ StefanJoule.chi2Inf` on `[ξ, ∞)`. -/
theorem chi2_le_chi2Inf {a L_m : ℝ} {N₂ L₂ : ℝ → ℝ} {ξ η : ℝ} {u₂ : ℝ → ℝ}
    (hξ : 0 < ξ) (hξη : ξ ≤ η) (hLm : 0 < L_m) (hL₂ : ∀ x, L_m ≤ L₂ x) (hN₂ : ∀ x, 0 ≤ N₂ x)
    (hu₂ : ContinuousOn u₂ (Set.Ici ξ)) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) :
    chi2 a N₂ L₂ ξ u₂ η ≤ chi2Inf a N₂ L₂ ξ u₂ := by
  refine ge_of_tendsto (tendsto_chi2_atTop hξ hLm hL₂ hN₂ hu₂ hcN₂ hcL₂ (a := a)) ?_
  filter_upwards [Filter.eventually_ge_atTop η] with _ hη
  exact chi2_mono hξ hξη hη hu₂ hcN₂ hcL₂ fun x ↦ hLm.trans_le (hL₂ x)

/-- Upper bound `StefanJoule.phi2 ≤ StefanJoule.phi2Inf` on `[ξ, ∞)`. -/
theorem phi2_le_phi2Inf {a k K_M L_m : ℝ} {N₂ L₂ K₂ : ℝ → ℝ} {ξ η : ℝ} {u₂ : ℝ → ℝ}
    (hξ : 0 < ξ) (hξη : ξ ≤ η) (hLm : 0 < L_m) (hL₂ : ∀ x, L_m ≤ L₂ x) (hN₂ : ∀ x, 0 ≤ N₂ x)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M) (hu₂ : ContinuousOn u₂ (Set.Ici ξ))
    (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂) (hcK₂ : Continuous K₂) :
    phi2 a k N₂ L₂ K₂ ξ u₂ η ≤ phi2Inf a k N₂ L₂ K₂ ξ u₂ := by
  refine ge_of_tendsto (tendsto_phi2_atTop hξ hLm hL₂ hN₂ hK₂ hu₂ hcN₂ hcL₂ hcK₂
    (a := a) (k := k)) ?_
  filter_upwards [Filter.eventually_ge_atTop η] with _ hη
  exact phi2_mono hξ hξη hη hu₂ hcN₂ hcL₂ hcK₂ (fun x ↦ hLm.trans_le (hL₂ x)) fun x ↦ (hK₂ x).1

/-- The solid-phase fixed-point integral operator `W : solidSpace ξ → solidSpace ξ`. -/
def solidOp (a k : ℝ) (N₂ L₂ K₂ : ℝ → ℝ) (ξ : ℝ) {L_m K_M : ℝ}
    (hξ : 0 < ξ) (hLm : 0 < L_m) (hL₂ : ∀ x, L_m ≤ L₂ x) (hN₂ : ∀ x, 0 ≤ N₂ x)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂)
    (hcK₂ : Continuous K₂) (u : solidSpace ξ) : solidSpace ξ :=
  let uExt := solidExt ξ u
  let huExt : Continuous uExt := continuous_solidExt ξ u
  let hLpos : ∀ x, 0 < L₂ x := fun x ↦ hLm.trans_le (hL₂ x)
  let cInf := chi2Inf a N₂ L₂ ξ uExt
  let pInf := phi2Inf a k N₂ L₂ K₂ ξ uExt
  let hcInf_pos : 0 < cInf :=
    chi2Inf_pos hξ hLm hL₂ hN₂ huExt.continuousOn hcN₂ hcL₂
  let hpInf_nn : 0 ≤ pInf :=
    phi2Inf_nonneg hξ hLm hL₂ hN₂ hK₂ huExt.continuousOn hcN₂ hcL₂ hcK₂
  let f : Set.Ici ξ → ℝ := fun η ↦
    (-1 + pInf) * (chi2 a N₂ L₂ ξ uExt η.1 / cInf) - phi2 a k N₂ L₂ K₂ ξ uExt η.1
  have hcont : Continuous f := by
    have hchi_c : Continuous (fun η : Set.Ici ξ ↦ chi2 a N₂ L₂ ξ uExt η.1) :=
      continuousOn_iff_continuous_domRestrict.mp
        ((continuousOn_chi2_of_continuous hξ huExt hcN₂ hcL₂ hLpos).mono fun _ hx ↦ hξ.trans_le hx)
    have hphi_c : Continuous (fun η : Set.Ici ξ ↦ phi2 a k N₂ L₂ K₂ ξ uExt η.1) :=
      continuousOn_iff_continuous_domRestrict.mp
        ((continuousOn_phi2_of_continuous hξ huExt hcN₂ hcL₂ hcK₂ hLpos).mono
          fun _ hx ↦ hξ.trans_le hx)
    exact (continuous_const.mul (hchi_c.div_const cInf)).sub hphi_c
  have hbdd : ∀ x y : Set.Ici ξ, dist (f x) (f y) ≤ 2 * (1 + 2 * pInf) := by
    have hpt : ∀ η : Set.Ici ξ, |f η| ≤ 1 + 2 * pInf := fun η ↦ by
      have hc0 : 0 ≤ chi2 a N₂ L₂ ξ uExt η.1 :=
        chi2_nonneg η.2 fun v _ ↦ (hLpos _).le
      have hc1 : chi2 a N₂ L₂ ξ uExt η.1 ≤ cInf :=
        chi2_le_chi2Inf hξ η.2 hLm hL₂ hN₂ huExt.continuousOn hcN₂ hcL₂
      have hc_div : |chi2 a N₂ L₂ ξ uExt η.1 / cInf| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg hc0 hcInf_pos.le)]
        exact (div_le_one hcInf_pos).mpr hc1
      have hp0 : 0 ≤ phi2 a k N₂ L₂ K₂ ξ uExt η.1 :=
        phi2_nonneg η.2 (fun _ _ ↦ (hLpos _).le) fun _ _ ↦ (hK₂ _).1
      have hp1 : phi2 a k N₂ L₂ K₂ ξ uExt η.1 ≤ pInf :=
        phi2_le_phi2Inf hξ η.2 hLm hL₂ hN₂ hK₂ huExt.continuousOn hcN₂ hcL₂ hcK₂
      calc |f η|
          ≤ |-1 + pInf| * |chi2 a N₂ L₂ ξ uExt η.1 / cInf| + |phi2 a k N₂ L₂ K₂ ξ uExt η.1| :=
            (abs_sub _ _).trans (by rw [abs_mul])
        _ ≤ (1 + pInf) * 1 + pInf := by
            gcongr
            · exact (abs_add_le (-1) pInf).trans (by simp [abs_of_nonneg hpInf_nn])
            · rw [abs_of_nonneg hp0]; exact hp1
        _ = 1 + 2 * pInf := by ring
    intro x y
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith [hpt x, hpt y])
  ⟨BoundedContinuousFunction.mkOfBound ⟨f, hcont⟩ (2 * (1 + 2 * pInf)) hbdd,
    ⟨by simp [f], by
      have hchi_lim : Filter.Tendsto (fun η : ℝ ↦ chi2 a N₂ L₂ ξ uExt (max ξ η))
          Filter.atTop (𝓝 cInf) :=
        (tendsto_chi2_atTop hξ hLm hL₂ hN₂ huExt.continuousOn hcN₂ hcL₂).congr'
          (Filter.eventually_ge_atTop ξ |>.mono fun η hη ↦ by simp [max_eq_right hη])
      have hphi_lim : Filter.Tendsto (fun η : ℝ ↦ phi2 a k N₂ L₂ K₂ ξ uExt (max ξ η))
          Filter.atTop (𝓝 pInf) :=
        (tendsto_phi2_atTop hξ hLm hL₂ hN₂ hK₂ huExt.continuousOn hcN₂ hcL₂ hcK₂).congr'
          (Filter.eventually_ge_atTop ξ |>.mono fun η hη ↦ by simp [max_eq_right hη])
      have hratio : Filter.Tendsto (fun η : ℝ ↦ chi2 a N₂ L₂ ξ uExt (max ξ η) / cInf)
          Filter.atTop (𝓝 (cInf / cInf)) := hchi_lim.div_const cInf
      rw [div_self hcInf_pos.ne'] at hratio
      have hlim := ((tendsto_const_nhds (x := -1 + pInf)).mul hratio).sub hphi_lim
      simpa only [BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk, f,
        show (-1 + pInf) * 1 - pInf = -1 by ring] using hlim⟩⟩

/-- Defining formula for `solidOp`. -/
theorem solidOp_def (a k : ℝ) (N₂ L₂ K₂ : ℝ → ℝ) (ξ : ℝ) {L_m K_M : ℝ}
    (hξ : 0 < ξ) (hLm : 0 < L_m) (hL₂ : ∀ x, L_m ≤ L₂ x) (hN₂ : ∀ x, 0 ≤ N₂ x)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂)
    (hcK₂ : Continuous K₂) (u : solidSpace ξ) :
    ⇑(solidOp a k N₂ L₂ K₂ ξ hξ hLm hL₂ hN₂ hK₂ hcN₂ hcL₂ hcK₂ u).1 = fun η : Set.Ici ξ ↦
      (-1 + phi2Inf a k N₂ L₂ K₂ ξ (solidExt ξ u)) *
        (chi2 a N₂ L₂ ξ (solidExt ξ u) η.1 / chi2Inf a N₂ L₂ ξ (solidExt ξ u)) -
        phi2 a k N₂ L₂ K₂ ξ (solidExt ξ u) η.1 := rfl

/-- Pointwise evaluation formula for `StefanJoule.solidOp`. -/
@[simp, grind =]
theorem solidOp_apply (a k : ℝ) (N₂ L₂ K₂ : ℝ → ℝ) (ξ : ℝ) {L_m K_M : ℝ}
    (hξ : 0 < ξ) (hLm : 0 < L_m) (hL₂ : ∀ x, L_m ≤ L₂ x) (hN₂ : ∀ x, 0 ≤ N₂ x)
    (hK₂ : ∀ x, 0 ≤ K₂ x ∧ K₂ x ≤ K_M) (hcN₂ : Continuous N₂) (hcL₂ : Continuous L₂)
    (hcK₂ : Continuous K₂) (u : solidSpace ξ) (η : Set.Ici ξ) :
    (solidOp a k N₂ L₂ K₂ ξ hξ hLm hL₂ hN₂ hK₂ hcN₂ hcL₂ hcK₂ u).1 η =
      (-1 + phi2Inf a k N₂ L₂ K₂ ξ (solidExt ξ u)) *
        (chi2 a N₂ L₂ ξ (solidExt ξ u) η.1 / chi2Inf a N₂ L₂ ξ (solidExt ξ u)) -
        phi2 a k N₂ L₂ K₂ ξ (solidExt ξ u) η.1 := rfl

/-! ### Moduli and threshold functions -/

/-- Lipschitz modulus `\widetilde{E}_2(\eta, \xi)` for the solid integrating factor. -/
def tildeE2 (a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ η : ℝ) : ℝ :=
  Real.exp (-a ^ 2 * (η ^ 2 - ξ ^ 2) * (N_m / L_M)) * (a ^ 2 / L_m ^ 2) *
    (L_M * Ntilde₂ + N_M * Ltilde₂) * (η ^ 2 - ξ ^ 2)

/-- Defining formula for `tildeE2`. -/
theorem tildeE2_def (a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ η : ℝ) :
    tildeE2 a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ η =
      Real.exp (-a ^ 2 * (η ^ 2 - ξ ^ 2) * (N_m / L_M)) * (a ^ 2 / L_m ^ 2) *
        (L_M * Ntilde₂ + N_M * Ltilde₂) * (η ^ 2 - ξ ^ 2) := rfl

/-- Vanishing of `StefanJoule.tildeE2` on the diagonal `η = ξ`. -/
@[simp, grind =]
theorem tildeE2_self (a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ : ℝ) :
    tildeE2 a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ ξ = 0 := by
  simp [tildeE2_def]

/-- Nonnegativity of `tildeE2` for `0 ≤ ξ ≤ η`. -/
theorem tildeE2_nonneg {a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ η : ℝ} (hξ : 0 ≤ ξ) (hξη : ξ ≤ η)
    (hLM : 0 ≤ L_M) (hNM : 0 ≤ N_M) (hNt : 0 ≤ Ntilde₂) (hLt : 0 ≤ Ltilde₂) :
    0 ≤ tildeE2 a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ η := by
  rw [tildeE2_def]
  have hsq : 0 ≤ η ^ 2 - ξ ^ 2 := sub_nonneg.mpr (sq_le_sq' (by linarith) hξη)
  positivity

/-- Lipschitz modulus `\widetilde{\chi}_2(\eta, \xi)` for the solid auxiliary integral. -/
def tildeChi2 (a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ η : ℝ) : ℝ :=
  (a * L_M * √L_M * √Real.pi / (2 * L_m ^ 4 * √N_m)) * (L_M * Ntilde₂ + N_M * Ltilde₂) *
    Real.exp (a ^ 2 * ξ ^ 2 * (N_m / L_M)) *
    (TauCeti.Real.erf (a * η * √(N_m / L_M)) - TauCeti.Real.erf (a * ξ * √(N_m / L_M))) +
    (Ltilde₂ / L_m ^ 2) * (1 / ξ)

/-- Defining formula for `tildeChi2`. -/
theorem tildeChi2_def (a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ η : ℝ) :
    tildeChi2 a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ η =
      (a * L_M * √L_M * √Real.pi / (2 * L_m ^ 4 * √N_m)) * (L_M * Ntilde₂ + N_M * Ltilde₂) *
        Real.exp (a ^ 2 * ξ ^ 2 * (N_m / L_M)) *
        (TauCeti.Real.erf (a * η * √(N_m / L_M)) - TauCeti.Real.erf (a * ξ * √(N_m / L_M))) +
        (Ltilde₂ / L_m ^ 2) * (1 / ξ) := rfl

/-- Diagonal evaluation of `StefanJoule.tildeChi2` at `η = ξ`. -/
@[simp, grind =]
theorem tildeChi2_self (a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ : ℝ) :
    tildeChi2 a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ ξ = (Ltilde₂ / L_m ^ 2) * (1 / ξ) := by
  simp [tildeChi2_def]

/-- Nonnegativity of `tildeChi2` for `ξ ≤ η`. -/
theorem tildeChi2_nonneg {a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ η : ℝ} (ha : 0 ≤ a)
    (hLM : 0 ≤ L_M) (hNM : 0 ≤ N_M) (hNt : 0 ≤ Ntilde₂) (hLt : 0 ≤ Ltilde₂)
    (hξ : 0 ≤ ξ) (hξη : ξ ≤ η) :
    0 ≤ tildeChi2 a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ η := by
  rw [tildeChi2_def]
  have hdiff : 0 ≤ TauCeti.Real.erf (a * η * √(N_m / L_M)) -
      TauCeti.Real.erf (a * ξ * √(N_m / L_M)) :=
    sub_nonneg.mpr (TauCeti.Real.strictMono_erf.monotone
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξη ha) (Real.sqrt_nonneg _)))
  have hpi := Real.pi_pos
  positivity

/-- Asymptotic Lipschitz modulus `\widetilde{\chi}_2(\infty, \xi)`. -/
def tildeChi2Inf (a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ : ℝ) : ℝ :=
  (L_M ^ 2 / (2 * L_m ^ 4 * N_m)) * (L_M * Ntilde₂ + N_M * Ltilde₂) *
    gaussianRatio (a * ξ * √(N_m / L_M)) * (1 / ξ) + (Ltilde₂ / L_m ^ 2) * (1 / ξ)

/-- Defining formula for `tildeChi2Inf`. -/
theorem tildeChi2Inf_def (a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ : ℝ) :
    tildeChi2Inf a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ =
      (L_M ^ 2 / (2 * L_m ^ 4 * N_m)) * (L_M * Ntilde₂ + N_M * Ltilde₂) *
        gaussianRatio (a * ξ * √(N_m / L_M)) * (1 / ξ) + (Ltilde₂ / L_m ^ 2) * (1 / ξ) := rfl

/-- Nonnegativity of `tildeChi2Inf`. -/
theorem tildeChi2Inf_nonneg {a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ : ℝ} (ha : 0 ≤ a)
    (hNm : 0 ≤ N_m) (hLM : 0 ≤ L_M) (hNM : 0 ≤ N_M) (hNt : 0 ≤ Ntilde₂) (hLt : 0 ≤ Ltilde₂)
    (hξ : 0 ≤ ξ) : 0 ≤ tildeChi2Inf a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ := by
  rw [tildeChi2Inf_def]
  have hg := gaussianRatio_nonneg (x := a * ξ * √(N_m / L_M)) (by positivity)
  positivity

private lemma tildeChi2_limit_eq_tildeChi2Inf {a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ : ℝ}
    (hNm : 0 < N_m) (hLM : 0 < L_M) (hLm : L_m ≠ 0) (hξ : 0 < ξ) :
    (a * L_M * √L_M * √Real.pi / (2 * L_m ^ 4 * √N_m)) * (L_M * Ntilde₂ + N_M * Ltilde₂) *
        Real.exp (a ^ 2 * ξ ^ 2 * (N_m / L_M)) *
        (1 - TauCeti.Real.erf (a * ξ * √(N_m / L_M))) + (Ltilde₂ / L_m ^ 2) * (1 / ξ) =
      tildeChi2Inf a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ := by
  rw [tildeChi2Inf_def, gaussianRatio_def]
  have harg : (a * ξ * √(N_m / L_M)) ^ 2 = a ^ 2 * ξ ^ 2 * (N_m / L_M) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hNm.le hLM.le)]
  rw [harg, Real.sqrt_div hNm.le]
  have hpi0 : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hNm0 : √N_m ≠ 0 := (Real.sqrt_pos.mpr hNm).ne'
  have hLM0 : √L_M ≠ 0 := (Real.sqrt_pos.mpr hLM).ne'
  field_simp [hNm.ne', hLM.ne', hLm, hξ.ne', hpi0, hNm0, hLM0]
  ring_nf
  rw [Real.sq_sqrt hLM.le, Real.sq_sqrt hNm.le]
  ring

/-- Convergence of `tildeChi2` to `tildeChi2Inf` as `η → ∞`. -/
theorem tendsto_tildeChi2_atTop {a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ : ℝ}
    (ha : 0 < a) (hNm : 0 < N_m) (hLM : 0 < L_M) (hLm : L_m ≠ 0) (hξ : 0 < ξ) :
    Filter.Tendsto (tildeChi2 a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ) Filter.atTop
      (𝓝 (tildeChi2Inf a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ)) := by
  rw [← tildeChi2_limit_eq_tildeChi2Inf hNm hLM hLm hξ, funext (tildeChi2_def a _ _ _ _ _ _ ξ)]
  have hc : 0 < a * √(N_m / L_M) := mul_pos ha (Real.sqrt_pos.mpr (div_pos hNm hLM))
  have herf : Filter.Tendsto (fun η : ℝ ↦ TauCeti.Real.erf (a * η * √(N_m / L_M)))
      Filter.atTop (𝓝 1) :=
    TauCeti.Real.tendsto_erf_atTop.comp
      ((Filter.tendsto_id.const_mul_atTop hc).congr fun η ↦ by simp only [id_eq]; ring)
  exact ((tendsto_const_nhds.mul (herf.sub_const _)).add tendsto_const_nhds)

/-- Pointwise bound `tildeChi2 ... ξ η ≤ tildeChi2Inf ... ξ`. -/
theorem tildeChi2_le_tildeChi2Inf {a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ η : ℝ}
    (ha : 0 < a) (hNm : 0 < N_m) (hLM : 0 < L_M) (hLm : 0 < L_m)
    (hNM : 0 ≤ N_M) (hNt : 0 ≤ Ntilde₂) (hLt : 0 ≤ Ltilde₂) (hξ : 0 < ξ) :
    tildeChi2 a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ η ≤
      tildeChi2Inf a N_m L_M L_m N_M Ntilde₂ Ltilde₂ ξ := by
  rw [← tildeChi2_limit_eq_tildeChi2Inf hNm hLM hLm.ne' hξ, tildeChi2_def]
  have hpref : 0 ≤ (a * L_M * √L_M * √Real.pi / (2 * L_m ^ 4 * √N_m)) *
      (L_M * Ntilde₂ + N_M * Ltilde₂) * Real.exp (a ^ 2 * ξ ^ 2 * (N_m / L_M)) := by
    have hpi := Real.pi_pos; positivity
  gcongr
  exact TauCeti.Real.erf_le_one _

/-- Repaired Lipschitz modulus `\widetilde{\Phi}_2^{\mathrm{rep}}(\xi)` for `phi2` and
`phi2Inf`. -/
def tildePhi2Rep (a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ ξ : ℝ) : ℝ :=
  (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2)) *
    (K_M * Ltilde₂ / L_m ^ 2 +
      K_M * L_M * (L_M * Ntilde₂ + N_M * Ltilde₂) / (N_m * L_m ^ 3) +
      Ktilde₂ / L_m) / (2 * ξ ^ 2)

/-- Defining formula for `tildePhi2Rep`. -/
theorem tildePhi2Rep_def (a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ ξ : ℝ) :
    tildePhi2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ ξ =
      (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2)) *
        (K_M * Ltilde₂ / L_m ^ 2 +
          K_M * L_M * (L_M * Ntilde₂ + N_M * Ltilde₂) / (N_m * L_m ^ 3) +
          Ktilde₂ / L_m) / (2 * ξ ^ 2) := rfl

/-- Nonnegativity of `tildePhi2Rep`. -/
theorem tildePhi2Rep_nonneg {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ ξ : ℝ}
    (hKM : 0 ≤ K_M) (hLM : 0 ≤ L_M) (hLm : 0 ≤ L_m) (hNM : 0 ≤ N_M) (hNm : 0 ≤ N_m)
    (hNt : 0 ≤ Ntilde₂) (hLt : 0 ≤ Ltilde₂) (hKt : 0 ≤ Ktilde₂) :
    0 ≤ tildePhi2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ ξ := by
  rw [tildePhi2Rep_def]; positivity

/-- Antitonicity of `tildePhi2Rep` in `ξ > 0`. -/
theorem tildePhi2Rep_antitoneOn {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ : ℝ}
    (hKM : 0 ≤ K_M) (hLM : 0 ≤ L_M) (hLm : 0 ≤ L_m) (hNM : 0 ≤ N_M) (hNm : 0 ≤ N_m)
    (hNt : 0 ≤ Ntilde₂) (hLt : 0 ≤ Ltilde₂) (hKt : 0 ≤ Ktilde₂) :
    AntitoneOn (tildePhi2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂) (Set.Ioi 0) := by
  intro ξ₁ hξ₁ ξ₂ _ hle
  have hξ₁_pos : 0 < ξ₁ := hξ₁
  rw [tildePhi2Rep_def, tildePhi2Rep_def]
  have hc : 0 ≤ (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2)) *
      (K_M * Ltilde₂ / L_m ^ 2 +
        K_M * L_M * (L_M * Ntilde₂ + N_M * Ltilde₂) / (N_m * L_m ^ 3) + Ktilde₂ / L_m) := by
    positivity
  exact div_le_div_of_nonneg_left hc (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hξ₁_pos.le hle 2) zero_le_two)

/-- Repaired solid contraction modulus `\varepsilon_2^{\mathrm{rep}}(\alpha_0, z)`. -/
def epsilon2Rep (a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ z : ℝ) : ℝ :=
  2 * tildePhi2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ +
    (2 * L_M * (gaussianRatio (a * z * √(N_m / L_M)) *
      (L_M ^ 2 / (2 * L_m ^ 2 * N_m)) * (L_M * Ntilde₂ + N_M * Ltilde₂) + Ltilde₂)) /
      (L_m ^ 2 * (1 - gaussianRatio (a * z * √(N_M / L_m)))) *
      (1 + k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2 * L_m) * (1 / α₀ ^ 2))

/-- Defining formula for `epsilon2Rep`. -/
theorem epsilon2Rep_def (a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ z : ℝ) :
    epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ z =
      2 * tildePhi2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ +
        (2 * L_M * (gaussianRatio (a * z * √(N_m / L_M)) *
          (L_M ^ 2 / (2 * L_m ^ 2 * N_m)) * (L_M * Ntilde₂ + N_M * Ltilde₂) + Ltilde₂)) /
          (L_m ^ 2 * (1 - gaussianRatio (a * z * √(N_M / L_m)))) *
          (1 + k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2 * L_m) * (1 / α₀ ^ 2)) := rfl

/-- Nonnegativity of `epsilon2Rep` for `z ≥ 0`. -/
theorem epsilon2Rep_nonneg {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ z : ℝ}
    (ha : 0 ≤ a) (hKM : 0 ≤ K_M) (hLM : 0 ≤ L_M) (hLm : 0 ≤ L_m) (hNM : 0 ≤ N_M)
    (hNm : 0 ≤ N_m) (hNt : 0 ≤ Ntilde₂) (hLt : 0 ≤ Ltilde₂) (hKt : 0 ≤ Ktilde₂) (hz : 0 ≤ z) :
    0 ≤ epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ z := by
  rw [epsilon2Rep_def]
  have hphi := tildePhi2Rep_nonneg (a := a) (k := k) (ξ := α₀) hKM hLM hLm hNM hNm hNt hLt hKt
  have hg := gaussianRatio_nonneg (x := a * z * √(N_m / L_M)) (by positivity)
  have hden : 0 ≤ 1 - gaussianRatio (a * z * √(N_M / L_m)) :=
    (one_sub_gaussianRatio_pos _).le
  positivity

/-- Continuity of `epsilon2Rep ... α₀` on `Set.Ici α₀`. -/
theorem continuousOn_epsilon2Rep {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ : ℝ}
    (hLm : L_m ≠ 0) :
    ContinuousOn (epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀)
      (Set.Ici α₀) := by
  rw [funext (epsilon2Rep_def a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀)]
  refine Continuous.continuousOn ?_
  have hden : ∀ z : ℝ, L_m ^ 2 * (1 - gaussianRatio (a * z * √(N_M / L_m))) ≠ 0 :=
    fun z ↦ mul_ne_zero (pow_ne_zero 2 hLm) (one_sub_gaussianRatio_pos _).ne'
  fun_prop (disch := assumption)

/-- Strict monotonicity of `epsilon2Rep ... α₀` on `Set.Ici α₀`. -/
theorem strictMonoOn_epsilon2Rep {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ : ℝ}
    (ha : 0 < a) (hα₀ : 0 < α₀) (hKM : 0 ≤ K_M) (hLM : 0 < L_M) (hLm : 0 < L_m)
    (hNM : 0 < N_M) (hNm : 0 < N_m) (hLt : 0 ≤ Ltilde₂)
    (hpos : 0 < L_M * Ntilde₂ + N_M * Ltilde₂) :
    StrictMonoOn (epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀)
      (Set.Ici α₀) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  rw [epsilon2Rep_def, epsilon2Rep_def]
  have hmul_pos : 0 < 1 + k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2 * L_m) * (1 / α₀ ^ 2) := by
    have h1 : 0 ≤ k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2 * L_m) * (1 / α₀ ^ 2) := by positivity
    linarith
  have hc1 : 0 < a * √(N_m / L_M) := mul_pos ha (Real.sqrt_pos.mpr (div_pos hNm hLM))
  have hc2 : 0 < a * √(N_M / L_m) := mul_pos ha (Real.sqrt_pos.mpr (div_pos hNM hLm))
  have hg1_pos : 0 < gaussianRatio (a * z₁ * √(N_m / L_M)) :=
    gaussianRatio_pos (mul_pos (mul_pos ha (hα₀.trans_le hz₁))
      (Real.sqrt_pos.mpr (div_pos hNm hLM)))
  have hg1_lt : gaussianRatio (a * z₁ * √(N_m / L_M)) <
      gaussianRatio (a * z₂ * √(N_m / L_M)) :=
    strictMono_gaussianRatio (by
      rw [show a * z₁ * √(N_m / L_M) = (a * √(N_m / L_M)) * z₁ by ring,
        show a * z₂ * √(N_m / L_M) = (a * √(N_m / L_M)) * z₂ by ring]
      exact mul_lt_mul_of_pos_left hlt hc1)
  have hg2_lt : gaussianRatio (a * z₁ * √(N_M / L_m)) <
      gaussianRatio (a * z₂ * √(N_M / L_m)) :=
    strictMono_gaussianRatio (by
      rw [show a * z₁ * √(N_M / L_m) = (a * √(N_M / L_m)) * z₁ by ring,
        show a * z₂ * √(N_M / L_m) = (a * √(N_M / L_m)) * z₂ by ring]
      exact mul_lt_mul_of_pos_left hlt hc2)
  have hnum_pos : 0 < 2 * L_M * (gaussianRatio (a * z₁ * √(N_m / L_M)) *
      (L_M ^ 2 / (2 * L_m ^ 2 * N_m)) * (L_M * Ntilde₂ + N_M * Ltilde₂) + Ltilde₂) := by
    have hterm : 0 < gaussianRatio (a * z₁ * √(N_m / L_M)) *
        (L_M ^ 2 / (2 * L_m ^ 2 * N_m)) * (L_M * Ntilde₂ + N_M * Ltilde₂) := by positivity
    linarith [mul_pos (mul_pos two_pos hLM) (add_pos_of_pos_of_nonneg hterm hLt)]
  have hnum_lt : 2 * L_M * (gaussianRatio (a * z₁ * √(N_m / L_M)) *
        (L_M ^ 2 / (2 * L_m ^ 2 * N_m)) * (L_M * Ntilde₂ + N_M * Ltilde₂) + Ltilde₂) <
      2 * L_M * (gaussianRatio (a * z₂ * √(N_m / L_M)) *
        (L_M ^ 2 / (2 * L_m ^ 2 * N_m)) * (L_M * Ntilde₂ + N_M * Ltilde₂) + Ltilde₂) := by
    gcongr
  have hden2_pos : 0 < L_m ^ 2 * (1 - gaussianRatio (a * z₂ * √(N_M / L_m))) :=
    mul_pos (sq_pos_of_pos hLm) (one_sub_gaussianRatio_pos _)
  have hden1_pos : 0 < L_m ^ 2 * (1 - gaussianRatio (a * z₁ * √(N_M / L_m))) :=
    mul_pos (sq_pos_of_pos hLm) (one_sub_gaussianRatio_pos _)
  have hden_lt : L_m ^ 2 * (1 - gaussianRatio (a * z₂ * √(N_M / L_m))) <
      L_m ^ 2 * (1 - gaussianRatio (a * z₁ * √(N_M / L_m))) := by gcongr
  have hdiv_lt := (div_lt_div_of_pos_right hnum_lt hden1_pos).trans
    (div_lt_div_of_pos_left (hnum_pos.trans hnum_lt) hden2_pos hden_lt)
  linarith [mul_lt_mul_of_pos_right hdiv_lt hmul_pos]

/-- `epsilon2Rep ... α₀ z → +∞` as `z → +∞`. -/
theorem tendsto_epsilon2Rep_atTop {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ : ℝ}
    (ha : 0 < a) (hKM : 0 ≤ K_M) (hLM : 0 < L_M) (hLm : 0 < L_m)
    (hNM : 0 < N_M) (hNm : 0 < N_m) (hLt : 0 ≤ Ltilde₂)
    (hpos : 0 < L_M * Ntilde₂ + N_M * Ltilde₂) :
    Filter.Tendsto (epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀)
      Filter.atTop Filter.atTop := by
  rw [funext (epsilon2Rep_def a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀)]
  have hc1 : 0 < a * √(N_m / L_M) := mul_pos ha (Real.sqrt_pos.mpr (div_pos hNm hLM))
  have hc2 : 0 < a * √(N_M / L_m) := mul_pos ha (Real.sqrt_pos.mpr (div_pos hNM hLm))
  have hg1 : Filter.Tendsto (fun z : ℝ ↦ gaussianRatio (a * z * √(N_m / L_M)))
      Filter.atTop (𝓝 1) :=
    tendsto_gaussianRatio_atTop.comp
      ((Filter.tendsto_id.const_mul_atTop hc1).congr fun _ ↦ by simp only [id_eq]; ring)
  have hg2 : Filter.Tendsto (fun z : ℝ ↦ gaussianRatio (a * z * √(N_M / L_m)))
      Filter.atTop (𝓝 1) :=
    tendsto_gaussianRatio_atTop.comp
      ((Filter.tendsto_id.const_mul_atTop hc2).congr fun _ ↦ by simp only [id_eq]; ring)
  set numLim : ℝ := 2 * L_M * (1 * (L_M ^ 2 / (2 * L_m ^ 2 * N_m)) *
    (L_M * Ntilde₂ + N_M * Ltilde₂) + Ltilde₂)
  have hnumLim_pos : 0 < numLim := by
    have h1 : 0 < 1 * (L_M ^ 2 / (2 * L_m ^ 2 * N_m)) * (L_M * Ntilde₂ + N_M * Ltilde₂) := by
      positivity
    exact mul_pos (mul_pos two_pos hLM) (add_pos_of_pos_of_nonneg h1 hLt)
  have hnum : Filter.Tendsto (fun z : ℝ ↦ 2 * L_M * (gaussianRatio (a * z * √(N_m / L_M)) *
      (L_M ^ 2 / (2 * L_m ^ 2 * N_m)) * (L_M * Ntilde₂ + N_M * Ltilde₂) + Ltilde₂))
      Filter.atTop (𝓝 numLim) :=
    (((hg1.mul_const _).mul_const _).add_const _).const_mul _
  have hden0 : Filter.Tendsto (fun z : ℝ ↦ L_m ^ 2 * (1 - gaussianRatio (a * z * √(N_M / L_m))))
      Filter.atTop (𝓝 (L_m ^ 2 * (1 - 1))) :=
    (tendsto_const_nhds.sub hg2).const_mul _
  rw [sub_self, mul_zero] at hden0
  have hden_gt : Filter.Tendsto (fun z : ℝ ↦ L_m ^ 2 * (1 - gaussianRatio (a * z * √(N_M / L_m))))
      Filter.atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden0
      (Filter.Eventually.of_forall fun z ↦
        mul_pos (sq_pos_of_pos hLm) (one_sub_gaussianRatio_pos _))
  have hinv : Filter.Tendsto
      (fun z : ℝ ↦ (L_m ^ 2 * (1 - gaussianRatio (a * z * √(N_M / L_m))))⁻¹)
      Filter.atTop Filter.atTop := tendsto_inv_nhdsGT_zero.comp hden_gt
  have hquot : Filter.Tendsto (fun z : ℝ ↦ (2 * L_M * (gaussianRatio (a * z * √(N_m / L_M)) *
        (L_M ^ 2 / (2 * L_m ^ 2 * N_m)) * (L_M * Ntilde₂ + N_M * Ltilde₂) + Ltilde₂)) /
      (L_m ^ 2 * (1 - gaussianRatio (a * z * √(N_M / L_m))))) Filter.atTop Filter.atTop := by
    simpa only [div_eq_mul_inv] using hnum.pos_mul_atTop hnumLim_pos hinv
  have hmul_pos : 0 < 1 + k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2 * L_m) * (1 / α₀ ^ 2) := by
    have h1 : 0 ≤ k ^ 2 * K_M / (16 * a ^ 2 * Real.pi ^ 2 * L_m) * (1 / α₀ ^ 2) := by positivity
    linarith
  exact (Filter.tendsto_atTop_add_const_left _ _ (hquot.atTop_mul_const hmul_pos))

/-- Existence and uniqueness of `z > α₀` solving `epsilon2Rep ... α₀ z = 1` when
`epsilon2Rep ... α₀ α₀ < 1`. -/
theorem existsUnique_epsilon2Rep_eq_one
    {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ : ℝ}
    (ha : 0 < a) (hα₀ : 0 < α₀) (hKM : 0 ≤ K_M) (hLM : 0 < L_M) (hLm : 0 < L_m)
    (hNM : 0 < N_M) (hNm : 0 < N_m) (hLt : 0 ≤ Ltilde₂)
    (hpos : 0 < L_M * Ntilde₂ + N_M * Ltilde₂)
    (hε : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ α₀ < 1) :
    ∃! z, α₀ < z ∧ epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ z = 1 :=
  existsUnique_eq_one_of_strictMonoOn_tendsto
    (continuousOn_epsilon2Rep hLm.ne')
    (strictMonoOn_epsilon2Rep ha hα₀ hKM hLM hLm hNM hNm hLt hpos)
    hε
    (tendsto_epsilon2Rep_atTop ha hKM hLM hLm hNM hNm hLt hpos)

/-- Unique threshold `\overline{\xi}_2^{\mathrm{rep}} > α₀` where `epsilon2Rep = 1`. -/
def xiBar2Rep (a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ : ℝ) : ℝ :=
  Classical.epsilon fun z ↦
    α₀ < z ∧ epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ z = 1

/-- Defining formula for `xiBar2Rep`. -/
theorem xiBar2Rep_def (a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ : ℝ) :
    xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ =
      Classical.epsilon fun z ↦
        α₀ < z ∧ epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ z = 1 := rfl

private lemma xiBar2Rep_spec {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ : ℝ}
    (ha : 0 < a) (hα₀ : 0 < α₀) (hKM : 0 ≤ K_M) (hLM : 0 < L_M) (hLm : 0 < L_m)
    (hNM : 0 < N_M) (hNm : 0 < N_m) (hLt : 0 ≤ Ltilde₂)
    (hpos : 0 < L_M * Ntilde₂ + N_M * Ltilde₂)
    (hε : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ α₀ < 1) :
    α₀ < xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ ∧
      epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀
        (xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀) = 1 :=
  Classical.epsilon_spec
    (existsUnique_epsilon2Rep_eq_one ha hα₀ hKM hLM hLm hNM hNm hLt hpos hε).exists

/-- Lower bound `α₀ < xiBar2Rep`. -/
theorem xiBar2Rep_gt {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ : ℝ}
    (ha : 0 < a) (hα₀ : 0 < α₀) (hKM : 0 ≤ K_M) (hLM : 0 < L_M) (hLm : 0 < L_m)
    (hNM : 0 < N_M) (hNm : 0 < N_m) (hLt : 0 ≤ Ltilde₂)
    (hpos : 0 < L_M * Ntilde₂ + N_M * Ltilde₂)
    (hε : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ α₀ < 1) :
    α₀ < xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ :=
  (xiBar2Rep_spec ha hα₀ hKM hLM hLm hNM hNm hLt hpos hε).1

/-- Evaluating `epsilon2Rep` at `xiBar2Rep` gives `1`. -/
theorem epsilon2Rep_xiBar2Rep {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ : ℝ}
    (ha : 0 < a) (hα₀ : 0 < α₀) (hKM : 0 ≤ K_M) (hLM : 0 < L_M) (hLm : 0 < L_m)
    (hNM : 0 < N_M) (hNm : 0 < N_m) (hLt : 0 ≤ Ltilde₂)
    (hpos : 0 < L_M * Ntilde₂ + N_M * Ltilde₂)
    (hε : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ α₀ < 1) :
    epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀
      (xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀) = 1 :=
  (xiBar2Rep_spec ha hα₀ hKM hLM hLm hNM hNm hLt hpos hε).2

/-- Characterization of `xiBar2Rep` as the unique root `> α₀` of `epsilon2Rep = 1`. -/
theorem xiBar2Rep_eq_of {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ z : ℝ}
    (ha : 0 < a) (hα₀ : 0 < α₀) (hKM : 0 ≤ K_M) (hLM : 0 < L_M) (hLm : 0 < L_m)
    (hNM : 0 < N_M) (hNm : 0 < N_m) (hLt : 0 ≤ Ltilde₂)
    (hpos : 0 < L_M * Ntilde₂ + N_M * Ltilde₂)
    (hε : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ α₀ < 1)
    (hz : α₀ < z) (heq : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ z = 1) :
    z = xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ :=
  (existsUnique_epsilon2Rep_eq_one ha hα₀ hKM hLM hLm hNM hNm hLt hpos hε).unique
    ⟨hz, heq⟩ (xiBar2Rep_spec ha hα₀ hKM hLM hLm hNM hNm hLt hpos hε)

/-- Strict contraction bound `epsilon2Rep ... α₀ z < 1` on `[α₀, xiBar2Rep)`. -/
theorem epsilon2Rep_lt_one {a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ z : ℝ}
    (ha : 0 < a) (hα₀ : 0 < α₀) (hKM : 0 ≤ K_M) (hLM : 0 < L_M) (hLm : 0 < L_m)
    (hNM : 0 < N_M) (hNm : 0 < N_m) (hLt : 0 ≤ Ltilde₂)
    (hpos : 0 < L_M * Ntilde₂ + N_M * Ltilde₂)
    (hε : epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ α₀ < 1)
    (hαz : α₀ ≤ z) (hzbar : z < xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀) :
    epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ z < 1 := by
  have hspec := xiBar2Rep_spec ha hα₀ hKM hLM hLm hNM hNm hLt hpos hε
  calc epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀ z
      < epsilon2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀
          (xiBar2Rep a k K_M L_M L_m N_M N_m Ntilde₂ Ltilde₂ Ktilde₂ α₀) :=
        strictMonoOn_epsilon2Rep ha hα₀ hKM hLM hLm hNM hNm hLt hpos
          hαz hspec.1.le hzbar
    _ = 1 := hspec.2


end StefanJoule
end Papers.arxiv_2311_03165

end
