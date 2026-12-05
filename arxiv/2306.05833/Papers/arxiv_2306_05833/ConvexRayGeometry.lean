module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Pironneau, Pierre-Henri Tournier,
   "Simulation of the 3D Radiative Transfer with Anisotropic Scattering for Convective Trails",
   arXiv:2306.05833, https://arxiv.org/abs/2306.05833. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.KineticTransport.SphericalTurnOperator
public import PaperLib.Geometry.ConvexBoundary.ConvexPerimeter
public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# 3D Convex Domain Ray Geometry and Gauss–Green Boundary Change of Variables

Ray geometry, polar-coordinate volume integration, and the Gauss–Green boundary-to-sphere change
of variables on bounded open convex domains `Ω ⊆ ℝ³`.

## Main declarations

- Parts, outer normal, and radial direction: `negPart`, `posPart`, `radialDir`,
  `domainOuterNormal`, `continuousOn_radialDir`.
- Backward exit time and optical depth: `backwardExitTime`, `backwardEntryPoint`,
  `frontierHomeomorphSphere`, `segmentOpticalDepth`.
- Polar integration and Gauss–Green boundary change of variables:
  `integral_convex_eq_integral_sphere_Ioo`, `integral_sphere_eq_integral_frontier_of_contDiff`,
  `integral_sphere_eq_integral_frontier_continuous`, `ae_inner_sub_domainOuterNormal_nonneg`,
  `ae_negPart_sub_domainOuterNormal_eq`, `integral_sphere_eq_integral_frontier_normalWeight`.
- Ball witness: `backwardExitTime_ball_zero`, `backwardEntryPoint_ball_zero`,
  `ball_zero_one_rayGeometry_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_05833

open Filter KineticTransport MeasureTheory Metric Module Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal InnerProductSpace NNReal RealInnerProductSpace
open scoped Topology

/-! ### 1. Positive/Negative Parts, Outer Normal, and Radial Direction -/

/-- Negative part `[t]_- = max 0 (-t)` of a real number. -/
def negPart (t : ℝ) : ℝ := max 0 (-t)

/-- Unfolding lemma for `negPart`. -/
theorem negPart_def (t : ℝ) : negPart t = max 0 (-t) := (rfl)

/-- Nonnegativity of `negPart`. -/
@[simp] theorem negPart_nonneg (t : ℝ) : 0 ≤ negPart t := le_max_left 0 (-t)

/-- `negPart t = 0` when `0 ≤ t`. -/
@[simp] theorem negPart_of_nonneg {t : ℝ} (ht : 0 ≤ t) : negPart t = 0 :=
  max_eq_left (neg_nonpos.mpr ht)

/-- `negPart t = -t` when `t ≤ 0`. -/
@[simp] theorem negPart_of_nonpos {t : ℝ} (ht : t ≤ 0) : negPart t = -t :=
  max_eq_right (neg_nonneg.mpr ht)

/-- Positive part `[t]_+ = max 0 t` of a real number. -/
def posPart (t : ℝ) : ℝ := max 0 t

/-- Unfolding lemma for `posPart`. -/
theorem posPart_def (t : ℝ) : posPart t = max 0 t := (rfl)

/-- Nonnegativity of `posPart`. -/
@[simp] theorem posPart_nonneg (t : ℝ) : 0 ≤ posPart t := le_max_left 0 t

/-- `posPart t = t` when `0 ≤ t`. -/
@[simp] theorem posPart_of_nonneg {t : ℝ} (ht : 0 ≤ t) : posPart t = t := max_eq_right ht

/-- `posPart t = 0` when `t ≤ 0`. -/
@[simp] theorem posPart_of_nonpos {t : ℝ} (ht : t ≤ 0) : posPart t = 0 := max_eq_left ht

/-- Negating the argument exchanges `negPart` and `posPart`. -/
@[simp] theorem negPart_neg (t : ℝ) : negPart (-t) = posPart t := by
  rw [negPart_def, posPart_def, neg_neg]

/-- Unit radial direction from `x` to `y` in `ℝ³`, returning `e₀` on the diagonal `y = x`. -/
def radialDir (x y : EuclideanSpace ℝ (Fin 3)) : UnitSphere 3 :=
  @dite _ (y = x) (Classical.propDecidable _)
    (fun _ ↦ ⟨EuclideanSpace.single 0 1, by simp⟩)
    (fun h ↦ ⟨‖y - x‖⁻¹ • (y - x), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)))⟩)

/-- Unfolding lemma for `radialDir`. -/
theorem radialDir_def (x y : EuclideanSpace ℝ (Fin 3)) :
    radialDir x y =
      @dite _ (y = x) (Classical.propDecidable _)
        (fun _ ↦ ⟨EuclideanSpace.single 0 1, by simp⟩)
        (fun h ↦ ⟨‖y - x‖⁻¹ • (y - x), mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)))⟩) := (rfl)

/-- On the diagonal, `radialDir x x` is the first standard basis vector. -/
@[simp] theorem coe_radialDir_self (x : EuclideanSpace ℝ (Fin 3)) :
    (radialDir x x).1 = EuclideanSpace.single 0 1 := by
  rw [radialDir_def]; split_ifs with h
  · rfl
  · exact absurd rfl h

/-- Away from `x`, `(radialDir x y).1 = ‖y - x‖⁻¹ • (y - x)`. -/
@[simp] theorem coe_radialDir_of_ne {x y : EuclideanSpace ℝ (Fin 3)} (h : y ≠ x) :
    (radialDir x y).1 = ‖y - x‖⁻¹ • (y - x) := by
  rw [radialDir_def]; split_ifs with h'
  · exact absurd h' h
  · rfl

/-- Reversing endpoints negates `radialDir`: `(radialDir y x).1 = -(radialDir x y).1`. -/
theorem radialDir_neg_eq {x y : EuclideanSpace ℝ (Fin 3)} (h : y ≠ x) :
    (radialDir y x).1 = -(radialDir x y).1 := by
  rw [coe_radialDir_of_ne h.symm, coe_radialDir_of_ne h, norm_sub_rev, ← neg_sub y x, smul_neg]

/-- Away from `x`, `y ↦ radialDir x y` is continuous. -/
theorem continuousOn_radialDir (x : EuclideanSpace ℝ (Fin 3)) :
    ContinuousOn (radialDir x) ({x}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hval : ContinuousOn (fun y ↦ (radialDir x y).1) ({x}ᶜ : Set _) :=
    (((continuousOn_id.sub continuousOn_const).norm.inv₀ fun _ hy ↦
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)).smul
      (continuousOn_id.sub continuousOn_const)).congr fun _ hy ↦ coe_radialDir_of_ne hy
  rw [continuousOn_iff_continuous_domRestrict] at hval ⊢
  exact hval.subtype_mk _

private lemma continuousOn_radialDir_left (x : EuclideanSpace ℝ (Fin 3)) :
    ContinuousOn (fun y ↦ radialDir y x) ({x}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hval : ContinuousOn (fun y ↦ (radialDir y x).1) ({x}ᶜ : Set _) :=
    (continuous_subtype_val.continuousOn.comp (continuousOn_radialDir x)
      (mapsTo_univ _ _)).neg.congr fun _ hy ↦ radialDir_neg_eq hy
  rw [continuousOn_iff_continuous_domRestrict] at hval ⊢
  exact hval.subtype_mk _

private lemma measurable_radialDir_left (x : EuclideanSpace ℝ (Fin 3)) :
    Measurable (fun y ↦ radialDir y x) := by
  classical
  have hm : Measurable (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖x - y‖⁻¹ • (x - y)) :=
    ((measurable_const.sub measurable_id).norm.inv).smul (measurable_const.sub measurable_id)
  have hval : Measurable (fun y ↦ (radialDir y x).1) := by
    have hpw : Measurable (Set.piecewise {x} (fun _ : EuclideanSpace ℝ (Fin 3) ↦
        EuclideanSpace.single 0 1) (fun y ↦ ‖x - y‖⁻¹ • (x - y))) :=
      measurable_const.piecewise (measurableSet_singleton x) hm
    have heq : (fun y ↦ (radialDir y x).1) = Set.piecewise {x} (fun _ : EuclideanSpace ℝ (Fin 3) ↦
        EuclideanSpace.single 0 1) (fun y ↦ ‖x - y‖⁻¹ • (x - y)) := by
      ext y; by_cases hy : y = x
      · subst hy; simp [Set.piecewise, coe_radialDir_self]
      · simp [Set.piecewise, hy, coe_radialDir_of_ne (Ne.symm hy)]
    rwa [heq]
  exact hval.subtype_mk

/-- Measure-theoretic outer unit normal of `Ω ⊆ ℝ³`. -/
def domainOuterNormal (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  TauCeti.outerNormal MeasureTheory.volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω

/-- Unfolding lemma for `domainOuterNormal`. -/
theorem domainOuterNormal_def (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    domainOuterNormal Ω =
      TauCeti.outerNormal MeasureTheory.volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω := (rfl)

/-! ### 2. Backward Ray Exit Time, Frontier Homeomorphism, and Optical Depth -/

private def backwardRayTimes (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) (ω : UnitSphere 3) : Set ℝ :=
  {s : ℝ | 0 ≤ s ∧ ∀ t ∈ Ico (0 : ℝ) s, x - t • ω.1 ∈ Ω}

private lemma zero_mem_backwardRayTimes (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) (ω : UnitSphere 3) :
    (0 : ℝ) ∈ backwardRayTimes Ω x ω :=
  ⟨le_rfl, fun _ ht ↦ absurd ht.2 (not_lt.mpr ht.1)⟩

/-- Backward exit time from `Ω` starting at `x` in direction `-ω`. -/
def backwardExitTime (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) (ω : UnitSphere 3) : ℝ :=
  sSup (backwardRayTimes Ω x ω)

/-- Unfolding lemma for `backwardExitTime`. -/
theorem backwardExitTime_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) (ω : UnitSphere 3) :
    backwardExitTime Ω x ω =
      sSup {s : ℝ | 0 ≤ s ∧ ∀ t ∈ Ico (0 : ℝ) s, x - t • ω.1 ∈ Ω} := (rfl)

/-- Backward boundary entry point `x - backwardExitTime Ω x ω • ω`. -/
def backwardEntryPoint (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) (ω : UnitSphere 3) : EuclideanSpace ℝ (Fin 3) :=
  x - backwardExitTime Ω x ω • ω.1

/-- Unfolding lemma for `backwardEntryPoint`. -/
theorem backwardEntryPoint_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) (ω : UnitSphere 3) :
    backwardEntryPoint Ω x ω = x - backwardExitTime Ω x ω • ω.1 := (rfl)

/-- For bounded `Ω`, the ray exit times `{s ≥ 0 | ∀ t ∈ [0, s), x - t ω ∈ Ω}` are bounded above. -/
theorem backwardExitTime_bddAbove {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩb : Bornology.IsBounded Ω) (x : EuclideanSpace ℝ (Fin 3)) (ω : UnitSphere 3) :
    BddAbove {s : ℝ | 0 ≤ s ∧ ∀ t ∈ Ico (0 : ℝ) s, x - t • ω.1 ∈ Ω} := by
  obtain ⟨R, hR0, hR⟩ := hΩb.subset_ball_lt 0 x
  refine ⟨R, fun s hs ↦ by_contra fun hlt ↦ ?_⟩
  have hmem := hR (hs.2 R ⟨hR0.le, not_le.mp hlt⟩)
  rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
    norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hR0.le] at hmem
  exact hmem.false

/-- For bounded open `Ω` and `x ∈ Ω`, `0 < backwardExitTime Ω x ω`. -/
theorem backwardExitTime_pos {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) (ω : UnitSphere 3) :
    0 < backwardExitTime Ω x ω := by
  obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp (hΩo.mem_nhds hx)
  have hmem : r ∈ backwardRayTimes Ω x ω := ⟨hr0.le, fun t ht ↦ hr (by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg ht.1]
    exact ht.2)⟩
  exact hr0.trans_le (le_csSup (backwardExitTime_bddAbove hΩb x ω) hmem)

/-- Points along `[0, backwardExitTime Ω x ω)` lie in `Ω`. -/
theorem sub_smul_mem_of_lt_backwardExitTime {x : EuclideanSpace ℝ (Fin 3)}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {ω : UnitSphere 3} {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t < backwardExitTime Ω x ω) : x - t • ω.1 ∈ Ω := by
  obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup ⟨0, zero_mem_backwardRayTimes Ω x ω⟩ ht
  exact hs.2 t ⟨ht0, hts⟩

/-- Points at `t ≥ backwardExitTime Ω x ω` lie outside `Ω` for bounded open convex `Ω`. -/
theorem sub_smul_notMem_of_ge_backwardExitTime {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) {ω : UnitSphere 3} {t : ℝ}
    (ht : backwardExitTime Ω x ω ≤ t) : x - t • ω.1 ∉ Ω := by
  intro hmem
  have hT := backwardExitTime_pos hΩo hΩb hx ω
  obtain ⟨ε, hε0, hε⟩ := Metric.mem_nhds_iff.mp (hΩo.mem_nhds hmem)
  have hmem' : x - (t + ε / 2) • ω.1 ∈ Ω := hε (by
    rw [mem_ball, dist_eq_norm, show x - (t + ε / 2) • ω.1 - (x - t • ω.1) = -((ε / 2) • ω.1)
      by rw [add_smul]; abel]
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (half_pos hε0).le, norm_eq_of_mem_sphere ω,
      mul_one]
    exact half_lt_self hε0)
  have hS : t + ε / 2 ∈ backwardRayTimes Ω x ω := ⟨by linarith, fun u hu ↦ by
    have hden : 0 < t + ε / 2 := by linarith
    have heq : x - u • ω.1 = (1 - u / (t + ε / 2)) • x +
        (u / (t + ε / 2)) • (x - (t + ε / 2) • ω.1) := by
      simp only [smul_sub, sub_smul, one_smul, smul_smul, div_mul_cancel₀ _ hden.ne']; abel
    rw [heq]
    exact hΩ hx hmem' (sub_nonneg.mpr ((div_le_one hden).mpr hu.2.le))
      (div_nonneg hu.1 hden.le) (by ring)⟩
  have hle := le_csSup (backwardExitTime_bddAbove hΩb x ω) hS
  rw [← backwardExitTime_def] at hle; linarith

/-- For bounded open convex `Ω` and `x ∈ Ω`, `backwardEntryPoint Ω x ω ∈ frontier Ω`. -/
theorem backwardEntryPoint_mem_frontier {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) (ω : UnitSphere 3) :
    backwardEntryPoint Ω x ω ∈ frontier Ω := by
  refine ⟨mem_closure_iff_seq_limit.mpr ⟨fun n : ℕ ↦
      x - ((1 - 1 / ((n : ℝ) + 2)) * backwardExitTime Ω x ω) • ω.1, fun n ↦ ?_, ?_⟩, ?_⟩
  · have hT := backwardExitTime_pos hΩo hΩb hx ω
    have hn : (0 : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    exact sub_smul_mem_of_lt_backwardExitTime (mul_nonneg hn hT.le)
      (by nlinarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity])
  · have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2
        tendsto_natCast_atTop_atTop))
    have hlim : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * backwardExitTime Ω x ω)
        atTop (𝓝 (backwardExitTime Ω x ω)) := by
      simpa [one_div] using hsub.mul_const (backwardExitTime Ω x ω)
    exact tendsto_const_nhds.sub (hlim.smul_const ω.1)
  · rw [hΩo.interior_eq]
    exact sub_smul_notMem_of_ge_backwardExitTime hΩ hΩo hΩb hx le_rfl

/-- `backwardEntryPoint Ω x ω ≠ x` for bounded open convex `Ω` and `x ∈ Ω`. -/
theorem backwardEntryPoint_ne {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) (ω : UnitSphere 3) :
    backwardEntryPoint Ω x ω ≠ x := by
  intro heq
  have hnt := (backwardEntryPoint_mem_frontier hΩ hΩo hΩb hx ω).2
  rw [hΩo.interior_eq, heq] at hnt; exact hnt hx

/-- Distance from `x` to `backwardEntryPoint Ω x ω` equals `backwardExitTime Ω x ω`. -/
theorem norm_sub_backwardEntryPoint {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) (ω : UnitSphere 3) :
    ‖x - backwardEntryPoint Ω x ω‖ = backwardExitTime Ω x ω := by
  rw [backwardEntryPoint_def, sub_sub_cancel, norm_smul, norm_eq_of_mem_sphere ω, mul_one,
    Real.norm_of_nonneg (backwardExitTime_pos hΩo hΩb hx ω).le]

/-- `radialDir` from `backwardEntryPoint Ω x ω` to `x` recovers `ω`. -/
theorem radialDir_backwardEntryPoint_eq {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) (ω : UnitSphere 3) :
    radialDir (backwardEntryPoint Ω x ω) x = ω := by
  refine Subtype.ext ?_
  rw [coe_radialDir_of_ne (backwardEntryPoint_ne hΩ hΩo hΩb hx ω).symm,
    norm_sub_backwardEntryPoint hΩo hΩb hx ω, backwardEntryPoint_def, sub_sub_cancel, smul_smul,
    inv_mul_cancel₀ (backwardExitTime_pos hΩo hΩb hx ω).ne', one_smul]

private lemma backwardEntryPoint_radialDir_eq {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ frontier Ω) : backwardEntryPoint Ω x (radialDir y x) = y := by
  have hyx : y ≠ x := fun heq ↦ by have h := hy.2; rw [hΩo.interior_eq, heq] at h; exact h hx
  set ω : UnitSphere 3 := radialDir y x
  set r : ℝ := ‖x - y‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm)
  have hy_eq : x - r • ω.1 = y := by
    rw [coe_radialDir_of_ne hyx.symm, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_sub_cancel]
  have hle : r ≤ backwardExitTime Ω x ω := by
    refine le_csSup (backwardExitTime_bddAbove hΩb x ω) ⟨hr.le, fun t ht ↦ ?_⟩
    have hcombo : x - t • ω.1 = (t / r) • y + (1 - t / r) • x := by
      rw [coe_radialDir_of_ne hyx.symm, smul_smul, ← div_eq_mul_inv]
      change x - (t / r) • (x - y) = (t / r) • y + (1 - t / r) • x; module
    rw [hcombo, ← hΩo.interior_eq]
    exact hΩ.combo_closure_interior_mem_interior hy.1 (by rwa [hΩo.interior_eq])
      (div_nonneg ht.1 hr.le) (sub_pos.mpr ((div_lt_one hr).mpr ht.2)) (by ring)
  have hge : backwardExitTime Ω x ω ≤ r := by
    by_contra hlt
    have hmem := sub_smul_mem_of_lt_backwardExitTime hr.le (not_le.mp hlt)
    rw [hy_eq] at hmem; have h := hy.2; rw [hΩo.interior_eq] at h; exact h hmem
  rw [backwardEntryPoint_def, le_antisymm hge hle, hy_eq]

/-- Homeomorphism between `frontier Ω` and `UnitSphere 3` via `radialDir · x` and
`backwardEntryPoint Ω x ·` for a bounded open convex domain `Ω` and `x ∈ Ω`. -/
def frontierHomeomorphSphere {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) : frontier Ω ≃ₜ UnitSphere 3 := by
  have _ : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.mp
    (hΩb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  refine Continuous.homeoOfEquivCompactToT2 (f :=
    { toFun := fun y ↦ radialDir y.1 x
      invFun := fun ω ↦ ⟨backwardEntryPoint Ω x ω, backwardEntryPoint_mem_frontier hΩ hΩo hΩb hx ω⟩
      left_inv := fun y ↦ Subtype.ext (backwardEntryPoint_radialDir_eq hΩ hΩo hΩb hx y.2)
      right_inv := fun ω ↦ radialDir_backwardEntryPoint_eq hΩ hΩo hΩb hx ω }) ?_
  refine (continuousOn_radialDir_left x).comp_continuous continuous_subtype_val fun y ↦ ?_
  intro heq; have h := y.2.2; rw [hΩo.interior_eq, heq] at h; exact h hx

/-- Forward evaluation of `frontierHomeomorphSphere`. -/
@[simp] theorem coe_frontierHomeomorphSphere_apply {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) (y : frontier Ω) :
    frontierHomeomorphSphere hΩ hΩo hΩb hx y = radialDir y.1 x := (rfl)

/-- Inverse evaluation of `frontierHomeomorphSphere`. -/
@[simp] theorem coe_frontierHomeomorphSphere_symm_apply {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) (ω : UnitSphere 3) :
    ((frontierHomeomorphSphere hΩ hΩo hΩb hx).symm ω : EuclideanSpace ℝ (Fin 3)) =
      backwardEntryPoint Ω x ω := (rfl)

/-- Line-segment optical depth `∫_[x, y] κ` between `x` and `y` in `ℝ³`. -/
def segmentOpticalDepth (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ s in Ioo (0 : ℝ) ‖y - x‖, κ (x + (s / ‖y - x‖) • (y - x))

/-- Unfolding lemma for `segmentOpticalDepth`. -/
theorem segmentOpticalDepth_def (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    segmentOpticalDepth κ x y =
      ∫ s in Ioo (0 : ℝ) ‖y - x‖, κ (x + (s / ‖y - x‖) • (y - x)) := (rfl)

/-- Evaluating `segmentOpticalDepth` along a backward ray `y = x - s • ω.1` (`0 ≤ s`). -/
theorem segmentOpticalDepth_sub_smul (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (ω : UnitSphere 3) {s : ℝ} (hs : 0 ≤ s) :
    segmentOpticalDepth κ x (x - s • ω.1) = ∫ u in Ioo (0 : ℝ) s, κ (x - u • ω.1) := by
  rw [segmentOpticalDepth_def, show ‖(x - s • ω.1) - x‖ = s by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, norm_eq_of_mem_sphere ω, mul_one,
      Real.norm_of_nonneg hs]]
  rcases hs.eq_or_lt with rfl | hs0
  · simp
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  rw [sub_sub_cancel_left, smul_neg, smul_smul, div_mul_cancel₀ _ hs0.ne', ← sub_eq_add_neg]

/-- Symmetry of `segmentOpticalDepth`: `∫_[x, y] κ = ∫_[y, x] κ`. -/
theorem segmentOpticalDepth_symm (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    segmentOpticalDepth κ x y = segmentOpticalDepth κ y x := by
  rw [segmentOpticalDepth_def, segmentOpticalDepth_def, norm_sub_rev x y]
  set L : ℝ := ‖y - x‖
  rcases eq_or_ne L 0 with h0 | h0
  · simp [h0]
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (norm_nonneg (y - x)),
    ← intervalIntegral.integral_of_le (norm_nonneg (y - x))]
  have hsub := intervalIntegral.integral_comp_sub_left
    (f := fun s ↦ κ (x + (s / L) • (y - x))) (a := 0) (b := L) L
  rw [sub_self, sub_zero] at hsub; rw [← hsub]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have : (L - s) / L = 1 - s / L := by field_simp [h0]
  rw [show x + ((L - s) / L) • (y - x) = y + (s / L) • (x - y) by
    rw [this, sub_smul, one_smul, ← neg_sub y x, smul_neg]; abel]

/-- Additivity of `segmentOpticalDepth` along collinear points `z = x + t • (y - x)`. -/
theorem segmentOpticalDepth_collinear_add (κ : EuclideanSpace ℝ (Fin 3) → ℝ)
    {x y z : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hz : z = x + t • (y - x))
    (hint : IntegrableOn (fun s ↦ κ (x + (s / ‖y - x‖) • (y - x))) (Ioo (0 : ℝ) ‖y - x‖)) :
    segmentOpticalDepth κ x z + segmentOpticalDepth κ z y = segmentOpticalDepth κ x y := by
  set L : ℝ := ‖y - x‖
  rcases eq_or_ne L 0 with h0 | h0
  · obtain rfl : y = x := sub_eq_zero.mp (norm_eq_zero.mp h0); simp [hz, segmentOpticalDepth_def]
  have hLpos : 0 < L := lt_of_le_of_ne (norm_nonneg _) h0.symm
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hzx : z - x = t • (y - x) := by rw [hz, add_sub_cancel_left]
  have hyz : y - z = (1 - t) • (y - x) := by rw [hz]; module
  have hII : IntervalIntegrable (fun s ↦ κ (x + (s / L) • (y - x))) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hLpos.le).mpr hint
  have hI1 : segmentOpticalDepth κ x z =
      ∫ s in (0 : ℝ)..(t * L), κ (x + (s / L) • (y - x)) := by
    rw [segmentOpticalDepth_def,
      show ‖z - x‖ = t * L by rw [hzx, norm_smul, Real.norm_of_nonneg ht0],
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (mul_nonneg ht0 hLpos.le)]
    rcases ht0.eq_or_lt with rfl | ht0'
    · simp
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hzx, smul_smul, show s / (t * L) * t = s / L by field_simp [ht0'.ne', hLpos.ne']]
  have hI2 : segmentOpticalDepth κ z y = ∫ s in (t * L)..L, κ (x + (s / L) • (y - x)) := by
    rw [segmentOpticalDepth_def, show ‖y - z‖ = (1 - t) * L by
      rw [hyz, norm_smul, Real.norm_of_nonneg h1t], ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (mul_nonneg h1t hLpos.le)]
    rcases h1t.eq_or_lt with h1t0 | h1t0
    · have ht_eq : t = 1 := by linarith
      simp [ht_eq]
    have hshift := intervalIntegral.integral_comp_add_left
      (f := fun u ↦ κ (x + (u / L) • (y - x))) (a := 0) (b := (1 - t) * L) (t * L)
    rw [add_zero, show t * L + (1 - t) * L = L by ring] at hshift; rw [← hshift]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hyz' : y - (x + t • (y - x)) = (1 - t) • (y - x) := by rw [← hz, hyz]
    rw [hz, hyz', smul_smul, add_assoc, ← add_smul]
    congr 2; field_simp [h1t0.ne', hLpos.ne']
  rw [hI1, hI2, intervalIntegral.integral_add_adjacent_intervals
    (hII.mono_set (by
      rw [uIcc_of_le (mul_nonneg ht0 hLpos.le), uIcc_of_le hLpos.le]
      exact Icc_subset_Icc_right (mul_le_of_le_one_left hLpos.le ht1)))
    (hII.mono_set (by
      rw [uIcc_of_le (by nlinarith), uIcc_of_le hLpos.le]
      exact Icc_subset_Icc_left (mul_nonneg ht0 hLpos.le))),
    intervalIntegral.integral_of_le hLpos.le, integral_Ioc_eq_integral_Ioo, segmentOpticalDepth_def]

/-! ### 3. Polar-Coordinate Volume Integral Around an Interior Point -/

/-- Polar-coordinate integral over a bounded open convex domain `Ω` centered at `x ∈ Ω`. -/
theorem integral_convex_eq_integral_sphere_Ioo
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    {f : EuclideanSpace ℝ (Fin 3) → F} (hf : IntegrableOn f Ω) :
    ∫ y in Ω, f y =
      ∫ ω : UnitSphere 3,
        (∫ s in Ioo (0 : ℝ) (backwardExitTime Ω x ω), (s ^ 2) • f (x - s • ω.1))
          ∂sphereMeasure 3 := by
  have hint : Integrable (Ω.indicator f) volume := hf.integrable_indicator hΩo.measurableSet
  have hint' : Integrable (fun u ↦ Ω.indicator f (x - u)) volume := by
    simpa [sub_eq_add_neg] using (hint.comp_add_left x).comp_neg
  rw [← integral_indicator hΩo.measurableSet, ← integral_add_left_eq_self (Ω.indicator f) x,
    ← integral_neg_eq_self (fun u ↦ Ω.indicator f (x + u))]
  simp_rw [← sub_eq_add_neg]
  rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint', finrank_euclideanSpace_fin,
    ← sphereMeasure_def]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  have hcongr : ∀ s ∈ Ioi (0 : ℝ), s ^ (3 - 1) • Ω.indicator f (x - s • ω.1) =
      (Iio (backwardExitTime Ω x ω)).indicator (fun s ↦ (s ^ 2) • f (x - s • ω.1)) s := by
    intro s (hs : 0 < s)
    by_cases hlt : s < backwardExitTime Ω x ω
    · rw [indicator_of_mem (mem_Iio.mpr hlt),
        indicator_of_mem (sub_smul_mem_of_lt_backwardExitTime hs.le hlt)]
    · rw [indicator_of_notMem (mem_Iio.not.mpr hlt),
        indicator_of_notMem (sub_smul_notMem_of_ge_backwardExitTime hΩ hΩo hΩb hx (not_lt.mp hlt)),
        smul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio]

/-! ### 4. Gauss–Green Boundary-to-Sphere Change of Variables -/

private lemma hasFDerivAt_inv_norm_cube_smul {x y : EuclideanSpace ℝ (Fin 3)} (hyx : y ≠ x) :
    HasFDerivAt (fun z ↦ ‖z - x‖ ^ (-3 : ℝ) • (z - x))
      (‖y - x‖ ^ (-3 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
        ((-3 * ‖y - x‖ ^ (-5 : ℝ)) • innerSL ℝ (y - x)).smulRight (y - x)) y := by
  have hsq : HasFDerivAt (fun z ↦ ‖z - x‖ ^ 2) (2 • innerSL ℝ (y - x)) y :=
    ((hasFDerivAt_id y).sub_const x).norm_sq
  have hrpow := hsq.rpow_const (p := (-3 / 2 : ℝ))
    (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx))))
  have hfun : (fun z : EuclideanSpace ℝ (Fin 3) ↦ (‖z - x‖ ^ 2) ^ (-3 / 2 : ℝ)) =
      fun z ↦ ‖z - x‖ ^ (-3 : ℝ) := funext fun z ↦ by
    rw [← Real.rpow_natCast ‖z - x‖ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  have hpow5 : (‖y - x‖ ^ 2) ^ (-3 / 2 - 1 : ℝ) = ‖y - x‖ ^ (-5 : ℝ) := by
    rw [← Real.rpow_natCast ‖y - x‖ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  have hsmul : ((-3 / 2 : ℝ) * ‖y - x‖ ^ (-5 : ℝ)) • (2 • innerSL ℝ (y - x)) =
      (-3 * ‖y - x‖ ^ (-5 : ℝ)) • innerSL ℝ (y - x) := by
    ext v; simp; ring
  rw [hfun, hpow5, hsmul] at hrpow
  refine (hrpow.smul ((hasFDerivAt_id y).sub_const x)).congr_fderiv ?_
  ext v; simp [ContinuousLinearMap.smulRight_apply]

private lemma trace_fderiv_inv_norm_cube_smul {x y : EuclideanSpace ℝ (Fin 3)} (hyx : y ≠ x) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
      (fderiv ℝ (fun z ↦ ‖z - x‖ ^ (-3 : ℝ) • (z - x)) y :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 0 := by
  rw [(hasFDerivAt_inv_norm_cube_smul hyx).fderiv]
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (-3 * ‖y - x‖ ^ (-5 : ℝ)) • innerSL ℝ (y - x)
  have hsr : ((L.smulRight (y - x) : _ →L[ℝ] _) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ).smulRight (y - x) := LinearMap.ext fun _ ↦ rfl
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.coe_id, map_add, map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin,
    smul_eq_mul, hsr, LinearMap.trace_smulRight]
  have hLy : L (y - x) = -3 * ‖y - x‖ ^ (-3 : ℝ) := by
    simp only [L, smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      smul_eq_mul, mul_assoc]
    rw [← Real.rpow_natCast ‖y - x‖ 2, ← Real.rpow_add (norm_pos_iff.mpr (sub_ne_zero.mpr hyx))]
    norm_num
  change ‖y - x‖ ^ (-3 : ℝ) * 3 + L (y - x) = 0
  rw [hLy]; ring

private lemma contDiffAt_radialDir_sub {x y : EuclideanSpace ℝ (Fin 3)} (hyx : y ≠ x) :
    ContDiffAt ℝ 1 (fun z ↦ ‖z - x‖⁻¹ • (z - x)) y :=
  ((contDiffAt_norm ℝ (sub_ne_zero.mpr hyx)).comp y (contDiffAt_id.sub contDiffAt_const)).inv
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx)) |>.smul (contDiffAt_id.sub contDiffAt_const)

private lemma ray_deriv_radialCutoff_mul {δ : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) → ℝ} (hh : ContDiff ℝ 1 h)
    {x y : EuclideanSpace ℝ (Fin 3)} (hyx : y ≠ x) :
    let η_in : ℝ → ℝ := fun r ↦ Real.smoothTransition ((r - δ) / δ)
    let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ η_in ‖z - x‖ * h (‖z - x‖⁻¹ • (z - x))
    DifferentiableAt ℝ g y ∧
      fderiv ℝ g y (y - x) = deriv η_in ‖y - x‖ * ‖y - x‖ * h (‖y - x‖⁻¹ • (y - x)) := by
  intro η_in g
  have hη : ContDiff ℝ 1 η_in := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hgd : DifferentiableAt ℝ g y :=
    ((hη.contDiffAt.comp y ((contDiffAt_norm ℝ (sub_ne_zero.mpr hyx)).comp y
      (contDiffAt_id.sub contDiffAt_const))).mul
      (hh.contDiffAt.comp y (contDiffAt_radialDir_sub hyx))).differentiableAt one_ne_zero
  refine ⟨hgd, ?_⟩
  have hline : HasDerivAt (fun t : ℝ ↦ g (x + t • (y - x))) (fderiv ℝ g y (y - x)) 1 := by
    have hray : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).smul_const (y - x)).const_add x
    have hgd' : HasFDerivAt g (fderiv ℝ g y) (x + (1 : ℝ) • (y - x)) := by
      simpa using hgd.hasFDerivAt
    exact hgd'.comp_hasDerivAt 1 hray
  have hev : (fun t : ℝ ↦ g (x + t • (y - x))) =ᶠ[𝓝 (1 : ℝ)]
      fun t : ℝ ↦ η_in (t * ‖y - x‖) * h (‖y - x‖⁻¹ • (y - x)) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t (ht : 0 < t)
    have hnormt : ‖(x + t • (y - x)) - x‖ = t * ‖y - x‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    have hdir : ‖(x + t • (y - x)) - x‖⁻¹ • ((x + t • (y - x)) - x) = ‖y - x‖⁻¹ • (y - x) := by
      rw [hnormt, add_sub_cancel_left, mul_inv, smul_smul,
        show t⁻¹ * ‖y - x‖⁻¹ * t = ‖y - x‖⁻¹ by field_simp [ht.ne']]
    simp only [g]; rw [hdir, hnormt]
  have hη_diff : HasDerivAt (fun t : ℝ ↦ η_in (t * ‖y - x‖)) (deriv η_in ‖y - x‖ * ‖y - x‖) 1 := by
    have hmul : HasDerivAt (fun t : ℝ ↦ t * ‖y - x‖) ‖y - x‖ 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const ‖y - x‖
    simpa [Function.comp_def] using
      ((hη.differentiable one_ne_zero (1 * ‖y - x‖)).hasDerivAt.comp (1 : ℝ) hmul)
  exact hline.unique ((hη_diff.mul_const _).congr_of_eventuallyEq hev)

private lemma integral_deriv_smoothTransition_sub {δ : ℝ} (hδ : 0 < δ) :
    ∫ s in Ioi (0 : ℝ), deriv (fun r : ℝ ↦ Real.smoothTransition ((r - δ) / δ)) s = 1 := by
  let η_in : ℝ → ℝ := fun r ↦ Real.smoothTransition ((r - δ) / δ)
  have hη_cd : ContDiff ℝ 1 η_in := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hzero_le : ∀ r ≤ (0 : ℝ), deriv η_in r = 0 := fun r hr ↦ by
    have hev : η_in =ᶠ[𝓝 r] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hr hδ)] with s hs
      exact Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.le) hδ.le)
    rw [hev.deriv_eq, deriv_const]
  have hzero_ge : ∀ r, 3 * δ ≤ r → deriv η_in r = 0 := fun r hr ↦ by
    have hev : η_in =ᶠ[𝓝 r] fun _ ↦ 1 := by
      filter_upwards [Ioi_mem_nhds (by linarith : 2 * δ < r)] with s hs
      have hs' : 2 * δ < s := hs.out
      exact Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr (by linarith))
    rw [hev.deriv_eq, deriv_const]
  have hset : ∫ s in Ioi (0 : ℝ), deriv η_in s = ∫ s in (0 : ℝ)..(3 * δ), deriv η_in s := by
    rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ hzero_le s (not_lt.mp hs),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_]
    simp only [mem_Ioo, not_and_or, not_lt] at hs
    rcases hs with hs0 | hs2
    · exact hzero_le s hs0
    · exact hzero_ge s hs2
  rw [hset, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ (hη_cd.differentiable one_ne_zero s).hasDerivAt)
    ((hη_cd.continuous_deriv le_rfl).intervalIntegrable _ _)]
  simp only [η_in]
  rw [show (3 * δ - δ) / δ = 2 by field_simp [hδ.ne']; ring,
    show (0 - δ) / δ = -1 by simp [hδ.ne'],
    Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.zero_of_nonpos (by norm_num), sub_zero]

/-- **Gauss–Green boundary-to-sphere change of variables** for `C¹` test functions on `ℝ³`. -/
theorem integral_sphere_eq_integral_frontier_of_contDiff
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    {h : EuclideanSpace ℝ (Fin 3) → ℝ} (hh : ContDiff ℝ 1 h) :
    ∫ ω : UnitSphere 3, h ω.1 ∂sphereMeasure 3 =
      ∫ y in frontier Ω,
        h (radialDir x y).1 * (‖y - x‖ ^ (-3 : ℝ) * ⟪y - x, domainOuterNormal Ω y⟫_ℝ)
          ∂μHE[2] := by
  obtain ⟨r₀, hr₀, hball0⟩ := Metric.mem_nhds_iff.mp (hΩo.mem_nhds hx)
  set δ : ℝ := r₀ / 3
  have hδ : 0 < δ := by positivity
  obtain ⟨R₀, hR₀0, hR₀⟩ := hΩb.subset_ball_lt 0 x
  set R : ℝ := max (R₀ + 1) r₀
  have hcl_sub : closure Ω ⊆ ball x R :=
    (closure_minimal (hR₀.trans ball_subset_closedBall) isClosed_closedBall).trans
      (closedBall_subset_ball ((lt_add_one R₀).trans_le (le_max_left _ _)))
  obtain ⟨η_out, hη_out_cd, -, -, hη_out0, hη_out1, -⟩ :=
    TauCeti.exists_contDiff_antitone_cutoff (a := R) (b := R + 1) (v := 1) (by linarith) zero_le_one
  let η_in : ℝ → ℝ := fun r ↦ Real.smoothTransition ((r - δ) / δ)
  let η : ℝ → ℝ := fun r ↦ η_in r * η_out r
  have hη_cd : ContDiff ℝ 1 η :=
    (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (hη_out_cd.of_le (WithTop.coe_le_coe.mpr le_top))
  let φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun y ↦ (η ‖y - x‖ * h (radialDir x y).1 * ‖y - x‖ ^ (-3 : ℝ)) • (y - x)
  have hφ_zero_ball : ∀ y ∈ ball x δ, φ y = 0 := fun y hy ↦ by
    have hle : (‖y - x‖ - δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (by simpa [mem_ball, dist_eq_norm] using hy.le)) hδ.le
    simp [φ, η, η_in, Real.smoothTransition.zero_of_nonpos hle]
  have hφ_cd : ContDiff ℝ 1 φ := by
    rw [contDiff_iff_contDiffAt]; intro y
    rcases eq_or_ne y x with rfl | hyx
    · exact contDiffAt_const.congr_of_eventuallyEq
        (eventually_of_mem (ball_mem_nhds y hδ) hφ_zero_ball)
    · have hw0 : y - x ≠ 0 := sub_ne_zero.mpr hyx
      have hrpow : ContDiffAt ℝ 1 (fun z ↦ ‖z - x‖ ^ (-3 : ℝ)) y := by
        have hsq : ContDiffAt ℝ 1 (fun z ↦ (‖z - x‖ ^ 2) ^ (-3 / 2 : ℝ)) y :=
          ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ).rpow_const_of_ne
            (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw0))
        refine hsq.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [← Real.rpow_natCast ‖z - x‖ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
      refine ((((hη_cd.contDiffAt.comp y ((contDiffAt_norm ℝ hw0).comp y
        (contDiffAt_id.sub (contDiffAt_const (c := x))))).mul (hh.contDiffAt.comp y
        (contDiffAt_radialDir_sub hyx))).mul hrpow).smul
        (contDiffAt_id.sub (contDiffAt_const (c := x)))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hyx] with z (hzx : z ≠ x)
      simp only [φ, coe_radialDir_of_ne hzx]; rfl
  have hφ_cs : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall x (R + 1)) fun y hy ↦ by_contra fun hnot ↦ by
      have hle : R + 1 ≤ ‖y - x‖ :=
        le_of_not_ge (by simpa [mem_closedBall, dist_eq_norm] using hnot)
      exact hy (by simp [φ, η, hη_out0 _ hle])
  have hloc : LocallyIntegrableOn (Ω.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ))
      (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) volume :=
    ((locallyIntegrable_const (1 : ℝ)).indicator hΩo.measurableSet).locallyIntegrableOn _
  have hper_fin : TauCeti.perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω < ∞ := by
    rw [Convex.perimeter_eq_euclideanHausdorffMeasure_frontier_inter hΩ hΩo ⊤]
    simpa [finrank_euclideanSpace_fin] using
      Convex.euclideanHausdorffMeasure_frontier_lt_top_of_isOpen hΩ hΩo hΩb
  have hfin : ∀ K : Set (EuclideanSpace ℝ (Fin 3)),
      IsCompact K → K ⊆ ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set _) →
      ∃ U : Opens (EuclideanSpace ℝ (Fin 3)), K ⊆ (U : Set _) ∧
        TauCeti.totalVariationOn volume U (Ω.indicator 1) ≠ ∞ := fun K _ _ ↦
    ⟨⊤, subset_univ K, by rw [← TauCeti.perimeter_def]; exact hper_fin.ne⟩
  have hgg := TauCeti.integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal
    hloc hfin hφ_cd hφ_cs (subset_univ _)
  have hdiv_eq : (fun y ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
      (fderiv ℝ φ y : _ →ₗ[ℝ] _) * Ω.indicator 1 y) =
      fun y ↦ deriv η_in ‖y - x‖ * ‖y - x‖ ^ (-2 : ℝ) * h (radialDir x y).1 := by
    ext y
    rcases lt_or_ge ‖y - x‖ δ with hyd | hyd
    · have h0 : fderiv ℝ φ y = 0 := (EventuallyEq.fderiv_eq (eventually_of_mem
        (isOpen_ball.mem_nhds (by simpa [mem_ball, dist_eq_norm] using hyd)) hφ_zero_ball)).trans
        (by simp)
      have hη0 : deriv η_in ‖y - x‖ = 0 := by
        have hev : η_in =ᶠ[𝓝 ‖y - x‖] fun _ ↦ 0 := by
          filter_upwards [Iio_mem_nhds hyd] with r hr
          exact Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.le) hδ.le)
        rw [hev.deriv_eq, deriv_const]
      simp [h0, hη0]
    · have hyx : y ≠ x := fun heq ↦ by rw [heq, sub_self, norm_zero] at hyd; linarith
      by_cases hyΩ : y ∈ Ω
      · have hyR : y ∈ ball x R := hcl_sub (subset_closure hyΩ)
        have hev : φ =ᶠ[𝓝 y] fun z ↦ (η_in ‖z - x‖ * h (‖z - x‖⁻¹ • (z - x))) •
            (‖z - x‖ ^ (-3 : ℝ) • (z - x)) := by
          filter_upwards [(isOpen_ball.inter isOpen_ne).mem_nhds ⟨hyR, hyx⟩] with z hz
          have h1 : η_out ‖z - x‖ = 1 :=
            hη_out1 _ (by simpa [mem_ball, dist_eq_norm] using hz.1.le)
          simp only [φ, η, h1, one_mul, coe_radialDir_of_ne hz.2, smul_smul, mul_assoc]
        have hgd := ray_deriv_radialCutoff_mul (δ := δ) hh hyx
        have hfd : fderiv ℝ φ y =
            (η_in ‖y - x‖ * h (‖y - x‖⁻¹ • (y - x))) •
              fderiv ℝ (fun z ↦ ‖z - x‖ ^ (-3 : ℝ) • (z - x)) y +
            (fderiv ℝ (fun z ↦ η_in ‖z - x‖ * h (‖z - x‖⁻¹ • (z - x))) y).smulRight
              (‖y - x‖ ^ (-3 : ℝ) • (y - x)) := by
          rw [hev.fderiv_eq]
          have hsm := (hgd.1.hasFDerivAt.smul (hasFDerivAt_inv_norm_cube_smul hyx)).fderiv
          rw [← (hasFDerivAt_inv_norm_cube_smul hyx).fderiv] at hsm
          exact hsm
        rw [hfd, indicator_of_mem hyΩ, Pi.one_apply, mul_one]
        set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
          fderiv ℝ (fun z ↦ η_in ‖z - x‖ * h (‖z - x‖⁻¹ • (z - x))) y
        have hsr : ((L.smulRight (‖y - x‖ ^ (-3 : ℝ) • (y - x)) :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
            EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
            (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ).smulRight (‖y - x‖ ^ (-3 : ℝ) • (y - x)) :=
          LinearMap.ext fun _ ↦ rfl
        simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
          map_add, map_smul, trace_fderiv_inv_norm_cube_smul hyx, smul_zero, zero_add, hsr,
          LinearMap.trace_smulRight, coe_radialDir_of_ne hyx]
        change ‖y - x‖ ^ (-3 : ℝ) * L (y - x) = _
        rw [show L (y - x) = deriv η_in ‖y - x‖ * ‖y - x‖ * h (‖y - x‖⁻¹ • (y - x)) from hgd.2]
        have hr2 : ‖y - x‖ * ‖y - x‖ ^ (-3 : ℝ) = ‖y - x‖ ^ (-2 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one ‖y - x‖]
          rw [← Real.rpow_add (norm_pos_iff.mpr (sub_ne_zero.mpr hyx))]; norm_num
        calc ‖y - x‖ ^ (-3 : ℝ) * (deriv η_in ‖y - x‖ * ‖y - x‖ * h (‖y - x‖⁻¹ • (y - x)))
            = deriv η_in ‖y - x‖ * (‖y - x‖ * ‖y - x‖ ^ (-3 : ℝ)) * h (‖y - x‖⁻¹ • (y - x)) := by
              ring
          _ = deriv η_in ‖y - x‖ * ‖y - x‖ ^ (-2 : ℝ) * h (‖y - x‖⁻¹ • (y - x)) := by rw [hr2]
      · have hyr₀ : r₀ ≤ ‖y - x‖ :=
          by_contra fun hlt ↦ hyΩ (hball0 (by simpa [mem_ball, dist_eq_norm] using hlt))
        have h3δ : 3 * δ = r₀ := by dsimp [δ]; ring
        have hη1 : deriv η_in ‖y - x‖ = 0 := by
          have hev : η_in =ᶠ[𝓝 ‖y - x‖] fun _ ↦ 1 := by
            filter_upwards [Ioi_mem_nhds (by linarith : 2 * δ < ‖y - x‖)] with r hr
            rw [mem_Ioi] at hr
            exact Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr (by linarith))
          rw [hev.deriv_eq, deriv_const]
        simp [indicator_of_notMem hyΩ, hη1]
  have hint_tr : Integrable (fun y ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
      (fderiv ℝ φ y : _ →ₗ[ℝ] _)) volume := by
    convert ((TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 3))).continuous.comp
      (hφ_cd.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport (μ := volume)
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (R + 2))
        fun y hy ↦ by_contra fun hnot ↦ by
          have hgt : R + 1 < ‖y - x‖ := by
            have : R + 2 < ‖y - x‖ := by simpa [mem_closedBall, dist_eq_norm] using hnot
            linarith
          have hev_zero : φ =ᶠ[𝓝 y] fun _ ↦ (0 : EuclideanSpace ℝ (Fin 3)) :=
            eventually_of_mem ((isOpen_lt continuous_const
              (continuous_id.sub (continuous_const (y := x))).norm).mem_nhds hgt)
              fun z (hz : R + 1 < ‖z - x‖) ↦ by simp [φ, η, hη_out0 _ hz.le]
          have h0 : fderiv ℝ φ y = 0 := hev_zero.fderiv_eq.trans (by simp)
          exact hy (by simp [h0])) using 2 with y
    exact (TauCeti.traceCLM_apply _).symm
  have hlhs_polar : ∫ y, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
      (fderiv ℝ φ y : _ →ₗ[ℝ] _) * Ω.indicator 1 y =
      ∫ ω : UnitSphere 3, h ω.1 ∂sphereMeasure 3 := by
    have hint_lhs : Integrable (fun y ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
        (fderiv ℝ φ y : _ →ₗ[ℝ] _) * Ω.indicator 1 y) volume := by
      have heq : (fun y ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
          (fderiv ℝ φ y : _ →ₗ[ℝ] _) * Ω.indicator 1 y) =
          Ω.indicator (fun y ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
            (fderiv ℝ φ y : _ →ₗ[ℝ] _)) := by
        ext y; by_cases hy : y ∈ Ω <;> simp [hy]
      rw [heq]; exact hint_tr.indicator hΩo.measurableSet
    have hint_trans : Integrable (fun u ↦ deriv η_in ‖(x + u) - x‖ * ‖(x + u) - x‖ ^ (-2 : ℝ) *
        h (radialDir x (x + u)).1) volume := by
      convert hint_lhs.comp_add_left x using 2 with u
      exact (congr_fun hdiv_eq (x + u)).symm
    rw [← integral_add_left_eq_self _ x,
      show (fun x_1 ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
          (fderiv ℝ φ (x + x_1) : _ →ₗ[ℝ] _) * Ω.indicator 1 (x + x_1)) =
        fun u ↦ deriv η_in ‖(x + u) - x‖ * ‖(x + u) - x‖ ^ (-2 : ℝ) *
          h (radialDir x (x + u)).1 from funext fun u ↦ congr_fun hdiv_eq (x + u),
      TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint_trans, finrank_euclideanSpace_fin,
      ← sphereMeasure_def]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    have hray : ∀ s ∈ Ioi (0 : ℝ), s ^ (3 - 1) • (deriv η_in ‖(x + s • ω.1) - x‖ *
        ‖(x + s • ω.1) - x‖ ^ (-2 : ℝ) * h (radialDir x (x + s • ω.1)).1) =
        deriv η_in s * h ω.1 := fun s (hs : 0 < s) ↦ by
      have hsn : ‖(x + s • ω.1) - x‖ = s := by
        rw [add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere ω, mul_one,
          Real.norm_of_nonneg hs.le]
      have hdir : radialDir x (x + s • ω.1) = ω := Subtype.ext (by
        have hω0 : ω.1 ≠ 0 := fun h0 ↦ by
          have hn := mem_sphere_zero_iff_norm.mp ω.2
          rw [h0, norm_zero] at hn
          norm_num at hn
        rw [coe_radialDir_of_ne (by simpa [sub_ne_zero] using smul_ne_zero hs.ne' hω0),
          add_sub_cancel_left,
          show ‖s • ω.1‖ = s by simpa [add_sub_cancel_left] using hsn, smul_smul,
          inv_mul_cancel₀ hs.ne', one_smul])
      rw [hsn, hdir, smul_eq_mul]
      have hpow : (s ^ (3 - 1) : ℝ) * s ^ (-2 : ℝ) = 1 := by
        rw [← Real.rpow_natCast s (3 - 1), ← Real.rpow_add hs]; norm_num
      calc s ^ (3 - 1) * (deriv η_in s * s ^ (-2 : ℝ) * h ω.1)
          = deriv η_in s * (s ^ (3 - 1) * s ^ (-2 : ℝ)) * h ω.1 := by ring
        _ = deriv η_in s * h ω.1 := by rw [hpow, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioi hray, integral_mul_const,
      integral_deriv_smoothTransition_sub hδ, one_mul]
  have hemb : MeasurableEmbedding ((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) →
      EuclideanSpace ℝ (Fin 3)) := MeasurableEmbedding.subtype_coe isOpen_univ.measurableSet
  have hrhs_front : ∫ y : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))),
      ⟪φ y, TauCeti.outerNormal volume ⊤ Ω y⟫ ∂TauCeti.variationMeasure volume ⊤ (Ω.indicator 1) =
      ∫ y in frontier Ω,
        h (radialDir x y).1 * (‖y - x‖ ^ (-3 : ℝ) * ⟪y - x, domainOuterNormal Ω y⟫_ℝ) ∂μHE[2] := by
    simp_rw [← domainOuterNormal_def]
    rw [← hemb.integral_map (fun y ↦ ⟪φ y, domainOuterNormal Ω y⟫),
      hΩ.map_variationMeasure_eq_euclideanHausdorffMeasure_restrict_frontier hΩo,
      finrank_euclideanSpace_fin]
    refine setIntegral_congr_fun measurableSet_frontier fun y hy ↦ ?_
    have hyΩ : y ∉ Ω := by have := hy.2; rwa [hΩo.interior_eq] at this
    have hyr₀ : r₀ ≤ ‖y - x‖ :=
      by_contra fun hlt ↦ hyΩ (hball0 (by simpa [mem_ball, dist_eq_norm] using hlt))
    have hyR : ‖y - x‖ ≤ R := by simpa [mem_ball, dist_eq_norm] using (hcl_sub hy.1).le
    have h3δ : 3 * δ = r₀ := by dsimp [δ]; ring
    have hη_eq : η ‖y - x‖ = 1 := by
      dsimp only [η, η_in]
      rw [Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr (by linarith)),
        hη_out1 _ hyR, mul_one]
    simp only [φ, hη_eq, one_mul, inner_smul_left, starRingEnd_apply, star_trivial, mul_assoc]
  exact hlhs_polar.symm.trans (hgg.trans hrhs_front)

private lemma frontier_aestronglyMeasurable_and_norm_outerNormal
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) :
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 3)) := μHE[2].restrict (frontier Ω)
    μ₀ Set.univ < ∞ ∧ AEStronglyMeasurable (domainOuterNormal Ω) μ₀ ∧
      ∀ᵐ y ∂μ₀, ‖domainOuterNormal Ω y‖ = 1 := by
  have hfin_front : (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))) (frontier Ω) < ∞ := by
    simpa [finrank_euclideanSpace_fin] using hΩ.euclideanHausdorffMeasure_frontier_lt_top_of_isOpen
      hΩo hΩb
  let ν := TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) (Ω.indicator 1)
  have hemb : MeasurableEmbedding ((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) →
      EuclideanSpace ℝ (Fin 3)) := MeasurableEmbedding.subtype_coe isOpen_univ.measurableSet
  have hmap : ν.map ((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) → _) =
      (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (frontier Ω) := by
    simpa [finrank_euclideanSpace_fin] using
      hΩ.map_variationMeasure_eq_euclideanHausdorffMeasure_restrict_frontier hΩo
  have hν_top : ν Set.univ ≠ ∞ := by
    have : ν Set.univ = (ν.map Subtype.val) Set.univ := by
      rw [Measure.map_apply hemb.measurable MeasurableSet.univ, preimage_univ]
    rw [this, hmap, Measure.restrict_apply_univ]; exact hfin_front.ne
  refine ⟨by rw [Measure.restrict_apply_univ]; exact hfin_front, ?_, ?_⟩
  · rw [← hmap, hemb.aestronglyMeasurable_map_iff]
    have hint_n : Integrable (fun y : (⊤ : Opens _) ↦ domainOuterNormal Ω y) ν := by
      have h := TauCeti.integrableOn_outerNormal hν_top
      rw [integrableOn_univ] at h
      convert h; rfl
    exact hint_n.aestronglyMeasurable
  · rw [← hmap, hemb.ae_map_iff]
    filter_upwards [TauCeti.ae_mem_reducedBoundary] with y hy
    exact TauCeti.norm_outerNormal hy

private lemma integrableOn_frontier_normalKernel {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) :
    IntegrableOn (fun y ↦ ‖y - x‖ ^ (-3 : ℝ) * ⟪y - x, domainOuterNormal Ω y⟫_ℝ)
      (frontier Ω) μHE[2] := by
  obtain ⟨hfin, haes, hae1⟩ := frontier_aestronglyMeasurable_and_norm_outerNormal hΩ hΩo hΩb
  have _ : IsFiniteMeasure ((μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (frontier Ω)) :=
    ⟨hfin⟩
  obtain ⟨r₀, hr₀, hball0⟩ := Metric.mem_nhds_iff.mp (hΩo.mem_nhds hx)
  refine Integrable.of_bound ?_ (r₀ ^ (-2 : ℝ)) ?_
  · have hm1 : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - x‖ ^ (-3 : ℝ))
        ((μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (frontier Ω)) :=
      (((continuous_id.sub continuous_const).norm.measurable.pow_const
        (-3 : ℝ)).aestronglyMeasurable).restrict
    have hm2 : AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪y - x, domainOuterNormal Ω y⟫_ℝ)
        ((μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (frontier Ω)) :=
      (((continuous_id.sub continuous_const).measurable.aestronglyMeasurable).restrict).inner haes
    exact hm1.mul hm2
  · filter_upwards [ae_restrict_mem measurableSet_frontier, hae1] with y hy hn1
    have hyΩ : y ∉ Ω := by have := hy.2; rwa [hΩo.interior_eq] at this
    have hyr₀ : r₀ ≤ ‖y - x‖ :=
      by_contra fun hlt ↦ hyΩ (hball0 (by simpa [mem_ball, dist_eq_norm] using hlt))
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc ‖y - x‖ ^ (-3 : ℝ) * |⟪y - x, domainOuterNormal Ω y⟫_ℝ|
        ≤ ‖y - x‖ ^ (-3 : ℝ) * (‖y - x‖ * ‖domainOuterNormal Ω y‖) := by
          gcongr; exact abs_real_inner_le_norm _ _
      _ = ‖y - x‖ ^ (-2 : ℝ) := by
          rw [hn1, mul_one,
            show ‖y - x‖ ^ (-3 : ℝ) * ‖y - x‖ = ‖y - x‖ ^ (1 : ℝ) * ‖y - x‖ ^ (-3 : ℝ) by
              rw [Real.rpow_one, mul_comm],
            ← Real.rpow_add (hr₀.trans_le hyr₀)]; norm_num
      _ ≤ r₀ ^ (-2 : ℝ) := Real.rpow_le_rpow_of_nonpos hr₀ hyr₀ (by norm_num)

/-- **Gauss–Green boundary-to-sphere change of variables** for all continuous `g : S² → ℝ`. -/
theorem integral_sphere_eq_integral_frontier_continuous
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    {g : UnitSphere 3 → ℝ} (hg : Continuous g) :
    ∫ ω : UnitSphere 3, g ω ∂sphereMeasure 3 =
      ∫ y in frontier Ω,
        g (radialDir x y) * (‖y - x‖ ^ (-3 : ℝ) * ⟪y - x, domainOuterNormal Ω y⟫_ℝ) ∂μHE[2] := by
  let coord : Fin 3 → C(UnitSphere 3, ℝ) := fun i ↦
    ⟨fun ω ↦ ω.1.ofLp i, (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp
      continuous_subtype_val⟩
  let A : Subalgebra ℝ C(UnitSphere 3, ℝ) := Algebra.adjoin ℝ (Set.range coord)
  have hsep : A.SeparatesPoints := fun ω₁ ω₂ hne ↦ by
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, ω₁.1.ofLp i ≠ ω₂.1.ofLp i :=
      by_contra fun hall ↦ hne (Subtype.ext (PiLp.ext (by simpa using hall)))
    exact ⟨coord i, ⟨coord i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩, hi⟩
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let w : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦
    ‖y - x‖ ^ (-3 : ℝ) * ⟪y - x, domainOuterNormal Ω y⟫_ℝ
  have hw := integrableOn_frontier_normalKernel hΩ hΩo hΩb hx
  let L₁₀ : C(UnitSphere 3, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ ω : UnitSphere 3, f ω ∂sphereMeasure 3
      map_add' := fun f₁ f₂ ↦ integral_add
        (f₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (f₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c f ↦ integral_smul c f }
  have hsub : frontier Ω ⊆ ({x}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := fun y hy (heq : y = x) ↦
    absurd hx (by have := hy.2; rwa [hΩo.interior_eq, heq] at this)
  have hint_f : ∀ f : C(UnitSphere 3, ℝ), IntegrableOn (fun y ↦ f (radialDir x y) * w y)
      (frontier Ω) μHE[2] := fun f ↦ (hw.norm.const_mul ‖f‖).mono' (by
    have hfc : AEStronglyMeasurable (fun y ↦ f (radialDir x y))
        ((μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (frontier Ω)) :=
      ((f.continuous.comp_continuousOn (continuousOn_radialDir x)).aestronglyMeasurable
        (measurableSet_singleton x).compl).mono_measure (Measure.restrict_mono hsub le_rfl)
    exact hfc.mul hw.aestronglyMeasurable)
    (ae_of_all _ fun y ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _))
  let L₂₀ : C(UnitSphere 3, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ y in frontier Ω, f (radialDir x y) * w y ∂μHE[2]
      map_add' := fun f₁ f₂ ↦ by
        simp_rw [ContinuousMap.add_apply, add_mul]; exact integral_add (hint_f f₁) (hint_f f₂)
      map_smul' := fun c f ↦ by simp [smul_eq_mul, mul_assoc, integral_const_mul] }
  let L₁ : C(UnitSphere 3, ℝ) →L[ℝ] ℝ := L₁₀.mkContinuous (sphereArea 3) fun f ↦
    (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦
      norm_nonneg _) (integrable_const _) (ae_of_all _ fun ω ↦ f.norm_coe_le_norm ω)).trans_eq
      (by rw [integral_const, smul_eq_mul, sphereArea_def, mul_comm]))
  let L₂ : C(UnitSphere 3, ℝ) →L[ℝ] ℝ :=
    L₂₀.mkContinuous (∫ y in frontier Ω, ‖w y‖ ∂μHE[2]) fun f ↦
      (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦
        norm_nonneg _) (hw.norm.const_mul ‖f‖) (ae_of_all _ fun y ↦ by
          dsimp only
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _)
            (norm_nonneg _))).trans_eq (by rw [integral_const_mul, mul_comm]))
  have hA : (A : Set C(UnitSphere 3, ℝ)) ⊆ {f | L₁ f = L₂ f} := fun f hf ↦ by
    have hex : ∃ h : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ 1 h ∧
        ∀ ω : UnitSphere 3, f ω = h ω.1 := by
      induction hf using Algebra.adjoin_induction with
      | mem _ hm =>
        obtain ⟨i, rfl⟩ := hm
        exact ⟨fun y ↦ y.ofLp i, (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff, fun _ ↦ rfl⟩
      | algebraMap r => exact ⟨fun _ ↦ r, contDiff_const, fun _ ↦ rfl⟩
      | add _ _ _ _ ih₁ ih₂ =>
        obtain ⟨h₁, hh₁, he₁⟩ := ih₁; obtain ⟨h₂, hh₂, he₂⟩ := ih₂
        exact ⟨h₁ + h₂, hh₁.add hh₂, fun ω ↦ by simp [he₁ ω, he₂ ω]⟩
      | mul _ _ _ _ ih₁ ih₂ =>
        obtain ⟨h₁, hh₁, he₁⟩ := ih₁; obtain ⟨h₂, hh₂, he₂⟩ := ih₂
        exact ⟨h₁ * h₂, hh₁.mul hh₂, fun ω ↦ by simp [he₁ ω, he₂ ω]⟩
    obtain ⟨h, hh, he⟩ := hex
    change L₁₀ f = L₂₀ f
    simpa only [L₁₀, L₂₀, LinearMap.coe_mk, AddHom.coe_mk, he, w] using
      integral_sphere_eq_integral_frontier_of_contDiff hΩ hΩo hΩb hx hh
  exact closure_minimal hA (isClosed_eq L₁.continuous L₂.continuous)
    (by rw [← Subalgebra.topologicalClosure_coe, htop]; trivial :
      (⟨g, hg⟩ : C(UnitSphere 3, ℝ)) ∈ closure (A : Set C(UnitSphere 3, ℝ)))

/-- Outwardness of `domainOuterNormal Ω` on `frontier Ω` relative to any `x ∈ Ω`:
`0 ≤ ⟪y - x, domainOuterNormal Ω y⟫_ℝ` for `μHE[2]`-almost every `y ∈ frontier Ω`. -/
theorem ae_inner_sub_domainOuterNormal_nonneg
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) :
    ∀ᵐ y ∂((μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (frontier Ω)),
      0 ≤ ⟪y - x, domainOuterNormal Ω y⟫_ℝ := by
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 3)) := μHE[2].restrict (frontier Ω)
  have hfin := (frontier_aestronglyMeasurable_and_norm_outerNormal hΩ hΩo hΩb).1
  have _ : IsFiniteMeasure μ₀ := ⟨hfin⟩
  have _ : μ₀.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ₀
  let w : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦
    ‖y - x‖ ^ (-3 : ℝ) * ⟪y - x, domainOuterNormal Ω y⟫_ℝ
  have hw := integrableOn_frontier_normalKernel hΩ hΩo hΩb hx
  let e := frontierHomeomorphSphere hΩ hΩo hΩb hx
  have hbcf : ∀ φ : EuclideanSpace ℝ (Fin 3) →ᵇ ℝ, (∀ y, 0 ≤ φ y) →
      0 ≤ ∫ y, φ y * w y ∂μ₀ := fun φ hφ ↦ by
    let g : UnitSphere 3 → ℝ := fun ω ↦ φ (e.symm ⟨-ω.1, by simp⟩ :
      EuclideanSpace ℝ (Fin 3))
    have hg : Continuous g := φ.continuous.comp (continuous_subtype_val.comp
      (e.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val.neg _)))
    have hnonneg : 0 ≤ ∫ ω : UnitSphere 3, g ω ∂sphereMeasure 3 :=
      integral_nonneg fun _ ↦ hφ _
    rw [integral_sphere_eq_integral_frontier_continuous hΩ hΩo hΩb hx hg] at hnonneg
    refine le_trans hnonneg (le_of_eq (setIntegral_congr_fun measurableSet_frontier fun y hy ↦ ?_))
    have hyx : y ≠ x := fun heq ↦ by have h := hy.2; rw [hΩo.interior_eq, heq] at h; exact h hx
    have hneg : (⟨-(radialDir x y).1, by simp⟩ : UnitSphere 3) =
        e ⟨y, hy⟩ := Subtype.ext (by simp [e, radialDir_neg_eq hyx])
    simp only [g, hneg, Homeomorph.symm_apply_apply, w]
  have hw_nn : 0 ≤ᵐ[μ₀] w := by
    refine ae_nonneg_of_forall_setIntegral_nonneg hw fun s hs hμs ↦ ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδpos, hδ⟩ := exists_pos_setLIntegral_lt_of_measure_lt hw.2.ne
      (ENNReal.ofReal_pos.mpr hε).ne'
    obtain ⟨K, hKs, hKcomp, hKlt⟩ := hs.exists_isCompact_sdiff_lt hμs.ne hδpos.ne'
    have hK_nn : 0 ≤ ∫ y in K, w y ∂μ₀ := by
      let φn : ℕ → EuclideanSpace ℝ (Fin 3) →ᵇ ℝ := fun n ↦
        ⟨⟨fun y ↦ (hKcomp.isClosed.apprSeq n y : ℝ),
          NNReal.continuous_coe.comp (hKcomp.isClosed.apprSeq n).continuous⟩,
          ⟨1, fun y₁ y₂ ↦ by
            rw [Real.dist_eq, abs_le]
            have h1 := NNReal.coe_nonneg (hKcomp.isClosed.apprSeq n y₁)
            have h2 := NNReal.coe_nonneg (hKcomp.isClosed.apprSeq n y₂)
            have h3 : (hKcomp.isClosed.apprSeq n y₁ : ℝ) ≤ 1 :=
              NNReal.coe_le_one.2 (HasOuterApproxClosed.apprSeq_apply_le_one _ n y₁)
            have h4 : (hKcomp.isClosed.apprSeq n y₂ : ℝ) ≤ 1 :=
              NNReal.coe_le_one.2 (HasOuterApproxClosed.apprSeq_apply_le_one _ n y₂)
            exact ⟨by linarith, by linarith⟩⟩⟩
      have hlim : Tendsto (fun n ↦ ∫ y, φn n y * w y ∂μ₀) atTop (𝓝 (∫ y in K, w y ∂μ₀)) := by
        rw [← integral_indicator hKcomp.isClosed.measurableSet]
        refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖w y‖)
          (fun n ↦ (φn n).continuous.aestronglyMeasurable.mul hw.aestronglyMeasurable) hw.norm
          (fun n ↦ ae_of_all _ fun y ↦ by
            rw [norm_mul]
            have hnn : 0 ≤ (φn n) y := NNReal.coe_nonneg _
            rw [Real.norm_of_nonneg hnn]
            exact mul_le_of_le_one_left (norm_nonneg _)
              (NNReal.coe_le_one.2 (HasOuterApproxClosed.apprSeq_apply_le_one _ n y)))
          (ae_of_all _ fun y ↦ by
            have hx := (NNReal.continuous_coe.tendsto _).comp
              (tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hKcomp.isClosed) y)
            change Tendsto (fun n ↦ (hKcomp.isClosed.apprSeq n y : ℝ) * w y) atTop
              (𝓝 (K.indicator w y))
            by_cases hyK : y ∈ K
            · simpa [hyK] using hx.mul_const (w y)
            · simpa [hyK] using hx.mul_const (w y))
      exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ hbcf (φn n) fun _ ↦
        NNReal.coe_nonneg _)
    have hdiff : ‖∫ y in s \ K, w y ∂μ₀‖ < ε := by
      refine (norm_integral_le_integral_norm _).trans_lt ?_
      have hδ' := hδ (s \ K) hKlt
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hw.integrableOn] at hδ'
      exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hδ'
    have hadd : ∫ y in s, w y ∂μ₀ = (∫ y in K, w y ∂μ₀) + ∫ y in s \ K, w y ∂μ₀ := by
      rw [← setIntegral_union disjoint_sdiff_self_right (hs.diff hKcomp.measurableSet)
        (hw.integrableOn.mono_set hKs) (hw.integrableOn.mono_set Set.sdiff_subset),
        union_sdiff_cancel hKs]
    have hneg : -(∫ y in s \ K, w y ∂μ₀) ≤ ε :=
      (neg_le_abs _).trans (by simpa [Real.norm_eq_abs] using hdiff.le)
    linarith
  filter_upwards [hw_nn, ae_restrict_mem measurableSet_frontier] with y hyw hyf
  have hyx : y ≠ x := fun heq ↦ by have h := hyf.2; rw [hΩo.interior_eq, heq] at h; exact h hx
  have hrpos : 0 < ‖y - x‖ ^ (-3 : ℝ) :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyx)) _
  exact nonneg_of_mul_nonneg_right hyw hrpos

/-- Almost everywhere on `frontier Ω`, `negPart ⟪x - y, n(y)⟫ = ⟪y - x, n(y)⟫`. -/
theorem ae_negPart_sub_domainOuterNormal_eq
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) :
    ∀ᵐ y ∂((μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).restrict (frontier Ω)),
      negPart ⟪x - y, domainOuterNormal Ω y⟫_ℝ = ⟪y - x, domainOuterNormal Ω y⟫_ℝ := by
  filter_upwards [ae_inner_sub_domainOuterNormal_nonneg hΩ hΩo hΩb hx] with y hy
  rw [show x - y = -(y - x) from (neg_sub y x).symm, inner_neg_left, negPart_neg,
    posPart_of_nonneg hy]

/-- Boundary-to-sphere change of variables with the inflow weight
`negPart ⟪x - y, n(y)⟫ / ‖y - x‖^3`. -/
theorem integral_sphere_eq_integral_frontier_normalWeight
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : Convex ℝ Ω) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    {g : UnitSphere 3 → ℝ} (hg : Continuous g) :
    ∫ ω : UnitSphere 3, g ω ∂sphereMeasure 3 =
      ∫ y in frontier Ω,
        g (radialDir x y) *
          (negPart ⟪x - y, domainOuterNormal Ω y⟫_ℝ / ‖y - x‖ ^ (3 : ℕ)) ∂μHE[2] := by
  rw [integral_sphere_eq_integral_frontier_continuous hΩ hΩo hΩb hx hg]
  refine integral_congr_ae ?_
  filter_upwards [ae_negPart_sub_domainOuterNormal_eq hΩ hΩo hΩb hx,
    ae_restrict_mem measurableSet_frontier] with y hy hyf
  have hyx : y ≠ x := fun heq ↦ by have h := hyf.2; rw [hΩo.interior_eq, heq] at h; exact h hx
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  rw [hy, div_eq_mul_inv, mul_comm (⟪y - x, domainOuterNormal Ω y⟫_ℝ),
    ← Real.rpow_natCast ‖y - x‖ 3, ← Real.rpow_neg hpos.le]
  norm_num

/-! ### 5. Unit-Ball Ray-Geometry Witness -/

/-- For the open unit ball `B(0, 1) ⊆ ℝ³`, the backward exit time from `0` in any direction `ω`
equals `1`. -/
theorem backwardExitTime_ball_zero (ω : UnitSphere 3) :
    backwardExitTime (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) 0 ω = 1 := by
  have hΩ : Convex ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := convex_ball 0 1
  have hΩo : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := isOpen_ball
  have hΩb : Bornology.IsBounded (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := isBounded_ball
  have hx : (0 : EuclideanSpace ℝ (Fin 3)) ∈ Metric.ball 0 1 := mem_ball_self zero_lt_one
  refine le_antisymm ?_ ?_
  · by_contra hlt
    have hmem := sub_smul_mem_of_lt_backwardExitTime (Ω := Metric.ball 0 1) zero_le_one
      (not_le.mp hlt)
    rw [mem_ball, dist_eq_norm, zero_sub, sub_zero, norm_neg, one_smul,
      norm_eq_of_mem_sphere ω] at hmem
    exact lt_irrefl 1 hmem
  · refine le_csSup (backwardExitTime_bddAbove hΩb 0 ω) ⟨zero_le_one, fun t ht ↦ ?_⟩
    rw [mem_ball, dist_eq_norm, zero_sub, sub_zero, norm_neg, norm_smul,
      norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg ht.1]
    exact ht.2

/-- For the open unit ball `B(0, 1) ⊆ ℝ³`, the backward boundary entry point from `0` in
direction `ω` is `-ω.1`. -/
theorem backwardEntryPoint_ball_zero (ω : UnitSphere 3) :
    backwardEntryPoint (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) 0 ω = -ω.1 := by
  rw [backwardEntryPoint_def, backwardExitTime_ball_zero, one_smul, zero_sub]

/-- Concrete intended-domain witness verifying that the open unit ball `B(0, 1) ⊆ ℝ³` satisfies
all hypotheses of the ray-geometry and boundary-change-of-variables theorems. -/
theorem ball_zero_one_rayGeometry_witness (κ₀ : ℝ) :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    Convex ℝ Ω ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ Ω ∧
      (∀ ω : UnitSphere 3, backwardExitTime Ω 0 ω = 1) ∧
      (∀ ω : UnitSphere 3, backwardEntryPoint Ω 0 ω = -ω.1) ∧
      (∀ ω : UnitSphere 3, segmentOpticalDepth (fun _ ↦ κ₀) 0 (backwardEntryPoint Ω 0 ω) = κ₀) := by
  refine ⟨convex_ball 0 1, isOpen_ball, isBounded_ball, mem_ball_self zero_lt_one,
    backwardExitTime_ball_zero, backwardEntryPoint_ball_zero, fun ω ↦ ?_⟩
  rw [backwardEntryPoint_ball_zero, show (-ω.1 : EuclideanSpace ℝ (Fin 3)) = 0 - (1 : ℝ) • ω.1 by
    simp, segmentOpticalDepth_sub_smul _ 0 ω zero_le_one]
  simp [Measure.real]

end Papers.arxiv_2306_05833
