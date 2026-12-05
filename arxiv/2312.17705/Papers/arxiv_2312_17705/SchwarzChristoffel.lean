module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shannon Starr, Erik Wu, "Online minimum
   search for Brownian motion and the Cauchy process: Multiple approaches", arXiv:2312.17705,
   https://arxiv.org/abs/2312.17705. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.Disk
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Papers.arxiv_2312_17705.ReflectedPullback
public import Papers.arxiv_2312_17705.WalkStrip
public import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.JordanPolygon

import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Schwarz–Christoffel Representation, Cayley Disk Map, and Small-β Perturbation

This module formalizes Section 4.2 and Appendix A of Starr and Wu (2023), covering:
* the repaired arcsine edge-limit harmonic measure formula `arcsineEdgeLimitMeasure_polygonalEdge`
  and unit-sum normalization `sum_arcsineEdgeLimitMeasure_polygonalEdge_eq_one` on polygonal
  boundary edges `polygonalEdge w k`;
* the piecewise-linear walk slopes `walkSlope`, boundary and interior turning angles `etaPlus`,
  `etaMinus`, `interiorAngleRatio`, and `turningExponent`, their angle-sum identities, and the
  genuine Schwarz–Christoffel representation `exists_schwarzChristoffel_stripMap` for
  `stripDomain w` via `TauCeti`;
* the Cayley conformal map `cayleyToLHP` from the open unit disk onto `lowerHalfPlaneSet`, its
  boundary tangent parameterization `cayleyToLHP_unitCircleParam`, and order-preserving real
  affine prevertex normalization `strictMono_real_affine_cayley`;
* the small-`β` perturbation analysis (`scaleWalk`, `walkSlopeDiff`,
  `hasDerivAt_turningExponent_scale`, `zerothPrevertex`), the exact imaginary-part
  summation-by-parts identity `imaginary_part_summation_by_parts`, and the repaired linear
  perturbation system `firstOrderScaleCorr` and `firstOrderPrevertexCorr`, under standard Lean
  axioms.
-/

public section

namespace Papers.arxiv_2312_17705

open Bornology Complex Filter Function MeasureTheory Metric Real Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ENNReal NNReal

/-! ## Section 1: Repaired Arcsine Edge-Limit Harmonic Measure Formula -/

/-- The `k`-th polygonal boundary edge `E_k` of `topArc w`, joining `t_k + i W_k` to
`t_{k+1} + i W_{k+1}`. -/
def polygonalEdge (w : BridgeWalk) (k : Fin w.n) : Set ℂ :=
  {z : ℂ | w.t k.castSucc ≤ z.re ∧ z.re ≤ w.t k.succ ∧ z.im = w.interp z.re}

theorem polygonalEdge_def (w : BridgeWalk) (k : Fin w.n) :
    polygonalEdge w k =
      {z : ℂ | w.t k.castSucc ≤ z.re ∧ z.re ≤ w.t k.succ ∧ z.im = w.interp z.re} := by rfl

@[simp]
theorem mem_polygonalEdge_iff {w : BridgeWalk} {k : Fin w.n} {z : ℂ} :
    z ∈ polygonalEdge w k ↔
      w.t k.castSucc ≤ z.re ∧ z.re ≤ w.t k.succ ∧ z.im = w.interp z.re := Iff.rfl

/-- Every polygonal boundary edge lies inside `topArc w`. -/
theorem polygonalEdge_subset_topArc (w : BridgeWalk) (k : Fin w.n) :
    polygonalEdge w k ⊆ topArc w := by
  intro z hz
  rw [mem_topArc_iff]
  exact ⟨(w.t_nonneg k.castSucc).trans hz.1, hz.2.1.trans (w.t_le_one k.succ), hz.2.2⟩

/-- Each polygonal boundary edge is closed in `ℂ`. -/
theorem isClosed_polygonalEdge (w : BridgeWalk) (k : Fin w.n) :
    IsClosed (polygonalEdge w k) := by
  have hset : polygonalEdge w k =
      {z : ℂ | w.t k.castSucc ≤ z.re} ∩
        ({z : ℂ | z.re ≤ w.t k.succ} ∩ {z : ℂ | z.im = w.interp z.re}) := by
    ext z; simp
  rw [hset]
  exact (isClosed_le continuous_const continuous_re).inter
    ((isClosed_le continuous_re continuous_const).inter
      (isClosed_eq continuous_im (w.continuous_interp.comp continuous_re)))

/-- Explicit `β = 0` flat-strip cumulative distribution `(2 / π) * arcsin (√x)`. -/
noncomputable def flatStripMap (x : ℝ) : ℝ :=
  (2 / Real.pi) * Real.arcsin (Real.sqrt x)

theorem flatStripMap_def (x : ℝ) :
    flatStripMap x = (2 / Real.pi) * Real.arcsin (Real.sqrt x) := by rfl

/-- Derivative of `flatStripMap` on `(0, 1)` equals the arcsine probability density. -/
theorem hasDerivAt_flatStripMap {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt flatStripMap ((Real.pi * Real.sqrt (x * (1 - x)))⁻¹) x := by
  have hsqrt_lt : Real.sqrt x < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx.1.le hx.2
  have hasin : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - Real.sqrt x ^ 2)) (Real.sqrt x) :=
    Real.hasDerivAt_arcsin (by linarith [Real.sqrt_nonneg x]) hsqrt_lt.ne
  have hcomp : HasDerivAt (fun t : ℝ => Real.arcsin (Real.sqrt t))
      ((1 / Real.sqrt (1 - Real.sqrt x ^ 2)) * (1 / (2 * Real.sqrt x))) x :=
    hasin.comp x (Real.hasDerivAt_sqrt hx.1.ne')
  have hmul := hcomp.const_mul (2 / Real.pi)
  have hval : (2 / Real.pi) *
      ((1 / Real.sqrt (1 - Real.sqrt x ^ 2)) * (1 / (2 * Real.sqrt x))) =
      (Real.pi * Real.sqrt (x * (1 - x)))⁻¹ := by
    rw [Real.sq_sqrt hx.1.le, Real.sqrt_mul hx.1.le (1 - x)]; field_simp
  have hfun : (fun y : ℝ => (2 / Real.pi) * Real.arcsin (Real.sqrt y)) = flatStripMap := by
    ext y; rfl
  rw [hfun, hval] at hmul
  exact hmul

/-- Reflection symmetry `flatStripMap (1 - u) = 1 - flatStripMap u` on `[0, 1]`. -/
theorem flatStripMap_one_sub {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    flatStripMap (1 - u) = 1 - flatStripMap u := by
  set θ := Real.arcsin (Real.sqrt u)
  have hsq_le : Real.sqrt u ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hu.2
  have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg u)
  have hθpi : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsin : Real.sin (Real.pi / 2 - θ) = Real.sqrt (1 - u) := by
    rw [Real.sin_pi_div_two_sub, Real.cos_arcsin, Real.sq_sqrt hu.1]
  have hasin : Real.arcsin (Real.sqrt (1 - u)) = Real.pi / 2 - θ := by
    rw [← hsin]; exact Real.arcsin_sin (by linarith) (by linarith)
  rw [flatStripMap_def, flatStripMap_def, hasin]
  field_simp; ring

private lemma integral_arcsineDensity_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ x in Icc a b, arcsineDensity x = flatStripMap b - flatStripMap a := by
  have hcont : ContinuousOn flatStripMap (Icc a b) :=
    (continuous_const.mul (Real.continuous_arcsin.comp Real.continuous_sqrt)).continuousOn
  have hderiv : ∀ x ∈ Ioo a b, HasDerivAt flatStripMap (arcsineDensity x) x := by
    intro x hx
    have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
    rw [arcsineDensity_of_mem_Ioo hx01]
    exact hasDerivAt_flatStripMap hx01
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv
    (integrable_arcsineDensity.intervalIntegrable)

private lemma strictAntiOn_re_of_isStripConformalMap {w : BridgeWalk} {φ : ℂ → ℂ}
    (hφ : IsStripConformalMap w φ) :
    StrictAntiOn (fun x : ℝ => (φ (x : ℂ)).re) (Icc 0 1) := by
  let f : ℝ → ℝ := fun x => (φ (x : ℂ)).re
  have hcont : ContinuousOn f (Icc 0 1) :=
    continuous_re.comp_continuousOn
      (hφ.continuousOn.comp continuous_ofReal.continuousOn fun _ _ => by simp)
  have hinj : InjOn f (Icc 0 1) := by
    intro x hx y hy hxy
    have hx_top := mem_topArc_iff.mp (hφ.bijOn_topArc.mapsTo hx)
    have hy_top := mem_topArc_iff.mp (hφ.bijOn_topArc.mapsTo hy)
    exact hφ.bijOn_topArc.injOn hx hy
      (Complex.ext hxy (hx_top.2.2.trans ((congrArg w.interp hxy).trans hy_top.2.2.symm)))
  have hf0 : f 0 = 1 := by simpa [f] using congrArg Complex.re hφ.boundary_endpoints.1
  have hf1 : f 1 = 0 := by simpa [f] using congrArg Complex.re hφ.boundary_endpoints.2.1
  intro x hx y hy hxy
  by_contra! hle
  have hlt : f x < f y := lt_of_le_of_ne hle fun h => hxy.ne (hinj hx hy h)
  have hy1 : f y ≤ 1 := (mem_topArc_iff.mp (hφ.bijOn_topArc.mapsTo hy)).2.1
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · linarith
  · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hx_pos.le
      (hcont.mono (Icc_subset_Icc_right hx.2)) ⟨hlt.le, hf0.symm ▸ hy1⟩
    have hcy : c = y := hinj ⟨hc.1, hc.2.trans hx.2⟩ hy hfc
    linarith [hc.2]

private lemma preimage_polygonalEdge_eq_Icc {w : BridgeWalk} {φm : ℂ → ℂ}
    (hφm : IsLowerStripConformalMap w φm) {z : Fin (w.n + 1) → ℝ}
    (hz : StrictMono z) (hz0 : z 0 = 0) (hzn : z ⟨w.n, Nat.lt_succ_self w.n⟩ = 1)
    (hφz : ∀ k : Fin (w.n + 1), φm (z k : ℂ) = (w.t k : ℂ) + (w.W k : ℂ) * Complex.I)
    (k : Fin w.n) :
    {x : ℝ | canonicalStripMap w (x : ℂ) ∈ polygonalEdge w k} =
      Icc (1 - z k.succ) (1 - z k.castSucc) := by
  let φ : ℂ → ℂ := fun u => φm (1 - u)
  have hφ : IsStripConformalMap w φ :=
    (isLowerStripConformalMap_iff_isStripConformalMap_one_sub w φm).mp hφm
  have hanti := strictAntiOn_re_of_isStripConformalMap hφ
  have hzk_mem (m : Fin (w.n + 1)) : 1 - z m ∈ Icc (0 : ℝ) 1 := by
    have hm0 : 0 ≤ z m := hz0 ▸ hz.monotone (Fin.zero_le m)
    have hm1 : z m ≤ 1 := hzn ▸ hz.monotone (Fin.le_last m)
    exact ⟨by linarith, by linarith⟩
  have hφ_node (m : Fin (w.n + 1)) : (φ ((1 - z m : ℝ) : ℂ)).re = w.t m := by
    have h1 : φ ((1 - z m : ℝ) : ℂ) = φm (z m : ℂ) := by dsimp [φ]; congr 1; push_cast; ring
    rw [h1, hφz m]; simp
  ext x
  have hcan : canonicalStripMap w (x : ℂ) = φ (x : ℂ) :=
    eqOn_of_isStripConformalMap (isStripConformalMap_canonicalStripMap w) hφ (by simp)
  rw [mem_ofPred_eq, hcan]
  constructor
  · intro hx
    have hx_top := mem_topArc_iff.mp (polygonalEdge_subset_topArc w k hx)
    have hx_Icc : x ∈ Icc (0 : ℝ) 1 := by
      by_contra hnot
      have hne : x < 0 ∨ 1 < x := by
        by_contra h; rw [not_or, not_lt, not_lt] at h; exact hnot ⟨h.1, h.2⟩
      rcases hne with hx0 | hx1
      · have hmem : φ (x : ℂ) ∈ rightWall \ {1} :=
          hφ.boundary_endpoints.2.2.2 ▸ mem_image_of_mem _ hx0
        have hw := mem_rightWall_iff.mp hmem.1
        exact hmem.2 (Complex.ext hw.1 (hx_top.2.2.trans (by rw [hw.1, w.interp_one]; simp)))
      · have hmem : φ (x : ℂ) ∈ leftWall \ {0} :=
          hφ.boundary_endpoints.2.2.1 ▸ mem_image_of_mem _ hx1
        have hw := mem_leftWall_iff.mp hmem.1
        exact hmem.2 (Complex.ext hw.1 (hx_top.2.2.trans (by rw [hw.1, w.interp_zero]; simp)))
    refine ⟨?_, ?_⟩
    · by_contra! hlt
      have hre := hanti hx_Icc (hzk_mem k.succ) hlt
      dsimp only at hre; rw [hφ_node k.succ] at hre; linarith [hx.2.1]
    · by_contra! hlt
      have hre := hanti (hzk_mem k.castSucc) hx_Icc hlt
      dsimp only at hre; rw [hφ_node k.castSucc] at hre; linarith [hx.1]
  · intro hx
    have hx_Icc : x ∈ Icc (0 : ℝ) 1 :=
      ⟨(hzk_mem k.succ).1.trans hx.1, hx.2.trans (hzk_mem k.castSucc).2⟩
    have hx_top := mem_topArc_iff.mp (hφ.bijOn_topArc.mapsTo hx_Icc)
    refine ⟨?_, ?_, hx_top.2.2⟩
    · rw [← hφ_node k.castSucc]; exact hanti.antitoneOn hx_Icc (hzk_mem k.castSucc) hx.2
    · rw [← hφ_node k.succ]; exact hanti.antitoneOn (hzk_mem k.succ) hx_Icc hx.1

/-- **Repaired Corollary `cor:arcsine`**: for a lower-half-plane strip conformal map
`φm : ℍ⁻ → 𝒰` with ordered prevertices `0 = z₀ < z₁ < ⋯ < zₙ = 1` (`φm(z_k) = t_k + i W_k`), the
arcsine edge-limit harmonic measure of the `k`-th polygonal edge `E_k` is
`(2 / π) * (arcsin √z_{k+1} - arcsin √z_k)`. -/
theorem arcsineEdgeLimitMeasure_polygonalEdge {w : BridgeWalk} {φm : ℂ → ℂ}
    (hφm : IsLowerStripConformalMap w φm) {z : Fin (w.n + 1) → ℝ}
    (hz : StrictMono z) (hz0 : z 0 = 0) (hzn : z ⟨w.n, Nat.lt_succ_self w.n⟩ = 1)
    (hφz : ∀ k : Fin (w.n + 1), φm (z k : ℂ) = (w.t k : ℂ) + (w.W k : ℂ) * Complex.I)
    (k : Fin w.n) :
    arcsineEdgeLimitMeasure w (polygonalEdge w k) =
      ENNReal.ofReal
        ((2 / Real.pi) * (Real.arcsin (Real.sqrt (z k.succ)) -
          Real.arcsin (Real.sqrt (z k.castSucc)))) := by
  let g : ℝ → ℂ := fun x => canonicalStripMap w (x : ℂ)
  have hg_cont : Continuous g :=
    (isStripConformalMap_canonicalStripMap w).continuousOn.comp_continuous continuous_ofReal
      fun _ => by simp
  have ha0 : 0 ≤ 1 - z k.succ := by
    have : z k.succ ≤ 1 := hzn ▸ hz.monotone (Fin.le_last _); linarith
  have hab : 1 - z k.succ ≤ 1 - z k.castSucc :=
    sub_le_sub_left (hz.monotone (Fin.castSucc_le_succ _)) 1
  have hb1 : 1 - z k.castSucc ≤ 1 := by
    have : 0 ≤ z k.castSucc := hz0 ▸ hz.monotone (Fin.zero_le _); linarith
  have hzk0 : z k.castSucc ∈ Icc (0 : ℝ) 1 :=
    ⟨hz0 ▸ hz.monotone (Fin.zero_le _), hzn ▸ hz.monotone (Fin.le_last _)⟩
  have hzk1 : z k.succ ∈ Icc (0 : ℝ) 1 :=
    ⟨hz0 ▸ hz.monotone (Fin.zero_le _), hzn ▸ hz.monotone (Fin.le_last _)⟩
  have hpre : g ⁻¹' polygonalEdge w k = Icc (1 - z k.succ) (1 - z k.castSucc) :=
    preimage_polygonalEdge_eq_Icc hφm hz hz0 hzn hφz k
  rw [arcsineEdgeLimitMeasure_def, Measure.map_apply hg_cont.measurable
    (isClosed_polygonalEdge w k).measurableSet, withDensity_apply _
    (hg_cont.measurable (isClosed_polygonalEdge w k).measurableSet), hpre,
    ← ofReal_integral_eq_lintegral_ofReal integrable_arcsineDensity.integrableOn
      (Eventually.of_forall arcsineDensity_nonneg),
    integral_arcsineDensity_Icc ha0 hab hb1, flatStripMap_one_sub hzk0, flatStripMap_one_sub hzk1]
  congr 1; rw [flatStripMap_def, flatStripMap_def]; ring

/-- Real-valued version of `arcsineEdgeLimitMeasure_polygonalEdge`. -/
theorem arcsineEdgeLimitMeasure_real_polygonalEdge {w : BridgeWalk} {φm : ℂ → ℂ}
    (hφm : IsLowerStripConformalMap w φm) {z : Fin (w.n + 1) → ℝ}
    (hz : StrictMono z) (hz0 : z 0 = 0) (hzn : z ⟨w.n, Nat.lt_succ_self w.n⟩ = 1)
    (hφz : ∀ k : Fin (w.n + 1), φm (z k : ℂ) = (w.t k : ℂ) + (w.W k : ℂ) * Complex.I)
    (k : Fin w.n) :
    (arcsineEdgeLimitMeasure w).real (polygonalEdge w k) =
      (2 / Real.pi) * (Real.arcsin (Real.sqrt (z k.succ)) -
        Real.arcsin (Real.sqrt (z k.castSucc))) := by
  have hnonneg : 0 ≤ (2 / Real.pi) * (Real.arcsin (Real.sqrt (z k.succ)) -
      Real.arcsin (Real.sqrt (z k.castSucc))) :=
    mul_nonneg (by positivity)
      (sub_nonneg.mpr (Real.arcsin_le_arcsin
        (Real.sqrt_le_sqrt (hz.monotone (Fin.castSucc_le_succ k)))))
  rw [Measure.real, arcsineEdgeLimitMeasure_polygonalEdge hφm hz hz0 hzn hφz k,
    ENNReal.toReal_ofReal hnonneg]

/-- The repaired edge-limit harmonic measures sum to `1` across all `n` polygonal edges. -/
theorem sum_arcsineEdgeLimitMeasure_polygonalEdge_eq_one (w : BridgeWalk)
    {z : Fin (w.n + 1) → ℝ} (hz0 : z 0 = 0) (hzn : z ⟨w.n, Nat.lt_succ_self w.n⟩ = 1) :
    ∑ k : Fin w.n,
      (2 / Real.pi) * (Real.arcsin (Real.sqrt (z k.succ)) -
        Real.arcsin (Real.sqrt (z k.castSucc))) = 1 := by
  let f : Fin (w.n + 1) → ℝ := fun i => Real.arcsin (Real.sqrt (z i))
  have htel : ∑ k : Fin w.n, (f k.succ - f k.castSucc) =
      f ⟨w.n, Nat.lt_succ_self w.n⟩ - f 0 := by
    have h1 := Fin.sum_univ_succ f
    have h2 := Fin.sum_univ_castSucc f
    rw [Finset.sum_sub_distrib]
    change _ = f (Fin.last w.n) - f 0
    linarith
  rw [← Finset.mul_sum]
  change (2 / Real.pi) * ∑ k : Fin w.n, (f k.succ - f k.castSucc) = 1
  rw [htel]
  dsimp [f]
  rw [hzn, hz0, Real.sqrt_one, Real.sqrt_zero, Real.arcsin_one, Real.arcsin_zero, sub_zero]
  field_simp

/-! ## Section 2: Turning Angles, Angle Sums, and Schwarz–Christoffel Formula -/

/-- The slope `(Δγ/Δt)_{k+1/2} = (W_{k+1} - W_k) / (t_{k+1} - t_k)` on the `k`-th subinterval. -/
noncomputable def walkSlope (w : BridgeWalk) (k : Fin w.n) : ℝ :=
  (w.W k.succ - w.W k.castSucc) / (w.t k.succ - w.t k.castSucc)

theorem walkSlope_def (w : BridgeWalk) (k : Fin w.n) :
    walkSlope w k = (w.W k.succ - w.W k.castSucc) / (w.t k.succ - w.t k.castSucc) := by rfl

/-- Right-side normalized angle contribution `η_k^+` at vertex `k` (`η_n^+ = 0`). -/
noncomputable def etaPlus (w : BridgeWalk) (k : Fin (w.n + 1)) : ℝ :=
  if hk : k.val < w.n then
    (Real.pi / 2 + Real.arctan (walkSlope w ⟨k.val, hk⟩)) / Real.pi
  else 0

theorem etaPlus_def (w : BridgeWalk) (k : Fin (w.n + 1)) :
    etaPlus w k =
      if hk : k.val < w.n then
        (Real.pi / 2 + Real.arctan (walkSlope w ⟨k.val, hk⟩)) / Real.pi
      else 0 := by rfl

@[simp]
theorem etaPlus_last (w : BridgeWalk) : etaPlus w (Fin.last w.n) = 0 := by
  rw [etaPlus_def]; split_ifs with h
  · exact absurd h (lt_irrefl _)
  · rfl

@[simp]
theorem etaPlus_castSucc (w : BridgeWalk) (i : Fin w.n) :
    etaPlus w i.castSucc = (Real.pi / 2 + Real.arctan (walkSlope w i)) / Real.pi := by
  rw [etaPlus_def]; split_ifs with h
  · rfl
  · exact absurd i.isLt h

/-- Left-side normalized angle contribution `η_k^-` at vertex `k` (`η_0^- = 0`). -/
noncomputable def etaMinus (w : BridgeWalk) (k : Fin (w.n + 1)) : ℝ :=
  if hk : 0 < k.val then
    (Real.pi / 2 - Real.arctan (walkSlope w ⟨k.val - 1, by omega⟩)) / Real.pi
  else 0

theorem etaMinus_def (w : BridgeWalk) (k : Fin (w.n + 1)) :
    etaMinus w k =
      if hk : 0 < k.val then
        (Real.pi / 2 - Real.arctan (walkSlope w ⟨k.val - 1, by omega⟩)) / Real.pi
      else 0 := by rfl

@[simp]
theorem etaMinus_zero (w : BridgeWalk) : etaMinus w 0 = 0 := by
  rw [etaMinus_def]; split_ifs with h
  · exact absurd h (lt_irrefl _)
  · rfl

@[simp]
theorem etaMinus_succ (w : BridgeWalk) (i : Fin w.n) :
    etaMinus w i.succ = (Real.pi / 2 - Real.arctan (walkSlope w i)) / Real.pi := by
  rw [etaMinus_def]; split_ifs with h
  · rfl
  · exact absurd (Nat.succ_pos i.val) h

/-- Interior angle ratio `α_{k+1} = η_k^+ + η_k^-` at vertex `t_k + i W_k`. -/
noncomputable def interiorAngleRatio (w : BridgeWalk) (k : Fin (w.n + 1)) : ℝ :=
  etaPlus w k + etaMinus w k

theorem interiorAngleRatio_def (w : BridgeWalk) (k : Fin (w.n + 1)) :
    interiorAngleRatio w k = etaPlus w k + etaMinus w k := by rfl

/-- Schwarz–Christoffel turning exponent `e_k = α_{k+1} - 1` at vertex `t_k + i W_k`. -/
noncomputable def turningExponent (w : BridgeWalk) (k : Fin (w.n + 1)) : ℝ :=
  interiorAngleRatio w k - 1

theorem turningExponent_def (w : BridgeWalk) (k : Fin (w.n + 1)) :
    turningExponent w k = interiorAngleRatio w k - 1 := by rfl

/-- Adjacent slope angles satisfy `η_i^+ + η_{i+1}^- = 1`. -/
theorem etaPlus_add_etaMinus_succ (w : BridgeWalk) (i : Fin w.n) :
    etaPlus w i.castSucc + etaMinus w i.succ = 1 := by
  simp only [etaPlus_castSucc, etaMinus_succ]; field_simp; ring

/-- Sum of interior angle ratios across all `n + 1` finite vertices equals `n`. -/
theorem sum_etaPlus_add_etaMinus (w : BridgeWalk) :
    ∑ k : Fin (w.n + 1), (etaPlus w k + etaMinus w k) = w.n := by
  rw [Finset.sum_add_distrib, Fin.sum_univ_castSucc, Fin.sum_univ_succ, etaPlus_last,
    etaMinus_zero, add_zero, zero_add, ← Finset.sum_add_distrib]
  simp only [etaPlus_add_etaMinus_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- Gauss–Bonnet / Schwarz–Christoffel exterior turning sum including `α_{n+2} = 0` at `∞`. -/
theorem sum_one_sub_interiorAngleRatio (w : BridgeWalk) :
    (∑ k : Fin (w.n + 1), (1 - interiorAngleRatio w k)) + (1 - 0) = 2 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Nat.cast_add, Nat.cast_one]
  have hsum : ∑ k : Fin (w.n + 1), interiorAngleRatio w k = w.n := sum_etaPlus_add_etaMinus w
  linarith

/-- Every finite vertex of `stripDomain w` has turning exponent strictly inside `(-1, 1)`. -/
theorem turningExponent_mem_Ioo (w : BridgeWalk) (k : Fin (w.n + 1)) :
    turningExponent w k ∈ Ioo (-1 : ℝ) 1 := by
  have hplus_bounds (i : Fin w.n) : etaPlus w i.castSucc ∈ Ioo (0 : ℝ) 1 := by
    rw [etaPlus_castSucc, mem_Ioo]
    have hlo := Real.neg_pi_div_two_lt_arctan (walkSlope w i)
    have hhi := Real.arctan_lt_pi_div_two (walkSlope w i)
    exact ⟨div_pos (by linarith) Real.pi_pos, (div_lt_one Real.pi_pos).mpr (by linarith)⟩
  have hminus_bounds (i : Fin w.n) : etaMinus w i.succ ∈ Ioo (0 : ℝ) 1 := by
    rw [etaMinus_succ, mem_Ioo]
    have hlo := Real.neg_pi_div_two_lt_arctan (walkSlope w i)
    have hhi := Real.arctan_lt_pi_div_two (walkSlope w i)
    exact ⟨div_pos (by linarith) Real.pi_pos, (div_lt_one Real.pi_pos).mpr (by linarith)⟩
  rw [turningExponent_def, interiorAngleRatio_def, mem_Ioo]
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
  · have h0 : (0 : Fin (w.n + 1)) = (⟨0, w.hn⟩ : Fin w.n).castSucc := rfl
    rw [etaMinus_zero, add_zero, h0]
    have hb := hplus_bounds ⟨0, w.hn⟩
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · rw [etaMinus_succ]
    have hm := hminus_bounds j
    rw [etaMinus_succ] at hm
    by_cases hj : j.succ.val < w.n
    · have heq : j.succ = Fin.castSucc ⟨j.succ.val, hj⟩ := rfl
      rw [heq]
      have hp := hplus_bounds ⟨j.succ.val, hj⟩
      exact ⟨by linarith [hp.1, hm.1], by linarith [hp.2, hm.2]⟩
    · have heq : j.succ = Fin.last w.n := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp j.succ.isLt)
        (not_lt.mp hj))
      rw [heq, etaPlus_last, zero_add]
      exact ⟨by linarith [hm.1], by linarith [hm.2]⟩

/-- The finite turning exponents of `stripDomain w` sum to `-1`. -/
theorem sum_turningExponent_eq_neg_one (w : BridgeWalk) :
    ∑ k : Fin (w.n + 1), turningExponent w k = -1 := by
  simp only [turningExponent_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  have hsum : ∑ k : Fin (w.n + 1), interiorAngleRatio w k = w.n := sum_etaPlus_add_etaMinus w
  linarith

private lemma cos_sub_gt_cos_iff_sin {θ α₁ α₂ : ℝ} (h1 : α₁ < α₂) (h2 : α₂ - α₁ < 2 * Real.pi) :
    Real.cos ((α₂ - α₁) / 2) < Real.cos (θ - (α₁ + α₂) / 2) ↔
      if α₂ - α₁ ≤ Real.pi then
        0 < Real.sin (θ - α₁) ∧ 0 < Real.sin (α₂ - θ)
      else
        0 < Real.sin (θ - α₁) ∨ 0 < Real.sin (α₂ - θ) := by
  let θm := (α₁ + α₂) / 2
  let δ := (α₂ - α₁) / 2
  let ψ := toIocMod Real.two_pi_pos (-Real.pi) (θ - θm)
  set k0 : ℤ := -toIocDiv Real.two_pi_pos (-Real.pi) (θ - θm)
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδpi : δ < Real.pi := by dsimp [δ]; linarith
  have hψ_mem : ψ ∈ Ioc (-Real.pi) Real.pi := by
    have hm := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) (θ - θm)
    exact ⟨hm.1, by linarith [hm.2]⟩
  have hm0 : ψ - (θ - θm) = (k0 : ℝ) * (2 * Real.pi) := by
    have h := toIocMod_sub_self Real.two_pi_pos (-Real.pi) (θ - θm)
    change ψ - (θ - θm) = k0 • (2 * Real.pi) at h
    rwa [zsmul_eq_mul] at h
  have hshift : θ - θm = ψ + ((-k0 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith
  have hcos_ψ : Real.cos (θ - θm) = Real.cos ψ := by rw [hshift, Real.cos_add_int_mul_two_pi]
  have hsin1 : Real.sin (θ - α₁) = Real.sin (ψ + δ) := by
    have heq : θ - α₁ = (ψ + δ) + ((-k0 : ℤ) : ℝ) * (2 * Real.pi) := by
      dsimp [θm, δ] at hshift ⊢; linarith
    rw [heq, Real.sin_add_int_mul_two_pi]
  have hsin2 : Real.sin (α₂ - θ) = Real.sin (δ - ψ) := by
    have heq : α₂ - θ = (δ - ψ) + (k0 : ℝ) * (2 * Real.pi) := by
      dsimp [θm, δ] at hshift ⊢; push_cast at hshift; linarith
    rw [heq, Real.sin_add_int_mul_two_pi]
  have hcos_iff : Real.cos δ < Real.cos ψ ↔ ψ ∈ Ioo (-δ) δ := by
    rw [← Real.cos_abs ψ]
    have habs_le : |ψ| ≤ Real.pi := abs_le.mpr ⟨hψ_mem.1.le, hψ_mem.2⟩
    refine ⟨fun h => abs_lt.mp ?_, fun h =>
      Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg ψ) hδpi.le (abs_lt.mpr h)⟩
    by_contra! hge
    exact not_lt.mpr (Real.cos_le_cos_of_nonneg_of_le_pi hδ0.le habs_le hge) h
  change Real.cos δ < Real.cos (θ - θm) ↔ _
  rw [hcos_ψ, hcos_iff, hsin1, hsin2]
  split_ifs with hle
  · have hδ_half : δ ≤ Real.pi / 2 := by dsimp [δ]; linarith
    refine ⟨fun h => ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2]),
      Real.sin_pos_of_pos_of_lt_pi (by linarith [h.2]) (by linarith [h.1])⟩, fun ⟨hs1, hs2⟩ => ?_⟩
    have h1_lt : ψ + δ < Real.pi := by
      by_contra! hge
      rcases hge.eq_or_lt with heq | hgt
      · rw [← heq, Real.sin_pi] at hs1; exact lt_irrefl 0 hs1
      · have hneg := Real.sin_neg_of_neg_of_neg_pi_lt (x := ψ + δ - 2 * Real.pi)
          (by linarith [hψ_mem.2, hδ_half]) (by linarith [hgt])
        rw [Real.sin_sub_two_pi] at hneg; linarith [hs1]
    have h1_pos : 0 < ψ + δ := by
      by_contra! hle0
      rcases hle0.eq_or_lt with heq | hlt
      · rw [heq, Real.sin_zero] at hs1; exact lt_irrefl 0 hs1
      · linarith [hs1, Real.sin_neg_of_neg_of_neg_pi_lt hlt (by linarith [hψ_mem.1])]
    have h2_pos : 0 < δ - ψ := by
      by_contra! hle0
      rcases hle0.eq_or_lt with heq | hlt
      · rw [heq, Real.sin_zero] at hs2; exact lt_irrefl 0 hs2
      · linarith [hs2, Real.sin_neg_of_neg_of_neg_pi_lt hlt (by linarith [hψ_mem.2])]
    exact ⟨by linarith, by linarith⟩
  · have hδ_half : Real.pi / 2 < δ := by dsimp [δ]; linarith
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases le_or_gt ψ 0 with hψ0 | hψ0
      · left; exact Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith)
      · right; exact Real.sin_pos_of_pos_of_lt_pi (by linarith [h.2]) (by linarith)
    · by_contra hnot
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hnot
      rcases hnot with hlow | hge
      · have hs1 : Real.sin (ψ + δ) ≤ 0 := by
          rcases (show ψ + δ ≤ 0 by linarith).eq_or_lt with heq | hlt
          · rw [heq, Real.sin_zero]
          · exact (Real.sin_neg_of_neg_of_neg_pi_lt hlt (by linarith [hψ_mem.1])).le
        have hs2 : Real.sin (δ - ψ) ≤ 0 := by
          have hneg := Real.sin_neg_of_neg_of_neg_pi_lt (x := δ - ψ - 2 * Real.pi)
            (by linarith [hψ_mem.1]) (by linarith [hδpi, hlow])
          rw [Real.sin_sub_two_pi] at hneg; exact hneg.le
        rcases h with h1 | h2 <;> linarith
      · have hs1 : Real.sin (ψ + δ) ≤ 0 := by
          rcases (show ψ + δ ≤ 2 * Real.pi by linarith [hψ_mem.2]).eq_or_lt with heq | hlt
          · rw [heq, Real.sin_two_pi]
          · have hneg := Real.sin_neg_of_neg_of_neg_pi_lt (x := ψ + δ - 2 * Real.pi)
              (by linarith [hlt]) (by linarith [hge])
            rw [Real.sin_sub_two_pi] at hneg; exact hneg.le
        have hs2 : Real.sin (δ - ψ) ≤ 0 := by
          rcases (show δ - ψ ≤ 0 by linarith).eq_or_lt with heq | hlt
          · rw [heq, Real.sin_zero]
          · exact (Real.sin_neg_of_neg_of_neg_pi_lt hlt (by linarith [hψ_mem.2])).le
        rcases h with h1 | h2 <;> linarith

private lemma abs_arg_div_exp_lt_iff {ζ : ℂ} (hζ : ζ ≠ 0) {α₁ α₂ : ℝ}
    (h1 : α₁ < α₂) (h2 : α₂ - α₁ < 2 * Real.pi) :
    |((ζ / Complex.exp (((α₁ + α₂) / 2 : ℝ) * Complex.I))).arg| < (α₂ - α₁) / 2 ↔
      if α₂ - α₁ ≤ Real.pi then
        0 < Real.sin (ζ.arg - α₁) ∧ 0 < Real.sin (α₂ - ζ.arg)
      else
        0 < Real.sin (ζ.arg - α₁) ∨ 0 < Real.sin (α₂ - ζ.arg) := by
  let θm := (α₁ + α₂) / 2
  let δ := (α₂ - α₁) / 2
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδpi : δ < Real.pi := by dsimp [δ]; linarith
  have hdiv : ζ / Complex.exp ((θm : ℝ) * Complex.I) =
      (‖ζ‖ : ℂ) * Complex.exp (((ζ.arg - θm : ℝ)) * Complex.I) := by
    calc
      ζ / Complex.exp ((θm : ℝ) * Complex.I)
          = ((‖ζ‖ : ℂ) * Complex.exp ((ζ.arg : ℝ) * Complex.I)) /
              Complex.exp ((θm : ℝ) * Complex.I) := by rw [Complex.norm_mul_exp_arg_mul_I]
      _ = (‖ζ‖ : ℂ) * (Complex.exp ((ζ.arg : ℝ) * Complex.I) /
              Complex.exp ((θm : ℝ) * Complex.I)) := mul_div_assoc _ _ _
      _ = (‖ζ‖ : ℂ) * Complex.exp (((ζ.arg - θm : ℝ)) * Complex.I) := by
            rw [← Complex.exp_sub]; congr 2; push_cast; ring
  have harg : (ζ / Complex.exp ((θm : ℝ) * Complex.I)).arg =
      (Complex.exp (((ζ.arg - θm : ℝ)) * Complex.I)).arg := by
    rw [hdiv, Complex.arg_real_mul _ (norm_pos_iff.mpr hζ)]
  let u := Complex.exp (((ζ.arg - θm : ℝ)) * Complex.I)
  have hu_re : u.re = Real.cos (ζ.arg - θm) := Complex.exp_ofReal_mul_I_re _
  have hu_re_arg : u.re = Real.cos u.arg := by
    have hp := Complex.norm_mul_exp_arg_mul_I u
    rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul] at hp
    simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re hp.symm
  have harg_iff : |u.arg| < δ ↔ Real.cos δ < Real.cos (ζ.arg - θm) := by
    rw [← hu_re, hu_re_arg, ← Real.cos_abs u.arg]
    have habs_le : |u.arg| ≤ Real.pi :=
      abs_le.mpr ⟨(Complex.neg_pi_lt_arg u).le, Complex.arg_le_pi u⟩
    refine ⟨fun h => Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hδpi.le h, fun h => ?_⟩
    by_contra! hge
    exact not_lt.mpr (Real.cos_le_cos_of_nonneg_of_le_pi hδ0.le habs_le hge) h
  rw [harg]
  exact harg_iff.trans (cos_sub_gt_cos_iff_sin h1 h2)

private lemma sin_arctan_sub_pos_iff {ζ : ℂ} (hζ : ζ ≠ 0) (s : ℝ) :
    0 < Real.sin (Real.arctan s - ζ.arg) ↔ ζ.im < s * ζ.re := by
  let φ := Real.arctan s
  have hcos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan s, Real.arctan_lt_pi_div_two s⟩
  have hsin : Real.sin φ = s * Real.cos φ :=
    (div_eq_iff hcos.ne').mp (by rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan])
  have hnorm : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have hsc : ‖ζ‖ * Real.sin (φ - ζ.arg) = Real.cos φ * (s * ζ.re - ζ.im) := by
    rw [Real.sin_sub, hsin]
    have hre := Complex.norm_mul_cos_arg ζ
    have him := Complex.norm_mul_sin_arg ζ
    linear_combination s * Real.cos φ * hre - Real.cos φ * him
  refine ⟨fun h => sub_pos.mp (pos_of_mul_pos_right (hsc ▸ mul_pos hnorm h) hcos.le),
    fun h => pos_of_mul_pos_right ?_ hnorm.le⟩
  rw [hsc]; exact mul_pos hcos (sub_pos.mpr h)

private lemma abs_interp_le_sup (w : BridgeWalk) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |w.interp x| ≤
      Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun k : Fin (w.n + 1) => |w.W k|) := by
  let M : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun k : Fin (w.n + 1) => |w.W k|)
  have hM (k : Fin (w.n + 1)) : |w.W k| ≤ M :=
    Finset.le_sup' (fun k : Fin (w.n + 1) => |w.W k|) (Finset.mem_univ k)
  rcases hx.1.eq_or_lt with rfl | hx0
  · rw [w.interp_zero, abs_zero]; exact (abs_nonneg _).trans (hM 0)
  · have hex : ∃ k : Fin w.n, x ∈ Icc (w.t k.castSucc) (w.t k.succ) := by
      have hstep : ∀ m : ℕ, (hm : m ≤ w.n) → x ≤ w.t ⟨m, Nat.lt_succ_of_le hm⟩ →
          ∃ k : Fin w.n, x ∈ Icc (w.t k.castSucc) (w.t k.succ) := by
        intro m
        induction m with
        | zero => intro _ hle; rw [Fin.zero_eta, w.ht0] at hle; linarith
        | succ m ih =>
          intro hm hle
          rcases le_or_gt x (w.t ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm)⟩) with h1 | h2
          · exact ih (Nat.le_of_lt hm) h1
          · exact ⟨⟨m, hm⟩, ⟨h2.le, hle⟩⟩
      exact hstep w.n le_rfl (by simpa only [w.htn] using hx.2)
    obtain ⟨k, hk⟩ := hex
    rw [w.interp_eq_affine_on_Icc k hk]
    have hdt : 0 < w.t k.succ - w.t k.castSucc := sub_pos.mpr (w.t_castSucc_lt_succ k)
    let a := (w.t k.succ - x) / (w.t k.succ - w.t k.castSucc)
    let b := (x - w.t k.castSucc) / (w.t k.succ - w.t k.castSucc)
    have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr hk.2) hdt.le
    have hb0 : 0 ≤ b := div_nonneg (sub_nonneg.mpr hk.1) hdt.le
    have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
    calc
      |a * w.W k.castSucc + b * w.W k.succ|
          ≤ |a * w.W k.castSucc| + |b * w.W k.succ| := abs_add_le _ _
      _ = a * |w.W k.castSucc| + b * |w.W k.succ| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hb0]
      _ ≤ a * M + b * M :=
            add_le_add (mul_le_mul_of_nonneg_left (hM k.castSucc) ha0)
              (mul_le_mul_of_nonneg_left (hM k.succ) hb0)
      _ = M := by linear_combination M * hab

/-- **Genuine Schwarz–Christoffel Representation** for the semi-infinite polygonal strip domain
`stripDomain w`: there exist distinct real prevertices `a : Fin (w.n + 1) → ℝ` and constants
`A ≠ 0` and `B : ℂ` such that `z ↦ A * schwarzChristoffelPrimitive a (turningExponent w) z₀ z + B`
maps `upperHalfPlaneSet` bijectively onto `stripDomain w` and sends each Schwarz–Christoffel vertex
at `a k` to `t_k + i W_k`. -/
theorem exists_schwarzChristoffel_stripMap (w : BridgeWalk) :
    ∃ a : Fin (w.n + 1) → ℝ, Injective a ∧ ∃ A : ℂ, A ≠ 0 ∧ ∃ B : ℂ,
      BijOn
        (fun z =>
          A * TauCeti.schwarzChristoffelPrimitive a (turningExponent w)
            ⟨Complex.I, by simp⟩ z + B)
        upperHalfPlaneSet (stripDomain w) ∧
      ∀ k : Fin (w.n + 1),
        A * TauCeti.schwarzChristoffelVertex a (turningExponent w)
          ⟨Complex.I, by simp⟩ k + B =
        (w.t k : ℂ) + (w.W k : ℂ) * Complex.I := by
  let v : Fin (w.n + 1) → ℂ := fun k => (w.t k : ℂ) + (w.W k : ℂ) * Complex.I
  have hv : Injective v := fun i j hij =>
    w.ht.injective (by simpa [v] using congrArg Complex.re hij)
  have htn' : w.t (Fin.last w.n) = 1 := w.htn
  have hWn' : w.W (Fin.last w.n) = 0 := w.hWn
  have hside : ∀ u ∈ frontier (stripDomain w), (∀ k, u ≠ v k) →
      ∃ ρ > 0, ∃ q b : ℂ, b ≠ 0 ∧ ∀ z ∈ ball u ρ, (z ∈ stripDomain w ↔ 0 < ((z - q) / b).im) := by
    intro u hu hne
    rw [frontier_stripDomain w] at hu
    simp only [mem_union, mem_leftWall_iff, mem_topArc_iff, mem_rightWall_iff] at hu
    rcases hu with (⟨hu_re, hu_im⟩ | ⟨hu0, hu1, hu_im⟩) | ⟨hu_re, hu_im⟩
    · have hu_neg : u.im < 0 := lt_of_le_of_ne hu_im fun h0 => by
        have hv0 : v 0 = 0 := by simp [v, w.ht0, w.hW0]
        exact hne 0 ((Complex.ext hu_re h0).trans hv0.symm)
      obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp w.continuous_interp.continuousAt
        (-u.im / 2) (by linarith)
      refine ⟨min (1 / 2) (min δ (-u.im / 2)), lt_min (by norm_num) (lt_min hδ0 (by linarith)),
        0, -Complex.I, by simp, fun z hz => ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hre_lt : |z.re - u.re| < min (1 / 2) (min δ (-u.im / 2)) :=
        (Complex.abs_re_le_norm (z - u)).trans_lt hz
      have him_lt : |z.im - u.im| < min (1 / 2) (min δ (-u.im / 2)) :=
        (Complex.abs_im_le_norm (z - u)).trans_lt hz
      rw [hu_re, sub_zero] at hre_lt
      have hz_re1 : z.re < 1 := by linarith [(abs_lt.mp (hre_lt.trans_le (min_le_left _ _))).2]
      have hz_δ : dist z.re 0 < δ := by
        rw [Real.dist_eq, sub_zero]
        exact hre_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hw_gt : u.im / 2 < w.interp z.re := by
        have := hδ hz_δ; rw [Real.dist_eq, w.interp_zero, sub_zero, abs_lt] at this
        linarith [this.1]
      have hz_im : z.im < u.im / 2 := by
        have := (abs_lt.mp (him_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).2
        linarith
      have hdiv : ((z - 0) / (-Complex.I)).im = z.re := by simp [div_neg]
      rw [mem_stripDomain_iff, hdiv]
      exact ⟨fun h => h.1, fun h => ⟨h, hz_re1, hz_im.trans hw_gt⟩⟩
    · have hnot_node : ∀ k : Fin (w.n + 1), u.re ≠ w.t k := fun k htk => by
        refine hne k ?_
        dsimp [v]; apply Complex.ext
        · simpa using htk
        · simp [hu_im, htk, w.interp_at_node]
      have hu_pos : 0 < u.re := lt_of_le_of_ne hu0 (Ne.symm (w.ht0 ▸ hnot_node 0))
      have hu_lt1 : u.re < 1 := lt_of_le_of_ne hu1 (w.htn ▸ hnot_node ⟨w.n, Nat.lt_succ_self w.n⟩)
      have hex_k : ∃ k : Fin w.n, w.t k.castSucc < u.re ∧ u.re < w.t k.succ := by
        have hstep : ∀ m : ℕ, (hm : m ≤ w.n) → u.re < w.t ⟨m, Nat.lt_succ_of_le hm⟩ →
            ∃ k : Fin w.n, w.t k.castSucc < u.re ∧ u.re < w.t k.succ := by
          intro m
          induction m with
          | zero => intro _ hlt; rw [Fin.zero_eta, w.ht0] at hlt; linarith
          | succ m ih =>
            intro hm hlt
            rcases lt_or_gt_of_ne (hnot_node ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm)⟩) with h1 | h2
            · exact ih (Nat.le_of_lt hm) h1
            · exact ⟨⟨m, hm⟩, h2, hlt⟩
        exact hstep w.n le_rfl (by simpa only [w.htn] using hu_lt1)
      obtain ⟨k, htk0, htk1⟩ := hex_k
      let b : ℂ := v k.castSucc - v k.succ
      have hb_re : b.re = w.t k.castSucc - w.t k.succ := by simp [b, v]
      have hb_im : b.im = w.W k.castSucc - w.W k.succ := by simp [b, v]
      have hdt : 0 < w.t k.succ - w.t k.castSucc := sub_pos.mpr (w.t_castSucc_lt_succ k)
      have hb_ne : b ≠ 0 := fun hb0 => by
        have := congrArg Complex.re hb0; simp [hb_re] at this; linarith
      refine ⟨min (u.re - w.t k.castSucc) (w.t k.succ - u.re),
        lt_min (sub_pos.mpr htk0) (sub_pos.mpr htk1), v k.castSucc, b, hb_ne, fun z hz => ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hre_lt : |z.re - u.re| < min (u.re - w.t k.castSucc) (w.t k.succ - u.re) :=
        (Complex.abs_re_le_norm (z - u)).trans_lt hz
      have hzr0 : w.t k.castSucc < z.re := by
        linarith [(abs_lt.mp (hre_lt.trans_le (min_le_left _ _))).1]
      have hzr1 : z.re < w.t k.succ := by
        linarith [(abs_lt.mp (hre_lt.trans_le (min_le_right _ _))).2]
      have hw_aff := w.interp_eq_affine_on_Icc k ⟨hzr0.le, hzr1.le⟩
      have hcross : (w.interp z.re - w.W k.castSucc) * (w.t k.succ - w.t k.castSucc) =
          (z.re - w.t k.castSucc) * (w.W k.succ - w.W k.castSucc) := by
        rw [hw_aff]; field_simp; ring
      have hnum : (z - v k.castSucc).im * b.re - (z - v k.castSucc).re * b.im =
          (w.interp z.re - z.im) * (w.t k.succ - w.t k.castSucc) := by
        simp only [sub_im, sub_re, v, add_re, ofReal_re, mul_re, Complex.I_re, ofReal_im,
          Complex.I_im, add_im, mul_im, hb_re, hb_im]
        linarith
      rw [mem_stripDomain_iff, Complex.div_im, ← sub_div, hnum, div_pos_iff]
      have hnsq : 0 < Complex.normSq b := Complex.normSq_pos.mpr hb_ne
      refine ⟨fun ⟨_, _, him⟩ => Or.inl ⟨mul_pos (sub_pos.mpr him) hdt, hnsq⟩, fun h => ?_⟩
      rcases h with ⟨hpos, _⟩ | ⟨_, hneg⟩
      · have him : z.im < w.interp z.re := sub_pos.mp (pos_of_mul_pos_left hpos hdt.le)
        exact ⟨(w.t_nonneg k.castSucc).trans_lt hzr0, hzr1.trans_le (w.t_le_one k.succ), him⟩
      · exact absurd hnsq (not_lt.mpr hneg.le)
    · have hu_neg : u.im < 0 := lt_of_le_of_ne hu_im fun h0 => by
        have hv1 : v (Fin.last w.n) = 1 := by simp [v, htn', hWn']
        exact hne (Fin.last w.n) ((Complex.ext hu_re h0).trans hv1.symm)
      obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp w.continuous_interp.continuousAt
        (-u.im / 2) (by linarith)
      refine ⟨min (1 / 2) (min δ (-u.im / 2)), lt_min (by norm_num) (lt_min hδ0 (by linarith)),
        1, Complex.I, Complex.I_ne_zero, fun z hz => ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hre_lt : |z.re - u.re| < min (1 / 2) (min δ (-u.im / 2)) :=
        (Complex.abs_re_le_norm (z - u)).trans_lt hz
      have him_lt : |z.im - u.im| < min (1 / 2) (min δ (-u.im / 2)) :=
        (Complex.abs_im_le_norm (z - u)).trans_lt hz
      rw [hu_re] at hre_lt
      have hz_re0 : 0 < z.re := by linarith [(abs_lt.mp (hre_lt.trans_le (min_le_left _ _))).1]
      have hz_δ : dist z.re 1 < δ := by
        rw [Real.dist_eq]; exact hre_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hw_gt : u.im / 2 < w.interp z.re := by
        have := hδ hz_δ; rw [Real.dist_eq, w.interp_one, sub_zero, abs_lt] at this
        linarith [this.1]
      have hz_im : z.im < u.im / 2 := by
        have := (abs_lt.mp (him_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).2
        linarith
      have hdiv : ((z - 1) / Complex.I).im = 1 - z.re := by simp [div_I]
      rw [mem_stripDomain_iff, hdiv]
      exact ⟨fun h => sub_pos.mpr h.2.1, fun h => ⟨hz_re0, sub_pos.mp h, hz_im.trans hw_gt⟩⟩
  have hcorner : ∀ k : Fin (w.n + 1), ∃ ρ > 0, ∃ b : ℂ, b ≠ 0 ∧ ∀ z ∈ ball (v k) ρ, z ≠ v k →
      (z ∈ stripDomain w ↔ |((z - v k) / b).arg| < (turningExponent w k + 1) * Real.pi / 2) := by
    intro k
    have hexp : (turningExponent w k + 1) * Real.pi / 2 = interiorAngleRatio w k * Real.pi / 2 := by
      rw [turningExponent_def]; ring
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
    · let i0 : Fin w.n := ⟨0, w.hn⟩
      let α₁ := -Real.pi / 2
      let α₂ := Real.arctan (walkSlope w i0)
      have hα12 : α₁ < α₂ := by
        dsimp [α₁, α₂]; linarith [Real.neg_pi_div_two_lt_arctan (walkSlope w i0)]
      have hα21 : α₂ - α₁ < 2 * Real.pi := by
        dsimp [α₁, α₂]; linarith [Real.pi_pos, Real.arctan_lt_pi_div_two (walkSlope w i0)]
      have hα_le : α₂ - α₁ ≤ Real.pi := by
        dsimp [α₁, α₂]; linarith [Real.arctan_lt_pi_div_two (walkSlope w i0)]
      have hδ_eq : (turningExponent w 0 + 1) * Real.pi / 2 = (α₂ - α₁) / 2 := by
        rw [hexp, interiorAngleRatio_def, etaMinus_zero, add_zero]
        have h0 : (0 : Fin (w.n + 1)) = i0.castSucc := rfl
        rw [h0, etaPlus_castSucc]; dsimp [α₁, α₂]; field_simp; ring
      refine ⟨w.t i0.succ, w.ht0 ▸ w.t_castSucc_lt_succ i0,
        Complex.exp (((α₁ + α₂) / 2 : ℝ) * Complex.I), Complex.exp_ne_zero _, fun z hz hzne => ?_⟩
      have hv0 : v 0 = 0 := by simp [v, w.ht0, w.hW0]
      rw [hv0] at hz hzne ⊢
      rw [sub_zero, hδ_eq, abs_arg_div_exp_lt_iff hzne hα12 hα21,
        ite_eq_left_iff.mpr (fun h => absurd hα_le h), sin_arctan_sub_pos_iff hzne]
      have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
      have hnorm_lt : ‖z‖ < w.t i0.succ := by simpa [Metric.mem_ball] using hz
      have hsin1 : Real.sin (z.arg - α₁) = Real.cos z.arg := by
        have : z.arg - α₁ = z.arg + Real.pi / 2 := by dsimp [α₁]; ring
        rw [this, Real.sin_add_pi_div_two]
      have hc_iff : 0 < Real.cos z.arg ↔ 0 < z.re := by
        rw [← Complex.norm_mul_cos_arg z]
        exact ⟨fun h => mul_pos hnorm_pos h, fun h => pos_of_mul_pos_right h hnorm_pos.le⟩
      have hwz (hz0 : 0 < z.re) : w.interp z.re = walkSlope w i0 * z.re := by
        rw [w.interp_eq_affine_on_Icc i0 ⟨w.ht0 ▸ hz0.le, (Complex.re_le_norm z).trans hnorm_lt.le⟩,
          walkSlope_def]
        have ht0 : w.t i0.castSucc = 0 := w.ht0
        have hW0 : w.W i0.castSucc = 0 := w.hW0
        rw [ht0, hW0]; field_simp; ring
      rw [hsin1, hc_iff, mem_stripDomain_iff]
      refine ⟨fun ⟨hz0, _, hzim⟩ => ⟨hz0, hwz hz0 ▸ hzim⟩, fun ⟨hz0, hzim⟩ => ?_⟩
      exact ⟨hz0, (Complex.re_le_norm z).trans_lt (hnorm_lt.trans_le (w.t_le_one i0.succ)),
        hwz hz0 ▸ hzim⟩
    · by_cases hj : j.succ.val < w.n
      · let i_prev : Fin w.n := j
        let i_next : Fin w.n := ⟨j.succ.val, hj⟩
        have h_next_eq : i_next.castSucc = j.succ := rfl
        let α₁ := -Real.pi + Real.arctan (walkSlope w i_prev)
        let α₂ := Real.arctan (walkSlope w i_next)
        have hα12 : α₁ < α₂ := by
          dsimp [α₁, α₂]
          linarith [Real.neg_pi_div_two_lt_arctan (walkSlope w i_next),
            Real.arctan_lt_pi_div_two (walkSlope w i_prev)]
        have hα21 : α₂ - α₁ < 2 * Real.pi := by
          dsimp [α₁, α₂]
          linarith [Real.neg_pi_div_two_lt_arctan (walkSlope w i_prev),
            Real.arctan_lt_pi_div_two (walkSlope w i_next)]
        have hδ_eq : (turningExponent w j.succ + 1) * Real.pi / 2 = (α₂ - α₁) / 2 := by
          rw [hexp, interiorAngleRatio_def, ← h_next_eq, etaPlus_castSucc, h_next_eq, etaMinus_succ]
          dsimp [α₁, α₂]; field_simp; ring
        refine ⟨min (w.t j.succ - w.t i_prev.castSucc) (w.t i_next.succ - w.t j.succ),
          lt_min (sub_pos.mpr (w.t_castSucc_lt_succ i_prev))
            (sub_pos.mpr (h_next_eq ▸ w.t_castSucc_lt_succ i_next)),
          Complex.exp (((α₁ + α₂) / 2 : ℝ) * Complex.I), Complex.exp_ne_zero _, fun z hz hzne => ?_⟩
        let ζ := z - v j.succ
        have hζne : ζ ≠ 0 := sub_ne_zero.mpr hzne
        have hζ_re : ζ.re = z.re - w.t j.succ := by simp [ζ, v]
        have hζ_im : ζ.im = z.im - w.W j.succ := by simp [ζ, v]
        have hnorm_lt :
            ‖ζ‖ < min (w.t j.succ - w.t i_prev.castSucc) (w.t i_next.succ - w.t j.succ) := by
          simpa [Metric.mem_ball, dist_eq_norm, ζ] using hz
        have hzr_lo : w.t i_prev.castSucc < z.re := by
          linarith [(abs_lt.mp ((Complex.abs_re_le_norm ζ).trans_lt
            (hnorm_lt.trans_le (min_le_left _ _)))).1]
        have hzr_hi : z.re < w.t i_next.succ := by
          linarith [(abs_lt.mp ((Complex.abs_re_le_norm ζ).trans_lt
            (hnorm_lt.trans_le (min_le_right _ _)))).2]
        have hs1_iff : 0 < Real.sin (ζ.arg - α₁) ↔
            z.im - w.W j.succ < walkSlope w i_prev * (z.re - w.t j.succ) := by
          have heq : ζ.arg - α₁ = (ζ.arg - Real.arctan (walkSlope w i_prev)) + Real.pi := by
            dsimp [α₁]; ring
          rw [heq, Real.sin_add_pi, ← Real.sin_neg, neg_sub, sin_arctan_sub_pos_iff hζne]
          simp [hζ_re, hζ_im]
        have hs2_iff : 0 < Real.sin (α₂ - ζ.arg) ↔
            z.im - w.W j.succ < walkSlope w i_next * (z.re - w.t j.succ) := by
          dsimp [α₂]; rw [sin_arctan_sub_pos_iff hζne]; simp [hζ_re, hζ_im]
        have hw_piece : w.interp z.re - w.W j.succ =
            if z.re ≤ w.t j.succ then
              walkSlope w i_prev * (z.re - w.t j.succ)
            else
              walkSlope w i_next * (z.re - w.t j.succ) := by
          split_ifs with hle
          · rw [w.interp_eq_affine_on_Icc i_prev ⟨hzr_lo.le, hle⟩, walkSlope_def]
            have hne : w.t i_prev.succ - w.t i_prev.castSucc ≠ 0 :=
              sub_ne_zero.mpr (w.t_castSucc_lt_succ i_prev).ne'
            change _ - w.W i_prev.succ = _; field_simp; ring
          · rw [w.interp_eq_affine_on_Icc i_next ⟨h_next_eq ▸ (not_le.mp hle).le, hzr_hi.le⟩,
              walkSlope_def, h_next_eq]
            have hne : w.t i_next.succ - w.t j.succ ≠ 0 :=
              sub_ne_zero.mpr (h_next_eq ▸ w.t_castSucc_lt_succ i_next).ne'
            field_simp; ring
        have hz_strip : z ∈ stripDomain w ↔ z.im - w.W j.succ < w.interp z.re - w.W j.succ := by
          rw [mem_stripDomain_iff]
          exact ⟨fun ⟨_, _, h⟩ => by linarith, fun h =>
            ⟨(w.t_nonneg i_prev.castSucc).trans_lt hzr_lo,
              hzr_hi.trans_le (w.t_le_one i_next.succ), by linarith⟩⟩
        rw [hδ_eq, abs_arg_div_exp_lt_iff hζne hα12 hα21, hs1_iff, hs2_iff, hz_strip, hw_piece]
        have hslope_iff : α₂ - α₁ ≤ Real.pi ↔ walkSlope w i_next ≤ walkSlope w i_prev := by
          have : α₂ - α₁ ≤ Real.pi ↔
              Real.arctan (walkSlope w i_next) ≤ Real.arctan (walkSlope w i_prev) := by
            dsimp [α₁, α₂]; constructor <;> intro <;> linarith
          rw [this]; exact Real.arctan_strictMono.le_iff_le
        by_cases hα_pi : α₂ - α₁ ≤ Real.pi
        · simp only [hα_pi, ↓reduceIte]
          have hsl : walkSlope w i_next ≤ walkSlope w i_prev := hslope_iff.mp hα_pi
          split_ifs with hzr
          · have hle_prod : walkSlope w i_prev * (z.re - w.t j.succ) ≤
                walkSlope w i_next * (z.re - w.t j.succ) :=
              mul_le_mul_of_nonpos_right hsl (sub_nonpos.mpr hzr)
            exact ⟨fun h => ⟨h, h.trans_le hle_prod⟩, fun h => h.1⟩
          · have hgt : 0 < z.re - w.t j.succ := sub_pos.mpr (not_le.mp hzr)
            have hle_prod : walkSlope w i_next * (z.re - w.t j.succ) ≤
                walkSlope w i_prev * (z.re - w.t j.succ) :=
              mul_le_mul_of_nonneg_right hsl hgt.le
            exact ⟨fun h => ⟨h.trans_le hle_prod, h⟩, fun h => h.2⟩
        · simp only [hα_pi, ↓reduceIte]
          have hsl : walkSlope w i_prev < walkSlope w i_next :=
            lt_of_not_ge (fun h => hα_pi (hslope_iff.mpr h))
          split_ifs with hzr
          · have hle_prod : walkSlope w i_next * (z.re - w.t j.succ) ≤
                walkSlope w i_prev * (z.re - w.t j.succ) :=
              mul_le_mul_of_nonpos_right hsl.le (sub_nonpos.mpr hzr)
            exact ⟨fun h => Or.inl h, fun h => h.elim id fun h2 => h2.trans_le hle_prod⟩
          · have hgt : 0 < z.re - w.t j.succ := sub_pos.mpr (not_le.mp hzr)
            have hle_prod : walkSlope w i_prev * (z.re - w.t j.succ) ≤
                walkSlope w i_next * (z.re - w.t j.succ) :=
              mul_le_mul_of_nonneg_right hsl.le hgt.le
            exact ⟨fun h => Or.inr h, fun h => h.elim (fun h1 => h1.trans_le hle_prod) id⟩
      · have hlast : j.succ = Fin.last w.n :=
          Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp j.succ.isLt) (not_lt.mp hj))
        let i_last : Fin w.n := j
        have hi_last_succ : i_last.succ = Fin.last w.n := hlast
        let α₁ := -Real.pi + Real.arctan (walkSlope w i_last)
        let α₂ := -Real.pi / 2
        have hα12 : α₁ < α₂ := by
          dsimp [α₁, α₂]; linarith [Real.arctan_lt_pi_div_two (walkSlope w i_last)]
        have hα21 : α₂ - α₁ < 2 * Real.pi := by
          dsimp [α₁, α₂]; linarith [Real.pi_pos, Real.neg_pi_div_two_lt_arctan (walkSlope w i_last)]
        have hα_le : α₂ - α₁ ≤ Real.pi := by
          dsimp [α₁, α₂]; linarith [Real.neg_pi_div_two_lt_arctan (walkSlope w i_last)]
        have hδ_eq : (turningExponent w j.succ + 1) * Real.pi / 2 = (α₂ - α₁) / 2 := by
          rw [hexp, interiorAngleRatio_def, hlast, etaPlus_last, zero_add, ← hlast, etaMinus_succ]
          dsimp [α₁, α₂]; field_simp; ring
        refine ⟨w.t i_last.succ - w.t i_last.castSucc,
          sub_pos.mpr (w.t_castSucc_lt_succ i_last),
          Complex.exp (((α₁ + α₂) / 2 : ℝ) * Complex.I), Complex.exp_ne_zero _, fun z hz hzne => ?_⟩
        have hv1 : v j.succ = 1 := by rw [hlast]; simp [v, htn', hWn']
        let ζ := z - 1
        have hζeq : z - v j.succ = ζ := by rw [hv1]
        have hζne : ζ ≠ 0 := hζeq ▸ sub_ne_zero.mpr hzne
        have hζ_re : ζ.re = z.re - 1 := by simp [ζ]
        have hζ_im : ζ.im = z.im := by simp [ζ]
        have hnorm_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζne
        have hnorm_lt : ‖ζ‖ < w.t i_last.succ - w.t i_last.castSucc := by
          simpa [Metric.mem_ball, dist_eq_norm, hv1, ζ] using hz
        have hzr_lo : w.t i_last.castSucc < z.re := by
          have := (abs_lt.mp ((Complex.abs_re_le_norm ζ).trans_lt hnorm_lt)).1
          have ht1 : w.t i_last.succ = 1 := by rw [hi_last_succ, htn']
          linarith
        have hs1_iff : 0 < Real.sin (ζ.arg - α₁) ↔
            z.im < walkSlope w i_last * (z.re - 1) := by
          have heq : ζ.arg - α₁ = (ζ.arg - Real.arctan (walkSlope w i_last)) + Real.pi := by
            dsimp [α₁]; ring
          rw [heq, Real.sin_add_pi, ← Real.sin_neg, neg_sub, sin_arctan_sub_pos_iff hζne]
          simp [hζ_re, hζ_im]
        have hs2_iff : 0 < Real.sin (α₂ - ζ.arg) ↔ z.re < 1 := by
          have heq : α₂ - ζ.arg = -(ζ.arg + Real.pi / 2) := by dsimp [α₂]; ring
          rw [heq, Real.sin_neg, Real.sin_add_pi_div_two, neg_pos]
          constructor
          · intro hc
            have hprod : ‖ζ‖ * Real.cos ζ.arg < 0 := mul_neg_of_pos_of_neg hnorm_pos hc
            rw [Complex.norm_mul_cos_arg, hζ_re] at hprod; linarith
          · intro hz1
            have hprod : ‖ζ‖ * Real.cos ζ.arg < 0 := by
              rw [Complex.norm_mul_cos_arg, hζ_re]; linarith
            exact neg_of_mul_neg_right hprod hnorm_pos.le
        have hwz (hz1 : z.re < 1) : w.interp z.re = walkSlope w i_last * (z.re - 1) := by
          have ht1 : w.t i_last.succ = 1 := by rw [hi_last_succ, htn']
          have hW1 : w.W i_last.succ = 0 := by rw [hi_last_succ, hWn']
          rw [w.interp_eq_affine_on_Icc i_last ⟨hzr_lo.le, ht1 ▸ hz1.le⟩, walkSlope_def, ht1, hW1]
          field_simp; ring
        rw [hζeq, hδ_eq, abs_arg_div_exp_lt_iff hζne hα12 hα21,
          ite_eq_left_iff.mpr (fun h => absurd hα_le h), hs1_iff, hs2_iff, mem_stripDomain_iff]
        exact ⟨fun ⟨_, hz1, hzim⟩ => ⟨hwz hz1 ▸ hzim, hz1⟩,
          fun ⟨hzim, hz1⟩ => ⟨(w.t_nonneg i_last.castSucc).trans_lt hzr_lo, hz1, hwz hz1 ▸ hzim⟩⟩
  have hinfty : ∃ ρ : ℝ, ∃ c b : ℂ, b ≠ 0 ∧ ∀ z : ℂ, ρ < ‖z - c‖ →
      (z ∈ stripDomain w ↔ 0 < ((z - c) / b).re ∧ ((z - c) / b).im ∈ Ioo 0 Real.pi) := by
    let M : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun k : Fin (w.n + 1) => |w.W k|)
    have hM0 : 0 ≤ M := (abs_nonneg _).trans
      (Finset.le_sup' (fun k : Fin (w.n + 1) => |w.W k|) (Finset.mem_univ (0 : Fin (w.n + 1))))
    let y₀ : ℝ := M + 1
    let c : ℂ := (y₀ : ℂ) * Complex.I
    let b : ℂ := -((Real.pi⁻¹ : ℝ) : ℂ) * Complex.I
    refine ⟨y₀ + M + 2, c, b, by simp [b, Real.pi_ne_zero], fun z hnorm => ?_⟩
    have hb_inv : b⁻¹ = (Real.pi : ℂ) * Complex.I := by
      refine inv_eq_of_mul_eq_one_right ?_
      dsimp [b]
      have hpi : ((Real.pi⁻¹ : ℝ) : ℂ) * (Real.pi : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ Real.pi_ne_zero, Complex.ofReal_one]
      calc (-((Real.pi⁻¹ : ℝ) : ℂ) * Complex.I) * ((Real.pi : ℂ) * Complex.I)
          = -(((Real.pi⁻¹ : ℝ) : ℂ) * (Real.pi : ℂ)) * (Complex.I * Complex.I) := by ring
        _ = 1 := by rw [hpi, Complex.I_mul_I]; ring
    have hdiv_eq : (z - c) / b = (z - (y₀ : ℂ) * Complex.I) * ((Real.pi : ℂ) * Complex.I) := by
      dsimp [c]; rw [div_eq_mul_inv, hb_inv]
    have hre_div : ((z - c) / b).re = Real.pi * (y₀ - z.im) := by rw [hdiv_eq]; simp; ring
    have him_div : ((z - c) / b).im = Real.pi * z.re := by rw [hdiv_eq]; simp [mul_comm]
    rw [mem_stripDomain_iff, hre_div, him_div, mem_Ioo]
    refine ⟨fun ⟨hz0, hz1, hzim⟩ => ?_, fun ⟨hre_pos, him0, him1⟩ => ?_⟩
    · have hwM : w.interp z.re ≤ M := (le_abs_self _).trans (abs_interp_le_sup w ⟨hz0.le, hz1.le⟩)
      exact ⟨mul_pos Real.pi_pos (by linarith), mul_pos Real.pi_pos hz0,
        (mul_lt_iff_lt_one_right Real.pi_pos).mpr hz1⟩
    · have hz0 : 0 < z.re := pos_of_mul_pos_right him0 Real.pi_pos.le
      have hz1 : z.re < 1 := (mul_lt_iff_lt_one_right Real.pi_pos).mp him1
      have hzim_lt : z.im < y₀ := by linarith [pos_of_mul_pos_right hre_pos Real.pi_pos.le]
      have htri : ‖z - c‖ ≤ |z.re| + |z.im - y₀| := by
        have hsub : z - c = (z.re : ℂ) + ((z.im - y₀ : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [c]
        rw [hsub]
        exact (norm_add_le _ _).trans_eq (by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs])
      rw [abs_of_pos hz0, abs_of_neg (sub_neg.mpr hzim_lt)] at htri
      have hwM : -M ≤ w.interp z.re := neg_le_of_abs_le (abs_interp_le_sup w ⟨hz0.le, hz1.le⟩)
      exact ⟨hz0, hz1, by linarith⟩
  exact TauCeti.exists_bijOn_const_mul_schwarzChristoffelPrimitive_add_of_isJordanCurve_of_halfStrip
    (turningExponent w) (turningExponent_mem_Ioo w) ⟨Complex.I, by simp⟩
    (isOpen_stripDomain w) (isConnected_stripDomain w)
    (isJordanCurve_insert_infty_frontier_stripDomain w) hv hside hcorner hinfty

/-! ## Section 3: Cayley Disk-to-Lower-Half-Plane Map `Φ` -/

/-- Cayley conformal map `Φ(z) = -i * (1 - z) / (1 + z)` from the open unit disk onto `ℍ⁻`. -/
noncomputable def cayleyToLHP (z : ℂ) : ℂ :=
  -Complex.I * ((1 - z) / (1 + z))

theorem cayleyToLHP_def (z : ℂ) :
    cayleyToLHP z = -Complex.I * ((1 - z) / (1 + z)) := by rfl

/-- `cayleyToLHP` is complex-differentiable everywhere away from `z = -1`. -/
theorem differentiableOn_cayleyToLHP :
    DifferentiableOn ℂ cayleyToLHP {z : ℂ | z ≠ -1} := by
  have h1 : DifferentiableOn ℂ (fun z : ℂ => 1 - z) {z : ℂ | z ≠ -1} := by fun_prop
  have h2 : DifferentiableOn ℂ (fun z : ℂ => 1 + z) {z : ℂ | z ≠ -1} := by fun_prop
  have hdiv : DifferentiableOn ℂ (fun z : ℂ => (1 - z) / (1 + z)) {z : ℂ | z ≠ -1} :=
    h1.div h2 fun z hz h0 => hz (eq_neg_of_add_eq_zero_right h0)
  exact hdiv.const_mul (-Complex.I)

private lemma cayleyToLHP_im {z : ℂ} (hz : z ≠ -1) :
    (cayleyToLHP z).im = -(1 - Complex.normSq z) / Complex.normSq (1 + z) := by
  have h1z : 1 + z ≠ 0 := fun h0 => hz (eq_neg_of_add_eq_zero_right h0)
  rw [cayleyToLHP_def, neg_mul, neg_im, mul_im]
  simp only [Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_add, Complex.div_re,
    sub_re, one_re, sub_im, one_im, zero_sub, add_re, add_im, Complex.normSq_apply]
  field_simp [(Complex.normSq_pos.mpr h1z).ne']
  ring

private lemma cayleyToLHP_left_inv {z : ℂ} (hz : z ≠ -1) :
    (1 - Complex.I * cayleyToLHP z) / (1 + Complex.I * cayleyToLHP z) = z := by
  have h1z : 1 + z ≠ 0 := fun h0 => hz (eq_neg_of_add_eq_zero_right h0)
  have hIc : Complex.I * cayleyToLHP z = (1 - z) / (1 + z) := by
    rw [cayleyToLHP_def]; linear_combination -((1 - z) / (1 + z)) * Complex.I_mul_I
  rw [hIc, one_sub_div h1z, one_add_div h1z, div_div_div_cancel_right₀ h1z]
  have hnum : 1 + z - (1 - z) = 2 * z := by ring
  have hden : 1 + z + (1 - z) = 2 := by ring
  rw [hnum, hden, mul_div_cancel_left₀ z two_ne_zero]

/-- `cayleyToLHP` maps the open unit disk `ball 0 1` bijectively onto `lowerHalfPlaneSet`. -/
theorem bijOn_cayleyToLHP_ball :
    BijOn cayleyToLHP (ball (0 : ℂ) 1) lowerHalfPlaneSet := by
  refine ⟨fun z hz => ?_, fun z₁ hz₁ z₂ hz₂ h => ?_, fun w hw => ?_⟩
  · have hnorm : ‖z‖ < 1 := by simpa using hz
    have hne : z ≠ -1 := fun h => by rw [h, norm_neg, norm_one] at hnorm; exact lt_irrefl 1 hnorm
    have h1z : 1 + z ≠ 0 := fun h0 => hne (eq_neg_of_add_eq_zero_right h0)
    rw [mem_lowerHalfPlaneSet_iff, cayleyToLHP_im hne]
    have hnsq : Complex.normSq z < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
    exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.mpr h1z)
  · have h1 : z₁ ≠ -1 := fun h => by
      have : ‖z₁‖ < 1 := by simpa using hz₁
      rw [h, norm_neg, norm_one] at this; exact lt_irrefl 1 this
    have h2 : z₂ ≠ -1 := fun h => by
      have : ‖z₂‖ < 1 := by simpa using hz₂
      rw [h, norm_neg, norm_one] at this; exact lt_irrefl 1 this
    rw [← cayleyToLHP_left_inv h1, ← cayleyToLHP_left_inv h2, h]
  · have hw_im : w.im < 0 := mem_lowerHalfPlaneSet_iff.mp hw
    let z := (1 - Complex.I * w) / (1 + Complex.I * w)
    have hden_ne : 1 + Complex.I * w ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp only [add_re, one_re, mul_re, Complex.I_re, zero_mul,
        Complex.I_im, one_mul, zero_sub, zero_re] at this; linarith
    have hz_ball : z ∈ ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_div, div_lt_one (norm_pos_iff.mpr hden_ne)]
      have hsq : ‖1 - Complex.I * w‖ ^ 2 < ‖1 + Complex.I * w‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, sub_re, one_re, mul_re, Complex.I_re, zero_mul,
          Complex.I_im, one_mul, zero_sub, sub_im, one_im, mul_im, zero_add, add_re, add_im]
        nlinarith
      nlinarith [norm_nonneg (1 - Complex.I * w), norm_nonneg (1 + Complex.I * w)]
    refine ⟨z, hz_ball, ?_⟩
    have h1z : 1 + z = 2 / (1 + Complex.I * w) := by dsimp [z]; rw [one_add_div hden_ne]; ring_nf
    have hsub : 1 - z = (2 * (Complex.I * w)) / (1 + Complex.I * w) := by
      dsimp [z]; rw [one_sub_div hden_ne]; ring_nf
    rw [cayleyToLHP_def, hsub, h1z, div_div_div_cancel_right₀ hden_ne]
    linear_combination -w * Complex.I_mul_I

/-- On the unit circle `e^{iθ}`, `cayleyToLHP (unitCircleParam θ) = -tan (θ / 2)`. -/
theorem cayleyToLHP_unitCircleParam {θ : ℝ} (hc : Real.cos (θ / 2) ≠ 0) :
    cayleyToLHP (Complex.unitCircleParam θ) = ((-Real.tan (θ / 2) : ℝ) : ℂ) := by
  let c := Real.cos (θ / 2)
  let s := Real.sin (θ / 2)
  have hu : Complex.unitCircleParam θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.unitCircleParam_def, mul_comm, Complex.exp_mul_I]; simp
  have hcos : Real.cos θ = c ^ 2 - s ^ 2 := by
    have : θ = 2 * (θ / 2) := by ring
    rw [this, Real.cos_two_mul (θ / 2)]
    have hsc := Real.sin_sq_add_cos_sq (θ / 2); dsimp [c, s]; linarith
  have hsin : Real.sin θ = 2 * s * c := by
    have : θ = 2 * (θ / 2) := by ring
    rw [this, Real.sin_two_mul]
  let u := (c : ℂ) + (s : ℂ) * Complex.I
  have hu_ne : u ≠ 0 := fun h0 => hc (by simpa [u] using congrArg Complex.re h0)
  have hsc_c : (s : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq (θ / 2)
  have hI2 : Complex.I ^ 2 = -1 := by rw [sq, Complex.I_mul_I]
  have h1_sub : 1 - Complex.unitCircleParam θ = (-Complex.I * (2 * (s : ℂ))) * u := by
    rw [hu, hcos, hsin]; push_cast; dsimp [u]
    linear_combination -hsc_c + 2 * (s : ℂ) ^ 2 * hI2
  have h1_add : 1 + Complex.unitCircleParam θ = (2 * (c : ℂ)) * u := by
    rw [hu, hcos, hsin]; push_cast; dsimp [u]; linear_combination -hsc_c
  rw [cayleyToLHP_def, h1_sub, h1_add, mul_div_mul_right _ _ hu_ne]
  have hcancel :
      -Complex.I * (-Complex.I * (2 * (s : ℂ)) / (2 * (c : ℂ))) = -((s : ℂ) / (c : ℂ)) := by
    linear_combination ((s : ℂ) / (c : ℂ)) * Complex.I_mul_I
  rw [hcancel, Real.tan_eq_sin_div_cos, Complex.ofReal_neg, Complex.ofReal_div]

/-- Positive real affine rescaling `z_k = a + c * Re Φ(Z_k)` preserves strict monotonicity of
real prevertices. -/
theorem strictMono_real_affine_cayley {ι : Type*} [Preorder ι] {Z : ι → ℂ}
    (hZ : StrictMono fun k => (cayleyToLHP (Z k)).re) (a : ℝ) {c : ℝ} (hc : 0 < c) :
    StrictMono fun k => a + c * (cayleyToLHP (Z k)).re :=
  fun _ _ hij => add_lt_add_right (mul_lt_mul_of_pos_left (hZ hij) hc) a

/-! ## Section 4: Small-`β` Limiting Analysis (`0 < β ≪ 1`, Appendix A) -/

/-- The vertically rescaled bridge walk `(t_k, β * W_k)` for inverse-temperature parameter `β`. -/
@[expose]
def scaleWalk (w : BridgeWalk) (β : ℝ) : BridgeWalk where
  n := w.n
  hn := w.hn
  t := w.t
  ht := w.ht
  ht0 := w.ht0
  htn := w.htn
  W := fun k => β * w.W k
  hW0 := by simp [w.hW0]
  hWn := by simp [w.hWn]

theorem scaleWalk_def (w : BridgeWalk) (β : ℝ) :
    scaleWalk w β =
      { n := w.n, hn := w.hn, t := w.t, ht := w.ht, ht0 := w.ht0, htn := w.htn,
        W := fun k => β * w.W k, hW0 := by simp [w.hW0], hWn := by simp [w.hWn] } := by rfl

@[simp]
theorem walkSlope_scaleWalk (w : BridgeWalk) (β : ℝ) (k : Fin w.n) :
    walkSlope (scaleWalk w β) k = β * walkSlope w k := by
  dsimp only [walkSlope, scaleWalk]; ring

/-- Slope jump `(Δγ/Δt)_{k+1/2} - (Δγ/Δt)_{k-1/2}` at grid index `k`, with zero boundary
slopes outside `[0, 1]`. -/
noncomputable def walkSlopeDiff (w : BridgeWalk) (k : Fin (w.n + 1)) : ℝ :=
  (if hk : k.val < w.n then walkSlope w ⟨k.val, hk⟩ else 0) -
    (if hk : 0 < k.val then walkSlope w ⟨k.val - 1, by omega⟩ else 0)

theorem walkSlopeDiff_def (w : BridgeWalk) (k : Fin (w.n + 1)) :
    walkSlopeDiff w k =
      (if hk : k.val < w.n then walkSlope w ⟨k.val, hk⟩ else 0) -
        (if hk : 0 < k.val then walkSlope w ⟨k.val - 1, by omega⟩ else 0) := by rfl

@[simp]
theorem walkSlopeDiff_zero (w : BridgeWalk) :
    walkSlopeDiff w 0 = walkSlope w ⟨0, w.hn⟩ := by
  rw [walkSlopeDiff_def]; simp [w.hn]

@[simp]
theorem walkSlopeDiff_last (w : BridgeWalk) :
    walkSlopeDiff w (Fin.last w.n) = -walkSlope w ⟨w.n - 1, Nat.sub_lt w.hn zero_lt_one⟩ := by
  rw [walkSlopeDiff_def]; simp [w.hn]

/-- The slope jumps across all `n + 1` grid nodes telescope to `0`. -/
theorem sum_walkSlopeDiff_eq_zero (w : BridgeWalk) :
    ∑ k : Fin (w.n + 1), walkSlopeDiff w k = 0 := by
  simp only [walkSlopeDiff_def, Finset.sum_sub_distrib]
  have h1 : ∑ k : Fin (w.n + 1), (if hk : k.val < w.n then walkSlope w ⟨k.val, hk⟩ else 0) =
      ∑ i : Fin w.n, walkSlope w i := by rw [Fin.sum_univ_castSucc]; simp
  have h2 : ∑ k : Fin (w.n + 1),
      (if hk : 0 < k.val then walkSlope w ⟨k.val - 1, by omega⟩ else 0) =
      ∑ i : Fin w.n, walkSlope w i := by rw [Fin.sum_univ_succ]; simp
  rw [h1, h2, sub_self]

/-- First-order small-`β` derivative of the turning exponent `e_k(β)` at `β = 0`. -/
theorem hasDerivAt_turningExponent_scale (w : BridgeWalk) (k : Fin (w.n + 1)) :
    HasDerivAt (fun β : ℝ => turningExponent (scaleWalk w β) k)
      (walkSlopeDiff w k / Real.pi) 0 := by
  have harctan_mul (s : ℝ) : HasDerivAt (fun β : ℝ => Real.arctan (β * s)) s 0 := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_arctan (0 * s)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const s)
  have hplus : HasDerivAt (fun β : ℝ => etaPlus (scaleWalk w β) k)
      ((if hk : k.val < w.n then walkSlope w ⟨k.val, hk⟩ else 0) / Real.pi) 0 := by
    by_cases hk : k.val < w.n
    · have hfun : (fun β : ℝ => etaPlus (scaleWalk w β) k) =
          fun β : ℝ => (Real.pi / 2 + Real.arctan (β * walkSlope w ⟨k.val, hk⟩)) / Real.pi := by
        ext β; dsimp only [etaPlus, walkSlope, scaleWalk]; simp only [hk, ↓reduceDIte]
        congr 3; ring
      rw [hfun]; simp only [hk, ↓reduceDIte]
      simpa using
        ((harctan_mul (walkSlope w ⟨k.val, hk⟩)).const_add (Real.pi / 2)).div_const Real.pi
    · have hfun : (fun β : ℝ => etaPlus (scaleWalk w β) k) = fun _ : ℝ => (0 : ℝ) := by
        ext β; dsimp only [etaPlus, scaleWalk]; simp only [hk, ↓reduceDIte]
      rw [hfun]; simp only [hk, ↓reduceDIte, zero_div]; exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hminus : HasDerivAt (fun β : ℝ => etaMinus (scaleWalk w β) k)
      (-(if hk : 0 < k.val then walkSlope w ⟨k.val - 1, by omega⟩ else 0) / Real.pi) 0 := by
    by_cases hk : 0 < k.val
    · let i : Fin w.n := ⟨k.val - 1, by omega⟩
      have hfun : (fun β : ℝ => etaMinus (scaleWalk w β) k) =
          fun β : ℝ => (Real.pi / 2 - Real.arctan (β * walkSlope w i)) / Real.pi := by
        ext β; dsimp only [etaMinus, walkSlope, scaleWalk, i]; simp only [hk, ↓reduceDIte]
        congr 3; ring
      rw [hfun]; simp only [hk, ↓reduceDIte]
      simpa [neg_div] using
        (((hasDerivAt_const (0 : ℝ) (Real.pi / 2)).sub (harctan_mul (walkSlope w i))).div_const
          Real.pi)
    · have hfun : (fun β : ℝ => etaMinus (scaleWalk w β) k) = fun _ : ℝ => (0 : ℝ) := by
        ext β; dsimp only [etaMinus, scaleWalk]; simp only [hk, ↓reduceDIte]
      rw [hfun]; simp only [hk, ↓reduceDIte, neg_zero, zero_div]
      exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hfun : (fun β : ℝ => turningExponent (scaleWalk w β) k) =
      fun β : ℝ => etaPlus (scaleWalk w β) k + etaMinus (scaleWalk w β) k - 1 := by
    ext β; rfl
  rw [hfun, walkSlopeDiff_def, sub_div]
  simpa [sub_eq_add_neg, neg_div] using (hplus.add hminus).sub_const 1

/-- Zeroth-order (`β = 0`) Schwarz–Christoffel prevertex `z_{k+1}^{(0)} = sin^2 (π t_k / 2)`. -/
noncomputable def zerothPrevertex (w : BridgeWalk) (k : Fin (w.n + 1)) : ℝ :=
  Real.sin (Real.pi * w.t k / 2) ^ 2

theorem zerothPrevertex_def (w : BridgeWalk) (k : Fin (w.n + 1)) :
    zerothPrevertex w k = Real.sin (Real.pi * w.t k / 2) ^ 2 := by rfl

theorem zerothPrevertex_mem_Icc (w : BridgeWalk) (k : Fin (w.n + 1)) :
    zerothPrevertex w k ∈ Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg _, Real.sin_sq_le_one _⟩

@[simp]
theorem zerothPrevertex_zero (w : BridgeWalk) :
    zerothPrevertex w 0 = 0 := by simp [zerothPrevertex_def, w.ht0]

@[simp]
theorem zerothPrevertex_last (w : BridgeWalk) :
    zerothPrevertex w (Fin.last w.n) = 1 := by
  have htn : w.t (Fin.last w.n) = 1 := w.htn; simp [zerothPrevertex_def, htn]

/-- The zeroth-order prevertices `z_{k+1}^{(0)}` are strictly increasing in `k`. -/
theorem strictMono_zerothPrevertex (w : BridgeWalk) :
    StrictMono (zerothPrevertex w) := by
  intro i j hij
  have hi0 : 0 ≤ Real.pi * w.t i / 2 := by nlinarith [w.t_nonneg i, Real.pi_pos]
  have hjpi : Real.pi * w.t j / 2 ≤ Real.pi / 2 := by nlinarith [w.t_le_one j, Real.pi_pos]
  have hlt : Real.pi * w.t i / 2 < Real.pi * w.t j / 2 := by nlinarith [w.ht hij, Real.pi_pos]
  have hsin_lt : Real.sin (Real.pi * w.t i / 2) < Real.sin (Real.pi * w.t j / 2) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hjpi hlt
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * w.t i / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨hi0, by linarith⟩
  rw [zerothPrevertex_def, zerothPrevertex_def]; nlinarith

/-- The `β = 0` flat-strip map sends `z_{k+1}^{(0)}` back to `t_k`. -/
@[simp]
theorem flatStripMap_zerothPrevertex (w : BridgeWalk) (k : Fin (w.n + 1)) :
    flatStripMap (zerothPrevertex w k) = w.t k := by
  have hk0 : 0 ≤ Real.pi * w.t k / 2 := by nlinarith [w.t_nonneg k, Real.pi_pos]
  have hkpi : Real.pi * w.t k / 2 ≤ Real.pi / 2 := by nlinarith [w.t_le_one k, Real.pi_pos]
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * w.t k / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨hk0, by linarith [Real.pi_pos]⟩
  rw [flatStripMap_def, zerothPrevertex_def, Real.sqrt_sq hsin_nonneg,
    Real.arcsin_sin (by linarith [Real.pi_pos]) hkpi]
  field_simp

/-- Jacobian identity `π * √(z_{k+1}^{(0)} (1 - z_{k+1}^{(0)})) = (π / 2) * sin (π t_k)` for
interior nodes `0 < t_k < 1`. -/
theorem deriv_flatStripMap_zerothPrevertex_inv (w : BridgeWalk) (k : Fin (w.n + 1))
    (hk0 : 0 < w.t k) (hk1 : w.t k < 1) :
    Real.pi * Real.sqrt (zerothPrevertex w k * (1 - zerothPrevertex w k)) =
      (Real.pi / 2) * Real.sin (Real.pi * w.t k) := by
  let θ := Real.pi * w.t k / 2
  have hθ0 : 0 < θ := by dsimp [θ]; nlinarith [Real.pi_pos]
  have hθpi : θ < Real.pi / 2 := by dsimp [θ]; nlinarith [Real.pi_pos]
  have hsin_nonneg : 0 ≤ Real.sin θ := (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)).le
  have hcos_nonneg : 0 ≤ Real.cos θ := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθpi⟩).le
  have hprod : zerothPrevertex w k * (1 - zerothPrevertex w k) = (Real.sin θ * Real.cos θ) ^ 2 := by
    rw [zerothPrevertex_def]
    calc Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2)
        = Real.sin θ ^ 2 * Real.cos θ ^ 2 := by congr 1; linarith [Real.sin_sq_add_cos_sq θ]
      _ = (Real.sin θ * Real.cos θ) ^ 2 := by ring
  rw [hprod, Real.sqrt_sq (mul_nonneg hsin_nonneg hcos_nonneg)]
  have h2θ : Real.pi * w.t k = 2 * θ := by dsimp [θ]; ring
  rw [h2θ, Real.sin_two_mul]; ring

private lemma integral_inv_sqrt_zero_to {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∫ y in (0 : ℝ)..u, (Real.sqrt (y * (1 - y)))⁻¹ = Real.pi * flatStripMap u := by
  have h1 := integral_arcsineDensity_Icc le_rfl hu.1 hu.2
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu.1] at h1
  have hcongr : ∫ x in (0 : ℝ)..u, arcsineDensity x =
      Real.pi⁻¹ * ∫ y in (0 : ℝ)..u, (Real.sqrt (y * (1 - y)))⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun y hy => ?_)
    rw [uIoc_of_le hu.1] at hy
    rcases hy.2.eq_or_lt with rfl | hyu
    · by_cases hy1 : y = 1
      · subst hy1; rw [arcsineDensity_of_not_mem_Ioo (by simp)]; simp
      · rw [arcsineDensity_of_mem_Ioo ⟨hy.1, lt_of_le_of_ne hu.2 hy1⟩, mul_inv]
    · rw [arcsineDensity_of_mem_Ioo ⟨hy.1, hyu.trans_le hu.2⟩, mul_inv]
  rw [hcongr] at h1
  have h0 : flatStripMap 0 = 0 := by simp [flatStripMap_def]
  rw [h0, sub_zero] at h1
  have hpi := congrArg (Real.pi * ·) h1
  rwa [mul_inv_cancel_left₀ Real.pi_ne_zero] at hpi

/-- **Exact Imaginary-Part Summation-by-Parts Identity (`eqs 1066-1123`)**: at every grid node `l`,
the zeroth-order imaginary Schwarz–Christoffel integral reproduces `w.W l` identically. -/
theorem imaginary_part_summation_by_parts (w : BridgeWalk) (l : Fin (w.n + 1)) :
    -Real.pi⁻¹ * ∑ k : Fin (w.n + 1),
      walkSlopeDiff w k *
        ∫ y in (0 : ℝ)..min (zerothPrevertex w l) (zerothPrevertex w k),
          (Real.sqrt (y * (1 - y)))⁻¹ = w.W l := by
  have hint (k : Fin (w.n + 1)) :
      ∫ y in (0 : ℝ)..min (zerothPrevertex w l) (zerothPrevertex w k),
        (Real.sqrt (y * (1 - y)))⁻¹ = Real.pi * min (w.t l) (w.t k) := by
    have hmin_z : min (zerothPrevertex w l) (zerothPrevertex w k) =
        zerothPrevertex w (min l k) := ((strictMono_zerothPrevertex w).monotone.map_min).symm
    have hmin_t : min (w.t l) (w.t k) = w.t (min l k) := (w.ht.monotone.map_min).symm
    rw [hmin_z, integral_inv_sqrt_zero_to (zerothPrevertex_mem_Icc w _),
      flatStripMap_zerothPrevertex, hmin_t]
  simp_rw [hint]
  have hsum_parts : ∑ k : Fin (w.n + 1), walkSlopeDiff w k * (Real.pi * min (w.t l) (w.t k)) =
      -Real.pi * ∑ i : Fin w.n,
        walkSlope w i * (min (w.t l) (w.t i.succ) - min (w.t l) (w.t i.castSucc)) := by
    simp only [walkSlopeDiff_def, sub_mul, Finset.sum_sub_distrib]
    have h1 : ∑ k : Fin (w.n + 1),
        (if hk : k.val < w.n then walkSlope w ⟨k.val, hk⟩ else 0) *
          (Real.pi * min (w.t l) (w.t k)) =
        ∑ i : Fin w.n, walkSlope w i * (Real.pi * min (w.t l) (w.t i.castSucc)) := by
      rw [Fin.sum_univ_castSucc]; simp
    have h2 : ∑ k : Fin (w.n + 1),
        (if hk : 0 < k.val then walkSlope w ⟨k.val - 1, by omega⟩ else 0) *
          (Real.pi * min (w.t l) (w.t k)) =
        ∑ i : Fin w.n, walkSlope w i * (Real.pi * min (w.t l) (w.t i.succ)) := by
      rw [Fin.sum_univ_succ]; simp
    rw [h1, h2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have htel : ∑ i : Fin w.n,
      walkSlope w i * (min (w.t l) (w.t i.succ) - min (w.t l) (w.t i.castSucc)) =
      ∑ i : Fin w.n, if i.val < l.val then w.W i.succ - w.W i.castSucc else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hil
    · have h1 : w.t i.succ ≤ w.t l := w.ht.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hil))
      have h2 : w.t i.castSucc ≤ w.t l := (w.t_castSucc_lt_succ i).le.trans h1
      rw [min_eq_right h1, min_eq_right h2, walkSlope_def]
      have hne : w.t i.succ - w.t i.castSucc ≠ 0 := sub_ne_zero.mpr (w.t_castSucc_lt_succ i).ne'
      field_simp
    · have h1 : w.t l ≤ w.t i.castSucc := w.ht.monotone (not_lt.mp hil)
      have h2 : w.t l ≤ w.t i.succ := h1.trans (w.t_castSucc_lt_succ i).le
      rw [min_eq_left h2, min_eq_left h1, sub_self, mul_zero]
  have hsum_ite : ∑ i : Fin w.n, (if i.val < l.val then w.W i.succ - w.W i.castSucc else 0) =
      w.W l := by
    have hstep : ∀ m : ℕ, (hm : m ≤ w.n) →
        ∑ i : Fin w.n, (if i.val < m then w.W i.succ - w.W i.castSucc else 0) =
          w.W ⟨m, Nat.lt_succ_of_le hm⟩ := by
      intro m; induction m with
      | zero => simp [Fin.zero_eta, w.hW0]
      | succ m ih =>
        intro hm
        have hsplit (i : Fin w.n) :
            (if i.val < m + 1 then w.W i.succ - w.W i.castSucc else 0) =
              (if i.val < m then w.W i.succ - w.W i.castSucc else 0) +
                (if i = ⟨m, hm⟩ then w.W i.succ - w.W i.castSucc else 0) := by
          by_cases him : i = ⟨m, hm⟩
          · subst him; simp
          · have hlt_iff : i.val < m + 1 ↔ i.val < m := Nat.lt_succ_iff_lt_or_eq.trans
              ⟨fun h => h.resolve_right (fun h0 => him (Fin.ext h0)), Or.inl⟩
            simp [him, hlt_iff]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [ih (Nat.le_of_lt hm)]
        have hsucc_eq : (⟨m, hm⟩ : Fin w.n).succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := by ext; simp
        change w.W (⟨m, hm⟩ : Fin w.n).castSucc +
          (w.W (⟨m, hm⟩ : Fin w.n).succ - w.W (⟨m, hm⟩ : Fin w.n).castSucc) = _
        rw [hsucc_eq]; ring
    exact hstep l.val (Nat.lt_succ_iff.mp l.isLt)
  rw [hsum_parts, htel, hsum_ite]
  calc -Real.pi⁻¹ * (-Real.pi * w.W l) = (Real.pi⁻¹ * Real.pi) * w.W l := by ring
    _ = w.W l := by rw [inv_mul_cancel₀ Real.pi_ne_zero, one_mul]

/-- Logarithmic sine-squared kernel integral `∫₀ᵘ log |sin²(π s / 2) - sin²(π t / 2)| ds`. -/
noncomputable def logSinKernelIntegral (u t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, Real.log |Real.sin (Real.pi * s / 2) ^ 2 - Real.sin (Real.pi * t / 2) ^ 2|

theorem logSinKernelIntegral_def (u t : ℝ) :
    logSinKernelIntegral u t =
      ∫ s in (0 : ℝ)..u,
        Real.log |Real.sin (Real.pi * s / 2) ^ 2 - Real.sin (Real.pi * t / 2) ^ 2| := by rfl

/-- The logarithmic sine-squared kernel is interval-integrable on every `[a, b]`. -/
theorem intervalIntegrable_logSinKernel (a b t : ℝ) :
    IntervalIntegrable
      (fun s : ℝ => Real.log |Real.sin (Real.pi * s / 2) ^ 2 - Real.sin (Real.pi * t / 2) ^ 2|)
      volume a b := by
  let f : ℝ → ℝ := fun s => Real.sin (Real.pi * s / 2) ^ 2 - Real.sin (Real.pi * t / 2) ^ 2
  have hf_ana : AnalyticOnNhd ℝ f univ := fun s _ =>
    ((Real.analyticAt_sin.comp (by fun_prop : AnalyticAt ℝ (fun x => Real.pi * x / 2) s)).pow 2).sub
      analyticAt_const
  simpa [f, Real.norm_eq_abs] using
    MeromorphicOn.intervalIntegrable_log_norm (fun s _ => hf_ana.meromorphicOn s (mem_univ s))

/-- Reflection decomposition `I_t(1) = I_t(u) + I_{1-t}(1-u)` via `s ↦ 1 - s`. -/
theorem logSinKernelIntegral_one_eq_add (u t : ℝ) :
    logSinKernelIntegral 1 t =
      logSinKernelIntegral u t + logSinKernelIntegral (1 - u) (1 - t) := by
  rw [logSinKernelIntegral_def, logSinKernelIntegral_def, logSinKernelIntegral_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_logSinKernel 0 u t) (intervalIntegrable_logSinKernel u 1 t)]
  congr 1
  have hint_eq (s : ℝ) :
      Real.log |Real.sin (Real.pi * (1 - s) / 2) ^ 2 - Real.sin (Real.pi * t / 2) ^ 2| =
        Real.log |Real.sin (Real.pi * s / 2) ^ 2 - Real.sin (Real.pi * (1 - t) / 2) ^ 2| := by
    have hs : Real.sin (Real.pi * (1 - s) / 2) = Real.cos (Real.pi * s / 2) := by
      have : Real.pi * (1 - s) / 2 = Real.pi / 2 - Real.pi * s / 2 := by ring
      rw [this, Real.sin_pi_div_two_sub]
    have ht : Real.sin (Real.pi * (1 - t) / 2) = Real.cos (Real.pi * t / 2) := by
      have : Real.pi * (1 - t) / 2 = Real.pi / 2 - Real.pi * t / 2 := by ring
      rw [this, Real.sin_pi_div_two_sub]
    have hsq : Real.sin (Real.pi * (1 - s) / 2) ^ 2 - Real.sin (Real.pi * t / 2) ^ 2 =
        -(Real.sin (Real.pi * s / 2) ^ 2 - Real.sin (Real.pi * (1 - t) / 2) ^ 2) := by
      rw [hs, ht]
      have h1 := Real.sin_sq_add_cos_sq (Real.pi * s / 2)
      have h2 := Real.sin_sq_add_cos_sq (Real.pi * t / 2); linarith
    rw [hsq, abs_neg]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun s : ℝ => Real.log |Real.sin (Real.pi * s / 2) ^ 2 - Real.sin (Real.pi * t / 2) ^ 2|)
    (1 : ℝ) (a := (0 : ℝ)) (b := 1 - u)
  simp only [sub_zero, sub_sub_cancel] at hcomp
  rw [← hcomp]
  exact intervalIntegral.integral_congr fun s _ => hint_eq s

/-- First-order scale correction `c` (`eq 1154`) fixing `z_n = 1` (`ξ_n = 0`). -/
noncomputable def firstOrderScaleCorr (w : BridgeWalk) (β : ℝ) : ℝ :=
  -(β / Real.pi) * ∑ k : Fin (w.n + 1), walkSlopeDiff w k * logSinKernelIntegral 1 (w.t k)

theorem firstOrderScaleCorr_def (w : BridgeWalk) (β : ℝ) :
    firstOrderScaleCorr w β =
      -(β / Real.pi) * ∑ k : Fin (w.n + 1), walkSlopeDiff w k * logSinKernelIntegral 1 (w.t k) := by
  rfl

/-- Repaired first-order prevertex perturbation `ξ_l` (`eqs 1141, 1162-1173`) solving the
linearized real-part Schwarz–Christoffel system with `ξ_0 = ξ_n = 0`. -/
noncomputable def firstOrderPrevertexCorr (w : BridgeWalk) (β : ℝ) (l : Fin (w.n + 1)) : ℝ :=
  -((Real.pi / 2) * Real.sin (Real.pi * w.t l)) *
    (firstOrderScaleCorr w β * w.t l +
      (β / Real.pi) * ∑ k : Fin (w.n + 1), walkSlopeDiff w k * logSinKernelIntegral (w.t l) (w.t k))

theorem firstOrderPrevertexCorr_def (w : BridgeWalk) (β : ℝ) (l : Fin (w.n + 1)) :
    firstOrderPrevertexCorr w β l =
      -((Real.pi / 2) * Real.sin (Real.pi * w.t l)) *
        (firstOrderScaleCorr w β * w.t l +
          (β / Real.pi) *
            ∑ k : Fin (w.n + 1), walkSlopeDiff w k * logSinKernelIntegral (w.t l) (w.t k)) := by
  rfl

/-- Boundary condition `ξ_0 = 0` at `t_0 = 0`. -/
@[simp]
theorem firstOrderPrevertexCorr_zero (w : BridgeWalk) (β : ℝ) :
    firstOrderPrevertexCorr w β 0 = 0 := by simp [firstOrderPrevertexCorr_def, w.ht0]

/-- Boundary condition `ξ_n = 0` at `t_n = 1`. -/
@[simp]
theorem firstOrderPrevertexCorr_last (w : BridgeWalk) (β : ℝ) :
    firstOrderPrevertexCorr w β (Fin.last w.n) = 0 := by
  have htn : w.t (Fin.last w.n) = 1 := w.htn; simp [firstOrderPrevertexCorr_def, htn]

/-- At every interior grid node `0 < l < n`, `firstOrderPrevertexCorr` satisfies the repaired
first-order real-part Schwarz–Christoffel linear equation (`eq 1141`). -/
theorem firstOrderPrevertexCorr_solves_real_system (w : BridgeWalk) (β : ℝ) (l : Fin (w.n + 1))
    (hl0 : 0 < l.val) (hln : l.val < w.n) :
    -firstOrderPrevertexCorr w β l / ((Real.pi / 2) * Real.sin (Real.pi * w.t l)) =
      firstOrderScaleCorr w β * w.t l +
        (β / Real.pi) *
          ∑ k : Fin (w.n + 1), walkSlopeDiff w k * logSinKernelIntegral (w.t l) (w.t k) := by
  have ht0 : 0 < w.t l := by rw [← w.ht0]; exact w.ht (Fin.mk_lt_mk.mpr hl0)
  have ht1 : w.t l < 1 := by rw [← w.htn]; exact w.ht (Fin.mk_lt_mk.mpr hln)
  have hsin_pos : 0 < Real.sin (Real.pi * w.t l) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0)
      ((mul_lt_iff_lt_one_right Real.pi_pos).mpr ht1)
  have hden : (Real.pi / 2) * Real.sin (Real.pi * w.t l) ≠ 0 := by positivity
  rw [firstOrderPrevertexCorr_def, neg_mul, neg_neg, mul_div_cancel_left₀ _ hden]

/-- Repaired two-sum formula (`eqs 1162-1173`) for the first-order prevertex shift `ξ_l`,
correcting the Jacobian prefactor `(1/2) sin(π t_l)`, the signs of both sums, and the upper
integration limits `t_l` and `1 - t_l`. -/
theorem firstOrderPrevertexCorr_eq_two_sums (w : BridgeWalk) (β : ℝ) (l : Fin (w.n + 1)) :
    firstOrderPrevertexCorr w β l =
      -((β / 2) * Real.sin (Real.pi * w.t l) * (1 - w.t l)) *
        ∑ k : Fin (w.n + 1), walkSlopeDiff w k * logSinKernelIntegral (w.t l) (w.t k) +
      ((β / 2) * Real.sin (Real.pi * w.t l) * w.t l) *
        ∑ k : Fin (w.n + 1),
          walkSlopeDiff w k * logSinKernelIntegral (1 - w.t l) (1 - w.t k) := by
  rw [firstOrderPrevertexCorr_def, firstOrderScaleCorr_def]
  have hsum :
      ∑ k : Fin (w.n + 1), walkSlopeDiff w k * logSinKernelIntegral 1 (w.t k) =
        (∑ k : Fin (w.n + 1), walkSlopeDiff w k * logSinKernelIntegral (w.t l) (w.t k)) +
          ∑ k : Fin (w.n + 1),
            walkSlopeDiff w k * logSinKernelIntegral (1 - w.t l) (1 - w.t k) := by
    simp_rw [logSinKernelIntegral_one_eq_add (w.t l), mul_add, Finset.sum_add_distrib]
  rw [hsum]
  set S1 := ∑ k : Fin (w.n + 1), walkSlopeDiff w k * logSinKernelIntegral (w.t l) (w.t k)
  set S2 := ∑ k : Fin (w.n + 1),
    walkSlopeDiff w k * logSinKernelIntegral (1 - w.t l) (1 - w.t k)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

end Papers.arxiv_2312_17705
