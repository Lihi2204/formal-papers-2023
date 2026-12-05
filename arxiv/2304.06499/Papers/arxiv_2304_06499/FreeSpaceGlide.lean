module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Segal, Aharon Bar-Gill, Nahum
   Shimkin, "Altitude-Loss Optimal Glides in Engine Failure Emergencies -- Accounting for Ground
   Obstacles and Wind", arXiv:2304.06499 (v1), https://arxiv.org/abs/2304.06499v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06499.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Segment

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# ALO Free-Space Glide and ALO Manifold (`arXiv:2304.06499v1`)

This module formalizes Section II.D (Theorem 1, the speed-to-fly equation `eq:SpeedToFly`, and
the constrained optimal airspeed `eq:Vopt`) and Section III.A (the ALO manifold
`eq:TheALOManfiold` and its homogeneity, bounds, strict triangle inequality, and continuity)
of Segal, Bar-Gill, and Shimkin (`arXiv:2304.06499v1`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_06499

open Real MeasureTheory
open scoped RealInnerProductSpace

/-! ### 1. Strict Convexity and Monotonicity of the Zero-Bank Sink Rate -/

/-- Derivative of the zero-bank sink rate `V ↦ f_0(V, 0)` at any `V > 0`. -/
theorem AircraftParams.hasDerivAt_sinkRate_zero (p : AircraftParams) {V : ℝ} (hV : 0 < V) :
    HasDerivAt (fun x => p.sinkRate x 0)
      (p.kSR * (3 * V ^ 4 - p.vZero ^ 4) / V ^ 2) V := by
  have hV0 : V ≠ 0 := ne_of_gt hV
  have h1 : HasDerivAt (fun x : ℝ => x ^ 4 + p.vZero ^ 4) (4 * V ^ 3) V := by
    simpa using (hasDerivAt_pow 4 V).add_const (p.vZero ^ 4)
  have h2 : HasDerivAt (fun x : ℝ => (x ^ 4 + p.vZero ^ 4) / x)
      ((4 * V ^ 3 * V - (V ^ 4 + p.vZero ^ 4) * 1) / V ^ 2) V :=
    h1.div (hasDerivAt_id V) hV0
  have hfn : (fun x => p.sinkRate x 0) = fun x => p.kSR * ((x ^ 4 + p.vZero ^ 4) / x) := by
    ext x; exact p.sinkRate_zero_bank x
  rw [hfn]
  convert h2.const_mul p.kSR using 1
  field_simp [hV0]
  ring

private lemma AircraftParams.sinkRate_sub_tangent (p : AircraftParams) {V₀ V : ℝ}
    (hV₀ : 0 < V₀) (hV : 0 < V) :
    p.sinkRate V 0 -
        (p.sinkRate V₀ 0 + (p.kSR * (3 * V₀ ^ 4 - p.vZero ^ 4) / V₀ ^ 2) * (V - V₀)) =
      p.kSR * (V - V₀) ^ 2 * ((V + 2 * V₀) + p.vZero ^ 4 / (V * V₀ ^ 2)) := by
  rw [p.sinkRate_zero_bank, p.sinkRate_zero_bank]
  have hV0 : V ≠ 0 := ne_of_gt hV
  have hV₀0 : V₀ ≠ 0 := ne_of_gt hV₀
  field_simp [hV0, hV₀0]; ring

private lemma AircraftParams.sinkRate_ge_tangent (p : AircraftParams) {V₀ V : ℝ}
    (hV₀ : 0 < V₀) (hV : 0 < V) :
    p.sinkRate V₀ 0 + (p.kSR * (3 * V₀ ^ 4 - p.vZero ^ 4) / V₀ ^ 2) * (V - V₀) ≤
      p.sinkRate V 0 := by
  have heq := p.sinkRate_sub_tangent hV₀ hV
  have hnn : 0 ≤ p.kSR * (V - V₀) ^ 2 * ((V + 2 * V₀) + p.vZero ^ 4 / (V * V₀ ^ 2)) := by
    have hk := p.kSR_pos; have hv0 := p.vZero_pos; positivity
  linarith

private lemma AircraftParams.sinkRate_gt_tangent (p : AircraftParams) {V₀ V : ℝ}
    (hV₀ : 0 < V₀) (hV : 0 < V) (hne : V ≠ V₀) :
    p.sinkRate V₀ 0 + (p.kSR * (3 * V₀ ^ 4 - p.vZero ^ 4) / V₀ ^ 2) * (V - V₀) <
      p.sinkRate V 0 := by
  have heq := p.sinkRate_sub_tangent hV₀ hV
  have hsq : 0 < (V - V₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hpos : 0 < p.kSR * (V - V₀) ^ 2 * ((V + 2 * V₀) + p.vZero ^ 4 / (V * V₀ ^ 2)) := by
    have hk := p.kSR_pos; have hv0 := p.vZero_pos; positivity
  linarith

/-- The zero-bank sink rate `V ↦ f_0(V, 0)` is strictly convex on `(0, ∞)`. -/
theorem AircraftParams.strictConvexOn_sinkRate (p : AircraftParams) :
    StrictConvexOn ℝ (Set.Ioi 0) (fun V => p.sinkRate V 0) := by
  refine ⟨convex_Ioi (0 : ℝ), ?_⟩
  intro x hx y hy hxy a b ha hb hab
  rw [Set.mem_Ioi] at hx hy
  set z := a * x + b * y
  have hz : 0 < z := by dsimp [z]; positivity
  have hxz : x ≠ z := fun h => hxy (by nlinarith)
  have hyz : y ≠ z := fun h => hxy (by nlinarith)
  set d := p.kSR * (3 * z ^ 4 - p.vZero ^ 4) / z ^ 2
  have h1 := mul_lt_mul_of_pos_left (p.sinkRate_gt_tangent hz hx hxz) ha
  have h2 := mul_lt_mul_of_pos_left (p.sinkRate_gt_tangent hz hy hyz) hb
  have hlin : a * (p.sinkRate z 0 + d * (x - z)) + b * (p.sinkRate z 0 + d * (y - z)) =
      p.sinkRate z 0 := by
    dsimp [z]; linear_combination p.sinkRate (a * x + b * y) 0 * hab - d * (a * x + b * y) * hab
  simp only [smul_eq_mul]
  linarith

/-- The zero-bank sink rate is strictly decreasing on `(0, V_{ms}]`. -/
theorem AircraftParams.strictAntiOn_sinkRate_zero (p : AircraftParams) :
    StrictAntiOn (fun V => p.sinkRate V 0) (Set.Ioc 0 p.minSinkSpeed) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc 0 p.minSinkSpeed)
  · intro x hx; exact (p.hasDerivAt_sinkRate_zero hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(p.hasDerivAt_sinkRate_zero hx.1).deriv]
    have h4 : x ^ 4 < p.minSinkSpeed ^ 4 :=
      pow_lt_pow_left₀ hx.2 (le_of_lt hx.1) (by norm_num)
    have h34 : 3 * x ^ 4 < p.vZero ^ 4 := by rw [← p.minSinkSpeed_pow_four]; linarith
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg p.kSR_pos (sub_neg.mpr h34))
      (sq_pos_of_pos hx.1)

/-- The zero-bank sink rate is strictly increasing on `[V_{ms}, ∞)`. -/
theorem AircraftParams.strictMonoOn_sinkRate_zero (p : AircraftParams) :
    StrictMonoOn (fun V => p.sinkRate V 0) (Set.Ici p.minSinkSpeed) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici p.minSinkSpeed)
  · intro x hx
    exact (p.hasDerivAt_sinkRate_zero (lt_of_lt_of_le p.minSinkSpeed_pos hx)).continuousAt
      |>.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := lt_trans p.minSinkSpeed_pos hx
    rw [(p.hasDerivAt_sinkRate_zero hx0).deriv]
    have h4 : p.minSinkSpeed ^ 4 < x ^ 4 :=
      pow_lt_pow_left₀ hx (le_of_lt p.minSinkSpeed_pos) (by norm_num)
    have h34 : p.vZero ^ 4 < 3 * x ^ 4 := by rw [← p.minSinkSpeed_pow_four]; linarith
    exact div_pos (mul_pos p.kSR_pos (sub_pos.mpr h34)) (sq_pos_of_pos hx0)

/-- The zero-bank sink rate attains its global minimum on `(0, ∞)` at `minSinkSpeed`. -/
theorem AircraftParams.sinkRate_ge_minSink (p : AircraftParams) {V : ℝ} (hV : 0 < V) :
    p.sinkRate p.minSinkSpeed 0 ≤ p.sinkRate V 0 := by
  rcases le_total V p.minSinkSpeed with hle | hge
  · exact p.strictAntiOn_sinkRate_zero.antitoneOn ⟨hV, hle⟩ ⟨p.minSinkSpeed_pos, le_rfl⟩ hle
  · exact p.strictMonoOn_sinkRate_zero.monotoneOn le_rfl hge hge

/-! ### 2. Derivative of the Glide Slope and Speed-to-Fly Equation (`eq:SpeedToFly`) -/

private lemma sq_sub_sq_pos_of_gt_minFeasibleSpeed {W_par W_perp V : ℝ}
    (hV : minFeasibleSpeed W_par W_perp < V) : 0 < V ^ 2 - W_perp ^ 2 := by
  have habs : |W_perp| < V := lt_of_le_of_lt (abs_le_minFeasibleSpeed W_par W_perp) hV
  have hsq : W_perp ^ 2 < V ^ 2 := by
    rw [← sq_abs W_perp]; exact sq_lt_sq' (by linarith [abs_nonneg W_perp]) habs
  linarith

private lemma hasDerivAt_groundSpeed {W_par W_perp V : ℝ}
    (hV : minFeasibleSpeed W_par W_perp < V) :
    HasDerivAt (fun x => groundSpeed W_par W_perp x)
      (V / Real.sqrt (V ^ 2 - W_perp ^ 2)) V := by
  have hsub : 0 < V ^ 2 - W_perp ^ 2 := sq_sub_sq_pos_of_gt_minFeasibleSpeed hV
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 - W_perp ^ 2) (2 * V) V := by
    simpa using (hasDerivAt_pow 2 V).sub_const (W_perp ^ 2)
  have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 - W_perp ^ 2) + W_par)
      (2 * V / (2 * Real.sqrt (V ^ 2 - W_perp ^ 2))) V :=
    (h1.sqrt (ne_of_gt hsub)).add_const W_par
  have hfn : (fun x => groundSpeed W_par W_perp x) =
      fun x => Real.sqrt (x ^ 2 - W_perp ^ 2) + W_par := by
    ext x; exact groundSpeed_def W_par W_perp x
  rw [hfn]
  convert h2 using 1
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hsub)]

private lemma AircraftParams.two_mul_speedToFlyExpr_eq (p : AircraftParams) (W_par W_perp V : ℝ)
    (hsq : 0 ≤ V ^ 2 - W_perp ^ 2) :
    2 * p.speedToFlyExpr W_par W_perp V =
      (3 * V ^ 4 - p.vZero ^ 4) * Real.sqrt (V ^ 2 - W_perp ^ 2) * groundSpeed W_par W_perp V -
        V ^ 2 * (V ^ 4 + p.vZero ^ 4) := by
  rw [p.speedToFlyExpr_def, groundSpeed_def]
  have hs2 : Real.sqrt (V ^ 2 - W_perp ^ 2) ^ 2 = V ^ 2 - W_perp ^ 2 := Real.sq_sqrt hsq
  linear_combination (3 * V ^ 4 - p.vZero ^ 4) * hs2.symm

/-- Derivative of the glide slope `V ↦ f_g(V)` for `V > V_b` (Section II.D, Eq. `eq:SpeedToFly`). -/
theorem AircraftParams.hasDerivAt_glideSlope (p : AircraftParams) {W_par W_perp V : ℝ}
    (hV : minFeasibleSpeed W_par W_perp < V) :
    HasDerivAt (fun x => p.glideSlope W_par W_perp x)
      ((2 * p.kSR * p.speedToFlyExpr W_par W_perp V) /
        (V ^ 2 * Real.sqrt (V ^ 2 - W_perp ^ 2) * groundSpeed W_par W_perp V ^ 2)) V := by
  have hVpos : 0 < V := lt_of_le_of_lt (minFeasibleSpeed_nonneg _ _) hV
  have hsub : 0 < V ^ 2 - W_perp ^ 2 := sq_sub_sq_pos_of_gt_minFeasibleSpeed hV
  have hspos : 0 < Real.sqrt (V ^ 2 - W_perp ^ 2) := Real.sqrt_pos.mpr hsub
  have hvgpos : 0 < groundSpeed W_par W_perp V := groundSpeed_pos_of_gt_minFeasibleSpeed hV
  have hdiv := (p.hasDerivAt_sinkRate_zero hVpos).div (hasDerivAt_groundSpeed hV)
    (ne_of_gt hvgpos)
  have hfn : (fun x => p.glideSlope W_par W_perp x) =
      fun x => p.sinkRate x 0 / groundSpeed W_par W_perp x := by
    ext x; exact p.glideSlope_def W_par W_perp x
  rw [hfn]
  convert hdiv using 1
  rw [p.sinkRate_zero_bank]
  have h2e := p.two_mul_speedToFlyExpr_eq W_par W_perp V (le_of_lt hsub)
  field_simp [ne_of_gt hVpos, ne_of_gt hspos, ne_of_gt hvgpos]
  linear_combination p.kSR * h2e

/-- Auxiliary function `Φ(t)` in `t = V^2`, strictly increasing on `(max(w, sqrt(c / 3)), ∞)`. -/
private noncomputable def phiAux (w c t : ℝ) : ℝ :=
  Real.sqrt (t - w) - t * (t ^ 2 + c) / (Real.sqrt (t - w) * (3 * t ^ 2 - c))

private lemma hasDerivAt_phiAux {w c t : ℝ} (htw : w < t) (htc : c < 3 * t ^ 2) :
    HasDerivAt (phiAux w c)
      (((t ^ 2 + c) * (3 * (t - w) * (t ^ 2 + c) + t * (3 * t ^ 2 - c))) /
        (2 * (Real.sqrt (t - w) * (t - w)) * (3 * t ^ 2 - c) ^ 2)) t := by
  have htw_pos : 0 < t - w := sub_pos.mpr htw
  have htc_pos : 0 < 3 * t ^ 2 - c := sub_pos.mpr htc
  have hs_pos : 0 < Real.sqrt (t - w) := Real.sqrt_pos.mpr htw_pos
  have hs_deriv : HasDerivAt (fun x : ℝ => Real.sqrt (x - w))
      (1 / (2 * Real.sqrt (t - w))) t := by
    simpa using ((hasDerivAt_id t).sub_const w).sqrt (ne_of_gt htw_pos)
  have hnum : HasDerivAt (fun x : ℝ => x * (x ^ 2 + c)) (3 * t ^ 2 + c) t := by
    have hq : HasDerivAt (fun x : ℝ => x ^ 2 + c) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).add_const c
    have hm : HasDerivAt (fun x : ℝ => x * (x ^ 2 + c)) (1 * (t ^ 2 + c) + t * (2 * t)) t :=
      (hasDerivAt_id t).mul hq
    convert hm using 1; ring
  have hpoly : HasDerivAt (fun x : ℝ => 3 * x ^ 2 - c) (6 * t) t := by
    have hq : HasDerivAt (fun x : ℝ => 3 * x ^ 2) (3 * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (3 : ℝ)
    convert hq.sub_const c using 1; ring
  have hden : HasDerivAt (fun x : ℝ => Real.sqrt (x - w) * (3 * x ^ 2 - c))
      (1 / (2 * Real.sqrt (t - w)) * (3 * t ^ 2 - c) + Real.sqrt (t - w) * (6 * t)) t :=
    hs_deriv.mul hpoly
  have hden0 : Real.sqrt (t - w) * (3 * t ^ 2 - c) ≠ 0 :=
    mul_ne_zero (ne_of_gt hs_pos) (ne_of_gt htc_pos)
  have htot : HasDerivAt
      (fun x : ℝ => Real.sqrt (x - w) - x * (x ^ 2 + c) / (Real.sqrt (x - w) * (3 * x ^ 2 - c)))
      (1 / (2 * Real.sqrt (t - w)) -
        ((3 * t ^ 2 + c) * (Real.sqrt (t - w) * (3 * t ^ 2 - c)) -
          t * (t ^ 2 + c) *
            (1 / (2 * Real.sqrt (t - w)) * (3 * t ^ 2 - c) + Real.sqrt (t - w) * (6 * t))) /
        (Real.sqrt (t - w) * (3 * t ^ 2 - c)) ^ 2) t :=
    hs_deriv.sub (hnum.div hden hden0)
  have hfn : phiAux w c = fun x =>
      Real.sqrt (x - w) - x * (x ^ 2 + c) / (Real.sqrt (x - w) * (3 * x ^ 2 - c)) := rfl
  rw [hfn]
  convert htot using 1
  have hs2 : Real.sqrt (t - w) ^ 2 = t - w := Real.sq_sqrt (le_of_lt htw_pos)
  set s := Real.sqrt (t - w)
  have hs0 : s ≠ 0 := ne_of_gt hs_pos
  have htc0 : 3 * t ^ 2 - c ≠ 0 := ne_of_gt htc_pos
  have htw_eq : t - w = s ^ 2 := hs2.symm
  rw [htw_eq, mul_pow]
  have hD : 2 * (s * s ^ 2) * (3 * t ^ 2 - c) ^ 2 ≠ 0 := by positivity
  apply mul_right_cancel₀ hD
  rw [div_mul_cancel₀ _ hD, sub_mul]
  have h1 : 1 / (2 * s) * (2 * (s * s ^ 2) * (3 * t ^ 2 - c) ^ 2) =
      s ^ 2 * (3 * t ^ 2 - c) ^ 2 := by field_simp [hs0]
  have h2 : ((3 * t ^ 2 + c) * (s * (3 * t ^ 2 - c)) -
      t * (t ^ 2 + c) * (1 / (2 * s) * (3 * t ^ 2 - c) + s * (6 * t))) /
      (s ^ 2 * (3 * t ^ 2 - c) ^ 2) * (2 * (s * s ^ 2) * (3 * t ^ 2 - c) ^ 2) =
      2 * s * ((3 * t ^ 2 + c) * (s * (3 * t ^ 2 - c)) -
        t * (t ^ 2 + c) * (1 / (2 * s) * (3 * t ^ 2 - c) + s * (6 * t))) := by
    field_simp [hs0, htc0]
  rw [h1, h2]
  field_simp [hs0]
  ring

private lemma AircraftParams.strictMonoOn_phiAux_comp_sq (p : AircraftParams)
    (W_par W_perp : ℝ) :
    StrictMonoOn (fun V => phiAux (W_perp ^ 2) (p.vZero ^ 4) (V ^ 2))
      (Set.Ioi (max (minFeasibleSpeed W_par W_perp) p.minSinkSpeed)) := by
  set L := max (minFeasibleSpeed W_par W_perp) p.minSinkSpeed
  set w := W_perp ^ 2
  set c := p.vZero ^ 4
  have hc : 0 < c := pow_pos p.vZero_pos 4
  have hL0 : 0 < L := lt_of_lt_of_le p.minSinkSpeed_pos (le_max_right _ _)
  have hderiv : ∀ V ∈ Set.Ioi L,
      ∃ d > 0, HasDerivAt (fun x => phiAux w c (x ^ 2)) d V := by
    intro V hV
    have hVb : minFeasibleSpeed W_par W_perp < V := lt_of_le_of_lt (le_max_left _ _) hV
    have hVms : p.minSinkSpeed < V := lt_of_le_of_lt (le_max_right _ _) hV
    have hVpos : 0 < V := lt_trans hL0 hV
    have htw : w < V ^ 2 := by linarith [sq_sub_sq_pos_of_gt_minFeasibleSpeed hVb]
    have htc : c < 3 * (V ^ 2) ^ 2 := by
      have h4 : p.minSinkSpeed ^ 4 < V ^ 4 :=
        pow_lt_pow_left₀ hVms (le_of_lt p.minSinkSpeed_pos) (by norm_num)
      have h34 : p.vZero ^ 4 < 3 * V ^ 4 := by rw [← p.minSinkSpeed_pow_four]; linarith
      linarith [show (V ^ 2) ^ 2 = V ^ 4 by ring]
    have hphi := hasDerivAt_phiAux htw htc
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * V) V := by simpa using hasDerivAt_pow 2 V
    have hcomp : HasDerivAt (fun x => phiAux w c (x ^ 2)) _ V :=
      HasDerivAt.comp (h := fun x : ℝ => x ^ 2) V hphi hsq
    refine ⟨_, ?_, hcomp⟩
    have htw_pos : 0 < V ^ 2 - w := sub_pos.mpr htw
    have htc_pos : 0 < 3 * (V ^ 2) ^ 2 - c := sub_pos.mpr htc
    have hs_pos : 0 < Real.sqrt (V ^ 2 - w) := Real.sqrt_pos.mpr htw_pos
    positivity
  apply strictMonoOn_of_deriv_pos (convex_Ioi L)
  · intro x hx; obtain ⟨_, _, hd⟩ := hderiv x hx; exact hd.continuousAt.continuousWithinAt
  · intro x hx; rw [interior_Ioi] at hx; obtain ⟨_, hdpos, hd⟩ := hderiv x hx; rwa [hd.deriv]

private lemma AircraftParams.speedToFlyExpr_eq_phiAux (p : AircraftParams) {W_par W_perp V : ℝ}
    (hVb : minFeasibleSpeed W_par W_perp < V) (hVms : p.minSinkSpeed < V) :
    2 * p.speedToFlyExpr W_par W_perp V =
      Real.sqrt (V ^ 2 - W_perp ^ 2) * (3 * V ^ 4 - p.vZero ^ 4) *
        (W_par + phiAux (W_perp ^ 2) (p.vZero ^ 4) (V ^ 2)) := by
  have hsub := sq_sub_sq_pos_of_gt_minFeasibleSpeed hVb
  have h4 := pow_lt_pow_left₀ hVms (le_of_lt p.minSinkSpeed_pos) (show 4 ≠ 0 by norm_num)
  have htc : 0 < 3 * V ^ 4 - p.vZero ^ 4 := by rw [← p.minSinkSpeed_pow_four]; linarith
  rw [p.two_mul_speedToFlyExpr_eq W_par W_perp V (le_of_lt hsub), groundSpeed_def, phiAux,
    show (V ^ 2) ^ 2 = V ^ 4 by ring]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hsub), ne_of_gt htc]
  ring

private lemma AircraftParams.speedToFly_factor_pos (p : AircraftParams) {W_par W_perp V : ℝ}
    (hVb : minFeasibleSpeed W_par W_perp < V) (hVms : p.minSinkSpeed < V) :
    0 < Real.sqrt (V ^ 2 - W_perp ^ 2) * (3 * V ^ 4 - p.vZero ^ 4) := by
  have hs := Real.sqrt_pos.mpr (sq_sub_sq_pos_of_gt_minFeasibleSpeed hVb)
  have h4 := pow_lt_pow_left₀ hVms (le_of_lt p.minSinkSpeed_pos) (show 4 ≠ 0 by norm_num)
  have htc : 0 < 3 * V ^ 4 - p.vZero ^ 4 := by rw [← p.minSinkSpeed_pow_four]; linarith
  exact mul_pos hs htc

private lemma AircraftParams.speedToFlyExpr_neg_of_le_minSink (p : AircraftParams)
    {W_par W_perp V : ℝ} (hVb : minFeasibleSpeed W_par W_perp < V) (hVms : V ≤ p.minSinkSpeed) :
    p.speedToFlyExpr W_par W_perp V < 0 := by
  have hsub := sq_sub_sq_pos_of_gt_minFeasibleSpeed hVb
  have hVpos : 0 < V := lt_of_le_of_lt (minFeasibleSpeed_nonneg _ _) hVb
  have h4 : V ^ 4 ≤ p.minSinkSpeed ^ 4 := pow_le_pow_left₀ (le_of_lt hVpos) hVms 4
  have h34 : 3 * V ^ 4 - p.vZero ^ 4 ≤ 0 := by rw [← p.minSinkSpeed_pow_four]; linarith
  have hprod : (3 * V ^ 4 - p.vZero ^ 4) * Real.sqrt (V ^ 2 - W_perp ^ 2) *
      groundSpeed W_par W_perp V ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h34 (Real.sqrt_nonneg _))
      (le_of_lt (groundSpeed_pos_of_gt_minFeasibleSpeed hVb))
  have hpos : 0 < V ^ 2 * (V ^ 4 + p.vZero ^ 4) := by have hv0 := p.vZero_pos; positivity
  linarith [p.two_mul_speedToFlyExpr_eq W_par W_perp V (le_of_lt hsub)]

private lemma AircraftParams.speedToFlyExpr_at_left_endpoint_neg (p : AircraftParams)
    (W_par W_perp : ℝ) :
    p.speedToFlyExpr W_par W_perp (max (minFeasibleSpeed W_par W_perp) p.minSinkSpeed) < 0 := by
  set L := max (minFeasibleSpeed W_par W_perp) p.minSinkSpeed
  have hLpos : 0 < L := lt_of_lt_of_le p.minSinkSpeed_pos (le_max_right _ _)
  have hL_ge_abs : |W_perp| ≤ L :=
    le_trans (abs_le_minFeasibleSpeed W_par W_perp) (le_max_left _ _)
  have hsub : 0 ≤ L ^ 2 - W_perp ^ 2 := by
    have : W_perp ^ 2 ≤ L ^ 2 := by
      rw [← sq_abs W_perp]; exact sq_le_sq' (by linarith [abs_nonneg W_perp]) hL_ge_abs
    linarith
  have h2 := p.two_mul_speedToFlyExpr_eq W_par W_perp L hsub
  have hzero : (3 * L ^ 4 - p.vZero ^ 4) * Real.sqrt (L ^ 2 - W_perp ^ 2) *
      groundSpeed W_par W_perp L = 0 := by
    rcases le_total (minFeasibleSpeed W_par W_perp) p.minSinkSpeed with hle | hge
    · rw [show L = p.minSinkSpeed from max_eq_right hle, p.minSinkSpeed_pow_four]; ring
    · rw [show L = minFeasibleSpeed W_par W_perp from max_eq_left hge,
        groundSpeed_def, minFeasibleSpeed_def, Real.sq_sqrt (by positivity),
        show W_perp ^ 2 + max 0 (-W_par) ^ 2 - W_perp ^ 2 = max 0 (-W_par) ^ 2 by ring,
        Real.sqrt_sq (le_max_left 0 (-W_par))]
      rcases le_total 0 (-W_par) with hw | hw
      · rw [max_eq_right hw]; ring
      · rw [max_eq_left hw]; ring
  have hpos : 0 < L ^ 2 * (L ^ 4 + p.vZero ^ 4) := by have hv0 := p.vZero_pos; positivity
  linarith

private lemma AircraftParams.continuous_speedToFlyExpr (p : AircraftParams) (W_par W_perp : ℝ) :
    Continuous (fun V => p.speedToFlyExpr W_par W_perp V) := by
  have hfn : (fun V => p.speedToFlyExpr W_par W_perp V) = fun V =>
      V ^ 6 - (3 / 2 : ℝ) * V ^ 4 * W_perp ^ 2 +
        (1 / 2 : ℝ) * W_par * Real.sqrt (V ^ 2 - W_perp ^ 2) * (3 * V ^ 4 - p.vZero ^ 4) -
        V ^ 2 * p.vZero ^ 4 + (1 / 2 : ℝ) * W_perp ^ 2 * p.vZero ^ 4 := by
    ext V; exact p.speedToFlyExpr_def W_par W_perp V
  rw [hfn]; fun_prop

private lemma AircraftParams.phiAux_eq_neg_of_speedToFlyExpr_eq_zero (p : AircraftParams)
    {W_par W_perp V : ℝ} (hVb : minFeasibleSpeed W_par W_perp < V) (hVms : p.minSinkSpeed < V)
    (hEq : p.speedToFlyExpr W_par W_perp V = 0) :
    W_par + phiAux (W_perp ^ 2) (p.vZero ^ 4) (V ^ 2) = 0 := by
  have h := p.speedToFlyExpr_eq_phiAux hVb hVms
  rw [hEq, mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (ne_of_gt (p.speedToFly_factor_pos hVb hVms))

/-- Existence and uniqueness of the speed-to-fly root `V^* ∈ (V_b, ∞)` (Section II.D,
Eq. `eq:SpeedToFly`). -/
theorem AircraftParams.existsUnique_speedToFly_root (p : AircraftParams) (W_par W_perp : ℝ) :
    ∃! V, minFeasibleSpeed W_par W_perp < V ∧ p.speedToFlyExpr W_par W_perp V = 0 := by
  set L := max (minFeasibleSpeed W_par W_perp) p.minSinkSpeed
  have hLneg := p.speedToFlyExpr_at_left_endpoint_neg W_par W_perp
  set R := max (L + 1) (1 + 3 * |W_par| + 3 * W_perp ^ 2 + 2 * p.vZero ^ 4)
  have hLR : L < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hv04 : 0 ≤ p.vZero ^ 4 := pow_nonneg (le_of_lt p.vZero_pos) 4
  have hR1 : 1 ≤ R :=
    le_trans (by linarith [abs_nonneg W_par, sq_nonneg W_perp]) (le_max_right _ _)
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hRpos_expr : 0 < p.speedToFlyExpr W_par W_perp R := by
    have hs_le : Real.sqrt (R ^ 2 - W_perp ^ 2) ≤ R :=
      (Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))).trans_eq (Real.sqrt_sq (le_of_lt hRpos))
    have h4 := pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) hLR)
      (le_of_lt p.minSinkSpeed_pos) (show 4 ≠ 0 by norm_num)
    have h34_pos : 0 < 3 * R ^ 4 - p.vZero ^ 4 := by rw [← p.minSinkSpeed_pow_four]; linarith
    have h34_le : 3 * R ^ 4 - p.vZero ^ 4 ≤ 3 * R ^ 4 := by
      linarith [pow_nonneg (le_of_lt p.vZero_pos) 4]
    have hterm : -(3 * |W_par| * R ^ 5) ≤
        W_par * Real.sqrt (R ^ 2 - W_perp ^ 2) * (3 * R ^ 4 - p.vZero ^ 4) := by
      have h2 := mul_le_mul hs_le h34_le (le_of_lt h34_pos) (le_of_lt hRpos)
      have h4' := mul_le_mul_of_nonneg_right (neg_abs_le W_par)
        (mul_nonneg (Real.sqrt_nonneg (R ^ 2 - W_perp ^ 2)) (le_of_lt h34_pos))
      nlinarith [abs_nonneg W_par]
    have hR4_le : R ^ 4 ≤ R ^ 5 := by nlinarith [pow_nonneg (le_of_lt hRpos) 4]
    have hR2_le : R ^ 2 ≤ R ^ 5 := by
      nlinarith [pow_nonneg (le_of_lt hRpos) 2, pow_le_pow_left₀ zero_le_one hR1 3]
    have hR_big : 1 + 3 * |W_par| + 3 * W_perp ^ 2 + 2 * p.vZero ^ 4 ≤ R := le_max_right _ _
    have h2expr : 2 * p.speedToFlyExpr W_par W_perp R =
        2 * R ^ 6 - 3 * R ^ 4 * W_perp ^ 2 +
          W_par * Real.sqrt (R ^ 2 - W_perp ^ 2) * (3 * R ^ 4 - p.vZero ^ 4) -
          2 * R ^ 2 * p.vZero ^ 4 + W_perp ^ 2 * p.vZero ^ 4 := by
      rw [p.speedToFlyExpr_def]; ring
    nlinarith [pow_pos hRpos 5, sq_nonneg W_perp, pow_nonneg (le_of_lt p.vZero_pos) 4,
      mul_nonneg (sq_nonneg W_perp) (pow_nonneg (le_of_lt p.vZero_pos) 4)]
  obtain ⟨Vstar, hVstar_mem, hVstar_eq⟩ := intermediate_value_Icc (le_of_lt hLR)
    (p.continuous_speedToFlyExpr W_par W_perp).continuousOn ⟨le_of_lt hLneg, le_of_lt hRpos_expr⟩
  have hVstar_gt_L : L < Vstar :=
    lt_of_le_of_ne hVstar_mem.1 (fun h => by rw [← h] at hVstar_eq; linarith)
  refine ⟨Vstar, ⟨lt_of_le_of_lt (le_max_left _ _) hVstar_gt_L, hVstar_eq⟩, ?_⟩
  intro V ⟨hVb, hVeq⟩
  have hV_gt_ms : p.minSinkSpeed < V := by
    by_contra hle; push Not at hle; linarith [p.speedToFlyExpr_neg_of_le_minSink hVb hle]
  have hphiV := p.phiAux_eq_neg_of_speedToFlyExpr_eq_zero hVb hV_gt_ms hVeq
  have hphiStar := p.phiAux_eq_neg_of_speedToFlyExpr_eq_zero
    (lt_of_le_of_lt (le_max_left _ _) hVstar_gt_L) (lt_of_le_of_lt (le_max_right _ _) hVstar_gt_L)
    hVstar_eq
  exact (p.strictMonoOn_phiAux_comp_sq W_par W_perp).injOn (max_lt hVb hV_gt_ms) hVstar_gt_L
    (by linarith)

/-- Unconstrained optimal airspeed `V^* ∈ (V_b, ∞)` solving the speed-to-fly equation
(Section II.D, Eq. `eq:SpeedToFly`). -/
noncomputable def AircraftParams.vStar (p : AircraftParams) (W_par W_perp : ℝ) : ℝ :=
  Classical.choose (p.existsUnique_speedToFly_root W_par W_perp)

theorem AircraftParams.vStar_gt_minFeasibleSpeed (p : AircraftParams) (W_par W_perp : ℝ) :
    minFeasibleSpeed W_par W_perp < p.vStar W_par W_perp :=
  (Classical.choose_spec (p.existsUnique_speedToFly_root W_par W_perp)).1.1

@[simp]
theorem AircraftParams.speedToFlyExpr_vStar (p : AircraftParams) (W_par W_perp : ℝ) :
    p.speedToFlyExpr W_par W_perp (p.vStar W_par W_perp) = 0 :=
  (Classical.choose_spec (p.existsUnique_speedToFly_root W_par W_perp)).1.2

theorem AircraftParams.vStar_unique (p : AircraftParams) {W_par W_perp V : ℝ}
    (hVb : minFeasibleSpeed W_par W_perp < V) (hEq : p.speedToFlyExpr W_par W_perp V = 0) :
    V = p.vStar W_par W_perp :=
  (Classical.choose_spec (p.existsUnique_speedToFly_root W_par W_perp)).2 V ⟨hVb, hEq⟩

theorem AircraftParams.vStar_gt_minSinkSpeed (p : AircraftParams) (W_par W_perp : ℝ) :
    p.minSinkSpeed < p.vStar W_par W_perp := by
  by_contra hle; push Not at hle
  linarith [p.speedToFlyExpr_neg_of_le_minSink (p.vStar_gt_minFeasibleSpeed W_par W_perp) hle,
    p.speedToFlyExpr_vStar W_par W_perp]

private lemma AircraftParams.speedToFlyExpr_neg_of_lt_vStar (p : AircraftParams)
    {W_par W_perp V : ℝ} (hVb : minFeasibleSpeed W_par W_perp < V)
    (hLt : V < p.vStar W_par W_perp) : p.speedToFlyExpr W_par W_perp V < 0 := by
  rcases le_or_gt V p.minSinkSpeed with hle | hgt
  · exact p.speedToFlyExpr_neg_of_le_minSink hVb hle
  · have hstar0 := p.phiAux_eq_neg_of_speedToFlyExpr_eq_zero
      (p.vStar_gt_minFeasibleSpeed W_par W_perp) (p.vStar_gt_minSinkSpeed W_par W_perp)
      (p.speedToFlyExpr_vStar W_par W_perp)
    have hphi_lt := p.strictMonoOn_phiAux_comp_sq W_par W_perp (max_lt hVb hgt)
      (max_lt (p.vStar_gt_minFeasibleSpeed W_par W_perp) (p.vStar_gt_minSinkSpeed W_par W_perp)) hLt
    have hprod := mul_neg_of_pos_of_neg (p.speedToFly_factor_pos hVb hgt)
      (by linarith : W_par + phiAux _ _ _ < 0)
    linarith [p.speedToFlyExpr_eq_phiAux hVb hgt]

private lemma AircraftParams.speedToFlyExpr_pos_of_gt_vStar (p : AircraftParams)
    {W_par W_perp V : ℝ} (hGt : p.vStar W_par W_perp < V) :
    0 < p.speedToFlyExpr W_par W_perp V := by
  have hVb := lt_trans (p.vStar_gt_minFeasibleSpeed W_par W_perp) hGt
  have hVms := lt_trans (p.vStar_gt_minSinkSpeed W_par W_perp) hGt
  have hstar0 := p.phiAux_eq_neg_of_speedToFlyExpr_eq_zero
    (p.vStar_gt_minFeasibleSpeed W_par W_perp) (p.vStar_gt_minSinkSpeed W_par W_perp)
    (p.speedToFlyExpr_vStar W_par W_perp)
  have hphi_lt := p.strictMonoOn_phiAux_comp_sq W_par W_perp
    (max_lt (p.vStar_gt_minFeasibleSpeed W_par W_perp) (p.vStar_gt_minSinkSpeed W_par W_perp))
    (max_lt hVb hVms) hGt
  have hprod := mul_pos (p.speedToFly_factor_pos hVb hVms)
    (by linarith : 0 < W_par + phiAux _ _ _)
  linarith [p.speedToFlyExpr_eq_phiAux hVb hVms]

/-- The glide slope is strictly decreasing on `(V_b, V^*]`. -/
theorem AircraftParams.strictAntiOn_glideSlope (p : AircraftParams) (W_par W_perp : ℝ) :
    StrictAntiOn (fun V => p.glideSlope W_par W_perp V)
      (Set.Ioc (minFeasibleSpeed W_par W_perp) (p.vStar W_par W_perp)) := by
  apply strictAntiOn_of_deriv_neg
    (convex_Ioc (minFeasibleSpeed W_par W_perp) (p.vStar W_par W_perp))
  · intro x hx; exact (p.hasDerivAt_glideSlope hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(p.hasDerivAt_glideSlope hx.1).deriv]
    have hnum := mul_neg_of_pos_of_neg (mul_pos two_pos p.kSR_pos)
      (p.speedToFlyExpr_neg_of_lt_vStar hx.1 hx.2)
    have hVpos : 0 < x := lt_of_le_of_lt (minFeasibleSpeed_nonneg _ _) hx.1
    have hspos := Real.sqrt_pos.mpr (sq_sub_sq_pos_of_gt_minFeasibleSpeed hx.1)
    have hvgpos := groundSpeed_pos_of_gt_minFeasibleSpeed hx.1
    exact div_neg_of_neg_of_pos hnum (by positivity)

/-- The glide slope is strictly increasing on `[V^*, ∞)`. -/
theorem AircraftParams.strictMonoOn_glideSlope (p : AircraftParams) (W_par W_perp : ℝ) :
    StrictMonoOn (fun V => p.glideSlope W_par W_perp V)
      (Set.Ici (p.vStar W_par W_perp)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (p.vStar W_par W_perp))
  · intro x hx
    exact (p.hasDerivAt_glideSlope
      (lt_of_lt_of_le (p.vStar_gt_minFeasibleSpeed W_par W_perp) hx)).continuousAt
      |>.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hVb := lt_trans (p.vStar_gt_minFeasibleSpeed W_par W_perp) hx
    rw [(p.hasDerivAt_glideSlope hVb).deriv]
    have hnum := mul_pos (mul_pos two_pos p.kSR_pos) (p.speedToFlyExpr_pos_of_gt_vStar hx)
    have hVpos : 0 < x := lt_of_le_of_lt (minFeasibleSpeed_nonneg _ _) hVb
    have hspos := Real.sqrt_pos.mpr (sq_sub_sq_pos_of_gt_minFeasibleSpeed hVb)
    have hvgpos := groundSpeed_pos_of_gt_minFeasibleSpeed hVb
    exact div_pos hnum (by positivity)

/-! ### 3. Constrained Optimal Airspeed `vOpt` (`eq:Vopt`) -/

/-- Constrained optimal gliding airspeed `V_{opt} = min(max(V_{stall}(1), V^*), V_{max})`
(Section II.D, Eq. `eq:Vopt`). -/
noncomputable def AircraftParams.vOpt (p : AircraftParams) (W_par W_perp : ℝ) : ℝ :=
  min (max (p.vStall 1) (p.vStar W_par W_perp)) p.V_max

theorem AircraftParams.vOpt_def (p : AircraftParams) (W_par W_perp : ℝ) :
    p.vOpt W_par W_perp = min (max (p.vStall 1) (p.vStar W_par W_perp)) p.V_max := by rfl

theorem AircraftParams.vOpt_mem_Icc (p : AircraftParams) (W_par W_perp : ℝ) :
    p.vStall 1 ≤ p.vOpt W_par W_perp ∧ p.vOpt W_par W_perp ≤ p.V_max := by
  rw [p.vOpt_def]
  exact ⟨le_min (le_max_left _ _) p.vStall_one_le_vMax, min_le_right _ _⟩

theorem AircraftParams.vOpt_gt_minFeasibleSpeed (p : AircraftParams) {W_par W_perp : ℝ}
    (hVmax : minFeasibleSpeed W_par W_perp < p.V_max) :
    minFeasibleSpeed W_par W_perp < p.vOpt W_par W_perp := by
  rw [p.vOpt_def]
  exact lt_min (lt_of_lt_of_le (p.vStar_gt_minFeasibleSpeed W_par W_perp) (le_max_right _ _)) hVmax

/-- `vOpt` strictly minimizes the glide slope over all feasible airspeeds
`V ∈ [V_{stall}(1), V_{max}]` with `V > V_b`. -/
theorem AircraftParams.glideSlope_vOpt_lt (p : AircraftParams) {W_par W_perp V : ℝ}
    (hlo : p.vStall 1 ≤ V) (hhi : V ≤ p.V_max) (hVb : minFeasibleSpeed W_par W_perp < V)
    (hne : V ≠ p.vOpt W_par W_perp) :
    p.glideSlope W_par W_perp (p.vOpt W_par W_perp) < p.glideSlope W_par W_perp V := by
  have hVb_opt := p.vOpt_gt_minFeasibleSpeed (lt_of_lt_of_le hVb hhi)
  rcases le_or_gt (p.vStar W_par W_perp) (p.vStall 1) with h1 | h1
  · have hopt : p.vOpt W_par W_perp = p.vStall 1 := by
      rw [p.vOpt_def, max_eq_left h1, min_eq_left p.vStall_one_le_vMax]
    rw [hopt] at hne ⊢
    exact p.strictMonoOn_glideSlope W_par W_perp h1 (le_trans h1 hlo)
      (lt_of_le_of_ne hlo hne.symm)
  · rcases le_or_gt p.V_max (p.vStar W_par W_perp) with h2 | h2
    · have hopt : p.vOpt W_par W_perp = p.V_max := by
        rw [p.vOpt_def, max_eq_right (le_of_lt h1), min_eq_right h2]
      rw [hopt] at hne hVb_opt ⊢
      exact p.strictAntiOn_glideSlope W_par W_perp ⟨hVb, le_trans hhi h2⟩ ⟨hVb_opt, h2⟩
        (lt_of_le_of_ne hhi hne)
    · have hopt : p.vOpt W_par W_perp = p.vStar W_par W_perp := by
        rw [p.vOpt_def, max_eq_right (le_of_lt h1), min_eq_left (le_of_lt h2)]
      rw [hopt] at hne ⊢
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact p.strictAntiOn_glideSlope W_par W_perp ⟨hVb, le_of_lt hlt⟩
          ⟨p.vStar_gt_minFeasibleSpeed W_par W_perp, le_rfl⟩ hlt
      · exact p.strictMonoOn_glideSlope W_par W_perp le_rfl (le_of_lt hgt) hgt

/-- `vOpt` minimizes the glide slope over all feasible airspeeds
`V ∈ [V_{stall}(1), V_{max}]` with `V > V_b`. -/
theorem AircraftParams.glideSlope_vOpt_le (p : AircraftParams) {W_par W_perp V : ℝ}
    (hlo : p.vStall 1 ≤ V) (hhi : V ≤ p.V_max) (hVb : minFeasibleSpeed W_par W_perp < V) :
    p.glideSlope W_par W_perp (p.vOpt W_par W_perp) ≤ p.glideSlope W_par W_perp V := by
  by_cases hEq : V = p.vOpt W_par W_perp
  · rw [hEq]
  · exact le_of_lt (p.glideSlope_vOpt_lt hlo hhi hVb hEq)

/-- Extension of glide-slope optimality to the boundary `V = V_b` when `V_g(V_b) > 0`. -/
private lemma AircraftParams.glideSlope_vOpt_le_of_groundSpeed_pos (p : AircraftParams)
    {W_par W_perp V : ℝ} (hlo : p.vStall 1 ≤ V) (hhi : V ≤ p.V_max)
    (hVb : minFeasibleSpeed W_par W_perp ≤ V) (hvg : 0 < groundSpeed W_par W_perp V)
    (hVmax : minFeasibleSpeed W_par W_perp < p.V_max) :
    p.glideSlope W_par W_perp (p.vOpt W_par W_perp) ≤ p.glideSlope W_par W_perp V ∧
      (V ≠ p.vOpt W_par W_perp →
        p.glideSlope W_par W_perp (p.vOpt W_par W_perp) < p.glideSlope W_par W_perp V) := by
  rcases eq_or_lt_of_le hVb with hEq | hLt
  · have hVopt_gt : V < p.vOpt W_par W_perp := by
      rw [← hEq]; exact p.vOpt_gt_minFeasibleSpeed hVmax
    have hstar_gt : V < p.vStar W_par W_perp := by
      rw [← hEq]; exact p.vStar_gt_minFeasibleSpeed W_par W_perp
    have hVopt_le_star : p.vOpt W_par W_perp ≤ p.vStar W_par W_perp := by
      rw [p.vOpt_def, max_eq_right (le_of_lt (lt_of_le_of_lt hlo hstar_gt))]
      exact min_le_left _ _
    let m := (V + p.vOpt W_par W_perp) / 2
    have hVm : V < m := by dsimp [m]; linarith
    have hm_opt : m < p.vOpt W_par W_perp := by dsimp [m]; linarith
    have hm_star : m ≤ p.vStar W_par W_perp := le_trans (le_of_lt hm_opt) hVopt_le_star
    have hopt_lt_m := p.strictAntiOn_glideSlope W_par W_perp ⟨by linarith, hm_star⟩
      ⟨p.vOpt_gt_minFeasibleSpeed hVmax, hVopt_le_star⟩ hm_opt
    have hcont : ContinuousAt (fun x => p.glideSlope W_par W_perp x) V := by
      have hfn : (fun x => p.glideSlope W_par W_perp x) =
          fun x => p.kSR * ((x ^ 4 + p.vZero ^ 4) / x) /
            (Real.sqrt (x ^ 2 - W_perp ^ 2) + W_par) := by
        ext x; rw [p.glideSlope_def, p.sinkRate_zero_bank, groundSpeed_def]
      rw [hfn]
      have hV0 : V ≠ 0 := ne_of_gt (lt_of_lt_of_le p.vStall_one_pos hlo)
      have hvg0 : Real.sqrt (V ^ 2 - W_perp ^ 2) + W_par ≠ 0 := by
        rw [← groundSpeed_def]; exact ne_of_gt hvg
      fun_prop (disch := assumption)
    have htend : Filter.Tendsto (fun x => p.glideSlope W_par W_perp x)
        (nhdsWithin V (Set.Ioi V)) (nhds (p.glideSlope W_par W_perp V)) :=
      hcont.continuousWithinAt
    have hm_le_V : p.glideSlope W_par W_perp m ≤ p.glideSlope W_par W_perp V := by
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT hVm] with x hx
      exact le_of_lt (p.strictAntiOn_glideSlope W_par W_perp
        ⟨by linarith [hx.1], le_trans (le_of_lt hx.2) hm_star⟩ ⟨by linarith, hm_star⟩ hx.2)
    have hstrict := lt_of_lt_of_le hopt_lt_m hm_le_V
    exact ⟨le_of_lt hstrict, fun _ => hstrict⟩
  · exact ⟨p.glideSlope_vOpt_le hlo hhi hLt, fun hne => p.glideSlope_vOpt_lt hlo hhi hLt hne⟩

/-! ### 4. The ALO Manifold (`eq:TheALOManfiold`) -/

/-- The ALO manifold `M(dx, dy) = ‖(dx, dy)‖ · f_g(V_{opt}(W_∥(ψ_g), W_⊥(ψ_g)))`
(Section III.A, Eq. `eq:TheALOManfiold`). -/
noncomputable def AircraftParams.aloManifold (p : AircraftParams)
    (W dp : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖dp‖ * p.glideSlope (inPlaneWind W (groundHeading dp)) (crosswind W (groundHeading dp))
    (p.vOpt (inPlaneWind W (groundHeading dp)) (crosswind W (groundHeading dp)))

theorem AircraftParams.aloManifold_def (p : AircraftParams)
    (W dp : EuclideanSpace ℝ (Fin 2)) :
    p.aloManifold W dp =
      ‖dp‖ * p.glideSlope (inPlaneWind W (groundHeading dp)) (crosswind W (groundHeading dp))
        (p.vOpt (inPlaneWind W (groundHeading dp)) (crosswind W (groundHeading dp))) := by rfl

@[simp]
theorem AircraftParams.aloManifold_zero (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2)) :
    p.aloManifold W 0 = 0 := by
  rw [p.aloManifold_def]; simp

private lemma groundHeading_smul_pos {c : ℝ} (hc : 0 < c) (dp : EuclideanSpace ℝ (Fin 2)) :
    groundHeading (c • dp) = groundHeading dp := by
  rw [groundHeading_def, groundHeading_def, Real.arctan2_def, Real.arctan2_def]
  change Complex.arg ((c * dp 0 : ℝ) + (c * dp 1 : ℝ) * Complex.I) = _
  rw [show ((c * dp 0 : ℝ) : ℂ) + ((c * dp 1 : ℝ) : ℂ) * Complex.I =
      (c : ℂ) * (((dp 0 : ℝ) : ℂ) + ((dp 1 : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.arg_real_mul _ hc

/-- Positive homogeneity of the ALO manifold: `M(c · dp) = c · M(dp)` for `c ≥ 0`. -/
theorem AircraftParams.aloManifold_smul (p : AircraftParams) (W dp : EuclideanSpace ℝ (Fin 2))
    {c : ℝ} (hc : 0 ≤ c) :
    p.aloManifold W (c • dp) = c * p.aloManifold W dp := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp
  · rw [p.aloManifold_def, p.aloManifold_def, groundHeading_smul_pos hpos dp, norm_smul,
      Real.norm_of_nonneg (le_of_lt hpos)]
    ring

/-- Strict positivity of the ALO manifold for nonzero displacements when `‖W‖ < V_{max}`. -/
theorem AircraftParams.aloManifold_pos (p : AircraftParams) {W dp : EuclideanSpace ℝ (Fin 2)}
    (hW : ‖W‖ < p.V_max) (hdp : dp ≠ 0) : 0 < p.aloManifold W dp := by
  rw [p.aloManifold_def]
  have hVb := lt_of_le_of_lt (minFeasibleSpeed_le_norm W (groundHeading dp)) hW
  exact mul_pos (norm_pos_iff.mpr hdp) (p.glideSlope_pos (p.vOpt_gt_minFeasibleSpeed hVb))

/-- Nonnegativity of the ALO manifold when `‖W‖ < V_{max}`. -/
theorem AircraftParams.aloManifold_nonneg (p : AircraftParams) {W : EuclideanSpace ℝ (Fin 2)}
    (hW : ‖W‖ < p.V_max) (dp : EuclideanSpace ℝ (Fin 2)) : 0 ≤ p.aloManifold W dp := by
  by_cases hdp : dp = 0
  · subst hdp; simp
  · exact le_of_lt (p.aloManifold_pos hW hdp)

/-- Linear lower bound on the ALO manifold: `c · ‖dp‖ ≤ M(dp)` for a positive constant `c`. -/
theorem AircraftParams.aloManifold_ge_mul_norm (p : AircraftParams)
    {W : EuclideanSpace ℝ (Fin 2)} (hW : ‖W‖ < p.V_max) :
    ∃ c > 0, ∀ dp, c * ‖dp‖ ≤ p.aloManifold W dp := by
  refine ⟨p.sinkRate p.minSinkSpeed 0 / (p.V_max + ‖W‖),
    div_pos (p.sinkRate_pos p.minSinkSpeed_pos 0) (by linarith [p.hV_max, norm_nonneg W]), ?_⟩
  intro dp
  rw [p.aloManifold_def]
  set ψ := groundHeading dp; set W_par := inPlaneWind W ψ; set W_perp := crosswind W ψ
  set V := p.vOpt W_par W_perp
  have hV_gt := p.vOpt_gt_minFeasibleSpeed (lt_of_le_of_lt (minFeasibleSpeed_le_norm W ψ) hW)
  have hV_mem := p.vOpt_mem_Icc W_par W_perp
  have hV_pos : 0 < V := lt_of_lt_of_le p.vStall_one_pos hV_mem.1
  have hvg_pos := groundSpeed_pos_of_gt_minFeasibleSpeed hV_gt
  have hvg_le : groundSpeed W_par W_perp V ≤ p.V_max + ‖W‖ := by
    rw [groundSpeed_def]
    have hs_le := (Real.sqrt_le_sqrt (sub_le_self (V ^ 2) (sq_nonneg W_perp))).trans_eq
      (Real.sqrt_sq (le_of_lt hV_pos))
    linarith [hV_mem.2, le_trans (le_abs_self W_par) (abs_inPlaneWind_le_norm W ψ)]
  have hfg_ge : p.sinkRate p.minSinkSpeed 0 / (p.V_max + ‖W‖) ≤ p.glideSlope W_par W_perp V := by
    rw [p.glideSlope_def]
    exact (div_le_div_of_nonneg_left (le_of_lt (p.sinkRate_pos p.minSinkSpeed_pos 0))
      hvg_pos hvg_le).trans
      (div_le_div_of_nonneg_right (p.sinkRate_ge_minSink hV_pos) (le_of_lt hvg_pos))
  nlinarith [norm_nonneg dp]

/-- Linear upper bound on the ALO manifold: `M(dp) ≤ C · ‖dp‖` for a positive constant `C`. -/
theorem AircraftParams.aloManifold_le_mul_norm (p : AircraftParams)
    {W : EuclideanSpace ℝ (Fin 2)} (hW : ‖W‖ < p.V_max) :
    ∃ C > 0, ∀ dp, p.aloManifold W dp ≤ C * ‖dp‖ := by
  refine ⟨p.sinkRate p.V_max 0 / (p.V_max - ‖W‖),
    div_pos (p.sinkRate_pos p.hV_max 0) (sub_pos.mpr hW), ?_⟩
  intro dp
  rw [p.aloManifold_def]
  set ψ := groundHeading dp; set W_par := inPlaneWind W ψ; set W_perp := crosswind W ψ
  have hfg_le := p.glideSlope_vOpt_le p.vStall_one_le_vMax le_rfl
    (lt_of_le_of_lt (minFeasibleSpeed_le_norm W ψ) hW)
  have hvg_ge : p.V_max - ‖W‖ ≤ groundSpeed W_par W_perp p.V_max := by
    rw [groundSpeed_def]
    by_cases hneg : p.V_max - ‖W‖ - W_par ≤ 0
    · linarith [Real.sqrt_nonneg (p.V_max ^ 2 - W_perp ^ 2)]
    · push Not at hneg
      have hsq : (p.V_max - ‖W‖ - W_par) ^ 2 ≤ p.V_max ^ 2 - W_perp ^ 2 := by
        have hpyth := inPlaneWind_sq_add_crosswind_sq W ψ
        have hw_ge : 0 ≤ ‖W‖ + W_par := by
          linarith [neg_le_of_abs_le (abs_inPlaneWind_le_norm W ψ)]
        nlinarith [hW]
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (le_of_lt hneg)] at hrt; linarith
  have hfg_ub : p.glideSlope W_par W_perp p.V_max ≤ p.sinkRate p.V_max 0 / (p.V_max - ‖W‖) := by
    rw [p.glideSlope_def]
    exact div_le_div_of_nonneg_left (le_of_lt (p.sinkRate_pos p.hV_max 0)) (sub_pos.mpr hW) hvg_ge
  nlinarith [le_trans hfg_le hfg_ub, norm_nonneg dp]

/-! ### 5. Theorem 1: Free-Space Optimality, Attainment, and Uniqueness (`thrm:Theorem1`) -/

private lemma norm_mul_headingVec_groundHeading (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ • headingVec (groundHeading v) = v := by
  by_cases hv : v = 0
  · subst hv; simp
  · ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul, headingVec_zero]
      rw [cos_groundHeading hv]; field_simp [ne_of_gt (norm_pos_iff.mpr hv)]
    · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul, headingVec_one]
      rw [sin_groundHeading v]; field_simp [ne_of_gt (norm_pos_iff.mpr hv)]

private lemma norm_sq_sub_smul_wind (W dp : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ‖dp - t • W‖ ^ 2 =
      (‖dp‖ - t * inPlaneWind W (groundHeading dp)) ^ 2 +
        (t * crosswind W (groundHeading dp)) ^ 2 := by
  set ψ := groundHeading dp
  have hdp : dp = ‖dp‖ • headingVec ψ := (norm_mul_headingVec_groundHeading dp).symm
  have h0 : (dp - t • W) 0 = ‖dp‖ * Real.cos ψ - t * W 0 := by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hdp
    simpa [PiLp.sub_apply, PiLp.smul_apply, headingVec_zero] using congr_arg (· - t * W 0) this
  have h1 : (dp - t • W) 1 = ‖dp‖ * Real.sin ψ - t * W 1 := by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hdp
    simpa [PiLp.sub_apply, PiLp.smul_apply, headingVec_one] using congr_arg (· - t * W 1) this
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [h0, h1, inPlaneWind_def, crosswind_def]
  linear_combination (‖dp‖ ^ 2 - t ^ 2 * W 0 ^ 2 - t ^ 2 * W 1 ^ 2) * Real.cos_sq_add_sin_sq ψ

/-- Core mean-airspeed estimates shared by the lower bound and uniqueness proofs of Theorem 1. -/
private lemma trajectory_mean_speed_bounds {p : AircraftParams}
    {W P_A P_B : EuclideanSpace ℝ (Fin 2)} (hAB : P_B ≠ P_A)
    (γ : FreeSpaceTrajectory p W P_A P_B) :
    let dp := P_B - P_A
    let W_par := inPlaneWind W (groundHeading dp)
    let W_perp := crosswind W (groundHeading dp)
    let V_bar := γ.t_f⁻¹ * ∫ t in (0 : ℝ)..γ.t_f, γ.V t
    0 < γ.t_f ∧
      p.vStall 1 ≤ V_bar ∧ V_bar ≤ p.V_max ∧
      minFeasibleSpeed W_par W_perp ≤ V_bar ∧
      0 < groundSpeed W_par W_perp V_bar ∧
      IntervalIntegrable (fun t => γ.V t • headingVec (γ.ψ t)) volume 0 γ.t_f ∧
      dp - γ.t_f • W = ∫ t in (0 : ℝ)..γ.t_f, γ.V t • headingVec (γ.ψ t) ∧
      (‖dp‖ / γ.t_f - W_par) ^ 2 + W_perp ^ 2 ≤ V_bar ^ 2 ∧
      ‖dp‖ / groundSpeed W_par W_perp V_bar ≤ γ.t_f ∧
      γ.t_f * p.sinkRate V_bar 0 ≤ γ.cost := by
  have ht_pos : 0 < γ.t_f := lt_of_le_of_ne γ.ht_f fun ht0 =>
    hAB (by rw [← γ.hpos_end, ← ht0, γ.pos_zero])
  let dp := P_B - P_A
  have hdp_pos : 0 < ‖dp‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hAB)
  let W_par := inPlaneWind W (groundHeading dp)
  let W_perp := crosswind W (groundHeading dp)
  let V_bar := γ.t_f⁻¹ * ∫ t in (0 : ℝ)..γ.t_f, γ.V t
  have hV_lo : p.vStall 1 ≤ V_bar := by
    have hint : γ.t_f * p.vStall 1 ≤ ∫ t in (0 : ℝ)..γ.t_f, γ.V t := by
      simpa [intervalIntegral.integral_const, smul_eq_mul] using
        intervalIntegral.integral_mono_on γ.ht_f intervalIntegrable_const γ.hV_int
          (fun t ht => (γ.hV_mem t ht).1)
    calc p.vStall 1 = γ.t_f⁻¹ * (γ.t_f * p.vStall 1) := by field_simp [ne_of_gt ht_pos]
      _ ≤ γ.t_f⁻¹ * ∫ t in (0 : ℝ)..γ.t_f, γ.V t :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr γ.ht_f)
  have hV_hi : V_bar ≤ p.V_max := by
    have hint : ∫ t in (0 : ℝ)..γ.t_f, γ.V t ≤ γ.t_f * p.V_max := by
      simpa [intervalIntegral.integral_const, smul_eq_mul] using
        intervalIntegral.integral_mono_on γ.ht_f γ.hV_int intervalIntegrable_const
          (fun t ht => (γ.hV_mem t ht).2)
    calc V_bar ≤ γ.t_f⁻¹ * (γ.t_f * p.V_max) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr γ.ht_f)
      _ = p.V_max := by field_simp [ne_of_gt ht_pos]
  have hVbar_pos : 0 < V_bar := lt_of_lt_of_le p.vStall_one_pos hV_lo
  have hVint : ∫ t in (0 : ℝ)..γ.t_f, γ.V t = γ.t_f * V_bar := by
    dsimp [V_bar]; field_simp [ne_of_gt ht_pos]
  let d := p.kSR * (3 * V_bar ^ 4 - p.vZero ^ 4) / V_bar ^ 2
  have hjensen : γ.t_f * p.sinkRate V_bar 0 ≤ γ.cost := by
    have htan_int : IntervalIntegrable
        (fun t => p.sinkRate V_bar 0 + d * (γ.V t - V_bar)) volume 0 γ.t_f :=
      intervalIntegrable_const.add ((γ.hV_int.sub intervalIntegrable_const).const_mul d)
    have hmono := intervalIntegral.integral_mono_on γ.ht_f htan_int γ.hsink_int fun t ht =>
      p.sinkRate_ge_tangent hVbar_pos (lt_of_lt_of_le p.vStall_one_pos (γ.hV_mem t ht).1)
    rw [intervalIntegral.integral_add intervalIntegrable_const
        ((γ.hV_int.sub intervalIntegrable_const).const_mul d),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub γ.hV_int intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const] at hmono
    simp only [sub_zero, smul_eq_mul] at hmono
    rw [hVint, ← γ.cost_def] at hmono; linarith
  have hair_int : IntervalIntegrable (fun t => γ.V t • headingVec (γ.ψ t)) volume 0 γ.t_f := by
    simpa using γ.hvel_int.sub (intervalIntegrable_const (c := W))
  have hdisp : dp - γ.t_f • W = ∫ t in (0 : ℝ)..γ.t_f, γ.V t • headingVec (γ.ψ t) := by
    have hend := γ.hpos_eq γ.t_f ⟨γ.ht_f, le_rfl⟩
    rw [γ.hpos_end] at hend
    have hadd := intervalIntegral.integral_add hair_int (intervalIntegrable_const (c := W))
    simp only [intervalIntegral.integral_const, sub_zero] at hadd
    dsimp [dp]
    rw [sub_eq_of_eq_add' hend, hadd, add_sub_cancel_right]
  have hnorm_le : ‖dp - γ.t_f • W‖ ≤ γ.t_f * V_bar := by
    rw [hdisp]
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) γ.ht_f
      (f := fun t => γ.V t • headingVec (γ.ψ t))
    have h2 : ∫ t in (0 : ℝ)..γ.t_f, ‖γ.V t • headingVec (γ.ψ t)‖ =
        ∫ t in (0 : ℝ)..γ.t_f, γ.V t := by
      apply intervalIntegral.integral_congr
      intro t ht; rw [Set.uIcc_of_le γ.ht_f] at ht
      have hVt := le_of_lt (lt_of_lt_of_le p.vStall_one_pos (γ.hV_mem t ht).1)
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg hVt, norm_headingVec, mul_one]
    linarith
  have hsq_le : (‖dp‖ / γ.t_f - W_par) ^ 2 + W_perp ^ 2 ≤ V_bar ^ 2 := by
    have hsq0 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    rw [norm_sq_sub_smul_wind] at hsq0
    have hdiv := div_le_div_of_nonneg_right hsq0 (le_of_lt (sq_pos_of_pos ht_pos))
    have hlhs : ((‖dp‖ - γ.t_f * W_par) ^ 2 + (γ.t_f * W_perp) ^ 2) / γ.t_f ^ 2 =
        (‖dp‖ / γ.t_f - W_par) ^ 2 + W_perp ^ 2 := by field_simp [ne_of_gt ht_pos]
    have hrhs : (γ.t_f * V_bar) ^ 2 / γ.t_f ^ 2 = V_bar ^ 2 := by field_simp [ne_of_gt ht_pos]
    linarith
  have hVb_le : minFeasibleSpeed W_par W_perp ≤ V_bar := by
    rw [minFeasibleSpeed_def, ← Real.sqrt_sq (le_of_lt hVbar_pos)]
    apply Real.sqrt_le_sqrt
    have hmax_sq : max 0 (-W_par) ^ 2 ≤ (‖dp‖ / γ.t_f - W_par) ^ 2 := by
      have hr_pos := div_pos hdp_pos ht_pos
      rcases le_total 0 (-W_par) with hw | hw
      · rw [max_eq_right hw]; exact pow_le_pow_left₀ hw (by linarith) 2
      · rw [max_eq_left hw, zero_pow two_ne_zero]; exact sq_nonneg _
    linarith
  have hvg_ge : ‖dp‖ / γ.t_f ≤ groundSpeed W_par W_perp V_bar := by
    rw [groundSpeed_def]
    have hrt := Real.sqrt_le_sqrt
      (by linarith : (‖dp‖ / γ.t_f - W_par) ^ 2 ≤ V_bar ^ 2 - W_perp ^ 2)
    rw [Real.sqrt_sq_eq_abs] at hrt; linarith [le_abs_self (‖dp‖ / γ.t_f - W_par)]
  have hvg_pos : 0 < groundSpeed W_par W_perp V_bar :=
    lt_of_lt_of_le (div_pos hdp_pos ht_pos) hvg_ge
  have htf_ge : ‖dp‖ / groundSpeed W_par W_perp V_bar ≤ γ.t_f := by
    rw [div_le_iff₀ hvg_pos]
    have hmul := mul_le_mul_of_nonneg_right hvg_ge (le_of_lt ht_pos)
    rwa [div_mul_cancel₀ _ (ne_of_gt ht_pos), mul_comm] at hmul
  exact ⟨ht_pos, hV_lo, hV_hi, hVb_le, hvg_pos, hair_int, hdisp, hsq_le, htf_ge, hjensen⟩

/-- Lower bound of Theorem 1 (`thrm:Theorem1`): every free-space trajectory from `P_A` to `P_B`
loses at least `aloManifold W (P_B - P_A)` altitude. -/
theorem theorem1_freeSpace_lower_bound {p : AircraftParams} {W P_A P_B : EuclideanSpace ℝ (Fin 2)}
    (hW : ‖W‖ < p.V_max) (γ : FreeSpaceTrajectory p W P_A P_B) :
    p.aloManifold W (P_B - P_A) ≤ γ.cost := by
  by_cases hAB : P_B = P_A
  · subst hAB
    rw [sub_self, p.aloManifold_zero, γ.cost_def]
    exact intervalIntegral.integral_nonneg γ.ht_f fun t ht =>
      le_of_lt (p.sinkRate_pos (lt_of_lt_of_le p.vStall_one_pos (γ.hV_mem t ht).1) 0)
  · obtain ⟨_, hV_lo, hV_hi, hVb_le, hvg_pos, _, _, _, htf_ge, hjensen⟩ :=
      trajectory_mean_speed_bounds hAB γ
    set dp := P_B - P_A
    set W_par := inPlaneWind W (groundHeading dp); set W_perp := crosswind W (groundHeading dp)
    set V_bar := γ.t_f⁻¹ * ∫ t in (0 : ℝ)..γ.t_f, γ.V t
    have hfg_opt := (p.glideSlope_vOpt_le_of_groundSpeed_pos hV_lo hV_hi hVb_le hvg_pos
      (lt_of_le_of_lt (minFeasibleSpeed_le_norm W (groundHeading dp)) hW)).1
    rw [p.aloManifold_def]
    calc ‖dp‖ * p.glideSlope W_par W_perp (p.vOpt W_par W_perp)
        ≤ ‖dp‖ * p.glideSlope W_par W_perp V_bar :=
          mul_le_mul_of_nonneg_left hfg_opt (norm_nonneg dp)
      _ = (‖dp‖ / groundSpeed W_par W_perp V_bar) * p.sinkRate V_bar 0 := by
          rw [p.glideSlope_def]; ring
      _ ≤ γ.t_f * p.sinkRate V_bar 0 :=
          mul_le_mul_of_nonneg_right htf_ge
            (le_of_lt (p.sinkRate_pos (lt_of_lt_of_le p.vStall_one_pos hV_lo) 0))
      _ ≤ γ.cost := hjensen

/-- Constant-speed, fixed-heading ALO free-space gliding trajectory from `P_A` to `P_B`
achieving the ALO manifold altitude loss. -/
noncomputable def straightGlideTrajectory {p : AircraftParams}
    {W : EuclideanSpace ℝ (Fin 2)} (hW : ‖W‖ < p.V_max)
    (P_A P_B : EuclideanSpace ℝ (Fin 2)) : FreeSpaceTrajectory p W P_A P_B :=
  let dp := P_B - P_A
  let ψ_g := groundHeading dp
  let W_par := inPlaneWind W ψ_g
  let W_perp := crosswind W ψ_g
  let V_opt := p.vOpt W_par W_perp
  let V_g := groundSpeed W_par W_perp V_opt
  let t_f := ‖dp‖ / V_g
  let v_air := V_g • headingVec ψ_g - W
  let ψ_air := groundHeading v_air
  have hVb := lt_of_le_of_lt (minFeasibleSpeed_le_norm W ψ_g) hW
  have hV_gt := p.vOpt_gt_minFeasibleSpeed hVb
  have hvg_pos := groundSpeed_pos_of_gt_minFeasibleSpeed hV_gt
  have hV_pos : 0 < V_opt := lt_of_le_of_lt (minFeasibleSpeed_nonneg _ _) hV_gt
  have hv_air_norm : ‖v_air‖ = V_opt := by
    have hsq : ‖v_air‖ ^ 2 = V_opt ^ 2 := by
      have h0 : v_air 0 = V_g * Real.cos ψ_g - W 0 := by
        simp [v_air, PiLp.sub_apply, PiLp.smul_apply, headingVec_zero]
      have h1 : v_air 1 = V_g * Real.sin ψ_g - W 1 := by
        simp [v_air, PiLp.sub_apply, PiLp.smul_apply, headingVec_one]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]; rw [h0, h1]
      have hstep : (V_g * Real.cos ψ_g - W 0) ^ 2 + (V_g * Real.sin ψ_g - W 1) ^ 2 =
          (V_g - W_par) ^ 2 + W_perp ^ 2 := by
        dsimp [W_par, W_perp]; rw [inPlaneWind_def, crosswind_def]
        linear_combination (V_g ^ 2 - W 0 ^ 2 - W 1 ^ 2) * Real.cos_sq_add_sin_sq ψ_g
      rw [hstep, show V_g = Real.sqrt (V_opt ^ 2 - W_perp ^ 2) + W_par from groundSpeed_def _ _ _]
      ring_nf
      linarith [Real.sq_sqrt (le_of_lt (sq_sub_sq_pos_of_gt_minFeasibleSpeed hV_gt))]
    have hrt := congr_arg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (le_of_lt hV_pos)] at hrt
  have hvel_eq : V_opt • headingVec ψ_air + W = V_g • headingVec ψ_g := by
    have h1 : V_opt • headingVec ψ_air = v_air := by
      rw [← hv_air_norm]; exact norm_mul_headingVec_groundHeading v_air
    rw [h1]; simp [v_air]
  { t_f := t_f
    ht_f := div_nonneg (norm_nonneg dp) (le_of_lt hvg_pos)
    V := fun _ => V_opt
    ψ := fun _ => ψ_air
    pos := fun t => P_A + (t / t_f) • dp
    hV_mem := fun _ _ => p.vOpt_mem_Icc W_par W_perp
    hV_int := intervalIntegrable_const
    hvel_int := intervalIntegrable_const
    hsink_int := intervalIntegrable_const
    hpos_eq := fun t ht => by
      rw [intervalIntegral.integral_const, sub_zero, hvel_eq]
      by_cases hAB : P_B = P_A
      · have hdp0 : dp = 0 := sub_eq_zero.mpr hAB
        have htf0 : t_f = 0 := by simp [t_f, hdp0]
        have ht0 : t = 0 := le_antisymm (ht.2.trans_eq htf0) ht.1
        simp [ht0, hdp0]
      · have hdp_pos : 0 < ‖dp‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hAB)
        have hvec : V_g • headingVec ψ_g = t_f⁻¹ • dp := by
          have hscale : t_f⁻¹ * ‖dp‖ = V_g := by
            dsimp [t_f]; field_simp [ne_of_gt hvg_pos, ne_of_gt hdp_pos]
          rw [← norm_mul_headingVec_groundHeading dp, smul_smul, hscale]
        rw [hvec, smul_smul, div_eq_mul_inv]
    hpos_end := by
      by_cases hAB : P_B = P_A
      · simp [dp, hAB]
      · have htf_ne := ne_of_gt (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hAB)) hvg_pos)
        rw [div_self htf_ne, one_smul]; simp [dp] }

theorem straightGlideTrajectory_t_f {p : AircraftParams} {W : EuclideanSpace ℝ (Fin 2)}
    (hW : ‖W‖ < p.V_max) (P_A P_B : EuclideanSpace ℝ (Fin 2)) :
    (straightGlideTrajectory hW P_A P_B).t_f =
      ‖P_B - P_A‖ / groundSpeed (inPlaneWind W (groundHeading (P_B - P_A)))
        (crosswind W (groundHeading (P_B - P_A)))
        (p.vOpt (inPlaneWind W (groundHeading (P_B - P_A)))
          (crosswind W (groundHeading (P_B - P_A)))) := by rfl

theorem straightGlideTrajectory_V {p : AircraftParams} {W : EuclideanSpace ℝ (Fin 2)}
    (hW : ‖W‖ < p.V_max) (P_A P_B : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (straightGlideTrajectory hW P_A P_B).V t =
      p.vOpt (inPlaneWind W (groundHeading (P_B - P_A)))
        (crosswind W (groundHeading (P_B - P_A))) := by rfl

theorem straightGlideTrajectory_cost {p : AircraftParams} {W : EuclideanSpace ℝ (Fin 2)}
    (hW : ‖W‖ < p.V_max) (P_A P_B : EuclideanSpace ℝ (Fin 2)) :
    (straightGlideTrajectory hW P_A P_B).cost = p.aloManifold W (P_B - P_A) := by
  rw [FreeSpaceTrajectory.cost_def, p.aloManifold_def, p.glideSlope_def]
  simp only [straightGlideTrajectory_V, straightGlideTrajectory_t_f]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

theorem straightGlideTrajectory_t_f_pos {p : AircraftParams} {W P_A P_B : EuclideanSpace ℝ (Fin 2)}
    (hW : ‖W‖ < p.V_max) (hAB : P_B ≠ P_A) :
    0 < (straightGlideTrajectory hW P_A P_B).t_f := by
  rw [straightGlideTrajectory_t_f]
  have hVb := lt_of_le_of_lt (minFeasibleSpeed_le_norm W (groundHeading (P_B - P_A))) hW
  exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hAB))
    (groundSpeed_pos_of_gt_minFeasibleSpeed (p.vOpt_gt_minFeasibleSpeed hVb))

theorem straightGlideTrajectory_pos {p : AircraftParams} {W : EuclideanSpace ℝ (Fin 2)}
    (hW : ‖W‖ < p.V_max) (P_A P_B : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (straightGlideTrajectory hW P_A P_B).pos t =
      P_A + (t / (straightGlideTrajectory hW P_A P_B).t_f) • (P_B - P_A) := by rfl

theorem straightGlideTrajectory_pos_mem_segment {p : AircraftParams}
    {W : EuclideanSpace ℝ (Fin 2)} (hW : ‖W‖ < p.V_max)
    (P_A P_B : EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (straightGlideTrajectory hW P_A P_B).t_f) :
    (straightGlideTrajectory hW P_A P_B).pos t ∈ segment ℝ P_A P_B := by
  rw [straightGlideTrajectory_pos]
  by_cases hAB : P_B = P_A
  · rw [hAB]; simp only [sub_self, smul_zero, add_zero]; exact left_mem_segment ℝ P_A P_A
  · have htf := straightGlideTrajectory_t_f_pos hW hAB
    set s := t / (straightGlideTrajectory hW P_A P_B).t_f
    refine ⟨1 - s, s, by linarith [(div_le_one htf).mpr ht.2],
      div_nonneg ht.1 (le_of_lt htf), by ring, ?_⟩
    rw [sub_smul, one_smul, smul_sub]; abel

theorem straightGlideTrajectory_altLossAt {p : AircraftParams} {W : EuclideanSpace ℝ (Fin 2)}
    (hW : ‖W‖ < p.V_max) (P_A P_B : EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (straightGlideTrajectory hW P_A P_B).t_f) :
    (straightGlideTrajectory hW P_A P_B).altLossAt t =
      p.aloManifold W ((straightGlideTrajectory hW P_A P_B).pos t - P_A) := by
  rw [FreeSpaceTrajectory.altLossAt_def, straightGlideTrajectory_pos]
  simp only [add_sub_cancel_left]
  by_cases hAB : P_B = P_A
  · rw [hAB] at ht ⊢
    have htf0 : (straightGlideTrajectory hW P_A P_A).t_f = 0 := by
      rw [straightGlideTrajectory_t_f]; simp
    have ht0 : t = 0 := le_antisymm (ht.2.trans_eq htf0) ht.1
    simp [ht0]
  · have htf := straightGlideTrajectory_t_f_pos hW hAB
    rw [p.aloManifold_smul W (P_B - P_A) (div_nonneg ht.1 (le_of_lt htf)),
      ← straightGlideTrajectory_cost hW P_A P_B, FreeSpaceTrajectory.cost_def]
    simp only [straightGlideTrajectory_V]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const, sub_zero, sub_zero,
      smul_eq_mul, smul_eq_mul]
    field_simp [ne_of_gt htf]

/-- Attainment of Theorem 1 (`thrm:Theorem1`): there exists a constant-speed, fixed-heading
free-space trajectory along `segment ℝ P_A P_B` achieving the ALO manifold cost. -/
theorem theorem1_freeSpace_attained {p : AircraftParams} {W : EuclideanSpace ℝ (Fin 2)}
    (hW : ‖W‖ < p.V_max) (P_A P_B : EuclideanSpace ℝ (Fin 2)) :
    ∃ γ : FreeSpaceTrajectory p W P_A P_B,
      (∀ t, γ.V t = p.vOpt (inPlaneWind W (groundHeading (P_B - P_A)))
          (crosswind W (groundHeading (P_B - P_A)))) ∧
      (∃ ψ_c : ℝ, ∀ t, γ.ψ t = ψ_c) ∧
      (∀ t ∈ Set.Icc 0 γ.t_f, γ.pos t ∈ segment ℝ P_A P_B) ∧
      γ.cost = p.aloManifold W (P_B - P_A) :=
  ⟨straightGlideTrajectory hW P_A P_B, fun _ => rfl, ⟨_, fun _ => rfl⟩,
    fun _ ht => straightGlideTrajectory_pos_mem_segment hW P_A P_B ht,
    straightGlideTrajectory_cost hW P_A P_B⟩

/-- Uniqueness of Theorem 1 (`thrm:Theorem1`): every optimal free-space trajectory between distinct
points maintains constant optimal airspeed `vOpt` a.e., constant air-mass heading a.e., and moves
linearly along the straight line segment from `P_A` to `P_B`. -/
theorem theorem1_freeSpace_unique_optimal {p : AircraftParams}
    {W P_A P_B : EuclideanSpace ℝ (Fin 2)} (hW : ‖W‖ < p.V_max) (hAB : P_B ≠ P_A)
    (γ : FreeSpaceTrajectory p W P_A P_B) (hopt : γ.cost = p.aloManifold W (P_B - P_A)) :
    (γ.V =ᵐ[volume.restrict (Set.Ioc 0 γ.t_f)] fun _ =>
        p.vOpt (inPlaneWind W (groundHeading (P_B - P_A)))
          (crosswind W (groundHeading (P_B - P_A)))) ∧
      (∃ ψ_c : ℝ, (fun t => headingVec (γ.ψ t)) =ᵐ[volume.restrict (Set.Ioc 0 γ.t_f)]
        fun _ => headingVec ψ_c) ∧
      (∀ t ∈ Set.Icc 0 γ.t_f, γ.pos t = P_A + (t / γ.t_f) • (P_B - P_A)) := by
  obtain ⟨ht_pos, hV_lo, hV_hi, hVb_le, hvg_pos, hair_int, hdisp, hsq_le, htf_ge, hjensen⟩ :=
    trajectory_mean_speed_bounds hAB γ
  set dp := P_B - P_A
  have hdp_pos : 0 < ‖dp‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hAB)
  set ψ := groundHeading dp; set W_par := inPlaneWind W ψ; set W_perp := crosswind W ψ
  set V_bar := γ.t_f⁻¹ * ∫ t in (0 : ℝ)..γ.t_f, γ.V t
  set V_opt := p.vOpt W_par W_perp
  have hVbar_pos : 0 < V_bar := lt_of_lt_of_le p.vStall_one_pos hV_lo
  have hVint : ∫ t in (0 : ℝ)..γ.t_f, γ.V t = γ.t_f * V_bar := by
    dsimp [V_bar]; field_simp [ne_of_gt ht_pos]
  have hfg_opt := p.glideSlope_vOpt_le_of_groundSpeed_pos hV_lo hV_hi hVb_le hvg_pos
    (lt_of_le_of_lt (minFeasibleSpeed_le_norm W ψ) hW)
  have hstep1 := mul_le_mul_of_nonneg_left hfg_opt.1 (norm_nonneg dp)
  have hstep2_eq : ‖dp‖ * p.glideSlope W_par W_perp V_bar =
      (‖dp‖ / groundSpeed W_par W_perp V_bar) * p.sinkRate V_bar 0 := by
    rw [p.glideSlope_def]; ring
  have hstep2 : ‖dp‖ * p.glideSlope W_par W_perp V_bar ≤ γ.t_f * p.sinkRate V_bar 0 := by
    rw [hstep2_eq]; exact mul_le_mul_of_nonneg_right htf_ge (le_of_lt (p.sinkRate_pos hVbar_pos 0))
  rw [p.aloManifold_def] at hopt
  have hVbar_eq : V_bar = V_opt := by
    by_contra hne; linarith [mul_lt_mul_of_pos_left (hfg_opt.2 hne) hdp_pos]
  set d := p.kSR * (3 * V_bar ^ 4 - p.vZero ^ 4) / V_bar ^ 2
  set tanGap : ℝ → ℝ := fun t =>
    p.sinkRate (γ.V t) 0 - (p.sinkRate V_bar 0 + d * (γ.V t - V_bar))
  have hV_ae : γ.V =ᵐ[volume.restrict (Set.Ioc 0 γ.t_f)] fun _ => V_opt := by
    have htan_int : IntervalIntegrable
        (fun t => p.sinkRate V_bar 0 + d * (γ.V t - V_bar)) volume 0 γ.t_f :=
      intervalIntegrable_const.add ((γ.hV_int.sub intervalIntegrable_const).const_mul d)
    have hgap0 : ∫ t in Set.Ioc 0 γ.t_f, tanGap t = 0 := by
      rw [← intervalIntegral.integral_of_le γ.ht_f, intervalIntegral.integral_sub γ.hsink_int
        htan_int, ← γ.cost_def, intervalIntegral.integral_add intervalIntegrable_const
        ((γ.hV_int.sub intervalIntegrable_const).const_mul d),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub γ.hV_int intervalIntegrable_const,
        intervalIntegral.integral_const, intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]; rw [hVint]; linarith
    have hgap_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 γ.t_f)] tanGap := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact sub_nonneg.mpr (p.sinkRate_ge_tangent hVbar_pos
        (lt_of_lt_of_le p.vStall_one_pos (γ.hV_mem t ⟨le_of_lt ht.1, ht.2⟩).1))
    have hgap_ae := (integral_eq_zero_iff_of_nonneg_ae hgap_nn
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le γ.ht_f).mp (γ.hsink_int.sub htan_int))).mp
        hgap0
    filter_upwards [hgap_ae, ae_restrict_mem measurableSet_Ioc] with t ht0 ht_mem
    have hVt_pos := lt_of_lt_of_le p.vStall_one_pos (γ.hV_mem t ⟨le_of_lt ht_mem.1, ht_mem.2⟩).1
    by_contra hne
    rw [← hVbar_eq] at hne
    have hval : tanGap t = 0 := ht0
    dsimp [tanGap] at hval; linarith [p.sinkRate_gt_tangent hVbar_pos hVt_pos hne]
  have htf_eq : ‖dp‖ / groundSpeed W_par W_perp V_bar = γ.t_f :=
    mul_right_cancel₀ (ne_of_gt (p.sinkRate_pos hVbar_pos 0)) (by linarith)
  have hvg_eq : ‖dp‖ / γ.t_f = groundSpeed W_par W_perp V_bar := by
    rw [← htf_eq]; field_simp [ne_of_gt hdp_pos, ne_of_gt hvg_pos]
  set w_vec := dp - γ.t_f • W
  have hw_norm : ‖w_vec‖ = γ.t_f * V_bar := by
    have hsq : ‖w_vec‖ ^ 2 = (γ.t_f * V_bar) ^ 2 := by
      rw [norm_sq_sub_smul_wind]
      have hsub : 0 ≤ V_bar ^ 2 - W_perp ^ 2 := by
        nlinarith [hsq_le, sq_nonneg (‖dp‖ / γ.t_f - W_par)]
      have hdiff : ‖dp‖ - γ.t_f * W_par = γ.t_f * Real.sqrt (V_bar ^ 2 - W_perp ^ 2) := by
        have h1 : ‖dp‖ / γ.t_f - W_par = Real.sqrt (V_bar ^ 2 - W_perp ^ 2) := by
          rw [hvg_eq, groundSpeed_def]; ring
        calc ‖dp‖ - γ.t_f * W_par = γ.t_f * (‖dp‖ / γ.t_f - W_par) := by
              field_simp [ne_of_gt ht_pos]
          _ = γ.t_f * Real.sqrt (V_bar ^ 2 - W_perp ^ 2) := by rw [h1]
      rw [hdiff, mul_pow, Real.sq_sqrt hsub]; ring
    have hrt := congr_arg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg γ.ht_f (le_of_lt hVbar_pos))] at hrt
  set ψ_c := groundHeading w_vec
  set e := headingVec ψ_c
  have he_eq : ‖w_vec‖ • e = w_vec := norm_mul_headingVec_groundHeading w_vec
  have hhead_ae : (fun t => headingVec (γ.ψ t)) =ᵐ[volume.restrict (Set.Ioc 0 γ.t_f)]
      fun _ => e := by
    set L := innerSL ℝ e
    have hL_int : IntervalIntegrable (fun t => L (γ.V t • headingVec (γ.ψ t))) volume 0 γ.t_f :=
      ⟨L.integrable_comp hair_int.1, L.integrable_comp hair_int.2⟩
    have hL_comm := (L.intervalIntegral_comp_comm hair_int).symm
    have hL_val : L w_vec = γ.t_f * V_bar := by
      change ⟪e, w_vec⟫ = γ.t_f * V_bar
      rw [← he_eq, inner_smul_right, real_inner_self_eq_norm_sq, norm_headingVec]
      simp [hw_norm]
    have hdiff_zero : ∫ t in Set.Ioc 0 γ.t_f, (γ.V t - L (γ.V t • headingVec (γ.ψ t))) = 0 := by
      rw [← intervalIntegral.integral_of_le γ.ht_f, intervalIntegral.integral_sub γ.hV_int hL_int,
        ← hL_comm, ← hdisp, hL_val, hVint, sub_self]
    have hdiff_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 γ.t_f)]
        fun t => γ.V t - L (γ.V t • headingVec (γ.ψ t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hVt := le_of_lt (lt_of_lt_of_le p.vStall_one_pos (γ.hV_mem t ⟨le_of_lt ht.1, ht.2⟩).1)
      have hcs : L (γ.V t • headingVec (γ.ψ t)) ≤ γ.V t := by
        change ⟪e, γ.V t • headingVec (γ.ψ t)⟫ ≤ γ.V t
        calc ⟪e, γ.V t • headingVec (γ.ψ t)⟫
            ≤ ‖e‖ * ‖γ.V t • headingVec (γ.ψ t)‖ := real_inner_le_norm _ _
          _ = γ.V t := by rw [norm_headingVec, one_mul, norm_smul, Real.norm_of_nonneg hVt,
              norm_headingVec, mul_one]
      exact sub_nonneg.mpr hcs
    have hdiff_ae := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le γ.ht_f).mp (γ.hV_int.sub hL_int))).mp
        hdiff_zero
    filter_upwards [hdiff_ae, ae_restrict_mem measurableSet_Ioc] with t ht0 ht_mem
    have hVt_pos := lt_of_lt_of_le p.vStall_one_pos (γ.hV_mem t ⟨le_of_lt ht_mem.1, ht_mem.2⟩).1
    have hinner1 : ⟪e, headingVec (γ.ψ t)⟫ = 1 := by
      have h1 : γ.V t - ⟪e, γ.V t • headingVec (γ.ψ t)⟫ = 0 := ht0
      rw [inner_smul_right] at h1
      have h3 := (mul_eq_zero.mp (by linarith : γ.V t * (1 - ⟪e, headingVec (γ.ψ t)⟫) = 0))
        |>.resolve_left (ne_of_gt hVt_pos)
      linarith
    have hnorm0 : ‖headingVec (γ.ψ t) - e‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_headingVec, norm_headingVec, real_inner_comm, hinner1]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
  have hpos_lin : ∀ t ∈ Set.Icc 0 γ.t_f, γ.pos t = P_A + (t / γ.t_f) • dp := by
    have hvel_ae : (fun s => γ.V s • headingVec (γ.ψ s) + W) =ᵐ[volume.restrict (Set.Ioc 0 γ.t_f)]
        fun _ => γ.t_f⁻¹ • dp := by
      filter_upwards [hV_ae, hhead_ae] with s hVs hhs
      rw [hVs, hhs, ← hVbar_eq]
      have h1 : V_bar • e = γ.t_f⁻¹ • w_vec := by
        rw [← he_eq, hw_norm, smul_smul, inv_mul_cancel_left₀ (ne_of_gt ht_pos)]
      rw [h1]; dsimp [w_vec]
      rw [smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt ht_pos), one_smul]; abel
    intro t ht
    rw [γ.hpos_eq t ht, intervalIntegral.integral_of_le ht.1]
    have hsub_ae := ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right ht.2) hvel_ae
    rw [integral_congr_ae hsub_ae, ← intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_const, sub_zero, smul_smul, div_eq_mul_inv]
  exact ⟨hV_ae, ⟨ψ_c, hhead_ae⟩, hpos_lin⟩

/-! ### 6. Triangle Inequality, Strict Subadditivity, and Continuity of `aloManifold` -/

private lemma intervalIntegrable_ite_const {E : Type*} [NormedAddCommGroup E]
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (c₁ c₂ : E) :
    IntervalIntegrable (fun t => if t ≤ t₁ then c₁ else c₂) volume 0 (t₁ + t₂) := by
  have h1 : IntervalIntegrable (fun t => if t ≤ t₁ then c₁ else c₂) volume 0 t₁ := by
    refine (intervalIntegrable_const (c := c₁)).congr fun t ht => ?_
    rw [Set.uIoc_of_le ht₁] at ht; exact (ite_eq_left_iff.mpr fun h => (h ht.2).elim).symm
  have h2 : IntervalIntegrable (fun t => if t ≤ t₁ then c₁ else c₂) volume t₁ (t₁ + t₂) := by
    refine (intervalIntegrable_const (c := c₂)).congr fun t ht => ?_
    rw [Set.uIoc_of_le (le_add_of_nonneg_right ht₂)] at ht
    exact (ite_eq_right_iff.mpr fun h => (not_le.mpr ht.1 h).elim).symm
  exact h1.trans h2

private lemma integral_ite_const_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {t₁ t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ t₁) (c₁ c₂ : E) :
    ∫ s in (0 : ℝ)..t, (if s ≤ t₁ then c₁ else c₂) = t • c₁ := by
  have hc : ∫ s in (0 : ℝ)..t, (if s ≤ t₁ then c₁ else c₂) = ∫ _ in (0 : ℝ)..t, c₁ := by
    apply intervalIntegral.integral_congr
    intro s hs; rw [Set.uIcc_of_le ht0] at hs
    exact ite_eq_left_iff.mpr fun h => (h (le_trans hs.2 ht)).elim
  rw [hc, intervalIntegral.integral_const, sub_zero]

private lemma integral_ite_const_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {t₁ t₂ t : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hlt : t₁ < t)
    (hle : t ≤ t₁ + t₂) (c₁ c₂ : E) :
    ∫ s in (0 : ℝ)..t, (if s ≤ t₁ then c₁ else c₂) = t₁ • c₁ + (t - t₁) • c₂ := by
  have htot := add_nonneg ht₁ ht₂
  have hint := intervalIntegrable_ite_const ht₁ ht₂ c₁ c₂
  have h1 : IntervalIntegrable _ volume 0 t₁ := hint.mono_set (by
    rw [Set.uIcc_of_le ht₁, Set.uIcc_of_le htot]
    exact Set.Icc_subset_Icc_right (le_add_of_nonneg_right ht₂))
  have h2 : IntervalIntegrable _ volume t₁ t := hint.mono_set (by
    rw [Set.uIcc_of_le (le_of_lt hlt), Set.uIcc_of_le htot]
    exact Set.Icc_subset_Icc ht₁ hle)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    integral_ite_const_le ht₁ le_rfl c₁ c₂]
  have hc2 : ∫ s in t₁..t, (if s ≤ t₁ then c₁ else c₂) = ∫ _ in t₁..t, c₂ := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with s hs; rw [Set.uIoc_of_le (le_of_lt hlt)] at hs
    exact ite_eq_right_iff.mpr fun h => (not_le.mpr hs.1 h).elim
  rw [hc2, intervalIntegral.integral_const]

/-- Piecewise concatenation of two straight ALO free-space trajectories (`0 → dp₁ → dp₁ + dp₂`). -/
private noncomputable def concatStraightTrajectories {p : AircraftParams}
    {W : EuclideanSpace ℝ (Fin 2)} (hW : ‖W‖ < p.V_max)
    (dp₁ dp₂ : EuclideanSpace ℝ (Fin 2)) :
    FreeSpaceTrajectory p W 0 (dp₁ + dp₂) :=
  let γ₁ := straightGlideTrajectory hW 0 dp₁
  let γ₂ := straightGlideTrajectory hW dp₁ (dp₁ + dp₂)
  have ht₁ := γ₁.ht_f
  have ht₂ := γ₂.ht_f
  { t_f := γ₁.t_f + γ₂.t_f
    ht_f := add_nonneg ht₁ ht₂
    V := fun t => if t ≤ γ₁.t_f then γ₁.V 0 else γ₂.V 0
    ψ := fun t => if t ≤ γ₁.t_f then γ₁.ψ 0 else γ₂.ψ 0
    pos := fun t => if t ≤ γ₁.t_f then γ₁.pos t else γ₂.pos (t - γ₁.t_f)
    hV_mem := fun t _ => by
      split_ifs
      · exact γ₁.hV_mem 0 ⟨le_rfl, ht₁⟩
      · exact γ₂.hV_mem 0 ⟨le_rfl, ht₂⟩
    hV_int := intervalIntegrable_ite_const ht₁ ht₂ (γ₁.V 0) (γ₂.V 0)
    hvel_int := by
      have hfn : (fun t => (if t ≤ γ₁.t_f then γ₁.V 0 else γ₂.V 0) •
            headingVec (if t ≤ γ₁.t_f then γ₁.ψ 0 else γ₂.ψ 0) + W) =
          fun t => if t ≤ γ₁.t_f then γ₁.V 0 • headingVec (γ₁.ψ 0) + W
            else γ₂.V 0 • headingVec (γ₂.ψ 0) + W := by ext t; split_ifs <;> rfl
      rw [hfn]; exact intervalIntegrable_ite_const ht₁ ht₂ _ _
    hsink_int := by
      have hfn : (fun t => p.sinkRate (if t ≤ γ₁.t_f then γ₁.V 0 else γ₂.V 0) 0) =
          fun t => if t ≤ γ₁.t_f then p.sinkRate (γ₁.V 0) 0 else p.sinkRate (γ₂.V 0) 0 := by
        ext t; split_ifs <;> rfl
      rw [hfn]; exact intervalIntegrable_ite_const ht₁ ht₂ _ _
    hpos_eq := fun t ht => by
      have hfn : (fun s => (if s ≤ γ₁.t_f then γ₁.V 0 else γ₂.V 0) •
            headingVec (if s ≤ γ₁.t_f then γ₁.ψ 0 else γ₂.ψ 0) + W) =
          fun s => if s ≤ γ₁.t_f then γ₁.V 0 • headingVec (γ₁.ψ 0) + W
            else γ₂.V 0 • headingVec (γ₂.ψ 0) + W := by ext s; split_ifs <;> rfl
      rw [hfn, zero_add]
      split_ifs with hle
      · rw [integral_ite_const_le ht.1 hle]
        have he := γ₁.hpos_eq t ⟨ht.1, hle⟩
        rw [zero_add, show (fun u => γ₁.V u • headingVec (γ₁.ψ u) + W) =
            fun _ => γ₁.V 0 • headingVec (γ₁.ψ 0) + W from rfl,
          intervalIntegral.integral_const, sub_zero] at he
        exact he
      · push Not at hle
        rw [integral_ite_const_gt ht₁ ht₂ hle ht.2]
        have he1 := γ₁.hpos_eq γ₁.t_f ⟨ht₁, le_rfl⟩
        rw [γ₁.hpos_end, zero_add, show (fun u => γ₁.V u • headingVec (γ₁.ψ u) + W) =
            fun _ => γ₁.V 0 • headingVec (γ₁.ψ 0) + W from rfl,
          intervalIntegral.integral_const, sub_zero] at he1
        have he2 := γ₂.hpos_eq (t - γ₁.t_f) ⟨by linarith, by linarith [ht.2]⟩
        rw [show (fun u => γ₂.V u • headingVec (γ₂.ψ u) + W) =
            fun _ => γ₂.V 0 • headingVec (γ₂.ψ 0) + W from rfl,
          intervalIntegral.integral_const, sub_zero] at he2
        rw [← he1, he2]
    hpos_end := by
      split_ifs with hle
      · have ht2_0 : γ₂.t_f = 0 := le_antisymm (by linarith) ht₂
        have hdp2 : dp₂ = 0 := by
          by_contra hne
          linarith [straightGlideTrajectory_t_f_pos hW (show dp₁ + dp₂ ≠ dp₁ by simp [hne])]
        simp [ht2_0, hdp2, γ₁.hpos_end]
      · rw [add_sub_cancel_left]; exact γ₂.hpos_end }

private lemma concatStraightTrajectories_t_f {p : AircraftParams}
    {W : EuclideanSpace ℝ (Fin 2)} (hW : ‖W‖ < p.V_max)
    (dp₁ dp₂ : EuclideanSpace ℝ (Fin 2)) :
    (concatStraightTrajectories hW dp₁ dp₂).t_f =
      (straightGlideTrajectory hW 0 dp₁).t_f +
        (straightGlideTrajectory hW dp₁ (dp₁ + dp₂)).t_f := by rfl

private lemma concatStraightTrajectories_V {p : AircraftParams}
    {W : EuclideanSpace ℝ (Fin 2)} (hW : ‖W‖ < p.V_max)
    (dp₁ dp₂ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (concatStraightTrajectories hW dp₁ dp₂).V t =
      if t ≤ (straightGlideTrajectory hW 0 dp₁).t_f then
        (straightGlideTrajectory hW 0 dp₁).V 0
      else (straightGlideTrajectory hW dp₁ (dp₁ + dp₂)).V 0 := by rfl

private lemma concatStraightTrajectories_pos {p : AircraftParams}
    {W : EuclideanSpace ℝ (Fin 2)} (hW : ‖W‖ < p.V_max)
    (dp₁ dp₂ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (concatStraightTrajectories hW dp₁ dp₂).pos t =
      if t ≤ (straightGlideTrajectory hW 0 dp₁).t_f then
        (straightGlideTrajectory hW 0 dp₁).pos t
      else (straightGlideTrajectory hW dp₁ (dp₁ + dp₂)).pos
        (t - (straightGlideTrajectory hW 0 dp₁).t_f) := by rfl

private lemma concatStraightTrajectories_cost {p : AircraftParams}
    {W : EuclideanSpace ℝ (Fin 2)} (hW : ‖W‖ < p.V_max)
    (dp₁ dp₂ : EuclideanSpace ℝ (Fin 2)) :
    (concatStraightTrajectories hW dp₁ dp₂).cost =
      p.aloManifold W dp₁ + p.aloManifold W dp₂ := by
  set γ₁ := straightGlideTrajectory hW 0 dp₁
  set γ₂ := straightGlideTrajectory hW dp₁ (dp₁ + dp₂)
  rw [FreeSpaceTrajectory.cost_def, concatStraightTrajectories_t_f]
  have hfn : (fun t => p.sinkRate ((concatStraightTrajectories hW dp₁ dp₂).V t) 0) =
      fun t => if t ≤ γ₁.t_f then p.sinkRate (γ₁.V 0) 0 else p.sinkRate (γ₂.V 0) 0 := by
    ext t; rw [concatStraightTrajectories_V]; split_ifs <;> rfl
  rw [hfn]
  have htot_eq : ∫ t in (0 : ℝ)..(γ₁.t_f + γ₂.t_f),
      (if t ≤ γ₁.t_f then p.sinkRate (γ₁.V 0) 0 else p.sinkRate (γ₂.V 0) 0) =
      γ₁.t_f * p.sinkRate (γ₁.V 0) 0 + γ₂.t_f * p.sinkRate (γ₂.V 0) 0 := by
    rcases eq_or_lt_of_le γ₂.ht_f with ht20 | ht2pos
    · rw [← ht20, add_zero, integral_ite_const_le γ₁.ht_f le_rfl]; simp
    · rw [integral_ite_const_gt γ₁.ht_f γ₂.ht_f (by linarith) le_rfl]
      simp [smul_eq_mul]
  rw [htot_eq]
  have hc1 : γ₁.t_f * p.sinkRate (γ₁.V 0) 0 = p.aloManifold W dp₁ := by
    have h := straightGlideTrajectory_cost hW 0 dp₁
    rw [FreeSpaceTrajectory.cost_def, sub_zero] at h
    rw [show (fun t => p.sinkRate (γ₁.V t) 0) = fun _ => p.sinkRate (γ₁.V 0) 0 from rfl,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    exact h
  have hc2 : γ₂.t_f * p.sinkRate (γ₂.V 0) 0 = p.aloManifold W dp₂ := by
    have h := straightGlideTrajectory_cost hW dp₁ (dp₁ + dp₂)
    rw [FreeSpaceTrajectory.cost_def, add_sub_cancel_left] at h
    rw [show (fun t => p.sinkRate (γ₂.V t) 0) = fun _ => p.sinkRate (γ₂.V 0) 0 from rfl,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    exact h
  rw [hc1, hc2]

/-- Triangle inequality (subadditivity) of the ALO manifold when `‖W‖ < V_{max}`. -/
theorem AircraftParams.aloManifold_add_le (p : AircraftParams) {W : EuclideanSpace ℝ (Fin 2)}
    (hW : ‖W‖ < p.V_max) (dp₁ dp₂ : EuclideanSpace ℝ (Fin 2)) :
    p.aloManifold W (dp₁ + dp₂) ≤ p.aloManifold W dp₁ + p.aloManifold W dp₂ := by
  have h := theorem1_freeSpace_lower_bound hW (concatStraightTrajectories hW dp₁ dp₂)
  rwa [sub_zero, concatStraightTrajectories_cost] at h

/-- Strict triangle inequality of the ALO manifold for non-positively-collinear displacements. -/
theorem AircraftParams.aloManifold_add_lt_of_not_posCollinear (p : AircraftParams)
    {W dp₁ dp₂ : EuclideanSpace ℝ (Fin 2)} (hW : ‖W‖ < p.V_max)
    (h1 : dp₁ ≠ 0) (h2 : dp₂ ≠ 0) (hnc : ∀ c : ℝ, 0 < c → dp₂ ≠ c • dp₁) :
    p.aloManifold W (dp₁ + dp₂) < p.aloManifold W dp₁ + p.aloManifold W dp₂ := by
  apply lt_of_le_of_ne (p.aloManifold_add_le hW dp₁ dp₂)
  intro hEq
  by_cases hsum : dp₁ + dp₂ = 0
  · rw [hsum, p.aloManifold_zero] at hEq
    linarith [p.aloManifold_pos hW h1, p.aloManifold_pos hW h2]
  · set γ := concatStraightTrajectories hW dp₁ dp₂
    have hopt : γ.cost = p.aloManifold W ((dp₁ + dp₂) - 0) := by
      rw [sub_zero, concatStraightTrajectories_cost, hEq]
    have huniq := (theorem1_freeSpace_unique_optimal hW hsum γ hopt).2.2
    set t₁ := (straightGlideTrajectory hW 0 dp₁).t_f
    set t₂ := (straightGlideTrajectory hW dp₁ (dp₁ + dp₂)).t_f
    have ht₁ := straightGlideTrajectory_t_f_pos hW h1
    have ht₂ := straightGlideTrajectory_t_f_pos hW (show dp₁ + dp₂ ≠ dp₁ by simp [h2])
    have htf : γ.t_f = t₁ + t₂ := concatStraightTrajectories_t_f hW dp₁ dp₂
    have hpos1 := huniq t₁ ⟨le_of_lt ht₁, by rw [htf]; linarith⟩
    have hlhs : γ.pos t₁ = dp₁ := by
      rw [concatStraightTrajectories_pos]
      split_ifs with h
      · exact (straightGlideTrajectory hW 0 dp₁).hpos_end
      · exact (h le_rfl).elim
    rw [hlhs, htf, zero_add, sub_zero] at hpos1
    have htot : 0 < t₁ + t₂ := add_pos ht₁ ht₂
    have hsmul : (t₁ + t₂) • dp₁ = t₁ • (dp₁ + dp₂) := by
      have h := congr_arg (fun v => (t₁ + t₂) • v) hpos1
      rwa [smul_smul, mul_div_cancel₀ _ (ne_of_gt htot)] at h
    have hdp2 : t₂ • dp₁ = t₁ • dp₂ := by
      rw [add_smul, smul_add] at hsmul; exact add_left_cancel hsmul
    have hcol : dp₂ = (t₂ / t₁) • dp₁ := by
      calc dp₂ = t₁⁻¹ • (t₁ • dp₂) := by rw [smul_smul, inv_mul_cancel₀ (ne_of_gt ht₁), one_smul]
        _ = t₁⁻¹ • (t₂ • dp₁) := by rw [← hdp2]
        _ = (t₂ / t₁) • dp₁ := by rw [smul_smul, div_eq_inv_mul]
    exact hnc (t₂ / t₁) (div_pos ht₂ ht₁) hcol

/-- Continuity (via global Lipschitz bound) of the ALO manifold when `‖W‖ < V_{max}`. -/
theorem AircraftParams.continuous_aloManifold (p : AircraftParams)
    {W : EuclideanSpace ℝ (Fin 2)} (hW : ‖W‖ < p.V_max) :
    Continuous (p.aloManifold W) := by
  obtain ⟨C, hCpos, hC⟩ := p.aloManifold_le_mul_norm hW
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / C, div_pos hε hCpos, ?_⟩
  intro y hy
  rw [dist_eq_norm] at hy
  rw [Real.dist_eq]
  have h1 : p.aloManifold W y - p.aloManifold W x ≤ C * ‖y - x‖ := by
    have hadd := p.aloManifold_add_le hW x (y - x)
    rw [add_sub_cancel] at hadd; linarith [hC (y - x)]
  have h2 : p.aloManifold W x - p.aloManifold W y ≤ C * ‖y - x‖ := by
    have hadd := p.aloManifold_add_le hW y (x - y)
    rw [add_sub_cancel] at hadd
    have hCxy := hC (x - y)
    rw [norm_sub_rev] at hCxy
    linarith
  have habs : |p.aloManifold W y - p.aloManifold W x| ≤ C * ‖y - x‖ :=
    abs_le.mpr ⟨by linarith, h1⟩
  have hmul : C * ‖y - x‖ < ε := by
    calc C * ‖y - x‖ < C * (ε / C) := mul_lt_mul_of_pos_left hy hCpos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hCpos)
  exact lt_of_le_of_lt habs hmul

end Papers.arxiv_2304_06499
