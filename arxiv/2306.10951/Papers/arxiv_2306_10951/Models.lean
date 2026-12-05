module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrica Raheli, Yannick Werner, Jalal
   Kazempour, "A Conic Model for Electrolyzer Scheduling", arXiv:2306.10951,
   https://arxiv.org/abs/2306.10951. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2306_10951.Tightness

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hydrogen Production Curve Models, Conic Reformulation, and Relaxation Equivalence

Structural properties of the quadratic and piecewise-linear hydrogen production curve models,
their rotated and standard Lorentz second-order cone reformulations, fixed-mode convexity, and the
equivalence between `HYP-MIL` and `HYP-L` when segment inequalities bind (`arXiv:2306.10951v2`).
All results in this module are proved under standard Lean axioms.

## Main declarations

- **All-off baseline**: `offDispatch`, `offModes`, `nonempty_hypSocFeasibleSet`,
  `nonempty_hypLFeasibleSet`, `nonempty_hypMilFeasibleSet`.
- **Quadratic curve & efficiency**: `QuadraticCurve.strictConcaveOn_eval`,
  `QuadraticCurve.convex_hypograph`, `QuadraticCurve.efficiency`,
  `QuadraticCurve.peakEfficiencyPower`, `QuadraticCurve.efficiency_eq_peakEfficiency_iff`.
- **Conic reformulation & convexity**: `socVector`, `mem_rotatedSecondOrderCone_socVector_iff`,
  `mem_secondOrderCone_socVector_iff`, `isHypSocFeasible_and_isSocExact_iff`,
  `convex_hypLFixedModeFeasibleSet`, `convex_hypSocFixedModeFeasibleSet`.
- **`HYP-MIL` & `HYP-L` equivalence**: `IsHypMilFeasible.existsUnique_segActive_eq_one`,
  `IsHypMilFeasible.unique_segment_eq`, `isLinearExactOn_of_demand_lt`,
  `isLinearExactOn_of_pos_price_of_minPower_lt`, `PiecewiseCurve.HasOrderedDomains`,
  `PiecewiseCurve.IsUpperEnvelope`, `PiecewiseCurve.CoversLoadRange`,
  `isHypMilOptimal_of_isHypLOptimal_of_isLinearExact`, `twoSegmentPlant`, `twoSegmentCurve`.

## Source correspondence

Corresponds to `03_Model.tex`, `03A_Tightness.tex`, `04_Results.tex`, `05_Conclusion.tex`, and
`Appendix_proofs.tex` (`arXiv:2306.10951v2`):
- All-off baseline (Section 4, `03A_Tightness.tex:6`): `offDispatch`, `offModes`,
  `nonempty_hyp*FeasibleSet`.
- Concavity and `P^{\eta,\mathrm{max}}` (Section 3, `03_Model.tex`):
  `QuadraticCurve.strictConcaveOn_eval`, `QuadraticCurve.efficiency_eq_peakEfficiency_iff`.
- Conic reformulation of Equations `(8a)–(8c)` and fixed-mode convexity (Section 3.3–3.4,
  `03_Model.tex`; Section 6, `05_Conclusion.tex`; Appendix A, `Appendix_proofs.tex:3`):
  `socVector`, `mem_rotatedSecondOrderCone_socVector_iff`, `mem_secondOrderCone_socVector_iff`,
  `isHypSocFeasible_and_isSocExact_iff`, `convex_hyp*FixedModeFeasibleSet`,
  `concaveOn_profit_fixedMode`.
- `HYP-MIL` (Equations `(5a)–(5e)`), `|\mathcal{S}| = 1` reduction, `HYP-L` (Equations `(6a)–(6c)`)
  exactness, and `HYP-MIL ↔ HYP-L` equivalence (Section 3.1–3.2, `03_Model.tex`; Section 4,
  `03A_Tightness.tex:3–4`; Section 5.1–5.2, `04_Results.tex`):
  `IsHypMilFeasible.unique_segment_eq`, `isLinearExactOn_of_demand_lt`,
  `isLinearExactOn_of_pos_price_of_minPower_lt`,
  `isHypMilOptimal_of_isHypLOptimal_of_isLinearExact`.
-/

public section

namespace Papers.arxiv_2306_10951
variable {T : ℕ} {N S : Type*}

/-! ### Trivial all-off feasible baseline -/

/-- Baseline dispatch exporting all available wind power with zero electrolyzer load and output. -/
def offDispatch (plant : HybridPlant T N) : PlantDispatch T := ⟨plant.wind, 0, 0⟩
lemma offDispatch_def (p : HybridPlant T N) : offDispatch p = ⟨p.wind, 0, 0⟩ := by rfl
@[simp, grind =] lemma offDispatch_gridPower (p : HybridPlant T N) :
    (offDispatch p).gridPower = p.wind := by rfl
@[simp, grind =] lemma offDispatch_elecPower (p : HybridPlant T N) :
    (offDispatch p).elecPower = 0 := by rfl
@[simp, grind =] lemma offDispatch_hydrogen (p : HybridPlant T N) :
    (offDispatch p).hydrogen = 0 := by rfl
/-- Baseline operational mode keeping the electrolyzer off across the horizon with zero startups. -/
def offModes (T : ℕ) : ElectrolyzerModes T := ⟨0, 1, 0, 0⟩
lemma offModes_def (T : ℕ) : offModes T = ⟨0, 1, 0, 0⟩ := by rfl
@[simp, grind =] lemma offModes_on (T : ℕ) : (offModes T).on = 0 := by rfl
@[simp, grind =] lemma offModes_off (T : ℕ) : (offModes T).off = 1 := by rfl
@[simp, grind =] lemma offModes_sb (T : ℕ) : (offModes T).sb = 0 := by rfl
@[simp, grind =] lemma offModes_su (T : ℕ) : (offModes T).su = 0 := by rfl

section OffBaseline
variable {plant : HybridPlant T N}
/-- The all-off dispatch is plant-feasible under nonnegative wind forecasts and demand caps. -/
theorem off_isPlantFeasible (hwind : ∀ t : Fin T, 0 ≤ plant.wind t)
    (hdem : ∀ n : N, 0 ≤ plant.maxDemand n) : IsPlantFeasible plant (offDispatch plant) :=
  isPlantFeasible_iff.mpr ⟨fun _ ↦ by simp, fun t ↦ by simpa using hwind t,
    fun n ↦ by simpa using hdem n, fun _ ↦ by simp⟩
/-- The all-off dispatch and mode profile satisfy all operational-state constraints. -/
theorem off_isModeFeasible (plant : HybridPlant T N) :
    IsModeFeasible plant (offDispatch plant) (offModes T) :=
  isModeFeasible_iff.mpr ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp,
    fun _ ↦ by simp, fun _ ↦ by simp⟩
/-- The all-off schedule is `HYP-SOC` feasible under nonnegative wind forecasts and demand caps. -/
theorem off_mem_hypSocFeasibleSet (curve : QuadraticCurve) (hwind : ∀ t : Fin T, 0 ≤ plant.wind t)
    (hdem : ∀ n : N, 0 ≤ plant.maxDemand n) :
    (offDispatch plant, 0, offModes T) ∈ hypSocFeasibleSet plant curve :=
  mem_hypSocFeasibleSet_iff.mpr ⟨off_isPlantFeasible hwind hdem, off_isModeFeasible plant,
    isHypSocFeasible_iff.mpr ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩⟩
/-- Nonemptiness of the `HYP-SOC` feasible set under nonnegative wind forecasts and demand caps. -/
theorem nonempty_hypSocFeasibleSet (curve : QuadraticCurve) (hwind : ∀ t : Fin T, 0 ≤ plant.wind t)
    (hdem : ∀ n : N, 0 ≤ plant.maxDemand n) : (hypSocFeasibleSet plant curve).Nonempty :=
  ⟨_, off_mem_hypSocFeasibleSet curve hwind hdem⟩
/-- The all-off schedule is `HYP-L` feasible under nonnegative wind forecasts and demand caps. -/
theorem off_mem_hypLFeasibleSet (pwl : PiecewiseCurve S) (hwind : ∀ t : Fin T, 0 ≤ plant.wind t)
    (hdem : ∀ n : N, 0 ≤ plant.maxDemand n) :
    (offDispatch plant, 0, offModes T) ∈ hypLFeasibleSet plant pwl :=
  mem_hypLFeasibleSet_iff.mpr ⟨off_isPlantFeasible hwind hdem, off_isModeFeasible plant,
    isHypLFeasible_iff.mpr ⟨fun _ _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩⟩
/-- Nonemptiness of the `HYP-L` feasible set under nonnegative wind forecasts and demand caps. -/
theorem nonempty_hypLFeasibleSet (pwl : PiecewiseCurve S) (hwind : ∀ t : Fin T, 0 ≤ plant.wind t)
    (hdem : ∀ n : N, 0 ≤ plant.maxDemand n) : (hypLFeasibleSet plant pwl).Nonempty :=
  ⟨_, off_mem_hypLFeasibleSet pwl hwind hdem⟩
/-- The all-off schedule is `HYP-MIL` feasible under nonnegative wind forecasts and demand caps. -/
theorem off_mem_hypMilFeasibleSet [Fintype S] (pwl : PiecewiseCurve S)
    (hwind : ∀ t : Fin T, 0 ≤ plant.wind t) (hdem : ∀ n : N, 0 ≤ plant.maxDemand n) :
    (offDispatch plant, ⟨0, 0⟩, offModes T) ∈ hypMilFeasibleSet plant pwl :=
  mem_hypMilFeasibleSet_iff.mpr ⟨off_isPlantFeasible hwind hdem, off_isModeFeasible plant,
    isHypMilFeasible_iff.mpr ⟨fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ ↦ by simp,
      fun _ ↦ by simp, fun _ _ ↦ Optimization.isBinary_zero⟩⟩
/-- Nonemptiness of the `HYP-MIL` feasible set under nonnegative wind forecasts and demand caps. -/
theorem nonempty_hypMilFeasibleSet [Fintype S] (pwl : PiecewiseCurve S)
    (hwind : ∀ t : Fin T, 0 ≤ plant.wind t) (hdem : ∀ n : N, 0 ≤ plant.maxDemand n) :
    (hypMilFeasibleSet plant pwl).Nonempty :=
  ⟨_, off_mem_hypMilFeasibleSet pwl hwind hdem⟩
end OffBaseline

/-! ### Quadratic production curve concavity, hypograph convexity, and peak efficiency -/

private lemma quad_concave_id (A B c₀ u v a b : ℝ) (hab : a + b = 1) :
    (A * (a * u + b * v) ^ 2 + B * (a * u + b * v) + c₀) -
      (a * (A * u ^ 2 + B * u + c₀) + b * (A * v ^ 2 + B * v + c₀)) =
      (-A) * a * b * (u - v) ^ 2 := by rw [show b = 1 - a by linarith]; ring

/-- Every `QuadraticCurve` (`A < 0`) is strictly concave on `ℝ`. -/
theorem QuadraticCurve.strictConcaveOn_eval (c : QuadraticCurve) :
    StrictConcaveOn ℝ Set.univ c.eval := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [QuadraticCurve.eval_apply, smul_eq_mul]
  have hA : 0 < -c.quadCoeff := neg_pos.mpr c.quadCoeff_neg
  have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  linarith [quad_concave_id c.quadCoeff c.linCoeff c.constCoeff x y a b hab,
    show 0 < (-c.quadCoeff) * a * b * (x - y) ^ 2 by positivity]
/-- Every `QuadraticCurve` (`A < 0`) is concave on `ℝ`. -/
theorem QuadraticCurve.concaveOn_eval (c : QuadraticCurve) : ConcaveOn ℝ Set.univ c.eval :=
  c.strictConcaveOn_eval.concaveOn
/-- The hypograph `{(p, h) | h ≤ curve.eval p}` of any `QuadraticCurve` is convex. -/
theorem QuadraticCurve.convex_hypograph (c : QuadraticCurve) :
    Convex ℝ {x : ℝ × ℝ | x.2 ≤ c.eval x.1} := by
  simpa using concaveOn_iff_convex_hypograph.mp c.concaveOn_eval

/-- Power-to-hydrogen conversion efficiency `curve.eval p / p` at operating power `p`. -/
noncomputable def QuadraticCurve.efficiency (c : QuadraticCurve) (p : ℝ) : ℝ := c.eval p / p
lemma QuadraticCurve.efficiency_def (c : QuadraticCurve) :
    c.efficiency = fun p ↦ c.eval p / p := by rfl
@[simp, grind =] lemma QuadraticCurve.efficiency_apply (c : QuadraticCurve) (p : ℝ) :
    c.efficiency p = c.eval p / p := by rfl
/-- Operating power `\sqrt{C / A}` maximizing conversion efficiency on `(0, ∞)`. -/
noncomputable def QuadraticCurve.peakEfficiencyPower (c : QuadraticCurve) : ℝ :=
  Real.sqrt (c.constCoeff / c.quadCoeff)
lemma QuadraticCurve.peakEfficiencyPower_def (c : QuadraticCurve) :
    c.peakEfficiencyPower = Real.sqrt (c.constCoeff / c.quadCoeff) := by rfl
/-- The peak-efficiency power `\sqrt{C / A}` is strictly positive since `A < 0` and `C < 0`. -/
theorem QuadraticCurve.peakEfficiencyPower_pos (c : QuadraticCurve) : 0 < c.peakEfficiencyPower :=
  by rw [c.peakEfficiencyPower_def]
     exact Real.sqrt_pos.mpr (div_pos_of_neg_of_neg c.constCoeff_neg c.quadCoeff_neg)

private lemma quadraticCurve_peakEfficiency_sub_efficiency (c : QuadraticCurve) {p : ℝ}
    (hp : 0 < p) : c.efficiency c.peakEfficiencyPower - c.efficiency p =
      -c.quadCoeff * (p - c.peakEfficiencyPower) ^ 2 / p := by
  have hp0 : p ≠ 0 := hp.ne'; have hpk0 : c.peakEfficiencyPower ≠ 0 := c.peakEfficiencyPower_pos.ne'
  have hC : c.constCoeff = c.quadCoeff * c.peakEfficiencyPower ^ 2 := by
    rw [c.peakEfficiencyPower_def,
      Real.sq_sqrt (div_pos_of_neg_of_neg c.constCoeff_neg c.quadCoeff_neg).le,
      mul_div_cancel₀ _ c.quadCoeff_neg.ne]
  rw [c.efficiency_apply, c.efficiency_apply, c.eval_apply, c.eval_apply, hC]; field_simp; ring

/-- On `(0, ∞)`, conversion efficiency never exceeds its value at `curve.peakEfficiencyPower`. -/
theorem QuadraticCurve.efficiency_le_peakEfficiency (c : QuadraticCurve) {p : ℝ} (hp : 0 < p) :
    c.efficiency p ≤ c.efficiency c.peakEfficiencyPower := by
  have hA : 0 < -c.quadCoeff := neg_pos.mpr c.quadCoeff_neg
  linarith [quadraticCurve_peakEfficiency_sub_efficiency c hp,
    show 0 ≤ -c.quadCoeff * (p - c.peakEfficiencyPower) ^ 2 / p by positivity]
/-- Conversion efficiency on `(0, ∞)` attains its peak value iff `p = curve.peakEfficiencyPower`. -/
theorem QuadraticCurve.efficiency_eq_peakEfficiency_iff (c : QuadraticCurve) {p : ℝ} (hp : 0 < p) :
    c.efficiency p = c.efficiency c.peakEfficiencyPower ↔ p = c.peakEfficiencyPower := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hid := quadraticCurve_peakEfficiency_sub_efficiency c hp
  have hmul : -c.quadCoeff * (p - c.peakEfficiencyPower) ^ 2 = 0 :=
    (div_eq_zero_iff.mp (by linarith :
      -c.quadCoeff * (p - c.peakEfficiencyPower) ^ 2 / p = 0)).resolve_right hp.ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hmul).resolve_left (neg_pos.mpr c.quadCoeff_neg).ne'))

/-! ### Rotated second-order cone and standard Lorentz cone reformulation -/

/-- Rotated second-order cone vector encoding the relaxed quadratic production constraint. -/
noncomputable def socVector (c : QuadraticCurve) (h onPower zOn : ℝ) :
    WithLp 2 (WithLp 2 (ℝ × ℝ) × ℝ) :=
  WithLp.toLp 2 (WithLp.toLp 2
    (1 / 2, (c.linCoeff * onPower + c.constCoeff * zOn - h) / (-c.quadCoeff)), onPower)
lemma socVector_def (c : QuadraticCurve) (h p z : ℝ) : socVector c h p z = WithLp.toLp 2
    (WithLp.toLp 2 (1 / 2, (c.linCoeff * p + c.constCoeff * z - h) / (-c.quadCoeff)), p) := by rfl
@[simp, grind =] lemma socVector_fst_fst (c : QuadraticCurve) (h p z : ℝ) :
    (socVector c h p z).fst.fst = 1 / 2 := by rfl
@[simp, grind =] lemma socVector_fst_snd (c : QuadraticCurve) (h p z : ℝ) :
    (socVector c h p z).fst.snd = (c.linCoeff * p + c.constCoeff * z - h) / (-c.quadCoeff) := by rfl
@[simp, grind =] lemma socVector_snd (c : QuadraticCurve) (h p z : ℝ) :
    (socVector c h p z).snd = p := by rfl
/-- Rotated second-order cone membership of `socVector` iff the quadratic inequality holds. -/
theorem mem_rotatedSecondOrderCone_socVector_iff (c : QuadraticCurve) (h p z : ℝ) :
    socVector c h p z ∈ ProperCone.rotatedSecondOrderCone ℝ ↔
      h ≤ c.quadCoeff * p ^ 2 + c.linCoeff * p + c.constCoeff * z := by
  have hA : 0 < -c.quadCoeff := neg_pos.mpr c.quadCoeff_neg
  rw [ProperCone.mem_rotatedSecondOrderCone_iff, socVector_fst_fst, socVector_fst_snd,
    socVector_snd, Real.norm_eq_abs, sq_abs, show ∀ v : ℝ, 2 * (1 / 2) * v = v from fun _ ↦ by ring]
  refine ⟨fun ⟨_, _, hd⟩ ↦ by linarith [(le_div_iff₀ hA).mp hd], fun hle ↦ ?_⟩
  have hd := (le_div_iff₀ hA).mpr (show p ^ 2 * -c.quadCoeff ≤ c.linCoeff * p + c.constCoeff * z - h
    by linarith)
  exact ⟨by norm_num, (sq_nonneg p).trans hd, hd⟩
/-- Standard Lorentz cone membership of `rotatedSecondOrderEquiv (socVector ...)` iff the quadratic
inequality holds. -/
theorem mem_secondOrderCone_socVector_iff (c : QuadraticCurve) (h p z : ℝ) :
    ProperCone.rotatedSecondOrderEquiv ℝ (socVector c h p z) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ)) ↔
      h ≤ c.quadCoeff * p ^ 2 + c.linCoeff * p + c.constCoeff * z := by
  rw [ProperCone.rotatedSecondOrderEquiv_mem_secondOrderCone_iff,
    mem_rotatedSecondOrderCone_socVector_iff]
/-- Interior membership of `socVector` in `ProperCone.rotatedSecondOrderCone ℝ` iff strict slack. -/
theorem mem_interior_rotatedSecondOrderCone_socVector_iff (c : QuadraticCurve) (h p z : ℝ) :
    socVector c h p z ∈ interior (ProperCone.rotatedSecondOrderCone ℝ : Set _) ↔
      h < c.quadCoeff * p ^ 2 + c.linCoeff * p + c.constCoeff * z := by
  have hA : 0 < -c.quadCoeff := neg_pos.mpr c.quadCoeff_neg
  rw [ProperCone.mem_interior_rotatedSecondOrderCone_iff, socVector_fst_fst, socVector_fst_snd,
    socVector_snd, Real.norm_eq_abs, sq_abs, show ∀ v : ℝ, 2 * (1 / 2) * v = v from fun _ ↦ by ring]
  refine ⟨fun ⟨_, _, hd⟩ ↦ by linarith [(lt_div_iff₀ hA).mp hd], fun hlt ↦ ?_⟩
  have hd := (lt_div_iff₀ hA).mpr (show p ^ 2 * -c.quadCoeff < c.linCoeff * p + c.constCoeff * z - h
    by linarith)
  exact ⟨by norm_num, (sq_nonneg p).trans_lt hd, hd⟩

section ConicAndConvexity
variable {plant : HybridPlant T N} {curve : QuadraticCurve} {x : PlantDispatch T}
  {z : ElectrolyzerModes T} {onPower : Fin T → ℝ}
/-- Reformulation of `IsHypSocFeasible` via rotated second-order cone membership at every step. -/
theorem isHypSocFeasible_iff_rotatedSecondOrderCone :
    IsHypSocFeasible plant curve x z onPower ↔
      (∀ t : Fin T, socVector curve (x.hydrogen t) (onPower t) (z.on t) ∈
        ProperCone.rotatedSecondOrderCone ℝ) ∧
      (∀ t : Fin T, plant.minPower * z.on t ≤ onPower t ∧ onPower t ≤ plant.maxPower * z.on t) ∧
      (∀ t : Fin T, x.elecPower t = onPower t + plant.standbyPower * z.sb t) := by
  rw [isHypSocFeasible_iff]; simp only [mem_rotatedSecondOrderCone_socVector_iff]
/-- Under `IsHypSocFeasible`, exactness at `t` iff `socVector` is outside the cone interior. -/
theorem isSocExactAt_iff_not_mem_interior_rotatedSecondOrderCone
    (hsoc : IsHypSocFeasible plant curve x z onPower) (t : Fin T) :
    IsSocExactAt curve x z onPower t ↔ socVector curve (x.hydrogen t) (onPower t) (z.on t) ∉
        interior (ProperCone.rotatedSecondOrderCone ℝ : Set _) := by
  rw [isSocExactAt_iff, mem_interior_rotatedSecondOrderCone_socVector_iff, not_lt]
  exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm ((isHypSocFeasible_iff.mp hsoc).1 t) h⟩

/-! ### Exactness equivalence for `HYP-SOC` and fixed-mode convexity -/

/-- At an active step (`z.on t = 1`), conic exactness reduces to `x.hydrogen t = curve.eval p_t`. -/
theorem isSocExactAt_iff_hydrogen_eq_eval_elecPower {t : Fin T} (hz : IsModeFeasible plant x z)
    (hsoc : IsHypSocFeasible plant curve x z onPower) (hon : z.on t = 1) :
    IsSocExactAt curve x z onPower t ↔ x.hydrogen t = curve.eval (x.elecPower t) := by
  have h := (isHypSocFeasible_iff.mp hsoc).2.2 t
  rw [(hz.off_and_sb_eq_zero_of_on hon).2, mul_zero, add_zero] at h
  rw [isSocExactAt_iff, QuadraticCurve.eval_apply, h, hon, mul_one]
/-- Under `IsModeFeasible`, `HYP-SOC` feasibility plus global conic exactness is equivalent to
`onPower` decomposition, `h_t = curve.eval p_t` when `z.on t = 1`, and `h_t = 0` when `z.on t = 0`.
-/
theorem isHypSocFeasible_and_isSocExact_iff (hz : IsModeFeasible plant x z) :
    (IsHypSocFeasible plant curve x z onPower ∧ IsSocExact curve x z onPower) ↔
      (∀ t : Fin T, onPower t = x.elecPower t - plant.standbyPower * z.sb t) ∧
      (∀ t : Fin T, z.on t = 1 → x.hydrogen t = curve.eval (x.elecPower t)) ∧
      (∀ t : Fin T, z.on t = 0 → x.hydrogen t = 0) := by
  refine ⟨fun ⟨hsoc, hex⟩ ↦ ?_, fun ⟨hp_eq, hon_eq, hoff_eq⟩ ↦ ?_⟩
  · have hsoc' := isHypSocFeasible_iff.mp hsoc; have hex' := isSocExact_iff.mp hex
    refine ⟨fun t ↦ by linarith [hsoc'.2.2 t],
      fun t hon ↦ (isSocExactAt_iff_hydrogen_eq_eval_elecPower hz hsoc hon).mp (hex' t),
      fun t hon0 ↦ ?_⟩
    have hb := hsoc'.2.1 t; rw [hon0, mul_zero, mul_zero] at hb
    have ht := isSocExactAt_iff.mp (hex' t); rw [le_antisymm hb.2 hb.1, hon0] at ht; linarith
  · have hz' := isModeFeasible_iff.mp hz
    have hbounds : ∀ t, plant.minPower * z.on t ≤ onPower t ∧ onPower t ≤ plant.maxPower * z.on t :=
      fun t ↦ ⟨by linarith [hz'.2.2.1 t, hp_eq t], by linarith [hz'.2.1 t, hp_eq t]⟩
    have hexact : ∀ t, x.hydrogen t = curve.quadCoeff * (onPower t) ^ 2 +
        curve.linCoeff * onPower t + curve.constCoeff * z.on t := fun t ↦ by
      rcases (Optimization.isBinary_iff _).mp (hz'.2.2.2.2.2 t).1 with hon0 | hon1
      · have hb := hbounds t; rw [hon0, mul_zero, mul_zero] at hb
        rw [hoff_eq t hon0, le_antisymm hb.2 hb.1, hon0]; ring
      · have hp := hp_eq t; rw [(hz.off_and_sb_eq_zero_of_on hon1).2, mul_zero, sub_zero] at hp
        rw [hon_eq t hon1, QuadraticCurve.eval_apply, hp, hon1, mul_one]
    exact ⟨isHypSocFeasible_iff.mpr ⟨fun t ↦ (hexact t).le, hbounds, fun t ↦ by linarith [hp_eq t]⟩,
      isSocExact_iff.mpr fun t ↦ isSocExactAt_iff.mpr (hexact t)⟩

private lemma convex_le {x₁ x₂ c a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : x₁ ≤ c) (h₂ : x₂ ≤ c) : a * x₁ + b * x₂ ≤ c := by
  linarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb,
    show a * c + b * c = c by rw [← add_mul, hab, one_mul]]
private lemma le_convex {x₁ x₂ c a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : c ≤ x₁) (h₂ : c ≤ x₂) : c ≤ a * x₁ + b * x₂ := by
  linarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb,
    show a * c + b * c = c by rw [← add_mul, hab, one_mul]]
private lemma convex_comb_plant_and_mode {x₁ x₂ : PlantDispatch T} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) (hx₁ : IsPlantFeasible plant x₁)
    (hx₂ : IsPlantFeasible plant x₂) (hz₁ : IsModeFeasible plant x₁ z)
    (hz₂ : IsModeFeasible plant x₂ z) :
    IsPlantFeasible plant (a • x₁ + b • x₂) ∧ IsModeFeasible plant (a • x₁ + b • x₂) z := by
  have hx₁' := isPlantFeasible_iff.mp hx₁; have hx₂' := isPlantFeasible_iff.mp hx₂
  have hz₁' := isModeFeasible_iff.mp hz₁; have hz₂' := isModeFeasible_iff.mp hz₂
  refine ⟨isPlantFeasible_iff.mpr ⟨fun t ↦ ?_,
      fun t ↦ by simpa using le_convex ha hb hab (hx₁'.2.1 t) (hx₂'.2.1 t), fun n ↦ ?_,
      fun t ↦ by simpa using le_convex ha hb hab (hx₁'.2.2.2 t) (hx₂'.2.2.2 t)⟩,
    isModeFeasible_iff.mpr ⟨hz₁'.1,
      fun t ↦ by simpa using convex_le ha hb hab (hz₁'.2.1 t) (hz₂'.2.1 t),
      fun t ↦ by simpa using le_convex ha hb hab (hz₁'.2.2.1 t) (hz₂'.2.2.1 t),
      hz₁'.2.2.2.1, hz₁'.2.2.2.2.1, hz₁'.2.2.2.2.2⟩⟩
  · simp only [PlantDispatch.add_gridPower, PlantDispatch.smul_gridPower,
      PlantDispatch.add_elecPower, PlantDispatch.smul_elecPower, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hx₁.gridPower_eq t, hx₂.gridPower_eq t, show b = 1 - a by linarith]; ring
  · simp only [PlantDispatch.add_hydrogen, PlantDispatch.smul_hydrogen, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact convex_le ha hb hab (hx₁'.2.2.1 n) (hx₂'.2.2.1 n)
private lemma convex_comb_onPower {x₁ x₂ : PlantDispatch T} {p₁ p₂ : Fin T → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hb₁ : ∀ t, plant.minPower * z.on t ≤ p₁ t ∧ p₁ t ≤ plant.maxPower * z.on t)
    (hb₂ : ∀ t, plant.minPower * z.on t ≤ p₂ t ∧ p₂ t ≤ plant.maxPower * z.on t)
    (he₁ : ∀ t, x₁.elecPower t = p₁ t + plant.standbyPower * z.sb t)
    (he₂ : ∀ t, x₂.elecPower t = p₂ t + plant.standbyPower * z.sb t) :
    (∀ t, plant.minPower * z.on t ≤ (a • (x₁, p₁) + b • (x₂, p₂)).2 t ∧
      (a • (x₁, p₁) + b • (x₂, p₂)).2 t ≤ plant.maxPower * z.on t) ∧
    (∀ t, (a • (x₁, p₁) + b • (x₂, p₂)).1.elecPower t =
      (a • (x₁, p₁) + b • (x₂, p₂)).2 t + plant.standbyPower * z.sb t) :=
  ⟨fun t ↦ by
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨le_convex ha hb hab (hb₁ t).1 (hb₂ t).1, convex_le ha hb hab (hb₁ t).2 (hb₂ t).2⟩,
   fun t ↦ by
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      PlantDispatch.add_elecPower, PlantDispatch.smul_elecPower, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, he₁ t, he₂ t, show b = 1 - a by linarith]; ring⟩
/-- For fixed operational modes `z`, the continuous feasible set of `HYP-L` is convex. -/
theorem convex_hypLFixedModeFeasibleSet (plant : HybridPlant T N) (pwl : PiecewiseCurve S)
    (z : ElectrolyzerModes T) : Convex ℝ (hypLFixedModeFeasibleSet plant pwl z) := by
  rintro ⟨x₁, p₁⟩ hu₁ ⟨x₂, p₂⟩ hu₂ a b ha hb hab
  rw [mem_hypLFixedModeFeasibleSet_iff] at hu₁ hu₂ ⊢
  rcases hu₁ with ⟨hx₁, hz₁, hlp₁⟩; rcases hu₂ with ⟨hx₂, hz₂, hlp₂⟩
  dsimp only at hx₁ hz₁ hlp₁ hx₂ hz₂ hlp₂
  rcases convex_comb_plant_and_mode ha hb hab hx₁ hx₂ hz₁ hz₂ with ⟨hx, hz⟩
  have hlp₁' := isHypLFeasible_iff.mp hlp₁; have hlp₂' := isHypLFeasible_iff.mp hlp₂
  rcases convex_comb_onPower ha hb hab hlp₁'.2.1 hlp₂'.2.1 hlp₁'.2.2 hlp₂'.2.2 with ⟨hbnd, heq⟩
  refine ⟨hx, hz, isHypLFeasible_iff.mpr ⟨fun t s ↦ ?_, hbnd, heq⟩⟩
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    PlantDispatch.add_hydrogen, PlantDispatch.smul_hydrogen, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (hlp₁'.1 t s) ha, mul_le_mul_of_nonneg_left (hlp₂'.1 t s) hb,
    show a * (pwl.intercept s * z.on t) + b * (pwl.intercept s * z.on t) =
      pwl.intercept s * z.on t by rw [← add_mul, hab, one_mul]]
/-- For fixed operational modes `z`, the continuous feasible set of `HYP-SOC` is convex. -/
theorem convex_hypSocFixedModeFeasibleSet (plant : HybridPlant T N) (c : QuadraticCurve)
    (z : ElectrolyzerModes T) : Convex ℝ (hypSocFixedModeFeasibleSet plant c z) := by
  rintro ⟨x₁, p₁⟩ hu₁ ⟨x₂, p₂⟩ hu₂ a b ha hb hab
  rw [mem_hypSocFixedModeFeasibleSet_iff] at hu₁ hu₂ ⊢
  rcases hu₁ with ⟨hx₁, hz₁, hsoc₁⟩; rcases hu₂ with ⟨hx₂, hz₂, hsoc₂⟩
  dsimp only at hx₁ hz₁ hsoc₁ hx₂ hz₂ hsoc₂
  rcases convex_comb_plant_and_mode ha hb hab hx₁ hx₂ hz₁ hz₂ with ⟨hx, hz⟩
  have hsoc₁' := isHypSocFeasible_iff.mp hsoc₁; have hsoc₂' := isHypSocFeasible_iff.mp hsoc₂
  rcases convex_comb_onPower ha hb hab hsoc₁'.2.1 hsoc₂'.2.1 hsoc₁'.2.2 hsoc₂'.2.2 with ⟨hbnd, heq⟩
  refine ⟨hx, hz, isHypSocFeasible_iff.mpr ⟨fun t ↦ ?_, hbnd, heq⟩⟩
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    PlantDispatch.add_hydrogen, PlantDispatch.smul_hydrogen, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  have hA : 0 < -c.quadCoeff := neg_pos.mpr c.quadCoeff_neg
  linarith [mul_le_mul_of_nonneg_left (hsoc₁'.1 t) ha, mul_le_mul_of_nonneg_left (hsoc₂'.1 t) hb,
    quad_concave_id c.quadCoeff c.linCoeff (c.constCoeff * z.on t) (p₁ t) (p₂ t) a b hab,
    show 0 ≤ (-c.quadCoeff) * a * b * (p₁ t - p₂ t) ^ 2 by positivity]
/-- For fixed operational modes `z`, `(x, onPower) ↦ profit plant x z` is concave on `Set.univ`. -/
theorem concaveOn_profit_fixedMode (plant : HybridPlant T N) (z : ElectrolyzerModes T) :
    ConcaveOn ℝ Set.univ (fun u : PlantDispatch T × (Fin T → ℝ) ↦ profit plant u.1 z) := by
  refine ⟨convex_univ, fun ⟨x₁, _⟩ _ ⟨x₂, _⟩ _ a b _ _ hab ↦ ?_⟩
  simp only [Prod.fst_add, Prod.smul_fst, profit_apply, PlantDispatch.add_gridPower,
    PlantDispatch.smul_gridPower, PlantDispatch.add_hydrogen, PlantDispatch.smul_hydrogen,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by rw [show b = 1 - a by linarith]; ring)
end ConicAndConvexity

/-! ### `HYP-MIL` structure, `HYP-L` exactness, and `HYP-MIL ↔ HYP-L` equivalence -/

private lemma sum_univ_eq_single {α : Type*} [Fintype α] (a : α) (f : α → ℝ)
    (h : ∀ b : α, b ≠ a → f b = 0) : ∑ b : α, f b = f a :=
  Finset.sum_eq_single a (fun b _ hb ↦ h b hb) (fun ha ↦ absurd (Finset.mem_univ a) ha)

section PiecewiseLinear
variable {plant : HybridPlant T N} {curve : PiecewiseCurve S} {x : PlantDispatch T}
  {z : ElectrolyzerModes T} {onPower : Fin T → ℝ} {w : PwlDispatch S T}
/-- At an inactive step (`z.on t = 0`) of `HYP-MIL`, segment variables and hydrogen vanish. -/
theorem IsHypMilFeasible.eq_zero_of_on_eq_zero [Fintype S]
    (hmil : IsHypMilFeasible plant curve x z w) {t : Fin T} (hon : z.on t = 0) :
    (∀ s : S, w.segActive s t = 0) ∧ (∀ s : S, w.segPower s t = 0) ∧ x.hydrogen t = 0 := by
  have hmil' := isHypMilFeasible_iff.mp hmil
  have hact : ∀ s : S, w.segActive s t = 0 := fun s ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ (hmil'.2.2.2.2 t s).nonneg).mp
      (by linarith [hmil'.2.2.1 t]) s (Finset.mem_univ s)
  have hpow : ∀ s : S, w.segPower s t = 0 := fun s ↦ by
    have hb := hmil'.2.1 t s; rw [hact s, mul_zero, mul_zero] at hb; exact le_antisymm hb.2 hb.1
  exact ⟨hact, hpow, by rw [hmil'.1 t]; simp [hact, hpow]⟩
/-- At an active step (`z.on t = 1`) of `HYP-MIL`, a unique `s` has `w.segActive s t = 1`. -/
theorem IsHypMilFeasible.existsUnique_segActive_eq_one [Fintype S]
    (hmil : IsHypMilFeasible plant curve x z w) {t : Fin T} (hon : z.on t = 1) :
    ∃! s : S, w.segActive s t = 1 := by
  classical
  have hmil' := isHypMilFeasible_iff.mp hmil
  have hsum : ∑ s : S, w.segActive s t = 1 := by linarith [hmil'.2.2.1 t]
  have hex : ∃ s : S, w.segActive s t = 1 := by
    by_contra hnone; push Not at hnone
    simp [fun s ↦ (hmil'.2.2.2.2 t s).eq_zero_of_ne_one (hnone s)] at hsum
  obtain ⟨s₀, hs₀⟩ := hex; refine ⟨s₀, hs₀, fun s₁ hs₁ ↦ ?_⟩; by_contra hne
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({s₁, s₀} : Finset S))
    (fun s _ _ ↦ (hmil'.2.2.2.2 t s).nonneg)
  rw [Finset.sum_pair hne, hs₁, hs₀, hsum] at hle; linarith
/-- When `[Unique S]`, `HYP-MIL` eliminates segment binaries and reduces to a linear curve. -/
theorem IsHypMilFeasible.unique_segment_eq [Fintype S] [Unique S]
    (hmil : IsHypMilFeasible plant curve x z w) (t : Fin T) :
    w.segActive default t = z.on t ∧
      w.segPower default t = x.elecPower t - plant.standbyPower * z.sb t ∧
      x.hydrogen t =
        curve.slope default * w.segPower default t + curve.intercept default * z.on t := by
  have hmil' := isHypMilFeasible_iff.mp hmil
  have hact : w.segActive default t = z.on t := by simpa [eq_comm] using hmil'.2.2.1 t
  have hpow : w.segPower default t = x.elecPower t - plant.standbyPower * z.sb t := by
    have h := hmil'.2.2.2.1 t; rw [Fintype.sum_unique] at h; linarith
  exact ⟨hact, hpow, by rw [hmil'.1 t, Fintype.sum_unique, hact]⟩
/-- At an inactive step (`z.on t = 0`) with `[Nonempty S]`, `HYP-L` is exact with zero output. -/
theorem isLinearExactAt_of_on_eq_zero [Nonempty S] {t : Fin T} (hx : IsPlantFeasible plant x)
    (hlp : IsHypLFeasible plant curve x z onPower) (hon : z.on t = 0) :
    z.on t = 0 ∧ onPower t = 0 ∧ x.hydrogen t = 0 ∧ IsLinearExactAt curve x z onPower t := by
  obtain ⟨s₀⟩ := ‹Nonempty S›; have hlp' := isHypLFeasible_iff.mp hlp
  have hp : onPower t = 0 := by
    have hb := hlp'.2.1 t; rw [hon, mul_zero, mul_zero] at hb; exact le_antisymm hb.2 hb.1
  have hh : x.hydrogen t = 0 := le_antisymm
    (by simpa [hp, hon] using hlp'.1 t s₀) ((isPlantFeasible_iff.mp hx).2.2.2 t)
  exact ⟨hon, hp, hh, isLinearExactAt_iff.mpr ⟨s₀, by rw [hh, hp, hon]; ring⟩⟩
/-- If `z.sb t + z.off t = 1` with `[Nonempty S]`, then `HYP-L` is exact at `t` with zero output. -/
theorem isLinearExactAt_of_sb_add_off_eq_one [Nonempty S] {t : Fin T}
    (hx : IsPlantFeasible plant x) (hz : IsModeFeasible plant x z)
    (hlp : IsHypLFeasible plant curve x z onPower) (h : z.sb t + z.off t = 1) :
    z.on t = 0 ∧ onPower t = 0 ∧ x.hydrogen t = 0 ∧ IsLinearExactAt curve x z onPower t :=
  isLinearExactAt_of_on_eq_zero hx hlp (hz.on_eq_zero_of_sb_add_off h)
private lemma sum_subperiod_update_le {f : Fin T → ℝ} {n : N} {τ : Fin T}
    (hτ : τ ∈ plant.subperiod n) (δ) (hcap : ∀ m, ∑ t ∈ plant.subperiod m, f t ≤ plant.maxDemand m)
    (hn : (∑ t ∈ plant.subperiod n, f t) + δ ≤ plant.maxDemand n) (m : N) :
    (∑ t ∈ plant.subperiod m, if t = τ then f t + δ else f t) ≤ plant.maxDemand m := by
  classical
  have hsplit : (∑ t ∈ plant.subperiod m, if t = τ then f t + δ else f t) =
      (∑ t ∈ plant.subperiod m, f t) + ∑ t ∈ plant.subperiod m, if t = τ then δ else 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [hsplit, Finset.sum_ite_eq']; by_cases hmn : m = n
  · subst hmn; simp [hτ, hn]
  · simp [show τ ∉ plant.subperiod m from fun hm ↦
      Finset.disjoint_left.mp (plant.subperiod_disjoint hmn) hm hτ, hcap m]
/-- Fixed-mode `HYP-L` exactness on `plant.subperiod n` under non-binding sub-period demand. -/
theorem isLinearExactOn_of_demand_lt_fixedMode [Finite S] [Nonempty S] {n : N}
    (hopt : IsHypLOptimalFixedMode plant curve z x onPower)
    (hlt : ∑ t ∈ plant.subperiod n, x.hydrogen t < plant.maxDemand n) :
    IsLinearExactOn curve x z onPower (plant.subperiod n) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  rw [isHypLOptimalFixedMode_iff, mem_hypLFixedModeFeasibleSet_iff] at hopt
  rcases hopt with ⟨⟨hx, hz, hlp⟩, hmax⟩; dsimp only at hx hz hlp
  rw [isLinearExactOn_iff]; intro τ hτ; by_contra hnot
  rcases (Optimization.isBinary_iff _).mp ((isModeFeasible_iff.mp hz).2.2.2.2.2 τ).1 with hon0 | _
  · exact hnot (isLinearExactAt_of_on_eq_zero hx hlp hon0).2.2.2
  have hlp' := isHypLFeasible_iff.mp hlp; have hx' := isPlantFeasible_iff.mp hx
  let f (s : S) : ℝ := curve.slope s * onPower τ + curve.intercept s * z.on τ - x.hydrogen τ
  let gap : ℝ := Finset.univ.inf' Finset.univ_nonempty f
  have hgap_pos : 0 < gap := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun s _ ↦
    sub_pos.mpr (lt_of_le_of_ne (hlp'.1 τ s) fun heq ↦ hnot (isLinearExactAt_iff.mpr ⟨s, heq⟩))
  let ε : ℝ := min gap (plant.maxDemand n - ∑ t ∈ plant.subperiod n, x.hydrogen t)
  have hε_pos : 0 < ε := lt_min hgap_pos (sub_pos.mpr hlt)
  let x' : PlantDispatch T :=
    ⟨x.gridPower, x.elecPower, fun t ↦ if t = τ then x.hydrogen t + ε else x.hydrogen t⟩
  have hε_dem : (∑ t ∈ plant.subperiod n, x.hydrogen t) + ε ≤ plant.maxDemand n := by
    linarith [min_le_right gap (plant.maxDemand n - ∑ t ∈ plant.subperiod n, x.hydrogen t)]
  have hfeas' : (x', onPower) ∈ hypLFixedModeFeasibleSet plant curve z :=
    mem_hypLFixedModeFeasibleSet_iff.mpr
      ⟨isPlantFeasible_iff.mpr ⟨hx'.1, hx'.2.1, sum_subperiod_update_le hτ ε hx'.2.2.1 hε_dem,
        fun t ↦ by dsimp only [x']; split_ifs <;> linarith [hx'.2.2.2 t]⟩,
      isModeFeasible_iff.mpr (by simpa [x'] using isModeFeasible_iff.mp hz),
      isHypLFeasible_iff.mpr ⟨fun t s ↦ by
        dsimp only [x']; split_ifs with ht
        · subst ht; have hle := Finset.inf'_le f (Finset.mem_univ s); dsimp only [f] at hle
          linarith [min_le_left gap (plant.maxDemand n - ∑ u ∈ plant.subperiod n, x.hydrogen u)]
        · exact hlp'.1 t s, hlp'.2.1, hlp'.2.2⟩⟩
  have hprof_le : profit plant x' z ≤ profit plant x z := hmax hfeas'
  linarith [hprof_le, profit_update_hydrogen plant x z τ ε, mul_pos hε_pos plant.hydrogenPrice_pos]
/-- Global `HYP-L` exactness on `plant.subperiod n` under non-binding sub-period demand. -/
theorem isLinearExactOn_of_demand_lt [Finite S] [Nonempty S] {n : N}
    (hopt : IsHypLOptimal plant curve x onPower z)
    (hlt : ∑ t ∈ plant.subperiod n, x.hydrogen t < plant.maxDemand n) :
    IsLinearExactOn curve x z onPower (plant.subperiod n) :=
  isLinearExactOn_of_demand_lt_fixedMode hopt.to_fixedMode hlt
/-- Global exactness of `HYP-L` when hydrogen demand is strictly non-binding in every sub-period. -/
theorem isLinearExact_of_forall_demand_lt [Finite S] [Nonempty S]
    (hopt : IsHypLOptimal plant curve x onPower z)
    (hlt : ∀ n : N, ∑ t ∈ plant.subperiod n, x.hydrogen t < plant.maxDemand n) :
    IsLinearExact curve x z onPower := by
  rw [isLinearExact_iff]; intro t; obtain ⟨n, hn⟩ := plant.subperiod_cover t
  exact (isLinearExactOn_iff.mp (isLinearExactOn_of_demand_lt hopt (hlt n))) t hn
/-- Fixed-mode `HYP-L` exactness under positive slopes, positive prices, and interior power. -/
theorem isLinearExactOn_of_pos_price_of_minPower_lt_fixedMode [Finite S] [Nonempty S] {n : N}
    (hopt : IsHypLOptimalFixedMode plant curve z x onPower) (hslope : ∀ s : S, 0 < curve.slope s)
    (hprice : ∀ t ∈ plant.subperiod n, 0 < plant.powerPrice t)
    (hmin : ∀ t ∈ plant.subperiod n, z.on t = 1 → plant.minPower < onPower t) :
    IsLinearExactOn curve x z onPower (plant.subperiod n) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  rw [isHypLOptimalFixedMode_iff, mem_hypLFixedModeFeasibleSet_iff] at hopt
  rcases hopt with ⟨⟨hx, hz, hlp⟩, hmax⟩; dsimp only at hx hz hlp
  rw [isLinearExactOn_iff]; intro τ hτ; by_contra hnot
  rcases (Optimization.isBinary_iff _).mp ((isModeFeasible_iff.mp hz).2.2.2.2.2 τ).1 with hon0 | h1
  · exact hnot (isLinearExactAt_of_on_eq_zero hx hlp hon0).2.2.2
  have hlp' := isHypLFeasible_iff.mp hlp
  have hx' := isPlantFeasible_iff.mp hx; have hz' := isModeFeasible_iff.mp hz
  let g (s : S) := (curve.slope s * onPower τ + curve.intercept s * z.on τ - x.hydrogen τ) /
    curve.slope s
  let slack : ℝ := Finset.univ.inf' Finset.univ_nonempty g
  have hslack_pos : 0 < slack := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun s _ ↦
    div_pos (sub_pos.mpr (lt_of_le_of_ne (hlp'.1 τ s) fun h ↦
      hnot (isLinearExactAt_iff.mpr ⟨s, h⟩))) (hslope s)
  let ε : ℝ := min slack (onPower τ - plant.minPower)
  have hε_pos : 0 < ε := lt_min hslack_pos (sub_pos.mpr (hmin τ hτ h1))
  have hsb0 : z.sb τ = 0 := (hz.off_and_sb_eq_zero_of_on h1).2
  have helec : x.elecPower τ = onPower τ := by
    have h := hlp'.2.2 τ; rwa [hsb0, mul_zero, add_zero] at h
  have hbounds := hlp'.2.1 τ; rw [h1, mul_one, mul_one] at hbounds
  let x_pert : PlantDispatch T := ⟨fun t ↦ if t = τ then x.gridPower t - -ε else x.gridPower t,
    fun t ↦ if t = τ then x.elecPower t + -ε else x.elecPower t, x.hydrogen⟩
  let p_pert : Fin T → ℝ := fun t ↦ if t = τ then onPower t - ε else onPower t
  have hfeas' : (x_pert, p_pert) ∈ hypLFixedModeFeasibleSet plant curve z :=
    mem_hypLFixedModeFeasibleSet_iff.mpr
      ⟨isPlantFeasible_iff.mpr ⟨fun t ↦ by dsimp only [x_pert]; split_ifs <;> linarith [hx'.1 t],
        fun t ↦ by dsimp only [x_pert]; split_ifs <;> linarith [hx'.2.1 t], hx'.2.2.1, hx'.2.2.2⟩,
      isModeFeasible_iff.mpr ⟨hz'.1,
        fun t ↦ by dsimp only [x_pert]; split_ifs <;> linarith [hz'.2.1 t], fun t ↦ by
          dsimp only [x_pert]; split_ifs with ht
          · subst ht; rw [helec, h1, hsb0, mul_one, mul_zero, add_zero]
            linarith [min_le_right slack (onPower t - plant.minPower)]
          · exact hz'.2.2.1 t, hz'.2.2.2.1, hz'.2.2.2.2.1, hz'.2.2.2.2.2⟩,
      isHypLFeasible_iff.mpr ⟨fun t s ↦ by
        dsimp only [x_pert, p_pert]; split_ifs with ht
        · subst ht; linarith [(le_div_iff₀ (hslope s)).mp ((min_le_left slack
            (onPower t - plant.minPower)).trans (Finset.inf'_le g (Finset.mem_univ s)))]
        · exact hlp'.1 t s, fun t ↦ by
        dsimp only [p_pert]; split_ifs with ht
        · subst ht; rw [h1, mul_one, mul_one]
          exact ⟨by linarith [min_le_right slack (onPower t - plant.minPower)], by linarith⟩
        · exact hlp'.2.1 t,
        fun t ↦ by dsimp only [x_pert, p_pert]; split_ifs <;> linarith [hlp'.2.2 t]⟩⟩
  have hprof_le : profit plant x_pert z ≤ profit plant x z := hmax hfeas'
  linarith [hprof_le, profit_shift_grid_elec plant x z τ (-ε), mul_pos hε_pos (hprice τ hτ)]
/-- Global `IsHypLOptimal` positive-price exactness under strictly positive segment slopes. -/
theorem isLinearExactOn_of_pos_price_of_minPower_lt [Finite S] [Nonempty S] {n : N}
    (hopt : IsHypLOptimal plant curve x onPower z) (hslope : ∀ s : S, 0 < curve.slope s)
    (hprice : ∀ t ∈ plant.subperiod n, 0 < plant.powerPrice t)
    (hmin : ∀ t ∈ plant.subperiod n, z.on t = 1 → plant.minPower < onPower t) :
    IsLinearExactOn curve x z onPower (plant.subperiod n) :=
  isLinearExactOn_of_pos_price_of_minPower_lt_fixedMode hopt.to_fixedMode hslope hprice hmin

/-- Segment domains `[curve.minLoad s, curve.maxLoad s]` lie in `[plant.minPower, plant.maxPower]`.
-/
def PiecewiseCurve.HasOrderedDomains (plant : HybridPlant T N) (curve : PiecewiseCurve S) : Prop :=
  ∀ s : S, plant.minPower ≤ curve.minLoad s ∧ curve.maxLoad s ≤ plant.maxPower
lemma PiecewiseCurve.hasOrderedDomains_def (p : HybridPlant T N) (c : PiecewiseCurve S) :
    c.HasOrderedDomains p = ∀ s : S, p.minPower ≤ c.minLoad s ∧ c.maxLoad s ≤ p.maxPower := by rfl
@[simp, grind =] lemma PiecewiseCurve.hasOrderedDomains_iff {p : HybridPlant T N}
    {c : PiecewiseCurve S} :
    c.HasOrderedDomains p ↔ ∀ s : S, p.minPower ≤ c.minLoad s ∧ c.maxLoad s ≤ p.maxPower := by rfl
/-- Concave upper-envelope property: `curve.evalAt s p ≤ curve.evalAt s' p` on segment `s`. -/
def PiecewiseCurve.IsUpperEnvelope (curve : PiecewiseCurve S) : Prop := ∀ (s s' : S) (p : ℝ),
  curve.minLoad s ≤ p → p ≤ curve.maxLoad s → curve.evalAt s p ≤ curve.evalAt s' p
lemma PiecewiseCurve.isUpperEnvelope_def (c : PiecewiseCurve S) : c.IsUpperEnvelope =
    ∀ (s s' : S) (p : ℝ), c.minLoad s ≤ p → p ≤ c.maxLoad s → c.evalAt s p ≤ c.evalAt s' p := by rfl
@[simp, grind =] lemma PiecewiseCurve.isUpperEnvelope_iff {c : PiecewiseCurve S} :
    c.IsUpperEnvelope ↔ ∀ (s s' : S) (p : ℝ),
      c.minLoad s ≤ p → p ≤ c.maxLoad s → c.evalAt s p ≤ c.evalAt s' p := by rfl
/-- Every `p ∈ [plant.minPower, plant.maxPower]` lies in a segment attaining the minimum line. -/
def PiecewiseCurve.CoversLoadRange (plant : HybridPlant T N) (curve : PiecewiseCurve S) : Prop :=
  ∀ p : ℝ, plant.minPower ≤ p → p ≤ plant.maxPower →
    ∃ s : S, curve.minLoad s ≤ p ∧ p ≤ curve.maxLoad s ∧ ∀ s', curve.evalAt s p ≤ curve.evalAt s' p
lemma PiecewiseCurve.coversLoadRange_def (p : HybridPlant T N) (c : PiecewiseCurve S) :
    c.CoversLoadRange p = ∀ u : ℝ, p.minPower ≤ u → u ≤ p.maxPower →
      ∃ s : S, c.minLoad s ≤ u ∧ u ≤ c.maxLoad s ∧ ∀ s' : S, c.evalAt s u ≤ c.evalAt s' u := by rfl
@[simp, grind =] lemma PiecewiseCurve.coversLoadRange_iff {p : HybridPlant T N}
    {c : PiecewiseCurve S} : c.CoversLoadRange p ↔ ∀ u : ℝ, p.minPower ≤ u → u ≤ p.maxPower →
      ∃ s : S, c.minLoad s ≤ u ∧ u ≤ c.maxLoad s ∧ ∀ s' : S, c.evalAt s u ≤ c.evalAt s' u := by rfl

/-- Feasible `HYP-MIL` schedules project to feasible `HYP-L` schedules under `HasOrderedDomains`
and `IsUpperEnvelope`. -/
theorem hypMil_to_hypL_feasible [Fintype S] (hdom : curve.HasOrderedDomains plant)
    (henv : curve.IsUpperEnvelope) (hfeas : (x, w, z) ∈ hypMilFeasibleSet plant curve) :
    (x, fun t ↦ ∑ s : S, w.segPower s t, z) ∈ hypLFeasibleSet plant curve := by
  classical
  rw [mem_hypMilFeasibleSet_iff] at hfeas; rcases hfeas with ⟨hx, hz, hmil⟩
  dsimp only at hx hz hmil
  have hmil' := isHypMilFeasible_iff.mp hmil; have hz' := isModeFeasible_iff.mp hz
  have hdom' := PiecewiseCurve.hasOrderedDomains_iff.mp hdom
  have henv' := PiecewiseCurve.isUpperEnvelope_iff.mp henv
  have hon_step : ∀ (t : Fin T), z.on t = 1 → ∃ s₀ : S,
      (∑ s : S, w.segPower s t) = w.segPower s₀ t ∧ x.hydrogen t = curve.evalAt s₀ (w.segPower s₀ t)
        ∧ curve.minLoad s₀ ≤ w.segPower s₀ t ∧ w.segPower s₀ t ≤ curve.maxLoad s₀ := fun t hon1 ↦ by
    obtain ⟨s₀, hs₀, huniq⟩ := hmil.existsUnique_segActive_eq_one hon1
    have hact0 : ∀ s ≠ s₀, w.segActive s t = 0 := fun s hs ↦
      (hmil'.2.2.2.2 t s).eq_zero_of_ne_one fun h1 ↦ hs (huniq s h1)
    have hpow0 : ∀ s ≠ s₀, w.segPower s t = 0 := fun s hs ↦ by
      have hb := hmil'.2.1 t s; rw [hact0 s hs, mul_zero, mul_zero] at hb
      exact le_antisymm hb.2 hb.1
    have hb₀ := hmil'.2.1 t s₀; rw [hs₀, mul_one, mul_one] at hb₀
    refine ⟨s₀, sum_univ_eq_single s₀ _ hpow0, ?_, hb₀⟩
    rw [hmil'.1 t, sum_univ_eq_single s₀ _ (fun s hs ↦ by simp [hpow0 s hs, hact0 s hs]), hs₀,
      mul_one, PiecewiseCurve.evalAt_apply]
  refine mem_hypLFeasibleSet_iff.mpr ⟨hx, hz, isHypLFeasible_iff.mpr
    ⟨fun t s' ↦ ?_, fun t ↦ ?_, fun t ↦ by dsimp only; linarith [hmil'.2.2.2.1 t]⟩⟩
  · dsimp only; rcases (Optimization.isBinary_iff _).mp (hz'.2.2.2.2.2 t).1 with hon0 | hon1
    · rcases hmil.eq_zero_of_on_eq_zero hon0 with ⟨_, hpow0, hhyd0⟩; simp [hhyd0, hpow0, hon0]
    · obtain ⟨s₀, hsum, hhyd, hlo, hhi⟩ := hon_step t hon1
      rw [hhyd, hsum, hon1, mul_one, ← PiecewiseCurve.evalAt_apply]
      exact henv' s₀ s' (w.segPower s₀ t) hlo hhi
  · dsimp only; rcases (Optimization.isBinary_iff _).mp (hz'.2.2.2.2.2 t).1 with hon0 | hon1
    · rcases hmil.eq_zero_of_on_eq_zero hon0 with ⟨_, hpow0, _⟩; simp [hpow0, hon0]
    · obtain ⟨s₀, hsum, _, hlo, hhi⟩ := hon_step t hon1
      rw [hsum, hon1, mul_one, mul_one]; exact ⟨(hdom' s₀).1.trans hlo, hhi.trans (hdom' s₀).2⟩

/-- Globally exact `HYP-L` feasible schedules lift to `HYP-MIL` feasible schedules under
`CoversLoadRange`. -/
theorem hypL_exact_to_hypMil_feasible [Fintype S] (hcov : curve.CoversLoadRange plant)
    (hfeas : (x, onPower, z) ∈ hypLFeasibleSet plant curve)
    (hexact : IsLinearExact curve x z onPower) :
    ∃ w : PwlDispatch S T, (x, w, z) ∈ hypMilFeasibleSet plant curve := by
  classical
  rw [mem_hypLFeasibleSet_iff] at hfeas; rcases hfeas with ⟨hx, hz, hlp⟩
  dsimp only at hx hz hlp
  have hlp' := isHypLFeasible_iff.mp hlp; have hz' := isModeFeasible_iff.mp hz
  have hcov' := PiecewiseCurve.coversLoadRange_iff.mp hcov
  have hseg_ex : ∀ (t : Fin T), z.on t = 1 → ∃ s, curve.minLoad s ≤ onPower t ∧
      onPower t ≤ curve.maxLoad s ∧ ∀ s', curve.evalAt s (onPower t) ≤ curve.evalAt s' (onPower t)
      := fun t hon1 ↦ by
    have hb := hlp'.2.1 t; rw [hon1, mul_one, mul_one] at hb; exact hcov' (onPower t) hb.1 hb.2
  have hoff0 : ∀ t, z.on t ≠ 1 → z.on t = 0 ∧ onPower t = 0 ∧ x.hydrogen t = 0 := fun t hne ↦ by
    obtain ⟨s₁, _⟩ := isLinearExactAt_iff.mp ((isLinearExact_iff.mp hexact) t)
    have : Nonempty S := ⟨s₁⟩
    have h0 := isLinearExactAt_of_on_eq_zero hx hlp ((hz'.2.2.2.2.2 t).1.eq_zero_of_ne_one hne)
    exact ⟨h0.1, h0.2.1, h0.2.2.1⟩
  let pick (t : Fin T) (h : z.on t = 1) : S := (hseg_ex t h).choose
  let w' : PwlDispatch S T :=
    ⟨fun s t ↦ if h : z.on t = 1 then (if s = pick t h then onPower t else 0) else 0,
     fun s t ↦ if h : z.on t = 1 then (if s = pick t h then 1 else 0) else 0⟩
  refine ⟨w', mem_hypMilFeasibleSet_iff.mpr ⟨hx, hz,
    isHypMilFeasible_iff.mpr ⟨fun t ↦ ?_, fun t s ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t s ↦ ?_⟩⟩⟩
  · dsimp only [w']; split_ifs with hon1
    · let s₀ := pick t hon1; have hs₀ := (hseg_ex t hon1).choose_spec
      obtain ⟨s₁, hs₁⟩ := isLinearExactAt_iff.mp ((isLinearExact_iff.mp hexact) t)
      have hhyd : x.hydrogen t = curve.slope s₀ * onPower t + curve.intercept s₀ := by
        have h1 := hlp'.1 t s₀; have h2 := hs₀.2.2 s₁
        rw [PiecewiseCurve.evalAt_apply, PiecewiseCurve.evalAt_apply] at h2
        rw [hon1, mul_one] at h1 hs₁; linarith
      rw [sum_univ_eq_single s₀ _ (fun s hs ↦ by simp [s₀, hs])]; simp [s₀, hhyd]
    · simp [(hoff0 t hon1).2.2]
  · dsimp only [w']; split_ifs with hon1 hs
    · subst hs; have hs₀ := (hseg_ex t hon1).choose_spec
      simp only [mul_one]; exact ⟨hs₀.1, hs₀.2.1⟩
    · simp
    · simp
  · dsimp only [w']; split_ifs with hon1
    · rw [sum_univ_eq_single (pick t hon1) _ (fun s hs ↦ by simp [hs])]; simp [hon1]
    · simp [(hoff0 t hon1).1]
  · dsimp only [w']; split_ifs with hon1
    · rw [sum_univ_eq_single (pick t hon1) _ (fun s hs ↦ by simp [hs])]
      simp only [↓reduceIte]; linarith [hlp'.2.2 t]
    · simp only [Finset.sum_const_zero, add_zero]; linarith [hlp'.2.2 t, (hoff0 t hon1).2.1]
  · dsimp only [w']; split_ifs <;> simp
/-- Globally exact `HYP-L` optima lift to global `HYP-MIL` optima with identical `(x, z)`. -/
theorem isHypMilOptimal_of_isHypLOptimal_of_isLinearExact [Fintype S]
    (hdom : curve.HasOrderedDomains plant) (henv : curve.IsUpperEnvelope)
    (hcov : curve.CoversLoadRange plant) (hopt : IsHypLOptimal plant curve x onPower z)
    (hexact : IsLinearExact curve x z onPower) :
    ∃ w : PwlDispatch S T, IsHypMilOptimal plant curve x w z := by
  rw [isHypLOptimal_iff] at hopt
  obtain ⟨w', hw'⟩ := hypL_exact_to_hypMil_feasible hcov hopt.1 hexact
  exact ⟨w', isHypMilOptimal_iff.mpr ⟨hw', fun u hu ↦
    @hopt.2 (u.1, fun t ↦ ∑ s : S, u.2.1.segPower s t, u.2.2)
      (hypMil_to_hypL_feasible hdom henv hu)⟩⟩
end PiecewiseLinear

/-- Concrete two-hour hybrid power plant over `[3 / 20, 1]` instantiating the domain predicates. -/
noncomputable def twoSegmentPlant : HybridPlant 2 Unit :=
  ⟨fun _ ↦ Finset.univ, fun _ _ h ↦ absurd (Subsingleton.elim _ _) h,
    fun _ ↦ ⟨(), Finset.mem_univ _⟩, fun t ↦ if t = 0 then 4 / 5 else 3 / 5,
    fun t ↦ if t = 0 then 50 else 40, 30, by norm_num, 5, fun _ ↦ 25, 1 / 100, 3 / 20, 1⟩
@[simp, grind =] lemma twoSegmentPlant_minPower : twoSegmentPlant.minPower = 3 / 20 := by rfl
@[simp, grind =] lemma twoSegmentPlant_maxPower : twoSegmentPlant.maxPower = 1 := by rfl
/-- Concrete two-segment curve on `[3 / 20, 1]` interpolating `-4 p^2 + 24 p - 1` at `3/20, 1/2, 1`.
-/
noncomputable def twoSegmentCurve : PiecewiseCurve (Fin 2) :=
  ⟨fun s ↦ if s = 0 then 107 / 5 else 18, fun s ↦ if s = 0 then -7 / 10 else 1,
    fun s ↦ if s = 0 then 3 / 20 else 1 / 2, fun s ↦ if s = 0 then 1 / 2 else 1⟩
@[simp, grind =] lemma twoSegmentCurve_slope (s : Fin 2) :
    twoSegmentCurve.slope s = if s = 0 then 107 / 5 else 18 := by rfl
@[simp, grind =] lemma twoSegmentCurve_intercept (s : Fin 2) :
    twoSegmentCurve.intercept s = if s = 0 then -7 / 10 else 1 := by rfl
@[simp, grind =] lemma twoSegmentCurve_minLoad (s : Fin 2) :
    twoSegmentCurve.minLoad s = if s = 0 then 3 / 20 else 1 / 2 := by rfl
@[simp, grind =] lemma twoSegmentCurve_maxLoad (s : Fin 2) :
    twoSegmentCurve.maxLoad s = if s = 0 then 1 / 2 else 1 := by rfl
/-- Both segment domains of `twoSegmentCurve` lie within `[3 / 20, 1]`. -/
theorem twoSegmentCurve_hasOrderedDomains : twoSegmentCurve.HasOrderedDomains twoSegmentPlant := by
  rw [PiecewiseCurve.hasOrderedDomains_iff, twoSegmentPlant_minPower, twoSegmentPlant_maxPower,
    Fin.forall_fin_two]; norm_num
/-- `twoSegmentCurve` satisfies the concave upper-envelope property across `Fin 2`. -/
theorem twoSegmentCurve_isUpperEnvelope : twoSegmentCurve.IsUpperEnvelope := by
  rw [PiecewiseCurve.isUpperEnvelope_iff, Fin.forall_fin_two]
  refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> refine ⟨?_, ?_⟩ <;>
    intro p hlo hhi <;> norm_num at hlo hhi ⊢ <;> linarith
/-- `twoSegmentCurve` covers the entire active load range `[3 / 20, 1]` of `twoSegmentPlant`. -/
theorem twoSegmentCurve_coversLoadRange : twoSegmentCurve.CoversLoadRange twoSegmentPlant := by
  rw [PiecewiseCurve.coversLoadRange_iff, twoSegmentPlant_minPower, twoSegmentPlant_maxPower]
  have henv := PiecewiseCurve.isUpperEnvelope_iff.mp twoSegmentCurve_isUpperEnvelope
  intro p hlo hhi; by_cases hp : p ≤ 1 / 2
  · exact ⟨0, by norm_num; exact hlo, by norm_num; exact hp,
      fun s' ↦ henv 0 s' p (by norm_num; exact hlo) (by norm_num; exact hp)⟩
  · have hp' : 1 / 2 ≤ p := le_of_not_ge hp
    exact ⟨1, by norm_num; exact hp', by norm_num; exact hhi,
      fun s' ↦ henv 1 s' p (by norm_num; exact hp') (by norm_num; exact hhi)⟩

end Papers.arxiv_2306_10951
