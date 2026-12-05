module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Eterović, Adele Padgett, "Some
   equations involving the gamma function", arXiv:2310.01658, https://arxiv.org/abs/2310.01658,
   DOI: https://doi.org/10.1090/tran/9361. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.GammaQuadrant.StirlingMonotonicity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

import PaperLib.Analysis.SpecialFunctions.Polygamma
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Constant-Modulus Curves and Log-Gamma Biholomorphism in the Upper-Right Quadrant

Formalization of Proposition 2.5, Lemma 2.6, and Lemma 2.7 (together with the global
biholomorphicity of `TauCeti.logGamma` on `Complex.gammaQuadrant`) of Sebastian Eterović and
Adele Padgett, *Some equations involving the gamma function*, `arXiv:2310.01658`
(`transAMS.tex`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.01658».gammaModMinRe`, `Papers.«arxiv-2310.01658».gammaModCurve`: exact
  threshold `x_min(r) ≥ α` and constant-modulus curve `y_r(x)` with `‖Γ(x + i y_r(x))‖ = r`.
- `Papers.«arxiv-2310.01658».not_exists_norm_Gamma_eq_of_le_gammaModMinRe`: refutation showing
  `y_r(x)` cannot exist on `(α, x_min(r)]` when `r > Γ(α)`.
- `Papers.«arxiv-2310.01658».logGammaHomeomorph`, `Papers.«arxiv-2310.01658».logGammaInv`: open
  partial homeomorphism and holomorphic inverse of `TauCeti.logGamma` on `Complex.gammaQuadrant`.
- `Papers.«arxiv-2310.01658».gammaPhase`,
  `Papers.«arxiv-2310.01658».real_digamma_div_lt_deriv_gammaModCurve`,
  `Papers.«arxiv-2310.01658».real_digamma_sq_div_lt_deriv_gammaPhase`: repaired slope and phase-rate
  lower bounds along `C_r`.

## Source correspondence

- Proposition 2.5 (`\label{ConstModulusCurves}`): `gammaModCurve`,
  `norm_Gamma_eq_iff_gammaModCurve`.
- Lemma 2.6 (`\label{Limity'toInfty}`): `real_digamma_div_lt_deriv_gammaModCurve`,
  `tendsto_deriv_gammaModCurve_atTop`, `tendsto_gammaModCurve_atTop`.
- Lemma 2.7 (`\label{ArgRateOfChange}`): `real_digamma_sq_div_lt_deriv_gammaPhase`,
  `tendsto_deriv_gammaPhase_atTop`, `tendsto_gammaPhase_atTop`.

## Formalization notes

- Proposition 2.5 requires `x > gammaModMinRe r` rather than `x > α` whenever `r > Γ(α)`
  (see `not_exists_norm_Gamma_eq_of_le_gammaModMinRe` and `README.md#formalization-notes`).
- Lemmas 2.6 and 2.7 require repaired digamma-based lower bounds (counterexamples to the printed
  constants appear in `StarBounds.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_01658

open Complex Filter Set Topology
open scoped Real

private theorem nonpole_of_re_pos {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
  intro h
  have hr := congrArg Complex.re h
  simp only [neg_re, natCast_re] at hr
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma re_gt_of_mem {z : ℂ} (hz : z ∈ gammaQuadrant) : Real.gammaMinPos < z.re :=
  (mem_gammaQuadrant_iff.mp hz).1

private lemma im_pos_of_mem {z : ℂ} (hz : z ∈ gammaQuadrant) : 0 < z.im :=
  (mem_gammaQuadrant_iff.mp hz).2


section ConstantModulusAndBiholomorphicity

/-- For `r > Real.Gamma Real.gammaMinPos`, there is a unique `x > Real.gammaMinPos` with
`Real.Gamma x = r`. -/
theorem existsUnique_Gamma_eq_of_gt {r : ℝ} (hr : Real.Gamma Real.gammaMinPos < r) :
    ∃! x : ℝ, Real.gammaMinPos < x ∧ Real.Gamma x = r := by
  obtain ⟨B, hB⟩ := (Real.tendsto_Gamma_atTop.eventually_ge_atTop r).exists_forall_of_atTop
  have hcont : ContinuousOn Real.Gamma (Icc Real.gammaMinPos (max (Real.gammaMinPos + 1) B)) :=
    fun x hx ↦ (Real.differentiableAt_Gamma fun m ↦ by
      linarith [Real.gammaMinPos_pos, hx.1, Nat.cast_nonneg (α := ℝ) m]).continuousAt
      |>.continuousWithinAt
  obtain ⟨x, hxIcc, hxr⟩ := intermediate_value_Icc
    (by linarith [le_max_left (Real.gammaMinPos + 1) B]) hcont ⟨hr.le, hB _ (le_max_right _ _)⟩
  have hxgt : Real.gammaMinPos < x := lt_of_le_of_ne hxIcc.1 fun h ↦ by linarith [h ▸ hxr]
  exact ⟨x, ⟨hxgt, hxr⟩, fun x' ⟨hx'gt, hx'r⟩ ↦
    Real.strictMonoOn_Gamma_Ici_gammaMinPos.injOn hx'gt.le hxgt.le (hx'r.trans hxr.symm)⟩

/-- The exact left abscissa threshold `xMin r ≥ Real.gammaMinPos` for `C_r` in `Q_{α,0}`. -/
def gammaModMinRe (r : ℝ) : ℝ :=
  if h : Real.Gamma Real.gammaMinPos < r then Classical.choose (existsUnique_Gamma_eq_of_gt h)
  else Real.gammaMinPos

/-- Definitional unfolding of `gammaModMinRe`. -/
theorem gammaModMinRe_def (r : ℝ) :
    gammaModMinRe r = if h : Real.Gamma Real.gammaMinPos < r then
      Classical.choose (existsUnique_Gamma_eq_of_gt h) else Real.gammaMinPos := (rfl)

/-- `Real.gammaMinPos ≤ gammaModMinRe r` for every `r : ℝ`. -/
theorem gammaMinPos_le_gammaModMinRe (r : ℝ) : Real.gammaMinPos ≤ gammaModMinRe r := by
  rw [gammaModMinRe_def]; split_ifs with h
  · exact (Classical.choose_spec (existsUnique_Gamma_eq_of_gt h)).1.1.le
  · exact le_rfl

/-- When `r ≤ Real.Gamma Real.gammaMinPos`, `gammaModMinRe r = Real.gammaMinPos`. -/
theorem gammaModMinRe_eq_gammaMinPos {r : ℝ} (hr : r ≤ Real.Gamma Real.gammaMinPos) :
    gammaModMinRe r = Real.gammaMinPos := by
  rw [gammaModMinRe_def, dite_eq_right_iff.mpr fun h ↦ absurd hr (not_le.mpr h)]

/-- When `Real.Gamma Real.gammaMinPos < r`, `Real.gammaMinPos < gammaModMinRe r` and
`Real.Gamma (gammaModMinRe r) = r`. -/
theorem gammaModMinRe_spec {r : ℝ} (hr : Real.Gamma Real.gammaMinPos < r) :
    Real.gammaMinPos < gammaModMinRe r ∧ Real.Gamma (gammaModMinRe r) = r := by
  rw [gammaModMinRe_def, dite_eq_left_of_eq_true (eq_true hr)]
  exact (Classical.choose_spec (existsUnique_Gamma_eq_of_gt hr)).1

/-- For `x > gammaModMinRe r`, `r < Real.Gamma x`. -/
theorem lt_Real_Gamma_of_gammaModMinRe_lt {r x : ℝ} (hx : gammaModMinRe r < x) :
    r < Real.Gamma x := by
  by_cases h : Real.Gamma Real.gammaMinPos < r
  · obtain ⟨hgt, heq⟩ := gammaModMinRe_spec h
    rw [← heq]; exact Real.strictMonoOn_Gamma_Ici_gammaMinPos hgt.le (hgt.trans hx).le hx
  · rw [gammaModMinRe_eq_gammaMinPos (not_lt.mp h)] at hx
    exact (not_lt.mp h).trans_lt (Real.strictMonoOn_Gamma_Ici_gammaMinPos le_rfl hx.le hx)

/-- For `r > 0` and `x > gammaModMinRe r`, there is a unique `y > 0` with
`‖Complex.Gamma (x + y * I)‖ = r`. -/
theorem existsUnique_norm_Gamma_eq {r x : ℝ} (hr : 0 < r) (hx : gammaModMinRe r < x) :
    ∃! y : ℝ, 0 < y ∧ ‖Gamma ((x : ℂ) + (y : ℂ) * I)‖ = r := by
  have hxpos := Real.gammaMinPos_pos.trans ((gammaMinPos_le_gammaModMinRe r).trans_lt hx)
  obtain ⟨B, hB⟩ := ((tendsto_norm_Gamma_im_atTop x).eventually
    (Iio_mem_nhds hr)).exists_forall_of_atTop
  have hcont : ContinuousOn (fun y : ℝ ↦ ‖Gamma ((x : ℂ) + (y : ℂ) * I)‖) (Icc 0 (max 1 B)) :=
    fun y _ ↦ (hasDerivAt_norm_Gamma_im hxpos).continuousAt.continuousWithinAt
  have h0val : ‖Gamma ((x : ℂ) + (0 : ℝ) * I)‖ = Real.Gamma x := by
    simp [Gamma_ofReal, Real.norm_of_nonneg (Real.Gamma_pos_of_pos hxpos).le]
  obtain ⟨y, hyIcc, hyr⟩ := intermediate_value_Icc' (le_trans zero_le_one (le_max_left _ _)) hcont
    ⟨(hB _ (le_max_right _ _)).le, by rw [h0val]; exact (lt_Real_Gamma_of_gammaModMinRe_lt hx).le⟩
  have hypos : 0 < y := lt_of_le_of_ne hyIcc.1 fun h ↦ by
    dsimp only at hyr; rw [← h, h0val] at hyr; linarith [lt_Real_Gamma_of_gammaModMinRe_lt hx]
  exact ⟨y, ⟨hypos, hyr⟩, fun y' ⟨hy'pos, hy'r⟩ ↦
    (strictAntiOn_norm_Gamma_im hxpos).injOn hy'pos.le hypos.le (hy'r.trans hyr.symm)⟩

/-- The constant-modulus curve `y_r(x)`: for `r > 0` and `x > gammaModMinRe r`, the unique
`y > 0` satisfying `‖Complex.Gamma (x + y * I)‖ = r` (and `0` outside that domain). -/
def gammaModCurve (r x : ℝ) : ℝ :=
  if h : 0 < r ∧ gammaModMinRe r < x then Classical.choose (existsUnique_norm_Gamma_eq h.1 h.2)
  else 0

/-- Definitional unfolding of `gammaModCurve`. -/
theorem gammaModCurve_def (r x : ℝ) :
    gammaModCurve r x = if h : 0 < r ∧ gammaModMinRe r < x then
      Classical.choose (existsUnique_norm_Gamma_eq h.1 h.2) else 0 := (rfl)

/-- For `r > 0` and `x > gammaModMinRe r`, `gammaModCurve r x > 0`. -/
theorem gammaModCurve_pos {r x : ℝ} (hr : 0 < r) (hx : gammaModMinRe r < x) :
    0 < gammaModCurve r x := by
  rw [gammaModCurve_def, dite_eq_left_of_eq_true (eq_true ⟨hr, hx⟩)]
  exact (Classical.choose_spec (existsUnique_norm_Gamma_eq hr hx)).1.1

/-- For `r > 0` and `x > gammaModMinRe r`,
`‖Complex.Gamma (x + gammaModCurve r x * I)‖ = r`. -/
@[simp, grind =]
theorem norm_Gamma_gammaModCurve {r x : ℝ} (hr : 0 < r) (hx : gammaModMinRe r < x) :
    ‖Gamma ((x : ℂ) + (gammaModCurve r x : ℂ) * I)‖ = r := by
  rw [gammaModCurve_def, dite_eq_left_of_eq_true (eq_true ⟨hr, hx⟩)]
  exact (Classical.choose_spec (existsUnique_norm_Gamma_eq hr hx)).1.2

/-- Every point on `gammaModCurve r` over `x > gammaModMinRe r` lies in
`Complex.gammaQuadrant`. -/
theorem gammaModCurve_mem_gammaQuadrant {r x : ℝ} (hr : 0 < r) (hx : gammaModMinRe r < x) :
    (x : ℂ) + (gammaModCurve r x : ℂ) * I ∈ gammaQuadrant := by
  rw [mem_gammaQuadrant_iff]
  exact ⟨by simpa using (gammaMinPos_le_gammaModMinRe r).trans_lt hx,
    by simpa using gammaModCurve_pos hr hx⟩

/-- Exact characterization of constant-modulus level sets in `Complex.gammaQuadrant`. -/
theorem norm_Gamma_eq_iff_gammaModCurve {r x y : ℝ} (hr : 0 < r) (hx : Real.gammaMinPos < x)
    (hy : 0 < y) :
    ‖Gamma ((x : ℂ) + (y : ℂ) * I)‖ = r ↔ gammaModMinRe r < x ∧ y = gammaModCurve r x := by
  constructor
  · intro heq; have hxpos := Real.gammaMinPos_pos.trans hx
    have hlt_real : r < Real.Gamma x := by
      have h0 := strictAntiOn_norm_Gamma_im hxpos le_rfl hy.le hy
      simpa [Gamma_ofReal, Real.norm_of_nonneg (Real.Gamma_pos_of_pos hxpos).le, heq] using h0
    have hxmin : gammaModMinRe r < x := by
      by_cases h : Real.Gamma Real.gammaMinPos < r
      · obtain ⟨hgt, hG⟩ := gammaModMinRe_spec h
        exact (Real.strictMonoOn_Gamma_Ici_gammaMinPos.lt_iff_lt hgt.le hx.le).mp
          (hG.symm ▸ hlt_real)
      · rwa [gammaModMinRe_eq_gammaMinPos (not_lt.mp h)]
    refine ⟨hxmin, ?_⟩
    rw [gammaModCurve_def, dite_eq_left_of_eq_true (eq_true ⟨hr, hxmin⟩)]
    exact (Classical.choose_spec (existsUnique_norm_Gamma_eq hr hxmin)).2 y ⟨hy, heq⟩
  · rintro ⟨hxmin, rfl⟩; exact norm_Gamma_gammaModCurve hr hxmin

/-- Negative domain witness refuting the claim that `y_r(x)` exists for all `x > α`. -/
theorem not_exists_norm_Gamma_eq_of_le_gammaModMinRe {r x : ℝ}
    (hr : Real.Gamma Real.gammaMinPos < r) (hx0 : Real.gammaMinPos < x)
    (hx : x ≤ gammaModMinRe r) : ¬ ∃ y : ℝ, 0 < y ∧ ‖Gamma ((x : ℂ) + (y : ℂ) * I)‖ = r := by
  rintro ⟨y, hy, heq⟩
  linarith [((norm_Gamma_eq_iff_gammaModCurve
    ((Real.Gamma_pos_of_pos Real.gammaMinPos_pos).trans hr) hx0 hy).mp heq).1]

/-- For every `r > 0`, `gammaModCurve r` is strictly increasing on
`(gammaModMinRe r, ∞)`. -/
theorem strictMonoOn_gammaModCurve {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (gammaModCurve r) (Ioi (gammaModMinRe r)) := by
  intro x₁ hx₁ x₂ hx₂ hlt; by_contra hle
  have h1 := strictMonoOn_norm_Gamma_re (gammaModCurve_pos hr hx₁).ne'
    ((gammaMinPos_le_gammaModMinRe r).trans hx₁.le)
    (((gammaMinPos_le_gammaModMinRe r).trans hx₁.le).trans hlt.le) hlt
  have h2 := (strictAntiOn_norm_Gamma_im (Real.gammaMinPos_pos.trans
    ((gammaMinPos_le_gammaModMinRe r).trans_lt hx₂))).antitoneOn
    (gammaModCurve_pos hr hx₂).le (gammaModCurve_pos hr hx₁).le (not_lt.mp hle)
  dsimp only at h1 h2; rw [norm_Gamma_gammaModCurve hr hx₁] at h1
  rw [norm_Gamma_gammaModCurve hr hx₂] at h2; linarith

/-- For every `r > 0`, `gammaModCurve r x → +∞` as `x → +∞`. -/
theorem tendsto_gammaModCurve_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (gammaModCurve r) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M
  set M' : ℝ := max M 1; have hM' : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨X, hX⟩ := ((tendsto_norm_Gamma_re_atTop M').eventually_gt_atTop r).exists_forall_of_atTop
  refine ⟨max X (gammaModMinRe r + 1), fun x hx ↦ ?_⟩
  have hxmin : gammaModMinRe r < x := by linarith [le_max_right X (gammaModMinRe r + 1)]
  have hgt : ‖Gamma ((x : ℂ) + (gammaModCurve r x : ℂ) * I)‖ <
      ‖Gamma ((x : ℂ) + (M' : ℂ) * I)‖ := by
    rw [norm_Gamma_gammaModCurve hr hxmin]; exact hX x ((le_max_left _ _).trans hx)
  exact (le_max_left M 1).trans (((strictAntiOn_norm_Gamma_im (Real.gammaMinPos_pos.trans
    ((gammaMinPos_le_gammaModMinRe r).trans_lt hxmin))).lt_iff_gt
    (gammaModCurve_pos hr hxmin).le hM'.le).mp hgt).le

/-- The continuous phase `(TauCeti.logGamma (x + gammaModCurve r x * I)).im` along `C_r`.
-/
def gammaPhase (r x : ℝ) : ℝ := (TauCeti.logGamma ((x : ℂ) + (gammaModCurve r x : ℂ) * I)).im

/-- Definitional unfolding of `gammaPhase`. -/
theorem gammaPhase_def (r x : ℝ) :
    gammaPhase r x = (TauCeti.logGamma ((x : ℂ) + (gammaModCurve r x : ℂ) * I)).im := (rfl)

/-- Evaluation formula for `gammaPhase`. -/
@[simp, grind =]
theorem gammaPhase_apply (r x : ℝ) :
    gammaPhase r x = (TauCeti.logGamma ((x : ℂ) + (gammaModCurve r x : ℂ) * I)).im := (rfl)

/-- For every `r > 0`, `gammaPhase r` is strictly increasing on
`(gammaModMinRe r, ∞)`. -/
theorem strictMonoOn_gammaPhase {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (gammaPhase r) (Ioi (gammaModMinRe r)) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have hy₁ := gammaModCurve_pos hr hx₁; have hy₂ := gammaModCurve_pos hr hx₂
  have hx₁_pos := Real.gammaMinPos_pos.trans ((gammaMinPos_le_gammaModMinRe r).trans_lt hx₁)
  exact (strictMonoOn_im_logGamma_re hy₁ hx₁_pos (hx₁_pos.trans hlt) hlt).trans
    (strictMonoOn_im_logGamma_im ((gammaMinPos_le_gammaModMinRe r).trans hx₂.le) hy₁.le hy₂.le
      (strictMonoOn_gammaModCurve hr hx₁ hx₂ hlt))

/-- **Global injectivity of `TauCeti.logGamma` on `Q_{α,0}`**. -/
theorem injOn_logGamma_gammaQuadrant : InjOn TauCeti.logGamma gammaQuadrant := by
  intro z₁ hz₁ z₂ hz₂ heq
  have hr : 0 < ‖Gamma z₁‖ := norm_pos_iff.mpr (Gamma_ne_zero
    (nonpole_of_re_pos (Real.gammaMinPos_pos.trans (re_gt_of_mem hz₁))))
  have hr₂ : ‖Gamma z₂‖ = ‖Gamma z₁‖ := by
    rw [← TauCeti.exp_logGamma (gammaQuadrant_subset_slitPlane hz₁),
      ← TauCeti.exp_logGamma (gammaQuadrant_subset_slitPlane hz₂), heq]
  have h1 := (norm_Gamma_eq_iff_gammaModCurve hr (re_gt_of_mem hz₁)
    (im_pos_of_mem hz₁)).mp (by rw [re_add_im])
  have h2 := (norm_Gamma_eq_iff_gammaModCurve hr (re_gt_of_mem hz₂)
    (im_pos_of_mem hz₂)).mp (by rw [re_add_im, hr₂])
  have hre : z₁.re = z₂.re := (strictMonoOn_gammaPhase hr).injOn h1.1 h2.1
    (by rw [gammaPhase_apply, gammaPhase_apply, ← h1.2, ← h2.2, re_add_im, re_add_im, heq])
  exact Complex.ext hre (by rw [h1.2, h2.2, hre])

/-- The image `TauCeti.logGamma '' Complex.gammaQuadrant` is open in `ℂ`. -/
theorem isOpen_logGamma_image_gammaQuadrant : IsOpen (TauCeti.logGamma '' gammaQuadrant) := by
  rw [isOpen_iff_mem_nhds]; rintro w ⟨z, hz, rfl⟩
  have hslit := gammaQuadrant_subset_slitPlane hz
  have hsd : HasStrictDerivAt TauCeti.logGamma (digamma z) z := by
    rw [← TauCeti.deriv_logGamma hslit]
    exact (TauCeti.analyticOnNhd_logGamma z hslit).hasStrictDerivAt
  rw [← hsd.map_nhds_eq
    (digamma_ne_zero_of_re_pos_of_im_pos (Real.gammaMinPos_pos.trans (re_gt_of_mem hz))
      (im_pos_of_mem hz))]
  exact Filter.image_mem_map (isOpen_gammaQuadrant.mem_nhds hz)

/-- The global biholomorphic inverse of `TauCeti.logGamma` on `TauCeti.logGamma '' gammaQuadrant`.
-/
def logGammaInv : ℂ → ℂ := Function.invFunOn TauCeti.logGamma gammaQuadrant

/-- Definitional unfolding of `logGammaInv`. -/
theorem logGammaInv_def : logGammaInv = Function.invFunOn TauCeti.logGamma gammaQuadrant := (rfl)

/-- Left inverse property of `logGammaInv` on `Complex.gammaQuadrant`. -/
@[simp, grind =]
theorem logGammaInv_logGamma {z : ℂ} (hz : z ∈ gammaQuadrant) :
    logGammaInv (TauCeti.logGamma z) = z := injOn_logGamma_gammaQuadrant.leftInvOn_invFunOn hz

/-- `logGammaInv` maps `TauCeti.logGamma '' Complex.gammaQuadrant` into `gammaQuadrant`. -/
theorem logGammaInv_mem_gammaQuadrant {w : ℂ} (hw : w ∈ TauCeti.logGamma '' gammaQuadrant) :
    logGammaInv w ∈ gammaQuadrant := by rcases hw with ⟨z, hz, rfl⟩; rwa [logGammaInv_logGamma hz]

/-- Right inverse property of `logGammaInv` on `TauCeti.logGamma '' gammaQuadrant`. -/
@[simp, grind =]
theorem logGamma_logGammaInv {w : ℂ} (hw : w ∈ TauCeti.logGamma '' gammaQuadrant) :
    TauCeti.logGamma (logGammaInv w) = w := by
  rcases hw with ⟨z, hz, rfl⟩; rw [logGammaInv_logGamma hz]

/-- Exact strict complex derivative of `logGammaInv`: `(L⁻¹)'(w) = (digamma (L⁻¹ w))⁻¹`. -/
theorem hasStrictDerivAt_logGammaInv {w : ℂ} (hw : w ∈ TauCeti.logGamma '' gammaQuadrant) :
    HasStrictDerivAt logGammaInv (digamma (logGammaInv w))⁻¹ w := by
  rcases hw with ⟨z, hz, rfl⟩; rw [logGammaInv_logGamma hz]
  have hslit := gammaQuadrant_subset_slitPlane hz
  have hsd : HasStrictDerivAt TauCeti.logGamma (digamma z) z := by
    rw [← TauCeti.deriv_logGamma hslit]
    exact (TauCeti.analyticOnNhd_logGamma z hslit).hasStrictDerivAt
  refine hsd.to_local_left_inverse
    (digamma_ne_zero_of_re_pos_of_im_pos (Real.gammaMinPos_pos.trans (re_gt_of_mem hz))
      (im_pos_of_mem hz)) ?_
  filter_upwards [isOpen_gammaQuadrant.mem_nhds hz] with ζ hζ; exact logGammaInv_logGamma hζ

/-- `logGammaInv` is complex analytic on `TauCeti.logGamma '' Complex.gammaQuadrant`. -/
theorem analyticOnNhd_logGammaInv :
    AnalyticOnNhd ℂ logGammaInv (TauCeti.logGamma '' gammaQuadrant) := by
  rintro w ⟨z, hz, rfl⟩
  have hslit := gammaQuadrant_subset_slitPlane hz
  have han : AnalyticAt ℂ TauCeti.logGamma z := TauCeti.analyticOnNhd_logGamma z hslit
  have hne : deriv TauCeti.logGamma z ≠ 0 := by
    rw [TauCeti.deriv_logGamma hslit]
    exact digamma_ne_zero_of_re_pos_of_im_pos (Real.gammaMinPos_pos.trans (re_gt_of_mem hz))
      (im_pos_of_mem hz)
  let r := han.hasStrictDerivAt.localInverse TauCeti.logGamma (deriv TauCeti.logGamma z) z hne
  have hran : AnalyticAt ℂ r (TauCeti.logGamma z) := han.analyticAt_localInverse hne
  have hrval : r (TauCeti.logGamma z) = z := HasStrictFDerivAt.localInverse_apply_image ..
  refine hran.congr ?_
  filter_upwards [hran.continuousAt.eventually
      (by rw [hrval]; exact isOpen_gammaQuadrant.mem_nhds hz),
    HasStrictDerivAt.eventually_right_inverse ..] with u hu hiu
  exact (logGammaInv_logGamma hu).symm.trans (congrArg logGammaInv hiu)

/-- The global open partial homeomorphism induced by `TauCeti.logGamma` on `Complex.gammaQuadrant`.
-/
def logGammaHomeomorph : OpenPartialHomeomorph ℂ ℂ where
  toFun := TauCeti.logGamma
  invFun := logGammaInv
  source := gammaQuadrant
  target := TauCeti.logGamma '' gammaQuadrant
  map_source' := fun _ hz ↦ ⟨_, hz, rfl⟩
  map_target' := fun _ hw ↦ logGammaInv_mem_gammaQuadrant hw
  left_inv' := fun _ hz ↦ logGammaInv_logGamma hz
  right_inv' := fun _ hw ↦ logGamma_logGammaInv hw
  open_source := isOpen_gammaQuadrant
  open_target := isOpen_logGamma_image_gammaQuadrant
  continuousOn_toFun := TauCeti.differentiableOn_logGamma.continuousOn.mono
    gammaQuadrant_subset_slitPlane
  continuousOn_invFun := fun _ hw ↦
    (hasStrictDerivAt_logGammaInv hw).hasDerivAt.continuousAt.continuousWithinAt

/-- Evaluation of `logGammaHomeomorph`. -/
@[simp, grind =]
theorem logGammaHomeomorph_apply (z : ℂ) : logGammaHomeomorph z = TauCeti.logGamma z := by
  unfold logGammaHomeomorph; rfl

/-- Evaluation of `logGammaHomeomorph.symm`. -/
@[simp, grind =]
theorem logGammaHomeomorph_symm_apply (w : ℂ) : logGammaHomeomorph.symm w = logGammaInv w := by
  unfold logGammaHomeomorph; rfl

end ConstantModulusAndBiholomorphicity

private lemma mem_gammaModCurve_of_mem {z : ℂ} (hz : z ∈ gammaQuadrant) :
    gammaModMinRe ‖Gamma z‖ < z.re ∧ z.im = gammaModCurve ‖Gamma z‖ z.re :=
  (norm_Gamma_eq_iff_gammaModCurve (norm_Gamma_pos_of_mem hz) (re_gt_of_mem hz)
    (im_pos_of_mem hz)).mp (by rw [re_add_im])

private lemma hasStrictDerivAt_logGamma_of_mem {z : ℂ} (hz : z ∈ gammaQuadrant) :
    HasStrictDerivAt TauCeti.logGamma (digamma z) z := by
  have hslit := gammaQuadrant_subset_slitPlane hz
  rw [← TauCeti.deriv_logGamma hslit]
  exact (TauCeti.analyticOnNhd_logGamma z hslit).hasStrictDerivAt

private lemma continuousOn_digamma_gammaQuadrant : ContinuousOn digamma gammaQuadrant := by
  intro z hz; have hslit := gammaQuadrant_subset_slitPlane hz
  have hd : DifferentiableAt ℂ digamma z := by
    refine (TauCeti.analyticOnNhd_logGamma z hslit).deriv.differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_slitPlane.mem_nhds hslit] with ζ hζ
    exact (TauCeti.deriv_logGamma hζ).symm
  exact hd.continuousAt.continuousWithinAt

private lemma contDiffOn_one_of_hasStrictDerivAt {f f' : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hd : ∀ x ∈ s, HasStrictDerivAt f (f' x) x) (hc : ContinuousOn f' s) :
    ContDiffOn ℝ 1 f s := by
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
  exact ⟨fun x hx ↦ (hd x hx).hasDerivAt.differentiableAt.differentiableWithinAt, by simp,
    contDiffOn_zero.mpr (hc.congr fun x hx ↦ (hd x hx).hasDerivAt.deriv)⟩

private lemma re_logGamma_lt_log_iff {z : ℂ} (hz : z ∈ gammaQuadrant) {R : ℝ} (hR : 0 < R) :
    (TauCeti.logGamma z).re < Real.log R ↔ ‖Gamma z‖ < R := by
  rw [TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane hz),
    Real.log_lt_log_iff (norm_Gamma_pos_of_mem hz) hR]

private lemma re_logGamma_le_log_iff {z : ℂ} (hz : z ∈ gammaQuadrant) {R : ℝ} (hR : 0 < R) :
    (TauCeti.logGamma z).re ≤ Real.log R ↔ ‖Gamma z‖ ≤ R := by
  rw [TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane hz),
    Real.log_le_log_iff (norm_Gamma_pos_of_mem hz) hR]

private lemma re_logGamma_lt_re_logGamma_iff {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ gammaQuadrant)
    (hz₂ : z₂ ∈ gammaQuadrant) :
    (TauCeti.logGamma z₁).re < (TauCeti.logGamma z₂).re ↔ ‖Gamma z₁‖ < ‖Gamma z₂‖ := by
  rw [TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane hz₁),
    TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane hz₂),
    Real.log_lt_log_iff (norm_Gamma_pos_of_mem hz₁) (norm_Gamma_pos_of_mem hz₂)]

private lemma re_logGamma_le_re_logGamma_iff {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ gammaQuadrant)
    (hz₂ : z₂ ∈ gammaQuadrant) :
    (TauCeti.logGamma z₁).re ≤ (TauCeti.logGamma z₂).re ↔ ‖Gamma z₁‖ ≤ ‖Gamma z₂‖ := by
  rw [TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane hz₁),
    TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane hz₂),
    Real.log_le_log_iff (norm_Gamma_pos_of_mem hz₁) (norm_Gamma_pos_of_mem hz₂)]


/-! ### Exact derivatives and uniform lower bounds along `C_r` -/

section LevelCurveDerivatives

private lemma hasStrictDerivAt_logGammaInv_vertical {r x : ℝ} (hr : 0 < r)
    (hx : gammaModMinRe r < x) :
    HasStrictDerivAt (fun t : ℝ ↦ logGammaInv ((Real.log r : ℂ) + (t : ℂ) * I))
      ((digamma ((x : ℂ) + (gammaModCurve r x : ℂ) * I))⁻¹ * I) (gammaPhase r x) := by
  set z : ℂ := (x : ℂ) + (gammaModCurve r x : ℂ) * I
  have hz := gammaModCurve_mem_gammaQuadrant hr hx
  have hlogz : TauCeti.logGamma z = (Real.log r : ℂ) + (gammaPhase r x : ℂ) * I := by
    apply Complex.ext
    · simp [TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane hz), z,
        norm_Gamma_gammaModCurve hr hx]
    · simp [gammaPhase_apply, z]
  have hL : HasStrictDerivAt logGammaInv (digamma z)⁻¹
      ((Real.log r : ℂ) + (gammaPhase r x : ℂ) * I) := by
    have h := hasStrictDerivAt_logGammaInv ⟨z, hz, hlogz⟩
    rwa [← hlogz, logGammaInv_logGamma hz, hlogz] at h
  have hline : HasStrictDerivAt (fun t : ℝ ↦ (Real.log r : ℂ) + (t : ℂ) * I) I
      (gammaPhase r x) := by
    simpa using (Complex.ofRealCLM.hasStrictFDerivAt.hasStrictDerivAt.mul_const I).const_add
      (Real.log r : ℂ)
  exact hL.comp (gammaPhase r x) hline

/-- Exact strict derivative of `gammaPhase r` on `(gammaModMinRe r, ∞)`:
`φ_r'(x) = ((Re ψ(z))² + (Im ψ(z))²) / Im ψ(z)`. -/
theorem hasStrictDerivAt_gammaPhase {r x : ℝ} (hr : 0 < r) (hx : gammaModMinRe r < x) :
    HasStrictDerivAt (gammaPhase r)
      (((digamma ((x : ℂ) + (gammaModCurve r x : ℂ) * I)).re ^ 2 +
        (digamma ((x : ℂ) + (gammaModCurve r x : ℂ) * I)).im ^ 2) /
        (digamma ((x : ℂ) + (gammaModCurve r x : ℂ) * I)).im) x := by
  set z : ℂ := (x : ℂ) + (gammaModCurve r x : ℂ) * I
  have hz := gammaModCurve_mem_gammaQuadrant hr hx
  have hre_pos := Real.gammaMinPos_pos.trans ((gammaMinPos_le_gammaModMinRe r).trans_lt hx)
  have him_pos : 0 < (digamma z).im := digamma_im_pos hre_pos (gammaModCurve_pos hr hx)
  have hlogz : TauCeti.logGamma z = (Real.log r : ℂ) + (gammaPhase r x : ℂ) * I := by
    apply Complex.ext
    · simp [TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane hz), z,
        norm_Gamma_gammaModCurve hr hx]
    · simp [gammaPhase_apply, z]
  have hξ : HasStrictDerivAt (fun t : ℝ ↦ (logGammaInv ((Real.log r : ℂ) + (t : ℂ) * I)).re)
      ((digamma z).im / ((digamma z).re ^ 2 + (digamma z).im ^ 2)) (gammaPhase r x) :=
    (Complex.reCLM.hasStrictFDerivAt.comp_hasStrictDerivAt (gammaPhase r x)
      (hasStrictDerivAt_logGammaInv_vertical hr hx)).congr_deriv (by
        simp [z, inv_im, normSq_apply]; ring)
  have hleft : ∀ᶠ t : ℝ in 𝓝 (gammaPhase r x),
      gammaPhase r (logGammaInv ((Real.log r : ℂ) + (t : ℂ) * I)).re = t := by
    have hopen : IsOpen {t : ℝ | (Real.log r : ℂ) + (t : ℂ) * I ∈
        TauCeti.logGamma '' gammaQuadrant} :=
      isOpen_logGamma_image_gammaQuadrant.preimage (by fun_prop)
    filter_upwards [hopen.mem_nhds ⟨z, hz, hlogz⟩] with t ht
    set ζ := logGammaInv ((Real.log r : ℂ) + (t : ℂ) * I)
    have hζ := logGammaInv_mem_gammaQuadrant ht; have hLζ := logGamma_logGammaInv ht
    have hnorm : ‖Gamma ζ‖ = r := by
      rw [← TauCeti.exp_logGamma (gammaQuadrant_subset_slitPlane hζ), hLζ, Complex.norm_exp]
      simp [Real.exp_log hr]
    have hζeq := mem_gammaModCurve_of_mem hζ; rw [hnorm] at hζeq
    rw [gammaPhase_apply, ← hζeq.2, re_add_im, hLζ]; simp
  have hinv := hξ.to_local_left_inverse (by positivity) hleft
  have hval_x : (logGammaInv ((Real.log r : ℂ) + (gammaPhase r x : ℂ) * I)).re = x := by
    rw [← hlogz, logGammaInv_logGamma hz]; simp
  rw [hval_x, inv_div] at hinv; exact hinv

/-- Exact strict derivative of `gammaModCurve r` on `(gammaModMinRe r, ∞)`:
`y_r'(x) = Re ψ(z) / Im ψ(z)`. -/
theorem hasStrictDerivAt_gammaModCurve {r x : ℝ} (hr : 0 < r) (hx : gammaModMinRe r < x) :
    HasStrictDerivAt (gammaModCurve r)
      ((digamma ((x : ℂ) + (gammaModCurve r x : ℂ) * I)).re /
        (digamma ((x : ℂ) + (gammaModCurve r x : ℂ) * I)).im) x := by
  set z : ℂ := (x : ℂ) + (gammaModCurve r x : ℂ) * I
  have hre_pos := Real.gammaMinPos_pos.trans ((gammaMinPos_le_gammaModMinRe r).trans_lt hx)
  have him_pos : 0 < (digamma z).im := digamma_im_pos hre_pos (gammaModCurve_pos hr hx)
  have hη : HasStrictDerivAt (fun t : ℝ ↦ (logGammaInv ((Real.log r : ℂ) + (t : ℂ) * I)).im)
      ((digamma z).re / ((digamma z).re ^ 2 + (digamma z).im ^ 2)) (gammaPhase r x) :=
    (Complex.imCLM.hasStrictFDerivAt.comp_hasStrictDerivAt (gammaPhase r x)
      (hasStrictDerivAt_logGammaInv_vertical hr hx)).congr_deriv (by
        simp [z, inv_re, normSq_apply]; ring)
  have hcongr : gammaModCurve r =ᶠ[𝓝 x]
      (fun t : ℝ ↦ (logGammaInv ((Real.log r : ℂ) + (t : ℂ) * I)).im) ∘ gammaPhase r := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    set ζ : ℂ := (t : ℂ) + (gammaModCurve r t : ℂ) * I
    have hζ := gammaModCurve_mem_gammaQuadrant hr ht
    have hlogζ : TauCeti.logGamma ζ = (Real.log r : ℂ) + (gammaPhase r t : ℂ) * I := by
      apply Complex.ext
      · simp [TauCeti.logGamma_re (gammaQuadrant_subset_slitPlane hζ), ζ,
          norm_Gamma_gammaModCurve hr ht]
      · simp [gammaPhase_apply, ζ]
    simp only [Function.comp_apply, ← hlogζ, logGammaInv_logGamma hζ, ζ, add_im, ofReal_im,
      mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
  refine ((hη.comp x (hasStrictDerivAt_gammaPhase hr hx)).congr_of_eventuallyEq hcongr.symm)
    |>.congr_deriv ?_
  have hden_ne : (digamma z).re ^ 2 + (digamma z).im ^ 2 ≠ 0 := by positivity
  dsimp only [z] at hden_ne him_pos ⊢; field_simp [hden_ne, him_pos.ne']

/-- For every `r > 0`, `gammaModCurve r` is `C^1` on `(gammaModMinRe r, ∞)`. -/
theorem contDiffOn_gammaModCurve {r : ℝ} (hr : 0 < r) :
    ContDiffOn ℝ 1 (gammaModCurve r) (Ioi (gammaModMinRe r)) := by
  have hcurve : ContinuousOn (fun x : ℝ ↦ (x : ℂ) + (gammaModCurve r x : ℂ) * I)
      (Ioi (gammaModMinRe r)) :=
    continuous_ofReal.continuousOn.add ((continuous_ofReal.comp_continuousOn fun x hx ↦
      (hasStrictDerivAt_gammaModCurve hr hx).hasDerivAt.continuousAt.continuousWithinAt).mul
      continuousOn_const)
  have hdig := continuousOn_digamma_gammaQuadrant.comp hcurve
    (fun _ hx ↦ gammaModCurve_mem_gammaQuadrant hr hx)
  exact contDiffOn_one_of_hasStrictDerivAt isOpen_Ioi
    (fun _ hx ↦ hasStrictDerivAt_gammaModCurve hr hx)
    ((Complex.continuous_re.comp_continuousOn hdig).div
      (Complex.continuous_im.comp_continuousOn hdig) fun x hx ↦
        (digamma_im_pos (Real.gammaMinPos_pos.trans ((gammaMinPos_le_gammaModMinRe r).trans_lt hx))
          (gammaModCurve_pos hr hx)).ne')

/-- `deriv (gammaModCurve r) x > 0` for all `r > 0` and `x > gammaModMinRe r`. -/
theorem deriv_gammaModCurve_pos {r x : ℝ} (hr : 0 < r) (hx : gammaModMinRe r < x) :
    0 < deriv (gammaModCurve r) x := by
  rw [(hasStrictDerivAt_gammaModCurve hr hx).hasDerivAt.deriv]
  have hre := (gammaMinPos_le_gammaModMinRe r).trans hx.le
  exact div_pos (digamma_re_pos_of_gammaMinPos_le hre (gammaModCurve_pos hr hx).ne')
    (digamma_im_pos (Real.gammaMinPos_pos.trans_le hre) (gammaModCurve_pos hr hx))

/-- Repaired sharp slope lower bound along `C_r`:
`Real.digamma x / (π / 2 + 1 / (2 * x)) < deriv (gammaModCurve r) x`. -/
theorem real_digamma_div_lt_deriv_gammaModCurve {r x : ℝ} (hr : 0 < r) (hx : gammaModMinRe r < x) :
    Real.digamma x / (Real.pi / 2 + 1 / (2 * x)) < deriv (gammaModCurve r) x := by
  rw [(hasStrictDerivAt_gammaModCurve hr hx).hasDerivAt.deriv]
  have hre_gt := (gammaMinPos_le_gammaModMinRe r).trans_lt hx
  have hxpos := Real.gammaMinPos_pos.trans hre_gt
  have hy := gammaModCurve_pos hr hx; have him_pos := digamma_im_pos hxpos hy
  exact (div_lt_div_of_pos_left ((Real.digamma_pos_iff_gammaMinPos_lt hxpos).mpr hre_gt) him_pos
    (digamma_im_lt_pi_div_two_add_inv_two_mul hxpos hy)).trans
    (div_lt_div_of_pos_right (real_digamma_lt_digamma_re hxpos hy.ne') him_pos)

/-- Uniform slope divergence: for every `M : ℝ`, there exists `X : ℝ` independent of `r` such that
`M < deriv (gammaModCurve r) x` whenever `r > 0` and `x > max (gammaModMinRe r) X`. -/
theorem exists_deriv_gammaModCurve_gt (M : ℝ) :
    ∃ X : ℝ, ∀ r > 0, ∀ x > max (gammaModMinRe r) X, M < deriv (gammaModCurve r) x := by
  obtain ⟨X, hX⟩ := (Real.tendsto_digamma_atTop.eventually_gt_atTop (max 0 M * (Real.pi / 2 + 1)))
    |>.exists_forall_of_atTop
  refine ⟨max X 1, fun r hr x hx ↦ ?_⟩
  have hxmin : gammaModMinRe r < x := (le_max_left _ _).trans_lt hx
  have hx1 : 1 ≤ x := ((le_max_right X 1).trans (le_max_right _ _)).trans hx.le
  have hden : Real.pi / 2 + 1 / (2 * x) ≤ Real.pi / 2 + 1 := by
    have : 1 / (2 * x) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hden_pos : 0 < Real.pi / 2 + 1 / (2 * x) := by positivity
  have hdig := hX x (((le_max_left X 1).trans (le_max_right _ _)).trans hx.le)
  have hM : M ≤ Real.digamma x / (Real.pi / 2 + 1 / (2 * x)) := by
    rw [le_div_iff₀ hden_pos]
    linarith [mul_le_mul_of_nonneg_right (le_max_right 0 M) hden_pos.le,
      mul_le_mul_of_nonneg_left hden (le_max_left 0 M)]
  exact hM.trans_lt (real_digamma_div_lt_deriv_gammaModCurve hr hxmin)

/-- For every `r > 0`, `deriv (gammaModCurve r) x → +∞` as `x → +∞`. -/
theorem tendsto_deriv_gammaModCurve_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (deriv (gammaModCurve r)) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M; obtain ⟨X, hX⟩ := exists_deriv_gammaModCurve_gt M
  exact ⟨max (gammaModMinRe r) X + 1, fun x hx ↦ (hX r hr x (by linarith)).le⟩

/-- Repaired sharp phase-rate lower bound along `C_r`:
`Real.digamma x ^ 2 / (π / 2 + 1 / (2 * x)) < deriv (gammaPhase r) x`. -/
theorem real_digamma_sq_div_lt_deriv_gammaPhase {r x : ℝ} (hr : 0 < r) (hx : gammaModMinRe r < x) :
    Real.digamma x ^ 2 / (Real.pi / 2 + 1 / (2 * x)) < deriv (gammaPhase r) x := by
  rw [(hasStrictDerivAt_gammaPhase hr hx).hasDerivAt.deriv]
  have hre_gt := (gammaMinPos_le_gammaModMinRe r).trans_lt hx
  have hxpos := Real.gammaMinPos_pos.trans hre_gt
  have hy := gammaModCurve_pos hr hx; have him := digamma_im_pos hxpos hy
  have hdig := (Real.digamma_pos_iff_gammaMinPos_lt hxpos).mpr hre_gt
  have hsq : Real.digamma x ^ 2 <
      (digamma ((x : ℂ) + (gammaModCurve r x : ℂ) * I)).re ^ 2 +
        (digamma ((x : ℂ) + (gammaModCurve r x : ℂ) * I)).im ^ 2 := by
    nlinarith [real_digamma_lt_digamma_re hxpos hy.ne',
      sq_nonneg (digamma ((x : ℂ) + (gammaModCurve r x : ℂ) * I)).im]
  exact (div_lt_div_of_pos_left (sq_pos_of_pos hdig) him
    (digamma_im_lt_pi_div_two_add_inv_two_mul hxpos hy)).trans (div_lt_div_of_pos_right hsq him)

/-- For every `r > 0`, `deriv (gammaPhase r) x → +∞` as `x → +∞`. -/
theorem tendsto_deriv_gammaPhase_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (deriv (gammaPhase r)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp Real.tendsto_digamma_atTop).atTop_div_const
      (by positivity : (0 : ℝ) < Real.pi / 2 + 1))
  filter_upwards [eventually_gt_atTop (max (gammaModMinRe r) 1)] with x hx
  have hx1 : 1 < x := (le_max_right _ _).trans_lt hx
  have hden : Real.pi / 2 + 1 / (2 * x) ≤ Real.pi / 2 + 1 := by
    have : 1 / (2 * x) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden).trans
    (real_digamma_sq_div_lt_deriv_gammaPhase hr ((le_max_left _ _).trans_lt hx)).le

/-- For every `r > 0`, `gammaPhase r x → +∞` as `x → +∞`. -/
theorem tendsto_gammaPhase_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (gammaPhase r) atTop atTop := by
  obtain ⟨X, hX⟩ := ((tendsto_deriv_gammaPhase_atTop hr).eventually_ge_atTop (1 : ℝ))
    |>.exists_forall_of_atTop
  set x₀ : ℝ := max X (gammaModMinRe r + 1)
  have hx₀ : gammaModMinRe r < x₀ := by linarith [le_max_right X (gammaModMinRe r + 1)]
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_atTop_add_const_right atTop (gammaPhase r x₀ - x₀) tendsto_id)
  filter_upwards [eventually_ge_atTop x₀] with x hx
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (gammaPhase r) (deriv (gammaPhase r)) hlt
      (fun t ht ↦ (hasStrictDerivAt_gammaPhase hr
        (lt_of_lt_of_le hx₀ ht.1)).hasDerivAt.continuousAt.continuousWithinAt)
      (fun t ht ↦ (hasStrictDerivAt_gammaPhase hr (lt_trans hx₀ ht.1)).hasDerivAt.differentiableAt
        |>.hasDerivAt)
    have hge := hX c ((le_max_left X _).trans hc.1.le)
    rw [eq_div_iff (show x - x₀ ≠ 0 by linarith)] at hslope; simp only [id_eq]; nlinarith

end LevelCurveDerivatives

end Papers.arxiv_2310_01658
