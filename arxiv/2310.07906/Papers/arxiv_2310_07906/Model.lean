module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenhe Zhang, Jun Zheng, Guchuan Zhu,
   "Power Tracking Control of Heterogeneous Populations of TCLs with Partially Measured States",
   arXiv:2310.07906 (v1), https://arxiv.org/abs/2310.07906v1, DOI:
   https://doi.org/10.1109/ACCESS.2024.3392511. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Section 3 Coupled Fokker-Planck TCL Population Model

Formalization of physical parameters, drift coefficients, probability flows, deadband curves,
forced-switching flux conditions `(G1)`-`(G3)`, classical strip regularity `(F1)`-`(F3)`,
coupled Fokker-Planck PDEs, flux and derivative boundary conditions, boundary-condition
equivalence, and total power demand from Section 3 of Zhang, Zheng, and Zhu
(`arXiv:2310.07906v1`).

## Main declarations

* `Papers.arxiv_2310_07906.TCLParams`: physical parameter structure
  `(R, C, P, η, σ, xL, xH, δ₀)` with positivity/ordering proofs and Table 1 witness
  `table1TCLParams`.
* `Papers.arxiv_2310_07906.driftAlpha0`, `Papers.arxiv_2310_07906.driftAlpha1`: affine
  drift functions `α₀`, `α₁` for OFF/ON TCLs, with spatial derivatives and continuity.
* `Papers.arxiv_2310_07906.probFlow`, `Papers.arxiv_2310_07906.spatialSlope`: probability
  flow operator and within-interval spatial derivative wrapper.
* `Papers.arxiv_2310_07906.IsDeadbandCurves`: admissibility and `(U)` regularity of deadband
  trajectories `xUnder`, `xOver` and control `u`.
* `Papers.arxiv_2310_07906.IsForcedSwitchFlux`: `C¹` forced-switching flux `(G1)`-`(G3)` and
  mean-value bounds `g_le_neg_of_neg_first`, `neg_g_le_neg_of_neg_second`.
* `Papers.arxiv_2310_07906.IsStripClassical`, `Papers.arxiv_2310_07906.IsSolutionF0Reg`,
  `Papers.arxiv_2310_07906.IsSolutionF1Reg`, `Papers.arxiv_2310_07906.IsInitialNonneg`,
  `Papers.arxiv_2310_07906.SatisfiesICs`: strip regularity `(F2)`-`(F3)`, initial data `(F1)`,
  and initial conditions.
* `Papers.arxiv_2310_07906.SatisfiesTCL_PDEs` and expanded second-order PDE lemmas
  `pde_expanded_f0_Ia`, `pde_expanded_f0_Ib`, `pde_expanded_f1_Ib`, `pde_expanded_f1_Ic`.
* `Papers.arxiv_2310_07906.SatisfiesFluxBCs`, `Papers.arxiv_2310_07906.SatisfiesDerivBCs`,
  `Papers.arxiv_2310_07906.satisfiesFluxBCs_iff_satisfiesDerivBCs`: boundary conditions and
  their equivalence.
* `Papers.arxiv_2310_07906.totalPower`: aggregate power demand `y_total`.

## Source correspondence

`TCL_arxiv.tex` (`arXiv:2310.07906v1`):
* Lines 201-246: `TCLParams`, `driftAlpha0`, `driftAlpha1`.
* `\label{eq: pdes}` (`\label{Pa}`-`\label{Pc}`, lines 248-256): `SatisfiesTCL_PDEs`.
* Lines 259-262: `probFlow`.
* `\label{eq: BC-pf}` (`\label{BC0-continuity}`, lines 264-277):
  `SatisfiesFluxBCs`.
* `\label{eq: IC}` (lines 287-295): `SatisfiesICs`.
* `\label{desired}` (lines 297-301): `totalPower`.
* `\label{eq: BC}` (`\label{BC1}`-`\label{BC7}`, Remark 3.1(i), lines 305-322):
  `SatisfiesDerivBCs`, `satisfiesFluxBCs_iff_satisfiesDerivBCs`.
* Lines 332-367 (`(G1)`-`(G3)`, `(U)`, `(F1)`-`(F3)`): `IsDeadbandCurves`,
  `IsForcedSwitchFlux`, `IsStripClassical`, `IsSolutionF0Reg`, `IsSolutionF1Reg`,
  `IsInitialNonneg`.
* Table 1 (lines 684-690): `table1TCLParams`.

## Formalization Notes

Notation notes in `TCL_arxiv.tex` (not affecting well-posedness):
* Lines 340-341 write `∪` instead of `∩` in `S_{ab}` and `S_{bc}`; `IsSolutionF0Reg` and
  `IsSolutionF1Reg` require regularity on both subdomains (intersection).
* Lines 290-293 write `f_0(0, x)` and `f_1(0, x)` instead of `f_0(x, 0)` and `f_1(x, 0)`.
* Line 390 reverses `+` and `-` in `xOver` and `xUnder`; everywhere else in the paper
  `xUnder < xOver` and `xOver - xUnder = δ₀`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2310_07906

/-! ### 1. Physical parameters and drift coefficients -/

section Params

@[expose] public section TCLParamsDef

/-- Physical parameter bundle for a heterogeneous TCL population `(R, C, P, η, σ, xL, xH, δ₀)`. -/
@[ext]
structure TCLParams where
  /-- Thermal resistance `R > 0`. -/
  R : ℝ
  /-- Thermal capacitance `C > 0`. -/
  C : ℝ
  /-- Electric power `P > 0`. -/
  P : ℝ
  /-- Load efficiency coefficient `η > 0`. -/
  η : ℝ
  /-- Diffusion coefficient `σ > 0`. -/
  σ : ℝ
  /-- Lower boundary of the global temperature interval `(xL, xH)`. -/
  xL : ℝ
  /-- Upper boundary of the global temperature interval `(xL, xH)`. -/
  xH : ℝ
  /-- Fixed deadband width `δ₀ > 0`. -/
  δ₀ : ℝ
  /-- Positivity of thermal resistance `R`. -/
  hR : 0 < R
  /-- Positivity of thermal capacitance `C`. -/
  hC : 0 < C
  /-- Positivity of electric power `P`. -/
  hP : 0 < P
  /-- Positivity of load efficiency `η`. -/
  hη : 0 < η
  /-- Positivity of diffusion coefficient `σ`. -/
  hσ : 0 < σ
  /-- Strict ordering `xL < xH` of temperature domain bounds. -/
  hxLH : xL < xH
  /-- Positivity of deadband width `δ₀`. -/
  hδ₀ : 0 < δ₀

end TCLParamsDef

namespace TCLParams

theorem R_ne_zero (p : TCLParams) : p.R ≠ 0 := p.hR.ne'
theorem C_ne_zero (p : TCLParams) : p.C ≠ 0 := p.hC.ne'
theorem P_ne_zero (p : TCLParams) : p.P ≠ 0 := p.hP.ne'
theorem η_ne_zero (p : TCLParams) : p.η ≠ 0 := p.hη.ne'
theorem σ_ne_zero (p : TCLParams) : p.σ ≠ 0 := p.hσ.ne'
theorem δ₀_ne_zero (p : TCLParams) : p.δ₀ ≠ 0 := p.hδ₀.ne'
theorem CR_pos (p : TCLParams) : 0 < p.C * p.R := mul_pos p.hC p.hR
theorem CR_ne_zero (p : TCLParams) : p.C * p.R ≠ 0 := p.CR_pos.ne'
theorem σ_sq_pos (p : TCLParams) : 0 < p.σ ^ 2 := sq_pos_of_pos p.hσ
theorem half_σ_sq_pos (p : TCLParams) : 0 < p.σ ^ 2 / 2 := half_pos p.σ_sq_pos
theorem half_σ_sq_ne_zero (p : TCLParams) : p.σ ^ 2 / 2 ≠ 0 := p.half_σ_sq_pos.ne'
theorem P_div_η_pos (p : TCLParams) : 0 < p.P / p.η := div_pos p.hP p.hη
theorem P_div_η_ne_zero (p : TCLParams) : p.P / p.η ≠ 0 := p.P_div_η_pos.ne'
theorem xH_sub_xL_pos (p : TCLParams) : 0 < p.xH - p.xL := sub_pos.mpr p.hxLH

end TCLParams

end Params

/-- Drift coefficient `α₀(x, t) = (x_a(t) - x) / (C * R)` for TCLs in the OFF state. -/
noncomputable def driftAlpha0 (p : TCLParams) (xa : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / (p.C * p.R)) * (xa t - x)

theorem driftAlpha0_def (p : TCLParams) (xa : ℝ → ℝ) :
    driftAlpha0 p xa = fun x t ↦ (1 / (p.C * p.R)) * (xa t - x) := by rfl

@[simp, grind =]
theorem driftAlpha0_apply (p : TCLParams) (xa : ℝ → ℝ) (x t : ℝ) :
    driftAlpha0 p xa x t = (1 / (p.C * p.R)) * (xa t - x) := by rfl

/-- Drift coefficient `α₁(x, t) = (x_a(t) - x - R * P) / (C * R)` for TCLs in the ON state. -/
noncomputable def driftAlpha1 (p : TCLParams) (xa : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / (p.C * p.R)) * (xa t - x - p.R * p.P)

theorem driftAlpha1_def (p : TCLParams) (xa : ℝ → ℝ) :
    driftAlpha1 p xa = fun x t ↦ (1 / (p.C * p.R)) * (xa t - x - p.R * p.P) := by rfl

@[simp, grind =]
theorem driftAlpha1_apply (p : TCLParams) (xa : ℝ → ℝ) (x t : ℝ) :
    driftAlpha1 p xa x t = (1 / (p.C * p.R)) * (xa t - x - p.R * p.P) := by rfl

/-- Spatial derivative of `driftAlpha0` with respect to temperature `x`. -/
theorem hasDerivAt_driftAlpha0_x (p : TCLParams) (xa : ℝ → ℝ) (x t : ℝ) :
    HasDerivAt (fun y ↦ driftAlpha0 p xa y t) (-(1 / (p.C * p.R))) x := by
  have h1 : HasDerivAt (fun y ↦ xa t - y) (-1) x := by
    simpa using (hasDerivAt_const x (xa t)).fun_sub (hasDerivAt_id x)
  simpa [driftAlpha0_apply, mul_neg, mul_one] using h1.const_mul (1 / (p.C * p.R))

/-- Exact value of `deriv (fun y ↦ driftAlpha0 p xa y t) x`. -/
theorem deriv_driftAlpha0_x (p : TCLParams) (xa : ℝ → ℝ) (x t : ℝ) :
    deriv (fun y ↦ driftAlpha0 p xa y t) x = -(1 / (p.C * p.R)) :=
  (hasDerivAt_driftAlpha0_x p xa x t).deriv

/-- Spatial derivative of `driftAlpha1` with respect to temperature `x`. -/
theorem hasDerivAt_driftAlpha1_x (p : TCLParams) (xa : ℝ → ℝ) (x t : ℝ) :
    HasDerivAt (fun y ↦ driftAlpha1 p xa y t) (-(1 / (p.C * p.R))) x := by
  have h1 : HasDerivAt (fun y ↦ xa t - y - p.R * p.P) (-1) x := by
    simpa using ((hasDerivAt_const x (xa t)).fun_sub (hasDerivAt_id x)).sub_const (p.R * p.P)
  simpa [driftAlpha1_apply, mul_neg, mul_one] using h1.const_mul (1 / (p.C * p.R))

/-- Exact value of `deriv (fun y ↦ driftAlpha1 p xa y t) x`. -/
theorem deriv_driftAlpha1_x (p : TCLParams) (xa : ℝ → ℝ) (x t : ℝ) :
    deriv (fun y ↦ driftAlpha1 p xa y t) x = -(1 / (p.C * p.R)) :=
  (hasDerivAt_driftAlpha1_x p xa x t).deriv

/-- Continuity of `driftAlpha0` in `x` at fixed `t`. -/
theorem continuous_driftAlpha0_x (p : TCLParams) (xa : ℝ → ℝ) (t : ℝ) :
    Continuous (fun x ↦ driftAlpha0 p xa x t) := by
  simp only [driftAlpha0_apply]; fun_prop

/-- Continuity of `driftAlpha1` in `x` at fixed `t`. -/
theorem continuous_driftAlpha1_x (p : TCLParams) (xa : ℝ → ℝ) (t : ℝ) :
    Continuous (fun x ↦ driftAlpha1 p xa x t) := by
  simp only [driftAlpha1_apply]; fun_prop

/-- Joint space-time continuity of `driftAlpha0` on `ℝ ×ˢ S` when `xa` is continuous on `S`. -/
theorem continuousOn_driftAlpha0 (p : TCLParams) {xa : ℝ → ℝ} {S : Set ℝ}
    (hxa : ContinuousOn xa S) :
    ContinuousOn (Function.uncurry (driftAlpha0 p xa)) (Set.univ ×ˢ S) := by
  have hxa_snd : ContinuousOn (fun q : ℝ × ℝ ↦ xa q.2) (Set.univ ×ˢ S) :=
    hxa.comp continuous_snd.continuousOn fun _ hq ↦ hq.2
  change ContinuousOn (fun q : ℝ × ℝ ↦ (1 / (p.C * p.R)) * (xa q.2 - q.1)) (Set.univ ×ˢ S)
  exact continuousOn_const.fun_mul (hxa_snd.fun_sub continuous_fst.continuousOn)

/-- Joint space-time continuity of `driftAlpha1` on `ℝ ×ˢ S` when `xa` is continuous on `S`. -/
theorem continuousOn_driftAlpha1 (p : TCLParams) {xa : ℝ → ℝ} {S : Set ℝ}
    (hxa : ContinuousOn xa S) :
    ContinuousOn (Function.uncurry (driftAlpha1 p xa)) (Set.univ ×ˢ S) := by
  have hxa_snd : ContinuousOn (fun q : ℝ × ℝ ↦ xa q.2) (Set.univ ×ˢ S) :=
    hxa.comp continuous_snd.continuousOn fun _ hq ↦ hq.2
  change ContinuousOn
    (fun q : ℝ × ℝ ↦ (1 / (p.C * p.R)) * (xa q.2 - q.1 - p.R * p.P)) (Set.univ ×ˢ S)
  exact continuousOn_const.fun_mul
    ((hxa_snd.fun_sub continuous_fst.continuousOn).fun_sub continuousOn_const)

/-! ### 2. Probability flows and within-interval spatial derivatives -/

/-- Probability flow operator `(σ² / 2) * slope - (α(x, t) - u(t)) * val`. -/
noncomputable def probFlow (p : TCLParams) (α : ℝ → ℝ → ℝ) (u : ℝ → ℝ)
    (val slope x t : ℝ) : ℝ :=
  (p.σ ^ 2 / 2) * slope - (α x t - u t) * val

theorem probFlow_def (p : TCLParams) (α : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    probFlow p α u = fun val slope x t ↦ (p.σ ^ 2 / 2) * slope - (α x t - u t) * val := by rfl

@[simp, grind =]
theorem probFlow_apply (p : TCLParams) (α : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (val slope x t : ℝ) :
    probFlow p α u val slope x t = (p.σ ^ 2 / 2) * slope - (α x t - u t) * val := by rfl

/-- Spatial derivative of `y ↦ f y t` within the closed spatial slice `[a(t), b(t)]`. -/
noncomputable def spatialSlope (f : ℝ → ℝ → ℝ) (a b : ℝ → ℝ) (x t : ℝ) : ℝ :=
  derivWithin (fun y ↦ f y t) (Set.Icc (a t) (b t)) x

theorem spatialSlope_def (f : ℝ → ℝ → ℝ) (a b : ℝ → ℝ) (x t : ℝ) :
    spatialSlope f a b x t = derivWithin (fun y ↦ f y t) (Set.Icc (a t) (b t)) x := by rfl

/-- At an interior point `x ∈ (a(t), b(t))`, `spatialSlope f a b x t` coincides with the
unrestricted spatial derivative `deriv (fun y ↦ f y t) x`. -/
theorem spatialSlope_eq_deriv_of_mem_Ioo {f : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {x t : ℝ}
    (hx : x ∈ Set.Ioo (a t) (b t)) :
    spatialSlope f a b x t = deriv (fun y ↦ f y t) x := by
  rw [spatialSlope_def]; exact derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)

/-! ### 3. Deadband trajectories and forced-switching flux -/

/-- Admissibility and `(U)` regularity of the deadband curves `xUnder`, `xOver` with fixed
width `p.δ₀` and continuous velocity `u` on `[0, ∞)`. -/
def IsDeadbandCurves (p : TCLParams) (xUnder xOver u : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → p.xL < xUnder t ∧ xUnder t < xOver t ∧ xOver t < p.xH) ∧
  (∀ t : ℝ, 0 ≤ t → xOver t - xUnder t = p.δ₀) ∧ ContinuousOn u (Set.Ici 0) ∧
  (∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt xUnder (u t) (Set.Ici 0) t ∧ HasDerivWithinAt xOver (u t) (Set.Ici 0) t)

theorem isDeadbandCurves_def (p : TCLParams) (xUnder xOver u : ℝ → ℝ) :
    IsDeadbandCurves p xUnder xOver u =
      ((∀ t : ℝ, 0 ≤ t → p.xL < xUnder t ∧ xUnder t < xOver t ∧ xOver t < p.xH) ∧
      (∀ t : ℝ, 0 ≤ t → xOver t - xUnder t = p.δ₀) ∧ ContinuousOn u (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt xUnder (u t) (Set.Ici 0) t ∧
        HasDerivWithinAt xOver (u t) (Set.Ici 0) t)) := by rfl

@[simp, grind =]
theorem isDeadbandCurves_iff (p : TCLParams) (xUnder xOver u : ℝ → ℝ) :
    IsDeadbandCurves p xUnder xOver u ↔
      (∀ t : ℝ, 0 ≤ t → p.xL < xUnder t ∧ xUnder t < xOver t ∧ xOver t < p.xH) ∧
      (∀ t : ℝ, 0 ≤ t → xOver t - xUnder t = p.δ₀) ∧ ContinuousOn u (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt xUnder (u t) (Set.Ici 0) t ∧
        HasDerivWithinAt xOver (u t) (Set.Ici 0) t) := by rfl

namespace IsDeadbandCurves
section
variable {p : TCLParams} {xUnder xOver u : ℝ → ℝ}

theorem xL_lt_xUnder (h : IsDeadbandCurves p xUnder xOver u) {t : ℝ} (ht : 0 ≤ t) :
    p.xL < xUnder t := ((isDeadbandCurves_iff p xUnder xOver u).mp h).1 t ht |>.1

theorem xUnder_lt_xOver (h : IsDeadbandCurves p xUnder xOver u) {t : ℝ} (ht : 0 ≤ t) :
    xUnder t < xOver t := ((isDeadbandCurves_iff p xUnder xOver u).mp h).1 t ht |>.2.1

theorem xOver_lt_xH (h : IsDeadbandCurves p xUnder xOver u) {t : ℝ} (ht : 0 ≤ t) :
    xOver t < p.xH := ((isDeadbandCurves_iff p xUnder xOver u).mp h).1 t ht |>.2.2

theorem xL_lt_xOver (h : IsDeadbandCurves p xUnder xOver u) {t : ℝ} (ht : 0 ≤ t) :
    p.xL < xOver t := (h.xL_lt_xUnder ht).trans (h.xUnder_lt_xOver ht)

theorem xUnder_lt_xH (h : IsDeadbandCurves p xUnder xOver u) {t : ℝ} (ht : 0 ≤ t) :
    xUnder t < p.xH := (h.xUnder_lt_xOver ht).trans (h.xOver_lt_xH ht)

theorem xOver_sub_xUnder (h : IsDeadbandCurves p xUnder xOver u) {t : ℝ} (ht : 0 ≤ t) :
    xOver t - xUnder t = p.δ₀ := ((isDeadbandCurves_iff p xUnder xOver u).mp h).2.1 t ht

theorem δ₀_lt_xH_sub_xL (h : IsDeadbandCurves p xUnder xOver u) : p.δ₀ < p.xH - p.xL := by
  have h1 := h.xL_lt_xUnder le_rfl; have h2 := h.xOver_lt_xH le_rfl
  have h3 := h.xOver_sub_xUnder le_rfl; linarith

theorem continuousOn_u (h : IsDeadbandCurves p xUnder xOver u) : ContinuousOn u (Set.Ici 0) :=
  ((isDeadbandCurves_iff p xUnder xOver u).mp h).2.2.1

theorem continuousOn_xUnder (h : IsDeadbandCurves p xUnder xOver u) :
    ContinuousOn xUnder (Set.Ici 0) :=
  fun t ht ↦ (((isDeadbandCurves_iff p xUnder xOver u).mp h).2.2.2 t ht).1.continuousWithinAt

theorem continuousOn_xOver (h : IsDeadbandCurves p xUnder xOver u) :
    ContinuousOn xOver (Set.Ici 0) :=
  fun t ht ↦ (((isDeadbandCurves_iff p xUnder xOver u).mp h).2.2.2 t ht).2.continuousWithinAt

theorem hasDerivAt_xUnder (h : IsDeadbandCurves p xUnder xOver u) {t : ℝ} (ht : 0 < t) :
    HasDerivAt xUnder (u t) t :=
  (((isDeadbandCurves_iff p xUnder xOver u).mp h).2.2.2 t ht.le).1.hasDerivAt (Ici_mem_nhds ht)

theorem hasDerivAt_xOver (h : IsDeadbandCurves p xUnder xOver u) {t : ℝ} (ht : 0 < t) :
    HasDerivAt xOver (u t) t :=
  (((isDeadbandCurves_iff p xUnder xOver u).mp h).2.2.2 t ht.le).2.hasDerivAt (Ici_mem_nhds ht)

end
end IsDeadbandCurves

/-- Structural conditions `(G1)`-`(G3)` for a `C¹` forced-switching net probability flux `g`. -/
def IsForcedSwitchFlux (g : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 (Function.uncurry g) ∧ (∀ τ : ℝ, g 0 τ ≤ 0) ∧ (∀ s : ℝ, 0 ≤ g s 0) ∧
  (∀ s τ : ℝ, |deriv (fun s' ↦ g s' τ) s| + |deriv (fun τ' ↦ g s τ') τ| ≤ 1)

theorem isForcedSwitchFlux_def (g : ℝ → ℝ → ℝ) :
    IsForcedSwitchFlux g =
      (ContDiff ℝ 1 (Function.uncurry g) ∧ (∀ τ : ℝ, g 0 τ ≤ 0) ∧ (∀ s : ℝ, 0 ≤ g s 0) ∧
      (∀ s τ : ℝ, |deriv (fun s' ↦ g s' τ) s| + |deriv (fun τ' ↦ g s τ') τ| ≤ 1)) := by rfl

@[simp, grind =]
theorem isForcedSwitchFlux_iff (g : ℝ → ℝ → ℝ) :
    IsForcedSwitchFlux g ↔
      ContDiff ℝ 1 (Function.uncurry g) ∧ (∀ τ : ℝ, g 0 τ ≤ 0) ∧ (∀ s : ℝ, 0 ≤ g s 0) ∧
      (∀ s τ : ℝ, |deriv (fun s' ↦ g s' τ) s| + |deriv (fun τ' ↦ g s τ') τ| ≤ 1) := by rfl

namespace IsForcedSwitchFlux

theorem continuous {g : ℝ → ℝ → ℝ} (hg : IsForcedSwitchFlux g) :
    Continuous (Function.uncurry g) := ((isForcedSwitchFlux_iff g).mp hg).1.continuous

/-- Mean-value bound in the first argument under `(G1)` and `(G3)`:
if `s < 0`, then `g s τ ≤ -s`. -/
theorem g_le_neg_of_neg_first {g : ℝ → ℝ → ℝ} (hg : IsForcedSwitchFlux g)
    {s τ : ℝ} (hs : s < 0) : g s τ ≤ -s := by
  rw [isForcedSwitchFlux_iff] at hg
  let φ : ℝ → ℝ := fun s' ↦ g s' τ
  have hφ_cd : ContDiff ℝ 1 φ := hg.1.comp (contDiff_id.prodMk contDiff_const)
  have hφ_deriv : ∀ x ∈ Set.Icc s 0, HasDerivWithinAt φ (deriv φ x) (Set.Icc s 0) x :=
    fun x _ ↦ (hφ_cd.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt
  have hφ_bound : ∀ x ∈ Set.Icc s 0, ‖deriv φ x‖ ≤ (1 : ℝ) := fun x _ ↦ by
    rw [Real.norm_eq_abs]; linarith [hg.2.2.2 x τ, abs_nonneg (deriv (fun τ' ↦ g x τ') τ)]
  have hmvt := (convex_Icc s 0).norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv hφ_bound
    (Set.left_mem_Icc.mpr hs.le) (Set.right_mem_Icc.mpr hs.le)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, zero_sub, abs_neg, abs_of_neg hs, one_mul] at hmvt
  have h0 : φ 0 ≤ 0 := hg.2.1 τ
  have hdiff : φ s - φ 0 ≤ |φ 0 - φ s| := by rw [abs_sub_comm]; exact le_abs_self _
  change φ s ≤ -s; linarith

/-- Mean-value bound in the second argument under `(G2)` and `(G3)`:
if `τ < 0`, then `-g s τ ≤ -τ`. -/
theorem neg_g_le_neg_of_neg_second {g : ℝ → ℝ → ℝ} (hg : IsForcedSwitchFlux g)
    {s τ : ℝ} (hτ : τ < 0) : -g s τ ≤ -τ := by
  rw [isForcedSwitchFlux_iff] at hg
  let ψ : ℝ → ℝ := fun τ' ↦ g s τ'
  have hψ_cd : ContDiff ℝ 1 ψ := hg.1.comp (contDiff_const.prodMk contDiff_id)
  have hψ_deriv : ∀ y ∈ Set.Icc τ 0, HasDerivWithinAt ψ (deriv ψ y) (Set.Icc τ 0) y :=
    fun y _ ↦ (hψ_cd.differentiable one_ne_zero y).hasDerivAt.hasDerivWithinAt
  have hψ_bound : ∀ y ∈ Set.Icc τ 0, ‖deriv ψ y‖ ≤ (1 : ℝ) := fun y _ ↦ by
    rw [Real.norm_eq_abs]; linarith [hg.2.2.2 s y, abs_nonneg (deriv (fun s' ↦ g s' y) s)]
  have hmvt := (convex_Icc τ 0).norm_image_sub_le_of_norm_hasDerivWithin_le hψ_deriv hψ_bound
    (Set.left_mem_Icc.mpr hτ.le) (Set.right_mem_Icc.mpr hτ.le)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, zero_sub, abs_neg, abs_of_neg hτ, one_mul] at hmvt
  have h0 : 0 ≤ ψ 0 := hg.2.2.1 s
  have hdiff : ψ 0 - ψ τ ≤ |ψ 0 - ψ τ| := le_abs_self _
  change -ψ τ ≤ -τ; linarith

end IsForcedSwitchFlux

/-! ### 4. Classical strip regularity and initial conditions -/

/-- Classical `C^{2,1}` strip regularity on `{(x, t) | 0 < t ∧ a(t) < x < b(t)}` together with
joint continuity on the closed strip, continuous one-sided spatial slopes up to `a(t)` and
`b(t)`, and locally bounded time derivative `∂_t f` on every positive time slice. -/
def IsStripClassical (a b : ℝ → ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry f) {p : ℝ × ℝ | 0 ≤ p.2 ∧ a p.2 ≤ p.1 ∧ p.1 ≤ b p.2} ∧
  ContDiffOn ℝ 1 (Function.uncurry f) {p : ℝ × ℝ | 0 < p.2 ∧ a p.2 < p.1 ∧ p.1 < b p.2} ∧
  (∀ ⦃x t : ℝ⦄, 0 < t → a t < x → x < b t → ContDiffAt ℝ 2 (fun y ↦ f y t) x) ∧
  (∀ ⦃t : ℝ⦄, 0 < t →
    ContinuousOn (fun x ↦ spatialSlope f a b x t) (Set.Icc (a t) (b t)) ∧
    DifferentiableWithinAt ℝ (fun y ↦ f y t) (Set.Icc (a t) (b t)) (a t) ∧
    DifferentiableWithinAt ℝ (fun y ↦ f y t) (Set.Icc (a t) (b t)) (b t)) ∧
  (∀ ⦃t₀ : ℝ⦄, 0 < t₀ → ∃ δ > (0 : ℝ), ∃ M : ℝ, 0 < t₀ - δ ∧
    ∀ ⦃x t : ℝ⦄, t ∈ Set.Icc (t₀ - δ) (t₀ + δ) → a t < x → x < b t →
      |deriv (fun τ ↦ f x τ) t| ≤ M)

@[simp, grind =]
theorem isStripClassical_iff (a b : ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    IsStripClassical a b f ↔
      ContinuousOn (Function.uncurry f) {p : ℝ × ℝ | 0 ≤ p.2 ∧ a p.2 ≤ p.1 ∧ p.1 ≤ b p.2} ∧
      ContDiffOn ℝ 1 (Function.uncurry f) {p : ℝ × ℝ | 0 < p.2 ∧ a p.2 < p.1 ∧ p.1 < b p.2} ∧
      (∀ ⦃x t : ℝ⦄, 0 < t → a t < x → x < b t → ContDiffAt ℝ 2 (fun y ↦ f y t) x) ∧
      (∀ ⦃t : ℝ⦄, 0 < t →
        ContinuousOn (fun x ↦ spatialSlope f a b x t) (Set.Icc (a t) (b t)) ∧
        DifferentiableWithinAt ℝ (fun y ↦ f y t) (Set.Icc (a t) (b t)) (a t) ∧
        DifferentiableWithinAt ℝ (fun y ↦ f y t) (Set.Icc (a t) (b t)) (b t)) ∧
      (∀ ⦃t₀ : ℝ⦄, 0 < t₀ → ∃ δ > (0 : ℝ), ∃ M : ℝ, 0 < t₀ - δ ∧
        ∀ ⦃x t : ℝ⦄, t ∈ Set.Icc (t₀ - δ) (t₀ + δ) → a t < x → x < b t →
          |deriv (fun τ ↦ f x τ) t| ≤ M) := by rfl

private lemma isOpen_stripOpen {a b : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Ici 0)) (hb : ContinuousOn b (Set.Ici 0)) :
    IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ a p.2 < p.1 ∧ p.1 < b p.2} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hp2 : Set.Ici (0 : ℝ) ∈ 𝓝 p.2 := Ici_mem_nhds hp.1
  have ha_at : ContinuousAt (fun q : ℝ × ℝ ↦ a q.2) p :=
    (ha.continuousAt hp2).comp continuousAt_snd
  have hb_at : ContinuousAt (fun q : ℝ × ℝ ↦ b q.2) p :=
    (hb.continuousAt hp2).comp continuousAt_snd
  filter_upwards [continuousAt_const.eventually_lt continuousAt_snd hp.1,
    ha_at.eventually_lt continuousAt_fst hp.2.1,
    continuousAt_fst.eventually_lt hb_at hp.2.2] with q hq1 hq2 hq3
  exact ⟨hq1, hq2, hq3⟩

namespace IsStripClassical
section
variable {a b : ℝ → ℝ} {f : ℝ → ℝ → ℝ}

theorem continuousOn_slab (h : IsStripClassical a b f) :
    ContinuousOn (Function.uncurry f) {p : ℝ × ℝ | 0 ≤ p.2 ∧ a p.2 ≤ p.1 ∧ p.1 ≤ b p.2} :=
  ((isStripClassical_iff a b f).mp h).1

theorem continuousOn_Icc (h : IsStripClassical a b f) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun x ↦ f x t) (Set.Icc (a t) (b t)) :=
  h.continuousOn_slab.comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hx ↦ ⟨ht, hx.1, hx.2⟩

theorem contDiffOn_open (h : IsStripClassical a b f) :
    ContDiffOn ℝ 1 (Function.uncurry f) {p : ℝ × ℝ | 0 < p.2 ∧ a p.2 < p.1 ∧ p.1 < b p.2} :=
  ((isStripClassical_iff a b f).mp h).2.1

theorem contDiffAt_x (h : IsStripClassical a b f) {x t : ℝ} (ht : 0 < t)
    (hax : a t < x) (hxb : x < b t) : ContDiffAt ℝ 2 (fun y ↦ f y t) x :=
  ((isStripClassical_iff a b f).mp h).2.2.1 ht hax hxb

theorem continuousOn_spatialSlope (h : IsStripClassical a b f) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun x ↦ spatialSlope f a b x t) (Set.Icc (a t) (b t)) :=
  (((isStripClassical_iff a b f).mp h).2.2.2.1 ht).1

theorem differentiableWithinAt_left (h : IsStripClassical a b f) {t : ℝ} (ht : 0 < t) :
    DifferentiableWithinAt ℝ (fun y ↦ f y t) (Set.Icc (a t) (b t)) (a t) :=
  (((isStripClassical_iff a b f).mp h).2.2.2.1 ht).2.1

theorem differentiableWithinAt_right (h : IsStripClassical a b f) {t : ℝ} (ht : 0 < t) :
    DifferentiableWithinAt ℝ (fun y ↦ f y t) (Set.Icc (a t) (b t)) (b t) :=
  (((isStripClassical_iff a b f).mp h).2.2.2.1 ht).2.2

theorem exists_deriv_t_bound (h : IsStripClassical a b f) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ δ > (0 : ℝ), ∃ M : ℝ, 0 < t₀ - δ ∧
      ∀ ⦃x t : ℝ⦄, t ∈ Set.Icc (t₀ - δ) (t₀ + δ) → a t < x → x < b t →
        |deriv (fun τ ↦ f x τ) t| ≤ M :=
  ((isStripClassical_iff a b f).mp h).2.2.2.2 ht₀

/-- Interior time differentiability on the open strip when the boundary curves are continuous. -/
theorem hasDerivAt_t (h : IsStripClassical a b f)
    (ha : ContinuousOn a (Set.Ici 0)) (hb : ContinuousOn b (Set.Ici 0))
    {x t : ℝ} (ht : 0 < t) (hax : a t < x) (hxb : x < b t) :
    HasDerivAt (fun τ ↦ f x τ) (deriv (fun τ ↦ f x τ) t) t := by
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ a p.2 < p.1 ∧ p.1 < b p.2}
  have hU : IsOpen U := isOpen_stripOpen ha hb
  have hdiff : DifferentiableAt ℝ (Function.uncurry f) (x, t) :=
    (h.contDiffOn_open.contDiffAt (hU.mem_nhds ⟨ht, hax, hxb⟩)).differentiableAt one_ne_zero
  have hcomp : HasDerivAt (fun τ ↦ f x τ) (fderiv ℝ (Function.uncurry f) (x, t) (0, 1)) t :=
    hdiff.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  simpa [hcomp.deriv] using hcomp

/-- Joint continuity of `∂_t f` on the open strip when the boundary curves are continuous. -/
theorem continuousOn_deriv_t (h : IsStripClassical a b f)
    (ha : ContinuousOn a (Set.Ici 0)) (hb : ContinuousOn b (Set.Ici 0)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun τ ↦ f q.1 τ) q.2)
      {p : ℝ × ℝ | 0 < p.2 ∧ a p.2 < p.1 ∧ p.1 < b p.2} := by
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ a p.2 < p.1 ∧ p.1 < b p.2}
  have hU : IsOpen U := isOpen_stripOpen ha hb
  have hfderiv_cont : ContinuousOn (fderiv ℝ (Function.uncurry f)) U :=
    (h.contDiffOn_open.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr
      fun q hq ↦ (fderivWithin_of_isOpen hU hq).symm
  have happ : ContinuousOn (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) q (0, 1)) U :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).continuous.comp_continuousOn hfderiv_cont
  refine happ.congr fun q hq ↦ ?_
  have hdiff : DifferentiableAt ℝ (Function.uncurry f) q :=
    (h.contDiffOn_open.contDiffAt (hU.mem_nhds hq)).differentiableAt one_ne_zero
  exact (hdiff.hasFDerivAt.comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv

/-- Spatial differentiability within `[a(t), b(t)]` at every `x ∈ [a(t), b(t)]` for `t > 0`. -/
theorem hasDerivWithinAt_Icc (h : IsStripClassical a b f) {t x : ℝ} (ht : 0 < t)
    (hx : x ∈ Set.Icc (a t) (b t)) :
    HasDerivWithinAt (fun y ↦ f y t) (spatialSlope f a b x t) (Set.Icc (a t) (b t)) x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simpa [spatialSlope_def] using (h.differentiableWithinAt_left ht).hasDerivWithinAt
  · rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · simpa [spatialSlope_def] using (h.differentiableWithinAt_right ht).hasDerivWithinAt
    · have hd : DifferentiableAt ℝ (fun y ↦ f y t) x :=
        (h.contDiffAt_x ht hax hxb).differentiableAt (by norm_num)
      rw [spatialSlope_eq_deriv_of_mem_Ioo ⟨hax, hxb⟩]; exact hd.hasDerivAt.hasDerivWithinAt

/-- Interior differentiability of `y ↦ spatialSlope f a b y t` at `x ∈ (a(t), b(t))` with
derivative equal to the second spatial derivative. -/
theorem hasDerivAt_spatialSlope (h : IsStripClassical a b f) {t x : ℝ} (ht : 0 < t)
    (hax : a t < x) (hxb : x < b t) :
    HasDerivAt (fun y ↦ spatialSlope f a b y t)
      (deriv (fun y ↦ deriv (fun z ↦ f z t) y) x) x := by
  have hd : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ f z t) y) x :=
    ((h.contDiffAt_x ht hax hxb).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev : (fun y ↦ spatialSlope f a b y t) =ᶠ[𝓝 x] (fun y ↦ deriv (fun z ↦ f z t) y) :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hax hxb)
      fun _ hy ↦ spatialSlope_eq_deriv_of_mem_Ioo hy
  exact hd.hasDerivAt.congr_of_eventuallyEq hev

end
end IsStripClassical

/-- `(F2)` regularity of `f₀`: `IsStripClassical` on both `I_a = (xL, xUnder)` and
`I_b = (xUnder, xOver)`. -/
def IsSolutionF0Reg (p : TCLParams) (xUnder xOver : ℝ → ℝ) (f₀ : ℝ → ℝ → ℝ) : Prop :=
  IsStripClassical (fun _ ↦ p.xL) xUnder f₀ ∧ IsStripClassical xUnder xOver f₀

@[simp, grind =]
theorem isSolutionF0Reg_iff (p : TCLParams) (xUnder xOver : ℝ → ℝ) (f₀ : ℝ → ℝ → ℝ) :
    IsSolutionF0Reg p xUnder xOver f₀ ↔
      IsStripClassical (fun _ ↦ p.xL) xUnder f₀ ∧ IsStripClassical xUnder xOver f₀ := by rfl

/-- `(F3)` regularity of `f₁`: `IsStripClassical` on both `I_b = (xUnder, xOver)` and
`I_c = (xOver, xH)`. -/
def IsSolutionF1Reg (p : TCLParams) (xUnder xOver : ℝ → ℝ) (f₁ : ℝ → ℝ → ℝ) : Prop :=
  IsStripClassical xUnder xOver f₁ ∧ IsStripClassical xOver (fun _ ↦ p.xH) f₁

@[simp, grind =]
theorem isSolutionF1Reg_iff (p : TCLParams) (xUnder xOver : ℝ → ℝ) (f₁ : ℝ → ℝ → ℝ) :
    IsSolutionF1Reg p xUnder xOver f₁ ↔
      IsStripClassical xUnder xOver f₁ ∧ IsStripClassical xOver (fun _ ↦ p.xH) f₁ := by rfl

private lemma continuousAt_of_continuousOn_Icc_glue {g : ℝ → ℝ} {a b c : ℝ}
    (hab : a < b) (hbc : b < c)
    (h1 : ContinuousOn g (Set.Icc a b)) (h2 : ContinuousOn g (Set.Icc b c)) :
    ContinuousAt g b := by
  have hmem : Set.Icc a b ∪ Set.Icc b c ∈ 𝓝 b := by
    filter_upwards [Ioo_mem_nhds hab hbc] with x hx
    rcases le_total x b with hxb | hbx
    · exact Or.inl ⟨hx.1.le, hxb⟩
    · exact Or.inr ⟨hbx, hx.2.le⟩
  exact (h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc).continuousAt hmem

/-- Continuity of `x ↦ f₀ x t` at `xUnder t` for `t ≥ 0`. -/
theorem IsSolutionF0Reg.continuousAt_xUnder {p : TCLParams} {xUnder xOver u : ℝ → ℝ}
    {f₀ : ℝ → ℝ → ℝ} (hdb : IsDeadbandCurves p xUnder xOver u)
    (hf₀ : IsSolutionF0Reg p xUnder xOver f₀) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousAt (fun y ↦ f₀ y t) (xUnder t) := by
  rw [isSolutionF0Reg_iff] at hf₀
  exact continuousAt_of_continuousOn_Icc_glue (hdb.xL_lt_xUnder ht) (hdb.xUnder_lt_xOver ht)
    (hf₀.1.continuousOn_Icc ht) (hf₀.2.continuousOn_Icc ht)

/-- Continuity of `x ↦ f₁ x t` at `xOver t` for `t ≥ 0`. -/
theorem IsSolutionF1Reg.continuousAt_xOver {p : TCLParams} {xUnder xOver u : ℝ → ℝ}
    {f₁ : ℝ → ℝ → ℝ} (hdb : IsDeadbandCurves p xUnder xOver u)
    (hf₁ : IsSolutionF1Reg p xUnder xOver f₁) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousAt (fun y ↦ f₁ y t) (xOver t) := by
  rw [isSolutionF1Reg_iff] at hf₁
  exact continuousAt_of_continuousOn_Icc_glue (hdb.xUnder_lt_xOver ht) (hdb.xOver_lt_xH ht)
    (hf₁.1.continuousOn_Icc ht) (hf₁.2.continuousOn_Icc ht)

/-- `(F1)` continuity and nonnegativity of initial data `(f0a0, f0b0, f1b0, f1c0)`. -/
def IsInitialNonneg (p : TCLParams) (xUnder xOver : ℝ → ℝ)
    (f0a0 f0b0 f1b0 f1c0 : ℝ → ℝ) : Prop :=
  ContinuousOn f0a0 (Set.Icc p.xL (xUnder 0)) ∧ (∀ x ∈ Set.Icc p.xL (xUnder 0), 0 ≤ f0a0 x) ∧
  ContinuousOn f0b0 (Set.Icc (xUnder 0) (xOver 0)) ∧
  (∀ x ∈ Set.Icc (xUnder 0) (xOver 0), 0 ≤ f0b0 x) ∧
  ContinuousOn f1b0 (Set.Icc (xUnder 0) (xOver 0)) ∧
  (∀ x ∈ Set.Icc (xUnder 0) (xOver 0), 0 ≤ f1b0 x) ∧
  ContinuousOn f1c0 (Set.Icc (xOver 0) p.xH) ∧ (∀ x ∈ Set.Icc (xOver 0) p.xH, 0 ≤ f1c0 x)

@[simp, grind =]
theorem isInitialNonneg_iff (p : TCLParams) (xUnder xOver : ℝ → ℝ)
    (f0a0 f0b0 f1b0 f1c0 : ℝ → ℝ) :
    IsInitialNonneg p xUnder xOver f0a0 f0b0 f1b0 f1c0 ↔
      ContinuousOn f0a0 (Set.Icc p.xL (xUnder 0)) ∧
      (∀ x ∈ Set.Icc p.xL (xUnder 0), 0 ≤ f0a0 x) ∧
      ContinuousOn f0b0 (Set.Icc (xUnder 0) (xOver 0)) ∧
      (∀ x ∈ Set.Icc (xUnder 0) (xOver 0), 0 ≤ f0b0 x) ∧
      ContinuousOn f1b0 (Set.Icc (xUnder 0) (xOver 0)) ∧
      (∀ x ∈ Set.Icc (xUnder 0) (xOver 0), 0 ≤ f1b0 x) ∧
      ContinuousOn f1c0 (Set.Icc (xOver 0) p.xH) ∧
      (∀ x ∈ Set.Icc (xOver 0) p.xH, 0 ≤ f1c0 x) := by rfl

/-- Initial conditions at `t = 0` for `f₀` and `f₁`. -/
def SatisfiesICs (p : TCLParams) (xUnder xOver : ℝ → ℝ)
    (f0a0 f0b0 f1b0 f1c0 : ℝ → ℝ) (f₀ f₁ : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc p.xL (xUnder 0), f₀ x 0 = f0a0 x) ∧
  (∀ x ∈ Set.Icc (xUnder 0) (xOver 0), f₀ x 0 = f0b0 x) ∧
  (∀ x ∈ Set.Icc (xUnder 0) (xOver 0), f₁ x 0 = f1b0 x) ∧
  (∀ x ∈ Set.Icc (xOver 0) p.xH, f₁ x 0 = f1c0 x)

@[simp, grind =]
theorem satisfiesICs_iff (p : TCLParams) (xUnder xOver : ℝ → ℝ)
    (f0a0 f0b0 f1b0 f1c0 : ℝ → ℝ) (f₀ f₁ : ℝ → ℝ → ℝ) :
    SatisfiesICs p xUnder xOver f0a0 f0b0 f1b0 f1c0 f₀ f₁ ↔
      (∀ x ∈ Set.Icc p.xL (xUnder 0), f₀ x 0 = f0a0 x) ∧
      (∀ x ∈ Set.Icc (xUnder 0) (xOver 0), f₀ x 0 = f0b0 x) ∧
      (∀ x ∈ Set.Icc (xUnder 0) (xOver 0), f₁ x 0 = f1b0 x) ∧
      (∀ x ∈ Set.Icc (xOver 0) p.xH, f₁ x 0 = f1c0 x) := by rfl

/-! ### 5. Coupled Fokker-Planck PDE system and expanded form -/

/-- Coupled Fokker-Planck PDE system for `(f₀, f₁)` on `I_a × ℝ_{>0}`, `I_b × ℝ_{>0}`, and
`I_c × ℝ_{>0}`. -/
def SatisfiesTCL_PDEs (p : TCLParams) (xa u xUnder xOver : ℝ → ℝ)
    (g : ℝ → ℝ → ℝ) (f₀ f₁ : ℝ → ℝ → ℝ) : Prop :=
  (∀ ⦃x t : ℝ⦄, 0 < t → p.xL < x → x < xUnder t → deriv (fun τ ↦ f₀ x τ) t = deriv (fun y ↦
    (p.σ ^ 2 / 2) * deriv (fun z ↦ f₀ z t) y - (driftAlpha0 p xa y t - u t) * f₀ y t) x) ∧
  (∀ ⦃x t : ℝ⦄, 0 < t → xUnder t < x → x < xOver t → deriv (fun τ ↦ f₀ x τ) t = deriv (fun y ↦
    (p.σ ^ 2 / 2) * deriv (fun z ↦ f₀ z t) y - (driftAlpha0 p xa y t - u t) * f₀ y t) x -
    g (f₀ x t) (f₁ x t)) ∧
  (∀ ⦃x t : ℝ⦄, 0 < t → xUnder t < x → x < xOver t → deriv (fun τ ↦ f₁ x τ) t = deriv (fun y ↦
    (p.σ ^ 2 / 2) * deriv (fun z ↦ f₁ z t) y - (driftAlpha1 p xa y t - u t) * f₁ y t) x +
    g (f₀ x t) (f₁ x t)) ∧
  (∀ ⦃x t : ℝ⦄, 0 < t → xOver t < x → x < p.xH → deriv (fun τ ↦ f₁ x τ) t = deriv (fun y ↦
    (p.σ ^ 2 / 2) * deriv (fun z ↦ f₁ z t) y - (driftAlpha1 p xa y t - u t) * f₁ y t) x)

@[simp, grind =]
theorem satisfiesTCL_PDEs_iff (p : TCLParams) (xa u xUnder xOver : ℝ → ℝ)
    (g : ℝ → ℝ → ℝ) (f₀ f₁ : ℝ → ℝ → ℝ) :
    SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁ ↔
      (∀ ⦃x t : ℝ⦄, 0 < t → p.xL < x → x < xUnder t → deriv (fun τ ↦ f₀ x τ) t = deriv (fun y ↦
        (p.σ ^ 2 / 2) * deriv (fun z ↦ f₀ z t) y - (driftAlpha0 p xa y t - u t) * f₀ y t) x) ∧
      (∀ ⦃x t : ℝ⦄, 0 < t → xUnder t < x → x < xOver t → deriv (fun τ ↦ f₀ x τ) t = deriv (fun y ↦
        (p.σ ^ 2 / 2) * deriv (fun z ↦ f₀ z t) y - (driftAlpha0 p xa y t - u t) * f₀ y t) x -
        g (f₀ x t) (f₁ x t)) ∧
      (∀ ⦃x t : ℝ⦄, 0 < t → xUnder t < x → x < xOver t → deriv (fun τ ↦ f₁ x τ) t = deriv (fun y ↦
        (p.σ ^ 2 / 2) * deriv (fun z ↦ f₁ z t) y - (driftAlpha1 p xa y t - u t) * f₁ y t) x +
        g (f₀ x t) (f₁ x t)) ∧
      (∀ ⦃x t : ℝ⦄, 0 < t → xOver t < x → x < p.xH → deriv (fun τ ↦ f₁ x τ) t = deriv (fun y ↦
        (p.σ ^ 2 / 2) * deriv (fun z ↦ f₁ z t) y -
          (driftAlpha1 p xa y t - u t) * f₁ y t) x) := by rfl

/-- Second-order expansion of `∂_x ((σ² / 2) ∂_x f - (α - u) f)`. -/
theorem deriv_probFlow_eq (p : TCLParams) {α : ℝ → ℝ → ℝ} (u : ℝ → ℝ)
    {f : ℝ → ℝ → ℝ} {x t α' : ℝ}
    (hf : ContDiffAt ℝ 2 (fun y ↦ f y t) x) (hα : HasDerivAt (fun y ↦ α y t) α' x) :
    deriv (fun y ↦ (p.σ ^ 2 / 2) * deriv (fun z ↦ f z t) y - (α y t - u t) * f y t) x =
      (p.σ ^ 2 / 2) * deriv (fun y ↦ deriv (fun z ↦ f z t) y) x -
        (α x t - u t) * deriv (fun z ↦ f z t) x - α' * f x t := by
  have hf_diff : DifferentiableAt ℝ (fun y ↦ f y t) x := hf.differentiableAt (by norm_num)
  have hf'_diff : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ f z t) y) x :=
    (hf.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd1 : HasDerivAt (fun y ↦ (p.σ ^ 2 / 2) * deriv (fun z ↦ f z t) y)
      ((p.σ ^ 2 / 2) * deriv (fun y ↦ deriv (fun z ↦ f z t) y) x) x :=
    hf'_diff.hasDerivAt.const_mul (p.σ ^ 2 / 2)
  have hd2 : HasDerivAt (fun y ↦ (α y t - u t) * f y t)
      (α' * f x t + (α x t - u t) * deriv (fun z ↦ f z t) x) x :=
    (hα.sub_const (u t)).fun_mul hf_diff.hasDerivAt
  rw [(hd1.fun_sub hd2).deriv]; ring

section ExpandedPDEs
variable {p : TCLParams} {xa u xUnder xOver : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {f₀ f₁ : ℝ → ℝ → ℝ}

/-- Expanded second-order PDE for `f₀` on `I_a × ℝ_{>0}`. -/
theorem pde_expanded_f0_Ia (hreg : IsSolutionF0Reg p xUnder xOver f₀)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    {x t : ℝ} (ht : 0 < t) (hLx : p.xL < x) (hxU : x < xUnder t) :
    deriv (fun τ ↦ f₀ x τ) t =
      (p.σ ^ 2 / 2) * deriv (fun y ↦ deriv (fun z ↦ f₀ z t) y) x -
        (driftAlpha0 p xa x t - u t) * deriv (fun z ↦ f₀ z t) x -
        deriv (fun y ↦ driftAlpha0 p xa y t) x * f₀ x t := by
  rw [isSolutionF0Reg_iff] at hreg; rw [satisfiesTCL_PDEs_iff] at hpde
  have hexp := deriv_probFlow_eq p u (hreg.1.contDiffAt_x ht hLx hxU)
    (hasDerivAt_driftAlpha0_x p xa x t)
  rw [hpde.1 ht hLx hxU, hexp, deriv_driftAlpha0_x]

/-- Expanded second-order PDE for `f₀` on `I_b × ℝ_{>0}`. -/
theorem pde_expanded_f0_Ib (hreg : IsSolutionF0Reg p xUnder xOver f₀)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    {x t : ℝ} (ht : 0 < t) (hUx : xUnder t < x) (hxO : x < xOver t) :
    deriv (fun τ ↦ f₀ x τ) t =
      (p.σ ^ 2 / 2) * deriv (fun y ↦ deriv (fun z ↦ f₀ z t) y) x -
        (driftAlpha0 p xa x t - u t) * deriv (fun z ↦ f₀ z t) x -
        deriv (fun y ↦ driftAlpha0 p xa y t) x * f₀ x t - g (f₀ x t) (f₁ x t) := by
  rw [isSolutionF0Reg_iff] at hreg; rw [satisfiesTCL_PDEs_iff] at hpde
  have hexp := deriv_probFlow_eq p u (hreg.2.contDiffAt_x ht hUx hxO)
    (hasDerivAt_driftAlpha0_x p xa x t)
  rw [hpde.2.1 ht hUx hxO, hexp, deriv_driftAlpha0_x]

/-- Expanded second-order PDE for `f₁` on `I_b × ℝ_{>0}`. -/
theorem pde_expanded_f1_Ib (hreg : IsSolutionF1Reg p xUnder xOver f₁)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    {x t : ℝ} (ht : 0 < t) (hUx : xUnder t < x) (hxO : x < xOver t) :
    deriv (fun τ ↦ f₁ x τ) t =
      (p.σ ^ 2 / 2) * deriv (fun y ↦ deriv (fun z ↦ f₁ z t) y) x -
        (driftAlpha1 p xa x t - u t) * deriv (fun z ↦ f₁ z t) x -
        deriv (fun y ↦ driftAlpha1 p xa y t) x * f₁ x t + g (f₀ x t) (f₁ x t) := by
  rw [isSolutionF1Reg_iff] at hreg; rw [satisfiesTCL_PDEs_iff] at hpde
  have hexp := deriv_probFlow_eq p u (hreg.1.contDiffAt_x ht hUx hxO)
    (hasDerivAt_driftAlpha1_x p xa x t)
  rw [hpde.2.2.1 ht hUx hxO, hexp, deriv_driftAlpha1_x]

/-- Expanded second-order PDE for `f₁` on `I_c × ℝ_{>0}`. -/
theorem pde_expanded_f1_Ic (hreg : IsSolutionF1Reg p xUnder xOver f₁)
    (hpde : SatisfiesTCL_PDEs p xa u xUnder xOver g f₀ f₁)
    {x t : ℝ} (ht : 0 < t) (hOx : xOver t < x) (hxH : x < p.xH) :
    deriv (fun τ ↦ f₁ x τ) t =
      (p.σ ^ 2 / 2) * deriv (fun y ↦ deriv (fun z ↦ f₁ z t) y) x -
        (driftAlpha1 p xa x t - u t) * deriv (fun z ↦ f₁ z t) x -
        deriv (fun y ↦ driftAlpha1 p xa y t) x * f₁ x t := by
  rw [isSolutionF1Reg_iff] at hreg; rw [satisfiesTCL_PDEs_iff] at hpde
  have hexp := deriv_probFlow_eq p u (hreg.2.contDiffAt_x ht hOx hxH)
    (hasDerivAt_driftAlpha1_x p xa x t)
  rw [hpde.2.2.2 ht hOx hxH, hexp, deriv_driftAlpha1_x]

end ExpandedPDEs

/-! ### 6. Boundary conditions and equivalence -/

/-- Probability-flux boundary conditions for `(f₀, f₁)` at `xL`, `xUnder`, `xOver`, and `xH`
for all `t > 0`. -/
def SatisfiesFluxBCs (p : TCLParams) (xa u xUnder xOver : ℝ → ℝ)
    (f₀ f₁ : ℝ → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t →
    probFlow p (driftAlpha0 p xa) u (f₀ p.xL t)
      (spatialSlope f₀ (fun _ ↦ p.xL) xUnder p.xL t) p.xL t = 0 ∧
    probFlow p (driftAlpha0 p xa) u (f₀ (xUnder t) t)
      (spatialSlope f₀ (fun _ ↦ p.xL) xUnder (xUnder t) t) (xUnder t) t =
      probFlow p (driftAlpha0 p xa) u (f₀ (xUnder t) t)
        (spatialSlope f₀ xUnder xOver (xUnder t) t) (xUnder t) t +
      probFlow p (driftAlpha1 p xa) u (f₁ (xUnder t) t)
        (spatialSlope f₁ xUnder xOver (xUnder t) t) (xUnder t) t ∧
    ContinuousAt (fun y ↦ f₀ y t) (xUnder t) ∧ f₀ (xOver t) t = 0 ∧
    f₁ (xUnder t) t = 0 ∧ ContinuousAt (fun y ↦ f₁ y t) (xOver t) ∧
    probFlow p (driftAlpha1 p xa) u (f₁ (xOver t) t)
      (spatialSlope f₁ xOver (fun _ ↦ p.xH) (xOver t) t) (xOver t) t =
      probFlow p (driftAlpha0 p xa) u (f₀ (xOver t) t)
        (spatialSlope f₀ xUnder xOver (xOver t) t) (xOver t) t +
      probFlow p (driftAlpha1 p xa) u (f₁ (xOver t) t)
        (spatialSlope f₁ xUnder xOver (xOver t) t) (xOver t) t ∧
    probFlow p (driftAlpha1 p xa) u (f₁ p.xH t)
      (spatialSlope f₁ xOver (fun _ ↦ p.xH) p.xH t) p.xH t = 0 ∧
    probFlow p (driftAlpha0 p xa) u (f₀ (xUnder t) t)
      (spatialSlope f₀ xUnder xOver (xUnder t) t) (xUnder t) t <
      probFlow p (driftAlpha0 p xa) u (f₀ (xUnder t) t)
        (spatialSlope f₀ (fun _ ↦ p.xL) xUnder (xUnder t) t) (xUnder t) t ∧
    probFlow p (driftAlpha1 p xa) u (f₁ (xOver t) t)
      (spatialSlope f₁ xOver (fun _ ↦ p.xH) (xOver t) t) (xOver t) t <
      probFlow p (driftAlpha1 p xa) u (f₁ (xOver t) t)
        (spatialSlope f₁ xUnder xOver (xOver t) t) (xOver t) t

@[simp, grind =]
theorem satisfiesFluxBCs_iff (p : TCLParams) (xa u xUnder xOver : ℝ → ℝ)
    (f₀ f₁ : ℝ → ℝ → ℝ) :
    SatisfiesFluxBCs p xa u xUnder xOver f₀ f₁ ↔
      ∀ t : ℝ, 0 < t →
        probFlow p (driftAlpha0 p xa) u (f₀ p.xL t)
          (spatialSlope f₀ (fun _ ↦ p.xL) xUnder p.xL t) p.xL t = 0 ∧
        probFlow p (driftAlpha0 p xa) u (f₀ (xUnder t) t)
          (spatialSlope f₀ (fun _ ↦ p.xL) xUnder (xUnder t) t) (xUnder t) t =
          probFlow p (driftAlpha0 p xa) u (f₀ (xUnder t) t)
            (spatialSlope f₀ xUnder xOver (xUnder t) t) (xUnder t) t +
          probFlow p (driftAlpha1 p xa) u (f₁ (xUnder t) t)
            (spatialSlope f₁ xUnder xOver (xUnder t) t) (xUnder t) t ∧
        ContinuousAt (fun y ↦ f₀ y t) (xUnder t) ∧ f₀ (xOver t) t = 0 ∧
        f₁ (xUnder t) t = 0 ∧ ContinuousAt (fun y ↦ f₁ y t) (xOver t) ∧
        probFlow p (driftAlpha1 p xa) u (f₁ (xOver t) t)
          (spatialSlope f₁ xOver (fun _ ↦ p.xH) (xOver t) t) (xOver t) t =
          probFlow p (driftAlpha0 p xa) u (f₀ (xOver t) t)
            (spatialSlope f₀ xUnder xOver (xOver t) t) (xOver t) t +
          probFlow p (driftAlpha1 p xa) u (f₁ (xOver t) t)
            (spatialSlope f₁ xUnder xOver (xOver t) t) (xOver t) t ∧
        probFlow p (driftAlpha1 p xa) u (f₁ p.xH t)
          (spatialSlope f₁ xOver (fun _ ↦ p.xH) p.xH t) p.xH t = 0 ∧
        probFlow p (driftAlpha0 p xa) u (f₀ (xUnder t) t)
          (spatialSlope f₀ xUnder xOver (xUnder t) t) (xUnder t) t <
          probFlow p (driftAlpha0 p xa) u (f₀ (xUnder t) t)
            (spatialSlope f₀ (fun _ ↦ p.xL) xUnder (xUnder t) t) (xUnder t) t ∧
        probFlow p (driftAlpha1 p xa) u (f₁ (xOver t) t)
          (spatialSlope f₁ xOver (fun _ ↦ p.xH) (xOver t) t) (xOver t) t <
          probFlow p (driftAlpha1 p xa) u (f₁ (xOver t) t)
            (spatialSlope f₁ xUnder xOver (xOver t) t) (xOver t) t := by rfl

/-- Spatial-derivative boundary conditions for `(f₀, f₁)` at `xL`, `xUnder`, `xOver`, and `xH`
for all `t > 0`. -/
def SatisfiesDerivBCs (p : TCLParams) (xa u xUnder xOver : ℝ → ℝ)
    (f₀ f₁ : ℝ → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t →
    (p.σ ^ 2 / 2) * spatialSlope f₀ (fun _ ↦ p.xL) xUnder p.xL t =
      (driftAlpha0 p xa p.xL t - u t) * f₀ p.xL t ∧
    spatialSlope f₀ (fun _ ↦ p.xL) xUnder (xUnder t) t =
      spatialSlope f₀ xUnder xOver (xUnder t) t + spatialSlope f₁ xUnder xOver (xUnder t) t ∧
    ContinuousAt (fun y ↦ f₀ y t) (xUnder t) ∧ f₀ (xOver t) t = 0 ∧
    f₁ (xUnder t) t = 0 ∧ ContinuousAt (fun y ↦ f₁ y t) (xOver t) ∧
    spatialSlope f₁ xOver (fun _ ↦ p.xH) (xOver t) t =
      spatialSlope f₀ xUnder xOver (xOver t) t + spatialSlope f₁ xUnder xOver (xOver t) t ∧
    (p.σ ^ 2 / 2) * spatialSlope f₁ xOver (fun _ ↦ p.xH) p.xH t =
      (driftAlpha1 p xa p.xH t - u t) * f₁ p.xH t ∧
    0 < spatialSlope f₁ xUnder xOver (xUnder t) t ∧
    spatialSlope f₀ xUnder xOver (xOver t) t < 0

@[simp, grind =]
theorem satisfiesDerivBCs_iff (p : TCLParams) (xa u xUnder xOver : ℝ → ℝ)
    (f₀ f₁ : ℝ → ℝ → ℝ) :
    SatisfiesDerivBCs p xa u xUnder xOver f₀ f₁ ↔
      ∀ t : ℝ, 0 < t →
        (p.σ ^ 2 / 2) * spatialSlope f₀ (fun _ ↦ p.xL) xUnder p.xL t =
          (driftAlpha0 p xa p.xL t - u t) * f₀ p.xL t ∧
        spatialSlope f₀ (fun _ ↦ p.xL) xUnder (xUnder t) t =
          spatialSlope f₀ xUnder xOver (xUnder t) t +
          spatialSlope f₁ xUnder xOver (xUnder t) t ∧
        ContinuousAt (fun y ↦ f₀ y t) (xUnder t) ∧ f₀ (xOver t) t = 0 ∧
        f₁ (xUnder t) t = 0 ∧ ContinuousAt (fun y ↦ f₁ y t) (xOver t) ∧
        spatialSlope f₁ xOver (fun _ ↦ p.xH) (xOver t) t =
          spatialSlope f₀ xUnder xOver (xOver t) t +
          spatialSlope f₁ xUnder xOver (xOver t) t ∧
        (p.σ ^ 2 / 2) * spatialSlope f₁ xOver (fun _ ↦ p.xH) p.xH t =
          (driftAlpha1 p xa p.xH t - u t) * f₁ p.xH t ∧
        0 < spatialSlope f₁ xUnder xOver (xUnder t) t ∧
        spatialSlope f₀ xUnder xOver (xOver t) t < 0 := by rfl

/-- Equivalence between the probability-flux boundary conditions `SatisfiesFluxBCs` and the
spatial-derivative boundary conditions `SatisfiesDerivBCs`, using `p.σ > 0` and the vanishing
boundary values `f₀(xOver t, t) = 0` and `f₁(xUnder t, t) = 0`. -/
theorem satisfiesFluxBCs_iff_satisfiesDerivBCs (p : TCLParams) (xa u xUnder xOver : ℝ → ℝ)
    (f₀ f₁ : ℝ → ℝ → ℝ) :
    SatisfiesFluxBCs p xa u xUnder xOver f₀ f₁ ↔
      SatisfiesDerivBCs p xa u xUnder xOver f₀ f₁ := by
  rw [satisfiesFluxBCs_iff, satisfiesDerivBCs_iff]
  have hσ2 : 0 < p.σ ^ 2 / 2 := p.half_σ_sq_pos
  have hσ2_ne : p.σ ^ 2 / 2 ≠ 0 := p.half_σ_sq_ne_zero
  constructor <;> intro h t ht <;> have hbt := h t ht <;> simp only [probFlow_apply] at hbt ⊢
  · rcases hbt with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    rw [h5, mul_zero, sub_zero] at h2; rw [h4, mul_zero, sub_zero] at h7
    have h2' : spatialSlope f₀ (fun _ ↦ p.xL) xUnder (xUnder t) t =
        spatialSlope f₀ xUnder xOver (xUnder t) t +
        spatialSlope f₁ xUnder xOver (xUnder t) t := mul_left_cancel₀ hσ2_ne (by linarith)
    have h7' : spatialSlope f₁ xOver (fun _ ↦ p.xH) (xOver t) t =
        spatialSlope f₀ xUnder xOver (xOver t) t +
        spatialSlope f₁ xUnder xOver (xOver t) t := mul_left_cancel₀ hσ2_ne (by linarith)
    have h9' : 0 < spatialSlope f₁ xUnder xOver (xUnder t) t :=
      (mul_pos_iff_of_pos_left hσ2).mp (by linarith)
    have h10' : spatialSlope f₀ xUnder xOver (xOver t) t < 0 := by
      by_contra hle; rw [not_lt] at hle
      have : 0 ≤ (p.σ ^ 2 / 2) * spatialSlope f₀ xUnder xOver (xOver t) t :=
        mul_nonneg hσ2.le hle
      linarith
    exact ⟨sub_eq_zero.mp h1, h2', h3, h4, h5, h6, h7', sub_eq_zero.mp h8, h9', h10'⟩
  · rcases hbt with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    have h2_mul := congrArg ((p.σ ^ 2 / 2) * ·) h2
    have h7_mul := congrArg ((p.σ ^ 2 / 2) * ·) h7
    refine ⟨sub_eq_zero.mpr h1, ?_, h3, h4, h5, h6, ?_, sub_eq_zero.mpr h8, ?_, ?_⟩
    · rw [h5, mul_zero, sub_zero]; linarith
    · rw [h4, mul_zero, sub_zero]; linarith
    · have hmul : 0 < (p.σ ^ 2 / 2) * spatialSlope f₁ xUnder xOver (xUnder t) t :=
        mul_pos hσ2 h9
      linarith
    · have hmul : (p.σ ^ 2 / 2) * spatialSlope f₀ xUnder xOver (xOver t) t < 0 :=
        mul_neg_of_pos_of_neg hσ2 h10
      linarith

/-! ### 7. Total power demand and non-vacuity witnesses -/

/-- Total aggregate power demand `y_total(t) = (P / η) ∫_{xUnder t}^{xH} f₁(x, t) dx`. -/
noncomputable def totalPower (p : TCLParams) (xUnder : ℝ → ℝ)
    (f₁ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (p.P / p.η) * ∫ x in xUnder t..p.xH, f₁ x t

theorem totalPower_def (p : TCLParams) (xUnder : ℝ → ℝ) (f₁ : ℝ → ℝ → ℝ) (t : ℝ) :
    totalPower p xUnder f₁ t = (p.P / p.η) * ∫ x in xUnder t..p.xH, f₁ x t := by rfl

/-- Concrete physical parameter bundle with `R = 2`, `C = 10`, `P = 14`, `η = 5 / 2`, `σ = 1 / 2`,
`xL = 15`, `xH = 25`, and `δ₀ = 1 / 2`. -/
noncomputable def table1TCLParams : TCLParams :=
  { R := 2, C := 10, P := 14, η := 5 / 2, σ := 1 / 2, xL := 15, xH := 25, δ₀ := 1 / 2
    hR := by norm_num, hC := by norm_num, hP := by norm_num, hη := by norm_num
    hσ := by norm_num, hxLH := by norm_num, hδ₀ := by norm_num }

theorem table1TCLParams_def :
    table1TCLParams =
      { R := 2, C := 10, P := 14, η := 5 / 2, σ := 1 / 2, xL := 15, xH := 25, δ₀ := 1 / 2
        hR := by norm_num, hC := by norm_num, hP := by norm_num, hη := by norm_num
        hσ := by norm_num, hxLH := by norm_num, hδ₀ := by norm_num } := by rfl

/-- Non-vacuity witness for `IsDeadbandCurves` centered at `x_sp = 20` on `table1TCLParams`. -/
theorem isDeadbandCurves_table1_witness :
    IsDeadbandCurves table1TCLParams (fun _ ↦ 79 / 4) (fun _ ↦ 81 / 4) (fun _ ↦ 0) := by
  refine ⟨fun _ _ ↦ ⟨?_, ?_, ?_⟩, fun _ _ ↦ ?_, continuousOn_const, fun t _ ↦ ⟨?_, ?_⟩⟩
  · simp only [table1TCLParams]; norm_num
  · norm_num
  · simp only [table1TCLParams]; norm_num
  · simp only [table1TCLParams]; norm_num
  · exact (hasDerivAt_const t (79 / 4 : ℝ)).hasDerivWithinAt
  · exact (hasDerivAt_const t (81 / 4 : ℝ)).hasDerivWithinAt

/-- Non-vacuity witness for `IsForcedSwitchFlux` (`g(s, τ) = (1/4)(s²/(1+s²) - τ²/(1+τ²))`). -/
theorem isForcedSwitchFlux_witness :
    IsForcedSwitchFlux (fun s τ : ℝ ↦ (1 / 4) * (s ^ 2 / (1 + s ^ 2) - τ ^ 2 / (1 + τ ^ 2))) := by
  let h : ℝ → ℝ := fun z ↦ z ^ 2 / (1 + z ^ 2)
  have hden : ∀ z : ℝ, 1 + z ^ 2 ≠ 0 := fun z ↦ by positivity
  have hh_cd : ContDiff ℝ 1 h :=
    (contDiff_id.pow 2).div (contDiff_const.add (contDiff_id.pow 2)) hden
  have hg_cd : ContDiff ℝ 1 (Function.uncurry fun s τ : ℝ ↦ (1 / 4) * (h s - h τ)) :=
    contDiff_const.mul ((hh_cd.comp contDiff_fst).sub (hh_cd.comp contDiff_snd))
  have hh_deriv : ∀ z : ℝ, HasDerivAt h (2 * z / (1 + z ^ 2) ^ 2) z := fun z ↦ by
    have hnum : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
    have hden_d : HasDerivAt (fun w : ℝ ↦ 1 + w ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_const z (1 : ℝ)).fun_add (hasDerivAt_pow 2 z)
    convert hnum.div hden_d (hden z) using 1
    field_simp [hden z]; ring
  have hh_bound : ∀ z : ℝ, |2 * z / (1 + z ^ 2) ^ 2| ≤ 1 := fun z ↦ by
    have hpos : 0 < (1 + z ^ 2) ^ 2 := by positivity
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    have h2z : |2 * z| ≤ 1 + z ^ 2 := by
      rw [abs_mul, abs_of_pos two_pos]; nlinarith [sq_nonneg (|z| - 1), sq_abs z]
    exact h2z.trans (by nlinarith [sq_nonneg z])
  refine ⟨hg_cd, fun τ ↦ ?_, fun s ↦ ?_, fun s τ ↦ ?_⟩
  · have : 0 ≤ τ ^ 2 / (1 + τ ^ 2) := by positivity
    linarith
  · have : 0 ≤ s ^ 2 / (1 + s ^ 2) := by positivity
    linarith
  · have hs_d : HasDerivAt (fun s' ↦ (1 / 4 : ℝ) * (h s' - h τ))
        ((1 / 4) * (2 * s / (1 + s ^ 2) ^ 2)) s :=
      ((hh_deriv s).sub_const (h τ)).const_mul (1 / 4)
    have hτ_d : HasDerivAt (fun τ' ↦ (1 / 4 : ℝ) * (h s - h τ'))
        (-(1 / 4) * (2 * τ / (1 + τ ^ 2) ^ 2)) τ := by
      have h1 : HasDerivAt (fun τ' ↦ h s - h τ') (-(2 * τ / (1 + τ ^ 2) ^ 2)) τ := by
        simpa using (hasDerivAt_const τ (h s)).fun_sub (hh_deriv τ)
      simpa [neg_mul, one_div] using h1.const_mul (1 / 4 : ℝ)
    change |deriv (fun s' ↦ (1 / 4 : ℝ) * (h s' - h τ)) s| +
      |deriv (fun τ' ↦ (1 / 4 : ℝ) * (h s - h τ')) τ| ≤ 1
    rw [hs_d.deriv, hτ_d.deriv, abs_mul, abs_mul, abs_of_pos (by norm_num),
      show |-(1 / 4 : ℝ)| = 1 / 4 by norm_num]
    linarith [hh_bound s, hh_bound τ]

end Papers.arxiv_2310_07906
