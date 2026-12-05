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

public import Papers.arxiv_2310_07906.ClosedLoop

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Joint Stationary Fokker-Planck PDE Non-Vacuity Witness

Concrete stationary non-vacuity witness demonstrating that every standing hypothesis of the
closed-loop TCL problem
(`IsDeadbandCurves`, `IsForcedSwitchFlux`, `IsSolutionF0Reg`, `IsSolutionF1Reg`,
`SatisfiesTCL_PDEs`, `SatisfiesDerivBCs`, `SatisfiesFluxBCs`, `IsInitialNonneg`, `SatisfiesICs`,
unit initial total probability mass, feedback law `controlLaw`, and `IsLocallyEssBounded`
disturbance) is jointly inhabited on a genuine nontrivial Fokker-Planck solution with strictly
positive interior densities, nonzero boundary slopes, and total probability mass `1`.

## Main declarations

* `witnessTCLParams`, `witnessF0`, `witnessF1` (with `_def` unfolding lemmas).
* `tcl_pde_joint_witness`, `witness_closedLoop_ftiss`: full joint PDE and closed-loop
  non-vacuity witnesses.

## Source correspondence

* `TCL_arxiv.tex` (`arXiv:2310.07906v1`):
  joint inhabitation of Equations `\eqref{eq: pdes}`–`\eqref{eq: IC}`, `\eqref{eq: BC}`,
  `(G1)`–`(G3)`, `(U)`, `(F1)`–`(F3)`, and `\label{Prop-nonnegative}`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2310_07906

section Witness

private lemma isStripClassical_const_time_of_contDiff {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    {f : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (heq : ∀ x ∈ Set.Icc a₀ b₀, ∀ t : ℝ, 0 ≤ t → f x t = ψ x) :
    IsStripClassical (fun _ ↦ a₀) (fun _ ↦ b₀) f := by
  have hψ_diff : Differentiable ℝ ψ := hψ.differentiable two_ne_zero
  have hψ'_cont : Continuous (deriv ψ) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hψ).2.2.continuous
  rw [isStripClassical_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (hψ.continuous.comp continuous_fst).continuousOn.congr fun q hq ↦
      heq q.1 ⟨hq.2.1, hq.2.2⟩ q.2 hq.1
  · have hcd : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ ψ q.1) :=
      (hψ.of_le (by norm_num)).comp contDiff_fst
    exact hcd.contDiffOn.congr fun q hq ↦ heq q.1 ⟨hq.2.1.le, hq.2.2.le⟩ q.2 hq.1.le
  · intro x t ht hax hxb
    exact hψ.contDiffAt.congr_of_eventuallyEq <|
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hax hxb)
        fun y hy ↦ heq y ⟨hy.1.le, hy.2.le⟩ t ht.le
  · intro t ht
    have hslope_eq : ∀ x ∈ Set.Icc a₀ b₀,
        spatialSlope f (fun _ ↦ a₀) (fun _ ↦ b₀) x t = deriv ψ x := fun x hx ↦ by
      rw [spatialSlope_def, derivWithin_congr (fun y hy ↦ heq y hy t ht.le) (heq x hx t ht.le)]
      exact (hψ_diff x).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x hx)
    refine ⟨hψ'_cont.continuousOn.congr hslope_eq, ?_, ?_⟩
    · exact (hψ_diff a₀).differentiableWithinAt.congr_mono (fun y hy ↦ heq y hy t ht.le)
        (heq a₀ (Set.left_mem_Icc.mpr hab.le) t ht.le) Subset.rfl
    · exact (hψ_diff b₀).differentiableWithinAt.congr_mono (fun y hy ↦ heq y hy t ht.le)
        (heq b₀ (Set.right_mem_Icc.mpr hab.le) t ht.le) Subset.rfl
  · intro t₀ ht₀
    refine ⟨t₀ / 2, half_pos ht₀, 0, by linarith, fun x t ht_Icc hax hxb ↦ ?_⟩
    have hx_mem : x ∈ Set.Icc a₀ b₀ := ⟨hax.le, hxb.le⟩
    have ht_pos : 0 < t := lt_of_lt_of_le (by linarith) ht_Icc.1
    have hev : (fun τ ↦ f x τ) =ᶠ[𝓝 t] fun _ ↦ ψ x :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht_pos) fun τ hτ ↦ heq x hx_mem τ hτ.le
    rw [(hasDerivAt_const t (ψ x) |>.congr_of_eventuallyEq hev).deriv, abs_zero]

private noncomputable def witnessIntFac0 (y : ℝ) : ℝ := Real.exp (y ^ 2 / 4)

private noncomputable def witnessIntFac1 (y : ℝ) : ℝ := Real.exp ((y + 1) ^ 2 / 4)

private noncomputable def witnessC0 : ℝ := ∫ y in (0 : ℝ)..1, witnessIntFac0 y

private noncomputable def witnessC1 : ℝ := ∫ y in (0 : ℝ)..1, witnessIntFac1 y

private noncomputable def witnessPhi0a (x : ℝ) : ℝ :=
  witnessC0 * Real.exp (-x ^ 2 / 4)

private noncomputable def witnessPhi0b (x : ℝ) : ℝ :=
  (∫ y in x..1, witnessIntFac0 y) * Real.exp (-x ^ 2 / 4)

private noncomputable def witnessPhi1b (x : ℝ) : ℝ :=
  (∫ y in (0 : ℝ)..x, witnessIntFac1 y) * Real.exp (-(x + 1) ^ 2 / 4)

private noncomputable def witnessPhi1c (x : ℝ) : ℝ :=
  witnessC1 * Real.exp (-(x + 1) ^ 2 / 4)

private noncomputable def witnessRawF0 (x : ℝ) : ℝ :=
  if x ≤ 0 then witnessPhi0a x else witnessPhi0b x

private noncomputable def witnessRawF1 (x : ℝ) : ℝ :=
  if x ≤ 1 then witnessPhi1b x else witnessPhi1c x

private noncomputable def witnessMass : ℝ :=
  (∫ x in (-1 : ℝ)..0, witnessRawF0 x) + (∫ x in (0 : ℝ)..1, witnessRawF0 x) +
    (∫ x in (0 : ℝ)..1, witnessRawF1 x) + (∫ x in (1 : ℝ)..2, witnessRawF1 x)

/-- Concrete physical parameter bundle for the stationary joint PDE non-vacuity witness:
`R = C = P = η = 1`, `σ = 2`, `xL = -1`, `xH = 2`, `δ₀ = 1`. -/
noncomputable def witnessTCLParams : TCLParams :=
  { R := 1, C := 1, P := 1, η := 1, σ := 2, xL := -1, xH := 2, δ₀ := 1
    hR := one_pos, hC := one_pos, hP := one_pos, hη := one_pos
    hσ := two_pos, hxLH := by norm_num, hδ₀ := one_pos }

/-- Definitional unfolding of `witnessTCLParams`. -/
theorem witnessTCLParams_def :
    witnessTCLParams =
      { R := 1, C := 1, P := 1, η := 1, σ := 2, xL := -1, xH := 2, δ₀ := 1
        hR := one_pos, hC := one_pos, hP := one_pos, hη := one_pos
        hσ := two_pos, hxLH := by norm_num, hδ₀ := one_pos } := by rfl

/-- Normalized stationary OFF-state probability density `f₀(x, t)` for the joint witness. -/
noncomputable def witnessF0 (x _t : ℝ) : ℝ := witnessRawF0 x / witnessMass

/-- Time-invariance of `witnessF0`. -/
theorem witnessF0_apply_time (x t : ℝ) : witnessF0 x t = witnessF0 x 0 := by rfl

/-- Normalized stationary ON-state probability density `f₁(x, t)` for the joint witness. -/
noncomputable def witnessF1 (x _t : ℝ) : ℝ := witnessRawF1 x / witnessMass

/-- Time-invariance of `witnessF1`. -/
theorem witnessF1_apply_time (x t : ℝ) : witnessF1 x t = witnessF1 x 0 := by rfl

private lemma continuous_witnessIntFac0 : Continuous witnessIntFac0 := by
  unfold witnessIntFac0; fun_prop

private lemma continuous_witnessIntFac1 : Continuous witnessIntFac1 := by
  unfold witnessIntFac1; fun_prop

private lemma contDiff_witnessIntFac0 : ContDiff ℝ 2 witnessIntFac0 := by
  unfold witnessIntFac0
  exact ((contDiff_id.pow 2).div_const 4).exp

private lemma contDiff_witnessIntFac1 : ContDiff ℝ 2 witnessIntFac1 := by
  unfold witnessIntFac1
  exact (((contDiff_id.add contDiff_const).pow 2).div_const 4).exp

private lemma hasDerivAt_integral_right_cont {G : ℝ → ℝ} (hG : Continuous G) (c x : ℝ) :
    HasDerivAt (fun z ↦ ∫ y in c..z, G y) (G x) x :=
  intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable c x)
    (hG.stronglyMeasurableAtFilter volume (𝓝 x)) hG.continuousAt

private lemma contDiff_integral_right {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) (c : ℝ) :
    ContDiff ℝ 2 (fun z ↦ ∫ y in c..z, G y) := by
  refine (contDiff_succ_iff_deriv (n := 1)).mpr ⟨?_, by norm_num, ?_⟩
  · exact fun x ↦ (hasDerivAt_integral_right_cont hG.continuous c x).differentiableAt
  · have hd : deriv (fun z ↦ ∫ y in c..z, G y) = G := funext fun x ↦
      (hasDerivAt_integral_right_cont hG.continuous c x).deriv
    rw [hd]
    exact hG.of_le (by norm_num)

private lemma contDiff_witnessPhi0a : ContDiff ℝ 2 witnessPhi0a := by
  unfold witnessPhi0a
  exact contDiff_const.mul ((contDiff_id.pow 2).neg.div_const 4).exp

private lemma contDiff_witnessPhi0b : ContDiff ℝ 2 witnessPhi0b := by
  have hint_eq : witnessPhi0b =
      fun x ↦ (witnessC0 - ∫ y in (0 : ℝ)..x, witnessIntFac0 y) * Real.exp (-x ^ 2 / 4) := by
    ext x
    have h := intervalIntegral.integral_add_adjacent_intervals
      (continuous_witnessIntFac0.intervalIntegrable 0 x (μ := volume))
      (continuous_witnessIntFac0.intervalIntegrable x 1 (μ := volume))
    have hsub : (∫ y in x..1, witnessIntFac0 y) =
        witnessC0 - ∫ y in (0 : ℝ)..x, witnessIntFac0 y := by
      dsimp only [witnessC0]; linarith
    unfold witnessPhi0b
    rw [hsub]
  rw [hint_eq]
  exact (contDiff_const.sub (contDiff_integral_right contDiff_witnessIntFac0 0)).mul
    ((contDiff_id.pow 2).neg.div_const 4).exp

private lemma contDiff_witnessPhi1b : ContDiff ℝ 2 witnessPhi1b := by
  unfold witnessPhi1b
  exact (contDiff_integral_right contDiff_witnessIntFac1 0).mul
    (((contDiff_id.add contDiff_const).pow 2).neg.div_const 4).exp

private lemma contDiff_witnessPhi1c : ContDiff ℝ 2 witnessPhi1c := by
  unfold witnessPhi1c
  exact contDiff_const.mul (((contDiff_id.add contDiff_const).pow 2).neg.div_const 4).exp

private lemma hasDerivAt_witnessPhi0a (x : ℝ) :
    HasDerivAt witnessPhi0a (-(x / 2) * witnessPhi0a x) x := by
  have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (-z ^ 2 / 4))
      (-(x / 2) * Real.exp (-x ^ 2 / 4)) x := by
    have h1 : HasDerivAt (fun z : ℝ ↦ -z ^ 2 / 4) (-(x / 2)) x := by
      convert (((hasDerivAt_pow 2 x).neg).div_const 4) using 1; ring
    convert h1.exp using 1; ring
  change HasDerivAt (fun z ↦ witnessC0 * Real.exp (-z ^ 2 / 4)) _ x
  convert hexp.const_mul witnessC0 using 1
  unfold witnessPhi0a; ring

private lemma hasDerivAt_witnessPhi0b (x : ℝ) :
    HasDerivAt witnessPhi0b (-1 - (x / 2) * witnessPhi0b x) x := by
  have hint_eq : (fun z ↦ ∫ y in z..1, witnessIntFac0 y) =
      fun z ↦ witnessC0 - ∫ y in (0 : ℝ)..z, witnessIntFac0 y := funext fun z ↦ by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (continuous_witnessIntFac0.intervalIntegrable 0 z (μ := volume))
      (continuous_witnessIntFac0.intervalIntegrable z 1 (μ := volume))
    dsimp only [witnessC0]; linarith
  have hF : HasDerivAt (fun z ↦ ∫ y in z..1, witnessIntFac0 y) (-witnessIntFac0 x) x := by
    rw [hint_eq]
    simpa using (hasDerivAt_const x witnessC0).fun_sub
      (hasDerivAt_integral_right_cont continuous_witnessIntFac0 0 x)
  have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (-z ^ 2 / 4))
      (-(x / 2) * Real.exp (-x ^ 2 / 4)) x := by
    have h1 : HasDerivAt (fun z : ℝ ↦ -z ^ 2 / 4) (-(x / 2)) x := by
      convert (((hasDerivAt_pow 2 x).neg).div_const 4) using 1; ring
    convert h1.exp using 1; ring
  change HasDerivAt (fun z ↦ (∫ y in z..1, witnessIntFac0 y) * Real.exp (-z ^ 2 / 4)) _ x
  convert hF.mul hexp using 1
  unfold witnessPhi0b witnessIntFac0
  have hexp_mul : Real.exp (x ^ 2 / 4) * Real.exp (-x ^ 2 / 4) = 1 := by
    rw [← Real.exp_add, show x ^ 2 / 4 + -x ^ 2 / 4 = 0 by ring, Real.exp_zero]
  rw [show -Real.exp (x ^ 2 / 4) * Real.exp (-x ^ 2 / 4) =
    -(Real.exp (x ^ 2 / 4) * Real.exp (-x ^ 2 / 4)) by ring, hexp_mul]
  ring

private lemma hasDerivAt_witnessPhi1b (x : ℝ) :
    HasDerivAt witnessPhi1b (1 - ((x + 1) / 2) * witnessPhi1b x) x := by
  have hF := hasDerivAt_integral_right_cont continuous_witnessIntFac1 0 x
  have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (-(z + 1) ^ 2 / 4))
      (-((x + 1) / 2) * Real.exp (-(x + 1) ^ 2 / 4)) x := by
    have hlin : HasDerivAt (fun z : ℝ ↦ z + 1) 1 x := (hasDerivAt_id x).add_const 1
    have hsq : HasDerivAt (fun z : ℝ ↦ -(z + 1) ^ 2 / 4) (-((x + 1) / 2)) x := by
      convert (((hlin.pow 2).neg).div_const 4) using 1; ring
    convert hsq.exp using 1; ring
  change HasDerivAt
    (fun z ↦ (∫ y in (0 : ℝ)..z, witnessIntFac1 y) * Real.exp (-(z + 1) ^ 2 / 4)) _ x
  convert hF.mul hexp using 1
  unfold witnessPhi1b witnessIntFac1
  have hexp_mul : Real.exp ((x + 1) ^ 2 / 4) * Real.exp (-(x + 1) ^ 2 / 4) = 1 := by
    rw [← Real.exp_add, show (x + 1) ^ 2 / 4 + -(x + 1) ^ 2 / 4 = 0 by ring, Real.exp_zero]
  rw [hexp_mul]
  ring

private lemma hasDerivAt_witnessPhi1c (x : ℝ) :
    HasDerivAt witnessPhi1c (-((x + 1) / 2) * witnessPhi1c x) x := by
  have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (-(z + 1) ^ 2 / 4))
      (-((x + 1) / 2) * Real.exp (-(x + 1) ^ 2 / 4)) x := by
    have hlin : HasDerivAt (fun z : ℝ ↦ z + 1) 1 x := (hasDerivAt_id x).add_const 1
    have hsq : HasDerivAt (fun z : ℝ ↦ -(z + 1) ^ 2 / 4) (-((x + 1) / 2)) x := by
      convert (((hlin.pow 2).neg).div_const 4) using 1; ring
    convert hsq.exp using 1; ring
  change HasDerivAt (fun z ↦ witnessC1 * Real.exp (-(z + 1) ^ 2 / 4)) _ x
  convert hexp.const_mul witnessC1 using 1
  unfold witnessPhi1c; ring

private lemma witnessPhi0b_zero : witnessPhi0b 0 = witnessPhi0a 0 := by
  simp [witnessPhi0a, witnessPhi0b, witnessC0]

private lemma witnessPhi0b_one : witnessPhi0b 1 = 0 := by
  simp [witnessPhi0b]

private lemma witnessPhi1b_zero : witnessPhi1b 0 = 0 := by
  simp [witnessPhi1b]

private lemma witnessPhi1b_one : witnessPhi1b 1 = witnessPhi1c 1 := by
  simp [witnessPhi1b, witnessPhi1c, witnessC1]

private lemma witnessRawF0_eq_0a {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 0) :
    witnessRawF0 x = witnessPhi0a x := by
  simp [witnessRawF0, hx.2]

private lemma witnessRawF0_eq_0b {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    witnessRawF0 x = witnessPhi0b x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp [witnessRawF0, witnessPhi0b_zero]
  · simp [witnessRawF0, not_le.mpr hx_pos]

private lemma witnessRawF1_eq_1b {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    witnessRawF1 x = witnessPhi1b x := by
  simp [witnessRawF1, hx.2]

private lemma witnessRawF1_eq_1c {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 2) :
    witnessRawF1 x = witnessPhi1c x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
  · simp [witnessRawF1, witnessPhi1b_one]
  · simp [witnessRawF1, not_le.mpr hx_gt]

private lemma witnessC0_ge_one : 1 ≤ witnessC0 := by
  have h := intervalIntegral.integral_mono zero_le_one
    (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
    (continuous_witnessIntFac0.intervalIntegrable 0 1 (μ := volume))
    fun y ↦ Real.one_le_exp (by positivity)
  simpa [witnessC0] using h

private lemma witnessC1_ge_one : 1 ≤ witnessC1 := by
  have h := intervalIntegral.integral_mono zero_le_one
    (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
    (continuous_witnessIntFac1.intervalIntegrable 0 1 (μ := volume))
    fun y ↦ Real.one_le_exp (by positivity)
  simpa [witnessC1] using h

private lemma witnessRawF0_nonneg {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ witnessRawF0 x := by
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [witnessRawF0_eq_0a ⟨hx.1, hx0⟩]
    unfold witnessPhi0a
    exact mul_nonneg (zero_le_one.trans witnessC0_ge_one) (Real.exp_pos _).le
  · rw [witnessRawF0_eq_0b ⟨hx0.le, hx.2⟩]
    unfold witnessPhi0b
    have hint : 0 ≤ ∫ y in x..1, witnessIntFac0 y :=
      intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ (Real.exp_pos _).le
    exact mul_nonneg hint (Real.exp_pos _).le

private lemma witnessRawF1_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2) :
    0 ≤ witnessRawF1 x := by
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [witnessRawF1_eq_1b ⟨hx.1, hx1⟩]
    unfold witnessPhi1b
    have hint : 0 ≤ ∫ y in (0 : ℝ)..x, witnessIntFac1 y :=
      intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ (Real.exp_pos _).le
    exact mul_nonneg hint (Real.exp_pos _).le
  · rw [witnessRawF1_eq_1c ⟨hx1.le, hx.2⟩]
    unfold witnessPhi1c
    exact mul_nonneg (zero_le_one.trans witnessC1_ge_one) (Real.exp_pos _).le

private lemma witnessMass_pos : 0 < witnessMass := by
  have h0a_pos : 0 < ∫ x in (-1 : ℝ)..0, witnessRawF0 x := by
    have hcont : ContinuousOn witnessRawF0 (Set.Icc (-1) 0) :=
      contDiff_witnessPhi0a.continuous.continuousOn.congr fun x hx ↦ witnessRawF0_eq_0a hx
    have hlb : ∀ x ∈ Set.Icc (-1 : ℝ) 0, Real.exp (-(1 / 4 : ℝ)) ≤ witnessRawF0 x := by
      intro x hx
      rw [witnessRawF0_eq_0a hx]
      unfold witnessPhi0a
      have hexp_le : Real.exp (-(1 / 4 : ℝ)) ≤ Real.exp (-x ^ 2 / 4) := by
        refine Real.exp_le_exp.mpr ?_
        have hxsq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
        linarith
      calc Real.exp (-(1 / 4 : ℝ))
          = 1 * Real.exp (-(1 / 4 : ℝ)) := (one_mul _).symm
        _ ≤ witnessC0 * Real.exp (-x ^ 2 / 4) :=
            mul_le_mul witnessC0_ge_one hexp_le (Real.exp_pos _).le
              (zero_le_one.trans witnessC0_ge_one)
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 0)
      (intervalIntegrable_const (μ := volume))
      (hcont.intervalIntegrable_of_Icc (by norm_num)) hlb
    have hconst : ∫ _ in (-1 : ℝ)..0, Real.exp (-(1 / 4 : ℝ)) = Real.exp (-(1 / 4 : ℝ)) := by
      simp
    linarith [Real.exp_pos (-(1 / 4 : ℝ))]
  have h0b_nn : 0 ≤ ∫ x in (0 : ℝ)..1, witnessRawF0 x :=
    intervalIntegral.integral_nonneg zero_le_one fun x hx ↦
      witnessRawF0_nonneg ⟨by linarith [hx.1], hx.2⟩
  have h1b_nn : 0 ≤ ∫ x in (0 : ℝ)..1, witnessRawF1 x :=
    intervalIntegral.integral_nonneg zero_le_one fun x hx ↦
      witnessRawF1_nonneg ⟨hx.1, by linarith [hx.2]⟩
  have h1c_nn : 0 ≤ ∫ x in (1 : ℝ)..2, witnessRawF1 x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦
      witnessRawF1_nonneg ⟨by linarith [hx.1], hx.2⟩
  unfold witnessMass
  linarith

private lemma derivWithin_witness_eq {w φ : ℝ → ℝ} {a₀ b₀ x : ℝ} (hab : a₀ < b₀)
    (hφ : ContDiff ℝ 2 φ) (heq : ∀ y ∈ Set.Icc a₀ b₀, w y = φ y) (hx : x ∈ Set.Icc a₀ b₀) :
    derivWithin w (Set.Icc a₀ b₀) x = deriv φ x := by
  rw [derivWithin_congr (fun y hy ↦ heq y hy) (heq x hx)]
  exact (hφ.differentiable two_ne_zero x).hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hab x hx)

private lemma witnessF0_deriv_Ia {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 0) :
    deriv (fun y ↦ witnessF0 y 1) x = -(x / 2) * witnessF0 x 1 := by
  have hev : (fun y ↦ witnessF0 y 1) =ᶠ[𝓝 x] fun y ↦ witnessPhi0a y / witnessMass :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ by
      simp only [witnessF0, witnessRawF0_eq_0a ⟨hy.1.le, hy.2.le⟩]
  have hd : HasDerivAt (fun y ↦ witnessPhi0a y / witnessMass)
      (-(x / 2) * witnessPhi0a x / witnessMass) x :=
    (hasDerivAt_witnessPhi0a x).div_const witnessMass
  rw [(hd.congr_of_eventuallyEq hev).deriv, witnessF0, witnessRawF0_eq_0a ⟨hx.1.le, hx.2.le⟩]
  ring

private lemma witnessF0_deriv_Ib {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun y ↦ witnessF0 y 1) x = (-1 - (x / 2) * witnessPhi0b x) / witnessMass := by
  have hev : (fun y ↦ witnessF0 y 1) =ᶠ[𝓝 x] fun y ↦ witnessPhi0b y / witnessMass :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ by
      simp only [witnessF0, witnessRawF0_eq_0b ⟨hy.1.le, hy.2.le⟩]
  have hd : HasDerivAt (fun y ↦ witnessPhi0b y / witnessMass)
      ((-1 - (x / 2) * witnessPhi0b x) / witnessMass) x :=
    (hasDerivAt_witnessPhi0b x).div_const witnessMass
  exact (hd.congr_of_eventuallyEq hev).deriv

private lemma witnessF1_deriv_Ib {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun y ↦ witnessF1 y 1) x = (1 - ((x + 1) / 2) * witnessPhi1b x) / witnessMass := by
  have hev : (fun y ↦ witnessF1 y 1) =ᶠ[𝓝 x] fun y ↦ witnessPhi1b y / witnessMass :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ by
      simp only [witnessF1, witnessRawF1_eq_1b ⟨hy.1.le, hy.2.le⟩]
  have hd : HasDerivAt (fun y ↦ witnessPhi1b y / witnessMass)
      ((1 - ((x + 1) / 2) * witnessPhi1b x) / witnessMass) x :=
    (hasDerivAt_witnessPhi1b x).div_const witnessMass
  exact (hd.congr_of_eventuallyEq hev).deriv

private lemma witnessF1_deriv_Ic {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    deriv (fun y ↦ witnessF1 y 1) x = -((x + 1) / 2) * witnessF1 x 1 := by
  have hev : (fun y ↦ witnessF1 y 1) =ᶠ[𝓝 x] fun y ↦ witnessPhi1c y / witnessMass :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ by
      simp only [witnessF1, witnessRawF1_eq_1c ⟨hy.1.le, hy.2.le⟩]
  have hd : HasDerivAt (fun y ↦ witnessPhi1c y / witnessMass)
      (-((x + 1) / 2) * witnessPhi1c x / witnessMass) x :=
    (hasDerivAt_witnessPhi1c x).div_const witnessMass
  rw [(hd.congr_of_eventuallyEq hev).deriv, witnessF1, witnessRawF1_eq_1c ⟨hx.1.le, hx.2.le⟩]
  ring

/-- **Joint stationary Fokker-Planck PDE non-vacuity witness**: establishes that all standing
hypotheses (`IsDeadbandCurves`, `IsForcedSwitchFlux`, `IsSolutionF0Reg`, `IsSolutionF1Reg`,
`SatisfiesTCL_PDEs`, `SatisfiesDerivBCs`, `SatisfiesFluxBCs`, `IsInitialNonneg`, `SatisfiesICs`,
unit initial total mass, feedback control consistency, and `IsLocallyEssBounded` disturbance) are
jointly inhabited on `witnessTCLParams` (`R = C = P = η = 1`, `σ = 2`, `xL = -1`, `xH = 2`,
`δ₀ = 1`) with stationary densities `(witnessF0, witnessF1)`, constant reference power matching
the stationary output, and gain `(k, γ) = (1, 1 / 2)`. -/
theorem tcl_pde_joint_witness :
    let xUnder : ℝ → ℝ := fun _ ↦ 0
    let xOver : ℝ → ℝ := fun _ ↦ 1
    let u : ℝ → ℝ := fun _ ↦ 0
    let xa : ℝ → ℝ := fun _ ↦ 0
    let g : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let f0a0 : ℝ → ℝ := fun x ↦ witnessF0 x 0
    let f0b0 : ℝ → ℝ := fun x ↦ witnessF0 x 0
    let f1b0 : ℝ → ℝ := fun x ↦ witnessF1 x 0
    let f1c0 : ℝ → ℝ := fun x ↦ witnessF1 x 0
    let yd : ℝ → ℝ := fun _ ↦ powerOutput witnessTCLParams xUnder xOver witnessF0 witnessF1 0
    let yd' : ℝ → ℝ := fun _ ↦ 0
    IsDeadbandCurves witnessTCLParams xUnder xOver u ∧
    IsForcedSwitchFlux g ∧
    IsSolutionF0Reg witnessTCLParams xUnder xOver witnessF0 ∧
    IsSolutionF1Reg witnessTCLParams xUnder xOver witnessF1 ∧
    SatisfiesTCL_PDEs witnessTCLParams xa u xUnder xOver g witnessF0 witnessF1 ∧
    SatisfiesDerivBCs witnessTCLParams xa u xUnder xOver witnessF0 witnessF1 ∧
    SatisfiesFluxBCs witnessTCLParams xa u xUnder xOver witnessF0 witnessF1 ∧
    IsInitialNonneg witnessTCLParams xUnder xOver f0a0 f0b0 f1b0 f1c0 ∧
    SatisfiesICs witnessTCLParams xUnder xOver f0a0 f0b0 f1b0 f1c0 witnessF0 witnessF1 ∧
    ((∫ x in witnessTCLParams.xL..xUnder 0, f0a0 x) +
      (∫ x in xUnder 0..xOver 0, f0b0 x) +
      (∫ x in xUnder 0..xOver 0, f1b0 x) +
      (∫ x in xOver 0..witnessTCLParams.xH, f1c0 x) = 1) ∧
    (∀ t : ℝ, 0 < t →
      u t = controlLaw witnessTCLParams 1 (1 / 2) xUnder xOver witnessF0 witnessF1
        (trackingError witnessTCLParams xUnder xOver witnessF0 witnessF1 yd) yd' t) ∧
    IsLocallyEssBounded
      (errorDisturbance witnessTCLParams xa xUnder xOver g witnessF0 witnessF1) ∧
    (∀ t : ℝ, 0 ≤ t → totalMass witnessTCLParams xUnder xOver witnessF0 witnessF1 t = 1) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Set.Icc witnessTCLParams.xL (xOver t), 0 ≤ witnessF0 x t) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Set.Icc (xUnder t) witnessTCLParams.xH, 0 ≤ witnessF1 x t) ∧
    (∀ t : ℝ, 0 < t → 0 < witnessF0 (xUnder t) t + witnessF1 (xOver t) t) := by
  intro xUnder xOver u xa g f0a0 f0b0 f1b0 f1c0 yd yd'
  have hxL : witnessTCLParams.xL = -1 := rfl
  have hxH : witnessTCLParams.xH = 2 := rfl
  have hM_pos : 0 < witnessMass := witnessMass_pos
  have hM_ne : witnessMass ≠ 0 := hM_pos.ne'
  have hdb : IsDeadbandCurves witnessTCLParams xUnder xOver u := by
    rw [isDeadbandCurves_iff]
    refine ⟨fun _ _ ↦ ⟨?_, ?_, ?_⟩, fun _ _ ↦ ?_, continuousOn_const, fun t _ ↦ ⟨?_, ?_⟩⟩
    · simp only [witnessTCLParams, xUnder]; norm_num
    · dsimp only [xUnder, xOver]; norm_num
    · simp only [witnessTCLParams, xOver]; norm_num
    · simp only [witnessTCLParams, xUnder, xOver]; norm_num
    · exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
    · exact (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt
  have hg : IsForcedSwitchFlux g := by
    rw [isForcedSwitchFlux_iff]
    exact ⟨contDiff_const, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ by simp [g]⟩
  have hf0 : IsSolutionF0Reg witnessTCLParams xUnder xOver witnessF0 := by
    rw [isSolutionF0Reg_iff]
    refine ⟨?_, ?_⟩
    · refine isStripClassical_const_time_of_contDiff (by norm_num : (-1 : ℝ) < 0)
        (contDiff_witnessPhi0a.div_const witnessMass) fun x hx t _ ↦ ?_
      rw [witnessF0, witnessRawF0_eq_0a hx]
    · refine isStripClassical_const_time_of_contDiff zero_lt_one
        (contDiff_witnessPhi0b.div_const witnessMass) fun x hx t _ ↦ ?_
      rw [witnessF0, witnessRawF0_eq_0b hx]
  have hf1 : IsSolutionF1Reg witnessTCLParams xUnder xOver witnessF1 := by
    rw [isSolutionF1Reg_iff]
    refine ⟨?_, ?_⟩
    · refine isStripClassical_const_time_of_contDiff zero_lt_one
        (contDiff_witnessPhi1b.div_const witnessMass) fun x hx t _ ↦ ?_
      rw [witnessF1, witnessRawF1_eq_1b hx]
    · refine isStripClassical_const_time_of_contDiff (by norm_num : (1 : ℝ) < 2)
        (contDiff_witnessPhi1c.div_const witnessMass) fun x hx t _ ↦ ?_
      rw [witnessF1, witnessRawF1_eq_1c hx]
  have hpde : SatisfiesTCL_PDEs witnessTCLParams xa u xUnder xOver g witnessF0 witnessF1 := by
    rw [satisfiesTCL_PDEs_iff]
    have hsig : witnessTCLParams.σ ^ 2 / 2 = 2 := by
      dsimp only [witnessTCLParams]; norm_num
    have hα0 : ∀ y t : ℝ, driftAlpha0 witnessTCLParams xa y t = -y := fun y t ↦ by
      simp [witnessTCLParams, driftAlpha0_apply, xa]
    have hα1 : ∀ y t : ℝ, driftAlpha1 witnessTCLParams xa y t = -(y + 1) := fun y t ↦ by
      simp only [witnessTCLParams, driftAlpha1_apply, xa]; ring
    refine ⟨fun x t _ hLx hxU ↦ ?_, fun x t _ hUx hxO ↦ ?_, fun x t _ hUx hxO ↦ ?_,
      fun x t _ hOx hxH ↦ ?_⟩
    · dsimp only [witnessTCLParams, xUnder] at hLx hxU
      have hev : (fun y ↦ (witnessTCLParams.σ ^ 2 / 2) * deriv (fun z ↦ witnessF0 z t) y -
          (driftAlpha0 witnessTCLParams xa y t - u t) * witnessF0 y t) =ᶠ[𝓝 x]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hLx hxU] with y hy
        have hdy : deriv (fun z ↦ witnessF0 z t) y = -(y / 2) * witnessF0 y 1 := by
          simpa [witnessF0] using witnessF0_deriv_Ia hy
        rw [hsig, hdy, hα0]
        change 2 * (-(y / 2) * witnessF0 y 1) - (-y - 0) * witnessF0 y 1 = 0
        ring
      rw [(hasDerivAt_const x (0 : ℝ) |>.congr_of_eventuallyEq hev).deriv]
      simp [witnessF0]
    · dsimp only [xUnder, xOver] at hUx hxO
      have hev : (fun y ↦ (witnessTCLParams.σ ^ 2 / 2) * deriv (fun z ↦ witnessF0 z t) y -
          (driftAlpha0 witnessTCLParams xa y t - u t) * witnessF0 y t) =ᶠ[𝓝 x]
          fun _ ↦ (-2 / witnessMass : ℝ) := by
        filter_upwards [Ioo_mem_nhds hUx hxO] with y hy
        have hdy : deriv (fun z ↦ witnessF0 z t) y =
            (-1 - (y / 2) * witnessPhi0b y) / witnessMass := by
          simpa [witnessF0] using witnessF0_deriv_Ib hy
        have hvy : witnessF0 y t = witnessPhi0b y / witnessMass := by
          simp only [witnessF0, witnessRawF0_eq_0b ⟨hy.1.le, hy.2.le⟩]
        rw [hsig, hdy, hvy, hα0]
        change 2 * ((-1 - y / 2 * witnessPhi0b y) / witnessMass) -
          (-y - 0) * (witnessPhi0b y / witnessMass) = -2 / witnessMass
        ring
      rw [(hasDerivAt_const x (-2 / witnessMass : ℝ) |>.congr_of_eventuallyEq hev).deriv]
      simp [witnessF0, g]
    · dsimp only [xUnder, xOver] at hUx hxO
      have hev : (fun y ↦ (witnessTCLParams.σ ^ 2 / 2) * deriv (fun z ↦ witnessF1 z t) y -
          (driftAlpha1 witnessTCLParams xa y t - u t) * witnessF1 y t) =ᶠ[𝓝 x]
          fun _ ↦ (2 / witnessMass : ℝ) := by
        filter_upwards [Ioo_mem_nhds hUx hxO] with y hy
        have hdy : deriv (fun z ↦ witnessF1 z t) y =
            (1 - ((y + 1) / 2) * witnessPhi1b y) / witnessMass := by
          simpa [witnessF1] using witnessF1_deriv_Ib hy
        have hvy : witnessF1 y t = witnessPhi1b y / witnessMass := by
          simp only [witnessF1, witnessRawF1_eq_1b ⟨hy.1.le, hy.2.le⟩]
        rw [hsig, hdy, hvy, hα1]
        change 2 * ((1 - (y + 1) / 2 * witnessPhi1b y) / witnessMass) -
          (-(y + 1) - 0) * (witnessPhi1b y / witnessMass) = 2 / witnessMass
        ring
      rw [(hasDerivAt_const x (2 / witnessMass : ℝ) |>.congr_of_eventuallyEq hev).deriv]
      simp [witnessF1, g]
    · dsimp only [witnessTCLParams, xOver] at hOx hxH
      have hev : (fun y ↦ (witnessTCLParams.σ ^ 2 / 2) * deriv (fun z ↦ witnessF1 z t) y -
          (driftAlpha1 witnessTCLParams xa y t - u t) * witnessF1 y t) =ᶠ[𝓝 x]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hOx hxH] with y hy
        have hdy : deriv (fun z ↦ witnessF1 z t) y = -((y + 1) / 2) * witnessF1 y 1 := by
          simpa [witnessF1] using witnessF1_deriv_Ic hy
        rw [hsig, hdy, hα1]
        change 2 * (-((y + 1) / 2) * witnessF1 y 1) - (-(y + 1) - 0) * witnessF1 y 1 = 0
        ring
      rw [(hasDerivAt_const x (0 : ℝ) |>.congr_of_eventuallyEq hev).deriv]
      simp [witnessF1]
  have hbc : SatisfiesDerivBCs witnessTCLParams xa u xUnder xOver witnessF0 witnessF1 := by
    rw [satisfiesDerivBCs_iff]
    intro t ht
    have hs_0a : ∀ x ∈ Set.Icc (-1 : ℝ) 0,
        spatialSlope witnessF0 (fun _ ↦ witnessTCLParams.xL) xUnder x t =
          -(x / 2) * witnessPhi0a x / witnessMass := fun x hx ↦ by
      rw [spatialSlope_def, hxL]
      change derivWithin (fun y ↦ witnessF0 y t) (Set.Icc (-1) 0) x = _
      have heq0a : ∀ y ∈ Set.Icc (-1 : ℝ) 0, witnessF0 y t = witnessPhi0a y / witnessMass :=
        fun y hy ↦ by simp only [witnessF0, witnessRawF0_eq_0a hy]
      have hd := derivWithin_witness_eq (a₀ := -1) (b₀ := 0) (by norm_num)
        (contDiff_witnessPhi0a.div_const witnessMass) heq0a hx
      have hda := ((hasDerivAt_witnessPhi0a x).div_const witnessMass).deriv
      exact (hd.trans hda).trans (by ring)
    have hs_0b : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        spatialSlope witnessF0 xUnder xOver x t =
          (-1 - (x / 2) * witnessPhi0b x) / witnessMass := fun x hx ↦ by
      rw [spatialSlope_def]
      change derivWithin (fun y ↦ witnessF0 y t) (Set.Icc 0 1) x = _
      have heq0b : ∀ y ∈ Set.Icc (0 : ℝ) 1, witnessF0 y t = witnessPhi0b y / witnessMass :=
        fun y hy ↦ by simp only [witnessF0, witnessRawF0_eq_0b hy]
      have hd := derivWithin_witness_eq (a₀ := 0) (b₀ := 1) zero_lt_one
        (contDiff_witnessPhi0b.div_const witnessMass) heq0b hx
      have hdb' := ((hasDerivAt_witnessPhi0b x).div_const witnessMass).deriv
      exact (hd.trans hdb').trans (by ring)
    have hs_1b : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        spatialSlope witnessF1 xUnder xOver x t =
          (1 - ((x + 1) / 2) * witnessPhi1b x) / witnessMass := fun x hx ↦ by
      rw [spatialSlope_def]
      change derivWithin (fun y ↦ witnessF1 y t) (Set.Icc 0 1) x = _
      have heq1b : ∀ y ∈ Set.Icc (0 : ℝ) 1, witnessF1 y t = witnessPhi1b y / witnessMass :=
        fun y hy ↦ by simp only [witnessF1, witnessRawF1_eq_1b hy]
      have hd := derivWithin_witness_eq (a₀ := 0) (b₀ := 1) zero_lt_one
        (contDiff_witnessPhi1b.div_const witnessMass) heq1b hx
      have hd1b := ((hasDerivAt_witnessPhi1b x).div_const witnessMass).deriv
      exact (hd.trans hd1b).trans (by ring)
    have hs_1c : ∀ x ∈ Set.Icc (1 : ℝ) 2,
        spatialSlope witnessF1 xOver (fun _ ↦ witnessTCLParams.xH) x t =
          -((x + 1) / 2) * witnessPhi1c x / witnessMass := fun x hx ↦ by
      rw [spatialSlope_def, hxH]
      change derivWithin (fun y ↦ witnessF1 y t) (Set.Icc 1 2) x = _
      have heq1c : ∀ y ∈ Set.Icc (1 : ℝ) 2, witnessF1 y t = witnessPhi1c y / witnessMass :=
        fun y hy ↦ by simp only [witnessF1, witnessRawF1_eq_1c hy]
      have hd := derivWithin_witness_eq (a₀ := 1) (b₀ := 2) (by norm_num)
        (contDiff_witnessPhi1c.div_const witnessMass) heq1c hx
      have hd1c := ((hasDerivAt_witnessPhi1c x).div_const witnessMass).deriv
      exact (hd.trans hd1c).trans (by ring)
    have hxU_t : xUnder t = 0 := rfl
    have hxO_t : xOver t = 1 := rfl
    refine ⟨?_, ?_, hf0.continuousAt_xUnder hdb ht.le, ?_, ?_, hf1.continuousAt_xOver hdb ht.le,
      ?_, ?_, ?_, ?_⟩
    · rw [hs_0a witnessTCLParams.xL (by rw [hxL]; exact ⟨le_rfl, by norm_num⟩), hxL]
      have hv : witnessF0 (-1) t = witnessPhi0a (-1) / witnessMass := by
        simp only [witnessF0, witnessRawF0_eq_0a ⟨le_rfl, by norm_num⟩]
      rw [hv, driftAlpha0_apply]
      dsimp only [witnessTCLParams, xa, u]
      ring
    · rw [hxU_t, hs_0a 0 ⟨by norm_num, le_rfl⟩, hs_0b 0 ⟨le_rfl, zero_le_one⟩,
        hs_1b 0 ⟨le_rfl, zero_le_one⟩, witnessPhi1b_zero]
      ring
    · rw [hxO_t, witnessF0, witnessRawF0_eq_0b ⟨zero_le_one, le_rfl⟩, witnessPhi0b_one, zero_div]
    · rw [hxU_t, witnessF1, witnessRawF1_eq_1b ⟨le_rfl, zero_le_one⟩, witnessPhi1b_zero, zero_div]
    · rw [hxO_t, hs_1c 1 ⟨le_rfl, by norm_num⟩, hs_0b 1 ⟨zero_le_one, le_rfl⟩,
        hs_1b 1 ⟨zero_le_one, le_rfl⟩, witnessPhi0b_one, witnessPhi1b_one]
      ring
    · rw [hs_1c witnessTCLParams.xH (by rw [hxH]; exact ⟨by norm_num, le_rfl⟩), hxH]
      have hv : witnessF1 2 t = witnessPhi1c 2 / witnessMass := by
        simp only [witnessF1, witnessRawF1_eq_1c ⟨by norm_num, le_rfl⟩]
      rw [hv, driftAlpha1_apply]
      dsimp only [witnessTCLParams, xa, u]
      ring
    · rw [hxU_t, hs_1b 0 ⟨le_rfl, zero_le_one⟩, witnessPhi1b_zero]
      norm_num
      exact hM_pos
    · rw [hxO_t, hs_0b 1 ⟨zero_le_one, le_rfl⟩, witnessPhi0b_one]
      have hneg : (-1 - (1 / 2 : ℝ) * 0) / witnessMass < 0 :=
        div_neg_of_neg_of_pos (by norm_num) hM_pos
      simpa using hneg
  have hbc_flux : SatisfiesFluxBCs witnessTCLParams xa u xUnder xOver witnessF0 witnessF1 :=
    (satisfiesFluxBCs_iff_satisfiesDerivBCs
      witnessTCLParams xa u xUnder xOver witnessF0 witnessF1).mpr hbc
  have hinit : IsInitialNonneg witnessTCLParams xUnder xOver f0a0 f0b0 f1b0 f1c0 := by
    rw [isInitialNonneg_iff]
    have hf0_reg := (isSolutionF0Reg_iff witnessTCLParams xUnder xOver witnessF0).mp hf0
    have hf1_reg := (isSolutionF1Reg_iff witnessTCLParams xUnder xOver witnessF1).mp hf1
    refine ⟨hf0_reg.1.continuousOn_Icc le_rfl, fun x hx ↦ ?_,
      hf0_reg.2.continuousOn_Icc le_rfl, fun x hx ↦ ?_,
      hf1_reg.1.continuousOn_Icc le_rfl, fun x hx ↦ ?_,
      hf1_reg.2.continuousOn_Icc le_rfl, fun x hx ↦ ?_⟩
    · exact div_nonneg (witnessRawF0_nonneg ⟨hx.1, hx.2.trans zero_le_one⟩) hM_pos.le
    · exact div_nonneg (witnessRawF0_nonneg ⟨by linarith [hx.1], hx.2⟩) hM_pos.le
    · exact div_nonneg (witnessRawF1_nonneg ⟨hx.1, by linarith [hx.2]⟩) hM_pos.le
    · exact div_nonneg (witnessRawF1_nonneg ⟨zero_le_one.trans hx.1, hx.2⟩) hM_pos.le
  have hic : SatisfiesICs witnessTCLParams xUnder xOver f0a0 f0b0 f1b0 f1c0
      witnessF0 witnessF1 := by
    rw [satisfiesICs_iff]
    exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hmass0 : (∫ x in witnessTCLParams.xL..xUnder 0, f0a0 x) +
      (∫ x in xUnder 0..xOver 0, f0b0 x) +
      (∫ x in xUnder 0..xOver 0, f1b0 x) +
      (∫ x in xOver 0..witnessTCLParams.xH, f1c0 x) = 1 := by
    simp only [f0a0, f0b0, f1b0, f1c0, witnessF0, witnessF1, witnessTCLParams, xUnder, xOver,
      intervalIntegral.integral_div]
    rw [← add_div, ← add_div, ← add_div]
    change witnessMass / witnessMass = 1
    exact div_self hM_ne
  have hctrl : ∀ t : ℝ, 0 < t →
      u t = controlLaw witnessTCLParams 1 (1 / 2) xUnder xOver witnessF0 witnessF1
        (trackingError witnessTCLParams xUnder xOver witnessF0 witnessF1 yd) yd' t := by
    intro t _
    have he0 : trackingError witnessTCLParams xUnder xOver witnessF0 witnessF1 yd t = 0 := by
      simp only [trackingError_def, yd, powerOutput_def, totalPower_def, witnessF0, witnessF1,
        xUnder, xOver]
      ring
    rw [controlLaw_def, he0, auxControlPhi_def]
    dsimp only [yd', u]
    simp
  have hΓ_bdd : IsLocallyEssBounded
      (errorDisturbance witnessTCLParams xa xUnder xOver g witnessF0 witnessF1) := by
    refine isLocallyEssBounded_errorDisturbance_of_continuousOn ?_
    have hconst : errorDisturbance witnessTCLParams xa xUnder xOver g witnessF0 witnessF1 =
        fun _ ↦ errorDisturbance witnessTCLParams xa xUnder xOver g witnessF0 witnessF1 0 := by
      ext t
      simp [errorDisturbance_def, driftAlpha0_apply, driftAlpha1_apply, spatialSlope_def,
        witnessF0, witnessF1, xUnder, xOver, xa, g]
    rw [hconst]
    exact continuousOn_const
  exact ⟨hdb, hg, hf0, hf1, hpde, hbc, hbc_flux, hinit, hic, hmass0, hctrl, hΓ_bdd,
    mass_conservation_of_derivBCs hdb hg.continuous hf0 hf1 hpde hbc hic hmass0,
    nonneg_f0 hdb continuousOn_const hg hf0 hpde hbc hic hinit,
    nonneg_f1 hdb continuousOn_const hg hf1 hpde hbc hic hinit,
    boundary_sum_pos hdb continuousOn_const hg hf0 hf1 hpde hbc hic hinit⟩

/-- Application of `closedLoop_trackingError_ftiss_bound` to the stationary joint witness. -/
theorem witness_closedLoop_ftiss :
    let xUnder : ℝ → ℝ := fun _ ↦ 0
    let xOver : ℝ → ℝ := fun _ ↦ 1
    let xa : ℝ → ℝ := fun _ ↦ 0
    let g : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let yd : ℝ → ℝ := fun _ ↦ powerOutput witnessTCLParams xUnder xOver witnessF0 witnessF1 0
    ∃ β ϑ, IsGeneralClassKL β ∧ ODE.IsClassK ϑ ∧
      ∀ t : ℝ, 0 ≤ t →
        |trackingError witnessTCLParams xUnder xOver witnessF0 witnessF1 yd t| ≤
          β |trackingError witnessTCLParams xUnder xOver witnessF0 witnessF1 yd 0| t +
            ϑ (essSupNorm (errorDisturbance witnessTCLParams xa xUnder xOver g
              witnessF0 witnessF1) t) := by
  intro xUnder xOver xa g yd
  rcases tcl_pde_joint_witness with
    ⟨hdb, hg, hf0, hf1, hpde, hbc, _, hinit, hic, hmass0, hctrl, hΓ, _⟩
  exact (closedLoop_trackingError_ftiss_bound witnessTCLParams zero_lt_one
    ⟨by norm_num, by norm_num⟩ hdb continuousOn_const hg hf0 hf1 hpde hbc hic hinit hmass0
    continuousOn_const (fun t _ ↦ hasDerivAt_const t _) hctrl hΓ).2.2.2.2

end Witness

end Papers.arxiv_2310_07906
