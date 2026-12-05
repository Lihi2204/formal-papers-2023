module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Bacuta, Daniel Hayes, Tyler
   O'Grady, "Notes on Finite Element Discretization for a Model Convection-Diffusion Problem",
   arXiv:2302.07809, https://arxiv.org/abs/2302.07809. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07809.Linear1D

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Continuous Reduced (`ε = 0`) Problems and Discrete `C U = F` Oscillations (`arXiv:2302.07809`)

Formalization of the reduced `ε = 0` theory from Subsection 4.1 (`\ref{sec:LinP1}`):

1. Continuous simplified variational problem `\eqref{VF1d-simplified-w}`: necessary and sufficient
   compatibility condition `∫_0^1 f(x) dx = 0`, forward IVP `\eqref{VF1d-reduced}`, terminal IVP
   `\eqref{VF1d-reduced2}`, and midpoint average `(w + θ) / 2`.
2. Discrete reduced system `\eqref{lin-reduced}` (`C U = F`): decoupling into `\eqref{sys-even}` and
   `\eqref{sys-odd}`, closed-form unique solution `\eqref{sys-sol-odd}` and `\eqref{sys-sol-odd-f1}`
   for odd `n = 2m + 1`, midpoint-rule interpretation, and incompatibility / nontrivial kernel for
   even `n = 2m`.

## Source correspondence

`NotesArxivFE4CD-V2.tex` (`arXiv:2302.07809`), Subsection 4.1
(`\eqref{VF1d-simplified-w}`–`\eqref{VF1d-reduced2}`, lines 637–747).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_07809

open MeasureTheory Set Matrix TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

local instance instIsFiniteMeasureIoo01Reduced1D :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

local instance instIsFiniteMeasureOpensIoo01Reduced1D :
    IsFiniteMeasure (volume.restrict ((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

/-! ### 1. Continuous Simplified (`ε = 0`) Problem and Reduced IVPs -/

/-- Each normalized Dirichlet sine mode `((k + 1) π)⁻¹ • e_k` lies in the image of `h01ValueL`. -/
theorem exists_h01ValueL_eq_dirichletSineL2 (k : ℕ) :
    ∃ v : H01, h01ValueL v = (((k : ℝ) + 1) * Real.pi)⁻¹ • dirichletSineL2 k := by
  set ω : ℝ := ((k : ℝ) + 1) * Real.pi
  have hω : ω ≠ 0 := by positivity
  let f : ℝ → ℝ := fun x ↦ ω⁻¹ * dirichletSineFun k x
  let g : ℝ → ℝ := fun x ↦ Real.sqrt 2 * Real.cos (ω * x)
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_mem : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    memLp_unitInterval_of_continuousOn hg_cont.continuousOn
  have hder : ∀ x, HasDerivAt f (g x) x := fun x ↦ by
    refine (((hasDerivAt_id' x).const_mul ω).sin.const_mul
      (ω⁻¹ * Real.sqrt 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by simp only [f, dirichletSineFun_def]; ring)
      |>.congr_deriv (by dsimp [g]; field_simp [hω])
  have hg_d1p0 : hg_mem.toLp g ∈ TauCeti.d1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := by
    rw [Sobolev.mem_d1p0Submodule_Ioo_iff (by norm_num) zero_lt_one,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine (integral_congr_ae hg_mem.coeFn_toLp).trans ?_
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hder x)
        (hg_cont.intervalIntegrable 0 1)]
    simp [f, ω]
  let v : H01 := ⟨hg_mem.toLp g, hg_d1p0⟩
  refine ⟨v, Lp.ext ?_⟩
  have hval_f : h01Rep v =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [h01Rep_eq_intervalIntegral (Ioo_subset_Icc_self hx),
      intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo,
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2.le)
        hg_mem.coeFn_toLp), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx.1.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hder s)
        (hg_cont.intervalIntegrable 0 x)]
    simp [f]
  filter_upwards [h01ValueL_ae_eq_h01Rep v, hval_f, Lp.coeFn_smul ω⁻¹ (dirichletSineL2 k),
    (memLp_dirichletSineFun k).coeFn_toLp] with x h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul, dirichletSineL2_def, h4]

/-- Equivalence `IsSimplified1D f w ↔ (w : UnitIntervalL2) = f` (`w' = f` in `L^2(0, 1)`). -/
theorem isSimplified1D_iff_eq (f : UnitIntervalL2) (w : H01) :
    IsSimplified1D f w ↔ (w : UnitIntervalL2) = f := by
  constructor
  · intro hw
    have horth : (w : UnitIntervalL2) - f ∈ (Submodule.span ℝ (Set.range dirichletSineL2))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      induction hu using Submodule.span_induction with
      | mem _ hx =>
        rcases hx with ⟨k, rfl⟩
        obtain ⟨v, hv⟩ := exists_h01ValueL_eq_dirichletSineL2 k
        have hvw := (isSimplified1D_def f w).mp hw v
        rw [convectionForm_apply, l2Forcing_apply, h01DerivL_apply, hv, inner_smul_right,
          inner_smul_right, ← sub_eq_zero, ← mul_sub, ← inner_sub_left, real_inner_comm] at hvw
        exact (mul_eq_zero.mp hvw).resolve_left (by positivity)
      | zero => simp
      | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul _ _ _ ha => rw [inner_smul_left, ha, mul_zero]
    rwa [orthogonal_span_dirichletSineL2_eq_bot, Submodule.mem_bot, sub_eq_zero] at horth
  · intro heq; rw [isSimplified1D_def]
    intro v; rw [convectionForm_apply, l2Forcing_apply, h01DerivL_apply, heq]

/-- Existence criterion for the simplified variational problem `\eqref{VF1d-simplified-w}`:
a solution exists if and only if `∫_0^1 f(x) dx = 0`. -/
theorem exists_isSimplified1D_iff (f : UnitIntervalL2) :
    (∃ w : H01, IsSimplified1D f w) ↔ ∫ x in (0 : ℝ)..1, (f : ℝ → ℝ) x = 0 := by
  simp_rw [isSimplified1D_iff_eq]
  rw [← Sobolev.mem_d1p0Submodule_Ioo_iff (by norm_num) zero_lt_one]
  exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.2, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩

/-- Existence and uniqueness criterion for `\eqref{VF1d-simplified-w}`:
`∃! w ∈ H_0^1(0, 1), IsSimplified1D f w ↔ ∫_0^1 f(x) dx = 0`. -/
theorem existsUnique_isSimplified1D_iff (f : UnitIntervalL2) :
    (∃! w : H01, IsSimplified1D f w) ↔ ∫ x in (0 : ℝ)..1, (f : ℝ → ℝ) x = 0 := by
  refine ⟨fun h ↦ (exists_isSimplified1D_iff f).mp h.exists, fun hf ↦ ?_⟩
  obtain ⟨w, hw⟩ := (exists_isSimplified1D_iff f).mpr hf
  refine ⟨w, hw, fun w' hw' ↦ Subtype.ext ?_⟩
  rw [(isSimplified1D_iff_eq f w').mp hw', (isSimplified1D_iff_eq f w).mp hw]

/-- Explicit integral formula `w(t) = ∫_0^t f(s) ds` for any solution of
`\eqref{VF1d-reduced}`. -/
theorem intervalRepresentativeL_isReducedIVP1D {f : UnitIntervalL2}
    {w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2} (hw : IsReducedIVP1D f w)
    (t : Icc (0 : ℝ) 1) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one w t = ∫ s in (0 : ℝ)..t.1, (f : ℝ → ℝ) s := by
  rw [isReducedIVP1D_def] at hw
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one w
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ t
  rw [hw.2, sub_zero, hw.1] at hftc
  exact hftc.symm

/-- Existence and uniqueness of the solution `w ∈ H^1(0, 1)` to the reduced IVP
`\eqref{VF1d-reduced}` for arbitrary `f ∈ L^2(0, 1)`. -/
theorem existsUnique_isReducedIVP1D (f : UnitIntervalL2) :
    ∃! w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2, IsReducedIVP1D f w := by
  let coord : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    TauCeti.W1p.intervalCoord (a := 0) (b := 1) (p := 2)
  let c : ℝ := ∫ s in (0 : ℝ)..1, (f : ℝ → ℝ) s
  let f₀ : UnitIntervalL2 := f - c • TauCeti.W1p.gradient coord
  have hf₀_int : ∫ s in (0 : ℝ)..1, (f₀ : ℝ → ℝ) s = 0 := by
    have hgrad1 : ∫ s in (0 : ℝ)..1, (TauCeti.W1p.gradient coord : ℝ → ℝ) s = 1 := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine (integral_congr_ae TauCeti.W1p.gradient_intervalCoord).trans ?_
      simp [measureReal_def]
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ s in Ioo (0 : ℝ) 1, (f₀ : ℝ → ℝ) s =
        ∫ s in Ioo (0 : ℝ) 1, ((f : ℝ → ℝ) s - c * (TauCeti.W1p.gradient coord : ℝ → ℝ) s) :=
      integral_congr_ae (by
        filter_upwards [Lp.coeFn_sub f (c • TauCeti.W1p.gradient coord),
          Lp.coeFn_smul c (TauCeti.W1p.gradient coord)] with s h1 h2
        rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul])
    rw [hcongr, integral_sub ((Lp.memLp f).integrable one_le_two)
        (((Lp.memLp (TauCeti.W1p.gradient coord)).integrable one_le_two).const_mul c),
      integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, hgrad1]
    simp [c]
  have hf₀_mem : f₀ ∈ TauCeti.d1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    (Sobolev.mem_d1p0Submodule_Ioo_iff (by norm_num) zero_lt_one f₀).mpr hf₀_int
  let w₀ := (TauCeti.W1p0.intervalGradientCLE (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) zero_lt_one).symm
    ⟨f₀, hf₀_mem⟩
  let w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := (w₀ : _) + c • coord
  have hw : IsReducedIVP1D f w := by
    rw [isReducedIVP1D_def]; refine ⟨?_, ?_⟩
    · rw [TauCeti.W1p.gradient_add, TauCeti.W1p0.gradient_intervalGradientCLE_symm,
        ← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
      change f₀ + c • TauCeti.W1p.gradient coord = f; simp [f₀]
    · have htr := congrArg Prod.fst
        (TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one w₀.2)
      rw [TauCeti.W1p.intervalTraceL_apply] at htr; dsimp only at htr
      rw [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, htr,
        TauCeti.W1p.intervalRepresentativeL_intervalCoord]
      simp
  refine ⟨w, hw, fun w' hw' ↦ TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one ?_⟩
  ext t
  rw [intervalRepresentativeL_isReducedIVP1D hw' t, intervalRepresentativeL_isReducedIVP1D hw t]

/-- Explicit integral formula `θ(t) = - ∫_t^1 f(s) ds` for any solution of
`\eqref{VF1d-reduced2}`. -/
theorem intervalRepresentativeL_isReducedFinalIVP1D {f : UnitIntervalL2}
    {θ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2} (hθ : IsReducedFinalIVP1D f θ)
    (t : Icc (0 : ℝ) 1) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one θ t =
      -∫ s in t.1..(1 : ℝ), (f : ℝ → ℝ) s := by
  rw [isReducedFinalIVP1D_def] at hθ
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one θ
    t ⟨1, right_mem_Icc.mpr zero_le_one⟩
  rw [hθ.2, zero_sub, hθ.1] at hftc; linarith

/-- Existence and uniqueness of the solution `θ ∈ H^1(0, 1)` to the terminal IVP
`\eqref{VF1d-reduced2}` for arbitrary `f ∈ L^2(0, 1)`. -/
theorem existsUnique_isReducedFinalIVP1D (f : UnitIntervalL2) :
    ∃! θ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2, IsReducedFinalIVP1D f θ := by
  obtain ⟨w, hw, -⟩ := existsUnique_isReducedIVP1D f
  let c : ℝ := ∫ s in (0 : ℝ)..1, (f : ℝ → ℝ) s
  let θ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := w - TauCeti.W1p.const c
  have hθ : IsReducedFinalIVP1D f θ := by
    rw [isReducedFinalIVP1D_def]; refine ⟨?_, ?_⟩
    · rw [TauCeti.W1p.gradient_sub, TauCeti.W1p.gradient_const, sub_zero,
        (isReducedIVP1D_def f w).mp hw |>.1]
    · rw [map_sub, ContinuousMap.sub_apply, intervalRepresentativeL_isReducedIVP1D hw,
        TauCeti.W1p.intervalRepresentativeL_const, ContinuousMap.const_apply, sub_self]
  refine ⟨θ, hθ, fun θ' hθ' ↦ TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one ?_⟩
  ext t
  rw [intervalRepresentativeL_isReducedFinalIVP1D hθ' t,
    intervalRepresentativeL_isReducedFinalIVP1D hθ t]

/-- Shift relation `θ(t) = w(t) - ∫_0^1 f(s) ds` linking `\eqref{VF1d-reduced}` and
`\eqref{VF1d-reduced2}`. -/
theorem reducedFinalIVP1D_eq_sub {f : UnitIntervalL2}
    {w θ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2} (hw : IsReducedIVP1D f w)
    (hθ : IsReducedFinalIVP1D f θ) (t : Icc (0 : ℝ) 1) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one θ t =
      TauCeti.W1p.intervalRepresentativeL zero_lt_one w t - ∫ s in (0 : ℝ)..1, (f : ℝ → ℝ) s := by
  rw [intervalRepresentativeL_isReducedFinalIVP1D hθ t,
    intervalRepresentativeL_isReducedIVP1D hw t]
  have hf_int : IntervalIntegrable (f : ℝ → ℝ) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      ((Lp.memLp f).integrable one_le_two)
  have ht01 : t.1 ∈ uIcc (0 : ℝ) 1 := (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).symm ▸ t.2
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (hf_int.mono_set (uIcc_subset_uIcc_left ht01))
    (hf_int.mono_set (uIcc_subset_uIcc_right ht01))]

/-- Symmetric average `(w(t) + θ(t)) / 2 = ∫_0^t f - (1/2) ∫_0^1 f` of the forward and backward
reduced IVP solutions. -/
theorem reduced_ivp_midpoint_avg {f : UnitIntervalL2}
    {w θ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2} (hw : IsReducedIVP1D f w)
    (hθ : IsReducedFinalIVP1D f θ) (t : Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) * (TauCeti.W1p.intervalRepresentativeL zero_lt_one w t +
        TauCeti.W1p.intervalRepresentativeL zero_lt_one θ t) =
      (∫ s in (0 : ℝ)..t.1, (f : ℝ → ℝ) s) - (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, (f : ℝ → ℝ) s := by
  rw [reducedFinalIVP1D_eq_sub hw hθ t, intervalRepresentativeL_isReducedIVP1D hw t]; ring

/-- For unit forcing `f = 1`, the symmetric average `(w(t) + θ(t)) / 2` equals `t - 1 / 2`. -/
theorem reduced_ivp_midpoint_avg_const_one
    {w θ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2}
    (hw : IsReducedIVP1D constOneL2 w) (hθ : IsReducedFinalIVP1D constOneL2 θ)
    (t : Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) * (TauCeti.W1p.intervalRepresentativeL zero_lt_one w t +
        TauCeti.W1p.intervalRepresentativeL zero_lt_one θ t) = t.1 - 1 / 2 := by
  rw [reduced_ivp_midpoint_avg hw hθ t]
  have hint : ∀ x ∈ Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..x, (constOneL2 : ℝ → ℝ) s = x := fun x hx ↦ by
    rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
    refine (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2)
      constOneL2_coe_ae)).trans ?_
    simp [measureReal_def, hx.1]
  rw [hint t.1 t.2, hint 1 (right_mem_Icc.mpr zero_le_one), mul_one]

/-! ### 2. Simplified Discrete System `\eqref{lin-reduced}`, Odd vs. Even `n`, and Midpoint -/

/-- Row-wise stencil formula `(C *ᵥ U) i = (u_{i+2} - u_i) / 2` for `\eqref{lin-reduced}`. -/
theorem convectionMatrixC_mulVec_apply (n : ℕ) (U : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    (convectionMatrixC n *ᵥ U) i = (1 / 2 : ℝ) * (uPad n U (i.1 + 2) - uPad n U i.1) := by
  rw [Matrix.mulVec, dotProduct]
  have hplus : (∑ j : Fin (n - 1), (if i.1 + 1 = j.1 then (1 / 2 : ℝ) else 0) * U j) =
      (1 / 2 : ℝ) * uPad n U (i.1 + 2) := by
    by_cases hi : i.1 + 1 < n - 1
    · let j1 : Fin (n - 1) := ⟨i.1 + 1, hi⟩
      rw [Finset.sum_eq_single j1]
      · simp only [j1, ↓reduceIte]; congr 1
        exact (uPad_of_mem_eq n U (i.1 + 2) (i.1 + 1) (by omega) (by omega) hi (by omega)).symm
      · intro j _ hne; simp [show i.1 + 1 ≠ j.1 from fun h ↦ hne (Fin.ext h.symm)]
      · exact fun h ↦ absurd (Finset.mem_univ j1) h
    · rw [show uPad n U (i.1 + 2) = 0 by rw [uPad_def, dite_eq_right_iff]; intro h; omega,
        mul_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [show i.1 + 1 ≠ j.1 by omega]
  have hminus : (∑ j : Fin (n - 1), (if j.1 + 1 = i.1 then -(1 / 2 : ℝ) else 0) * U j) =
      -(1 / 2 : ℝ) * uPad n U i.1 := by
    by_cases hi : 1 ≤ i.1
    · let j0 : Fin (n - 1) := ⟨i.1 - 1, by omega⟩
      rw [Finset.sum_eq_single j0]
      · simp only [show j0.1 + 1 = i.1 by dsimp [j0]; omega, ↓reduceIte]; congr 1
        exact (uPad_of_mem_eq n U i.1 j0.1 hi (by omega) j0.isLt rfl).symm
      · intro j _ hne; simp [show j.1 + 1 ≠ i.1 from fun h ↦ hne (Fin.ext (by dsimp [j0]; omega))]
      · exact fun h ↦ absurd (Finset.mem_univ j0) h
    · rw [show i.1 = 0 by omega, uPad_zero, mul_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by simp
  have hsplit : ∀ j : Fin (n - 1), convectionMatrixC n i j * U j =
      (if i.1 + 1 = j.1 then (1 / 2 : ℝ) else 0) * U j +
        (if j.1 + 1 = i.1 then -(1 / 2 : ℝ) else 0) * U j := fun j ↦ by
    rw [convectionMatrixC_apply]
    by_cases h1 : i.1 + 1 = j.1
    · simp [h1, show j.1 + 1 ≠ i.1 by omega]
    · by_cases h2 : j.1 + 1 = i.1 <;> simp [h1, h2]
  simp_rw [hsplit, Finset.sum_add_distrib, hplus, hminus]; ring

/-- Decoupling of `C *ᵥ U = F` for odd `n = 2m + 1` into even (`\eqref{sys-even}`) and odd
(`\eqref{sys-odd}`) subsystems. -/
theorem convectionMatrixC_mulVec_odd_decoupled (m : ℕ) (U F : Fin (2 * m) → ℝ) :
    convectionMatrixC (2 * m + 1) *ᵥ U = F ↔
      (∀ k : Fin m,
          uPad (2 * m + 1) U (2 * k.1 + 2) - uPad (2 * m + 1) U (2 * k.1) =
            2 * F ⟨2 * k.1, by omega⟩) ∧
        (∀ k : Fin m,
          uPad (2 * m + 1) U (2 * k.1 + 3) - uPad (2 * m + 1) U (2 * k.1 + 1) =
            2 * F ⟨2 * k.1 + 1, by omega⟩) := by
  refine ⟨fun h ↦ ⟨fun k ↦ ?_, fun k ↦ ?_⟩, fun ⟨heven, hodd⟩ ↦ ?_⟩
  · have hk := congrFun h ⟨2 * k.1, by omega⟩; rw [convectionMatrixC_mulVec_apply] at hk; linarith
  · have hk := congrFun h ⟨2 * k.1 + 1, by omega⟩
    rw [convectionMatrixC_mulVec_apply] at hk; linarith
  · ext i; rw [convectionMatrixC_mulVec_apply]
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' i.1
    · have h1 := heven ⟨k, by omega⟩
      rw [show i = ⟨2 * k, by omega⟩ from Fin.ext hk]; dsimp; linarith
    · have h1 := hodd ⟨k, by omega⟩
      rw [show i = ⟨2 * k + 1, by omega⟩ from Fin.ext hk]; dsimp; linarith

/-- Explicit closed-form unique solution `\eqref{sys-sol-odd}` for `C *ᵥ U = F` when
`n = 2m + 1`. -/
theorem convectionMatrixC_mulVec_odd_iff (m : ℕ) (U F : Fin (2 * m) → ℝ) :
    convectionMatrixC (2 * m + 1) *ᵥ U = F ↔
      (∀ k : Fin m,
          U ⟨2 * k.1 + 1, by omega⟩ = 2 * ∑ j ∈ Finset.Iic k, F ⟨2 * j.1, by omega⟩) ∧
        (∀ k : Fin m,
          U ⟨2 * k.1, by omega⟩ = -2 * ∑ j ∈ Finset.Ici k, F ⟨2 * j.1 + 1, by omega⟩) := by
  rw [convectionMatrixC_mulVec_odd_decoupled]
  refine ⟨fun ⟨heven, hodd⟩ ↦ ?_, fun ⟨heven, hodd⟩ ↦ ⟨fun k ↦ ?_, fun k ↦ ?_⟩⟩
  · have hu_even : ∀ r ≤ m, uPad (2 * m + 1) U (2 * r) =
        2 * ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < r), F ⟨2 * j.1, by omega⟩ := by
      intro r hr; induction r with
      | zero => simp
      | succ r ih =>
        let rk : Fin m := ⟨r, by omega⟩
        have hstep := heven rk
        have hflt : Finset.univ.filter (fun j : Fin m ↦ j.1 < r + 1) =
            insert rk (Finset.univ.filter (fun j : Fin m ↦ j.1 < r)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, rk]; omega
        rw [show 2 * (r + 1) = 2 * r + 2 by ring, hflt, Finset.sum_insert
          (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, rk]; omega), mul_add]
        linarith [ih (by omega)]
    have hu_odd : ∀ d ≤ m, uPad (2 * m + 1) U (2 * (m - d) + 1) =
        -2 * ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1),
          F ⟨2 * j.1 + 1, by omega⟩ := by
      intro d hd; induction d with
      | zero =>
        simp only [Nat.sub_zero, uPad_self]
        rw [show Finset.univ.filter (fun j : Fin m ↦ m ≤ j.1) = ∅ from by
          ext j; simp [show ¬ m ≤ j.1 by omega], Finset.sum_empty, mul_zero]
      | succ d ih =>
        let rk : Fin m := ⟨m - (d + 1), by omega⟩
        have hstep := hodd rk
        rw [show 2 * rk.1 + 3 = 2 * (m - d) + 1 by dsimp [rk]; omega] at hstep
        have hflt : Finset.univ.filter (fun j : Fin m ↦ m - (d + 1) ≤ j.1) =
            insert rk (Finset.univ.filter (fun j : Fin m ↦ m - d ≤ j.1)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, rk]; omega
        rw [hflt, Finset.sum_insert
          (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, rk]; omega), mul_add]
        dsimp [rk] at hstep; linarith [ih (by omega)]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · have h1 := hu_even (k.1 + 1) (by omega)
      rw [uPad_of_mem_eq (2 * m + 1) U (2 * (k.1 + 1)) (2 * k.1 + 1) (by omega) (by omega)
        (by omega) (by omega)] at h1
      rw [h1, show Finset.Iic k = Finset.univ.filter (fun j : Fin m ↦ j.1 < k.1 + 1) from by
        ext j; simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.le_def]; omega]
    · have h1 := hu_odd (m - k.1) (by omega)
      rw [show m - (m - k.1) = k.1 by omega, uPad_of_mem_eq (2 * m + 1) U (2 * k.1 + 1)
        (2 * k.1) (by omega) (by omega) (by omega) (by omega)] at h1
      rw [h1, show Finset.Ici k = Finset.univ.filter (fun j : Fin m ↦ k.1 ≤ j.1) from by
        ext j; simp only [Finset.mem_Ici, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.le_def]]
  · have h2 : uPad (2 * m + 1) U (2 * k.1 + 2) =
        2 * ∑ j ∈ Finset.Iic k, F ⟨2 * j.1, by omega⟩ := by
      rw [uPad_of_mem_eq (2 * m + 1) U (2 * k.1 + 2) (2 * k.1 + 1) (by omega) (by omega)
        (by omega) (by omega), heven k]
    rcases k with ⟨_ | r, hr⟩
    · have hIic : Finset.Iic (⟨0, hr⟩ : Fin m) = {⟨0, hr⟩} := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
      rw [h2, hIic, Finset.sum_singleton]; simp
    · let k' : Fin m := ⟨r, by omega⟩
      have h0 : uPad (2 * m + 1) U (2 * (r + 1)) =
          2 * ∑ j ∈ Finset.Iic k', F ⟨2 * j.1, by omega⟩ := by
        rw [uPad_of_mem_eq (2 * m + 1) U (2 * (r + 1)) (2 * k'.1 + 1) (by omega) (by omega)
          (by omega) (by dsimp [k']; omega), heven k']
      have hIic : Finset.Iic (⟨r + 1, hr⟩ : Fin m) = insert ⟨r + 1, hr⟩ (Finset.Iic k') := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_def, k']; omega
      rw [h2, h0, hIic, Finset.sum_insert
        (by simp only [Finset.mem_Iic, Fin.le_def, k']; omega)]; ring
  · have h1 : uPad (2 * m + 1) U (2 * k.1 + 1) =
        -2 * ∑ j ∈ Finset.Ici k, F ⟨2 * j.1 + 1, by omega⟩ := by
      rw [uPad_of_mem_eq (2 * m + 1) U (2 * k.1 + 1) (2 * k.1) (by omega) (by omega)
        (by omega) (by omega), hodd k]
    by_cases hkm : k.1 + 1 < m
    · let k' : Fin m := ⟨k.1 + 1, hkm⟩
      have h3 : uPad (2 * m + 1) U (2 * k.1 + 3) =
          -2 * ∑ j ∈ Finset.Ici k', F ⟨2 * j.1 + 1, by omega⟩ := by
        rw [uPad_of_mem_eq (2 * m + 1) U (2 * k.1 + 3) (2 * k'.1) (by omega) (by omega)
          (by omega) (by dsimp [k']; omega), hodd k']
      have hIci : Finset.Ici k = insert k (Finset.Ici k') := by
        ext j; simp only [Finset.mem_Ici, Finset.mem_insert, Fin.ext_iff, Fin.le_def, k']; omega
      rw [h1, h3, hIci, Finset.sum_insert
        (by simp only [Finset.mem_Ici, Fin.le_def, k']; omega)]; ring
    · have hm1 : 2 * k.1 + 3 = 2 * m + 1 := by omega
      have hIci : Finset.Ici k = {k} := by
        ext j; simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
      rw [hm1, uPad_self, h1, hIci, Finset.sum_singleton]; ring

/-- Existence and uniqueness of the solution `U` to `C U = F` (`\eqref{lin-reduced}`) for any
odd mesh size `n = 2m + 1`. -/
theorem existsUnique_convectionMatrixC_mulVec_odd (m : ℕ) (F : Fin (2 * m) → ℝ) :
    ∃! U : Fin (2 * m) → ℝ, convectionMatrixC (2 * m + 1) *ᵥ U = F := by
  let U : Fin (2 * m) → ℝ := fun i ↦
    if h : Even i.1 then
      -2 * ∑ j ∈ Finset.Ici (⟨i.1 / 2, by omega⟩ : Fin m), F ⟨2 * j.1 + 1, by omega⟩
    else 2 * ∑ j ∈ Finset.Iic (⟨i.1 / 2, by omega⟩ : Fin m), F ⟨2 * j.1, by omega⟩
  have hsol : convectionMatrixC (2 * m + 1) *ᵥ U = F := by
    rw [convectionMatrixC_mulVec_odd_iff]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · dsimp [U]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by simp)]
      rw [show (⟨(2 * k.1 + 1) / 2, by omega⟩ : Fin m) = k from Fin.ext (by dsimp; omega)]
    · dsimp [U]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (even_two_mul k.1) h]
      rw [show (⟨(2 * k.1) / 2, by omega⟩ : Fin m) = k from Fin.ext (by dsimp; omega)]
  refine ⟨U, hsol, fun V hV ↦ ?_⟩
  rw [convectionMatrixC_mulVec_odd_iff] at hsol hV
  ext i; obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' i.1
  · rw [show i = ⟨2 * k, by omega⟩ from Fin.ext hk, hV.2 ⟨k, by omega⟩, hsol.2 ⟨k, by omega⟩]
  · rw [show i = ⟨2 * k + 1, by omega⟩ from Fin.ext hk, hV.1 ⟨k, by omega⟩, hsol.1 ⟨k, by omega⟩]

/-- Closed-form oscillatory solution `\eqref{sys-sol-odd-f1}` for `f = 1`, `n = 2m + 1`:
even nodes interpolate `x` (`u_{2k} = x_{2k}`) and odd nodes interpolate `x - 1`
(`u_{2k+1} = x_{2k+1} - 1`). -/
theorem convectionMatrixC_mulVec_odd_const_one (m : ℕ) {U : Fin (2 * m) → ℝ}
    (hU : convectionMatrixC (2 * m + 1) *ᵥ U = standardLoadVec (2 * m + 1) constOneL2) :
    (∀ k : Fin m, U ⟨2 * k.1 + 1, by omega⟩ = meshNode (2 * m + 1) (2 * k.1 + 2)) ∧
      (∀ k : Fin m, U ⟨2 * k.1, by omega⟩ = meshNode (2 * m + 1) (2 * k.1 + 1) - 1) := by
  rw [convectionMatrixC_mulVec_odd_iff] at hU
  simp_rw [standardLoadVec_const_one, Finset.sum_const, Fin.card_Iic, Fin.card_Ici,
    nsmul_eq_mul, meshStep_eq] at hU
  simp_rw [meshNode_eq]
  have hn0 : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [hU.1 k]; push_cast; field_simp [hn0]
  · rw [hU.2 k]; push_cast [Nat.cast_sub (by omega : k.1 ≤ m)]; field_simp [hn0]; ring

/-- Midpoint-rule step on even nodes (`\eqref{sys-even}` with trapezoid RHS `h g(x_{i+1})`)
approximating the reduced IVP `\eqref{VF1d-reduced}` with step `2h`. -/
theorem midpoint_rule_odd_even (m : ℕ) (g : ℝ → ℝ) {U : Fin (2 * m) → ℝ}
    (hU : convectionMatrixC (2 * m + 1) *ᵥ U =
      fun i ↦ meshStep (2 * m + 1) * g (meshNode (2 * m + 1) (i.1 + 1))) (k : Fin m) :
    uPad (2 * m + 1) U (2 * k.1 + 2) - uPad (2 * m + 1) U (2 * k.1) =
      2 * meshStep (2 * m + 1) * g (meshNode (2 * m + 1) (2 * k.1 + 1)) := by
  simpa [mul_assoc] using ((convectionMatrixC_mulVec_odd_decoupled m U _).mp hU).1 k

/-- Midpoint-rule step on odd nodes (`\eqref{sys-odd}` with trapezoid RHS `h g(x_{i+1})`)
approximating the reduced terminal IVP `\eqref{VF1d-reduced2}` with step `2h`. -/
theorem midpoint_rule_odd_odd (m : ℕ) (g : ℝ → ℝ) {U : Fin (2 * m) → ℝ}
    (hU : convectionMatrixC (2 * m + 1) *ᵥ U =
      fun i ↦ meshStep (2 * m + 1) * g (meshNode (2 * m + 1) (i.1 + 1))) (k : Fin m) :
    uPad (2 * m + 1) U (2 * k.1 + 3) - uPad (2 * m + 1) U (2 * k.1 + 1) =
      2 * meshStep (2 * m + 1) * g (meshNode (2 * m + 1) (2 * k.1 + 2)) := by
  simpa [mul_assoc] using ((convectionMatrixC_mulVec_odd_decoupled m U _).mp hU).2 k

/-- Compatibility obstruction for even `n = 2m`: every solvable RHS of `C U = F` must satisfy
`∑_{k=0}^{m-1} F_{2k} = 0`. -/
theorem even_convectionMatrixC_sum_eq_zero (m : ℕ) {U F : Fin (2 * m - 1) → ℝ}
    (hU : convectionMatrixC (2 * m) *ᵥ U = F) :
    ∑ k : Fin m, F ⟨2 * k.1, by omega⟩ = 0 := by
  have hterm : ∀ k : Fin m, F ⟨2 * k.1, by omega⟩ =
      (1 / 2 : ℝ) * (uPad (2 * m) U (2 * k.1 + 2) - uPad (2 * m) U (2 * k.1)) := fun k ↦ by
    have hk := congrFun hU ⟨2 * k.1, by omega⟩
    rw [convectionMatrixC_mulVec_apply] at hk; exact hk.symm
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ uPad (2 * m) U (2 * k + 2) - uPad (2 * m) U (2 * k)),
    show (fun k : ℕ ↦ uPad (2 * m) U (2 * k + 2) - uPad (2 * m) U (2 * k)) =
      fun k ↦ uPad (2 * m) U (2 * (k + 1)) - uPad (2 * m) U (2 * k) from rfl,
    Finset.sum_range_sub (fun k ↦ uPad (2 * m) U (2 * k)), mul_zero, uPad_zero, uPad_self]; ring

/-- Nonexistence of solutions to `C U = F` for even `n = 2m` (`1 ≤ m`) when `f = 1`. -/
theorem not_exists_convectionMatrixC_mulVec_even_one {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ U : Fin (2 * m - 1) → ℝ,
      convectionMatrixC (2 * m) *ᵥ U = standardLoadVec (2 * m) constOneL2 := by
  rintro ⟨U, hU⟩
  have h0 := even_convectionMatrixC_sum_eq_zero m hU
  simp_rw [standardLoadVec_const_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    meshStep_eq] at h0
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (m : ℝ) * (1 / ((2 * m : ℕ) : ℝ)) = 1 / 2 by push_cast; field_simp [hm0]] at h0
  norm_num at h0

/-- Null-space vector for `C` at even `n = 2m`: constant `c` on odd 1-based nodes (`Even`
0-based indices) and `0` on even 1-based nodes. -/
def evenKerVec (m : ℕ) (c : ℝ) : Fin (2 * m - 1) → ℝ :=
  fun i ↦ if Even i.1 then c else 0

/-- Unfolding identity for `evenKerVec`. -/
theorem evenKerVec_def (m : ℕ) (c : ℝ) :
    evenKerVec m c = fun i : Fin (2 * m - 1) ↦ if Even i.1 then c else 0 := by rfl

/-- Entry formula for `evenKerVec`. -/
@[simp, grind =]
theorem evenKerVec_apply (m : ℕ) (c : ℝ) (i : Fin (2 * m - 1)) :
    evenKerVec m c i = if Even i.1 then c else 0 := by rfl

/-- Every `evenKerVec m c` lies in `ker (convectionMatrixC (2 * m))`. -/
theorem convectionMatrixC_mulVec_evenKerVec (m : ℕ) (c : ℝ) :
    convectionMatrixC (2 * m) *ᵥ evenKerVec m c = 0 := by
  ext i; rw [convectionMatrixC_mulVec_apply, Pi.zero_apply]
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' i.1
  · have h2 : uPad (2 * m) (evenKerVec m c) (i.1 + 2) = 0 := by
      by_cases hlt : i.1 + 2 < 2 * m
      · rw [uPad_of_mem (2 * m) _ (by omega) hlt, evenKerVec_apply, ite_eq_right_iff.mpr fun h ↦
          absurd h (by rw [Nat.not_even_iff_odd]; exact ⟨k, by dsimp; omega⟩)]
      · rw [uPad_def, dite_eq_right_iff]; intro h; omega
    have h0 : uPad (2 * m) (evenKerVec m c) i.1 = 0 := by
      by_cases h1 : 1 ≤ i.1
      · rw [uPad_of_mem (2 * m) _ h1 (by omega), evenKerVec_apply, ite_eq_right_iff.mpr fun h ↦
          absurd h (by rw [Nat.not_even_iff_odd]; exact ⟨k - 1, by dsimp; omega⟩)]
      · rw [show i.1 = 0 by omega, uPad_zero]
    rw [h2, h0]; ring
  · have h2 : uPad (2 * m) (evenKerVec m c) (i.1 + 2) = c := by
      rw [uPad_of_mem (2 * m) _ (by omega) (by omega), evenKerVec_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨k + 1, by dsimp; omega⟩ h]
    have h0 : uPad (2 * m) (evenKerVec m c) i.1 = c := by
      rw [uPad_of_mem (2 * m) _ (by omega) (by omega), evenKerVec_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, by dsimp; omega⟩ h]
    rw [h2, h0]; ring

/-- Non-uniqueness of `C U = F` for even `n = 2m` (`1 ≤ m`): `ker C` is nontrivial. -/
theorem exists_nonzero_ker_convectionMatrixC_even {m : ℕ} (hm : 1 ≤ m) :
    ∃ U : Fin (2 * m - 1) → ℝ, U ≠ 0 ∧ convectionMatrixC (2 * m) *ᵥ U = 0 := by
  refine ⟨evenKerVec m 1, fun h0 ↦ ?_, convectionMatrixC_mulVec_evenKerVec m 1⟩
  have hval := congrFun h0 ⟨0, by omega⟩; simp at hval

end Papers.arxiv_2302_07809

end
