module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Hansen, "Geometric properties for a
   class of deformed trace functions", arXiv:2307.13097, https://arxiv.org/abs/2307.13097, DOI:
   https://doi.org/10.1007/s43034-024-00353-w. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Section 1: Deformed Logarithm, Exponential, Min-Max, and Tracial Young Inequalities

Formalization of Section 1 (`Preliminaries`) of Frank Hansen,
*Geometric properties for a class of deformed trace functions* (`arXiv:2307.13097v1`,
`main.tex` lines 48–212), proved under standard Lean axioms. This
module covers the scalar deformed logarithm and exponential, their power-scaling identities,
partial-extremum convexity and concavity, and the tracial Young inequalities for positive definite
matrices over an `RCLike` field `𝕜`.

## Main declarations

- **Deformed logarithm and exponential**:
  - `Papers.arxiv_2307_13097.deformedLog`, `deformedLog_def`, `deformedLog_one`,
    `deformedLog_of_ne`, `deformedLog_one_right`, `deformedLog_eq_integral`,
    `strictMonoOn_deformedLog`, `range_deformedLog_of_one_lt`, `range_deformedLog_of_lt_one`,
    `range_deformedLog_one`, `tendsto_deformedLog_one`.
  - `Papers.arxiv_2307_13097.InDeformedExpDomain`, `inDeformedExpDomain_def`,
    `inDeformedExpDomain_iff`, `inDeformedExpDomain_one`, `inDeformedExpDomain_zero`,
    `inDeformedExpDomain_iff_gt`, `inDeformedExpDomain_iff_lt`.
  - `Papers.arxiv_2307_13097.deformedExp`, `deformedExp_def`, `deformedExp_one`,
    `deformedExp_of_ne`, `deformedExp_zero`, `deformedExp_pos`, `deformedExp_deformedLog`,
    `deformedLog_deformedExp`, `inDeformedExpDomain_deformedLog`, `tendsto_deformedExp_one`.
  - `hasDerivAt_deformedLog`, `hasDerivAt_deformedExp`.
- **Exponent identities and erratum witness**:
  - `deformedLog_rpow`, `rpow_deformedExp`,
    `not_inDeformedExpDomain_mul_of_inDeformedExpDomain_snd`.
- **Convexity and concavity of partial extrema**:
  - `convexOn_sInf_snd`, `convexOn_sSup_snd`, `concaveOn_sInf_snd`, `concaveOn_sSup_snd`.
- **Tracial Young inequalities**:
  - `re_trace_rpow_mul_rpow_le`, `le_re_trace_rpow_mul_rpow`, `re_trace_rpow_mul_rpow_self`.

## Source correspondence

- Section 1.1 (`lines 62–95`), Eq. (1):
  `deformedLog`, `deformedLog_eq_integral`, `strictMonoOn_deformedLog`,
  `range_deformedLog_of_one_lt`, `range_deformedLog_of_lt_one`, `range_deformedLog_one`,
  `tendsto_deformedLog_one`, `InDeformedExpDomain`, `inDeformedExpDomain_iff_gt`,
  `inDeformedExpDomain_iff_lt`, `deformedExp`, `deformedExp_pos`, `deformedExp_deformedLog`,
  `deformedLog_deformedExp`, `tendsto_deformedExp_one`, `hasDerivAt_deformedLog`,
  `hasDerivAt_deformedExp`.
- Section 1.1 (`lines 100–125`), Lemma 1.1:
  `deformedLog_rpow`, `rpow_deformedExp`, `not_inDeformedExpDomain_mul_of_inDeformedExpDomain_snd`.
- Section 1.2 (`lines 133–179`), partial-extremum min-max lemma:
  `convexOn_sInf_snd`, `convexOn_sSup_snd`, `concaveOn_sInf_snd`, `concaveOn_sSup_snd`.
- Section 1.3 (`lines 187–207`), Proposition 1.3:
  `re_trace_rpow_mul_rpow_le`, `le_re_trace_rpow_mul_rpow`, `re_trace_rpow_mul_rpow_self`.
-/

public section

namespace Papers.arxiv_2307_13097

open Filter Matrix Set Topology
open scoped ComplexOrder InnerProductSpace MatrixOrder

/-! ### Deformed logarithm and exponential -/

/-- The $p$-deformed logarithm (Tsallis $p$-logarithm) $\log_p x$: equal to $\log x$ when
$p = 1$ and $(x^{p - 1} - 1) / (p - 1)$ when $p \ne 1$. -/
noncomputable def deformedLog (p x : ℝ) : ℝ :=
  if p = 1 then Real.log x else (x ^ (p - 1) - 1) / (p - 1)

/-- Definitional characterization of `deformedLog`. -/
theorem deformedLog_def :
    deformedLog = fun p x : ℝ ↦ if p = 1 then Real.log x else (x ^ (p - 1) - 1) / (p - 1) := by
  rfl

/-- Evaluation of `deformedLog` on `(p, x)`. -/
theorem deformedLog_apply (p x : ℝ) :
    deformedLog p x = if p = 1 then Real.log x else (x ^ (p - 1) - 1) / (p - 1) := by
  rfl

@[simp]
theorem deformedLog_one (x : ℝ) : deformedLog 1 x = Real.log x := by
  simp [deformedLog]

/-- Formula for `deformedLog p x` when `p ≠ 1`. -/
theorem deformedLog_of_ne {p : ℝ} (hp : p ≠ 1) (x : ℝ) :
    deformedLog p x = (x ^ (p - 1) - 1) / (p - 1) := by
  simp [deformedLog, hp]

@[simp]
theorem deformedLog_one_right (p : ℝ) : deformedLog p 1 = 0 := by
  by_cases hp : p = 1 <;> simp [deformedLog, hp]

/-- Integral representation $\log_p x = \int_1^x t^{p - 2}\,dt$ for positive $x$. -/
theorem deformedLog_eq_integral {p x : ℝ} (hx : 0 < x) :
    deformedLog p x = ∫ t in (1 : ℝ)..x, t ^ (p - 2) := by
  by_cases hp : p = 1
  · subst hp
    have hpow : (fun t : ℝ ↦ t ^ ((1 : ℝ) - 2)) = fun t : ℝ ↦ t⁻¹ := by
      ext t
      norm_num [Real.rpow_neg_one]
    rw [deformedLog_one, hpow, integral_inv_of_pos zero_lt_one hx, div_one]
  · have hne : p - 2 ≠ -1 := fun h ↦ hp (by linarith)
    have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) x := notMem_uIcc_of_lt zero_lt_one hx
    rw [deformedLog_of_ne hp, integral_rpow (Or.inr ⟨hne, h0⟩)]
    have hexp : p - 2 + 1 = p - 1 := by ring
    rw [hexp, Real.one_rpow]

/-- For every real parameter `p`, `deformedLog p` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_deformedLog (p : ℝ) : StrictMonoOn (deformedLog p) (Set.Ioi 0) := by
  rcases lt_trichotomy p 1 with hp | rfl | hp
  · intro x hx y _ hxy
    have hneg : p - 1 < 0 := sub_neg.mpr hp
    rw [deformedLog_of_ne hp.ne, deformedLog_of_ne hp.ne, div_lt_div_right_of_neg hneg]
    exact sub_lt_sub_right (Real.rpow_lt_rpow_of_neg hx hxy hneg) 1
  · rw [show deformedLog 1 = Real.log from funext deformedLog_one]
    exact Real.strictMonoOn_log
  · intro x hx y _ hxy
    have hpos : 0 < p - 1 := sub_pos.mpr hp
    rw [deformedLog_of_ne hp.ne', deformedLog_of_ne hp.ne']
    exact div_lt_div_of_pos_right (sub_lt_sub_right (Real.rpow_lt_rpow hx.le hxy hpos) 1) hpos

/-- Natural domain of the $p$-deformed exponential $\exp_p$: all $x \in \mathbb{R}$ when $p = 1$,
and $x$ satisfying $x(p - 1) + 1 > 0$ when $p \ne 1$. -/
def InDeformedExpDomain (p x : ℝ) : Prop :=
  p = 1 ∨ 0 < x * (p - 1) + 1

/-- Definitional characterization of `InDeformedExpDomain`. -/
theorem inDeformedExpDomain_def (p x : ℝ) :
    InDeformedExpDomain p x ↔ p = 1 ∨ 0 < x * (p - 1) + 1 := by
  rfl

@[simp]
theorem inDeformedExpDomain_iff {p x : ℝ} :
    InDeformedExpDomain p x ↔ p = 1 ∨ 0 < x * (p - 1) + 1 := by
  rfl

/-- At `p = 1`, every real number `x` lies in `InDeformedExpDomain 1`. -/
theorem inDeformedExpDomain_one (x : ℝ) : InDeformedExpDomain 1 x :=
  Or.inl rfl

/-- Zero lies in `InDeformedExpDomain p` for every real exponent `p`. -/
theorem inDeformedExpDomain_zero (p : ℝ) : InDeformedExpDomain p 0 :=
  Or.inr (by norm_num)

/-- When `1 < p`, `x` lies in the domain of $\exp_p$ iff $-(p - 1)^{-1} < x$. -/
theorem inDeformedExpDomain_iff_gt {p : ℝ} (hp : 1 < p) (x : ℝ) :
    InDeformedExpDomain p x ↔ -(p - 1)⁻¹ < x := by
  have hpos : 0 < p - 1 := sub_pos.mpr hp
  have hinv : (-1 : ℝ) / (p - 1) = -(p - 1)⁻¹ := by ring
  rw [inDeformedExpDomain_def, or_iff_right hp.ne']
  constructor <;> intro h
  · have h1 : -1 < x * (p - 1) := by linarith
    rw [← div_lt_iff₀ hpos, hinv] at h1
    exact h1
  · have h1 : (-1 : ℝ) / (p - 1) < x := by linarith
    rw [div_lt_iff₀ hpos] at h1
    linarith

/-- When `p < 1`, `x` lies in the domain of $\exp_p$ iff $x < -(p - 1)^{-1}$. -/
theorem inDeformedExpDomain_iff_lt {p : ℝ} (hp : p < 1) (x : ℝ) :
    InDeformedExpDomain p x ↔ x < -(p - 1)⁻¹ := by
  have hneg : p - 1 < 0 := sub_neg.mpr hp
  have hinv : (-1 : ℝ) / (p - 1) = -(p - 1)⁻¹ := by ring
  rw [inDeformedExpDomain_def, or_iff_right hp.ne]
  constructor <;> intro h
  · have h1 : -1 < x * (p - 1) := by linarith
    rw [← lt_div_iff_of_neg hneg, hinv] at h1
    exact h1
  · have h1 : x < (-1 : ℝ) / (p - 1) := by linarith
    rw [lt_div_iff_of_neg hneg] at h1
    linarith

/-- The $p$-deformed exponential $\exp_p x$: equal to $\exp x$ when $p = 1$ and
$(x(p - 1) + 1)^{1 / (p - 1)}$ when $p \ne 1$. -/
noncomputable def deformedExp (p x : ℝ) : ℝ :=
  if p = 1 then Real.exp x else (x * (p - 1) + 1) ^ (1 / (p - 1))

/-- Definitional characterization of `deformedExp`. -/
theorem deformedExp_def :
    deformedExp = fun p x : ℝ ↦
      if p = 1 then Real.exp x else (x * (p - 1) + 1) ^ (1 / (p - 1)) := by
  rfl

/-- Evaluation of `deformedExp` on `(p, x)`. -/
theorem deformedExp_apply (p x : ℝ) :
    deformedExp p x = if p = 1 then Real.exp x else (x * (p - 1) + 1) ^ (1 / (p - 1)) := by
  rfl

@[simp]
theorem deformedExp_one (x : ℝ) : deformedExp 1 x = Real.exp x := by
  simp [deformedExp]

/-- Formula for `deformedExp p x` when `p ≠ 1`. -/
theorem deformedExp_of_ne {p : ℝ} (hp : p ≠ 1) (x : ℝ) :
    deformedExp p x = (x * (p - 1) + 1) ^ (1 / (p - 1)) := by
  simp [deformedExp, hp]

@[simp]
theorem deformedExp_zero (p : ℝ) : deformedExp p 0 = 1 := by
  by_cases hp : p = 1 <;> simp [deformedExp, hp]

/-- On `InDeformedExpDomain p`, `deformedExp p` is strictly positive. -/
theorem deformedExp_pos {p x : ℝ} (hx : InDeformedExpDomain p x) : 0 < deformedExp p x := by
  by_cases hp : p = 1
  · subst hp
    simpa only [deformedExp_one] using Real.exp_pos x
  · rw [deformedExp_of_ne hp]
    exact Real.rpow_pos_of_pos (hx.resolve_left hp) _

/-- `deformedExp p` is a left inverse to `deformedLog p` on `(0, ∞)`. -/
theorem deformedExp_deformedLog {p x : ℝ} (hx : 0 < x) :
    deformedExp p (deformedLog p x) = x := by
  by_cases hp : p = 1
  · subst hp
    simpa only [deformedLog_one, deformedExp_one] using Real.exp_log hx
  · have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
    rw [deformedLog_of_ne hp, deformedExp_of_ne hp, div_mul_cancel₀ _ hp1, sub_add_cancel,
      ← Real.rpow_mul hx.le, mul_one_div_cancel hp1, Real.rpow_one]

/-- `deformedLog p` is a left inverse to `deformedExp p` on `InDeformedExpDomain p`. -/
theorem deformedLog_deformedExp {p x : ℝ} (hx : InDeformedExpDomain p x) :
    deformedLog p (deformedExp p x) = x := by
  by_cases hp : p = 1
  · subst hp
    simpa only [deformedExp_one, deformedLog_one] using Real.log_exp x
  · have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
    have hpos : 0 < x * (p - 1) + 1 := hx.resolve_left hp
    rw [deformedExp_of_ne hp, deformedLog_of_ne hp, ← Real.rpow_mul hpos.le,
      one_div_mul_cancel hp1, Real.rpow_one, add_sub_cancel_right, mul_div_cancel_right₀ _ hp1]

/-- For every positive `x`, `deformedLog p x` belongs to `InDeformedExpDomain p`. -/
theorem inDeformedExpDomain_deformedLog {p x : ℝ} (hx : 0 < x) :
    InDeformedExpDomain p (deformedLog p x) := by
  by_cases hp : p = 1
  · exact Or.inl hp
  · refine Or.inr ?_
    rw [deformedLog_of_ne hp, div_mul_cancel₀ _ (sub_ne_zero.mpr hp), sub_add_cancel]
    exact Real.rpow_pos_of_pos hx _

/-- For `1 < p`, the image of `(0, ∞)` under `deformedLog p` is `(-(p - 1)⁻¹, ∞)`. -/
theorem range_deformedLog_of_one_lt {p : ℝ} (hp : 1 < p) :
    deformedLog p '' Set.Ioi 0 = Set.Ioi (-(p - 1)⁻¹) := by
  ext y
  rw [Set.mem_image, Set.mem_Ioi, ← inDeformedExpDomain_iff_gt hp]
  refine ⟨?_, fun hy ↦ ⟨deformedExp p y, deformedExp_pos hy, deformedLog_deformedExp hy⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact inDeformedExpDomain_deformedLog hx

/-- For `p < 1`, the image of `(0, ∞)` under `deformedLog p` is `(-∞, -(p - 1)⁻¹)`. -/
theorem range_deformedLog_of_lt_one {p : ℝ} (hp : p < 1) :
    deformedLog p '' Set.Ioi 0 = Set.Iio (-(p - 1)⁻¹) := by
  ext y
  rw [Set.mem_image, Set.mem_Iio, ← inDeformedExpDomain_iff_lt hp]
  refine ⟨?_, fun hy ↦ ⟨deformedExp p y, deformedExp_pos hy, deformedLog_deformedExp hy⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact inDeformedExpDomain_deformedLog hx

/-- At `p = 1`, the image of `(0, ∞)` under `deformedLog 1` is all of `ℝ`. -/
theorem range_deformedLog_one : deformedLog 1 '' Set.Ioi 0 = Set.univ := by
  ext y
  refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨Real.exp y, Real.exp_pos y, ?_⟩⟩
  rw [deformedLog_one, Real.log_exp]

/-- For fixed `x > 0`, `deformedLog p x` converges to `Real.log x` as `p → 1`. -/
theorem tendsto_deformedLog_one {x : ℝ} (hx : 0 < x) :
    Tendsto (fun p ↦ deformedLog p x) (𝓝 1) (𝓝 (Real.log x)) := by
  rw [← nhdsNE_sup_pure (1 : ℝ), tendsto_sup]
  refine ⟨?_, ?_⟩
  · have hderiv : HasDerivAt (fun h : ℝ ↦ x ^ h) (Real.log x) 0 := by
      simpa only [Real.rpow_zero, one_mul] using
        (Real.hasStrictDerivAt_const_rpow hx 0).hasDerivAt
    have hslope : Tendsto (fun h : ℝ ↦ (x ^ h - 1) / h) (𝓝[≠] 0) (𝓝 (Real.log x)) := by
      refine (hasDerivAt_iff_tendsto_slope.mp hderiv).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h _
      simp [slope_def_field]
    have hsub : Tendsto (fun p : ℝ ↦ p - 1) (𝓝[≠] 1) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨((continuous_id.sub continuous_const).tendsto' 1 0 (sub_self 1)).mono_left
          nhdsWithin_le_nhds,
         eventually_nhdsWithin_of_forall fun p hp ↦ sub_ne_zero.mpr hp⟩
    refine (hslope.comp hsub).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (deformedLog_of_ne hp x).symm
  · rw [tendsto_pure_left]
    intro s hs
    simpa only [deformedLog_one] using mem_of_mem_nhds hs

/-- For fixed `x : ℝ`, `deformedExp p x` converges to `Real.exp x` as `p → 1`. -/
theorem tendsto_deformedExp_one (x : ℝ) :
    Tendsto (fun p ↦ deformedExp p x) (𝓝 1) (𝓝 (Real.exp x)) := by
  rw [← nhdsNE_sup_pure (1 : ℝ), tendsto_sup]
  refine ⟨?_, ?_⟩
  · have hg : HasDerivAt (fun h : ℝ ↦ Real.log (x * h + 1)) x 0 := by
      have hlin : HasDerivAt (fun h : ℝ ↦ x * h + 1) x 0 := by
        simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_mul x).add_const 1
      simpa only [mul_zero, zero_add, div_one] using hlin.log (by norm_num)
    have hslope : Tendsto (fun h : ℝ ↦ Real.log (x * h + 1) / h) (𝓝[≠] 0) (𝓝 x) := by
      refine (hasDerivAt_iff_tendsto_slope.mp hg).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h _
      simp [slope_def_field]
    have hsub : Tendsto (fun p : ℝ ↦ p - 1) (𝓝[≠] 1) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨((continuous_id.sub continuous_const).tendsto' 1 0 (sub_self 1)).mono_left
          nhdsWithin_le_nhds,
         eventually_nhdsWithin_of_forall fun p hp ↦ sub_ne_zero.mpr hp⟩
    have hexp :
        Tendsto (fun p : ℝ ↦ Real.exp (Real.log (x * (p - 1) + 1) / (p - 1))) (𝓝[≠] 1)
          (𝓝 (Real.exp x)) :=
      Real.continuous_exp.continuousAt.tendsto.comp (hslope.comp hsub)
    have hpos : ∀ᶠ p : ℝ in 𝓝[≠] 1, 0 < x * (p - 1) + 1 := by
      have hcont : Continuous fun p : ℝ ↦ x * (p - 1) + 1 := by fun_prop
      have htend : Tendsto (fun p : ℝ ↦ x * (p - 1) + 1) (𝓝 1) (𝓝 1) := by
        simpa only [sub_self, mul_zero, zero_add] using hcont.tendsto 1
      exact (htend.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds zero_lt_one)
    refine hexp.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hpos] with p hp hpos_p
    rw [deformedExp_of_ne hp, Real.rpow_def_of_pos hpos_p, mul_one_div]
  · rw [tendsto_pure_left]
    intro s hs
    simpa only [deformedExp_one] using mem_of_mem_nhds hs

/-- Derivative of `deformedLog p` at `x > 0`: $\frac{d}{dx}\log_p x = x^{p - 2}$. -/
theorem hasDerivAt_deformedLog {p x : ℝ} (hx : 0 < x) :
    HasDerivAt (deformedLog p) (x ^ (p - 2)) x := by
  by_cases hp : p = 1
  · subst hp
    have hfun : deformedLog 1 = Real.log := funext deformedLog_one
    rw [hfun, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    exact Real.hasDerivAt_log hx.ne'
  · have hfun : deformedLog p = fun t : ℝ ↦ (t ^ (p - 1) - 1) / (p - 1) :=
      funext (deformedLog_of_ne hp)
    rw [hfun]
    have hd :=
      ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hx.ne')).sub_const 1).div_const (p - 1)
    convert hd using 1
    rw [mul_div_cancel_left₀ _ (sub_ne_zero.mpr hp), show p - 1 - 1 = p - 2 by ring]

/-- Derivative of `deformedExp p` on `InDeformedExpDomain p`:
$\frac{d}{dx}\exp_p x = (\exp_p x)^{2 - p}$. -/
theorem hasDerivAt_deformedExp {p x : ℝ} (hx : InDeformedExpDomain p x) :
    HasDerivAt (deformedExp p) ((deformedExp p x) ^ (2 - p)) x := by
  by_cases hp : p = 1
  · subst hp
    have hfun : deformedExp 1 = Real.exp := funext deformedExp_one
    rw [hfun, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    exact Real.hasDerivAt_exp x
  · have hfun : deformedExp p = fun t : ℝ ↦ (t * (p - 1) + 1) ^ (1 / (p - 1)) :=
      funext (deformedExp_of_ne hp)
    have hpos : 0 < x * (p - 1) + 1 := hx.resolve_left hp
    have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
    rw [hfun]
    have hlin : HasDerivAt (fun t : ℝ ↦ t * (p - 1) + 1) (p - 1) x := by
      simpa only [one_mul] using ((hasDerivAt_id' x).mul_const (p - 1)).add_const 1
    have hd := hlin.rpow_const (p := 1 / (p - 1)) (Or.inl hpos.ne')
    convert hd using 1
    rw [← Real.rpow_mul hpos.le, mul_one_div_cancel hp1, one_mul]
    congr 1
    field_simp [hp1]
    ring

/-! ### Exponent scaling identities and erratum witness -/

/-- Power-scaling identity for the deformed logarithm: for all `p, q : ℝ` and `x > 0`,
$\log_p(x^q) = q \log_{1 + q(p - 1)} x$. -/
theorem deformedLog_rpow {p q x : ℝ} (hx : 0 < x) :
    deformedLog p (x ^ q) = q * deformedLog (1 + q * (p - 1)) x := by
  by_cases hq : q = 0
  · subst hq
    simp only [Real.rpow_zero, deformedLog_one_right, zero_mul]
  · by_cases hp : p = 1
    · subst hp
      simp only [sub_self, mul_zero, add_zero, deformedLog_one, Real.log_rpow hx]
    · have hα : 1 + q * (p - 1) ≠ 1 := by
        intro h
        exact hq (mul_eq_zero.mp (by linarith : q * (p - 1) = 0) |>.resolve_right
          (sub_ne_zero.mpr hp))
      rw [deformedLog_of_ne hp, deformedLog_of_ne hα, ← Real.rpow_mul hx.le,
        add_sub_cancel_left]
      have hqp : q * (p - 1) ≠ 0 := mul_ne_zero hq (sub_ne_zero.mpr hp)
      field_simp [hqp, sub_ne_zero.mpr hp]

/-- Repaired power-scaling identity for the deformed exponential: for any `p : ℝ`, `q ≠ 0`, and
`x` in `InDeformedExpDomain p`, `q * x` lies in `InDeformedExpDomain (1 + (p - 1) / q)`
and $(\exp_p x)^q = \exp_{1 + (p - 1) / q}(qx)$. -/
theorem rpow_deformedExp {p q x : ℝ} (hq : q ≠ 0) (hx : InDeformedExpDomain p x) :
    InDeformedExpDomain (1 + (p - 1) / q) (q * x) ∧
      (deformedExp p x) ^ q = deformedExp (1 + (p - 1) / q) (q * x) := by
  by_cases hp : p = 1
  · subst hp
    simp only [sub_self, zero_div, add_zero, inDeformedExpDomain_iff, true_or, deformedExp_one,
      true_and]
    rw [← Real.exp_mul, mul_comm x q]
  · have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
    have hβ : 1 + (p - 1) / q ≠ 1 := fun h ↦
      hp1 ((div_eq_zero_iff.mp (by linarith)).resolve_right hq)
    have hpos : 0 < x * (p - 1) + 1 := hx.resolve_left hp
    have heq : q * x * (1 + (p - 1) / q - 1) + 1 = x * (p - 1) + 1 := by
      field_simp [hq]
      ring
    refine ⟨Or.inr (heq ▸ hpos), ?_⟩
    rw [deformedExp_of_ne hp, deformedExp_of_ne hβ, ← Real.rpow_mul hpos.le, heq]
    congr 1
    field_simp [hq, hp1]
    ring

/-- Counterexample witnessing that the literal hypothesis "`x` in the domain of `exp_q`" (in
place of `exp_p`) fails for `p = 3`, `q = 2`, `x = -3 / 4`: `-3 / 4` lies in the domain of
`exp_2`, whereas `2 * (-3 / 4)` does not lie in the domain of `exp_{1 + (3 - 1) / 2}`. -/
theorem not_inDeformedExpDomain_mul_of_inDeformedExpDomain_snd :
    InDeformedExpDomain (2 : ℝ) (-3 / 4) ∧
      ¬ InDeformedExpDomain (1 + ((3 : ℝ) - 1) / 2) (2 * (-3 / 4)) := by
  rw [inDeformedExpDomain_def, inDeformedExpDomain_def]
  norm_num

/-! ### Partial-extremum convexity and concavity -/

section PartialExtrema

private lemma le_mul_sInf_of_forall_le {α : Type*} {s : Set α} (hs : s.Nonempty)
    {φ : α → ℝ} {c r : ℝ} (hc : 0 ≤ c) (h : ∀ x ∈ s, r ≤ c * φ x) :
    r ≤ c * sInf (φ '' s) := by
  rcases hc.eq_or_lt with rfl | hcpos
  · obtain ⟨x, hx⟩ := hs
    simpa using h x hx
  · rw [← div_le_iff₀' hcpos]
    refine le_csInf (hs.image φ) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (div_le_iff₀' hcpos).mpr (h x hx)

/-- Jointly convex functions have convex partial infima. -/
theorem convexOn_sInf_snd {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {X : Set E} {Y : Set F} {f : E → F → ℝ}
    (hXne : X.Nonempty) (hX : Convex ℝ X) (hY : Convex ℝ Y)
    (hf : ConvexOn ℝ (X ×ˢ Y) (Function.uncurry f))
    (hbdd : ∀ y ∈ Y, BddBelow ((fun x ↦ f x y) '' X)) :
    ConvexOn ℝ Y (fun y ↦ sInf ((fun x ↦ f x y) '' X)) := by
  refine ⟨hY, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  have hy : a • y₁ + b • y₂ ∈ Y := hY hy₁ hy₂ ha hb hab
  have hpair : ∀ x₁ ∈ X, ∀ x₂ ∈ X,
      sInf ((fun x ↦ f x (a • y₁ + b • y₂)) '' X) ≤ a * f x₁ y₁ + b * f x₂ y₂ := by
    intro x₁ hx₁ x₂ hx₂
    have hx : a • x₁ + b • x₂ ∈ X := hX hx₁ hx₂ ha hb hab
    have hinf := csInf_le (hbdd _ hy) ⟨a • x₁ + b • x₂, hx, rfl⟩
    have hconv := hf.2 (Set.mk_mem_prod hx₁ hy₁) (Set.mk_mem_prod hx₂ hy₂) ha hb hab
    exact hinf.trans hconv
  have h1 : ∀ x₁ ∈ X,
      sInf ((fun x ↦ f x (a • y₁ + b • y₂)) '' X) - a * f x₁ y₁ ≤
        b * sInf ((fun x ↦ f x y₂) '' X) := fun x₁ hx₁ ↦
    le_mul_sInf_of_forall_le hXne hb fun x₂ hx₂ ↦ sub_le_iff_le_add'.mpr (hpair x₁ hx₁ x₂ hx₂)
  have h2 :
      sInf ((fun x ↦ f x (a • y₁ + b • y₂)) '' X) - b * sInf ((fun x ↦ f x y₂) '' X) ≤
        a * sInf ((fun x ↦ f x y₁) '' X) :=
    le_mul_sInf_of_forall_le hXne ha fun x₁ hx₁ ↦
      sub_le_iff_le_add.mpr (by linarith [h1 x₁ hx₁])
  simpa only [smul_eq_mul] using sub_le_iff_le_add.mp h2

/-- Pointwise suprema of functions convex in the second variable are convex. -/
theorem convexOn_sSup_snd {E F : Type*} [AddCommGroup F] [Module ℝ F]
    {X : Set E} {Y : Set F} {f : E → F → ℝ}
    (hXne : X.Nonempty) (hY : Convex ℝ Y) (hf : ∀ x ∈ X, ConvexOn ℝ Y (f x))
    (hbdd : ∀ y ∈ Y, BddAbove ((fun x ↦ f x y) '' X)) :
    ConvexOn ℝ Y (fun y ↦ sSup ((fun x ↦ f x y) '' X)) := by
  refine ⟨hY, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  refine csSup_le (hXne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hconv := (hf x hx).2 hy₁ hy₂ ha hb hab
  have h1 : f x y₁ ≤ sSup ((fun x ↦ f x y₁) '' X) := le_csSup (hbdd y₁ hy₁) ⟨x, hx, rfl⟩
  have h2 : f x y₂ ≤ sSup ((fun x ↦ f x y₂) '' X) := le_csSup (hbdd y₂ hy₂) ⟨x, hx, rfl⟩
  refine hconv.trans ?_
  simpa only [smul_eq_mul] using
    add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- Pointwise infima of functions concave in the second variable are concave. -/
theorem concaveOn_sInf_snd {E F : Type*} [AddCommGroup F] [Module ℝ F]
    {X : Set E} {Y : Set F} {f : E → F → ℝ}
    (hXne : X.Nonempty) (hY : Convex ℝ Y) (hf : ∀ x ∈ X, ConcaveOn ℝ Y (f x))
    (hbdd : ∀ y ∈ Y, BddBelow ((fun x ↦ f x y) '' X)) :
    ConcaveOn ℝ Y (fun y ↦ sInf ((fun x ↦ f x y) '' X)) := by
  have hneg : ConvexOn ℝ Y (fun y ↦ sSup ((fun x ↦ -f x y) '' X)) := by
    refine convexOn_sSup_snd hXne hY (fun x hx ↦ (hf x hx).neg) fun y hy ↦ ?_
    rw [← Set.image_image (f := fun x ↦ f x y) (g := fun z ↦ -z), Set.image_neg_eq_neg]
    exact (hbdd y hy).neg
  have heq : (fun y ↦ sInf ((fun x ↦ f x y) '' X)) =
      -(fun y ↦ sSup ((fun x ↦ -f x y) '' X)) := by
    ext y
    simp only [Pi.neg_apply, Real.sInf_def, ← Set.image_neg_eq_neg, Set.image_image]
  rw [heq]
  exact hneg.neg

/-- Jointly concave functions have concave partial suprema. -/
theorem concaveOn_sSup_snd {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {X : Set E} {Y : Set F} {f : E → F → ℝ}
    (hXne : X.Nonempty) (hX : Convex ℝ X) (hY : Convex ℝ Y)
    (hf : ConcaveOn ℝ (X ×ˢ Y) (Function.uncurry f))
    (hbdd : ∀ y ∈ Y, BddAbove ((fun x ↦ f x y) '' X)) :
    ConcaveOn ℝ Y (fun y ↦ sSup ((fun x ↦ f x y) '' X)) := by
  have hneg : ConvexOn ℝ Y (fun y ↦ sInf ((fun x ↦ -f x y) '' X)) := by
    refine convexOn_sInf_snd hXne hX hY hf.neg fun y hy ↦ ?_
    rw [← Set.image_image (f := fun x ↦ f x y) (g := fun z ↦ -z), Set.image_neg_eq_neg]
    exact (hbdd y hy).neg
  have heq : (fun y ↦ sSup ((fun x ↦ f x y) '' X)) =
      -(fun y ↦ sInf ((fun x ↦ -f x y) '' X)) := by
    ext y
    simp only [Pi.neg_apply, Real.sInf_def, ← Set.image_neg_eq_neg, Set.image_image, neg_neg]
  rw [heq]
  exact hneg.neg

end PartialExtrema

/-! ### Tracial Young inequalities -/

section TracialYoung

private lemma rpow_mul_rpow_le_linear {p a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha : 0 < a) (hb : 0 < b) :
    a ^ p * b ^ (1 - p) ≤ p * a + (1 - p) * b := by
  rcases hp0.eq_or_lt with rfl | hp0'
  · simp
  rcases hp1.eq_or_lt with rfl | hp1'
  · simp
  have h1p : 0 < 1 - p := sub_pos.mpr hp1'
  have hpq : Real.HolderConjugate (1 / p) (1 / (1 - p)) :=
    Real.holderConjugate_iff.mpr ⟨by rw [lt_div_iff₀ hp0']; linarith, by
      field_simp [hp0'.ne', h1p.ne']; ring⟩
  have hy := Real.young_inequality_of_nonneg (Real.rpow_nonneg ha.le p)
    (Real.rpow_nonneg hb.le (1 - p)) hpq
  rw [← Real.rpow_mul ha.le, mul_one_div_cancel hp0'.ne', Real.rpow_one,
    ← Real.rpow_mul hb.le, mul_one_div_cancel h1p.ne', Real.rpow_one] at hy
  refine hy.trans_eq ?_
  field_simp [hp0'.ne', h1p.ne']

private lemma linear_le_rpow_mul_rpow {p a b : ℝ} (hp : p ≤ 0 ∨ 1 ≤ p)
    (ha : 0 < a) (hb : 0 < b) :
    p * a + (1 - p) * b ≤ a ^ p * b ^ (1 - p) := by
  set t : ℝ := a / b
  have ht : 0 < t := div_pos ha hb
  have hmul : a ^ p * b ^ (1 - p) = b * t ^ p := by
    rw [Real.div_rpow ha.le hb.le]
    have hpow : b ^ p * b ^ (1 - p) = b := by
      rw [← Real.rpow_add hb, add_sub_cancel, Real.rpow_one]
    calc
      a ^ p * b ^ (1 - p) = (a ^ p / b ^ p) * (b ^ p * b ^ (1 - p)) := by
        have hbp : b ^ p ≠ 0 := (Real.rpow_pos_of_pos hb p).ne'
        field_simp [hbp]
      _ = b * (a ^ p / b ^ p) := by rw [hpow, mul_comm]
  have hlin : p * a + (1 - p) * b = b * (p * t + (1 - p)) := by
    simp only [t]
    field_simp [hb.ne']
  rw [hmul, hlin]
  refine mul_le_mul_of_nonneg_left ?_ hb.le
  rcases hp with hp0 | hp1
  · have hlog : p * (t - 1) ≤ p * Real.log t :=
      mul_le_mul_of_nonpos_left (Real.log_le_sub_one_of_pos ht) hp0
    have hexp : p * Real.log t + 1 ≤ Real.exp (p * Real.log t) := Real.add_one_le_exp _
    rw [Real.rpow_def_of_pos ht, mul_comm (Real.log t) p]
    linarith
  · have hppos : 0 < p := zero_lt_one.trans_le hp1
    have hq0 : 0 ≤ 1 / p := by positivity
    have hq1 : 1 / p ≤ 1 := div_le_one_of_le₀ hp1 hppos.le
    have hy := rpow_mul_rpow_le_linear hq0 hq1 (Real.rpow_pos_of_pos ht p) zero_lt_one
    rw [← Real.rpow_mul ht.le, mul_one_div_cancel hppos.ne', Real.rpow_one,
      Real.one_rpow, mul_one] at hy
    have hmul_p := mul_le_mul_of_nonneg_left hy hppos.le
    rw [mul_add, ← mul_assoc, mul_one_div_cancel hppos.ne', one_mul] at hmul_p
    linarith [show p * (1 - 1 / p) = p - 1 by field_simp [hppos.ne']]

private lemma re_trace_rpow_mul_rpow_eq_sum {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) (p : ℝ) :
    RCLike.re (A ^ p * B ^ (1 - p)).trace =
      ∑ i, ∑ j, (hA.isHermitian.eigenvalues i) ^ p *
        (hB.isHermitian.eigenvalues j) ^ (1 - p) *
        ‖⟪hA.isHermitian.eigenvectorBasis i, hB.isHermitian.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
  rw [CFC.rpow_eq_cfc_real hA.posSemidef.nonneg, CFC.rpow_eq_cfc_real hB.posSemidef.nonneg,
    hA.isHermitian.re_trace_cfc_mul_cfc hB.isHermitian]

private lemma linear_re_trace_eq_sum {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) (p : ℝ) :
    p * RCLike.re A.trace + (1 - p) * RCLike.re B.trace =
      ∑ i, ∑ j, (p * hA.isHermitian.eigenvalues i +
          (1 - p) * hB.isHermitian.eigenvalues j) *
        ‖⟪hA.isHermitian.eigenvectorBasis i, hB.isHermitian.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
  have hAtr : RCLike.re A.trace = ∑ i, ∑ j, hA.isHermitian.eigenvalues i *
      ‖⟪hA.isHermitian.eigenvectorBasis i, hB.isHermitian.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.ofReal_re, ← Finset.mul_sum, OrthonormalBasis.sum_sq_norm_inner_left,
      hA.isHermitian.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one]
  have hBtr : RCLike.re B.trace = ∑ i, ∑ j, hB.isHermitian.eigenvalues j *
      ‖⟪hA.isHermitian.eigenvectorBasis i, hB.isHermitian.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
    rw [hB.isHermitian.trace_eq_sum_eigenvalues, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.ofReal_re, ← Finset.mul_sum, OrthonormalBasis.sum_sq_norm_inner_right,
      hB.isHermitian.eigenvectorBasis.orthonormal.1 j, one_pow, mul_one]
  rw [hAtr, hBtr, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕜}

/-- **Tracial Young inequality for $0 \le p \le 1$**: for positive definite matrices `A` and `B`,
$\mathrm{Re}\,\mathrm{tr}(A^p B^{1-p}) \le p\,\mathrm{Re}\,\mathrm{tr}(A) +
(1 - p)\,\mathrm{Re}\,\mathrm{tr}(B)$. -/
theorem re_trace_rpow_mul_rpow_le (hA : A.PosDef) (hB : B.PosDef) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    RCLike.re (A ^ p * B ^ (1 - p)).trace ≤
      p * RCLike.re A.trace + (1 - p) * RCLike.re B.trace := by
  rw [re_trace_rpow_mul_rpow_eq_sum hA hB p, linear_re_trace_eq_sum hA hB p]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (rpow_mul_rpow_le_linear hp0 hp1 (hA.eigenvalues_pos i) (hB.eigenvalues_pos j))
    (sq_nonneg _)

/-- **Reverse tracial Young inequality for $p \le 0$ or $p \ge 1$**: for positive definite
matrices `A` and `B`,
$p\,\mathrm{Re}\,\mathrm{tr}(A) + (1 - p)\,\mathrm{Re}\,\mathrm{tr}(B) \le
\mathrm{Re}\,\mathrm{tr}(A^p B^{1-p})$. -/
theorem le_re_trace_rpow_mul_rpow (hA : A.PosDef) (hB : B.PosDef) {p : ℝ}
    (hp : p ≤ 0 ∨ 1 ≤ p) :
    p * RCLike.re A.trace + (1 - p) * RCLike.re B.trace ≤
      RCLike.re (A ^ p * B ^ (1 - p)).trace := by
  rw [re_trace_rpow_mul_rpow_eq_sum hA hB p, linear_re_trace_eq_sum hA hB p]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (linear_le_rpow_mul_rpow hp (hA.eigenvalues_pos i) (hB.eigenvalues_pos j))
    (sq_nonneg _)

/-- **Equality case of the tracial Young inequalities**: for a positive definite matrix `A` and
every real $p$, $\mathrm{Re}\,\mathrm{tr}(A^p A^{1-p}) = \mathrm{Re}\,\mathrm{tr}(A)$. -/
theorem re_trace_rpow_mul_rpow_self (hA : A.PosDef) (p : ℝ) :
    RCLike.re (A ^ p * A ^ (1 - p)).trace = RCLike.re A.trace := by
  rw [← CFC.rpow_add hA.isUnit, add_sub_cancel, CFC.rpow_one A hA.posSemidef.nonneg]

end TracialYoung

end Papers.arxiv_2307_13097
