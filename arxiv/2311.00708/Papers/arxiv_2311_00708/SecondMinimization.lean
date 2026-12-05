module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vina Apriliani, Masato Kimura, Hiroshi
   Ohtsuka, "Two-step minimization approach to Sobolev-type inequality with bounded potential in
   1D", arXiv:2311.00708, https://arxiv.org/abs/2311.00708. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00708.FundamentalSolutions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Second Minimization Step and Characterization of `m(V)` and `M(V)`

Formalizes Section 4 of Vina Apriliani, Masato Kimura, and Hiroshi
Ohtsuka, *Two-step minimization approach to Sobolev-type inequality with bounded potential in 1D*
(`arXiv:2311.00708`, L690–896): regularity and derivative formulas for `F(a)`, two-sided bounds on
`m(V)`, critical-point characterization of `m(V)` and `M(V)`, the constant-potential corollary, and
the non-decreasing potential theorem.

## Main declarations

* **Regularity and derivative formulas for `F(a)` (Theorem `\label{FFF}`,
  `\eqref{F}`–`\eqref{F''}`)**:
  `Papers.arxiv_2311_00708.firstMinValue_eq_sub_oneSidedDeriv`,
  `Papers.arxiv_2311_00708.hasDerivAt_firstMinValue`,
  `Papers.arxiv_2311_00708.deriv_firstMinValue_eq`,
  `Papers.arxiv_2311_00708.memWkpLocReal_top_two_firstMinValue`,
  `Papers.arxiv_2311_00708.ae_deriv_deriv_firstMinValue_eq`,
  `Papers.arxiv_2311_00708.hasDerivAt_deriv_firstMinValue_of_continuous`,
  `Papers.arxiv_2311_00708.contDiff_two_firstMinValue_of_continuous`.
* **Two-sided bounds on `F(a)` and `m(V)` (Theorem `\label{mV-th}`)**:
  `Papers.arxiv_2311_00708.firstMinValue_bounds`,
  `Papers.arxiv_2311_00708.sobolevMinConst_bounds`.
* **Critical set `N(V)` and characterization of `m(V)` and `M(V)` (Theorem `\label{ppp}`,
  `\eqref{lm}`–`\eqref{MVempty}`)**:
  `Papers.arxiv_2311_00708.criticalMinSet`,
  `Papers.arxiv_2311_00708.sobolevMinConst_eq_min_liminf_sInf_criticalMinSet`,
  `Papers.arxiv_2311_00708.sobolevMinimizers_eq`,
  `Papers.arxiv_2311_00708.sobolevMinimizers_eq_empty_iff`.
* **Constant and non-decreasing potentials (Corollary `\label{constantV}`, Theorem
  `\label{nondecreasingV}`)**:
  `Papers.arxiv_2311_00708.sobolevMinConst_const`,
  `Papers.arxiv_2311_00708.sobolevMinimizers_const`,
  `Papers.arxiv_2311_00708.sobolevMinConst_of_monotone`,
  `Papers.arxiv_2311_00708.strictMono_firstMinValue_and_sobolevMinimizers_eq_empty_of_monotone`.

## Source correspondence

* `arXiv:2311.00708`, Section 4, L690–896:
  Theorem `\label{FFF}` (`\eqref{F}`, `\eqref{F'}`, `\eqref{F''}`),
  Theorem `\label{mV-th}`, `\eqref{lm}`, Theorem `\label{ppp}` (`\eqref{mVcond}`, `\eqref{MVcond}`,
  `\eqref{MVempty}`), Corollary `\label{constantV}` (`\eqref{MV}`), and Theorem
  `\label{nondecreasingV}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace intervalIntegral
open TauCeti TauCeti.W1p
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2311_00708

local instance : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### Private continuity and integration helpers -/

section Helpers

private lemma integrable_potential_mul_sq_h1ValueL {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (w : W1p volume (⊤ : Opens ℝ) 2) :
    Integrable (fun x : ℝ ↦ V x * (h1ValueL w : ℝ → ℝ) x ^ 2) volume := by
  have hsq : Integrable (fun x : ℝ ↦ (h1ValueL w : ℝ → ℝ) x ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h1ValueL w)).norm.integrable_sq
  refine hsq.bdd_mul hV.aestronglyMeasurable (c := v₁) ?_
  filter_upwards [hV.ae_le] with x ⟨hx₀, hx₁⟩
  rw [Real.norm_of_nonneg (hV.v₀_pos.le.trans hx₀)]
  exact hx₁

private lemma integrable_potential_mul_firstMinSol {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    Integrable (fun x : ℝ ↦ V x * realLineEval (firstMinSol V a) x) volume := by
  have hs₀ : 0 < Real.sqrt v₀ := Real.sqrt_pos.mpr hV.v₀_pos
  have hexp_int : Integrable (fun x : ℝ ↦ Real.exp (-Real.sqrt v₀ * |x - a|)) volume := by
    let e := realLineExp a (Real.sqrt v₀ / 2) (by linarith)
    have hsq := ((Lp.memLp (h1ValueL e)).ae_eq (h1ValueL_ae_eq_realLineEval e)).integrable_sq
    refine hsq.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [e]
    rw [realLineEval_realLineExp, sq, ← Real.exp_add]
    ring_nf
  have hu_int : Integrable (realLineEval (firstMinSol V a)) volume := by
    refine hexp_int.mono' (continuous_realLineEval (firstMinSol V a)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (firstMinSol_pos hV a x).le]
    exact firstMinSol_le_exp_neg_sqrt_v₀ hV a x
  refine hu_int.bdd_mul hV.aestronglyMeasurable (c := v₁) ?_
  filter_upwards [hV.ae_le] with x ⟨hx₀, hx₁⟩
  rw [Real.norm_of_nonneg (hV.v₀_pos.le.trans hx₀)]
  exact hx₁

private lemma setIntegral_Iic_sub {f : ℝ → ℝ} (hf : Integrable f volume) (x y : ℝ) :
    (∫ t in Iic y, f t) - ∫ t in Iic x, f t = ∫ t in x..y, f t := by
  have hle : ∀ p q : ℝ, p ≤ q → (∫ t in Iic q, f t) - ∫ t in Iic p, f t = ∫ t in p..q, f t :=
    fun p q hpq ↦ by
      rw [← Iic_union_Ioc_eq_Iic hpq, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hf.integrableOn hf.integrableOn, intervalIntegral.integral_of_le hpq]
      ring
  rcases le_total x y with h | h
  · exact hle x y h
  · rw [intervalIntegral.integral_symm]; linarith [hle y x h]

private lemma neg_setIntegral_Ici_sub {f : ℝ → ℝ} (hf : Integrable f volume) (x y : ℝ) :
    (-(∫ t in Ici y, f t)) - (-(∫ t in Ici x, f t)) = ∫ t in x..y, f t := by
  have hle : ∀ p q : ℝ, p ≤ q →
      (-(∫ t in Ici q, f t)) - (-(∫ t in Ici p, f t)) = ∫ t in p..q, f t :=
    fun p q hpq ↦ by
      rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
      have hunion : Ioc p q ∪ Ioi q = Ioi p := Ioc_union_Ioi_eq_Ioi hpq
      have hdisj : Disjoint (Ioc p q) (Ioi q) :=
        Set.disjoint_iff.mpr fun _ ⟨ht1, ht2⟩ ↦ not_lt_of_ge ht1.2 ht2
      rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hf.integrableOn hf.integrableOn,
        intervalIntegral.integral_of_le hpq]
      ring
  rcases le_total x y with h | h
  · exact hle x y h
  · rw [intervalIntegral.integral_symm]; linarith [hle y x h]

private lemma continuous_setIntegral_Iic {f : ℝ → ℝ} (hf : Integrable f volume) :
    Continuous (fun x : ℝ ↦ ∫ t in Iic x, f t) := by
  have heq : (fun x : ℝ ↦ ∫ t in Iic x, f t) =
      fun x : ℝ ↦ (∫ t in Iic (0 : ℝ), f t) + ∫ t in (0 : ℝ)..x, f t := by
    ext x; linarith [setIntegral_Iic_sub hf 0 x]
  rw [heq, continuous_iff_continuousAt]
  intro x
  let m := min (0 : ℝ) x - 1
  let M := max (0 : ℝ) x + 1
  have hint : IntervalIntegrable f volume m M := hf.intervalIntegrable
  have h0 : (0 : ℝ) ∈ uIcc m M :=
    Icc_subset_uIcc ⟨by dsimp [m]; linarith [min_le_left (0 : ℝ) x],
      by dsimp [M]; linarith [le_max_left (0 : ℝ) x]⟩
  have hcontOn : ContinuousOn (fun y ↦ (∫ t in Iic (0 : ℝ), f t) + ∫ t in (0 : ℝ)..y, f t)
      (Icc m M) :=
    continuousOn_const.add ((continuousOn_primitive_interval' hint h0).mono Icc_subset_uIcc)
  exact hcontOn.continuousAt (Icc_mem_nhds (by dsimp [m]; linarith [min_le_right (0 : ℝ) x])
    (by dsimp [M]; linarith [le_max_right (0 : ℝ) x]))

private lemma continuous_neg_setIntegral_Ici {f : ℝ → ℝ} (hf : Integrable f volume) :
    Continuous (fun x : ℝ ↦ -(∫ t in Ici x, f t)) := by
  have heq : (fun x : ℝ ↦ -(∫ t in Ici x, f t)) =
      fun x : ℝ ↦ (-(∫ t in Ici (0 : ℝ), f t)) + ∫ t in (0 : ℝ)..x, f t := by
    ext x; linarith [neg_setIntegral_Ici_sub hf 0 x]
  rw [heq, continuous_iff_continuousAt]
  intro x
  let m := min (0 : ℝ) x - 1
  let M := max (0 : ℝ) x + 1
  have hint : IntervalIntegrable f volume m M := hf.intervalIntegrable
  have h0 : (0 : ℝ) ∈ uIcc m M :=
    Icc_subset_uIcc ⟨by dsimp [m]; linarith [min_le_left (0 : ℝ) x],
      by dsimp [M]; linarith [le_max_left (0 : ℝ) x]⟩
  have hcontOn : ContinuousOn (fun y ↦ (-(∫ t in Ici (0 : ℝ), f t)) + ∫ t in (0 : ℝ)..y, f t)
      (Icc m M) :=
    continuousOn_const.add ((continuousOn_primitive_interval' hint h0).mono Icc_subset_uIcc)
  exact hcontOn.continuousAt (Icc_mem_nhds (by dsimp [m]; linarith [min_le_right (0 : ℝ) x])
    (by dsimp [M]; linarith [le_max_right (0 : ℝ) x]))

private lemma continuous_leftDerivAt {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    Continuous (leftDerivAt V) := by
  rw [continuous_iff_continuousAt]
  intro a
  let b : ℝ := a + 1
  let ub := firstMinSol V b
  let g : ℝ → ℝ := fun x ↦
    (∫ t in Iic x, V t * realLineEval ub t) / realLineEval ub x
  have hg_cont : Continuous g :=
    (continuous_setIntegral_Iic (integrable_potential_mul_firstMinSol hV b)).div
      (continuous_realLineEval ub) (fun x ↦ (firstMinSol_pos hV b x).ne')
  have hev : leftDerivAt V =ᶠ[𝓝 a] g := by
    refine Filter.eventuallyEq_of_mem (Iio_mem_nhds (by dsimp [b]; linarith : a < b)) fun x hx ↦ ?_
    dsimp only [g, ub]
    rw [leftDerivAt_eq_deriv_div_of_lt hV hx, deriv_firstMinSol_eq_integral_Iic hV hx]
  exact hg_cont.continuousAt.congr hev.symm

private lemma continuous_rightDerivAt {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    Continuous (rightDerivAt V) := by
  rw [continuous_iff_continuousAt]
  intro a
  let b : ℝ := a - 1
  let ub := firstMinSol V b
  let g : ℝ → ℝ := fun x ↦
    (-(∫ t in Ici x, V t * realLineEval ub t)) / realLineEval ub x
  have hg_cont : Continuous g :=
    (continuous_neg_setIntegral_Ici (integrable_potential_mul_firstMinSol hV b)).div
      (continuous_realLineEval ub) (fun x ↦ (firstMinSol_pos hV b x).ne')
  have hev : rightDerivAt V =ᶠ[𝓝 a] g := by
    refine Filter.eventuallyEq_of_mem (Ioi_mem_nhds (by dsimp [b]; linarith : b < a)) fun x hx ↦ ?_
    dsimp only [g, ub]
    rw [rightDerivAt_eq_deriv_div_of_gt hV hx, deriv_firstMinSol_eq_neg_integral_Ici hV hx]
  exact hg_cont.continuousAt.congr hev.symm

private lemma intervalIntegrable_potential {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a b : ℝ) :
    IntervalIntegrable V volume a b := by
  have hconst : IntegrableOn (fun _ : ℝ ↦ v₁) (uIoc a b) volume :=
    integrableOn_const (by simp)
  have hon : IntegrableOn V (uIoc a b) volume := by
    refine hconst.mono' hV.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_of_ae hV.ae_le] with x ⟨hx₀, hx₁⟩
    rw [Real.norm_of_nonneg (hV.v₀_pos.le.trans hx₀)]
    exact hx₁
  exact intervalIntegrable_iff.mpr hon

private lemma intervalIntegrable_potential_sub_sq_left {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ V x - (leftDerivAt V x) ^ 2) volume a b :=
  (intervalIntegrable_potential hV a b).sub
    (((continuous_leftDerivAt hV).pow 2).intervalIntegrable a b)

private lemma intervalIntegrable_potential_sub_sq_right {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ V x - (rightDerivAt V x) ^ 2) volume a b :=
  (intervalIntegrable_potential hV a b).sub
    (((continuous_rightDerivAt hV).pow 2).intervalIntegrable a b)

end Helpers

/-! ### Regularity and derivative formulas for `F(a)` (Theorem `\label{FFF}`) -/

section FirstMinValueRegularity

/-- **Energy formula `\eqref{F}` (Theorem `\label{FFF}`)**: `F(a) = u_a'(a_-) - u_a'(a_+)` for
all `a ∈ ℝ`. -/
theorem firstMinValue_eq_sub_oneSidedDeriv {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    firstMinValue V a = leftDerivAt V a - rightDerivAt V a :=
  firstMinValue_eq_leftDerivAt_sub_rightDerivAt hV a

/-- **First derivative formula `\eqref{F'}` (Theorem `\label{FFF}`)**: `F` is differentiable
everywhere on `ℝ` with `F'(a) = (u_a'(a_+))^2 - (u_a'(a_-))^2` for all `a ∈ ℝ`, even when `V` is
only in `L^∞(ℝ)`. -/
theorem hasDerivAt_firstMinValue {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    HasDerivAt (firstMinValue V) ((rightDerivAt V a) ^ 2 - (leftDerivAt V a) ^ 2) a := by
  let g : ℝ → ℝ := fun x ↦ (rightDerivAt V x) ^ 2 - (leftDerivAt V x) ^ 2
  have hg_cont : Continuous g :=
    ((continuous_rightDerivAt hV).pow 2).sub ((continuous_leftDerivAt hV).pow 2)
  have hftc : firstMinValue V = fun y ↦ firstMinValue V a + ∫ x in a..y, g x := by
    ext y
    have hL := (memWkpLocReal_top_one_leftDerivAt hV).integral_eq_sub_of_continuous
      (continuous_leftDerivAt hV) (hasWeakLineDerivOn_leftDerivAt hV) a y
    have hR := (memWkpLocReal_top_one_rightDerivAt hV).integral_eq_sub_of_continuous
      (continuous_rightDerivAt hV) (hasWeakLineDerivOn_rightDerivAt hV) a y
    have hsub :
        (∫ x in a..y, (V x - (leftDerivAt V x) ^ 2)) -
          (∫ x in a..y, (V x - (rightDerivAt V x) ^ 2)) =
        ∫ x in a..y, g x := by
      rw [← intervalIntegral.integral_sub
        (intervalIntegrable_potential_sub_sq_left hV a y)
        (intervalIntegrable_potential_sub_sq_right hV a y)]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only [g]
      ring
    rw [firstMinValue_eq_sub_oneSidedDeriv hV y, firstMinValue_eq_sub_oneSidedDeriv hV a]
    linarith
  have hprim : HasDerivAt (fun y ↦ firstMinValue V a + ∫ x in a..y, g x) (g a) a :=
    (hg_cont.integral_hasStrictDerivAt a a).hasDerivAt.const_add (firstMinValue V a)
  rwa [← hftc] at hprim

/-- Pointwise derivative `deriv (firstMinValue V) a = (u_a'(a_+))^2 - (u_a'(a_-))^2`
(`\eqref{F'}`). -/
theorem deriv_firstMinValue_eq {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    deriv (firstMinValue V) a = (rightDerivAt V a) ^ 2 - (leftDerivAt V a) ^ 2 :=
  (hasDerivAt_firstMinValue hV a).deriv

/-- **Local `W^{2,\infty}_{loc}(ℝ)` regularity of `F` (Theorem `\label{FFF}`)**:
`F ∈ W^{2,\infty}_{loc}(ℝ)`. -/
theorem memWkpLocReal_top_two_firstMinValue {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    MemWkpLocReal ⊤ univ 2 (firstMinValue V) := by
  let F' : ℝ → ℝ := fun a ↦ (rightDerivAt V a) ^ 2 - (leftDerivAt V a) ^ 2
  have hF_cont : Continuous (firstMinValue V) :=
    continuous_iff_continuousAt.mpr fun a ↦ (hasDerivAt_firstMinValue hV a).continuousAt
  have hF'_cont : Continuous F' :=
    ((continuous_rightDerivAt hV).pow 2).sub ((continuous_leftDerivAt hV).pow 2)
  have hF'_wkp : MemWkpLocReal ⊤ univ 1 F' := by
    have hR2 : MemWkpLocReal ⊤ univ 1 (fun a ↦ rightDerivAt V a * rightDerivAt V a) :=
      MemWkpLocReal.mul_top_one (memWkpLocReal_top_one_rightDerivAt hV)
        (continuous_rightDerivAt hV) (memWkpLocReal_top_one_rightDerivAt hV)
        (continuous_rightDerivAt hV)
    have hL2 : MemWkpLocReal ⊤ univ 1 (fun a ↦ leftDerivAt V a * leftDerivAt V a) :=
      MemWkpLocReal.mul_top_one (memWkpLocReal_top_one_leftDerivAt hV)
        (continuous_leftDerivAt hV) (memWkpLocReal_top_one_leftDerivAt hV)
        (continuous_leftDerivAt hV)
    have hsub : MemWkpLocReal ⊤ univ 1
        (fun a ↦ rightDerivAt V a * rightDerivAt V a - leftDerivAt V a * leftDerivAt V a) :=
      hR2.sub hL2
    simpa only [F', sq] using hsub
  have hAC : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval (firstMinValue V) a b := by
    intro a b hab
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF'_cont.continuousOn
    have hM0 : 0 ≤ M := by
      have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
      exact (norm_nonneg (F' a)).trans (hM a ha)
    have hlip : LipschitzOnWith ⟨M, hM0⟩ (firstMinValue V) (Icc a b) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      rw [Real.dist_eq, Real.dist_eq]
      have hmvt : |firstMinValue V x - firstMinValue V y| ≤ (⟨M, hM0⟩ : ℝ≥0) * |x - y| := by
        simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := firstMinValue V) (f' := F') (s := Icc a b) (C := M)
          (fun z _ ↦ (hasDerivAt_firstMinValue hV z).hasDerivWithinAt)
          (fun z hz ↦ hM z hz) (convex_Icc a b) hy hx
      exact hmvt
    exact (hlip.mono (by rw [uIcc_of_le hab])).absolutelyContinuousOnInterval
  rw [show (2 : ℕ) = 1 + 1 from rfl, ← Opens.coe_top,
    memWkpLocReal_succ_iff_of_isOpen (Ω := ⊤) (k := 1)]
  refine ⟨hF_cont.continuousOn.memLpLocReal, F', ?_, hF'_wkp⟩
  exact hasWeakLineDerivOn_top_of_absolutelyContinuousOnInterval hAC hF'_cont.locallyIntegrable
    (Eventually.of_forall fun a ↦ hasDerivAt_firstMinValue hV a)

/-- **Second derivative formula `\eqref{F''}` a.e. on `ℝ` (Theorem `\label{FFF}`)**:
`F''(a) = 2 F(a) (|u_a'(a_+)|^2 + u_a'(a_+) u_a'(a_-) + |u_a'(a_-)|^2 - V(a))` for a.e. `a ∈ ℝ`. -/
theorem ae_deriv_deriv_firstMinValue_eq {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    ∀ᵐ a ∂volume,
      HasDerivAt (deriv (firstMinValue V))
        (2 * firstMinValue V a *
          ((rightDerivAt V a) ^ 2 + rightDerivAt V a * leftDerivAt V a +
            (leftDerivAt V a) ^ 2 - V a)) a ∧
      deriv (deriv (firstMinValue V)) a =
        2 * firstMinValue V a *
          ((rightDerivAt V a) ^ 2 + rightDerivAt V a * leftDerivAt V a +
            (leftDerivAt V a) ^ 2 - V a) := by
  have hF'_eq : deriv (firstMinValue V) =
      fun a ↦ (rightDerivAt V a) ^ 2 - (leftDerivAt V a) ^ 2 :=
    funext fun a ↦ deriv_firstMinValue_eq hV a
  filter_upwards [
    (memWkpLocReal_top_one_leftDerivAt hV).ae_hasDerivAt_of_continuous
      (continuous_leftDerivAt hV) (hasWeakLineDerivOn_leftDerivAt hV),
    (memWkpLocReal_top_one_rightDerivAt hV).ae_hasDerivAt_of_continuous
      (continuous_rightDerivAt hV) (hasWeakLineDerivOn_rightDerivAt hV)] with a hL hR
  have hd : HasDerivAt (fun x ↦ (rightDerivAt V x) ^ 2 - (leftDerivAt V x) ^ 2)
      (2 * rightDerivAt V a * (V a - (rightDerivAt V a) ^ 2) -
        2 * leftDerivAt V a * (V a - (leftDerivAt V a) ^ 2)) a := by
    convert (hR.pow 2).sub (hL.pow 2) using 1
    ring
  have hd' : HasDerivAt (deriv (firstMinValue V))
      (2 * firstMinValue V a *
        ((rightDerivAt V a) ^ 2 + rightDerivAt V a * leftDerivAt V a +
          (leftDerivAt V a) ^ 2 - V a)) a := by
    rw [hF'_eq]
    refine hd.congr_deriv ?_
    rw [firstMinValue_eq_sub_oneSidedDeriv hV a]
    ring
  exact ⟨hd', hd'.deriv⟩

/-- Pointwise second derivative of `F` everywhere on `ℝ` when `V` is continuous (Theorem
`\label{FFF}`). -/
theorem hasDerivAt_deriv_firstMinValue_of_continuous {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (hV_cont : Continuous V) (a : ℝ) :
    HasDerivAt (deriv (firstMinValue V))
      (2 * firstMinValue V a *
        ((rightDerivAt V a) ^ 2 + rightDerivAt V a * leftDerivAt V a +
          (leftDerivAt V a) ^ 2 - V a)) a := by
  have hL_all : HasDerivAt (leftDerivAt V) (V a - (leftDerivAt V a) ^ 2) a := by
    let gL : ℝ → ℝ := fun x ↦ V x - (leftDerivAt V x) ^ 2
    have hgL_cont : Continuous gL := hV_cont.sub ((continuous_leftDerivAt hV).pow 2)
    have hftc : leftDerivAt V = fun y ↦ leftDerivAt V a + ∫ x in a..y, gL x := by
      ext y
      have h := (memWkpLocReal_top_one_leftDerivAt hV).integral_eq_sub_of_continuous
        (continuous_leftDerivAt hV) (hasWeakLineDerivOn_leftDerivAt hV) a y
      linarith
    have hprim : HasDerivAt (fun y ↦ leftDerivAt V a + ∫ x in a..y, gL x) (gL a) a :=
      (hgL_cont.integral_hasStrictDerivAt a a).hasDerivAt.const_add (leftDerivAt V a)
    rwa [← hftc] at hprim
  have hR_all : HasDerivAt (rightDerivAt V) (V a - (rightDerivAt V a) ^ 2) a := by
    let gR : ℝ → ℝ := fun x ↦ V x - (rightDerivAt V x) ^ 2
    have hgR_cont : Continuous gR := hV_cont.sub ((continuous_rightDerivAt hV).pow 2)
    have hftc : rightDerivAt V = fun y ↦ rightDerivAt V a + ∫ x in a..y, gR x := by
      ext y
      have h := (memWkpLocReal_top_one_rightDerivAt hV).integral_eq_sub_of_continuous
        (continuous_rightDerivAt hV) (hasWeakLineDerivOn_rightDerivAt hV) a y
      linarith
    have hprim : HasDerivAt (fun y ↦ rightDerivAt V a + ∫ x in a..y, gR x) (gR a) a :=
      (hgR_cont.integral_hasStrictDerivAt a a).hasDerivAt.const_add (rightDerivAt V a)
    rwa [← hftc] at hprim
  have hF'_eq : deriv (firstMinValue V) =
      fun x ↦ (rightDerivAt V x) ^ 2 - (leftDerivAt V x) ^ 2 :=
    funext fun x ↦ deriv_firstMinValue_eq hV x
  have hd : HasDerivAt (fun x ↦ (rightDerivAt V x) ^ 2 - (leftDerivAt V x) ^ 2)
      (2 * rightDerivAt V a * (V a - (rightDerivAt V a) ^ 2) -
        2 * leftDerivAt V a * (V a - (leftDerivAt V a) ^ 2)) a := by
    convert (hR_all.pow 2).sub (hL_all.pow 2) using 1
    ring
  rw [hF'_eq]
  refine hd.congr_deriv ?_
  rw [firstMinValue_eq_sub_oneSidedDeriv hV a]
  ring

/-- **Classical `C^2(ℝ)` regularity of `F` for continuous potentials (Theorem `\label{FFF}`)**:
if `V` is continuous on `ℝ`, then `F ∈ C^2(ℝ)`. -/
theorem contDiff_two_firstMinValue_of_continuous {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (hV_cont : Continuous V) :
    ContDiff ℝ 2 (firstMinValue V) := by
  let F'' : ℝ → ℝ := fun a ↦
    2 * firstMinValue V a *
      ((rightDerivAt V a) ^ 2 + rightDerivAt V a * leftDerivAt V a +
        (leftDerivAt V a) ^ 2 - V a)
  have hF_cont : Continuous (firstMinValue V) :=
    continuous_iff_continuousAt.mpr fun a ↦ (hasDerivAt_firstMinValue hV a).continuousAt
  have hF''_cont : Continuous F'' := by
    dsimp only [F'']
    have hL := continuous_leftDerivAt hV
    have hR := continuous_rightDerivAt hV
    fun_prop
  have hF'_cd1 : ContDiff ℝ 1 (deriv (firstMinValue V)) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun a ↦
      (hasDerivAt_deriv_firstMinValue_of_continuous hV hV_cont a).differentiableAt, ?_⟩
    have heq : deriv (deriv (firstMinValue V)) = F'' :=
      funext fun a ↦ (hasDerivAt_deriv_firstMinValue_of_continuous hV hV_cont a).deriv
    rwa [heq]
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  exact ⟨fun a ↦ (hasDerivAt_firstMinValue hV a).differentiableAt, fun h ↦ by simp at h, hF'_cd1⟩

end FirstMinValueRegularity

/-! ### Two-sided bounds on `F(a)` and `m(V)` (Theorem `\label{mV-th}`) -/

section MinValueBounds

/-- Pointwise two-sided bounds `2 (v₀ / √v₁) ≤ F(a) ≤ 2 (v₁ / √v₀)` for all `a ∈ ℝ`. -/
theorem firstMinValue_bounds {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (a : ℝ) :
    2 * (v₀ / Real.sqrt v₁) ≤ firstMinValue V a ∧
      firstMinValue V a ≤ 2 * (v₁ / Real.sqrt v₀) := by
  rw [firstMinValue_eq_sub_oneSidedDeriv hV a]
  have hL := leftDerivAt_bounds hV a
  have hR := neg_rightDerivAt_bounds hV a
  exact ⟨by linarith [hL.1, hR.1], by linarith [hL.2, hR.2]⟩

/-- **Theorem `\label{mV-th}`**: under `\eqref{bddV}`,
`2 (v₀ / √v₁) ≤ m(V) ≤ 2 (v₁ / √v₀)`. -/
theorem sobolevMinConst_bounds {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    2 * (v₀ / Real.sqrt v₁) ≤ sobolevMinConst V ∧
      sobolevMinConst V ≤ 2 * (v₁ / Real.sqrt v₀) := by
  rw [sobolevMinConst_eq_sInf_range_firstMinValue hV]
  have hne : (range (firstMinValue V)).Nonempty := range_nonempty _
  have hbdd : BddBelow (range (firstMinValue V)) :=
    ⟨2 * (v₀ / Real.sqrt v₁), by rintro _ ⟨a, rfl⟩; exact (firstMinValue_bounds hV a).1⟩
  refine ⟨le_csInf hne ?_, (csInf_le hbdd (mem_range_self (0 : ℝ))).trans
    (firstMinValue_bounds hV 0).2⟩
  rintro _ ⟨a, rfl⟩
  exact (firstMinValue_bounds hV a).1

end MinValueBounds

/-! ### Critical set `N(V)` and Theorem `\label{ppp}` -/

section CriticalCharacterization

/-- Second-order critical set `N(V) := {a ∈ ℝ | F'(a) = 0 ∧ F''(a) ≥ 0}` (`\eqref{lm}`, L772). -/
def criticalMinSet (V : ℝ → ℝ) : Set ℝ :=
  {a : ℝ | deriv (firstMinValue V) a = 0 ∧ 0 ≤ deriv (deriv (firstMinValue V)) a}

/-- Definitional formula for `criticalMinSet`. -/
theorem criticalMinSet_def (V : ℝ → ℝ) :
    criticalMinSet V =
      {a : ℝ | deriv (firstMinValue V) a = 0 ∧ 0 ≤ deriv (deriv (firstMinValue V)) a} := by
  unfold criticalMinSet; rfl

/-- Characterization of membership in `criticalMinSet`. -/
@[simp]
theorem mem_criticalMinSet_iff {V : ℝ → ℝ} {a : ℝ} :
    a ∈ criticalMinSet V ↔
      deriv (firstMinValue V) a = 0 ∧ 0 ≤ deriv (deriv (firstMinValue V)) a := Iff.rfl

private lemma mem_criticalMinSet_of_isMinOn {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (hV_cont : Continuous V) {a₀ : ℝ}
    (hmin : IsMinOn (firstMinValue V) univ a₀) :
    a₀ ∈ criticalMinSet V := by
  have hd1 : deriv (firstMinValue V) a₀ = 0 :=
    (hmin.isLocalMin Filter.univ_mem).deriv_eq_zero
  refine ⟨hd1, ?_⟩
  by_contra hneg
  push Not at hneg
  have hcd2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (firstMinValue V) := by
    norm_num
    exact contDiff_two_firstMinValue_of_continuous hV hV_cont
  have hcd1 : ContDiff ℝ 1 (deriv (firstMinValue V)) :=
    (contDiff_succ_iff_deriv.mp hcd2).2.2
  have hd2_cont : Continuous (deriv (deriv (firstMinValue V))) :=
    hcd1.continuous_deriv le_rfl
  have hev : ∀ᶠ x in 𝓝 a₀, deriv (deriv (firstMinValue V)) x < 0 :=
    hd2_cont.continuousAt.eventually (gt_mem_nhds hneg)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  let b : ℝ := a₀ + δ / 2
  have hab : a₀ < b := by dsimp [b]; linarith
  have hd1_b : deriv (firstMinValue V) b < 0 := by
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (deriv (firstMinValue V))
      (deriv (deriv (firstMinValue V))) hab
      hcd1.continuous.continuousOn
      (fun x _ ↦ (hasDerivAt_deriv_firstMinValue_of_continuous hV hV_cont x).congr_deriv
        (hasDerivAt_deriv_firstMinValue_of_continuous hV hV_cont x).deriv.symm)
    have hc_dist : dist c a₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith [hc_mem.1])]
      dsimp [b] at hc_mem
      linarith [hc_mem.2]
    have hc_neg : deriv (deriv (firstMinValue V)) c < 0 := hδ hc_dist
    rw [hd1, sub_zero, eq_div_iff (sub_ne_zero.mpr hab.ne')] at hc_eq
    linarith [mul_neg_of_neg_of_pos hc_neg (sub_pos.mpr hab)]
  obtain ⟨d, hd_mem, hd_eq⟩ := exists_hasDerivAt_eq_slope (firstMinValue V)
    (deriv (firstMinValue V)) hab
    (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_firstMinValue hV x).continuousAt).continuousOn
    (fun x _ ↦ (hasDerivAt_firstMinValue hV x).congr_deriv (deriv_firstMinValue_eq hV x).symm)
  have hd_neg : deriv (firstMinValue V) d < 0 := by
    obtain ⟨c', hc'_mem, hc'_eq⟩ := exists_hasDerivAt_eq_slope (deriv (firstMinValue V))
      (deriv (deriv (firstMinValue V))) hd_mem.1
      hcd1.continuous.continuousOn
      (fun x _ ↦ (hasDerivAt_deriv_firstMinValue_of_continuous hV hV_cont x).congr_deriv
        (hasDerivAt_deriv_firstMinValue_of_continuous hV hV_cont x).deriv.symm)
    have hc'_dist : dist c' a₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith [hc'_mem.1])]
      dsimp [b] at hd_mem
      linarith [hc'_mem.2, hd_mem.2]
    have hc'_neg : deriv (deriv (firstMinValue V)) c' < 0 := hδ hc'_dist
    rw [hd1, sub_zero, eq_div_iff (sub_ne_zero.mpr hd_mem.1.ne')] at hc'_eq
    linarith [mul_neg_of_neg_of_pos hc'_neg (sub_pos.mpr hd_mem.1)]
  rw [eq_div_iff (sub_ne_zero.mpr hab.ne')] at hd_eq
  have hFb : firstMinValue V b < firstMinValue V a₀ := by
    linarith [mul_neg_of_neg_of_pos hd_neg (sub_pos.mpr hab)]
  exact not_lt_of_ge (hmin (mem_univ b)) hFb

private lemma neBot_comap_abs_atTop : NeBot (comap abs (atTop : Filter ℝ)) :=
  Filter.comap_neBot fun {s} hs ↦ by
    obtain ⟨M, hM⟩ := eventually_atTop.mp hs
    exact ⟨max M 0, hM _ ((le_max_left M 0).trans (le_abs_self _))⟩

private lemma sobolevMinConst_le_liminf_at_infinity {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    (sobolevMinConst V : EReal) ≤
      liminf (fun a : ℝ ↦ (firstMinValue V a : EReal)) (comap abs atTop) := by
  have : NeBot (comap abs (atTop : Filter ℝ)) := neBot_comap_abs_atTop
  refine le_liminf_of_le ?_ (Eventually.of_forall fun a ↦ ?_)
  · exact Filter.IsCoboundedUnder.of_frequently_le
      (u := fun a : ℝ ↦ (firstMinValue V a : EReal))
      (a := ((2 * (v₁ / Real.sqrt v₀) : ℝ) : EReal))
      (Frequently.of_forall fun a ↦ EReal.coe_le_coe_iff.mpr (firstMinValue_bounds hV a).2)
  · exact EReal.coe_le_coe_iff.mpr (sobolevMinConst_le_firstMinValue hV a)

private lemma exists_criticalMinSet_eq_sobolevMinConst_of_lt_liminf {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (hV_cont : Continuous V)
    (hlt : (sobolevMinConst V : EReal) <
      liminf (fun a : ℝ ↦ (firstMinValue V a : EReal)) (comap abs atTop)) :
    ∃ a₀ ∈ criticalMinSet V, firstMinValue V a₀ = sobolevMinConst V := by
  obtain ⟨y, hy_gt, hy_lt⟩ := EReal.exists_between_coe_real hlt
  have hy_gt' : sobolevMinConst V < y := EReal.coe_lt_coe_iff.mp hy_gt
  have hev_inf : ∀ᶠ a : ℝ in comap abs atTop, (y : EReal) < (firstMinValue V a : EReal) :=
    eventually_lt_of_lt_liminf hy_lt
  rw [eventually_comap] at hev_inf
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hev_inf
  let R : ℝ := max (|R₀| + 1) 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hF_cont : Continuous (firstMinValue V) :=
    continuous_iff_continuousAt.mpr fun a ↦ (hasDerivAt_firstMinValue hV a).continuousAt
  obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by linarith : -R ≤ R)) hF_cont.continuousOn
  have ha₀_global : IsMinOn (firstMinValue V) univ a₀ := by
    intro x _
    rcases le_or_gt |x| R with hxR | hxR
    · exact ha₀_min (abs_le.mp hxR)
    · have hx_gt : R₀ ≤ |x| := by
        dsimp [R] at hxR
        linarith [le_abs_self R₀, le_max_left (|R₀| + 1) 1]
      have hFx : y < firstMinValue V x :=
        EReal.coe_lt_coe_iff.mp (hR₀ |x| hx_gt x rfl)
      have hex_z : ∃ z : ℝ, firstMinValue V z < y := by
        by_contra hno
        push Not at hno
        rw [sobolevMinConst_eq_sInf_range_firstMinValue hV] at hy_gt'
        have hle_y : y ≤ sInf (range (firstMinValue V)) :=
          le_csInf (range_nonempty _) (by rintro _ ⟨z, rfl⟩; exact hno z)
        linarith
      obtain ⟨z, hz⟩ := hex_z
      have hz_abs : |z| ≤ R := by
        by_contra hzR
        push Not at hzR
        have hz_gt : R₀ ≤ |z| := by
          dsimp [R] at hzR
          linarith [le_abs_self R₀, le_max_left (|R₀| + 1) 1]
        have hFz : y < firstMinValue V z :=
          EReal.coe_lt_coe_iff.mp (hR₀ |z| hz_gt z rfl)
        linarith
      exact ((ha₀_min (abs_le.mp hz_abs)).trans hz.le).trans hFx.le
  refine ⟨a₀, mem_criticalMinSet_of_isMinOn hV hV_cont ha₀_global, ?_⟩
  refine le_antisymm ?_ (sobolevMinConst_le_firstMinValue hV a₀)
  rw [sobolevMinConst_eq_sInf_range_firstMinValue hV]
  exact le_csInf (range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact ha₀_global (mem_univ x))

/-- **Infimum formula `\eqref{mVcond}` (Theorem `\label{ppp}`)**: for continuous bounded
positive potentials, `m(V) = min (liminf_{|a| → ∞} F(a), inf_{a ∈ N(V)} F(a))` in `EReal`
(where `inf_{a ∈ ∅} F(a) = ⊤`). -/
theorem sobolevMinConst_eq_min_liminf_sInf_criticalMinSet {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (hV_cont : Continuous V) :
    (sobolevMinConst V : EReal) =
      min (liminf (fun a : ℝ ↦ (firstMinValue V a : EReal)) (comap abs atTop))
        (sInf ((fun a : ℝ ↦ (firstMinValue V a : EReal)) '' criticalMinSet V)) := by
  let L : EReal := liminf (fun a : ℝ ↦ (firstMinValue V a : EReal)) (comap abs atTop)
  let S : EReal := sInf ((fun a : ℝ ↦ (firstMinValue V a : EReal)) '' criticalMinSet V)
  have hle_L : (sobolevMinConst V : EReal) ≤ L := sobolevMinConst_le_liminf_at_infinity hV
  have hle_S : (sobolevMinConst V : EReal) ≤ S := by
    refine le_sInf ?_
    rintro _ ⟨a, _, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (sobolevMinConst_le_firstMinValue hV a)
  refine le_antisymm (le_min hle_L hle_S) ?_
  rcases hle_L.eq_or_lt with heq | hlt
  · exact (min_le_left L S).trans heq.symm.le
  · obtain ⟨a₀, ha₀_crit, ha₀_eq⟩ :=
      exists_criticalMinSet_eq_sobolevMinConst_of_lt_liminf hV hV_cont hlt
    have hS_le : S ≤ (sobolevMinConst V : EReal) := by
      rw [← ha₀_eq]
      exact sInf_le ⟨a₀, ha₀_crit, rfl⟩
    exact (min_le_right L S).trans hS_le

/-- **Characterization of the minimizer set `M(V)` (`\eqref{MVcond}`, Theorem `\label{ppp}`)**:
`M(V) = {c u_a | c ≠ 0 ∧ F(a) = m(V)}`. -/
theorem sobolevMinimizers_eq {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) :
    sobolevMinimizers V =
      {u : W1p volume (⊤ : Opens ℝ) 2 |
        ∃ c a : ℝ, c ≠ 0 ∧ firstMinValue V a = sobolevMinConst V ∧ u = c • firstMinSol V a} := by
  have hsup_firstMinSol : ∀ a : ℝ, realLineSupNorm (firstMinSol V a) = 1 := by
    intro a
    refine le_antisymm ?_ ?_
    · rw [realLineSupNorm_def]
      refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      dsimp only
      rw [abs_of_pos (firstMinSol_pos hV a x)]
      exact (firstMinSol_le_exp_neg_sqrt_v₀ hV a x).trans (by
        rw [Real.exp_le_one_iff]; nlinarith [Real.sqrt_nonneg v₀, abs_nonneg (x - a)])
    · have hle := abs_realLineEval_le_realLineSupNorm (firstMinSol V a) a
      rwa [realLineEval_firstMinSol_self hV a, abs_one] at hle
  ext u
  rw [mem_sobolevMinimizers_iff]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hu_ne, hrq⟩
    have hsup_pos : 0 < realLineSupNorm u :=
      (realLineSupNorm_pos_iff u).mpr hu_ne
    obtain ⟨a, ha_att⟩ := exists_abs_realLineEval_eq_realLineSupNorm hu_ne
    let c : ℝ := realLineEval u a
    have hc_abs : |c| = realLineSupNorm u := ha_att
    have hc_ne : c ≠ 0 := abs_pos.mp (hc_abs.symm ▸ hsup_pos)
    let u' : W1p volume (⊤ : Opens ℝ) 2 := c⁻¹ • u
    have hsup_u' : realLineSupNorm u' = 1 := by
      dsimp only [u']
      rw [realLineSupNorm_smul, abs_inv, hc_abs, inv_mul_cancel₀ hsup_pos.ne']
    have hu'_adm : u' ∈ admissibleAt a :=
      (mem_admissibleAt_iff a u').mpr
        ⟨by dsimp only [u', c]; rw [realLineEval_smul, inv_mul_cancel₀ hc_ne], hsup_u'⟩
    have hF_le : firstMinValue V a ≤ potentialEnergy V u' :=
      firstMinValue_le_potentialEnergy hV hu'_adm
    have henergy_u' : potentialEnergy V u' = sobolevMinConst V := by
      have hrq_u' : rayleighQuotient V u' = rayleighQuotient V u :=
        rayleighQuotient_smul V (inv_ne_zero hc_ne) u
      rw [rayleighQuotient_def, hsup_u', one_pow, div_one] at hrq_u'
      exact hrq_u'.trans hrq
    have hF_eq : firstMinValue V a = sobolevMinConst V :=
      le_antisymm (hF_le.trans henergy_u'.le) (sobolevMinConst_le_firstMinValue hV a)
    have hu'_eq : u' = firstMinSol V a :=
      (unique_firstMinSol hV a u').mp ⟨hu'_adm, henergy_u'.trans hF_eq.symm⟩
    refine ⟨c, a, hc_ne, hF_eq, ?_⟩
    calc u = (c * c⁻¹) • u := by rw [mul_inv_cancel₀ hc_ne, one_smul]
      _ = c • u' := by rw [mul_smul]
      _ = c • firstMinSol V a := by rw [hu'_eq]
  · rintro ⟨c, a, hc_ne, hF_eq, rfl⟩
    have hua_ne : firstMinSol V a ≠ 0 := by
      intro hzero
      have h1 := realLineEval_firstMinSol_self hV a
      rw [hzero, realLineEval_zero] at h1
      norm_num at h1
    refine ⟨smul_ne_zero hc_ne hua_ne, ?_⟩
    rw [rayleighQuotient_smul V hc_ne (firstMinSol V a), rayleighQuotient_def,
      hsup_firstMinSol a, one_pow, div_one, potentialEnergy_firstMinSol hV a, hF_eq]

/-- **Empty minimizer criterion (`\eqref{MVempty}`, Theorem `\label{ppp}`)**:
`M(V) = ∅ ↔ ∀ b ∈ N(V), liminf_{|a| → ∞} F(a) < F(b)`. -/
theorem sobolevMinimizers_eq_empty_iff {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (hV_cont : Continuous V) :
    sobolevMinimizers V = ∅ ↔
      ∀ b ∈ criticalMinSet V,
        liminf (fun a : ℝ ↦ (firstMinValue V a : EReal)) (comap abs atTop) <
          (firstMinValue V b : EReal) := by
  let L : EReal := liminf (fun a : ℝ ↦ (firstMinValue V a : EReal)) (comap abs atTop)
  constructor
  · intro hempty b hb
    have hno : ∀ a : ℝ, firstMinValue V a ≠ sobolevMinConst V := by
      intro a ha
      have hmem : (1 : ℝ) • firstMinSol V a ∈ sobolevMinimizers V := by
        rw [sobolevMinimizers_eq hV]
        exact ⟨1, a, one_ne_zero, ha, rfl⟩
      rw [hempty] at hmem
      exact notMem_empty _ hmem
    have hm_lt : sobolevMinConst V < firstMinValue V b :=
      lt_of_le_of_ne (sobolevMinConst_le_firstMinValue hV b) (hno b).symm
    have hL_le_m : L ≤ (sobolevMinConst V : EReal) := by
      by_contra hnot
      push Not at hnot
      obtain ⟨a₀, _, ha₀_eq⟩ :=
        exists_criticalMinSet_eq_sobolevMinConst_of_lt_liminf hV hV_cont hnot
      exact hno a₀ ha₀_eq
    exact hL_le_m.trans_lt (EReal.coe_lt_coe_iff.mpr hm_lt)
  · intro hlt
    rw [eq_empty_iff_forall_notMem]
    intro u hu
    rw [sobolevMinimizers_eq hV] at hu
    obtain ⟨c, a, _, ha_eq, _⟩ := hu
    have ha_min : IsMinOn (firstMinValue V) univ a := by
      intro x _
      rw [ha_eq]
      exact sobolevMinConst_le_firstMinValue hV x
    have ha_crit : a ∈ criticalMinSet V :=
      mem_criticalMinSet_of_isMinOn hV hV_cont ha_min
    have hLa : L < (firstMinValue V a : EReal) := hlt a ha_crit
    rw [ha_eq] at hLa
    exact not_lt_of_ge (sobolevMinConst_le_liminf_at_infinity hV) hLa

end CriticalCharacterization

/-! ### Constant and monotone potentials -/

section ConstantAndMonotonePotentials

/-- **Constant potential corollary (`\label{constantV}`, `\eqref{MV}`)**: for `V(x) ≡ c > 0`,
`m(V) = 2 √c` and `M(V) = {c' u_a | c' ≠ 0, a ∈ ℝ}` with `u_a(x) = e^{-√c |x - a|}`. -/
theorem sobolevMinConst_const {c : ℝ} (hc : 0 < c) :
    sobolevMinConst (fun _ : ℝ ↦ c) = 2 * Real.sqrt c := by
  have hV : IsBoundedPotential (fun _ : ℝ ↦ c) c c := IsBoundedPotential.const hc
  have hb := sobolevMinConst_bounds hV
  have hdiv : c / Real.sqrt c = Real.sqrt c := by
    rw [div_eq_iff (Real.sqrt_ne_zero'.mpr hc), Real.mul_self_sqrt hc.le]
  rw [hdiv] at hb
  linarith

/-- Minimizer set `M(V)` for a constant positive potential `V(x) ≡ c > 0` (`\eqref{MV}`, Corollary
`\label{constantV}`). -/
theorem sobolevMinimizers_const {c : ℝ} (hc : 0 < c) :
    sobolevMinimizers (fun _ : ℝ ↦ c) =
      {u : W1p volume (⊤ : Opens ℝ) 2 |
        ∃ c' a : ℝ, c' ≠ 0 ∧ u = c' • firstMinSol (fun _ : ℝ ↦ c) a} := by
  have hV : IsBoundedPotential (fun _ : ℝ ↦ c) c c := IsBoundedPotential.const hc
  rw [sobolevMinimizers_eq hV]
  ext u
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨c', a, hc', _, hu⟩ ↦ ⟨c', a, hc', hu⟩, fun ⟨c', a, hc', hu⟩ ↦ ⟨c', a, hc', ?_, hu⟩⟩
  have hb := firstMinValue_bounds hV a
  have hdiv : c / Real.sqrt c = Real.sqrt c := by
    rw [div_eq_iff (Real.sqrt_ne_zero'.mpr hc), Real.mul_self_sqrt hc.le]
  rw [hdiv] at hb
  rw [sobolevMinConst_const hc]
  linarith

private lemma v₀_le_of_monotone_tendsto {V : ℝ → ℝ} {v₀ : ℝ}
    (hmono : Monotone V) (hbot : Tendsto V atBot (𝓝 v₀)) (x : ℝ) :
    v₀ ≤ V x :=
  le_of_tendsto hbot ((eventually_le_atBot x).mono fun _ ht ↦ hmono ht)

private lemma le_v₁_of_monotone_tendsto {V : ℝ → ℝ} {v₁ : ℝ}
    (hmono : Monotone V) (htop : Tendsto V atTop (𝓝 v₁)) (x : ℝ) :
    V x ≤ v₁ :=
  ge_of_tendsto htop ((eventually_ge_atTop x).mono fun _ ht ↦ hmono ht)

private lemma integrable_exp_neg_two_sqrt_abs (a v₀ : ℝ) (hv₀ : 0 < v₀) :
    Integrable (fun x : ℝ ↦ Real.exp (-2 * Real.sqrt v₀ * |x - a|)) volume := by
  have hs₀ : 0 < Real.sqrt v₀ := Real.sqrt_pos.mpr hv₀
  let e := realLineExp a (Real.sqrt v₀) hs₀
  have hsq := ((Lp.memLp (h1ValueL e)).ae_eq (h1ValueL_ae_eq_realLineEval e)).integrable_sq
  refine hsq.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [e]
  rw [realLineEval_realLineExp, sq, ← Real.exp_add]
  ring_nf

private lemma integral_exp_neg_two_sqrt_abs (a v₀ : ℝ) (hv₀ : 0 < v₀) :
    ∫ x : ℝ, Real.exp (-2 * Real.sqrt v₀ * |x - a|) = 1 / Real.sqrt v₀ := by
  have hs₀ : 0 < Real.sqrt v₀ := Real.sqrt_pos.mpr hv₀
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := a),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (integrable_exp_neg_two_sqrt_abs a v₀ hv₀).integrableOn
      (integrable_exp_neg_two_sqrt_abs a v₀ hv₀).integrableOn]
  have hL : ∫ x in Iic a, Real.exp (-2 * Real.sqrt v₀ * |x - a|) =
      (2 * Real.sqrt v₀)⁻¹ := by
    have heqL : ∫ x in Iic a, Real.exp (-2 * Real.sqrt v₀ * |x - a|) =
        ∫ x in Iic a, Real.exp (-2 * Real.sqrt v₀ * a) * Real.exp (2 * Real.sqrt v₀ * x) := by
      refine setIntegral_congr_fun measurableSet_Iic fun x hx ↦ ?_
      rw [abs_of_nonpos (sub_nonpos.mpr (mem_Iic.mp hx)), ← Real.exp_add]
      ring_nf
    rw [heqL, MeasureTheory.integral_const_mul,
      integral_exp_mul_Iic (by positivity : 0 < 2 * Real.sqrt v₀) a]
    calc Real.exp (-2 * Real.sqrt v₀ * a) * (Real.exp (2 * Real.sqrt v₀ * a) / (2 * Real.sqrt v₀))
        = (Real.exp (-2 * Real.sqrt v₀ * a) * Real.exp (2 * Real.sqrt v₀ * a)) /
            (2 * Real.sqrt v₀) := by ring
      _ = Real.exp (-2 * Real.sqrt v₀ * a + 2 * Real.sqrt v₀ * a) / (2 * Real.sqrt v₀) := by
            rw [← Real.exp_add]
      _ = (2 * Real.sqrt v₀)⁻¹ := by simp [div_eq_mul_inv]
  have hR : ∫ x in Ioi a, Real.exp (-2 * Real.sqrt v₀ * |x - a|) =
      (2 * Real.sqrt v₀)⁻¹ := by
    have heqR : ∫ x in Ioi a, Real.exp (-2 * Real.sqrt v₀ * |x - a|) =
        ∫ x in Ioi a, Real.exp (2 * Real.sqrt v₀ * a) * Real.exp (-2 * Real.sqrt v₀ * x) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [abs_of_pos (sub_pos.mpr (mem_Ioi.mp hx)), ← Real.exp_add]
      ring_nf
    rw [heqR, MeasureTheory.integral_const_mul,
      integral_exp_mul_Ioi (by linarith : -2 * Real.sqrt v₀ < 0) a]
    calc Real.exp (2 * Real.sqrt v₀ * a) * (-Real.exp (-2 * Real.sqrt v₀ * a) / (-2 * Real.sqrt v₀))
        = (Real.exp (2 * Real.sqrt v₀ * a) * Real.exp (-2 * Real.sqrt v₀ * a)) /
            (2 * Real.sqrt v₀) := by ring
      _ = Real.exp (2 * Real.sqrt v₀ * a + -2 * Real.sqrt v₀ * a) / (2 * Real.sqrt v₀) := by
            rw [← Real.exp_add]
      _ = (2 * Real.sqrt v₀)⁻¹ := by simp [div_eq_mul_inv]
  rw [hL, hR]
  field_simp [hs₀.ne']
  ring

private lemma integral_Ioi_exp_neg_two_sqrt_abs (a R v₀ : ℝ) (hR : 0 < R) (hv₀ : 0 < v₀) :
    ∫ x in Ioi (a + R), Real.exp (-2 * Real.sqrt v₀ * |x - a|) =
      Real.exp (-2 * Real.sqrt v₀ * R) / (2 * Real.sqrt v₀) := by
  have hs₀ : 0 < Real.sqrt v₀ := Real.sqrt_pos.mpr hv₀
  let c : ℝ := 2 * Real.sqrt v₀
  have hc : 0 < c := by dsimp [c]; positivity
  let g : ℝ → ℝ := fun x ↦ -(Real.exp (-c * (x - a)) / c)
  have hg_deriv :
      ∀ x ∈ Ici (a + R), HasDerivAt g (Real.exp (-2 * Real.sqrt v₀ * |x - a|)) x := by
    intro x hx
    have hxa : 0 < x - a := by have := mem_Ici.mp hx; linarith
    have habs : |x - a| = x - a := abs_of_pos hxa
    have h1 : HasDerivAt (fun t ↦ -c * (t - a)) (-c) x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul (-c)
    have h2 : HasDerivAt g (Real.exp (-c * (x - a))) x := by
      dsimp only [g]
      have hdiv := h1.exp.div_const c
      have hneg := hdiv.neg
      refine hneg.congr_deriv ?_
      field_simp [hc.ne']
    refine h2.congr_deriv ?_
    rw [habs]
    dsimp only [c]
    ring_nf
  have hg_tendsto : Tendsto g atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ ↦ -c * (x - a)) atTop atBot :=
      (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-c * (x - a))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlim
    simpa [g] using (hexp.div_const c).neg
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-2 * Real.sqrt v₀ * |x - a|))
      (Ioi (a + R)) volume :=
    (integrable_exp_neg_two_sqrt_abs a v₀ hv₀).integrableOn
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hg_deriv hint hg_tendsto]
  dsimp only [g, c]
  ring_nf

/-- **Non-decreasing potential theorem**: if `V` is bounded,
non-decreasing, `lim_{x → -∞} V(x) = v₀ > 0`, and `lim_{x → +∞} V(x) = v₁`, then
`m(V) = lim_{a → -∞} F(a) = 2 √v₀`. -/
theorem sobolevMinConst_of_monotone {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (hmono : Monotone V)
    (hbot : Tendsto V atBot (𝓝 v₀)) (htop : Tendsto V atTop (𝓝 v₁)) :
    sobolevMinConst V = 2 * Real.sqrt v₀ ∧
      Tendsto (firstMinValue V) atBot (𝓝 (2 * Real.sqrt v₀)) := by
  have hs₀ : 0 < Real.sqrt v₀ := Real.sqrt_pos.mpr hV.v₀_pos
  have hv₀_le : ∀ x : ℝ, v₀ ≤ V x := v₀_le_of_monotone_tendsto hmono hbot
  have hle_v₁ : ∀ x : ℝ, V x ≤ v₁ := le_v₁_of_monotone_tendsto hmono htop
  let E : ℝ → ℝ := fun a ↦
    ∫ x : ℝ, (V x - v₀) * Real.exp (-2 * Real.sqrt v₀ * |x - a|)
  have hF_le_E : ∀ a : ℝ, firstMinValue V a ≤ 2 * Real.sqrt v₀ + E a := by
    intro a
    let va := realLineExp a (Real.sqrt v₀) hs₀
    have hva_adm : va ∈ admissibleAt a :=
      (mem_admissibleAt_iff a va).mpr
        ⟨by simp [va, realLineEval_realLineExp], realLineSupNorm_realLineExp a (Real.sqrt v₀) hs₀⟩
    have hE_eq : potentialEnergy V va = 2 * Real.sqrt v₀ + E a := by
      rw [potentialEnergy_eq_add hV va, norm_h1DerivL_realLineExp_sq a (Real.sqrt v₀) hs₀]
      have hval_int :
          ∫ x : ℝ, V x * (h1ValueL va : ℝ → ℝ) x ^ 2 =
            ∫ x : ℝ, V x * Real.exp (-2 * Real.sqrt v₀ * |x - a|) := by
        refine integral_congr_ae ?_
        filter_upwards [h1ValueL_ae_eq_realLineEval va] with x hx
        rw [hx]
        dsimp only [va]
        rw [realLineEval_realLineExp, sq, ← Real.exp_add]
        ring_nf
      have hexp_int := integrable_exp_neg_two_sqrt_abs a v₀ hV.v₀_pos
      have hV_int : Integrable (fun x : ℝ ↦ V x * Real.exp (-2 * Real.sqrt v₀ * |x - a|)) volume :=
        hexp_int.bdd_mul hV.aestronglyMeasurable (c := v₁) (by
          filter_upwards [hV.ae_le] with x ⟨hx₀, hx₁⟩
          rw [Real.norm_of_nonneg (hV.v₀_pos.le.trans hx₀)]
          exact hx₁)
      have hv₀_int :
          Integrable (fun x : ℝ ↦ v₀ * Real.exp (-2 * Real.sqrt v₀ * |x - a|)) volume :=
        hexp_int.const_mul v₀
      have hE_int : Integrable
          (fun x : ℝ ↦ (V x - v₀) * Real.exp (-2 * Real.sqrt v₀ * |x - a|)) volume :=
        (hV_int.sub hv₀_int).congr (Eventually.of_forall fun x ↦ by dsimp; ring)
      have hsplit :
          ∫ x : ℝ, V x * Real.exp (-2 * Real.sqrt v₀ * |x - a|) =
            (∫ x : ℝ, v₀ * Real.exp (-2 * Real.sqrt v₀ * |x - a|)) + E a := by
        have heq : (fun x : ℝ ↦ V x * Real.exp (-2 * Real.sqrt v₀ * |x - a|)) =
            fun x ↦ v₀ * Real.exp (-2 * Real.sqrt v₀ * |x - a|) +
              (V x - v₀) * Real.exp (-2 * Real.sqrt v₀ * |x - a|) := by
          ext x
          ring_nf
        dsimp only [E]
        rw [heq, integral_add hv₀_int hE_int]
      rw [hval_int, hsplit, MeasureTheory.integral_const_mul,
        integral_exp_neg_two_sqrt_abs a v₀ hV.v₀_pos]
      have hmul_div : v₀ * (1 / Real.sqrt v₀) = Real.sqrt v₀ := by
        rw [mul_one_div, div_eq_iff (Real.sqrt_ne_zero'.mpr hV.v₀_pos),
          Real.mul_self_sqrt hV.v₀_pos.le]
      linarith
    exact (firstMinValue_le_potentialEnergy hV hva_adm).trans hE_eq.le
  have hE_nonneg : ∀ a : ℝ, 0 ≤ E a := fun a ↦
    integral_nonneg fun x ↦ mul_nonneg (sub_nonneg.mpr (hv₀_le x)) (Real.exp_nonneg _)
  have hE_bound : ∀ a R : ℝ, 0 < R →
      E a ≤ (V (a + R) - v₀) * (1 / Real.sqrt v₀) +
        (v₁ - v₀) * (Real.exp (-2 * Real.sqrt v₀ * R) / (2 * Real.sqrt v₀)) := by
    intro a R hR
    have hexp_int := integrable_exp_neg_two_sqrt_abs a v₀ hV.v₀_pos
    have hV_int : Integrable (fun x : ℝ ↦ V x * Real.exp (-2 * Real.sqrt v₀ * |x - a|)) volume :=
      hexp_int.bdd_mul hV.aestronglyMeasurable (c := v₁) (by
        filter_upwards [hV.ae_le] with x ⟨hx₀, hx₁⟩
        rw [Real.norm_of_nonneg (hV.v₀_pos.le.trans hx₀)]
        exact hx₁)
    have hE_int : Integrable
        (fun x : ℝ ↦ (V x - v₀) * Real.exp (-2 * Real.sqrt v₀ * |x - a|)) volume := by
      have heq : (fun x : ℝ ↦ (V x - v₀) * Real.exp (-2 * Real.sqrt v₀ * |x - a|)) =
          fun x ↦ V x * Real.exp (-2 * Real.sqrt v₀ * |x - a|) -
            v₀ * Real.exp (-2 * Real.sqrt v₀ * |x - a|) := by ext x; ring
      rw [heq]
      exact hV_int.sub (hexp_int.const_mul v₀)
    have hsplit : E a =
        (∫ x in Iic (a + R), (V x - v₀) * Real.exp (-2 * Real.sqrt v₀ * |x - a|)) +
          ∫ x in Ioi (a + R), (V x - v₀) * Real.exp (-2 * Real.sqrt v₀ * |x - a|) := by
      dsimp only [E]
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hE_int.integrableOn hE_int.integrableOn, Iic_union_Ioi, setIntegral_univ]
    have hleft :
        ∫ x in Iic (a + R), (V x - v₀) * Real.exp (-2 * Real.sqrt v₀ * |x - a|) ≤
          (V (a + R) - v₀) * (1 / Real.sqrt v₀) := by
      calc ∫ x in Iic (a + R), (V x - v₀) * Real.exp (-2 * Real.sqrt v₀ * |x - a|)
          ≤ ∫ x in Iic (a + R), (V (a + R) - v₀) * Real.exp (-2 * Real.sqrt v₀ * |x - a|) := by
            refine setIntegral_mono_on hE_int.integrableOn
              (hexp_int.integrableOn.const_mul _) measurableSet_Iic fun x hx ↦ ?_
            exact mul_le_mul_of_nonneg_right (sub_le_sub_right (hmono (mem_Iic.mp hx)) v₀)
              (Real.exp_nonneg _)
        _ = (V (a + R) - v₀) * ∫ x in Iic (a + R), Real.exp (-2 * Real.sqrt v₀ * |x - a|) :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ (V (a + R) - v₀) * ∫ x : ℝ, Real.exp (-2 * Real.sqrt v₀ * |x - a|) :=
            mul_le_mul_of_nonneg_left
              (setIntegral_le_integral hexp_int (Eventually.of_forall fun _ ↦ Real.exp_nonneg _))
              (sub_nonneg.mpr (hv₀_le (a + R)))
        _ = (V (a + R) - v₀) * (1 / Real.sqrt v₀) := by
            rw [integral_exp_neg_two_sqrt_abs a v₀ hV.v₀_pos]
    have hright :
        ∫ x in Ioi (a + R), (V x - v₀) * Real.exp (-2 * Real.sqrt v₀ * |x - a|) ≤
          (v₁ - v₀) * (Real.exp (-2 * Real.sqrt v₀ * R) / (2 * Real.sqrt v₀)) := by
      calc ∫ x in Ioi (a + R), (V x - v₀) * Real.exp (-2 * Real.sqrt v₀ * |x - a|)
          ≤ ∫ x in Ioi (a + R), (v₁ - v₀) * Real.exp (-2 * Real.sqrt v₀ * |x - a|) := by
            refine setIntegral_mono_on hE_int.integrableOn
              (hexp_int.integrableOn.const_mul _) measurableSet_Ioi fun x _ ↦ ?_
            exact mul_le_mul_of_nonneg_right (sub_le_sub_right (hle_v₁ x) v₀) (Real.exp_nonneg _)
        _ = (v₁ - v₀) * ∫ x in Ioi (a + R), Real.exp (-2 * Real.sqrt v₀ * |x - a|) :=
            MeasureTheory.integral_const_mul _ _
        _ = (v₁ - v₀) * (Real.exp (-2 * Real.sqrt v₀ * R) / (2 * Real.sqrt v₀)) := by
            rw [integral_Ioi_exp_neg_two_sqrt_abs a R v₀ hR hV.v₀_pos]
    linarith
  have hE_tendsto : Tendsto E atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have htail_lim : Tendsto
        (fun R : ℝ ↦ (v₁ - v₀) * (Real.exp (-2 * Real.sqrt v₀ * R) / (2 * Real.sqrt v₀)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ ↦ -2 * Real.sqrt v₀ * R) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      have h2 := ((Real.tendsto_exp_atBot.comp h1).div_const (2 * Real.sqrt v₀)).const_mul (v₁ - v₀)
      simpa using h2
    have hR_ev := (Metric.tendsto_nhds.mp htail_lim (ε / 2) (half_pos hε)).and
      (eventually_gt_atTop (0 : ℝ))
    obtain ⟨R, hR_dist, hR_pos⟩ := hR_ev.exists
    have hR_small :
        (v₁ - v₀) * (Real.exp (-2 * Real.sqrt v₀ * R) / (2 * Real.sqrt v₀)) < ε / 2 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
        exact mul_nonneg (sub_nonneg.mpr hV.v₀_le_v₁) (by positivity))] at hR_dist
      exact hR_dist
    have hleft_lim : Tendsto (fun a : ℝ ↦ (V (a + R) - v₀) * (1 / Real.sqrt v₀)) atBot (𝓝 0) := by
      have hshift : Tendsto (fun a : ℝ ↦ a + R) atBot atBot :=
        tendsto_id.atBot_add tendsto_const_nhds
      have h1 := ((hbot.comp hshift).sub (tendsto_const_nhds (x := v₀))).mul_const
        (1 / Real.sqrt v₀)
      simpa using h1
    filter_upwards [Metric.tendsto_nhds.mp hleft_lim (ε / 2) (half_pos hε)] with a ha
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
      exact mul_nonneg (sub_nonneg.mpr (hv₀_le (a + R))) (by positivity))] at ha
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hE_nonneg a)]
    linarith [hE_bound a R hR_pos]
  have hF_tendsto : Tendsto (firstMinValue V) atBot (𝓝 (2 * Real.sqrt v₀)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hE_tendsto)
      (fun a ↦ (two_mul_sqrt_v₀_le_sobolevMinConst hV).trans
        (sobolevMinConst_le_firstMinValue hV a))
      hF_le_E
  refine ⟨le_antisymm ?_ (two_mul_sqrt_v₀_le_sobolevMinConst hV), hF_tendsto⟩
  exact ge_of_tendsto hF_tendsto
    (Eventually.of_forall fun a ↦ sobolevMinConst_le_firstMinValue hV a)

/-- Strict monotonicity of `F` and non-existence of Sobolev minimizers when `V` is non-decreasing
with `v₀ < v₁` (Theorem `\label{nondecreasingV}`). -/
theorem strictMono_firstMinValue_and_sobolevMinimizers_eq_empty_of_monotone
    {V : ℝ → ℝ} {v₀ v₁ : ℝ}
    (hV : IsBoundedPotential V v₀ v₁) (hmono : Monotone V)
    (hbot : Tendsto V atBot (𝓝 v₀)) (htop : Tendsto V atTop (𝓝 v₁))
    (hlt : v₀ < v₁) :
    StrictMono (firstMinValue V) ∧ sobolevMinimizers V = ∅ := by
  have hv₀_le : ∀ x : ℝ, v₀ ≤ V x := v₀_le_of_monotone_tendsto hmono hbot
  have hle_v₁ : ∀ x : ℝ, V x ≤ v₁ := le_v₁_of_monotone_tendsto hmono htop
  have hstrict : StrictMono (firstMinValue V) := by
    intro b a hba
    let δ : ℝ := a - b
    have hδ : 0 < δ := sub_pos.mpr hba
    let ua := firstMinSol V a
    let wb := realLineTranslate δ ua
    have hwb_adm : wb ∈ admissibleAt b := by
      refine (mem_admissibleAt_iff b wb).mpr ⟨?_, ?_⟩
      · dsimp only [wb, ua, δ]
        rw [realLineEval_realLineTranslate, show b + (a - b) = a by ring,
          realLineEval_firstMinSol_self hV a]
      · dsimp only [wb, ua]
        rw [realLineSupNorm_realLineTranslate]
        have hsup : realLineSupNorm (firstMinSol V a) = 1 := by
          refine le_antisymm ?_ ?_
          · rw [realLineSupNorm_def]
            refine csSup_le (range_nonempty _) ?_
            rintro _ ⟨x, rfl⟩
            dsimp only
            rw [abs_of_pos (firstMinSol_pos hV a x)]
            exact (firstMinSol_le_exp_neg_sqrt_v₀ hV a x).trans (by
              rw [Real.exp_le_one_iff]; nlinarith [Real.sqrt_nonneg v₀, abs_nonneg (x - a)])
          · have hle := abs_realLineEval_le_realLineSupNorm (firstMinSol V a) a
            rwa [realLineEval_firstMinSol_self hV a, abs_one] at hle
        exact hsup
    have hFb_le : firstMinValue V b ≤ potentialEnergy V wb :=
      firstMinValue_le_potentialEnergy hV hwb_adm
    have hFa_eq : firstMinValue V a = potentialEnergy V ua :=
      (potentialEnergy_firstMinSol hV a).symm
    have hmp := MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) δ
    have hderiv_eq : ‖h1DerivL wb‖ ^ 2 = ‖h1DerivL ua‖ ^ 2 := by
      have hnorm : ‖h1DerivL wb‖ = ‖h1DerivL ua‖ := by
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (h1DerivL_realLineTranslate_ae δ ua)]
        simp only [eLpNorm, eLpNorm', ENNReal.ofNat_ne_top, ↓reduceIte, OfNat.ofNat_ne_zero,
          ENNReal.toReal_ofNat]
        have hm1 : AEStronglyMeasurable (fun x : ℝ ↦ (h1DerivL ua : ℝ → ℝ) (x + δ)) volume :=
          (Lp.aestronglyMeasurable (h1DerivL ua)).comp_measurePreserving hmp
        have hm2 : AEStronglyMeasurable (h1DerivL ua : ℝ → ℝ) volume :=
          Lp.aestronglyMeasurable (h1DerivL ua)
        simp only [hm1, hm2, ↓reduceIte]
        congr 2
        exact lintegral_add_right_eq_self (μ := volume)
          (fun x : ℝ ↦ (‖(h1DerivL ua : ℝ → ℝ) x‖ₑ) ^ (2 : ℝ)) δ
      rw [hnorm]
    have hval_wb :
        ∫ x : ℝ, V x * (h1ValueL wb : ℝ → ℝ) x ^ 2 =
          ∫ x : ℝ, V (x - δ) * (realLineEval ua x) ^ 2 := by
      have h1 :
          ∫ x : ℝ, V x * (h1ValueL wb : ℝ → ℝ) x ^ 2 =
            ∫ x : ℝ, V x * (realLineEval ua (x + δ)) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [h1ValueL_realLineTranslate_ae δ ua,
          hmp.quasiMeasurePreserving.ae (h1ValueL_ae_eq_realLineEval ua)] with x hx1 hx2
        dsimp only [wb]
        rw [hx1, hx2]
      rw [h1, ← MeasureTheory.integral_add_right_eq_self
        (fun x ↦ V (x - δ) * (realLineEval ua x) ^ 2) δ]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [add_sub_cancel_right])
    have hval_ua :
        ∫ x : ℝ, V x * (h1ValueL ua : ℝ → ℝ) x ^ 2 =
          ∫ x : ℝ, V x * (realLineEval ua x) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [h1ValueL_ae_eq_realLineEval ua] with x hx
      rw [hx]
    have hua_int : Integrable (fun x : ℝ ↦ V x * (realLineEval ua x) ^ 2) volume := by
      refine (integrable_potential_mul_sq_h1ValueL hV ua).congr ?_
      filter_upwards [h1ValueL_ae_eq_realLineEval ua] with x hx
      rw [hx]
    have hwb_int : Integrable (fun x : ℝ ↦ V (x - δ) * (realLineEval ua x) ^ 2) volume := by
      have hsq_ua : Integrable (fun x : ℝ ↦ (realLineEval ua x) ^ 2) volume := by
        have h1 : Integrable (fun x : ℝ ↦ (h1ValueL ua : ℝ → ℝ) x ^ 2) volume := by
          simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h1ValueL ua)).norm.integrable_sq
        refine h1.congr ?_
        filter_upwards [h1ValueL_ae_eq_realLineEval ua] with x hx
        rw [hx]
      have hmp_sub := MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ) δ
      have hV_shift : AEStronglyMeasurable (fun x : ℝ ↦ V (x - δ)) volume :=
        hV.aestronglyMeasurable.comp_measurePreserving hmp_sub
      refine hsq_ua.bdd_mul hV_shift (c := v₁) ?_
      filter_upwards [hmp_sub.quasiMeasurePreserving.ae hV.ae_le] with x ⟨hx₀, hx₁⟩
      rw [Real.norm_of_nonneg (hV.v₀_pos.le.trans hx₀)]
      exact hx₁
    have hdiff_eq :
        potentialEnergy V wb - potentialEnergy V ua =
          ∫ x : ℝ, (V (x - δ) - V x) * (realLineEval ua x) ^ 2 := by
      rw [potentialEnergy_eq_add hV wb, potentialEnergy_eq_add hV ua, hderiv_eq, hval_wb, hval_ua]
      have heq : (fun x : ℝ ↦ (V (x - δ) - V x) * (realLineEval ua x) ^ 2) =
          fun x ↦ V (x - δ) * (realLineEval ua x) ^ 2 - V x * (realLineEval ua x) ^ 2 := by
        ext x; ring
      rw [heq, integral_sub hwb_int hua_int]
      ring
    -- Find a point `y : ℝ` where `V (y - δ) < V y`
    have hex_jump : ∃ y : ℝ, V (y - δ) < V y := by
      let m : ℝ := (v₀ + v₁) / 2
      have hm1 : v₀ < m := by dsimp [m]; linarith
      have hm2 : m < v₁ := by dsimp [m]; linarith
      obtain ⟨x₁, hx₁⟩ := (tendsto_order.mp hbot).2 m hm1 |>.exists
      obtain ⟨x₂, hx₂⟩ := (tendsto_order.mp htop).1 m hm2 |>.exists
      have hx₁_lt_x₂ : x₁ < x₂ := by
        by_contra hnot
        push Not at hnot
        linarith [hmono hnot]
      obtain ⟨N, hN⟩ := exists_nat_gt ((x₂ - x₁) / δ)
      have hN_le : x₂ - (N : ℝ) * δ ≤ x₁ := by
        rw [div_lt_iff₀ hδ] at hN
        linarith
      by_contra hno
      push Not at hno
      have hchain : ∀ k : ℕ, V x₂ ≤ V (x₂ - (k : ℝ) * δ) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            have hstep : V (x₂ - (k : ℝ) * δ) ≤ V (x₂ - (k : ℝ) * δ - δ) :=
              hno (x₂ - (k : ℝ) * δ)
            have heq_k : x₂ - ((k + 1 : ℕ) : ℝ) * δ = x₂ - (k : ℝ) * δ - δ := by
              push_cast; ring
            rw [heq_k]
            exact ih.trans hstep
      have hcontra := (hchain N).trans (hmono hN_le)
      linarith
    obtain ⟨y, hy⟩ := hex_jump
    -- Split `[y - δ, y]` at midpoint `y - δ / 2` to obtain an open interval where `V(x - δ) < V(x)`
    have hex_open : ∃ p q : ℝ, p < q ∧ ∀ x ∈ Ioo p q, V (x - δ) < V x := by
      let mid : ℝ := y - δ / 2
      rcases lt_or_ge (V (y - δ)) (V mid) with hlt_m | hge_m
      · refine ⟨mid, y, by dsimp [mid]; linarith, fun x hx ↦ ?_⟩
        have hx1 : x - δ ≤ y - δ := by linarith [hx.2]
        have hx2 : mid ≤ x := hx.1.le
        exact ((hmono hx1).trans_lt hlt_m).trans_le (hmono hx2)
      · refine ⟨y, y + δ / 2, by linarith, fun x hx ↦ ?_⟩
        have hx1 : x - δ ≤ mid := by dsimp [mid]; linarith [hx.2]
        have hx2 : y ≤ x := hx.1.le
        have hmid_lt : V mid < V y := hge_m.trans_lt hy
        exact ((hmono hx1).trans_lt hmid_lt).trans_le (hmono hx2)
    obtain ⟨p, q, hpq, hopen⟩ := hex_open
    have hint_neg : ∫ x : ℝ, (V (x - δ) - V x) * (realLineEval ua x) ^ 2 < 0 := by
      let f : ℝ → ℝ := fun x ↦ (V (x - δ) - V x) * (realLineEval ua x) ^ 2
      have hf_int : Integrable f volume := by
        have heq : f = fun x ↦ V (x - δ) * (realLineEval ua x) ^ 2 -
            V x * (realLineEval ua x) ^ 2 := by ext x; dsimp [f]; ring
        rw [heq]
        exact hwb_int.sub hua_int
      have hf_nonpos : ∀ x : ℝ, f x ≤ 0 := fun x ↦
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmono (by linarith))) (sq_nonneg _)
      have h_exists_oc :
          ∃ p' q' c : ℝ, p' < q' ∧ c < 0 ∧ ∀ x ∈ Ioc p' q', f x ≤ c := by
        let r : ℝ := (p + q) / 2
        have hr_mem : r ∈ Ioo p q := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
        have hr_lt : V (r - δ) < V r := hopen r hr_mem
        let h : ℝ := min ((q - p) / 4) (δ / 2)
        have hh_pos : 0 < h := lt_min (by linarith) (by linarith)
        have hh_le_δ : h ≤ δ / 2 := min_le_right _ _
        suffices h_step : ∃ p' q' d : ℝ, p' < q' ∧ d < 0 ∧ ∀ x ∈ Ioc p' q', V (x - δ) - V x ≤ d by
          obtain ⟨p', q', d, hp'q', hd_neg, hd_bound⟩ := h_step
          obtain ⟨x₁, _, hx₁_min⟩ := isCompact_Icc.exists_isMinOn
            (Set.nonempty_Icc.mpr hp'q'.le) (continuous_realLineEval ua).continuousOn
          let m_sq : ℝ := (realLineEval ua x₁) ^ 2
          have hm_pos : 0 < m_sq := sq_pos_of_pos (firstMinSol_pos hV a x₁)
          refine ⟨p', q', d * m_sq, hp'q', mul_neg_of_neg_of_pos hd_neg hm_pos, fun x hx ↦ ?_⟩
          have hx_icc : x ∈ Icc p' q' := Ioc_subset_Icc_self hx
          have hval_le : realLineEval ua x₁ ≤ realLineEval ua x := hx₁_min hx_icc
          have hsq_le : m_sq ≤ (realLineEval ua x) ^ 2 := by
            have h0 : 0 ≤ realLineEval ua x₁ := (firstMinSol_pos hV a x₁).le
            dsimp [m_sq]
            nlinarith
          have h1 : f x ≤ d * (realLineEval ua x) ^ 2 :=
            mul_le_mul_of_nonneg_right (hd_bound x hx) (sq_nonneg _)
          have h2 : d * (realLineEval ua x) ^ 2 ≤ d * m_sq :=
            mul_le_mul_of_nonpos_left hsq_le hd_neg.le
          exact h1.trans h2
        rcases lt_or_ge (V (r - δ / 2)) (V r) with h1 | h2
        · refine ⟨r, r + h, V (r - δ / 2) - V r, by linarith, sub_neg.mpr h1, fun x hx ↦ ?_⟩
          have hx1 : V (x - δ) ≤ V (r - δ / 2) := hmono (by linarith [hx.2])
          have hx2 : V r ≤ V x := hmono hx.1.le
          linarith
        · refine ⟨r - h, r, V (r - δ) - V (r - δ / 2), by linarith,
            sub_neg.mpr (hr_lt.trans_le h2), fun x hx ↦ ?_⟩
          have hx1 : V (x - δ) ≤ V (r - δ) := hmono (by linarith [hx.2])
          have hx2 : V (r - δ / 2) ≤ V x := hmono (by linarith [hx.1])
          linarith
      obtain ⟨p', q', c, hp'q', hc_neg, hc_bound⟩ := h_exists_oc
      have h_ind_le : ∀ x : ℝ, f x ≤ (Ioc p' q').indicator f x := by
        intro x
        by_cases hx : x ∈ Ioc p' q'
        · simp [hx]
        · simp [hx, hf_nonpos x]
      have h_int_oc : ∫ x in Ioc p' q', f x < 0 := by
        have hle1 : ∫ x in Ioc p' q', f x ≤ ∫ _ in Ioc p' q', c :=
          setIntegral_mono_on hf_int.integrableOn (integrableOn_const (by simp))
            measurableSet_Ioc hc_bound
        have hconst : ∫ _ in Ioc p' q', c = (q' - p') * c := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hp'q'.le), smul_eq_mul]
        have hneg : (q' - p') * c < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hp'q') hc_neg
        linarith
      have h_le_oc : ∫ x : ℝ, f x ≤ ∫ x in Ioc p' q', f x := by
        rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
        exact integral_mono hf_int (hf_int.indicator measurableSet_Ioc) h_ind_le
      linarith
    linarith
  refine ⟨hstrict, ?_⟩
  rw [eq_empty_iff_forall_notMem]
  intro u hu
  rw [sobolevMinimizers_eq hV] at hu
  obtain ⟨_, a, _, ha_eq, _⟩ := hu
  have hlt1 : firstMinValue V (a - 1) < firstMinValue V a := hstrict (by linarith)
  have hle1 : sobolevMinConst V ≤ firstMinValue V (a - 1) := sobolevMinConst_le_firstMinValue hV _
  linarith

end ConstantAndMonotonePotentials

end Papers.arxiv_2311_00708


