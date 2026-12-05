module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Johannes G. Borgqvist, Fredrik Ohlsson, Ruth E. Baker, "Energy translation symmetries and
dynamics of separable autonomous two-dimensional ODEs", arXiv:2302.10053 (v2),
https://arxiv.org/abs/2302.10053. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Analysis.SpecialFunctions.LambertWBranches
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2302_10053.LieSymmetry
public import Papers.arxiv_2302_10053.LotkaVolterra

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2302_10053.PlanarODE
import Papers.arxiv_2302_10053.SeparableSymmetries

/-!
# Lotka--Volterra Time-Domain Symmetry Lifts and Concrete Witnesses

This module formalizes the parametric-integral time-domain symmetry lifts $X_u^{\mathrm{LV}}$
and $X_v^{\mathrm{LV}}$ from Section 3.2 and Figure 2 of Borgqvist, Ohlsson, and Baker
(`arXiv:2302.10053v2`) on both real branches (`Real.lambertW` and `Real.lambertWNeg`) together
with concrete non-vacuity and benchmark witnesses.

## Main declarations

* `Papers.«arxiv-2302.10053».lvLiftU`, `Papers.«arxiv-2302.10053».lvLiftV`: parametric-integral
  time infinitesimals $\xi_u^{\mathrm{LV}}$ and $\xi_v^{\mathrm{LV}}$.
* `Papers.«arxiv-2302.10053».isLiftingSolutionAt_lvLiftU_lambertW`,
  `Papers.«arxiv-2302.10053».isLiftingSolutionAt_lvLiftU_lambertWNeg`,
  `Papers.«arxiv-2302.10053».isLiftingSolutionAt_lvLiftV_lambertW`,
  `Papers.«arxiv-2302.10053».isLiftingSolutionAt_lvLiftV_lambertWNeg`: solutions to the lifting
  PDE (`IsLiftingSolutionAt`) on both Lambert-$W$ branches.
* `Papers.«arxiv-2302.10053».isTimeDomainSymmetryAt_lvLiftU_lambertW`,
  `Papers.«arxiv-2302.10053».isTimeDomainSymmetryAt_lvLiftU_lambertWNeg`,
  `Papers.«arxiv-2302.10053».isTimeDomainSymmetryAt_lvLiftV_lambertW`,
  `Papers.«arxiv-2302.10053».isTimeDomainSymmetryAt_lvLiftV_lambertWNeg`: time-domain Lie point
  symmetry theorems (`IsTimeDomainSymmetryAt`) for $X_u^{\mathrm{LV}}$ and $X_v^{\mathrm{LV}}$.
* `Papers.«arxiv-2302.10053».fig2_lv_symmetry_witness`: concrete Figure 2 witness ($\alpha = 1$,
  $\varepsilon = 1/2$) on both branches with non-degenerate integration interval.

## Source correspondence

* Section 3.2 time-domain lifts (`Input/applications.tex:103-107`) -> `lvLiftU`, `lvLiftV`,
  `isLiftingSolutionAt_lvLiftU_lambertW`, `isLiftingSolutionAt_lvLiftU_lambertWNeg`,
  `isLiftingSolutionAt_lvLiftV_lambertW`, `isLiftingSolutionAt_lvLiftV_lambertWNeg`,
  `isTimeDomainSymmetryAt_lvLiftU_lambertW`, `isTimeDomainSymmetryAt_lvLiftU_lambertWNeg`,
  `isTimeDomainSymmetryAt_lvLiftV_lambertW`, `isTimeDomainSymmetryAt_lvLiftV_lambertWNeg`
* `fig:LV` (`Input/applications.tex:126-131`) -> `fig2_lv_symmetry_witness`

## Formalization notes

None for the Lotka--Volterra time-domain lifts and Figure 2 witnesses in this module.
-/

public section

namespace Papers.arxiv_2302_10053

open Filter MeasureTheory Set
open scoped Topology Interval

private def IsLVBranch (W : ℝ → ℝ) : Prop :=
  (∀ x, -Real.exp (-1) ≤ x → x < 0 → W x * Real.exp (W x) = x ∧ W x < 0) ∧
    (∀ x ∈ Ioo (-Real.exp (-1)) 0,
      1 + W x ≠ 0 ∧ HasDerivAt W (W x / (x * (1 + W x))) x)

private theorem isLVBranch_lambertW : IsLVBranch Real.lambertW := by
  refine ⟨fun x hx1 hx0 ↦ ⟨Real.lambertW_mul_exp hx1, ?_⟩, fun x hx ↦
    ⟨by linarith [Real.lambertW_neg_one_lt hx.1],
      Real.hasDerivAt_lambertW_of_ne_zero hx.1 hx.2.ne⟩⟩
  by_contra hge; push Not at hge; linarith [(Real.lambertW_nonneg_iff hx1).mp hge]

private theorem isLVBranch_lambertWNeg : IsLVBranch Real.lambertWNeg :=
  ⟨fun x hx1 hx0 ↦ ⟨Real.lambertWNeg_mul_exp hx1 hx0,
    by linarith [Real.lambertWNeg_le_neg_one hx1 hx0]⟩,
    fun x hx ↦ ⟨by linarith [Real.lambertWNeg_lt_neg_one hx.1 hx.2],
      Real.hasDerivAt_lambertWNeg_div hx.1 hx.2⟩⟩

private theorem lvNegMulExpNegEq {y : ℝ} (hy : 0 < y) :
    (-y) * Real.exp (-y) = -Real.exp (Real.log y - y) := by
  rw [Real.exp_sub, Real.exp_log hy, div_eq_mul_inv, Real.exp_neg]; ring

private theorem lvOneLtSubLogOfNeOne {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) : 1 < x - Real.log x := by
  linarith [Real.log_lt_sub_one_of_pos hx hx1]

private theorem lvSubLogMonoOnIci : MonotoneOn (fun z : ℝ ↦ z - Real.log z) (Ici 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
  · exact continuousOn_id.sub
      (Real.continuousOn_log.mono fun z hz ↦ (lt_of_lt_of_le zero_lt_one hz).ne')
  · intro z hz; rw [interior_Ici, mem_Ioi] at hz
    exact ((hasDerivAt_id z).fun_sub
      (Real.hasDerivAt_log (by linarith))).differentiableAt.differentiableWithinAt
  · intro z hz; rw [interior_Ici, mem_Ioi] at hz
    have hd : HasDerivAt (fun x ↦ x - Real.log x) (1 - z⁻¹) z :=
      (hasDerivAt_id z).fun_sub (Real.hasDerivAt_log (by linarith))
    rw [hd.deriv, sub_nonneg]; exact inv_le_one_of_one_le₀ hz.le

/-! ### 1. Time-Domain Symmetry Lifts $X_u^{\mathrm{LV}}$ and $X_v^{\mathrm{LV}}$ -/

/-- Time infinitesimal $\xi_u^{\mathrm{LV}}(t, u, v)$ of
$X_u^{\mathrm{LV}} = \xi_u^{\mathrm{LV}}\partial_t + Y_u^{\mathrm{LV}}$. -/
noncomputable def lvLiftU (W : ℝ → ℝ) (α u₀ : ℝ) (_ u v : ℝ) : ℝ :=
  -(∫ z in u₀..u,
    1 / (α * (z - 1) ^ 2 * (1 + W (-Real.exp (α * (z - Real.log z) - lvEnergy α u v)))))
theorem lvLiftU_def (W : ℝ → ℝ) (α u₀ t u v : ℝ) :
    lvLiftU W α u₀ t u v = -(∫ z in u₀..u,
      1 / (α * (z - 1) ^ 2 * (1 + W (-Real.exp (α * (z - Real.log z) - lvEnergy α u v))))) := by
  rfl
@[simp, grind =] theorem lvLiftU_apply (W : ℝ → ℝ) (α u₀ t u v : ℝ) :
    lvLiftU W α u₀ t u v = -(∫ z in u₀..u,
      1 / (α * (z - 1) ^ 2 * (1 + W (-Real.exp (α * (z - Real.log z) - lvEnergy α u v))))) := by
  rfl

/-- Time infinitesimal $\xi_v^{\mathrm{LV}}(t, u, v)$ of
$X_v^{\mathrm{LV}} = \xi_v^{\mathrm{LV}}\partial_t + Y_v^{\mathrm{LV}}$. -/
noncomputable def lvLiftV (W : ℝ → ℝ) (α v₀ : ℝ) (_ u v : ℝ) : ℝ :=
  -(∫ z in v₀..v,
    1 / (α * (z - 1) ^ 2 *
      (1 + W (-Real.exp ((1 / α) * (z - Real.log z - lvEnergy α u v))))))
theorem lvLiftV_def (W : ℝ → ℝ) (α v₀ t u v : ℝ) :
    lvLiftV W α v₀ t u v = -(∫ z in v₀..v,
      1 / (α * (z - 1) ^ 2 *
        (1 + W (-Real.exp ((1 / α) * (z - Real.log z - lvEnergy α u v)))))) := by rfl
@[simp, grind =] theorem lvLiftV_apply (W : ℝ → ℝ) (α v₀ t u v : ℝ) :
    lvLiftV W α v₀ t u v = -(∫ z in v₀..v,
      1 / (α * (z - 1) ^ 2 *
        (1 + W (-Real.exp ((1 / α) * (z - Real.log z - lvEnergy α u v)))))) := by rfl

private noncomputable def lvParamExp (a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  -Real.exp (a * (p.1 - Real.log p.1) - b * p.2)

private noncomputable def lvParamIntegrand (W : ℝ → ℝ) (α a b z H : ℝ) : ℝ :=
  1 / (α * (z - 1) ^ 2 * (1 + W (lvParamExp a b (z, H))))

private noncomputable def lvParamIntegrandDerivH (W : ℝ → ℝ) (α a b z H : ℝ) : ℝ :=
  b * W (lvParamExp a b (z, H)) /
    (α * (z - 1) ^ 2 * (1 + W (lvParamExp a b (z, H))) ^ 3)

private theorem continuousAt_lvParamExp {a b : ℝ} {p : ℝ × ℝ} (hp0 : 0 < p.1) :
    ContinuousAt (lvParamExp a b) p := by
  have hlog : ContinuousAt (fun q : ℝ × ℝ ↦ Real.log q.1) p :=
    ContinuousAt.comp (g := Real.log) (f := Prod.fst) (Real.continuousAt_log hp0.ne')
      continuousAt_fst
  have hlin : ContinuousAt (fun q : ℝ × ℝ ↦ a * (q.1 - Real.log q.1) - b * q.2) p :=
    ((continuousAt_fst.sub hlog).const_mul a).sub (continuousAt_snd.const_mul b)
  exact (ContinuousAt.comp (g := Real.exp)
    (f := fun q : ℝ × ℝ ↦ a * (q.1 - Real.log q.1) - b * q.2)
    Real.continuous_exp.continuousAt hlin).neg

private theorem continuousAt_lvParamW {W : ℝ → ℝ} (hW : IsLVBranch W)
    {a b : ℝ} {p : ℝ × ℝ} (hp0 : 0 < p.1) (hplt : a * (p.1 - Real.log p.1) - b * p.2 < -1) :
    1 + W (lvParamExp a b p) ≠ 0 ∧ ContinuousAt (fun q : ℝ × ℝ ↦ W (lvParamExp a b q)) p := by
  have he_mem : lvParamExp a b p ∈ Ioo (-Real.exp (-1)) 0 :=
    ⟨neg_lt_neg (Real.exp_lt_exp.mpr hplt), neg_lt_zero.mpr (Real.exp_pos _)⟩
  rcases hW.2 _ he_mem with ⟨hW1, hWd⟩
  exact ⟨hW1,
    ContinuousAt.comp (g := W) (f := lvParamExp a b) hWd.continuousAt (continuousAt_lvParamExp hp0)⟩

private theorem continuousAt_lvParamIntegrand {W : ℝ → ℝ} (hW : IsLVBranch W)
    {α a b : ℝ} {p : ℝ × ℝ} (hα : α ≠ 0) (hp0 : 0 < p.1) (hp1 : p.1 ≠ 1)
    (hplt : a * (p.1 - Real.log p.1) - b * p.2 < -1) :
    ContinuousAt (fun q : ℝ × ℝ ↦ lvParamIntegrand W α a b q.1 q.2) p := by
  rcases continuousAt_lvParamW hW hp0 hplt with ⟨hW1, hWc⟩
  exact continuousAt_const.div
    ((continuousAt_const.mul ((continuousAt_fst.sub continuousAt_const).pow 2)).mul
      (continuousAt_const.add hWc))
    (mul_ne_zero (mul_ne_zero hα (pow_ne_zero 2 (sub_ne_zero.mpr hp1))) hW1)

private theorem hasDerivAt_lvParamIntegrand_H {W : ℝ → ℝ} (hW : IsLVBranch W)
    {α a b z H : ℝ} (hα : α ≠ 0) (hz1 : z ≠ 1) (hlt : a * (z - Real.log z) - b * H < -1) :
    HasDerivAt (fun c ↦ lvParamIntegrand W α a b z c) (lvParamIntegrandDerivH W α a b z H) H := by
  have he_mem : lvParamExp a b (z, H) ∈ Ioo (-Real.exp (-1)) 0 :=
    ⟨neg_lt_neg (Real.exp_lt_exp.mpr hlt), neg_lt_zero.mpr (Real.exp_pos _)⟩
  rcases hW.2 _ he_mem with ⟨hW1, hWd⟩
  have hbc : HasDerivAt (fun c ↦ b * c) b H := by
    have h0 := (hasDerivAt_id H).const_mul b; rwa [mul_one] at h0
  have hlin : HasDerivAt (fun c ↦ a * (z - Real.log z) - b * c) (-b) H := by
    have h0 := (hasDerivAt_const H (a * (z - Real.log z))).fun_sub hbc; rwa [zero_sub] at h0
  have hexp0 : HasDerivAt (fun c ↦ lvParamExp a b (z, c))
      (-(Real.exp (a * (z - Real.log z) - b * H) * (-b))) H := hlin.exp.fun_neg
  have hexp : HasDerivAt (fun c ↦ lvParamExp a b (z, c)) (-b * lvParamExp a b (z, H)) H := by
    rwa [show -(Real.exp (a * (z - Real.log z) - b * H) * (-b)) =
      -b * lvParamExp a b (z, H) by simp [lvParamExp]; ring] at hexp0
  have hden := ((hWd.comp H hexp).const_add 1).const_mul (α * (z - 1) ^ 2)
  have hd : HasDerivAt (fun c ↦ lvParamIntegrand W α a b z c)
      (-(α * (z - 1) ^ 2 *
        (W (lvParamExp a b (z, H)) /
          (lvParamExp a b (z, H) * (1 + W (lvParamExp a b (z, H)))) *
          (-b * lvParamExp a b (z, H)))) /
        (α * (z - 1) ^ 2 * (1 + W (lvParamExp a b (z, H)))) ^ 2) H :=
    hasDerivAt_one_div hden
      (mul_ne_zero (mul_ne_zero hα (pow_ne_zero 2 (sub_ne_zero.mpr hz1))) hW1)
  have heq : -(α * (z - 1) ^ 2 *
      (W (lvParamExp a b (z, H)) /
        (lvParamExp a b (z, H) * (1 + W (lvParamExp a b (z, H)))) *
        (-b * lvParamExp a b (z, H)))) /
      (α * (z - 1) ^ 2 * (1 + W (lvParamExp a b (z, H)))) ^ 2 =
      lvParamIntegrandDerivH W α a b z H := by
    dsimp [lvParamIntegrandDerivH]
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hexp_ne : lvParamExp a b (z, H) ≠ 0 := he_mem.2.ne
    field_simp [hα, hz1', hexp_ne, hW1]
  rwa [heq] at hd

private theorem hasFDerivAt_lvParamIntegral {W : ℝ → ℝ} (hW : IsLVBranch W)
    {α a b x₀ x₁ H₀ : ℝ} (hα : α ≠ 0)
    (hz : ∀ z ∈ uIcc x₀ x₁, 0 < z ∧ z ≠ 1 ∧ a * (z - Real.log z) - b * H₀ < -1) :
    ∃ D₂ : ℝ, HasFDerivAt
      (fun p : ℝ × ℝ ↦ -(∫ z in x₀..p.1, lvParamIntegrand W α a b z p.2))
      (-(lvParamIntegrand W α a b x₁ H₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        D₂ • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (x₁, H₀) := by
  let S : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 ≠ 1 ∧ a * (p.1 - Real.log p.1) - b * p.2 < -1}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]; intro p ⟨hp0, hp1, hplt⟩
    have hlog : ContinuousAt (fun q : ℝ × ℝ ↦ Real.log q.1) p :=
      ContinuousAt.comp (g := Real.log) (f := Prod.fst) (Real.continuousAt_log hp0.ne')
        continuousAt_fst
    have hcont : ContinuousAt (fun q : ℝ × ℝ ↦ a * (q.1 - Real.log q.1) - b * q.2) p :=
      ((continuousAt_fst.sub hlog).const_mul a).sub (continuousAt_snd.const_mul b)
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hp0),
      continuousAt_fst.eventually (isOpen_ne.mem_nhds hp1),
      hcont.eventually (gt_mem_nhds hplt)] with q hq0 hq1 hqlt
    exact ⟨hq0, hq1, hqlt⟩
  obtain ⟨Uz, Uc, hUz, hUc, hsub_Uz, hsub_Uc, hprod_S⟩ :=
    generalized_tube_lemma isCompact_uIcc (isCompact_singleton (x := H₀)) hS_open
      (by rintro ⟨z, _⟩ ⟨hz_m, rfl⟩; exact hz z hz_m)
  have hH₀ : H₀ ∈ Uc := hsub_Uc (mem_singleton H₀)
  have hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lvParamIntegrand W α a b p.1 p.2) (Uz ×ˢ Uc) :=
    fun p hp ↦ (continuousAt_lvParamIntegrand hW hα (hprod_S hp).1
      (hprod_S hp).2.1 (hprod_S hp).2.2).continuousWithinAt
  have hg'_cont :
      ContinuousOn (fun p : ℝ × ℝ ↦ lvParamIntegrandDerivH W α a b p.1 p.2) (Uz ×ˢ Uc) := by
    intro p hp; rcases hprod_S hp with ⟨hp0, hp1, hplt⟩
    rcases continuousAt_lvParamW hW hp0 hplt with ⟨hW1, hWc⟩
    exact ((continuousAt_const.mul hWc).div
      ((continuousAt_const.mul ((continuousAt_fst.sub continuousAt_const).pow 2)).mul
        ((continuousAt_const.add hWc).pow 3))
      (mul_ne_zero (mul_ne_zero hα (pow_ne_zero 2 (sub_ne_zero.mpr hp1)))
        (pow_ne_zero 3 hW1))).continuousWithinAt
  obtain ⟨δ, hδ_pos, hball_Uc⟩ := Metric.isOpen_iff.mp hUc H₀ hH₀
  set s := Icc (H₀ - δ / 2) (H₀ + δ / 2)
  have hs_nhds : s ∈ 𝓝 H₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hs_Uc : s ⊆ Uc := fun c hc ↦ hball_Uc (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
    (hg'_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn
      fun q hq ↦ ⟨hsub_Uz hq.2, hs_Uc hq.1⟩)
  have hint_g : ∀ c ∈ Uc,
      IntervalIntegrable (fun z ↦ lvParamIntegrand W α a b z c) volume x₀ x₁ := fun c hc ↦
    (hg_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun z hz_m ↦ ⟨hsub_Uz hz_m, hc⟩).intervalIntegrable
  have hint_g' :
      IntervalIntegrable (fun z ↦ lvParamIntegrandDerivH W α a b z H₀) volume x₀ x₁ :=
    (hg'_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun z hz_m ↦ ⟨hsub_Uz hz_m, hH₀⟩).intervalIntegrable
  have hd₂ : HasDerivAt (fun c ↦ ∫ z in x₀..x₁, lvParamIntegrand W α a b z c)
      (∫ z in x₀..x₁, lvParamIntegrandDerivH W α a b z H₀) H₀ := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun c z ↦ lvParamIntegrand W α a b z c)
      (F' := fun c z ↦ lvParamIntegrandDerivH W α a b z c)
      (bound := fun _ ↦ C) hs_nhds ?_ (hint_g H₀ hH₀)
      (intervalIntegrable_iff.mp hint_g').aestronglyMeasurable ?_
      (intervalIntegrable_const (μ := volume)) ?_).2
    · filter_upwards [hUc.mem_nhds hH₀] with c hc
      exact (intervalIntegrable_iff.mp (hint_g c hc)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun z hz_m c hc ↦ hC (c, z) ⟨hc, uIoc_subset_uIcc hz_m⟩
    · exact Filter.Eventually.of_forall fun z hz_m c hc ↦ by
        have hp : (z, c) ∈ S := hprod_S ⟨hsub_Uz (uIoc_subset_uIcc hz_m), hs_Uc hc⟩
        exact hasDerivAt_lvParamIntegrand_H hW hα hp.2.1 hp.2.2
  exact ⟨_, (hasFDerivAt_intervalIntegral_snd hUz hUc hsub_Uz hH₀ hg_cont hd₂).neg⟩

private theorem isLiftingSolutionAt_lvLiftU_branch {W : ℝ → ℝ} (hW : IsLVBranch W)
    {α u₀ t u v : ℝ} (hα : 0 < α) (hu0 : 0 < u) (hu1 : u ≠ 1) (hv0 : 0 < v) (hv1 : v ≠ 1)
    (hWv : W ((-v) * Real.exp (-v)) = -v)
    (hz : ∀ z ∈ uIcc u₀ u, 0 < z ∧ z ≠ 1 ∧ 1 + α * (z - Real.log z) < lvEnergy α u v) :
    IsLiftingSolutionAt lvOmegaU (lvOmegaV α)
      (fun x _ ↦ lvZetaU α x) (fun _ _ ↦ 0) (lvLiftU W α u₀) t u v := by
  have hz' : ∀ z ∈ uIcc u₀ u,
      0 < z ∧ z ≠ 1 ∧ α * (z - Real.log z) - (-1) * sepInternalEnergy (lvSu α) lvSv u v < -1 := by
    intro z hz_m; rcases hz z hz_m with ⟨hz0, hz1, hlt⟩
    rw [sepInternalEnergy_lv_eq_neg_lvEnergy]; exact ⟨hz0, hz1, by linarith⟩
  obtain ⟨D₂, hΦ⟩ := hasFDerivAt_lvParamIntegral hW hα.ne' hz'
  have hξ : lvLiftU W α u₀ = fun _ x y ↦ -(∫ z in u₀..x,
      lvParamIntegrand W α α (-1) z (sepInternalEnergy (lvSu α) lvSv x y)) := by
    ext _ x y
    simp only [lvLiftU_apply, lvParamIntegrand, lvParamExp, sepInternalEnergy_lv_eq_neg_lvEnergy]
    congr 2; ext z; ring_nf
  rw [lvOmegaU_eq_sepOmegaU_fun, lvOmegaV_eq_sepOmegaV_fun, hξ]
  simp_rw [lvZetaU_eq_sepZetaU]
  apply isLiftingSolutionAt_sepGeneratorU_unit_h_of_comp (g_v := lvGv)
    (Φ := fun x c ↦ -(∫ z in u₀..x, lvParamIntegrand W α α (-1) z c))
    (hasDerivAt_lvFu u) (hasDerivAt_lvFv α u) (hasDerivAt_lvGu v)
    (by simp [hu0.ne']) (by simp [hα.ne', sub_ne_zero.mpr hu1])
    (by simp [sub_ne_zero.mpr hv1.symm]) (by simp [hv0.ne'])
    (hasDerivAt_lvSu hu0.ne') (hasDerivAt_lvSv hv0.ne') hΦ
  have hL10 : (-(lvParamIntegrand W α α (-1) u (sepInternalEnergy (lvSu α) lvSv u v) •
      ContinuousLinearMap.fst ℝ ℝ ℝ + D₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (1, 0) =
      -lvParamIntegrand W α α (-1) u (sepInternalEnergy (lvSu α) lvSv u v) := by simp
  rw [hL10]
  simp only [lvParamIntegrand, lvParamExp, sepInternalEnergy_lv_eq_neg_lvEnergy,
    sepOmegaU_apply, lvFu_apply, lvGu_apply, lvFv_apply]
  have hexp : α * (u - Real.log u) - (-1) * -lvEnergy α u v = Real.log v - v := by
    rw [lvEnergy_apply]; ring
  rw [hexp, ← lvNegMulExpNegEq hv0, hWv, show (1 : ℝ) + -v = 1 - v by ring]
  have hv1' : 1 - v ≠ 0 := sub_ne_zero.mpr hv1.symm
  have hu1' : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  field_simp [hα.ne', hu1', hv1']

private theorem isLiftingSolutionAt_lvLiftV_branch {W : ℝ → ℝ} (hW : IsLVBranch W)
    {α v₀ t u v : ℝ} (hα : 0 < α) (hu0 : 0 < u) (hu1 : u ≠ 1) (hv0 : 0 < v) (hv1 : v ≠ 1)
    (hWu : W ((-u) * Real.exp (-u)) = -u)
    (hz : ∀ z ∈ uIcc v₀ v, 0 < z ∧ z ≠ 1 ∧ α + (z - Real.log z) < lvEnergy α u v) :
    IsLiftingSolutionAt lvOmegaU (lvOmegaV α)
      (fun _ _ ↦ 0) (fun _ y ↦ lvZetaV y) (lvLiftV W α v₀) t u v := by
  have hz' : ∀ z ∈ uIcc v₀ v, 0 < z ∧ z ≠ 1 ∧
      (1 / α) * (z - Real.log z) - (-(1 / α)) * sepInternalEnergy (lvSu α) lvSv u v < -1 := by
    intro z hz_m; rcases hz z hz_m with ⟨hz0, hz1, hlt⟩; refine ⟨hz0, hz1, ?_⟩
    rw [sepInternalEnergy_lv_eq_neg_lvEnergy]
    have hdiv : (z - Real.log z - lvEnergy α u v) / α < (-α) / α :=
      div_lt_div_of_pos_right (by linarith) hα
    rw [neg_div, div_self hα.ne'] at hdiv
    linarith [show (1 / α) * (z - Real.log z) - (-(1 / α)) * -lvEnergy α u v =
      (z - Real.log z - lvEnergy α u v) / α by ring]
  obtain ⟨D₂, hΨ⟩ := hasFDerivAt_lvParamIntegral hW hα.ne' hz'
  have hξ : lvLiftV W α v₀ = fun _ x y ↦ -(∫ z in v₀..y,
      lvParamIntegrand W α (1 / α) (-(1 / α)) z (sepInternalEnergy (lvSu α) lvSv x y)) := by
    ext _ x y
    simp only [lvLiftV_apply, lvParamIntegrand, lvParamExp, sepInternalEnergy_lv_eq_neg_lvEnergy]
    congr 2; ext z; ring_nf
  rw [lvOmegaU_eq_sepOmegaU_fun, lvOmegaV_eq_sepOmegaV_fun, hξ]
  simp_rw [lvZetaV_eq_sepZetaV]
  apply isLiftingSolutionAt_sepGeneratorV_unit_h_of_comp (f_v := lvFv α) (g_v := lvGv)
    (Ψ := fun y c ↦ -(∫ z in v₀..y, lvParamIntegrand W α (1 / α) (-(1 / α)) z c))
    (hasDerivAt_lvFu u) (hasDerivAt_lvGu v)
    (by simp [hu0.ne']) (by simp [sub_ne_zero.mpr hv1.symm]) (by simp [hv0.ne'])
    (hasDerivAt_lvSu hu0.ne') (hasDerivAt_lvSv hv0.ne') hΨ
  have hL10 : (-(lvParamIntegrand W α (1 / α) (-(1 / α)) v (sepInternalEnergy (lvSu α) lvSv u v) •
      ContinuousLinearMap.fst ℝ ℝ ℝ + D₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (1, 0) =
      -lvParamIntegrand W α (1 / α) (-(1 / α)) v (sepInternalEnergy (lvSu α) lvSv u v) := by simp
  rw [hL10]
  simp only [lvParamIntegrand, lvParamExp, sepInternalEnergy_lv_eq_neg_lvEnergy,
    sepOmegaV_apply, lvFv_apply, lvGv_apply, lvGu_apply]
  have hexp : (1 / α) * (v - Real.log v) - (-(1 / α)) * -lvEnergy α u v = Real.log u - u := by
    rw [lvEnergy_apply]; field_simp [hα.ne']; ring
  rw [hexp, ← lvNegMulExpNegEq hu0, hWu, show (1 : ℝ) + -u = 1 - u by ring]
  have hu1' : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
  have hv1' : v - 1 ≠ 0 := sub_ne_zero.mpr hv1
  have hv1'' : 1 - v ≠ 0 := sub_ne_zero.mpr hv1.symm
  field_simp [hα.ne', hu1', hv1', hv1'']; ring

/-- Lifting PDE solution theorem for $X_u^{\mathrm{LV}}$ on $W_0$ ($0 < v < 1$). -/
theorem isLiftingSolutionAt_lvLiftU_lambertW {α u₀ t u v : ℝ}
    (hα : 0 < α) (hu0 : 0 < u) (hu1 : u ≠ 1) (hv0 : 0 < v) (hv1 : v < 1)
    (hz : ∀ z ∈ uIcc u₀ u, 0 < z ∧ z ≠ 1 ∧ 1 + α * (z - Real.log z) < lvEnergy α u v) :
    IsLiftingSolutionAt lvOmegaU (lvOmegaV α)
      (fun x _ ↦ lvZetaU α x) (fun _ _ ↦ 0) (lvLiftU Real.lambertW α u₀) t u v :=
  isLiftingSolutionAt_lvLiftU_branch isLVBranch_lambertW hα hu0 hu1 hv0 hv1.ne
    (Real.lambertW_mul_exp_self (by linarith)) hz

/-- Lifting PDE solution theorem for $X_u^{\mathrm{LV}}$ on $W_{-1}$ ($1 < v$). -/
theorem isLiftingSolutionAt_lvLiftU_lambertWNeg {α u₀ t u v : ℝ}
    (hα : 0 < α) (hu0 : 0 < u) (hu1 : u ≠ 1) (hv1 : 1 < v)
    (hz : ∀ z ∈ uIcc u₀ u, 0 < z ∧ z ≠ 1 ∧ 1 + α * (z - Real.log z) < lvEnergy α u v) :
    IsLiftingSolutionAt lvOmegaU (lvOmegaV α)
      (fun x _ ↦ lvZetaU α x) (fun _ _ ↦ 0) (lvLiftU Real.lambertWNeg α u₀) t u v :=
  isLiftingSolutionAt_lvLiftU_branch isLVBranch_lambertWNeg hα hu0 hu1 (by linarith) hv1.ne'
    (Real.lambertWNeg_mul_exp_self (by linarith)) hz

/-- Lifting PDE solution theorem for $X_v^{\mathrm{LV}}$ on $W_0$ ($0 < u < 1$). -/
theorem isLiftingSolutionAt_lvLiftV_lambertW {α v₀ t u v : ℝ}
    (hα : 0 < α) (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v ≠ 1)
    (hz : ∀ z ∈ uIcc v₀ v, 0 < z ∧ z ≠ 1 ∧ α + (z - Real.log z) < lvEnergy α u v) :
    IsLiftingSolutionAt lvOmegaU (lvOmegaV α)
      (fun _ _ ↦ 0) (fun _ y ↦ lvZetaV y) (lvLiftV Real.lambertW α v₀) t u v :=
  isLiftingSolutionAt_lvLiftV_branch isLVBranch_lambertW hα hu0 hu1.ne hv0 hv1
    (Real.lambertW_mul_exp_self (by linarith)) hz

/-- Lifting PDE solution theorem for $X_v^{\mathrm{LV}}$ on $W_{-1}$ ($1 < u$). -/
theorem isLiftingSolutionAt_lvLiftV_lambertWNeg {α v₀ t u v : ℝ}
    (hα : 0 < α) (hu1 : 1 < u) (hv0 : 0 < v) (hv1 : v ≠ 1)
    (hz : ∀ z ∈ uIcc v₀ v, 0 < z ∧ z ≠ 1 ∧ α + (z - Real.log z) < lvEnergy α u v) :
    IsLiftingSolutionAt lvOmegaU (lvOmegaV α)
      (fun _ _ ↦ 0) (fun _ y ↦ lvZetaV y) (lvLiftV Real.lambertWNeg α v₀) t u v :=
  isLiftingSolutionAt_lvLiftV_branch isLVBranch_lambertWNeg hα (by linarith) hu1.ne' hv0 hv1
    (Real.lambertWNeg_mul_exp_self (by linarith)) hz

/-- Time-domain Lie point symmetry theorem for $X_u^{\mathrm{LV}}$ on $W_0$ ($0 < v < 1$). -/
theorem isTimeDomainSymmetryAt_lvLiftU_lambertW {α u₀ t u v : ℝ}
    (hα : 0 < α) (hu0 : 0 < u) (hu1 : u ≠ 1) (hv0 : 0 < v) (hv1 : v < 1)
    (hz : ∀ z ∈ uIcc u₀ u, 0 < z ∧ z ≠ 1 ∧ 1 + α * (z - Real.log z) < lvEnergy α u v) :
    IsTimeDomainSymmetryAt lvOmegaU (lvOmegaV α)
      (lvLiftU Real.lambertW α u₀) (fun _ x _ ↦ lvZetaU α x) (fun _ _ _ ↦ 0) t u v :=
  (isTimeDomainSymmetryAt_lifted_iff_isLiftingSolutionAt (lvOmegaU_ne_zero hu0.ne' hv1.ne)
    (isPhasePlaneSymmetryAt_lvGeneratorU hα.ne' hu1)).mpr
    (isLiftingSolutionAt_lvLiftU_lambertW hα hu0 hu1 hv0 hv1 hz)

/-- Time-domain Lie point symmetry theorem for $X_u^{\mathrm{LV}}$ on $W_{-1}$ ($1 < v$). -/
theorem isTimeDomainSymmetryAt_lvLiftU_lambertWNeg {α u₀ t u v : ℝ}
    (hα : 0 < α) (hu0 : 0 < u) (hu1 : u ≠ 1) (hv1 : 1 < v)
    (hz : ∀ z ∈ uIcc u₀ u, 0 < z ∧ z ≠ 1 ∧ 1 + α * (z - Real.log z) < lvEnergy α u v) :
    IsTimeDomainSymmetryAt lvOmegaU (lvOmegaV α)
      (lvLiftU Real.lambertWNeg α u₀) (fun _ x _ ↦ lvZetaU α x) (fun _ _ _ ↦ 0) t u v :=
  (isTimeDomainSymmetryAt_lifted_iff_isLiftingSolutionAt (lvOmegaU_ne_zero hu0.ne' hv1.ne')
    (isPhasePlaneSymmetryAt_lvGeneratorU hα.ne' hu1)).mpr
    (isLiftingSolutionAt_lvLiftU_lambertWNeg hα hu0 hu1 hv1 hz)

/-- Time-domain Lie point symmetry theorem for $X_v^{\mathrm{LV}}$ on $W_0$ ($0 < u < 1$). -/
theorem isTimeDomainSymmetryAt_lvLiftV_lambertW {α v₀ t u v : ℝ}
    (hα : 0 < α) (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v ≠ 1)
    (hz : ∀ z ∈ uIcc v₀ v, 0 < z ∧ z ≠ 1 ∧ α + (z - Real.log z) < lvEnergy α u v) :
    IsTimeDomainSymmetryAt lvOmegaU (lvOmegaV α)
      (lvLiftV Real.lambertW α v₀) (fun _ _ _ ↦ 0) (fun _ _ y ↦ lvZetaV y) t u v :=
  (isTimeDomainSymmetryAt_lifted_iff_isLiftingSolutionAt (lvOmegaU_ne_zero hu0.ne' hv1)
    (isPhasePlaneSymmetryAt_lvGeneratorV hv1)).mpr
    (isLiftingSolutionAt_lvLiftV_lambertW hα hu0 hu1 hv0 hv1 hz)

/-- Time-domain Lie point symmetry theorem for $X_v^{\mathrm{LV}}$ on $W_{-1}$ ($1 < u$). -/
theorem isTimeDomainSymmetryAt_lvLiftV_lambertWNeg {α v₀ t u v : ℝ}
    (hα : 0 < α) (hu1 : 1 < u) (hv0 : 0 < v) (hv1 : v ≠ 1)
    (hz : ∀ z ∈ uIcc v₀ v, 0 < z ∧ z ≠ 1 ∧ α + (z - Real.log z) < lvEnergy α u v) :
    IsTimeDomainSymmetryAt lvOmegaU (lvOmegaV α)
      (lvLiftV Real.lambertWNeg α v₀) (fun _ _ _ ↦ 0) (fun _ _ y ↦ lvZetaV y) t u v :=
  (isTimeDomainSymmetryAt_lifted_iff_isLiftingSolutionAt (lvOmegaU_ne_zero (by linarith) hv1)
    (isPhasePlaneSymmetryAt_lvGeneratorV hv1)).mpr
    (isLiftingSolutionAt_lvLiftV_lambertWNeg hα hu1 hv0 hv1 hz)

/-! ### 2. Concrete Non-Vacuity Witnesses -/

/-- Concrete witness ($\alpha = 1$, $\varepsilon = 1/2$) instantiating both Lambert $W$ branches for
phase-plane energy shifts, extrema widening, and non-zero time-domain symmetry lifts
$X_u^{\mathrm{LV}}$ and $X_v^{\mathrm{LV}}$ with $u_0 = 3/2 \neq 2$. -/
theorem fig2_lv_symmetry_witness (t : ℝ) :
    lvEnergy 1 (lvFlowU Real.lambertWNeg 1 (1 / 2) (2, 2)).1
        (lvFlowU Real.lambertWNeg 1 (1 / 2) (2, 2)).2 = lvEnergy 1 2 2 + 1 / 2 ∧
      lvUMin 1 (lvEnergy 1 2 2 + 1 / 2) < lvUMin 1 (lvEnergy 1 2 2) ∧
      lvUMax 1 (lvEnergy 1 2 2) < lvUMax 1 (lvEnergy 1 2 2 + 1 / 2) ∧
      IsTimeDomainSymmetryAt lvOmegaU (lvOmegaV 1)
        (lvLiftU Real.lambertW 1 (3 / 2)) (fun _ x _ ↦ lvZetaU 1 x) (fun _ _ _ ↦ 0)
        t 2 (1 / 2) ∧
      IsTimeDomainSymmetryAt lvOmegaU (lvOmegaV 1)
        (lvLiftU Real.lambertWNeg 1 (3 / 2)) (fun _ x _ ↦ lvZetaU 1 x) (fun _ _ _ ↦ 0)
        t 2 2 ∧
      IsTimeDomainSymmetryAt lvOmegaU (lvOmegaV 1)
        (lvLiftV Real.lambertW 1 (3 / 2)) (fun _ _ _ ↦ 0) (fun _ _ y ↦ lvZetaV y)
        t (1 / 2) 2 ∧
      IsTimeDomainSymmetryAt lvOmegaU (lvOmegaV 1)
        (lvLiftV Real.lambertWNeg 1 (3 / 2)) (fun _ _ _ ↦ 0) (fun _ _ y ↦ lvZetaV y)
        t 2 2 ∧
      lvLiftU Real.lambertW 1 (3 / 2) t 2 (1 / 2) < 0 := by
  have hα : (0 : ℝ) < 1 := zero_lt_one
  have hsu2 : (1 : ℝ) ≤ lvSu 1 2 + 1 / 2 := by
    rw [lvSu_apply, one_mul]; linarith [lvOneLtSubLogOfNeOne (by norm_num : (0 : ℝ) < 2)
      (by norm_num)]
  have hE22 : 1 + (1 : ℝ) ≤ lvEnergy 1 2 2 := one_add_le_lvEnergy hα (by norm_num) (by norm_num)
  have hz_v : ∀ {v : ℝ}, 0 < v → v ≠ 1 → ∀ z ∈ uIcc (3 / 2 : ℝ) 2,
      0 < z ∧ z ≠ 1 ∧ 1 + 1 * (z - Real.log z) < lvEnergy 1 2 v := by
    intro v hv0 hv1 z hz; rw [uIcc_of_le (by norm_num : (3 / 2 : ℝ) ≤ 2)] at hz
    have hz_le := lvSubLogMonoOnIci (mem_Ici.mpr (by linarith [hz.1])) (by norm_num) hz.2
    rw [lvEnergy_apply]
    exact ⟨by linarith [hz.1], by linarith [hz.1],
      by linarith [lvOneLtSubLogOfNeOne hv0 hv1]⟩
  have hz_half := hz_v (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hz_two := hz_v (by norm_num : (0 : ℝ) < 2) (by norm_num)
  refine ⟨lvEnergy_lvFlowU_lambertWNeg hα hsu2,
    lvUMin_strictAnti_energy hα hE22 (by linarith),
    lvUMax_strictMono_energy hα hE22 (by linarith),
    isTimeDomainSymmetryAt_lvLiftU_lambertW hα (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hz_half,
    isTimeDomainSymmetryAt_lvLiftU_lambertWNeg hα (by norm_num) (by norm_num)
      (by norm_num) hz_two,
    isTimeDomainSymmetryAt_lvLiftV_lambertW hα (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (fun z hz ↦ by
        rcases hz_half z hz with ⟨hz0, hz1, hlt⟩; rw [lvEnergy_apply] at hlt ⊢
        exact ⟨hz0, hz1, by linarith⟩),
    isTimeDomainSymmetryAt_lvLiftV_lambertWNeg hα (by norm_num) (by norm_num)
      (by norm_num) (fun z hz ↦ by
        rcases hz_two z hz with ⟨hz0, hz1, hlt⟩; exact ⟨hz0, hz1, by linarith⟩), ?_⟩
  rw [lvLiftU_apply, neg_lt_zero]
  have hf_cont : ContinuousOn
      (fun z ↦ lvParamIntegrand Real.lambertW 1 1 1 z (lvEnergy 1 2 (1 / 2)))
      (uIcc (3 / 2 : ℝ) 2) := fun z hz ↦ by
    rcases hz_half z hz with ⟨hz0, hz1, hlt⟩
    exact (ContinuousAt.comp (g := fun p : ℝ × ℝ ↦ lvParamIntegrand Real.lambertW 1 1 1 p.1 p.2)
      (f := fun x ↦ (x, lvEnergy 1 2 (1 / 2)))
      (continuousAt_lvParamIntegrand isLVBranch_lambertW one_ne_zero hz0 hz1 (by linarith))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have hf_ge : ∀ z ∈ Icc (3 / 2 : ℝ) 2,
      (1 : ℝ) ≤ lvParamIntegrand Real.lambertW 1 1 1 z (lvEnergy 1 2 (1 / 2)) := by
    intro z hz
    rcases hz_half z (by rwa [uIcc_of_le (by norm_num : (3 / 2 : ℝ) ≤ 2)]) with ⟨_, hz1, hlt⟩
    set x := lvParamExp 1 1 (z, lvEnergy 1 2 (1 / 2))
    have hx1 : -Real.exp (-1) < x := neg_lt_neg (Real.exp_lt_exp.mpr (by linarith))
    have hW_lt : Real.lambertW x < 0 :=
      (isLVBranch_lambertW.1 x hx1.le (neg_lt_zero.mpr (Real.exp_pos _))).2
    have h1W_pos : 0 < 1 + Real.lambertW x := by linarith [Real.lambertW_neg_one_lt hx1]
    have hsq_pos : 0 < (z - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hz1)
    have hden_le : 1 * (z - 1) ^ 2 * (1 + Real.lambertW x) ≤ 1 := by
      have hsq_le : (z - 1) ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
      nlinarith
    exact (le_div_iff₀ (mul_pos (mul_pos zero_lt_one hsq_pos) h1W_pos)).mpr (by linarith)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (3 / 2 : ℝ) ≤ 2)
    (intervalIntegrable_const (μ := volume)) (hf_cont.intervalIntegrable (μ := volume)) hf_ge
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hhalf : (0 : ℝ) < (2 - 3 / 2) * 1 := by norm_num
  have hmono' : (2 - 3 / 2) * (1 : ℝ) ≤ ∫ z in (3 / 2 : ℝ)..2,
      1 / (1 * (z - 1) ^ 2 *
        (1 + Real.lambertW (-Real.exp (1 * (z - Real.log z) - lvEnergy 1 2 (1 / 2))))) := by
    simpa only [lvParamIntegrand, lvParamExp, one_mul] using hmono
  exact hhalf.trans_le hmono'

end Papers.arxiv_2302_10053
