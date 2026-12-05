module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenzheng Guo, Jing Zhao, "Two-step
   inertial Bregman alternating structure-adapted proximal gradient descent algorithm for
   nonconvex and nonsmooth problems", arXiv:2306.04208 (v1), https://arxiv.org/abs/2306.04208.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_04208.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Structural Consequences of Regular Splitting and TiBASAP Trace Specifications

This module formalizes Remark 3.6 and the iterative trace relations of
Algorithms 1 and 2 of Chenzheng Guo and Jing Zhao
(`arXiv:2306.04208v1`).

## Main declarations

- Remark 3.6 structural consequences: `isBounded_sublevel_of_isCoercive`,
  `mem_partialSubdiffX_objectiveL_iff`, `mem_partialSubdiffY_objectiveL_iff`,
  `partialSubdiff_objectiveL_prod_subset`, `continuousOn_objectiveL_effDom`,
  `tendsto_realObjectiveL_of_tendsto_mem_effDom`.
- Subproblem objectives and Algorithm 1 & 2 iterative trace predicates: `scaledXSubproblemObj`,
  `xSubproblemObj`, `scaledYSubproblemObj`, `ySubproblemObj`, `twoStepExtrapolate`, `prevIterate`,
  `IsTiBASAPTrace`, `IsTiBASAPTrace.objectiveL_hat_le`, `IsTiBASAPTrace.mem_effDom`,
  `IsAdaptiveTiBASAPTrace`, `IsAdaptiveTiBASAPTrace.isTiBASAPTrace`.

## Source correspondence

- `ABPLM.tex`:
  - Algorithm 1 (`\label{alg1}`, eqs. `(3.1)`–`(3.4)`, lines 384–417): `xSubproblemObj`,
    `ySubproblemObj`, `twoStepExtrapolate`, `IsTiBASAPTrace`.
  - Algorithm 2 (`\label{alg2}`, eqs. `(3.5)`–`(3.8)`, lines 490–531, 608):
    `IsAdaptiveTiBASAPTrace`, `IsAdaptiveTiBASAPTrace.isTiBASAPTrace`.
  - Remark 3.6 (`\label{rem31}`, lines 626–632): `isBounded_sublevel_of_isCoercive`,
    `partialSubdiff_objectiveL_prod_subset`, `continuousOn_objectiveL_effDom`,
    `tendsto_realObjectiveL_of_tendsto_mem_effDom`.

## Formalization Notes

In Remark 3.6(iii) (line 631), sequential convergence `L(x_k, y_k) → L(x̄, ȳ)` requires that the
sequence `(x_k, y_k)` lie in `effDom L = effDom Q` (which holds automatically for all Algorithm 1
and Algorithm 2 iterates by `IsTiBASAPTrace.mem_effDom`); outside `effDom Q`, `L` equals `+∞` even
along sequences approaching boundary points of `effDom Q`. See `README.md#formalization-notes` for
Section 3–4 items.
-/

public section

namespace Papers.arxiv_2306_04208

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

/-! ### Remark 3.6 Structural Consequences -/

section Remark36

/-- Every real sublevel set `{x | F x ≤ M}` of a coercive extended-real functional is bounded
(Remark 3.6(i)). -/
theorem isBounded_sublevel_of_isCoercive {E : Type*} [SeminormedAddCommGroup E] {F : E → EReal}
    (hcoer : VariationalAnalysis.IsCoercive F) (M : ℝ) :
    Bornology.IsBounded {x : E | F x ≤ (M : EReal)} := by
  obtain ⟨R, hR⟩ := VariationalAnalysis.isCoercive_iff_forall_exists.1 hcoer (M + 1)
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨max R 0, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  have hge : ((M + 1 : ℝ) : EReal) ≤ F x := hR x ((le_max_left R 0).trans hlt.le)
  have hle : ((M + 1 : ℝ) : EReal) ≤ (M : EReal) := hge.trans hx
  linarith [EReal.coe_le_coe_iff.1 hle]

/-- Partial subdifferential of `objectiveL` in `x` shifts `∂_x Q(x, y)` by `∇f(x)`. -/
theorem mem_partialSubdiffX_objectiveL_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContDiff ℝ 1 f) {x px : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} :
    px ∈ partialSubdiffX (objectiveL f Q g) x y ↔
      px - gradient f x ∈ partialSubdiffX Q x y := by
  have heq : (fun u ↦ objectiveL f Q g (jointPair u y)) =
      fun u ↦ Q (jointPair u y) + ((f u + g y : ℝ) : EReal) := by
    ext u
    rw [objectiveL_jointPair, EReal.coe_add]
    ac_rfl
  have hfg : ContDiff ℝ 1 (fun u ↦ f u + g y) := hf.add contDiff_const
  have hgrad : gradient (fun u ↦ f u + g y) x = gradient f x := by
    have hgAt : HasGradientAt (fun u ↦ f u + g y) (gradient f x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (hf.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt.add_const (g y)
    exact hgAt.gradient
  rw [mem_partialSubdiffX_iff, heq, mem_innerLimitingSubdiff_add_contDiff_iff hfg, hgrad,
    mem_partialSubdiffX_iff]

/-- Partial subdifferential of `objectiveL` in `y` shifts `∂_y Q(x, y)` by `∇g(y)`. -/
theorem mem_partialSubdiffY_objectiveL_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : ContDiff ℝ 1 g) {x : EuclideanSpace ℝ (Fin n)} {y py : EuclideanSpace ℝ (Fin m)} :
    py ∈ partialSubdiffY (objectiveL f Q g) x y ↔
      py - gradient g y ∈ partialSubdiffY Q x y := by
  have heq : (fun v ↦ objectiveL f Q g (jointPair x v)) =
      fun v ↦ Q (jointPair x v) + ((f x + g v : ℝ) : EReal) := by
    ext v
    rw [objectiveL_jointPair, EReal.coe_add]
    ac_rfl
  have hfg : ContDiff ℝ 1 (fun v ↦ f x + g v) := contDiff_const.add hg
  have hgrad : gradient (fun v ↦ f x + g v) y = gradient g y := by
    have hgAt : HasGradientAt (fun v ↦ f x + g v) (gradient g y) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (hg.differentiable one_ne_zero y).hasGradientAt.hasFDerivAt.const_add (f x)
    exact hgAt.gradient
  rw [mem_partialSubdiffY_iff, heq, mem_innerLimitingSubdiff_add_contDiff_iff hfg, hgrad,
    mem_partialSubdiffY_iff]

/-- Partial subdifferential product inclusion `∂_x L(x, y) × ∂_y L(x, y) ⊆ ∂L(x, y)` under
Assumption 3.2(ii) and `C¹` smoothness of `f` and `g` (Remark 3.6(ii)). -/
theorem partialSubdiff_objectiveL_prod_subset {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsub : ∀ x y, jointPair x y ∈ effDom Q →
      ∀ qx ∈ partialSubdiffX Q x y, ∀ qy ∈ partialSubdiffY Q x y,
        jointPair qx qy ∈ VariationalAnalysis.innerLimitingSubdiff Q (jointPair x y))
    {x px : EuclideanSpace ℝ (Fin n)} {y py : EuclideanSpace ℝ (Fin m)}
    (hdom : jointPair x y ∈ effDom Q)
    (hpx : px ∈ partialSubdiffX (objectiveL f Q g) x y)
    (hpy : py ∈ partialSubdiffY (objectiveL f Q g) x y) :
    jointPair px py ∈
      VariationalAnalysis.innerLimitingSubdiff (objectiveL f Q g) (jointPair x y) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
  let p₁ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))).comp
      e.toContinuousLinearMap
  let p₂ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      EuclideanSpace ℝ (Fin m) :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))).comp
      e.toContinuousLinearMap
  let s : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → ℝ :=
    fun z ↦ f (p₁ z) + g (p₂ z)
  have heq : objectiveL f Q g = fun z ↦ Q z + (s z : EReal) := by
    ext z
    change objectiveL f Q g z = Q z + ((f z.fst + g z.snd : ℝ) : EReal)
    rw [objectiveL_def, EReal.coe_add]
    ac_rfl
  have hs_cd : ContDiff ℝ 1 s := (hf.comp p₁.contDiff).add (hg.comp p₂.contDiff)
  have hp₁ : p₁ (jointPair x y) = x := jointPair_fst x y
  have hp₂ : p₂ (jointPair x y) = y := jointPair_snd x y
  have hs_grad : HasGradientAt s (jointPair (gradient f x) (gradient g y)) (jointPair x y) := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hf0 : HasFDerivAt f (innerSL ℝ (gradient f x)) (p₁ (jointPair x y)) := by
      rw [hp₁]
      exact (hf.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt
    have hg0 : HasFDerivAt g (innerSL ℝ (gradient g y)) (p₂ (jointPair x y)) := by
      rw [hp₂]
      exact (hg.differentiable one_ne_zero y).hasGradientAt.hasFDerivAt
    have hf' := hf0.comp (jointPair x y) p₁.hasFDerivAt
    have hg' := hg0.comp (jointPair x y) p₂.hasFDerivAt
    have hadd : HasFDerivAt s
        (((innerSL ℝ (gradient f x)).comp p₁) + ((innerSL ℝ (gradient g y)).comp p₂))
        (jointPair x y) := hf'.add hg'
    convert hadd using 1
    ext v
    have hv : v = jointPair v.fst v.snd := (jointPair_eta v).symm
    conv_lhs => rw [hv]
    change ⟪jointPair (gradient f x) (gradient g y), jointPair v.fst v.snd⟫_ℝ =
      ⟪gradient f x, v.fst⟫_ℝ + ⟪gradient g y, v.snd⟫_ℝ
    rw [inner_jointPair]
  rw [heq, mem_innerLimitingSubdiff_add_contDiff_iff hs_cd, hs_grad.gradient, ← jointPair_sub]
  exact hsub x y hdom _ ((mem_partialSubdiffX_objectiveL_iff hf).1 hpx) _
    ((mem_partialSubdiffY_objectiveL_iff hg).1 hpy)

/-- Under `Q(x, y) = q(x, y) + h(x)`, `(x, y) ∈ effDom Q ↔ x ∈ effDom h`. -/
theorem mem_effDom_Q_iff_fst_of_decomp {n m : ℕ}
    {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
    {q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal}
    (hbot : ∀ x, h x ≠ ⊥)
    (hQeq : ∀ x y, Q (jointPair x y) = (q x y : EReal) + h x)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    jointPair x y ∈ effDom Q ↔ x ∈ effDom h := by
  rw [mem_effDom_iff, mem_effDom_iff, hQeq x y]
  cases hhx : h x with
  | bot => exact absurd hhx (hbot x)
  | top => simp
  | coe r =>
    rw [← EReal.coe_add]
    simp

/-- Continuity of `objectiveL` and `realObjectiveL` on `effDom L = effDom Q` (which is nonempty and
closed) under Assumptions 3.1 and 3.2 (Remark 3.6(iii)). -/
theorem continuousOn_objectiveL_effDom {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ} {ϕ₂ : EuclideanSpace ℝ (Fin m) → ℝ}
    {Lf Lg θ₁ θ₂ η₁ η₂ : ℝ}
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (hA2 : IsRegularCoupledSplitting f Q g) :
    (effDom Q).Nonempty ∧ IsClosed (effDom Q) ∧
      ContinuousOn (realObjectiveL f Q g) (effDom Q) ∧
      ContinuousOn (objectiveL f Q g) (effDom (objectiveL f Q g)) := by
  obtain ⟨hQ_bot, hQ_ne⟩ := isProper_iff_nonempty_effDom.1 hA1.proper_Q
  obtain ⟨q, h, hh_bot, hQeq, hh_cont, hq_cont, _, _⟩ := hA2.exists_decomposition
  have hreal_cont : ContinuousOn (realObjectiveL f Q g) (effDom Q) := by
    have hcongr : Set.EqOn (realObjectiveL f Q g)
        (fun z ↦ f z.fst + (q z.fst z.snd + (h z.fst).toReal) + g z.snd) (effDom Q) := by
      intro z hz
      have hz' : jointPair z.fst z.snd ∈ effDom Q := by simpa using hz
      have hxh : z.fst ∈ effDom h :=
        (mem_effDom_Q_iff_fst_of_decomp hh_bot hQeq z.fst z.snd).1 hz'
      have hQz : Q z = ((q z.fst z.snd + (h z.fst).toReal : ℝ) : EReal) := by
        conv_lhs =>
          rw [← jointPair_eta z, hQeq z.fst z.snd, ← coe_toReal_of_mem_effDom hh_bot hxh]
        rw [← EReal.coe_add]
      rw [realObjectiveL_eq_of_mem_effDom hQ_bot hz, hQz, EReal.toReal_coe]
    refine ContinuousOn.congr ?_ hcongr
    have hf_c : ContinuousOn
        (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦ f z.fst)
        (effDom Q) :=
      (hA1.contDiff_f.continuous.comp continuous_joint_fst).continuousOn
    have hg_c : ContinuousOn
        (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦ g z.snd)
        (effDom Q) :=
      (hA1.contDiff_g.continuous.comp continuous_joint_snd).continuousOn
    have hh_toReal : ContinuousOn (fun x ↦ (h x).toReal) (effDom h) :=
      (continuousOn_effDom_iff_toReal hh_bot).1 hh_cont
    have hh_c : ContinuousOn
        (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦ (h z.fst).toReal)
        (effDom Q) :=
      hh_toReal.comp continuous_joint_fst.continuousOn fun z hz ↦
        (mem_effDom_Q_iff_fst_of_decomp hh_bot hQeq z.fst z.snd).1 (by simpa using hz)
    exact (hf_c.add (hq_cont.add hh_c)).add hg_c
  refine ⟨hQ_ne, hA2.isClosed_effDom_Q, hreal_cont, ?_⟩
  rw [continuousOn_effDom_iff_toReal (objectiveL_ne_bot hQ_bot), effDom_objectiveL_eq hQ_bot]
  simpa only [← realObjectiveL_def] using hreal_cont

/-- Sequential continuity of `realObjectiveL` along sequences inside `effDom Q`
(Remark 3.6(iii)). -/
theorem tendsto_realObjectiveL_of_tendsto_mem_effDom {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ} {ϕ₂ : EuclideanSpace ℝ (Fin m) → ℝ}
    {Lf Lg θ₁ θ₂ η₁ η₂ : ℝ}
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂)
    (hA2 : IsRegularCoupledSplitting f Q g)
    {z : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {zBar : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hmem : ∀ k, z k ∈ effDom Q) (hlim : Tendsto z atTop (𝓝 zBar)) :
    zBar ∈ effDom Q ∧
      Tendsto (fun k ↦ realObjectiveL f Q g (z k)) atTop (𝓝 (realObjectiveL f Q g zBar)) := by
  have hzBar : zBar ∈ effDom Q :=
    hA2.isClosed_effDom_Q.mem_of_tendsto hlim (Eventually.of_forall hmem)
  have hcont := (continuousOn_objectiveL_effDom hA1 hA2).2.2.1
  refine ⟨hzBar, (hcont zBar hzBar).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim,
    Eventually.of_forall hmem⟩)⟩

end Remark36

/-! ### Subproblems and Algorithm 1 & 2 Iterative Trace Specifications -/

section AlgorithmDefs

/-- Scaled `x`-subproblem objective
`Q(x, ŷ) + ⟨∇f(x̂), x⟩ + t * D_{ϕ₁}(x, x̂)` (`t = 1` in eqs. `(3.1)` and `(3.5)`). -/
noncomputable def scaledXSubproblemObj {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (xHat : EuclideanSpace ℝ (Fin n)) (yHat : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  Q (jointPair x yHat) + ((⟪gradient f xHat, x⟫_ℝ + t * bregmanDivergence ϕ₁ x xHat : ℝ) : EReal)

theorem scaledXSubproblemObj_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (xHat : EuclideanSpace ℝ (Fin n)) (yHat : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    scaledXSubproblemObj f Q ϕ₁ t xHat yHat x =
      Q (jointPair x yHat) +
        ((⟪gradient f xHat, x⟫_ℝ + t * bregmanDivergence ϕ₁ x xHat : ℝ) : EReal) := by
  rfl

/-- Unscaled `x`-subproblem objective `Q(x, ŷ_k) + ⟨∇f(x̂_k), x⟩ + D_{ϕ₁}(x, x̂_k)`
(eq. `(3.1)`). -/
noncomputable def xSubproblemObj {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) (yHat : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  Q (jointPair x yHat) + ((⟪gradient f xHat, x⟫_ℝ + bregmanDivergence ϕ₁ x xHat : ℝ) : EReal)

theorem xSubproblemObj_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) (yHat : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    xSubproblemObj f Q ϕ₁ xHat yHat x =
      Q (jointPair x yHat) +
        ((⟪gradient f xHat, x⟫_ℝ + bregmanDivergence ϕ₁ x xHat : ℝ) : EReal) := by
  rfl

@[simp]
theorem scaledXSubproblemObj_one {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) (yHat : EuclideanSpace ℝ (Fin m)) :
    scaledXSubproblemObj f Q ϕ₁ 1 xHat yHat = xSubproblemObj f Q ϕ₁ xHat yHat := by
  ext x
  rw [scaledXSubproblemObj_def, xSubproblemObj_def, one_mul]

/-- Scaled `y`-subproblem objective
`Q(x_{k+1}, y) + ⟨∇g(ŷ), y⟩ + t * D_{ϕ₂}(y, ŷ)` (`t = 1` in eqs. `(3.1)` and `(3.5)`). -/
noncomputable def scaledYSubproblemObj {n m : ℕ}
    (Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (ϕ₂ : EuclideanSpace ℝ (Fin m) → ℝ)
    (t : ℝ) (xNext : EuclideanSpace ℝ (Fin n)) (yHat : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) : EReal :=
  Q (jointPair xNext y) + ((⟪gradient g yHat, y⟫_ℝ + t * bregmanDivergence ϕ₂ y yHat : ℝ) : EReal)

theorem scaledYSubproblemObj_def {n m : ℕ}
    (Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (ϕ₂ : EuclideanSpace ℝ (Fin m) → ℝ)
    (t : ℝ) (xNext : EuclideanSpace ℝ (Fin n)) (yHat : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) :
    scaledYSubproblemObj Q g ϕ₂ t xNext yHat y =
      Q (jointPair xNext y) +
        ((⟪gradient g yHat, y⟫_ℝ + t * bregmanDivergence ϕ₂ y yHat : ℝ) : EReal) := by
  rfl

/-- Unscaled `y`-subproblem objective `Q(x_{k+1}, y) + ⟨∇g(ŷ_k), y⟩ + D_{ϕ₂}(y, ŷ_k)`
(eq. `(3.1)`). -/
noncomputable def ySubproblemObj {n m : ℕ}
    (Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (ϕ₂ : EuclideanSpace ℝ (Fin m) → ℝ)
    (xNext : EuclideanSpace ℝ (Fin n)) (yHat : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) : EReal :=
  Q (jointPair xNext y) + ((⟪gradient g yHat, y⟫_ℝ + bregmanDivergence ϕ₂ y yHat : ℝ) : EReal)

theorem ySubproblemObj_def {n m : ℕ}
    (Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (ϕ₂ : EuclideanSpace ℝ (Fin m) → ℝ)
    (xNext : EuclideanSpace ℝ (Fin n)) (yHat : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) :
    ySubproblemObj Q g ϕ₂ xNext yHat y =
      Q (jointPair xNext y) +
        ((⟪gradient g yHat, y⟫_ℝ + bregmanDivergence ϕ₂ y yHat : ℝ) : EReal) := by
  rfl

@[simp]
theorem scaledYSubproblemObj_one {n m : ℕ}
    (Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (ϕ₂ : EuclideanSpace ℝ (Fin m) → ℝ)
    (xNext : EuclideanSpace ℝ (Fin n)) (yHat : EuclideanSpace ℝ (Fin m)) :
    scaledYSubproblemObj Q g ϕ₂ 1 xNext yHat = ySubproblemObj Q g ϕ₂ xNext yHat := by
  ext y
  rw [scaledYSubproblemObj_def, ySubproblemObj_def, one_mul]

/-- Two-step inertial extrapolation point `w_{k+1} = w_next + α * (w_next - w_curr) + β * (w_curr -
w_prev)` (eqs. `(3.2)` and `(3.6)`). -/
noncomputable def twoStepExtrapolate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α β : ℝ) (wNext wCurr wPrev : E) : E :=
  wNext + α • (wNext - wCurr) + β • (wCurr - wPrev)

theorem twoStepExtrapolate_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α β : ℝ) (wNext wCurr wPrev : E) :
    twoStepExtrapolate α β wNext wCurr wPrev =
      wNext + α • (wNext - wCurr) + β • (wCurr - wPrev) := by
  rfl

/-- Lagged iterate lookup `(x_{k-1}, y_{k-1})` returning `wPrev` at `k = 0` and `w (k - 1)` for
`k ≥ 1`. -/
def prevIterate {E : Type*} (wPrev : E) (w : ℕ → E) : ℕ → E
  | 0 => wPrev
  | k + 1 => w k

@[simp]
theorem prevIterate_zero {E : Type*} (wPrev : E) (w : ℕ → E) :
    prevIterate wPrev w 0 = wPrev := by
  rfl

@[simp]
theorem prevIterate_succ {E : Type*} (wPrev : E) (w : ℕ → E) (k : ℕ) :
    prevIterate wPrev w (k + 1) = w k := by
  rfl

/-- Iterative trajectory predicate for **Algorithm 1 (TiBASAP)** (`\label{alg1}`, eqs.
`(3.1)`–`(3.4)`), initialized at `(x_0, y_0) ∈ effDom Q` with `(x̂_0, ŷ_0) = (x_0, y_0)` and
history point `(x_{-1}, y_{-1}) = (xPrev, yPrev)`. -/
structure IsTiBASAPTrace {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ϕ₂ : EuclideanSpace ℝ (Fin m) → ℝ)
    (xPrev : EuclideanSpace ℝ (Fin n)) (yPrev : EuclideanSpace ℝ (Fin m))
    (α β : ℕ → ℝ) (αMax βMax : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (y : ℕ → EuclideanSpace ℝ (Fin m))
    (xHat : ℕ → EuclideanSpace ℝ (Fin n)) (yHat : ℕ → EuclideanSpace ℝ (Fin m)) : Prop where
  /-- Feasible initialization `(x_0, y_0) ∈ dom Q = dom L`. -/
  init_mem_effDom : jointPair (x 0) (y 0) ∈ effDom Q
  /-- Initialization `x̂_0 = x_0`. -/
  init_xHat : xHat 0 = x 0
  /-- Initialization `ŷ_0 = y_0`. -/
  init_yHat : yHat 0 = y 0
  /-- Inertial bound `α_k ∈ [0, α_max]`. -/
  mem_Icc_α : ∀ k, α k ∈ Set.Icc 0 αMax
  /-- Inertial bound `β_k ∈ [0, β_max]`. -/
  mem_Icc_β : ∀ k, β k ∈ Set.Icc 0 βMax
  /-- Stability condition `α_max + β_max < 1`. -/
  sum_max_lt_one : αMax + βMax < 1
  /-- Step 1 (`x`-subproblem, eq. `(3.1)`): `x_{k+1}` minimizes `xSubproblemObj` globally. -/
  isMin_x : ∀ k, IsMinOn (xSubproblemObj f Q ϕ₁ (xHat k) (yHat k)) Set.univ (x (k + 1))
  /-- Step 1 (`y`-subproblem, eq. `(3.1)`): `y_{k+1}` minimizes `ySubproblemObj` globally. -/
  isMin_y : ∀ k, IsMinOn (ySubproblemObj Q g ϕ₂ (x (k + 1)) (yHat k)) Set.univ (y (k + 1))
  /-- Steps 2 & 3 (two-step inertial extrapolation and monotone acceptance, eqs.
  `(3.2)`–`(3.4)`). -/
  step_hat : ∀ k,
    let u := twoStepExtrapolate (α k) (β k) (x (k + 1)) (x k) (prevIterate xPrev x k)
    let v := twoStepExtrapolate (α k) (β k) (y (k + 1)) (y k) (prevIterate yPrev y k)
    if objectiveL f Q g (jointPair u v) ≤
        objectiveL f Q g (jointPair (x (k + 1)) (y (k + 1))) then
      xHat (k + 1) = u ∧ yHat (k + 1) = v
    else
      xHat (k + 1) = x (k + 1) ∧ yHat (k + 1) = y (k + 1)

/-- Monotone acceptance inequality `L(x̂_k, ŷ_k) ≤ L(x_k, y_k)` for all `k ∈ ℕ`. -/
theorem IsTiBASAPTrace.objectiveL_hat_le {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ} {ϕ₂ : EuclideanSpace ℝ (Fin m) → ℝ}
    {xPrev : EuclideanSpace ℝ (Fin n)} {yPrev : EuclideanSpace ℝ (Fin m)}
    {α β : ℕ → ℝ} {αMax βMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin m)}
    {xHat : ℕ → EuclideanSpace ℝ (Fin n)} {yHat : ℕ → EuclideanSpace ℝ (Fin m)}
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat) (k : ℕ) :
    objectiveL f Q g (jointPair (xHat k) (yHat k)) ≤
      objectiveL f Q g (jointPair (x k) (y k)) := by
  cases k with
  | zero => rw [htr.init_xHat, htr.init_yHat]
  | succ k =>
    have hstep := htr.step_hat k
    dsimp only at hstep
    split_ifs at hstep with hle
    · rcases hstep with ⟨hx, hy⟩
      rwa [hx, hy]
    · rcases hstep with ⟨hx, hy⟩
      rw [hx, hy]

/-- Every iterate `(x_k, y_k)`, `(x̂_k, ŷ_k)`, and intermediate pair `(x_{k+1}, ŷ_k)` of an
Algorithm 1 trace remains inside `effDom Q` when `Q` never takes `⊥`. -/
theorem IsTiBASAPTrace.mem_effDom {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ} {ϕ₂ : EuclideanSpace ℝ (Fin m) → ℝ}
    {xPrev : EuclideanSpace ℝ (Fin n)} {yPrev : EuclideanSpace ℝ (Fin m)}
    {α β : ℕ → ℝ} {αMax βMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin m)}
    {xHat : ℕ → EuclideanSpace ℝ (Fin n)} {yHat : ℕ → EuclideanSpace ℝ (Fin m)}
    (hQ_bot : ∀ z, Q z ≠ ⊥)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat) :
    ∀ k, jointPair (x k) (y k) ∈ effDom Q ∧
      jointPair (xHat k) (yHat k) ∈ effDom Q ∧
      jointPair (x (k + 1)) (yHat k) ∈ effDom Q := by
  have hstep_dom : ∀ k, jointPair (xHat k) (yHat k) ∈ effDom Q →
      jointPair (x (k + 1)) (yHat k) ∈ effDom Q ∧
        jointPair (x (k + 1)) (y (k + 1)) ∈ effDom Q ∧
        jointPair (xHat (k + 1)) (yHat (k + 1)) ∈ effDom Q := by
    intro k hhat
    have hx_le := htr.isMin_x k (Set.mem_univ (xHat k))
    have hx_top : xSubproblemObj f Q ϕ₁ (xHat k) (yHat k) (xHat k) ≠ ⊤ := by
      rw [xSubproblemObj_def]
      exact EReal.add_ne_top (mem_effDom_iff.1 hhat) (EReal.coe_ne_top _)
    have hx_next_top : xSubproblemObj f Q ϕ₁ (xHat k) (yHat k) (x (k + 1)) ≠ ⊤ :=
      ne_top_of_le_ne_top hx_top hx_le
    have hxyHat : jointPair (x (k + 1)) (yHat k) ∈ effDom Q := by
      rw [mem_effDom_iff]
      intro htop
      rw [xSubproblemObj_def, htop, EReal.top_add_coe] at hx_next_top
      exact hx_next_top rfl
    have hy_le := htr.isMin_y k (Set.mem_univ (yHat k))
    have hy_top : ySubproblemObj Q g ϕ₂ (x (k + 1)) (yHat k) (yHat k) ≠ ⊤ := by
      rw [ySubproblemObj_def]
      exact EReal.add_ne_top (mem_effDom_iff.1 hxyHat) (EReal.coe_ne_top _)
    have hy_next_top : ySubproblemObj Q g ϕ₂ (x (k + 1)) (yHat k) (y (k + 1)) ≠ ⊤ :=
      ne_top_of_le_ne_top hy_top hy_le
    have hxyNext : jointPair (x (k + 1)) (y (k + 1)) ∈ effDom Q := by
      rw [mem_effDom_iff]
      intro htop
      rw [ySubproblemObj_def, htop, EReal.top_add_coe] at hy_next_top
      exact hy_next_top rfl
    have hL_next : jointPair (x (k + 1)) (y (k + 1)) ∈ effDom (objectiveL f Q g) := by
      rwa [effDom_objectiveL_eq hQ_bot]
    have hL_hat : jointPair (xHat (k + 1)) (yHat (k + 1)) ∈ effDom (objectiveL f Q g) :=
      mem_effDom_iff.2 (ne_top_of_le_ne_top (mem_effDom_iff.1 hL_next)
        (htr.objectiveL_hat_le (k + 1)))
    rw [effDom_objectiveL_eq hQ_bot] at hL_hat
    exact ⟨hxyHat, hxyNext, hL_hat⟩
  intro k
  induction k with
  | zero =>
    have hhat0 : jointPair (xHat 0) (yHat 0) ∈ effDom Q := by
      rw [htr.init_xHat, htr.init_yHat]
      exact htr.init_mem_effDom
    exact ⟨htr.init_mem_effDom, hhat0, (hstep_dom 0 hhat0).1⟩
  | succ k ih =>
    obtain ⟨_, hxy1, hhat1⟩ := hstep_dom k ih.2.1
    exact ⟨hxy1, hhat1, (hstep_dom (k + 1) hhat1).1⟩

/-- Iterative trajectory predicate for **Algorithm 2 (Adaptive TiBASAP)** (`\label{alg2}`, eqs.
`(3.5)`–`(3.8)`). -/
structure IsAdaptiveTiBASAPTrace {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal)
    (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ϕ₂ : EuclideanSpace ℝ (Fin m) → ℝ)
    (xPrev : EuclideanSpace ℝ (Fin n)) (yPrev : EuclideanSpace ℝ (Fin m))
    (t αMax βMax : ℝ)
    (α β : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (y : ℕ → EuclideanSpace ℝ (Fin m))
    (xHat : ℕ → EuclideanSpace ℝ (Fin n)) (yHat : ℕ → EuclideanSpace ℝ (Fin m)) : Prop where
  /-- Feasible initialization `(x_0, y_0) ∈ dom Q = dom L`. -/
  init_mem_effDom : jointPair (x 0) (y 0) ∈ effDom Q
  /-- Initialization `x̂_0 = x_0`. -/
  init_xHat : xHat 0 = x 0
  /-- Initialization `ŷ_0 = y_0`. -/
  init_yHat : yHat 0 = y 0
  /-- Initial inertial bound `α_0 ∈ [0, α_max]`. -/
  init_mem_α : α 0 ∈ Set.Icc 0 αMax
  /-- Initial inertial bound `β_0 ∈ [0, β_max]`. -/
  init_mem_β : β 0 ∈ Set.Icc 0 βMax
  /-- Stability condition `α_max + β_max < 1`. -/
  sum_max_lt_one : αMax + βMax < 1
  /-- Adaptive scaling factor `t > 1`. -/
  one_lt_t : 1 < t
  /-- Step 1 (`x`-subproblem, eq. `(3.5)`). -/
  isMin_x : ∀ k, IsMinOn (xSubproblemObj f Q ϕ₁ (xHat k) (yHat k)) Set.univ (x (k + 1))
  /-- Step 1 (`y`-subproblem, eq. `(3.5)`). -/
  isMin_y : ∀ k, IsMinOn (ySubproblemObj Q g ϕ₂ (x (k + 1)) (yHat k)) Set.univ (y (k + 1))
  /-- Steps 2 & 3 (extrapolation and adaptive parameter update, eqs. `(3.6)`–`(3.8)`). -/
  step_adaptive : ∀ k,
    let u := twoStepExtrapolate (α k) (β k) (x (k + 1)) (x k) (prevIterate xPrev x k)
    let v := twoStepExtrapolate (α k) (β k) (y (k + 1)) (y k) (prevIterate yPrev y k)
    if objectiveL f Q g (jointPair u v) ≤
        objectiveL f Q g (jointPair (x (k + 1)) (y (k + 1))) then
      xHat (k + 1) = u ∧ yHat (k + 1) = v ∧
        α (k + 1) = min (t * α k) αMax ∧ β (k + 1) = min (t * β k) βMax
    else
      xHat (k + 1) = x (k + 1) ∧ yHat (k + 1) = y (k + 1) ∧
        α (k + 1) = α k / t ∧ β (k + 1) = β k / t

/-- Every Algorithm 2 trajectory maintains `α_k ∈ [0, α_max]` and `β_k ∈ [0, β_max]` for all `k`
and is therefore a valid Algorithm 1 trajectory (`ABPLM.tex`, line 608). -/
theorem IsAdaptiveTiBASAPTrace.isTiBASAPTrace {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
    {g : EuclideanSpace ℝ (Fin m) → ℝ}
    {ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ} {ϕ₂ : EuclideanSpace ℝ (Fin m) → ℝ}
    {xPrev : EuclideanSpace ℝ (Fin n)} {yPrev : EuclideanSpace ℝ (Fin m)}
    {t αMax βMax : ℝ} {α β : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin m)}
    {xHat : ℕ → EuclideanSpace ℝ (Fin n)} {yHat : ℕ → EuclideanSpace ℝ (Fin m)}
    (had : IsAdaptiveTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev t αMax βMax α β x y xHat yHat) :
    IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat := by
  have ht_pos : 0 < t := zero_lt_one.trans had.one_lt_t
  have hαMax_nn : 0 ≤ αMax := had.init_mem_α.1.trans had.init_mem_α.2
  have hβMax_nn : 0 ≤ βMax := had.init_mem_β.1.trans had.init_mem_β.2
  have hbds : ∀ k, α k ∈ Set.Icc 0 αMax ∧ β k ∈ Set.Icc 0 βMax := by
    intro k
    induction k with
    | zero => exact ⟨had.init_mem_α, had.init_mem_β⟩
    | succ k ih =>
      have hstep := had.step_adaptive k
      dsimp only at hstep
      split_ifs at hstep with hle
      · rcases hstep with ⟨_, _, hα1, hβ1⟩
        rw [hα1, hβ1]
        exact ⟨⟨le_min (mul_nonneg ht_pos.le ih.1.1) hαMax_nn, min_le_right _ _⟩,
          ⟨le_min (mul_nonneg ht_pos.le ih.2.1) hβMax_nn, min_le_right _ _⟩⟩
      · rcases hstep with ⟨_, _, hα1, hβ1⟩
        rw [hα1, hβ1]
        exact ⟨⟨div_nonneg ih.1.1 ht_pos.le,
          (div_le_self ih.1.1 had.one_lt_t.le).trans ih.1.2⟩,
          ⟨div_nonneg ih.2.1 ht_pos.le,
          (div_le_self ih.2.1 had.one_lt_t.le).trans ih.2.2⟩⟩
  refine
    { init_mem_effDom := had.init_mem_effDom
      init_xHat := had.init_xHat
      init_yHat := had.init_yHat
      mem_Icc_α := fun k ↦ (hbds k).1
      mem_Icc_β := fun k ↦ (hbds k).2
      sum_max_lt_one := had.sum_max_lt_one
      isMin_x := had.isMin_x
      isMin_y := had.isMin_y
      step_hat := fun k ↦ ?_ }
  have hstep := had.step_adaptive k
  dsimp only at hstep ⊢
  split_ifs at hstep ⊢ with hle
  · exact ⟨hstep.1, hstep.2.1⟩
  · exact ⟨hstep.1, hstep.2.1⟩

end AlgorithmDefs

end Papers.arxiv_2306_04208
