module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Marino, Doriano Brogioli,
   "Covariant Lyapunov vectors as global solutions of a partial differential equation on the
   phase space", arXiv:2301.12543v2, https://arxiv.org/abs/2301.12543, DOI:
   https://doi.org/10.1088/1751-8121/ae1f6d. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Papers.arxiv_2301_12543.Defs

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Intrinsic Flow Lie Derivatives, Commutator Bridges, and Gauge Invariance

Intrinsic trajectory Lie-derivative calculus (`flowPullback`, `HasFlowLieDerivAt`, `flowLieDeriv`,
`HasFlowScalarLieDerivAt`, `flowScalarLieDeriv`), bridges to manifold Lie brackets and normed-space
variational equations, Lemma 4.1 trajectory gauge covariance, and Section 5 exponential gauge
transformations for Massimo Marino and Doriano Brogioli, `arXiv:2301.12543v2`
(`lyapunov.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_12543.flowPullback`, `Papers.arxiv_2301_12543.HasFlowLieDerivAt`,
  `Papers.arxiv_2301_12543.flowLieDeriv`: intrinsic Lie derivative along `TauCeti.flowOf F`.
* `Papers.arxiv_2301_12543.HasFlowScalarLieDerivAt`,
  `Papers.arxiv_2301_12543.flowScalarLieDeriv`: scalar directional derivative along `F`.
* `Papers.arxiv_2301_12543.hasFlowLieDerivAt_mlieBracket`,
  `Papers.arxiv_2301_12543.flowLieDeriv_eq_mlieBracket`,
  `Papers.arxiv_2301_12543.hasFlowLieDerivAt_commutator_iff`: Lie-bracket and commutator bridges.
* `Papers.arxiv_2301_12543.hasDerivAt_mfderiv_flowOf_modelSpace`,
  `Papers.arxiv_2301_12543.hasFlowLieDerivAt_modelSpace_iff`: normed-space variational ODE and
  trajectory Lie-derivative equivalence.
* `Papers.arxiv_2301_12543.lemma_trajectory_gauge`,
  `Papers.arxiv_2301_12543.hasFlowLieDerivAt_smul_gauge`,
  `Papers.arxiv_2301_12543.hasFlowLieDerivAt_normalizeVectorField`,
  `Papers.arxiv_2301_12543.hasFlowLieDerivAt_exp_smul_gauge`,
  `Papers.arxiv_2301_12543.tendsto_timeAverage_gauge_iff_atTop`,
  `Papers.arxiv_2301_12543.tendsto_timeAverage_gauge_iff_atBot`: trajectory and manifold gauge
  transformations and bounded-gauge time-average invariance.

## Source correspondence

* Section 4 (`\label{lemma0}`, `\label{eq:traject0}`–`\label{eq:cgt}`, lines 424–465 of
  `arXiv:2301.12543v2`): `lemma_trajectory_gauge`.
* Section 4 (`\label{eq:alt:def:lie:derivative}`–`\label{eq:cgt2}`, lines 567–673 of
  `arXiv:2301.12543v2`): `flowPullback`, `HasFlowLieDerivAt`, `flowLieDeriv`,
  `HasFlowScalarLieDerivAt`, `flowScalarLieDeriv`, `hasFlowLieDerivAt_mlieBracket`,
  `hasFlowLieDerivAt_commutator_iff`, `hasFlowLieDerivAt_modelSpace_iff`,
  `hasFlowLieDerivAt_smul_gauge`, `hasFlowLieDerivAt_normalizeVectorField`,
  `tendsto_timeAverage_gauge_iff_atTop`, `tendsto_timeAverage_gauge_iff_atBot`.
* Section 5 (`\label{lgauge}`, lines 954–960 of `arXiv:2301.12543v2`):
  `hasFlowLieDerivAt_exp_smul_gauge`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2301_12543

open Bundle Filter Function Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

private lemma tendsto_log_div_of_abs_atTop {l : Filter ℝ} (hl : Tendsto (fun t : ℝ ↦ |t|) l atTop)
    {f : ℝ → ℝ} (hbdd : ∃ m > 0, ∃ M > 0, ∀ t : ℝ, m ≤ f t ∧ f t ≤ M) :
    Tendsto (fun t : ℝ ↦ Real.log (f t) / t) l (𝓝 0) := by
  obtain ⟨m, hm, M, _, h⟩ := hbdd
  refine squeeze_zero_norm (fun t ↦ ?_)
    ((tendsto_const_nhds (x := max |Real.log m| |Real.log M|)).div_atTop hl)
  have h1 := Real.log_le_log hm (h t).1; have h2 := Real.log_le_log (hm.trans_le (h t).1) (h t).2
  rw [Real.norm_eq_abs, abs_div]
  refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (abs_nonneg t)
  · linarith [neg_abs_le (Real.log m), le_max_left |Real.log m| |Real.log M|]
  · linarith [le_abs_self (Real.log M), le_max_right |Real.log m| |Real.log M|]

/-! ### Flow pullbacks, trajectory Lie derivatives, and commutator bridges -/
section FlowLieDerivative
private lemma hasDerivAt_shift_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : ℝ → V} {w : V} (t : ℝ) : HasDerivAt (fun u : ℝ ↦ g (t + u)) w 0 ↔ HasDerivAt g w t := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let φ : ℝ → ℝ := fun s ↦ s - t
    have h1 : HasDerivAt (fun u ↦ g (t + u)) w (φ t) := by dsimp [φ]; simpa [sub_self] using h
    have hc := h1.scomp t (by simpa [φ] using (hasDerivAt_id t).sub_const t)
    rw [one_smul] at hc; exact hc.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp [φ]; rw [add_sub_cancel])
  · have hc := (show HasDerivAt g w (t + 0) by simpa [add_zero] using h).scomp 0
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_add t : HasDerivAt (fun u ↦ t + u) 1 0)
    rwa [one_smul] at hc
private lemma eventually_isInvertible_of_continuousAt_id {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {B : ℝ → V →L[ℝ] V}
    (hB0 : B 0 = ContinuousLinearMap.id ℝ V) (hcont : ContinuousAt B 0) :
    ∀ᶠ t : ℝ in 𝓝 0, (B t).IsInvertible := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact Eventually.of_forall fun t ↦
      ⟨ContinuousLinearEquiv.refl ℝ V, ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
  · filter_upwards [((hcont.sub continuousAt_const).nnNorm).eventually (Iio_mem_nhds
      (show ‖B 0 - (ContinuousLinearEquiv.refl ℝ V : V →L[ℝ] V)‖₊ <
        ‖((ContinuousLinearEquiv.refl ℝ V).symm : V →L[ℝ] V)‖₊⁻¹ by simp [hB0]))] with t ht
    exact ContinuousLinearMap.isInvertible_of_norm_sub_lt (ContinuousLinearEquiv.refl ℝ V) ht
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
variable (I) in
/-- Pullback `(φ_t^* v)_x = d(φ_{-t})_{φ_t x} (v(φ_t x))` of a vector field `v` along `F`. -/
noncomputable def flowPullback (F : (x : X) → TangentSpace I x) (t : ℝ) (x : X)
    (v : (y : X) → TangentSpace I y) : TangentSpace I x :=
  mfderiv I I (TauCeti.flowOf F (-t)) (TauCeti.flowOf F t x) (v (TauCeti.flowOf F t x))
variable (I) in
theorem flowPullback_def (F : (x : X) → TangentSpace I x) : flowPullback I F = fun t x v ↦
    mfderiv I I (TauCeti.flowOf F (-t)) (TauCeti.flowOf F t x)
      (v (TauCeti.flowOf F t x)) := by rfl
variable (I) in
@[simp, grind =] theorem flowPullback_apply (F : (x : X) → TangentSpace I x) (t : ℝ) (x : X)
    (v : (y : X) → TangentSpace I y) : flowPullback I F t x v =
      mfderiv I I (TauCeti.flowOf F (-t)) (TauCeti.flowOf F t x)
        (v (TauCeti.flowOf F t x)) := by rfl
variable (I) in
theorem flowPullback_zero (F : (x : X) → TangentSpace I x) (x : X)
    (v : (y : X) → TangentSpace I y) : flowPullback I F 0 x v = v x := by
  rw [flowPullback_apply, neg_zero,
    show TauCeti.flowOf F 0 = id from funext (TauCeti.flowOf_zero F), mfderiv_id,
    ContinuousLinearMap.id_apply, id_eq]
variable (I) in
theorem flowPullback_smul (F : (x : X) → TangentSpace I x) (t : ℝ) (x : X) (φ : X → ℝ)
    (v : (y : X) → TangentSpace I y) :
    flowPullback I F t x (fun y ↦ φ y • v y) =
      φ (TauCeti.flowOf F t x) • flowPullback I F t x v := by
  rw [flowPullback_apply, flowPullback_apply]; exact map_smul _ _ _
theorem flowPullback_add [CompleteSpace E] [IsManifold I 1 X] [T2Space X]
    [BoundarylessManifold I X] {F : (x : X) → TangentSpace I x} (hF : CMDiff 1 (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F) (s t : ℝ) (x : X) (v : (y : X) → TangentSpace I y) :
    flowPullback I F (s + t) x v = mfderiv I I (TauCeti.flowOf F (-s)) (TauCeti.flowOf F s x)
      (flowPullback I F t (TauCeti.flowOf F s x) v) := by
  rw [flowPullback_apply, flowPullback_apply, show -(s + t) = -t + -s by ring,
    flowOf_add_apply hF hcomp s t x,
    mfderiv_flowOf_add_apply hF hcomp (-t) (-s) (TauCeti.flowOf F t (TauCeti.flowOf F s x)),
    TauCeti.flowOf_neg_flowOf hF (hcomp.mem_flowDomain t (TauCeti.flowOf F s x))]
theorem flowPullback_self_of_mem_flowDomain [CompleteSpace E] [IsManifold I 1 X] [T2Space X]
    [BoundarylessManifold I X] {F : (x : X) → TangentSpace I x} (hF : CMDiff 1 (T% F)) {t : ℝ}
    {x : X} (ht : (t, x) ∈ TauCeti.flowDomain F) : flowPullback I F t x F = F x := by
  rw [flowPullback_apply,
    TauCeti.mfderiv_flowOf_apply_self hF (TauCeti.neg_mem_flowDomain_flowOf hF ht),
    TauCeti.flowOf_neg_flowOf hF ht]
theorem flowPullback_self [CompleteSpace E] [IsManifold I 1 X] [T2Space X]
    [BoundarylessManifold I X] {F : (x : X) → TangentSpace I x} (hF : CMDiff 1 (T% F))
    (hcomp : TauCeti.IsCompleteVectorField F) (t : ℝ) (x : X) : flowPullback I F t x F = F x :=
  flowPullback_self_of_mem_flowDomain hF (hcomp.mem_flowDomain t x)
variable (I) in
/-- Pointwise flow Lie derivative predicate: `t ↦ flowPullback I F t x v` has derivative `w` at
`0`. -/
def HasFlowLieDerivAt (F v : (x : X) → TangentSpace I x) (x : X) (w : TangentSpace I x) : Prop :=
  HasDerivAt (fun t : ℝ ↦ flowPullback I F t x v) w 0
variable (I) in
theorem hasFlowLieDerivAt_def (F v : (x : X) → TangentSpace I x) (x : X) (w : TangentSpace I x) :
    HasFlowLieDerivAt I F v x w = HasDerivAt (fun t : ℝ ↦ flowPullback I F t x v) w 0 := by rfl
@[simp, grind =] theorem hasFlowLieDerivAt_iff {F v : (x : X) → TangentSpace I x} {x : X}
    {w : TangentSpace I x} :
    HasFlowLieDerivAt I F v x w ↔ HasDerivAt (fun t : ℝ ↦ flowPullback I F t x v) w 0 := by rfl
private lemma hasFlowLieDerivAt_iff_model {F v : (x : X) → TangentSpace I x} {x : X}
    {w : TangentSpace I x} : HasFlowLieDerivAt I F v x w ↔
      HasDerivAt (fun t : ℝ ↦ tangentSpaceCastModel I x (flowPullback I F t x v))
        (tangentSpaceCastModel I x w) 0 := by rfl
variable (I) in
/-- Totalized flow Lie derivative `(𝓛_F v)_x = d/dt|_{t=0} (φ_t^* v)_x`. -/
noncomputable def flowLieDeriv (F v : (x : X) → TangentSpace I x) (x : X) : TangentSpace I x :=
  deriv (fun t : ℝ ↦ flowPullback I F t x v) 0
variable (I) in
theorem flowLieDeriv_def (F v : (x : X) → TangentSpace I x) :
    flowLieDeriv I F v = fun x ↦ deriv (fun t : ℝ ↦ flowPullback I F t x v) 0 := by rfl
variable (I) in
@[simp, grind =] theorem flowLieDeriv_apply (F v : (x : X) → TangentSpace I x) (x : X) :
    flowLieDeriv I F v x = deriv (fun t : ℝ ↦ flowPullback I F t x v) 0 := by rfl
theorem HasFlowLieDerivAt.flowLieDeriv_eq {F v : (x : X) → TangentSpace I x} {x : X}
    {w : TangentSpace I x} (h : HasFlowLieDerivAt I F v x w) : flowLieDeriv I F v x = w :=
  (tangentSpaceCastModel I x).injective (hasFlowLieDerivAt_iff_model.mp h).deriv
theorem HasFlowLieDerivAt.unique {F v : (x : X) → TangentSpace I x} {x : X}
    {w₁ w₂ : TangentSpace I x} (h₁ : HasFlowLieDerivAt I F v x w₁)
    (h₂ : HasFlowLieDerivAt I F v x w₂) : w₁ = w₂ :=
  (tangentSpaceCastModel I x).injective
    ((hasFlowLieDerivAt_iff_model.mp h₁).unique (hasFlowLieDerivAt_iff_model.mp h₂))
theorem HasFlowLieDerivAt.add {F v₁ v₂ : (x : X) → TangentSpace I x} {x : X}
    {w₁ w₂ : TangentSpace I x} (h₁ : HasFlowLieDerivAt I F v₁ x w₁)
    (h₂ : HasFlowLieDerivAt I F v₂ x w₂) :
    HasFlowLieDerivAt I F (fun y ↦ v₁ y + v₂ y) x (w₁ + w₂) := by
  rw [hasFlowLieDerivAt_iff_model] at h₁ h₂ ⊢; rw [map_add]
  exact (h₁.add h₂).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by dsimp only; simp only [flowPullback_apply, map_add]; rfl)
theorem HasFlowLieDerivAt.neg {F v : (x : X) → TangentSpace I x} {x : X} {w : TangentSpace I x}
    (h : HasFlowLieDerivAt I F v x w) : HasFlowLieDerivAt I F (fun y ↦ -v y) x (-w) := by
  rw [hasFlowLieDerivAt_iff_model] at h ⊢; rw [map_neg]
  exact h.neg.congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by dsimp only; simp only [flowPullback_apply, map_neg]; rfl)
theorem HasFlowLieDerivAt.sub {F v₁ v₂ : (x : X) → TangentSpace I x} {x : X}
    {w₁ w₂ : TangentSpace I x} (h₁ : HasFlowLieDerivAt I F v₁ x w₁)
    (h₂ : HasFlowLieDerivAt I F v₂ x w₂) :
    HasFlowLieDerivAt I F (fun y ↦ v₁ y - v₂ y) x (w₁ - w₂) := by
  rw [hasFlowLieDerivAt_iff_model] at h₁ h₂ ⊢; rw [map_sub]
  exact (h₁.sub h₂).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by dsimp only; simp only [flowPullback_apply, map_sub]; rfl)
theorem HasFlowLieDerivAt.const_smul {F v : (x : X) → TangentSpace I x} {x : X}
    {w : TangentSpace I x} (c : ℝ) (h : HasFlowLieDerivAt I F v x w) :
    HasFlowLieDerivAt I F (fun y ↦ c • v y) x (c • w) := by
  rw [hasFlowLieDerivAt_iff_model] at h ⊢; rw [map_smul]
  exact (h.const_smul c).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by dsimp only; simp only [flowPullback_apply, map_smul]; rfl)
theorem hasFlowLieDerivAt_self [CompleteSpace E] [IsManifold I 1 X] [T2Space X]
    [BoundarylessManifold I X] {F : (x : X) → TangentSpace I x}
    (hF : CMDiff 1 (T% F)) (x : X) : HasFlowLieDerivAt I F F x 0 := by
  rw [hasFlowLieDerivAt_iff_model, map_zero]
  refine (hasDerivAt_const (0 : ℝ) (tangentSpaceCastModel I x (F x))).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
    ((TauCeti.isOpen_flowDomain hF).mem_nhds (TauCeti.mem_flowDomain_zero hF x))] with t ht
  exact congrArg (tangentSpaceCastModel I x) (flowPullback_self_of_mem_flowDomain hF ht)
private lemma mfderiv_congr_pt {f : X → X} {x₁ x₂ : X} {u₁ : TangentSpace I x₁}
    {u₂ : TangentSpace I x₂} (hx : x₁ = x₂)
    (hu : tangentSpaceCastModel I x₁ u₁ = tangentSpaceCastModel I x₂ u₂) :
    tangentSpaceCastModel I (f x₁) (mfderiv I I f x₁ u₁) =
      tangentSpaceCastModel I (f x₂) (mfderiv I I f x₂ u₂) := by
  subst hx; obtain rfl := (tangentSpaceCastModel I x₁).injective hu; rfl
theorem hasFlowLieDerivAt_flowOf_iff [CompleteSpace E] [IsManifold I 1 X] [T2Space X]
    [BoundarylessManifold I X] {F v : (x : X) → TangentSpace I x}
    (hF : CMDiff 1 (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    {x₀ : X} {t : ℝ} {w : TangentSpace I (TauCeti.flowOf F t x₀)} :
    HasFlowLieDerivAt I F v (TauCeti.flowOf F t x₀) w ↔
      HasDerivAt (fun s : ℝ ↦ flowPullback I F s x₀ v)
        (mfderiv I I (TauCeti.flowOf F (-t)) (TauCeti.flowOf F t x₀) w) t := by
  let κ (y : X) := tangentSpaceCastModel I y
  let y₀ := TauCeti.flowOf F t x₀; let z₀ := TauCeti.flowOf F (-t) y₀
  have hcast : HasDerivAt (fun s : ℝ ↦ flowPullback I F s x₀ v)
        (mfderiv I I (TauCeti.flowOf F (-t)) y₀ w) t ↔
      HasDerivAt (fun s : ℝ ↦ κ x₀ (flowPullback I F s x₀ v))
        (κ z₀ (mfderiv I I (TauCeti.flowOf F (-t)) y₀ w)) t := by rfl
  rw [hasFlowLieDerivAt_iff_model, hcast, ← hasDerivAt_shift_iff t]
  let L₁ : E →L[ℝ] E := (κ z₀).toContinuousLinearMap.comp
    ((mfderiv I I (TauCeti.flowOf F (-t)) y₀).comp (κ y₀).symm.toContinuousLinearMap)
  let L₂ : E →L[ℝ] E := (κ y₀).toContinuousLinearMap.comp
    ((mfderiv I I (TauCeti.flowOf F t) x₀).comp (κ x₀).symm.toContinuousLinearMap)
  have hL₁_apply (p : TangentSpace I y₀) :
      L₁ (κ y₀ p) = κ z₀ (mfderiv I I (TauCeti.flowOf F (-t)) y₀ p) := by rfl
  have hfp (u : ℝ) : κ x₀ (flowPullback I F (t + u) x₀ v) = L₁ (κ y₀ (flowPullback I F u y₀ v)) :=
    (show κ x₀ (flowPullback I F (t + u) x₀ v) =
      κ z₀ (mfderiv I I (TauCeti.flowOf F (-t)) y₀ (flowPullback I F u y₀ v)) from
      flowPullback_add hF hcomp t u x₀ v).trans (hL₁_apply _).symm
  have hL₂₁ (e : E) : L₂ (L₁ e) = e := by
    let p : TangentSpace I y₀ := (κ y₀).symm e; have hp : κ y₀ p = e := (κ y₀).apply_symm_apply e
    have hzx : z₀ = x₀ := TauCeti.flowOf_neg_flowOf hF (hcomp.mem_flowDomain t x₀)
    have h1 : L₂ (L₁ e) = κ (TauCeti.flowOf F t z₀)
        (mfderiv I I (TauCeti.flowOf F t) z₀ (mfderiv I I (TauCeti.flowOf F (-t)) y₀ p)) := by
      dsimp only [L₂]; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      exact mfderiv_congr_pt hzx.symm
        (by rw [ContinuousLinearEquiv.coe_coe, (κ x₀).apply_symm_apply, ← hp, hL₁_apply])
    exact h1.trans ((show κ (TauCeti.flowOf F t z₀)
      (mfderiv I I (TauCeti.flowOf F t) z₀ (mfderiv I I (TauCeti.flowOf F (-t)) y₀ p)) =
      κ y₀ p from mfderiv_flowOf_apply_mfderiv_flowOf_neg hF hcomp t y₀ p).trans hp)
  refine ⟨fun h ↦ ((L₁.hasFDerivAt.comp_hasDerivAt 0 h).congr_of_eventuallyEq
      (Eventually.of_forall hfp)).congr_deriv (hL₁_apply w),
    fun h ↦ ((L₂.hasFDerivAt.comp_hasDerivAt 0 h).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by dsimp only [Function.comp_apply]; rw [hfp u, hL₂₁])
      ).congr_deriv (by rw [← hL₁_apply w, hL₂₁])⟩
theorem HasFlowLieDerivAt.hasDerivAt_flowPullback [CompleteSpace E] [IsManifold I 1 X]
    [T2Space X] [BoundarylessManifold I X] {F v : (x : X) → TangentSpace I x}
    (hF : CMDiff 1 (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    {x₀ : X} {t : ℝ} {w : TangentSpace I (TauCeti.flowOf F t x₀)}
    (h : HasFlowLieDerivAt I F v (TauCeti.flowOf F t x₀) w) :
    HasDerivAt (fun s : ℝ ↦ flowPullback I F s x₀ v)
      (mfderiv I I (TauCeti.flowOf F (-t)) (TauCeti.flowOf F t x₀) w) t :=
  (hasFlowLieDerivAt_flowOf_iff hF hcomp).mp h
/-- Pointwise scalar Lie derivative predicate along `TauCeti.flowOf F`. -/
def HasFlowScalarLieDerivAt (F : (x : X) → TangentSpace I x) (φ : X → ℝ) (d : ℝ) (x : X) : Prop :=
  HasDerivAt (fun t : ℝ ↦ φ (TauCeti.flowOf F t x)) d 0
theorem hasFlowScalarLieDerivAt_def (F : (x : X) → TangentSpace I x) (φ : X → ℝ) (d : ℝ) (x : X) :
    HasFlowScalarLieDerivAt F φ d x =
      HasDerivAt (fun t : ℝ ↦ φ (TauCeti.flowOf F t x)) d 0 := by rfl
@[simp, grind =] theorem hasFlowScalarLieDerivAt_iff {F : (x : X) → TangentSpace I x}
    {φ : X → ℝ} {d : ℝ} {x : X} : HasFlowScalarLieDerivAt F φ d x ↔
      HasDerivAt (fun t : ℝ ↦ φ (TauCeti.flowOf F t x)) d 0 := by rfl

/-- Totalized scalar Lie derivative `(𝓛_F φ)(x) = d/dt|_{t=0} φ(φ_t x)`. -/
noncomputable def flowScalarLieDeriv (F : (x : X) → TangentSpace I x) (φ : X → ℝ) (x : X) : ℝ :=
  deriv (fun t : ℝ ↦ φ (TauCeti.flowOf F t x)) 0
theorem flowScalarLieDeriv_def (F : (x : X) → TangentSpace I x) (φ : X → ℝ) :
    flowScalarLieDeriv F φ = fun x ↦ deriv (fun t : ℝ ↦ φ (TauCeti.flowOf F t x)) 0 := by rfl
@[simp, grind =] theorem flowScalarLieDeriv_apply (F : (x : X) → TangentSpace I x)
    (φ : X → ℝ) (x : X) :
    flowScalarLieDeriv F φ x = deriv (fun t : ℝ ↦ φ (TauCeti.flowOf F t x)) 0 := by rfl
theorem HasFlowScalarLieDerivAt.flowScalarLieDeriv_eq {F : (x : X) → TangentSpace I x}
    {φ : X → ℝ} {d : ℝ} {x : X} (h : HasFlowScalarLieDerivAt F φ d x) :
    flowScalarLieDeriv F φ x = d := (hasFlowScalarLieDerivAt_iff.mp h).deriv
theorem hasFlowScalarLieDerivAt_flowOf_iff [IsManifold I 1 X] [T2Space X]
    [BoundarylessManifold I X] {F : (x : X) → TangentSpace I x}
    (hF : CMDiff 1 (T% F)) (hcomp : TauCeti.IsCompleteVectorField F)
    {φ : X → ℝ} {d : ℝ} {x₀ : X} {t : ℝ} :
    HasFlowScalarLieDerivAt F φ d (TauCeti.flowOf F t x₀) ↔
      HasDerivAt (fun s : ℝ ↦ φ (TauCeti.flowOf F s x₀)) d t := by
  rw [hasFlowScalarLieDerivAt_iff, ← hasDerivAt_shift_iff t]
  exact ⟨fun h ↦ h.congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ congrArg φ (flowOf_add_apply hF hcomp t u x₀)),
    fun h ↦ h.congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ congrArg φ (flowOf_add_apply hF hcomp t u x₀).symm)⟩
theorem hasFlowScalarLieDerivAt_mvfderiv [CompleteSpace E] [IsManifold I 1 X] [T2Space X]
    [BoundarylessManifold I X] {F : (x : X) → TangentSpace I x}
    (hF : CMDiff 1 (T% F)) {φ : X → ℝ} {x : X} (hφ : MDifferentiableAt I 𝓘(ℝ) φ x) :
    HasFlowScalarLieDerivAt F φ (mvfderiv I φ x (F x)) x := by
  rw [hasFlowScalarLieDerivAt_iff]
  have hd := TauCeti.hasDerivAt_comp_flowOf hF (TauCeti.mem_flowDomain_zero hF x)
    (by rw [TauCeti.flowOf_zero]; exact hφ)
  rwa [TauCeti.flowOf_zero] at hd
theorem flowScalarLieDeriv_eq_mvfderiv [CompleteSpace E] [IsManifold I 1 X] [T2Space X]
    [BoundarylessManifold I X] {F : (x : X) → TangentSpace I x}
    (hF : CMDiff 1 (T% F)) {φ : X → ℝ} {x : X} (hφ : MDifferentiableAt I 𝓘(ℝ) φ x) :
    flowScalarLieDeriv F φ x = mvfderiv I φ x (F x) :=
  (hasFlowScalarLieDerivAt_mvfderiv hF hφ).flowScalarLieDeriv_eq

/-- Leibniz rule for the flow Lie derivative of `φ • v`. -/
theorem HasFlowLieDerivAt.smul {F v : (x : X) → TangentSpace I x} {φ : X → ℝ}
    {d : ℝ} {x : X} {w : TangentSpace I x}
    (hφ : HasFlowScalarLieDerivAt F φ d x) (hv : HasFlowLieDerivAt I F v x w) :
    HasFlowLieDerivAt I F (fun y ↦ φ y • v y) x (d • v x + φ x • w) := by
  rw [hasFlowScalarLieDerivAt_iff] at hφ; rw [hasFlowLieDerivAt_iff_model] at hv ⊢
  rw [map_add, map_smul, map_smul]; have hprod := hφ.smul hv
  rw [TauCeti.flowOf_zero, flowPullback_zero, add_comm] at hprod
  exact hprod.congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by dsimp only; rw [flowPullback_smul, map_smul]; rfl)

private lemma mvfderiv_congr_pt {f : X → E} {x₁ x₂ : X} {u₁ : TangentSpace I x₁}
    {u₂ : TangentSpace I x₂} (hx : x₁ = x₂)
    (hu : tangentSpaceCastModel I x₁ u₁ = tangentSpaceCastModel I x₂ u₂) :
    mvfderiv I f x₁ u₁ = mvfderiv I f x₂ u₂ := by
  subst hx; obtain rfl := (tangentSpaceCastModel I x₁).injective hu; rfl

/-- For a `C²` vector field `F` and a vector field `v` differentiable at `x`, the intrinsic flow
Lie derivative of `v` along `F` at `x` exists and equals `VectorField.mlieBracket I F v x`. -/
theorem hasFlowLieDerivAt_mlieBracket [CompleteSpace E] [IsManifold I 2 X] [T2Space X]
    [BoundarylessManifold I X] {F v : (x : X) → TangentSpace I x} {x : X}
    (hF : CMDiff 2 (T% F)) (hv : MDiffAt (T% v) x) :
    HasFlowLieDerivAt I F v x (VectorField.mlieBracket I F v x) := by
  rw [hasFlowLieDerivAt_iff_model]
  let _ : IsManifold I 1 X := IsManifold.of_le (n := 2) one_le_two
  have hmin : minSmoothness ℝ 2 = 2 := minSmoothness_of_isRCLikeNormedField
  let _ : IsManifold I (minSmoothness ℝ 2) X := hmin.symm ▸ inferInstance
  have hF₁ : CMDiff 1 (T% F) := hF.of_le one_le_two
  let κ := tangentSpaceCastModel I x; let e : X → E := extChartAt I x
  have hmve (u : TangentSpace I x) : mvfderiv I e x u = κ u := by
    simp only [mvfderiv, e, TauCeti.mfderiv_extChartAt_eq_id]; rfl
  let G : ℝ → X → E := fun r y ↦ e (TauCeti.flowOf F r y)
  have h0x : ((0 : ℝ), x) ∈ TauCeti.flowDomain F := TauCeti.mem_flowDomain_zero hF₁ x
  have hflow2 : ContMDiffAt (𝓘(ℝ).prod I) I 2 (uncurry (TauCeti.flowOf F)) (0, x) :=
    (TauCeti.contMDiffOn_flowOf (n := 2) one_le_two hF).contMDiffAt
      ((TauCeti.isOpen_flowDomain hF₁).mem_nhds h0x)
  have he_at : ContMDiffAt I 𝓘(ℝ, E) 2 e (uncurry (TauCeti.flowOf F) (0, x)) := by
    rw [uncurry_apply_pair, TauCeti.flowOf_zero]; exact contMDiffAt_extChartAt
  have hG2 : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, E) 2 (uncurry G) (0, x) := he_at.comp (0, x) hflow2
  let B : ℝ → E →L[ℝ] E := fun t ↦ (mvfderiv I (G t) x).comp κ.symm.toContinuousLinearMap
  have hB0 : B 0 = ContinuousLinearMap.id ℝ E := by
    ext u; dsimp only [B]
    rw [show G 0 = e from funext fun y ↦ congrArg e (TauCeti.flowOf_zero F y),
      ContinuousLinearMap.comp_apply, hmve]; exact κ.apply_symm_apply u
  have hB_diff : DifferentiableAt ℝ B 0 :=
    (contMDiffAt_iff_contDiffAt.mp (TauCeti.Manifold.contMDiffAt_mvfderiv_of_contMDiffAt_uncurry
      (P := ℝ) (J := 𝓘(ℝ)) (m := 1) hG2 (by norm_num))).differentiableAt one_ne_zero
  have hB_deriv_apply (u : TangentSpace I x) :
      deriv B 0 (κ u) = mvfderiv I (fun y ↦ mvfderiv I e y (F y)) x u := by
    have hslice := TauCeti.Manifold.hasDerivAt_mvfderiv_apply (hmin.symm ▸ hG2) u
    have hclm : HasDerivAt (fun t ↦ B t (κ u)) (deriv B 0 (κ u)) 0 := by
      simpa using hB_diff.hasDerivAt.clm_apply (hasDerivAt_const (0 : ℝ) (κ u))
    have hBeq : (fun t ↦ B t (κ u)) = fun t ↦ mvfderiv I (G t) x u := funext fun t ↦ by
      dsimp only [B]; rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        κ.symm_apply_apply]
    rw [hBeq] at hclm; rw [hclm.unique hslice]
    have hev : (fun y ↦ deriv (fun r ↦ G r y) 0) =ᶠ[𝓝 x] fun y ↦ mvfderiv I e y (F y) := by
      filter_upwards [chart_source_mem_nhds H x] with y hy
      have he_y := (contMDiffAt_extChartAt' (I := I) (n := 1) hy).mdifferentiableAt one_ne_zero
      have hd := TauCeti.hasDerivAt_comp_flowOf hF₁ (TauCeti.mem_flowDomain_zero hF₁ y)
        (by rw [TauCeti.flowOf_zero]; exact he_y)
      rw [TauCeti.flowOf_zero] at hd; exact hd.deriv
    exact congrArg (fun L : TangentSpace I x →L[ℝ] E ↦ L u) hev.mvfderiv_eq
  let w : ℝ → E := fun t ↦ mvfderiv I e (TauCeti.flowOf F t x) (v (TauCeti.flowOf F t x))
  have hw0 : w 0 = κ (v x) := by
    dsimp only [w]
    rw [show TauCeti.flowOf F 0 = id from funext (TauCeti.flowOf_zero F), id_eq, hmve]
  have hw_deriv : HasDerivAt w (mvfderiv I (fun y ↦ mvfderiv I e y (v y)) x (F x)) 0 := by
    have hmd :=
      TauCeti.mdifferentiableAt_mvfderiv_apply (contMDiffAt_extChartAt (n := 2)) (by simp) hv
    have hd := TauCeti.hasDerivAt_comp_flowOf (g := fun y ↦ mvfderiv I e y (v y)) hF₁ h0x
      (by rw [TauCeti.flowOf_zero]; exact hmd)
    rwa [TauCeti.flowOf_zero] at hd
  have hB0_inv : (B 0).IsInvertible :=
    hB0 ▸ ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ E)
  have hinv_deriv := hB_diff.hasDerivAt.clm_inverse_apply_of_completeSpace hB0_inv hw_deriv
  rw [show (B 0).inverse = ContinuousLinearMap.id ℝ E from hB0 ▸ ContinuousLinearMap.inverse_id,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
    hw0, hB_deriv_apply (v x), ← mvfderiv_mlieBracket (contMDiffAt_extChartAt (n := 2))
      (by simp) (hF₁.mdifferentiable one_ne_zero x) hv, hmve] at hinv_deriv
  refine hinv_deriv.congr_of_eventuallyEq ?_; have hopen := TauCeti.isOpen_flowDomain hF₁
  have hdom_t : ∀ᶠ t : ℝ in 𝓝 0, (t, x) ∈ TauCeti.flowDomain F ∧
      TauCeti.flowOf F t x ∈ (chartAt H x).source :=
    Filter.inter_mem ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hopen.mem_nhds h0x))
      ((TauCeti.mdifferentiableAt_flowOf hF₁ h0x).continuousAt.preimage_mem_nhds
        (by rw [TauCeti.flowOf_zero]; exact chart_source_mem_nhds H x))
  filter_upwards [eventually_isInvertible_of_continuousAt_id hB0 hB_diff.continuousAt,
    hdom_t] with t ht_inv ⟨ht_dom, ht_src⟩
  let y_t := TauCeti.flowOf F t x; have hneg_dom := TauCeti.neg_mem_flowDomain_flowOf hF₁ ht_dom
  have hφ_neg_diff : MDifferentiableAt I I (TauCeti.flowOf F (-t)) y_t :=
    (TauCeti.contMDiffAt_flowOf_comp le_rfl hF₁ contMDiffAt_const contMDiffAt_id
      hneg_dom).mdifferentiableAt one_ne_zero
  have hG_diff : MDifferentiableAt I 𝓘(ℝ, E) (G t) x :=
    ((contMDiffAt_extChartAt' (I := I) (n := 1) ht_src).mdifferentiableAt one_ne_zero).comp x
      ((TauCeti.contMDiffAt_flowOf_comp le_rfl hF₁ contMDiffAt_const contMDiffAt_id
        ht_dom).mdifferentiableAt one_ne_zero)
  have hBt_apply : B t (κ (flowPullback I F t x v)) = w t := by
    have hcomp_eq : G t ∘ TauCeti.flowOf F (-t) =ᶠ[𝓝 y_t] e := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hopen.mem_nhds hneg_dom)] with z hz
      dsimp only [Function.comp_apply, G]; have hfb := TauCeti.flowOf_neg_flowOf hF₁ hz
      rw [neg_neg] at hfb; exact congrArg e hfb
    have hxy : TauCeti.flowOf F (-t) y_t = x := TauCeti.flowOf_neg_flowOf hF₁ ht_dom
    have hmfd_v := DFunLike.congr_fun (mvfderiv_comp y_t (hxy ▸ hG_diff) hφ_neg_diff) (v y_t)
    rw [hcomp_eq.mvfderiv_eq, ContinuousLinearMap.comp_apply] at hmfd_v
    have hpt := mvfderiv_congr_pt (f := G t) hxy
      (u₁ := mfderiv I I (TauCeti.flowOf F (-t)) y_t (v y_t)) (u₂ := flowPullback I F t x v) rfl
    dsimp only [B, w]; rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      κ.symm_apply_apply, ← hpt]; exact hmfd_v.symm
  rw [← hBt_apply, ht_inv.inverse_apply_self]
theorem flowLieDeriv_eq_mlieBracket [CompleteSpace E] [IsManifold I 2 X] [T2Space X]
    [BoundarylessManifold I X] {F v : (x : X) → TangentSpace I x} {x : X}
    (hF : CMDiff 2 (T% F)) (hv : MDiffAt (T% v) x) :
    flowLieDeriv I F v x = VectorField.mlieBracket I F v x :=
  (hasFlowLieDerivAt_mlieBracket hF hv).flowLieDeriv_eq
/-- Commutator form of the covariant Lyapunov field PDE where `v` is differentiable:
`(𝓛_F v)_x = -b(x) v(x)` if and only if `[v, F]_x = b(x) v(x)`. -/
theorem hasFlowLieDerivAt_commutator_iff [CompleteSpace E] [IsManifold I 2 X] [T2Space X]
    [BoundarylessManifold I X] {F v : (x : X) → TangentSpace I x} {b : X → ℝ} {x : X}
    (hF : CMDiff 2 (T% F)) (hv : MDiffAt (T% v) x) :
    HasFlowLieDerivAt I F v x (-b x • v x) ↔ VectorField.mlieBracket I v F x = b x • v x := by
  have hlie := hasFlowLieDerivAt_mlieBracket hF hv; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [VectorField.mlieBracket_swap_apply, hlie.unique h, neg_smul, neg_neg]
  · rwa [← show VectorField.mlieBracket I F v x = -b x • v x by
      rw [VectorField.mlieBracket_swap_apply, h, neg_smul]]
end FlowLieDerivative
/-! ### Normed-space variational ODE and trajectory Lie-derivative bridge -/
section NormedSpaceVariational
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
/-- Variational ODE on a complete normed space `E`: along any trajectory of a `C²` vector field
`F` inside `TauCeti.flowDomain F`, `δx(s) = d(φ_s)_{x₀} u` satisfies
`d/ds δx(s)|_{s=t} = DF_{φ_t(x₀)} (δx(t))`. -/
theorem hasDerivAt_mfderiv_flowOf_modelSpace {F : (x : E) → TangentSpace 𝓘(ℝ, E) x}
    (hF : CMDiff 2 (T% F)) {x₀ : E} {t : ℝ} (ht : (t, x₀) ∈ TauCeti.flowDomain (I := 𝓘(ℝ, E)) F)
    (u : TangentSpace 𝓘(ℝ, E) x₀) :
    HasDerivAt (fun s : ℝ ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
        (TauCeti.flowOf (I := 𝓘(ℝ, E)) F s) x₀ u : E))
      (fderiv ℝ F (TauCeti.flowOf (I := 𝓘(ℝ, E)) F t x₀)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (TauCeti.flowOf (I := 𝓘(ℝ, E)) F t) x₀ u)) t := by
  have hmin : minSmoothness ℝ 2 = 2 := minSmoothness_of_isRCLikeNormedField
  have hF₁ : CMDiff 1 (T% F) := hF.of_le one_le_two
  let F₀ : E → E := fun y ↦ NormedSpace.fromTangentSpace y (F y)
  let Φ : ℝ → E → E := fun s y ↦ TauCeti.flowOf (I := 𝓘(ℝ, E)) F s y
  have hΦ2 : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 2 (uncurry Φ) (t, x₀) :=
    (TauCeti.contMDiffOn_flowOf (n := 2) one_le_two hF).contMDiffAt
      ((TauCeti.isOpen_flowDomain hF₁).mem_nhds ht)
  have hslice := TauCeti.Manifold.hasDerivAt_mvfderiv_apply (hmin.symm ▸ hΦ2) u
  have hev_deriv : (fun y : E ↦ deriv (fun r ↦ Φ r y) t) =ᶠ[𝓝 x₀] F₀ ∘ Φ t := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      ((TauCeti.isOpen_flowDomain hF₁).mem_nhds ht)] with y hy
    refine (TauCeti.hasDerivAt_comp_flowOf (g := id) hF₁ hy mdifferentiableAt_id).deriv.trans ?_
    dsimp only [Function.comp_apply, id_eq, F₀, Φ]
    rw [mvfderiv, ContinuousLinearMap.comp_apply, mfderiv_id, ContinuousLinearMap.id_apply]; rfl
  have hF_diff : DifferentiableAt ℝ F₀ (Φ t x₀) :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp
      (hF₁.mdifferentiable one_ne_zero (Φ t x₀))
  have hΦt_diff : DifferentiableAt ℝ (Φ t) x₀ :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((TauCeti.contMDiffAt_flowOf_comp le_rfl hF₁ contMDiffAt_const contMDiffAt_id
        ht).mdifferentiableAt one_ne_zero)
  have hmΦ (s : ℝ) : mvfderiv 𝓘(ℝ, E) (Φ s) x₀ u =
      NormedSpace.fromTangentSpace (Φ s x₀) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ s) x₀ u) := by
    rw [mvfderiv, ContinuousLinearMap.comp_apply]; rfl
  have hrhs : mvfderiv 𝓘(ℝ, E) (fun y : E ↦ deriv (fun r ↦ Φ r y) t) x₀ u =
      fderiv ℝ F₀ (Φ t x₀)
        (NormedSpace.fromTangentSpace (Φ t x₀) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ t) x₀ u)) := by
    rw [congrArg (fun L : TangentSpace 𝓘(ℝ, E) x₀ →L[ℝ] E ↦ L u) hev_deriv.mvfderiv_eq,
      mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, fderiv_comp x₀ hF_diff hΦt_diff,
      ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply (fderiv ℝ (Φ t) x₀),
      ← mvfderiv_eq_fderiv, hmΦ t]
  exact (hrhs ▸ hslice).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (hmΦ s).symm)
/-- On a complete normed space `E` with a complete `C²` vector field `F`, `v` has flow Lie
derivative `w` at `φ_t(x₀)` if and only if `s ↦ v(φ_s(x₀))` has derivative
`DF_{φ_t(x₀)}(v(φ_t(x₀))) + w` at `t`. -/
theorem hasFlowLieDerivAt_modelSpace_iff {F v : (x : E) → TangentSpace 𝓘(ℝ, E) x}
    (hF : CMDiff 2 (T% F)) (hcomp : TauCeti.IsCompleteVectorField (I := 𝓘(ℝ, E)) F)
    {x₀ : E} {t : ℝ} {w : TangentSpace 𝓘(ℝ, E) (TauCeti.flowOf (I := 𝓘(ℝ, E)) F t x₀)} :
    HasFlowLieDerivAt 𝓘(ℝ, E) F v (TauCeti.flowOf (I := 𝓘(ℝ, E)) F t x₀) w ↔
      HasDerivAt (fun s : ℝ ↦ (v (TauCeti.flowOf (I := 𝓘(ℝ, E)) F s x₀) : E))
        (fderiv ℝ F (TauCeti.flowOf (I := 𝓘(ℝ, E)) F t x₀)
          (v (TauCeti.flowOf (I := 𝓘(ℝ, E)) F t x₀)) +
          NormedSpace.fromTangentSpace (TauCeti.flowOf (I := 𝓘(ℝ, E)) F t x₀) w) t := by
  have hF₁ : CMDiff 1 (T% F) := hF.of_le one_le_two
  let Φ : ℝ → E → E := fun h z ↦ TauCeti.flowOf (I := 𝓘(ℝ, E)) F h z
  let F₀ : E → E := fun y ↦ NormedSpace.fromTangentSpace y (F y)
  let v₀ : E → E := fun y ↦ NormedSpace.fromTangentSpace y (v y)
  let y₀ : E := Φ t x₀
  let B : ℝ → E →L[ℝ] E := fun h ↦
    (mvfderiv 𝓘(ℝ, E) (Φ h) y₀).comp (NormedSpace.fromTangentSpace y₀).symm.toContinuousLinearMap
  have hφ0 : TauCeti.flowOf (I := 𝓘(ℝ, E)) F 0 = id := funext (TauCeti.flowOf_zero F)
  have hB0 : B 0 = ContinuousLinearMap.id ℝ E := by
    ext u; dsimp only [B, Φ]; rw [hφ0, ContinuousLinearMap.comp_apply,
      mvfderiv_apply_eq_mfderiv_apply, mfderiv_id]; rfl
  have hB_deriv : HasDerivAt B (fderiv ℝ F₀ y₀) 0 := by
    have hΦ2 : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 2 (uncurry Φ) (0, y₀) :=
      (TauCeti.contMDiffOn_flowOf (n := 2) one_le_two hF).contMDiffAt
        ((TauCeti.isOpen_flowDomain hF₁).mem_nhds (hcomp.mem_flowDomain 0 y₀))
    have hd : DifferentiableAt ℝ B 0 :=
      (contMDiffAt_iff_contDiffAt.mp (TauCeti.Manifold.contMDiffAt_mvfderiv_of_contMDiffAt_uncurry
        (P := ℝ) (J := 𝓘(ℝ)) (m := 1) hΦ2 (by norm_num))).differentiableAt one_ne_zero
    refine hd.hasDerivAt.congr_deriv (ContinuousLinearMap.ext fun u ↦ ?_)
    let u₀ : TangentSpace 𝓘(ℝ, E) y₀ := (NormedSpace.fromTangentSpace y₀).symm u
    have hpt := hasDerivAt_mfderiv_flowOf_modelSpace hF (hcomp.mem_flowDomain 0 y₀) u₀
    have hBs (s : ℝ) : NormedSpace.fromTangentSpace (Φ s y₀)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ s) y₀ u₀) = B s u := by
      dsimp only [B, u₀]
      rw [ContinuousLinearMap.comp_apply, mvfderiv, ContinuousLinearMap.comp_apply]; rfl
    have hpt' : HasDerivAt (fun s : ℝ ↦ B s u) (fderiv ℝ F₀ y₀ u) 0 := by
      refine (hpt.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ hBs s)).congr_deriv ?_
      change fderiv ℝ F₀ (Φ 0 y₀)
        (NormedSpace.fromTangentSpace (Φ 0 y₀) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ 0) y₀ u₀)) = _
      rw [hBs 0, hB0, ContinuousLinearMap.id_apply,
        show Φ 0 y₀ = y₀ from TauCeti.flowOf_zero F y₀]
    exact ((hd.hasDerivAt.clm_apply (hasDerivAt_const (0 : ℝ) u)).congr_deriv
      (by simp)).unique hpt'
  have hBp (h : ℝ) : B h (tangentSpaceCastModel 𝓘(ℝ, E) y₀ (flowPullback 𝓘(ℝ, E) F h y₀ v)) =
      v₀ (Φ h y₀) := by
    dsimp only [B, Φ, v₀]
    have hadd := mfderiv_flowOf_add_apply hF₁ hcomp (-h) h (Φ h y₀) (v (Φ h y₀))
    rw [neg_add_cancel, hφ0, mfderiv_id, ContinuousLinearMap.id_apply,
      TauCeti.flowOf_neg_flowOf hF₁ (hcomp.mem_flowDomain h y₀)] at hadd
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      show (NormedSpace.fromTangentSpace y₀).symm =
        (tangentSpaceCastModel 𝓘(ℝ, E) y₀).symm from rfl,
      (tangentSpaceCastModel 𝓘(ℝ, E) y₀).symm_apply_apply, mvfderiv_apply_eq_mfderiv_apply,
      flowPullback_apply]; exact hadd.symm
  change HasFlowLieDerivAt 𝓘(ℝ, E) F v y₀ w ↔
    HasDerivAt (fun s : ℝ ↦ v₀ (Φ s x₀))
      (fderiv ℝ F₀ y₀ (v₀ y₀) + NormedSpace.fromTangentSpace y₀ w) t
  rw [hasFlowLieDerivAt_iff_model, ← hasDerivAt_shift_iff t,
    show tangentSpaceCastModel 𝓘(ℝ, E) y₀ w = NormedSpace.fromTangentSpace y₀ w from rfl]
  refine ⟨fun hlie ↦ ?_, fun htraj ↦ ?_⟩
  · have hprod := hB_deriv.clm_apply hlie
    rw [hB0, ContinuousLinearMap.id_apply, flowPullback_zero] at hprod
    exact hprod.congr_of_eventuallyEq (Eventually.of_forall fun h ↦ by
      dsimp only [Φ, y₀]; rw [flowOf_add_apply hF₁ hcomp t h x₀, ← hBp h])
  · have htraj' : HasDerivAt (fun h : ℝ ↦ v₀ (Φ h y₀))
        (fderiv ℝ F₀ y₀ (v₀ y₀) + NormedSpace.fromTangentSpace y₀ w) 0 :=
      htraj.congr_of_eventuallyEq (Eventually.of_forall fun h ↦ by
        dsimp only [Φ, y₀]; rw [flowOf_add_apply hF₁ hcomp t h x₀])
    have hB0_inv : (B 0).IsInvertible :=
      hB0 ▸ ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ E)
    have hinv := hB_deriv.clm_inverse_apply_of_completeSpace hB0_inv htraj'
    rw [show (B 0).inverse = ContinuousLinearMap.id ℝ E from hB0 ▸ ContinuousLinearMap.inverse_id,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
      show v₀ (Φ 0 y₀) = v₀ y₀ by dsimp only [Φ]; rw [hφ0, id_eq],
      add_comm (fderiv ℝ F₀ y₀ (v₀ y₀)), add_sub_cancel_right] at hinv
    refine hinv.congr_of_eventuallyEq ?_
    filter_upwards [eventually_isInvertible_of_continuousAt_id hB0 hB_deriv.continuousAt]
      with h hh; rw [← hBp h, hh.inverse_apply_self]
end NormedSpaceVariational
/-! ### Trajectory gauge lemma, manifold gauge transformations, and time-average invariance -/
section GaugeInvariance
/-- Trajectory-wise gauge transformation of the modified variational ODE under a nonzero
differentiable scalar rescaling `a`. -/
theorem lemma_trajectory_gauge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {x v : ℝ → E} {b a : ℝ → ℝ} {t : ℝ}
    (hv : HasDerivAt v (fderiv ℝ F (x t) (v t) - b t • v t) t)
    (ha : DifferentiableAt ℝ a t) (hat : a t ≠ 0) :
    HasDerivAt (fun s ↦ a s • v s) (fderiv ℝ F (x t) (a t • v t) -
      (b t - deriv (fun s ↦ Real.log |a s|) t) • (a t • v t)) t := by
  have hlog : deriv (fun s ↦ Real.log |a s|) t = deriv a t / a t :=
    (show (fun s ↦ Real.log |a s|) = fun s ↦ Real.log (a s) from funext fun _ ↦ Real.log_abs _) ▸
      (ha.hasDerivAt.log hat).deriv
  refine (ha.hasDerivAt.smul hv).congr_deriv ?_
  rw [hlog, map_smul, smul_sub, sub_smul, smul_smul (b t), smul_smul (a t) (b t),
    mul_comm (a t) (b t), smul_smul (deriv a t / a t), div_mul_cancel₀ _ hat]; abel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
theorem HasFlowScalarLieDerivAt.log_abs {F : (x : X) → TangentSpace I x}
    {a : X → ℝ} {da : ℝ} {x : X} (ha : HasFlowScalarLieDerivAt F a da x) (hax : a x ≠ 0) :
    HasFlowScalarLieDerivAt F (fun y ↦ Real.log |a y|) (da / a x) x := by
  rw [hasFlowScalarLieDerivAt_iff] at ha ⊢
  rw [show (fun t : ℝ ↦ Real.log |a (TauCeti.flowOf F t x)|) =
    fun t : ℝ ↦ Real.log (a (TauCeti.flowOf F t x)) from funext fun _ ↦ Real.log_abs _]
  have hlog := ha.log (by rw [TauCeti.flowOf_zero]; exact hax)
  rwa [TauCeti.flowOf_zero] at hlog

/-- Intrinsic manifold gauge transformation under multiplication by a nonvanishing scalar field
`a`: `v'(y) = a(y) v(y)` satisfies `(𝓛_F v')_x = -(b(x) - (𝓛_F ln |a|)(x)) v'(x)`. -/
theorem hasFlowLieDerivAt_smul_gauge {F v : (x : X) → TangentSpace I x}
    {b a : X → ℝ} {da : ℝ} {x : X} (hv : HasFlowLieDerivAt I F v x (-b x • v x))
    (ha : HasFlowScalarLieDerivAt F a da x) (hax : a x ≠ 0) :
    HasFlowLieDerivAt I F (fun y ↦ a y • v y) x
      (-(b x - flowScalarLieDeriv F (fun y ↦ Real.log |a y|) x) • (a x • v x)) := by
  have hsmul := hasFlowLieDerivAt_iff_model.mp (HasFlowLieDerivAt.smul ha hv)
  refine hasFlowLieDerivAt_iff_model.mpr (hsmul.congr_deriv ?_)
  rw [(ha.log_abs hax).flowScalarLieDeriv_eq, map_add, map_smul, map_smul, map_smul, map_smul,
    map_smul, smul_smul, ← add_smul, smul_smul]
  congr 1; field_simp; ring
/-- Unit-norm gauge transformation: `w = normalizeVectorField v` satisfies
`(𝓛_F w)_x = -(b(x) + (𝓛_F ln ‖v‖)(x)) w(x)`. -/
theorem hasFlowLieDerivAt_normalizeVectorField [RiemannianBundle (TangentSpace I : X → Type _)]
    {F v : (x : X) → TangentSpace I x} {b : X → ℝ} {x : X}
    (hvx : v x ≠ 0) (hnorm : DifferentiableAt ℝ (fun t : ℝ ↦ ‖v (TauCeti.flowOf F t x)‖) 0)
    (hv : HasFlowLieDerivAt I F v x (-b x • v x)) :
    HasFlowLieDerivAt I F (normalizeVectorField v) x
      (-(b x + flowScalarLieDeriv F (fun y ↦ Real.log ‖v y‖) x) • normalizeVectorField v x) := by
  have hφ0 : TauCeti.flowOf F 0 = id := funext (TauCeti.flowOf_zero F)
  have hnx : ‖v x‖ ≠ 0 := norm_ne_zero_iff.mpr hvx
  have hnx0 : ‖v (TauCeti.flowOf F 0 x)‖ ≠ 0 := by rw [hφ0, id_eq]; exact hnx
  have ha : HasFlowScalarLieDerivAt F (fun y ↦ ‖v y‖⁻¹)
      (-deriv (fun t : ℝ ↦ ‖v (TauCeti.flowOf F t x)‖) 0 / ‖v x‖ ^ 2) x := by
    rw [hasFlowScalarLieDerivAt_iff]; have hinv := hnorm.hasDerivAt.inv hnx0
    rwa [hφ0, id_eq] at hinv
  have hg := hasFlowLieDerivAt_smul_gauge hv ha (inv_ne_zero hnx)
  have hlog_inv : flowScalarLieDeriv F (fun y ↦ Real.log |‖v y‖⁻¹|) x =
      -flowScalarLieDeriv F (fun y ↦ Real.log ‖v y‖) x := by
    rw [(ha.log_abs (inv_ne_zero hnx)).flowScalarLieDeriv_eq, flowScalarLieDeriv_apply,
      (hnorm.hasDerivAt.log hnx0).deriv, hφ0, id_eq]; field_simp
  rw [← normalizeVectorField_def] at hg
  simpa only [hlog_inv, sub_neg_eq_add, normalizeVectorField_apply] using hg
/-- Exponential gauge transformation: `v'(y) = exp(φ(y)) • v(y)` satisfies
`(𝓛_F v')_x = -(b(x) - (𝓛_F φ)(x)) v'(x)`. -/
theorem hasFlowLieDerivAt_exp_smul_gauge {F v : (x : X) → TangentSpace I x}
    {b φ : X → ℝ} {x : X} (hv : HasFlowLieDerivAt I F v x (-b x • v x))
    (hφ : DifferentiableAt ℝ (fun t : ℝ ↦ φ (TauCeti.flowOf F t x)) 0) :
    HasFlowLieDerivAt I F (fun y ↦ Real.exp (φ y) • v y) x
      (-(b x - flowScalarLieDeriv F φ x) • (Real.exp (φ x) • v x)) := by
  have hexp : HasFlowScalarLieDerivAt F (fun y ↦ Real.exp (φ y))
      (Real.exp (φ x) * flowScalarLieDeriv F φ x) x := by
    rw [hasFlowScalarLieDerivAt_iff, flowScalarLieDeriv_apply]
    have hd := hφ.hasDerivAt.exp; rwa [TauCeti.flowOf_zero] at hd
  have hg := hasFlowLieDerivAt_smul_gauge hv hexp (Real.exp_ne_zero (φ x))
  rwa [(hexp.log_abs (Real.exp_ne_zero (φ x))).flowScalarLieDeriv_eq,
    mul_div_cancel_left₀ _ (Real.exp_ne_zero (φ x))] at hg
section TrajectoryTimeAverage
open MeasureTheory
variable [IsManifold I 1 X] [T2Space X] [BoundarylessManifold I X]
/-- Finite-time integral of `b'(y) = b(y) - (𝓛_F ln |a|)(y)` along a trajectory of `F`. -/
theorem integral_gauge_transformed_flowOf {F : (x : X) → TangentSpace I x}
    (hF : CMDiff 1 (T% F)) (hcomp : TauCeti.IsCompleteVectorField F) {b a : X → ℝ} {x₀ : X}
    (hb : ∀ T : ℝ, IntervalIntegrable (fun s ↦ b (TauCeti.flowOf F s x₀)) volume 0 T)
    (ha_diff : ContDiff ℝ 1 (fun s : ℝ ↦ a (TauCeti.flowOf F s x₀)))
    (ha_ne : ∀ s : ℝ, a (TauCeti.flowOf F s x₀) ≠ 0) (T : ℝ) :
    (∫ s in (0 : ℝ)..T, (b (TauCeti.flowOf F s x₀) -
        flowScalarLieDeriv F (fun y ↦ Real.log |a y|) (TauCeti.flowOf F s x₀))) =
      (∫ s in (0 : ℝ)..T, b (TauCeti.flowOf F s x₀)) -
        Real.log |a (TauCeti.flowOf F T x₀)| + Real.log |a x₀| := by
  let g : ℝ → ℝ := fun s ↦ Real.log |a (TauCeti.flowOf F s x₀)|
  have hg_c1 : ContDiff ℝ 1 g :=
    (show g = fun s ↦ Real.log (a (TauCeti.flowOf F s x₀)) from funext fun _ ↦ Real.log_abs _) ▸
      ha_diff.log ha_ne
  simp_rw [show ∀ s : ℝ, flowScalarLieDeriv F (fun y ↦ Real.log |a y|) (TauCeti.flowOf F s x₀) =
    deriv g s from fun s ↦ ((hasFlowScalarLieDerivAt_flowOf_iff hF hcomp).mpr
      (hg_c1.differentiable one_ne_zero s).hasDerivAt).flowScalarLieDeriv_eq]
  have hg_int : IntervalIntegrable (deriv g) volume 0 T :=
    (hg_c1.continuous_deriv le_rfl).intervalIntegrable 0 T
  rw [intervalIntegral.integral_sub (hb T) hg_int,
    intervalIntegral.integral_deriv_eq_sub (fun s _ ↦ hg_c1.differentiable one_ne_zero s) hg_int]
  dsimp only [g]; rw [TauCeti.flowOf_zero]; ring
private lemma tendsto_timeAverage_gauge_iff_of_abs_atTop {l : Filter ℝ}
    (hl : Tendsto (fun T : ℝ ↦ |T|) l atTop) {F : (x : X) → TangentSpace I x}
    (hF : CMDiff 1 (T% F)) (hcomp : TauCeti.IsCompleteVectorField F) {b a : X → ℝ} {x₀ : X}
    {lam : ℝ}
    (hb : ∀ T : ℝ, IntervalIntegrable (fun s ↦ b (TauCeti.flowOf F s x₀)) volume 0 T)
    (ha_diff : ContDiff ℝ 1 (fun s : ℝ ↦ a (TauCeti.flowOf F s x₀)))
    (ha_bdd : ∃ m > 0, ∃ M > 0, ∀ s : ℝ,
      m ≤ |a (TauCeti.flowOf F s x₀)| ∧ |a (TauCeti.flowOf F s x₀)| ≤ M) :
    Tendsto (fun T : ℝ ↦ (∫ s in (0 : ℝ)..T, (b (TauCeti.flowOf F s x₀) -
          flowScalarLieDeriv F (fun y ↦ Real.log |a y|) (TauCeti.flowOf F s x₀))) / T) l (𝓝 lam) ↔
      Tendsto (fun T : ℝ ↦ (∫ s in (0 : ℝ)..T, b (TauCeti.flowOf F s x₀)) / T) l (𝓝 lam) := by
  obtain ⟨m, hm, M, hM, hbd⟩ := ha_bdd
  have ha_ne (s : ℝ) : a (TauCeti.flowOf F s x₀) ≠ 0 := abs_ne_zero.mp (hm.trans_le (hbd s).1).ne'
  have hconst0 : Tendsto (fun T : ℝ ↦ Real.log |a x₀| / T) l (𝓝 0) :=
    squeeze_zero_norm (fun T ↦ by rw [Real.norm_eq_abs, abs_div])
      ((tendsto_const_nhds (x := |Real.log (|a x₀|)|)).div_atTop hl)
  have hrem : Tendsto (fun T : ℝ ↦ (-Real.log |a (TauCeti.flowOf F T x₀)| + Real.log |a x₀|) / T)
      l (𝓝 0) := by
    simpa [add_div, neg_div] using (tendsto_log_div_of_abs_atTop hl ⟨m, hm, M, hM, hbd⟩).neg.add
      hconst0
  simp_rw [show ∀ T : ℝ, (∫ s in (0 : ℝ)..T, (b (TauCeti.flowOf F s x₀) -
        flowScalarLieDeriv F (fun y ↦ Real.log |a y|) (TauCeti.flowOf F s x₀))) / T =
      (∫ s in (0 : ℝ)..T, b (TauCeti.flowOf F s x₀)) / T +
        (-Real.log |a (TauCeti.flowOf F T x₀)| + Real.log |a x₀|) / T from fun T ↦ by
    rw [integral_gauge_transformed_flowOf hF hcomp hb ha_diff ha_ne T]; ring]
  exact ⟨fun h ↦ by simpa [add_zero] using h.sub hrem,
    fun h ↦ by simpa [add_zero] using h.add hrem⟩
theorem tendsto_timeAverage_gauge_iff_atTop {F : (x : X) → TangentSpace I x}
    (hF : CMDiff 1 (T% F)) (hcomp : TauCeti.IsCompleteVectorField F) {b a : X → ℝ} {x₀ : X}
    {lam : ℝ}
    (hb : ∀ T : ℝ, IntervalIntegrable (fun s ↦ b (TauCeti.flowOf F s x₀)) volume 0 T)
    (ha_diff : ContDiff ℝ 1 (fun s : ℝ ↦ a (TauCeti.flowOf F s x₀)))
    (ha_bdd : ∃ m > 0, ∃ M > 0, ∀ s : ℝ,
      m ≤ |a (TauCeti.flowOf F s x₀)| ∧ |a (TauCeti.flowOf F s x₀)| ≤ M) :
    Tendsto (fun T : ℝ ↦ (∫ s in (0 : ℝ)..T, (b (TauCeti.flowOf F s x₀) -
          flowScalarLieDeriv F (fun y ↦ Real.log |a y|) (TauCeti.flowOf F s x₀))) / T)
        atTop (𝓝 lam) ↔
      Tendsto (fun T : ℝ ↦ (∫ s in (0 : ℝ)..T, b (TauCeti.flowOf F s x₀)) / T) atTop (𝓝 lam) :=
  tendsto_timeAverage_gauge_iff_of_abs_atTop tendsto_abs_atTop_atTop hF hcomp hb ha_diff ha_bdd
theorem tendsto_timeAverage_gauge_iff_atBot {F : (x : X) → TangentSpace I x}
    (hF : CMDiff 1 (T% F)) (hcomp : TauCeti.IsCompleteVectorField F) {b a : X → ℝ} {x₀ : X}
    {lam : ℝ}
    (hb : ∀ T : ℝ, IntervalIntegrable (fun s ↦ b (TauCeti.flowOf F s x₀)) volume 0 T)
    (ha_diff : ContDiff ℝ 1 (fun s : ℝ ↦ a (TauCeti.flowOf F s x₀)))
    (ha_bdd : ∃ m > 0, ∃ M > 0, ∀ s : ℝ,
      m ≤ |a (TauCeti.flowOf F s x₀)| ∧ |a (TauCeti.flowOf F s x₀)| ≤ M) :
    Tendsto (fun T : ℝ ↦ (∫ s in (0 : ℝ)..T, (b (TauCeti.flowOf F s x₀) -
          flowScalarLieDeriv F (fun y ↦ Real.log |a y|) (TauCeti.flowOf F s x₀))) / T)
        atBot (𝓝 lam) ↔
      Tendsto (fun T : ℝ ↦ (∫ s in (0 : ℝ)..T, b (TauCeti.flowOf F s x₀)) / T) atBot (𝓝 lam) :=
  tendsto_timeAverage_gauge_iff_of_abs_atTop tendsto_abs_atBot_atTop hF hcomp hb ha_diff ha_bdd
end TrajectoryTimeAverage
end GaugeInvariance
end Papers.arxiv_2301_12543
