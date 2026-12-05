module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Aykut Has, Beyhan
   Yilmaz, "A non-Newtonian approach in differential geometry of curves: multiplicative
   rectifying curves", arXiv:2307.16782 (arXiv:2307.16782v1), https://arxiv.org/abs/2307.16782.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16782.FrenetPlanes

import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Connected.Basic

/-!
# Multiplicative Rectifying Curves, Characterizations, Classification, and Counterexamples

This module develops multiplicative rectifying curves in $\mathbb{E}_*^3$, their Frenet-component,
torsion-to-curvature ratio, multiplicative distance-function, and normal-projection
characterizations, their classification via multiplicative spherical curves, the introductory
flagship rectifying curve, and concrete errata counterexamples from `arXiv:2307.16782v1`, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `IsMulRectifyingOn`, `isMulRectifyingOn_iff_mem_mulRectifyingPlane`, `isMulRectifyingOn_comp`,
  `eq_tan_add_binorm_of_isMulRectifyingOn`, `val_coord_of_isMulRectifyingOn`, `mulDistFun`:
  definition, reparametrization invariance, position decomposition, and distance function.
* `components_and_torsion_of_isMulRectifyingOn`,
  `mulTorsion_ne_zero_of_isMulRectifyingOn_of_neg_not_mem`,
  `isMulRectifyingOn_of_tan_and_binorm_components`: tangential and binormal component
  characterization.
* `exists_torsion_div_curvature_of_isMulRectifyingOn`,
  `exists_translate_isMulRectifyingOn_iff_torsion_div_curvature`,
  `exists_properMulRigidMotion_isMulRectifyingOn_iff_torsion_div_curvature`: curvature-ratio
  characterization up to multiplicative translation / proper rigid motion.
* `isMulRectifyingOn_iff_mulDistFun_sq`, `isMulRectifyingOn_iff_val_mulDistFun_sq`: quadratic
  multiplicative distance-function characterization.
* `isMulRectifyingOn_iff_mulDistFun_nonconst_and_mulNormalProj_const`: nonconstant distance and
  constant normal-projection characterization.
* `mulPiDivTwo`, `exists_spherical_reparam_of_isMulRectifyingOn`,
  `isMulRectifyingOn_mulSec_smul_of_spherical`,
  `isMulRectifyingOn_mulSec_smul_iff_gt_one_curvature`: spherical classification of multiplicative
  rectifying curves.
* `exampleSmallCircleSpherical`, `introMulRectifyingCurve`, `val_introMulRectifyingCurve`,
  `introUnitSpeedMulRectifyingCurve`, `counterexample_chen_pr_1_torsion_zero_at_origin`,
  `counterexample_chen_pr_2_untranslated_converse`, `counterexample_chen_pr_2_exp_typo`,
  `counterexample_chen_th_1_great_circle_collinear`: Section 1 and Section 4 benchmark examples and
  errata counterexamples.

## Source correspondence

* `Manuscript-Aydin,Has,Yilmaz.tex`:
  * `\label{sec4}`, `\label{rect-def}`: `IsMulRectifyingOn`,
    `eq_tan_add_binorm_of_isMulRectifyingOn`, `val_coord_of_isMulRectifyingOn`, `mulDistFun`.
  * `\label{chen.pr.1}`, `\label{chen3}`: `components_and_torsion_of_isMulRectifyingOn`,
    `mulTorsion_ne_zero_of_isMulRectifyingOn_of_neg_not_mem`,
    `isMulRectifyingOn_of_tan_and_binorm_components`.
  * `\label{chen.pr.2}`: `exists_torsion_div_curvature_of_isMulRectifyingOn`,
    `exists_translate_isMulRectifyingOn_iff_torsion_div_curvature`,
    `exists_properMulRigidMotion_isMulRectifyingOn_iff_torsion_div_curvature`.
  * `\label{chen.pr.3}`, `\label{chen5}`: `isMulRectifyingOn_iff_mulDistFun_sq`,
    `isMulRectifyingOn_iff_val_mulDistFun_sq`.
  * `\label{chen.pr.4}`: `isMulRectifyingOn_iff_mulDistFun_nonconst_and_mulNormalProj_const`.
  * `\label{chen.th.1}`: `exists_spherical_reparam_of_isMulRectifyingOn`,
    `isMulRectifyingOn_mulSec_smul_of_spherical`,
    `isMulRectifyingOn_mulSec_smul_iff_gt_one_curvature`.
  * `\eqref{intro3}`, lines 663–668: `exampleSmallCircleSpherical`, `introMulRectifyingCurve`,
    `val_introMulRectifyingCurve`, `introUnitSpeedMulRectifyingCurve`.

## Formalization Notes

* In `\label{chen.pr.1}`, a multiplicative rectifying curve with $\lambda(s) = s +_* a$ can still
  satisfy $\tau(s) = 0_*$ at $s = -_* a$ when $-_* a$ lies in the domain; see
  `counterexample_chen_pr_1_torsion_zero_at_origin`.
* In `\label{chen.pr.2}`, the formula $e^{c \log s + \log d}$ omits $\log$ on $c$ (corrected to
  $e^{\log c \log s + \log d}$), and the converse only characterizes curves multiplicatively
  congruent to a multiplicative rectifying curve; see `counterexample_chen_pr_2_exp_typo` and
  `counterexample_chen_pr_2_untranslated_converse`.
* In `\label{chen.th.1}`, the converse requires $\kappa_{\mathbf{y}} > 1_*$ so that
  $(a \cdot_* \sec_* \tilde{s}) \cdot_* \mathbf{y}(\tilde{s})$ is biregular; see
  `counterexample_chen_th_1_great_circle_collinear`.
-/

public section

namespace Papers.arxiv_2307_16782

open Filter Set WithLp
open scoped EuclideanSpace RealInnerProductSpace Topology

/-! ### 1. Multiplicative Rectifying Curves and Distance Function -/

section RectifyingDefinitions

/-- A curve $\gamma : \mathbb{R}_* \to \mathbb{E}_*^3$ is **multiplicatively rectifying** on $I$
if it is multiplicatively biregular on $I$ and its multiplicative principal normal component
vanishes everywhere on $I$. -/
def IsMulRectifyingOn (γ : MulReal → MulEuclideanSpace 3) (I : Set MulReal) : Prop :=
  IsMulBiregularOn γ I ∧ ∀ s ∈ I, mulPrinNormComp γ s = 0

theorem isMulRectifyingOn_def (γ : MulReal → MulEuclideanSpace 3) (I : Set MulReal) :
    IsMulRectifyingOn γ I ↔ IsMulBiregularOn γ I ∧ ∀ s ∈ I, mulPrinNormComp γ s = 0 :=
  Iff.rfl

@[simp] theorem isMulRectifyingOn_iff (γ : MulReal → MulEuclideanSpace 3) (I : Set MulReal) :
    IsMulRectifyingOn γ I ↔ IsMulBiregularOn γ I ∧ ∀ s ∈ I, mulPrinNormComp γ s = 0 :=
  Iff.rfl

theorem IsMulRectifyingOn.mono {γ : MulReal → MulEuclideanSpace 3} {I₁ I₂ : Set MulReal}
    (h : IsMulRectifyingOn γ I₂) (hsub : I₁ ⊆ I₂) : IsMulRectifyingOn γ I₁ :=
  ⟨h.1.mono hsub, fun s hs ↦ h.2 s (hsub hs)⟩

theorem IsMulRectifyingOn.isMulBiregularOn {γ : MulReal → MulEuclideanSpace 3}
    {I : Set MulReal} (h : IsMulRectifyingOn γ I) : IsMulBiregularOn γ I :=
  h.1

theorem isMulRectifyingOn_iff_mem_mulRectifyingPlane (γ : MulReal → MulEuclideanSpace 3)
    (I : Set MulReal) :
    IsMulRectifyingOn γ I ↔ IsMulBiregularOn γ I ∧ ∀ s ∈ I, 0 ∈ mulRectifyingPlane γ s := by
  rw [isMulRectifyingOn_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun s _ ↦ ?_
  rw [mem_mulRectifyingPlane_zero_iff, mulPrinNormComp_def]

theorem isMulRectifyingOn_comp {γ : MulReal → MulEuclideanSpace 3} {σ : MulReal → MulReal}
    {I J : Set MulReal} (hI : IsOpen I) (hJ : IsOpen J)
    (hγ : MulVecContDiffOn 2 γ I) (hσ : MulContDiffOn 2 σ J)
    (hmaps : Set.MapsTo σ J I) (hσ_pos : ∀ s ∈ J, 0 < mulDeriv σ s)
    (hrect : IsMulRectifyingOn γ I) : IsMulRectifyingOn (γ ∘ σ) J := by
  have hγσ : MulVecContDiffOn 2 (γ ∘ σ) J := hγ.comp hσ hmaps
  have hκγ : ∀ t ∈ I, 0 < mulCurvature γ t :=
    (isMulBiregularOn_iff_mulCurvature_pos hI hγ).mp hrect.isMulBiregularOn
  rw [isMulRectifyingOn_def, isMulBiregularOn_iff_mulCurvature_pos hJ hγσ]
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [mulCurvature_comp hI hJ hγ hσ hs (hmaps hs) (hσ_pos s hs)]
    exact hκγ (σ s) (hmaps hs)
  · rw [mulPrinNormComp_def, Function.comp_apply,
      mulPrincipalNormal_comp hI hJ hγ hσ hs (hmaps hs) (hσ_pos s hs)]
    exact hrect.2 (σ s) (hmaps hs)

theorem eq_tan_add_binorm_of_isMulRectifyingOn {x : MulReal → MulEuclideanSpace 3}
    {I : Set MulReal} (hI : IsOpen I) (hx : MulVecContDiffOn 2 x I)
    (hrect : IsMulRectifyingOn x I) {s : MulReal} (hs : s ∈ I) :
    x s = mulTanComp x s • mulTangent x s + mulBinormComp x s • mulBinormal x s := by
  have hκ : 0 < mulCurvature x s :=
    (isMulBiregularOn_iff_mulCurvature_pos hI hx).mp hrect.isMulBiregularOn s hs
  rw [mul_decomp_eq hκ, hrect.2 s hs, zero_smul, add_zero]

theorem val_coord_of_isMulRectifyingOn {x : MulReal → MulEuclideanSpace 3} {I : Set MulReal}
    (hI : IsOpen I) (hx : MulVecContDiffOn 2 x I) (hrect : IsMulRectifyingOn x I)
    {s : MulReal} (hs : s ∈ I) (i : Fin 3) :
    ((x s).coord i).val =
      Real.exp (Real.log (mulTanComp x s).val * Real.log ((mulTangent x s).coord i).val +
        Real.log (mulBinormComp x s).val * Real.log ((mulBinormal x s).coord i).val) := by
  have hc := congrArg (fun v : MulEuclideanSpace 3 ↦ (v.coord i).val)
    (eq_tan_add_binorm_of_isMulRectifyingOn hI hx hrect hs)
  rw [add_coord, val_add_eq_exp, smul_coord, smul_coord, val_mul_eq_exp, val_mul_eq_exp,
    Real.log_exp, Real.log_exp] at hc
  exact hc

/-- Multiplicative distance function $\rho(\gamma, s) = \|\gamma(s)\|_*$ from the origin. -/
@[expose] noncomputable def mulDistFun (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    MulReal :=
  mulNorm (γ s)

theorem mulDistFun_def (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    mulDistFun γ s = mulNorm (γ s) := rfl

@[simp] theorem mulLog_mulDistFun (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    mulLog (mulDistFun γ s) = ‖toEuclidean (γ s)‖ := by
  rw [mulDistFun_def, mulLog_mulNorm]

theorem mulDistFun_nonneg (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    0 ≤ mulDistFun γ s := by
  rw [mulDistFun_def]; exact mulNorm_nonneg _

theorem mulDistFun_sq_eq_mulInner (γ : MulReal → MulEuclideanSpace 3) (s : MulReal) :
    mulDistFun γ s ^ 2 = mulInner (γ s) (γ s) := by
  rw [mulDistFun_def, mulNorm_sq]

end RectifyingDefinitions

/-! ### 2. Component and Torsion-to-Curvature Ratio Characterizations -/

section ComponentsAndRatio

private theorem mulLog_two : mulLog (2 : MulReal) = 2 := by
  rw [show (2 : MulReal) = 1 + 1 by norm_num, mulLog_add, mulLog_one]; norm_num

private theorem two_mulReal_ne_zero : (2 : MulReal) ≠ 0 := by
  rw [ne_eq, ← mulLog_inj, mulLog_two, mulLog_zero]; norm_num

private theorem mid_mem_Ioo {p q : MulReal} (hpq : p < q) : (p + q) / 2 ∈ Set.Ioo p q := by
  have := mulLog_lt_iff.mpr hpq
  constructor <;> rw [← mulLog_lt_iff, mulLog_div, mulLog_add, mulLog_two] <;> linarith

private theorem ne_mem_Ioo {p q : MulReal} (hpq : p < q) (c : MulReal) :
    ∃ s ∈ Set.Ioo p q, s ≠ c :=
  let s₀ := (p + q) / 2; let hs₀ := mid_mem_Ioo hpq
  if h : s₀ = c then ⟨(p + s₀) / 2, Set.Ioo_subset_Ioo_right hs₀.2.le (mid_mem_Ioo hs₀.1),
    fun heq ↦ ((mid_mem_Ioo hs₀.1).2.trans_eq h).ne heq⟩ else ⟨s₀, hs₀, h⟩

private theorem mulVecContDiffOn_smul {k : WithTop ℕ∞} {f : MulReal → MulReal}
    {γ : MulReal → MulEuclideanSpace 3} {I : Set MulReal} (hf : MulContDiffOn k f I)
    (hγ : MulVecContDiffOn k γ I) : MulVecContDiffOn k (fun s ↦ f s • γ s) I := by
  rw [mulVecContDiffOn_iff_contDiffOn] at hγ ⊢; rw [mulContDiffOn_def] at hf
  rw [show toEuclideanCurve (fun s ↦ f s • γ s) = fun u ↦ mulLog (f (mulOfReal u)) •
    toEuclideanCurve γ u from by ext u i; simp [toEuclideanCurve_def, toEuclidean_smul]]
  exact hf.smul hγ

private theorem mulVecContDiffOn_rigidMotion {k : WithTop ℕ∞}
    {F : MulEuclideanSpace 3 → MulEuclideanSpace 3} (hF : IsProperMulRigidMotion F)
    {γ : MulReal → MulEuclideanSpace 3} {I : Set MulReal} (hγ : MulVecContDiffOn k γ I) :
    MulVecContDiffOn k (F ∘ γ) I := by
  obtain ⟨L, b, _, _, hfun⟩ := rigidMotion_toEuclideanCurve hF
  rw [mulVecContDiffOn_iff_contDiffOn] at hγ ⊢; rw [hfun]
  exact (L.toContinuousLinearMap.contDiff.comp_contDiffOn hγ).add contDiffOn_const

private theorem isProperMulRigidMotion_add_const (b : MulEuclideanSpace 3) :
    IsProperMulRigidMotion (fun w : MulEuclideanSpace 3 ↦ w + b) :=
  ⟨LinearMap.id, b, fun _ ↦ rfl, LinearMap.det_id, fun _ ↦ rfl⟩

private theorem mulCurvature_pos_of_biregular {x : MulReal → MulEuclideanSpace 3}
    {I : Set MulReal} (hI : IsOpen I) (hx : MulVecContDiffOn 3 x I)
    (hb : IsMulBiregularOn x I) (s : MulReal) (hs : s ∈ I) : 0 < mulCurvature x s :=
  (isMulBiregularOn_iff_mulCurvature_pos hI (hx.of_le (by norm_num))).mp hb s hs

private theorem HasMulDerivAt.congr_deriv {f : MulReal → MulReal} {f' f'' x : MulReal}
    (h : HasMulDerivAt f f' x) (heq : f' = f'') : HasMulDerivAt f f'' x := heq ▸ h

private theorem HasMulVecDerivAt.congr_deriv {n : ℕ} {γ : MulReal → MulEuclideanSpace n}
    {γ' γ'' : MulEuclideanSpace n} {t : MulReal} (h : HasMulVecDerivAt γ γ' t)
    (heq : γ' = γ'') : HasMulVecDerivAt γ γ'' t := heq ▸ h

private theorem hasMulDerivAt_congr_on_Ioo {f g : MulReal → MulReal} {f' p q s : MulReal}
    (hf : HasMulDerivAt f f' s) (hs : s ∈ Set.Ioo p q)
    (heq : ∀ r ∈ Set.Ioo p q, g r = f r) : HasMulDerivAt g f' s :=
  hasMulDerivAt_iff_hasDerivAt_log.mpr <| (hasMulDerivAt_iff_hasDerivAt_log.mp
    hf).congr_of_eventuallyEq <| Eventually.mono (isOpen_Ioo.mem_nhds (mulLog_mem_Ioo hs))
    fun u hu ↦ congrArg mulLog (heq (mulOfReal u) (mem_Ioo_of_mulLog hu))

private theorem hasMulVecDerivAt_congr_on_Ioo {n : ℕ} {u v : MulReal → MulEuclideanSpace n}
    {u' : MulEuclideanSpace n} {p q s : MulReal} (hu : HasMulVecDerivAt u u' s)
    (hs : s ∈ Set.Ioo p q) (heq : ∀ r ∈ Set.Ioo p q, v r = u r) : HasMulVecDerivAt v u' s :=
  hasMulVecDerivAt_iff_hasDerivAt.mpr <| (hasMulVecDerivAt_iff_hasDerivAt.mp
    hu).congr_of_eventuallyEq <| Eventually.mono (isOpen_Ioo.mem_nhds (mulLog_mem_Ioo hs))
    fun w hw ↦ congrArg toEuclidean (heq (mulOfReal w) (mem_Ioo_of_mulLog hw))

private theorem mulInner_deriv_zero_of_const {f : MulReal → MulEuclideanSpace 3}
    {p q s c : MulReal} (hd : MulVecDifferentiableAt f s) (hs : s ∈ Set.Ioo p q)
    (hc : ∀ r ∈ Set.Ioo p q, mulInner (f r) (f r) = c) :
    mulInner (f s) (mulVecDeriv f s) = 0 := by
  have h0 := (hasMulDerivAt_mulInner hd.hasMulVecDerivAt hd.hasMulVecDerivAt).unique
    (hasMulDerivAt_congr_on_Ioo (hasMulDerivAt_const c s) hs hc)
  rw [mulInner_comm (mulVecDeriv f s) (f s)] at h0
  exact mul_left_cancel₀ two_mulReal_ne_zero (by linear_combination h0)

private theorem mulInner_ortho_comb_self {u v : MulEuclideanSpace 3} {c₁ c₂ : MulReal}
    (hu : mulInner u u = 1) (huv : mulInner u v = 0) :
    mulInner (c₁ • u + c₂ • v) (c₁ • u + c₂ • v) = c₁ ^ 2 + c₂ ^ 2 * mulInner v v := by
  simp only [mulInner_add_left, mulInner_add_right, mulInner_smul_left, mulInner_smul_right, hu,
    huv, mulInner_comm v u]; ring

private theorem mulVecDeriv_eq_mulNorm_smul_mulTangent {x : MulReal → MulEuclideanSpace 3}
    {s : MulReal} (hdiff : MulVecDifferentiableAt x s) (hreg : mulVecDeriv x s ≠ 0) :
    mulVecDeriv x s = mulNorm (mulVecDeriv x s) • mulTangent x s := by
  rw [mulTangent_eq_div_mulNorm hdiff, smul_smul,
    mul_one_div_cancel (mt mulNorm_eq_zero_iff.mp hreg), one_smul]

private theorem hasMulDerivAt_mulTanComp {x : MulReal → MulEuclideanSpace 3} {I : Set MulReal}
    (hI : IsOpen I) (hx : MulVecContDiffOn 2 x I) {s : MulReal} (hs : s ∈ I)
    (hreg : mulVecDeriv x s ≠ 0) :
    HasMulDerivAt (mulTanComp x)
      (mulNorm (mulVecDeriv x s) * (1 + mulCurvature x s * mulPrinNormComp x s)) s := by
  have hdiff := hx.mulVecDifferentiableAt hI (by norm_num) hs
  have hin := hasMulDerivAt_mulInner hdiff.hasMulVecDerivAt (hasMulVecDerivAt_mulTangent hI hx hs
    hreg); change HasMulDerivAt (mulTanComp x) _ s at hin; refine hin.congr_deriv ?_
  nth_rw 1 [mulVecDeriv_eq_mulNorm_smul_mulTangent hdiff hreg]
  rw [mulInner_smul_left, (isMulUnitary_iff_mulInner_self _).mp
    (isMulUnitary_mulTangent hdiff hreg), mul_one, mulInner_smul_right, ← mulPrinNormComp_def,
    mul_add, mul_one, mul_assoc]

private theorem hasMulDerivAt_mulTanComp_of_unitSpeed {x : MulReal → MulEuclideanSpace 3}
    {I : Set MulReal} (hI : IsOpen I) (hx : MulVecContDiffOn 2 x I)
    (hunit : IsMulUnitSpeedOn x I) {s : MulReal} (hs : s ∈ I) :
    HasMulDerivAt (mulTanComp x) (1 + mulCurvature x s * mulPrinNormComp x s) s := by
  simpa [hunit s hs] using hasMulDerivAt_mulTanComp hI hx hs (hunit.isMulRegularOn s hs)

private theorem hasMulDerivAt_mulBinormComp {x : MulReal → MulEuclideanSpace 3} {I : Set MulReal}
    (hI : IsOpen I) (hx : MulVecContDiffOn 3 x I) {s : MulReal} (hs : s ∈ I)
    (hκ : 0 < mulCurvature x s) :
    HasMulDerivAt (mulBinormComp x)
      (-(mulNorm (mulVecDeriv x s) * mulTorsion x s * mulPrinNormComp x s)) s := by
  have hdiff := hx.mulVecDifferentiableAt hI (by norm_num) hs
  have hreg : mulVecDeriv x s ≠ 0 := fun h0 ↦
    (InnerProductGeometry.frenetCurvature_pos_iff.mp (by simpa [← mulLog_lt_iff] using hκ)).1
      (by rw [show toEuclideanCurve x = _ from funext (toEuclideanCurve_def x),
        ← hdiff.toEuclidean_mulVecDeriv, h0, toEuclidean_zero])
  have hin := hasMulDerivAt_mulInner hdiff.hasMulVecDerivAt (hasMulVecDerivAt_mulBinormal hI hx hs
    hκ); change HasMulDerivAt (mulBinormComp x) _ s at hin; refine hin.congr_deriv ?_
  nth_rw 1 [mulVecDeriv_eq_mulNorm_smul_mulTangent hdiff hreg]
  rw [mulInner_smul_left, (isMulRightHandedFrame_frenet hκ).mulInner_t_b, mul_zero, zero_add,
    mulInner_smul_right, ← mulPrinNormComp_def]; ring

private theorem hasMulDerivAt_mulPrinNormComp_of_unitSpeed {x : MulReal → MulEuclideanSpace 3}
    {I : Set MulReal} (hI : IsOpen I) (hx : MulVecContDiffOn 3 x I)
    (hunit : IsMulUnitSpeedOn x I) {s : MulReal} (hs : s ∈ I) (hκ : 0 < mulCurvature x s) :
    HasMulDerivAt (mulPrinNormComp x)
      (-(mulCurvature x s * mulTanComp x s) + mulTorsion x s * mulBinormComp x s) s := by
  have hdiff := hx.mulVecDifferentiableAt hI (by norm_num) hs
  have hin := hasMulDerivAt_mulInner hdiff.hasMulVecDerivAt
    (hasMulVecDerivAt_mulPrincipalNormal hI hx hs hκ)
  change HasMulDerivAt (mulPrinNormComp x) _ s at hin; refine hin.congr_deriv ?_
  rw [hunit s hs, one_mul, one_mul, ← mulTangent_of_unitSpeed hdiff (hunit s hs),
    (isMulRightHandedFrame_frenet hκ).mulInner_t_n, zero_add, mulInner_add_right,
    mulInner_smul_right, mulInner_smul_right, ← mulTanComp_def, ← mulBinormComp_def]; ring

private theorem hasMulDerivAt_mulInner_self {x : MulReal → MulEuclideanSpace 3} {s : MulReal}
    (hdiff : MulVecDifferentiableAt x s) (hreg : mulVecDeriv x s ≠ 0) :
    HasMulDerivAt (fun r ↦ mulInner (x r) (x r))
      (2 * mulNorm (mulVecDeriv x s) * mulTanComp x s) s := by
  refine (hasMulDerivAt_mulInner hdiff.hasMulVecDerivAt hdiff.hasMulVecDerivAt).congr_deriv ?_
  nth_rw 1 [mulVecDeriv_eq_mulNorm_smul_mulTangent hdiff hreg]
  nth_rw 2 [mulVecDeriv_eq_mulNorm_smul_mulTangent hdiff hreg]
  rw [mulInner_smul_left, mulInner_smul_right, mulInner_comm (mulTangent x s) (x s),
    ← mulTanComp_def]; ring

private theorem deriv_id_add_const (a s : MulReal) : HasMulDerivAt (fun r ↦ r + a) 1 s := by
  simpa using (hasMulDerivAt_id s).add (hasMulDerivAt_const a s)

/-- **Proposition (`\ref{chen.pr.1}` forward & Eq. `\eqref{chen3}`)**: for a $C^3_*$ unit-speed
multiplicative rectifying curve on $(p, q)$, $\langle \mathbf{x}(s), \mathbf{t}(s) \rangle_* =
s +_* a = a s$ and $\langle \mathbf{x}(s), \mathbf{b}(s) \rangle_* = b \neq 0_*$, with
$(s +_* a)\cdot_* \kappa(s) = b\cdot_* \tau(s)$; hence $\tau(s) = 0_*$ iff $s = -_* a$. -/
theorem components_and_torsion_of_isMulRectifyingOn {x : MulReal → MulEuclideanSpace 3}
    {p q : MulReal} (hpq : p < q) (hγ : MulVecContDiffOn 3 x (Set.Ioo p q))
    (hunit : IsMulUnitSpeedOn x (Set.Ioo p q)) (hrect : IsMulRectifyingOn x (Set.Ioo p q)) :
    ∃ a b : MulReal, b ≠ 0 ∧ ∀ s ∈ Set.Ioo p q,
      mulTanComp x s = s + a ∧ (mulTanComp x s).val = a.val * s.val ∧
        mulBinormComp x s = b ∧ (s + a) * mulCurvature x s = b * mulTorsion x s ∧
        (mulTorsion x s = 0 ↔ s = -a) := by
  have hκ := mulCurvature_pos_of_biregular isOpen_Ioo hγ hrect.isMulBiregularOn
  let s₀ := (p + q) / 2; have hs₀ := mid_mem_Ioo hpq
  let a := mulTanComp x s₀ - s₀; let b := mulBinormComp x s₀
  have htan_eq : ∀ s ∈ Set.Ioo p q, mulTanComp x s = s + a := fun s hs ↦ by
    have hc := eq_of_hasMulDerivAt_zero_on_Ioo (fun r hr ↦ by
      simpa [hrect.2 r hr] using (hasMulDerivAt_mulTanComp_of_unitSpeed isOpen_Ioo
        (hγ.of_le (by norm_num)) hunit hr).sub (hasMulDerivAt_id r)) hs hs₀
    dsimp only [a]; linear_combination hc
  have hbin_eq : ∀ s ∈ Set.Ioo p q, mulBinormComp x s = b := fun s hs ↦
    eq_of_hasMulDerivAt_zero_on_Ioo (fun r hr ↦ by
      simpa [hrect.2 r hr] using hasMulDerivAt_mulBinormComp isOpen_Ioo hγ hr (hκ r hr)) hs hs₀
  have hrel : ∀ s ∈ Set.Ioo p q, (s + a) * mulCurvature x s = b * mulTorsion x s := fun s hs ↦ by
    have h0 := (hasMulDerivAt_mulPrinNormComp_of_unitSpeed isOpen_Ioo hγ hunit hs
      (hκ s hs)).unique (hasMulDerivAt_congr_on_Ioo (hasMulDerivAt_const 0 s) hs hrect.2)
    rw [htan_eq s hs, hbin_eq s hs] at h0; linear_combination -h0
  have hb0 : b ≠ 0 := fun hb ↦ by
    obtain ⟨s₁, hs₁, hne⟩ := ne_mem_Ioo hpq (-a)
    have hm := hrel s₁ hs₁; rw [hb, zero_mul] at hm
    exact (mul_eq_zero.mp hm).elim (fun h ↦ hne (eq_neg_of_add_eq_zero_left h)) (hκ s₁ hs₁).ne'
  refine ⟨a, b, hb0, fun s hs ↦ ⟨htan_eq s hs, by rw [htan_eq s hs, val_add, mul_comm],
    hbin_eq s hs, hrel s hs, ⟨fun hτ ↦ ?_, fun hsa ↦ ?_⟩⟩⟩
  · have hm := hrel s hs; rw [hτ, mul_zero] at hm
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hm).resolve_right (hκ s hs).ne')
  · have hm := hrel s hs; rw [show s + a = 0 by rw [hsa, neg_add_cancel], zero_mul] at hm
    exact (mul_eq_zero.mp hm.symm).resolve_left hb0

/-- **Proposition (`\ref{chen.pr.1}` Erratum 3 repair)**: if $-_* a$ does not lie in $(p, q)$,
then the multiplicative torsion is nowhere $0_*$ on $(p, q)$. -/
theorem mulTorsion_ne_zero_of_isMulRectifyingOn_of_neg_not_mem
    {x : MulReal → MulEuclideanSpace 3} {p q a b : MulReal}
    (hγ : MulVecContDiffOn 3 x (Set.Ioo p q)) (hunit : IsMulUnitSpeedOn x (Set.Ioo p q))
    (hrect : IsMulRectifyingOn x (Set.Ioo p q))
    (hcomp : ∀ s ∈ Set.Ioo p q, mulTanComp x s = s + a ∧ mulBinormComp x s = b)
    (hnot : -a ∉ Set.Ioo p q) : ∀ s ∈ Set.Ioo p q, mulTorsion x s ≠ 0 := fun s hs hτ ↦ by
  have hκ := mulCurvature_pos_of_biregular isOpen_Ioo hγ hrect.isMulBiregularOn s hs
  have h0 := (hasMulDerivAt_mulPrinNormComp_of_unitSpeed isOpen_Ioo hγ hunit hs hκ).unique
    (hasMulDerivAt_congr_on_Ioo (hasMulDerivAt_const 0 s) hs hrect.2)
  rw [(hcomp s hs).1, (hcomp s hs).2, hτ, zero_mul, add_zero, neg_eq_zero] at h0
  exact (mul_eq_zero.mp h0).elim hκ.ne'
    fun hsa ↦ hnot (by rwa [← eq_neg_of_add_eq_zero_left hsa])

/-- **Proposition (`\ref{chen.pr.1}` converse)**: a $C^3_*$ unit-speed biregular curve with
$\langle \mathbf{x}(s), \mathbf{t}(s) \rangle_* = s +_* a$ and
$\langle \mathbf{x}(s), \mathbf{b}(s) \rangle_* = b \neq 0_*$ is multiplicatively rectifying on
$(p, q)$, including at $s = -_* a$. -/
theorem isMulRectifyingOn_of_tan_and_binorm_components {x : MulReal → MulEuclideanSpace 3}
    {p q : MulReal} (hγ : MulVecContDiffOn 3 x (Set.Ioo p q))
    (hunit : IsMulUnitSpeedOn x (Set.Ioo p q)) (hbireg : IsMulBiregularOn x (Set.Ioo p q))
    (hcomp : ∃ a b : MulReal, b ≠ 0 ∧
      ∀ s ∈ Set.Ioo p q, mulTanComp x s = s + a ∧ mulBinormComp x s = b) :
    IsMulRectifyingOn x (Set.Ioo p q) := by
  rcases hcomp with ⟨a, _, _, hcomp⟩
  have hκ := mulCurvature_pos_of_biregular isOpen_Ioo hγ hbireg
  have h0 := fun s hs ↦ (hasMulDerivAt_mulTanComp_of_unitSpeed isOpen_Ioo (hγ.of_le (by norm_num))
    hunit hs).unique (hasMulDerivAt_congr_on_Ioo (deriv_id_add_const a s) hs
    fun r hr ↦ (hcomp r hr).1)
  exact ⟨hbireg, fun s hs ↦ (mul_eq_zero.mp (add_left_cancel
    ((h0 s hs).trans (add_zero 1).symm))).resolve_left (hκ s hs).ne'⟩

/-- **Proposition (`\ref{chen.pr.2}` forward & Erratum 4 formula repair)**: for a $C^3_*$
unit-speed multiplicative rectifying curve on $(p, q)$, $\tau(s)/_*\kappa(s) = c \cdot_* s +_* d =
e^{\log c \log s + \log d}$ with $c \neq 0_*$. -/
theorem exists_torsion_div_curvature_of_isMulRectifyingOn {x : MulReal → MulEuclideanSpace 3}
    {p q : MulReal} (hpq : p < q) (hγ : MulVecContDiffOn 3 x (Set.Ioo p q))
    (hunit : IsMulUnitSpeedOn x (Set.Ioo p q)) (hrect : IsMulRectifyingOn x (Set.Ioo p q)) :
    ∃ c d : MulReal, c ≠ 0 ∧ ∀ s ∈ Set.Ioo p q,
      mulTorsion x s / mulCurvature x s = c * s + d ∧
        (mulTorsion x s / mulCurvature x s).val =
          Real.exp (Real.log c.val * Real.log s.val + Real.log d.val) := by
  obtain ⟨a, b, hb0, hcomp⟩ := components_and_torsion_of_isMulRectifyingOn hpq hγ hunit hrect
  have hκ := mulCurvature_pos_of_biregular isOpen_Ioo hγ hrect.isMulBiregularOn
  refine ⟨b⁻¹, a / b, inv_ne_zero hb0, fun s hs ↦ ?_⟩
  have hdiv : mulTorsion x s / mulCurvature x s = b⁻¹ * s + a / b := by
    field_simp [hb0, (hκ s hs).ne']; linear_combination -(hcomp s hs).2.2.2.1
  exact ⟨hdiv, by rw [hdiv, val_add_eq_exp, val_mul_eq_exp, Real.log_exp]⟩

private theorem ratio_of_rigidMotion_rect {x : MulReal → MulEuclideanSpace 3} {p q : MulReal}
    (hpq : p < q) (hγ : MulVecContDiffOn 3 x (Set.Ioo p q))
    (hunit : IsMulUnitSpeedOn x (Set.Ioo p q)) (hκ : ∀ s ∈ Set.Ioo p q, 0 < mulCurvature x s)
    {F : MulEuclideanSpace 3 → MulEuclideanSpace 3} (hF : IsProperMulRigidMotion F)
    (hrect : IsMulRectifyingOn (F ∘ x) (Set.Ioo p q)) :
    ∃ c d : MulReal, c ≠ 0 ∧
      ∀ s ∈ Set.Ioo p q, mulTorsion x s / mulCurvature x s = c * s + d := by
  obtain ⟨c, d, hc, hratio⟩ := exists_torsion_div_curvature_of_isMulRectifyingOn hpq
    (mulVecContDiffOn_rigidMotion hF hγ) (isMulUnitSpeedOn_rigidMotion hF
      (fun s hs ↦ hγ.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hs) hunit) hrect
  exact ⟨c, d, hc, fun s hs ↦ by
    rw [← mulTorsion_rigidMotion hF isOpen_Ioo hγ hs (hκ s hs), ← mulCurvature_rigidMotion hF
      isOpen_Ioo (hγ.of_le (by norm_num)) hs]; exact (hratio s hs).1⟩

/-- **Proposition (`\ref{chen.pr.2}` translation characterization)**: a $C^3_*$ unit-speed
biregular curve has $\tau(s)/_*\kappa(s) = c\cdot_* s +_* d$ ($c \neq 0_*$) on $(p, q)$ if and
only if some multiplicative translate $\mathbf{x}(s) -_* \mathbf{v}$ is a multiplicative
rectifying curve on $(p, q)$. -/
theorem exists_translate_isMulRectifyingOn_iff_torsion_div_curvature
    {x : MulReal → MulEuclideanSpace 3} {p q : MulReal} (hpq : p < q)
    (hγ : MulVecContDiffOn 3 x (Set.Ioo p q)) (hunit : IsMulUnitSpeedOn x (Set.Ioo p q))
    (hbireg : IsMulBiregularOn x (Set.Ioo p q)) :
    (∃ v : MulEuclideanSpace 3, IsMulRectifyingOn (fun s ↦ x s - v) (Set.Ioo p q)) ↔
      ∃ c d : MulReal, c ≠ 0 ∧ ∀ s ∈ Set.Ioo p q,
        mulTorsion x s / mulCurvature x s = c * s + d := by
  have hκ := mulCurvature_pos_of_biregular isOpen_Ioo hγ hbireg
  constructor
  · rintro ⟨v, hv⟩; exact ratio_of_rigidMotion_rect hpq hγ hunit hκ
      (isProperMulRigidMotion_add_const (-v))
      (by simpa [Function.comp_def, sub_eq_add_neg] using hv)
  · rintro ⟨c, d, hc, hratio⟩
    let b := c⁻¹; let a := d / c
    let f := fun s ↦ x s - (s + a) • mulTangent x s - b • mulBinormal x s
    have hf_deriv : ∀ s ∈ Set.Ioo p q, HasMulVecDerivAt f 0 s := fun s hs ↦ by
      have hdiff := hγ.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hs
      have hx_d := (mulTangent_of_unitSpeed hdiff (hunit s hs)).symm ▸ hdiff.hasMulVecDerivAt
      have ht_d := hasMulVecDerivAt_mulTangent isOpen_Ioo (hγ.of_le (by norm_num)) hs
        (hunit.isMulRegularOn s hs)
      have hb_d := hasMulVecDerivAt_mulBinormal isOpen_Ioo hγ hs (hκ s hs)
      rw [hunit s hs, one_mul] at ht_d hb_d
      refine ((hx_d.sub (hasMulVecDerivAt_smul (deriv_id_add_const a s) ht_d)).sub
        (hasMulVecDerivAt_smul (hasMulDerivAt_const b s) hb_d)).congr_deriv ?_
      have hrel : (s + a) * mulCurvature x s = b * mulTorsion x s := by
        have hs_eq := hratio s hs; dsimp only [a, b]
        field_simp [hc, (hκ s hs).ne'] at hs_eq ⊢; exact hs_eq.symm
      rw [one_smul, zero_smul, zero_add, smul_smul, smul_smul, mul_neg, neg_smul, hrel]; abel
    let v := f ((p + q) / 2); let F := fun w : MulEuclideanSpace 3 ↦ w + (-v)
    have hF := isProperMulRigidMotion_add_const (-v); refine ⟨v, ?_⟩
    rw [show (fun s ↦ x s - v) = F ∘ x from funext fun s ↦ sub_eq_add_neg (x s) v,
      isMulRectifyingOn_def, isMulBiregularOn_iff_mulCurvature_pos isOpen_Ioo
        ((mulVecContDiffOn_rigidMotion hF hγ).of_le (by norm_num))]
    refine ⟨fun s hs ↦ (mulCurvature_rigidMotion hF isOpen_Ioo
      (hγ.of_le (by norm_num)) hs).symm ▸ hκ s hs, fun s hs ↦ ?_⟩
    have hv : F (x s) = (s + a) • mulTangent x s + b • mulBinormal x s := by
      rw [show F (x s) = x s - v from (sub_eq_add_neg (x s) v).symm, show v = f s from
        (eq_of_hasMulVecDerivAt_zero_on_Ioo hf_deriv hs (mid_mem_Ioo hpq)).symm]
      dsimp only [f]; abel
    rw [mulPrinNormComp_def, Function.comp_apply, mulPrincipalNormal_rigidMotion hF isOpen_Ioo
        (hγ.of_le (by norm_num)) hs, show F (mulPrincipalNormal x s) - F 0 =
          mulPrincipalNormal x s by simp [F], hv, mulInner_add_left, mulInner_smul_left,
      mulInner_smul_left, (isMulRightHandedFrame_frenet (hκ s hs)).mulInner_t_n,
      (isMulRightHandedFrame_frenet (hκ s hs)).mulInner_b_n, mul_zero, mul_zero, add_zero]

/-- **Proposition (`\ref{chen.pr.2}` congruence characterization)**: a $C^3_*$ unit-speed
biregular curve satisfies $\tau(s)/_*\kappa(s) = c\cdot_* s +_* d$ ($c \neq 0_*$) on $(p, q)$ if
and only if it is multiplicatively properly congruent to a multiplicative rectifying curve on
$(p, q)$. -/
theorem exists_properMulRigidMotion_isMulRectifyingOn_iff_torsion_div_curvature
    {x : MulReal → MulEuclideanSpace 3} {p q : MulReal} (hpq : p < q)
    (hγ : MulVecContDiffOn 3 x (Set.Ioo p q)) (hunit : IsMulUnitSpeedOn x (Set.Ioo p q))
    (hbireg : IsMulBiregularOn x (Set.Ioo p q)) :
    (∃ F : MulEuclideanSpace 3 → MulEuclideanSpace 3,
        IsProperMulRigidMotion F ∧ IsMulRectifyingOn (F ∘ x) (Set.Ioo p q)) ↔
      ∃ c d : MulReal, c ≠ 0 ∧ ∀ s ∈ Set.Ioo p q,
        mulTorsion x s / mulCurvature x s = c * s + d := by
  have hκ := mulCurvature_pos_of_biregular isOpen_Ioo hγ hbireg
  refine ⟨fun ⟨F, hF, hrect⟩ ↦ ratio_of_rigidMotion_rect hpq hγ hunit hκ hF hrect,
    fun hratio ↦ ?_⟩
  obtain ⟨v, hv⟩ := (exists_translate_isMulRectifyingOn_iff_torsion_div_curvature
    hpq hγ hunit hbireg).mpr hratio
  exact ⟨fun w ↦ w + (-v), isProperMulRigidMotion_add_const (-v),
    by simpa [Function.comp_def, sub_eq_add_neg] using hv⟩

end ComponentsAndRatio

/-! ### 3. Multiplicative Distance Function and Normal-Projection Characterizations -/

section DistanceAndNormalProj

/-- **Proposition (`\ref{chen.pr.3}` multiplicative form)**: a $C^3_*$ unit-speed curve with
$\kappa > 0_*$ on $(p, q)$ is multiplicatively rectifying if and only if
$\rho(s)^{2_*} = s^{2_*} +_* e^c \cdot_* s +_* e^d$ with $d > 0$. -/
theorem isMulRectifyingOn_iff_mulDistFun_sq {x : MulReal → MulEuclideanSpace 3} {p q : MulReal}
    (hpq : p < q) (hγ : MulVecContDiffOn 3 x (Set.Ioo p q))
    (hunit : IsMulUnitSpeedOn x (Set.Ioo p q)) (hκ : ∀ s ∈ Set.Ioo p q, 0 < mulCurvature x s) :
    IsMulRectifyingOn x (Set.Ioo p q) ↔
      ∃ c d : ℝ, 0 < d ∧ ∀ s ∈ Set.Ioo p q,
        mulDistFun x s ^ 2 = s ^ 2 + mulOfReal c * s + mulOfReal d := by
  have hbireg := (isMulBiregularOn_iff_mulCurvature_pos isOpen_Ioo
    (hγ.of_le (by norm_num))).mpr hκ
  constructor
  · intro hrect
    obtain ⟨a, b, hb0, hcomp⟩ := components_and_torsion_of_isMulRectifyingOn hpq hγ hunit hrect
    refine ⟨2 * mulLog a, mulLog a ^ 2 + mulLog b ^ 2, add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (by simpa [← mulLog_inj] using hb0)), fun s hs ↦ ?_⟩
    have hf := isMulRightHandedFrame_frenet (hκ s hs)
    rw [mulDistFun_sq_eq_mulInner, eq_tan_add_binorm_of_isMulRectifyingOn isOpen_Ioo
        (hγ.of_le (by norm_num)) hrect hs,
      mulInner_ortho_comb_self hf.mulInner_t_t hf.mulInner_t_b, hf.mulInner_b_b, mul_one,
      (hcomp s hs).1, (hcomp s hs).2.2.1, mulOfReal_mul, mulOfReal_add, mulOfReal_pow,
      mulOfReal_pow, mulOfReal_mulLog, mulOfReal_mulLog,
      show mulOfReal 2 = (2 : MulReal) by rw [← mulLog_inj, mulLog_mulOfReal, mulLog_two]]; ring
  · rintro ⟨c, d, _, hsq⟩
    have htan_eq : ∀ s ∈ Set.Ioo p q, mulTanComp x s = s + mulOfReal (c / 2) := fun s hs ↦ by
      have hL := hasMulDerivAt_mulInner_self
        (hγ.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hs) (hunit.isMulRegularOn s hs)
      rw [hunit s hs, mul_one] at hL
      have hR : HasMulDerivAt (fun r ↦ r ^ 2 + mulOfReal c * r + mulOfReal d)
          (2 * s + mulOfReal c) s :=
        ((((hasMulDerivAt_id s).pow 2).add ((hasMulDerivAt_id s).const_mul (mulOfReal c))).add
          (hasMulDerivAt_const (mulOfReal d) s)).congr_deriv (by
            rw [show ((2 : ℕ) : MulReal) = 2 from rfl]; dsimp only [id]; norm_num)
      have h0 := hL.unique (hasMulDerivAt_congr_on_Ioo hR hs fun r hr ↦ by
        rw [← mulDistFun_sq_eq_mulInner, hsq r hr])
      rw [(show mulOfReal c = 2 * mulOfReal (c / 2) by
        rw [← mulLog_inj, mulLog_mul, mulLog_two, mulLog_mulOfReal, mulLog_mulOfReal]
        ring)] at h0
      exact mul_left_cancel₀ two_mulReal_ne_zero (by linear_combination h0)
    have h0 := fun s hs ↦ (hasMulDerivAt_mulTanComp_of_unitSpeed isOpen_Ioo
      (hγ.of_le (by norm_num)) hunit hs).unique (hasMulDerivAt_congr_on_Ioo
      (deriv_id_add_const (mulOfReal (c / 2)) s) hs htan_eq)
    exact ⟨hbireg, fun s hs ↦ (mul_eq_zero.mp (add_left_cancel
      ((h0 s hs).trans (add_zero 1).symm))).resolve_left (hκ s hs).ne'⟩

/-- **Proposition (`\ref{chen.pr.3}` classical exponential form, Eq. `\eqref{chen5}`)**:
$e^{(\log \rho(s))^2} = e^{(\log s)^2 + c \log s + d}$ ($d > 0$). -/
theorem isMulRectifyingOn_iff_val_mulDistFun_sq {x : MulReal → MulEuclideanSpace 3}
    {p q : MulReal} (hpq : p < q) (hγ : MulVecContDiffOn 3 x (Set.Ioo p q))
    (hunit : IsMulUnitSpeedOn x (Set.Ioo p q)) (hκ : ∀ s ∈ Set.Ioo p q, 0 < mulCurvature x s) :
    IsMulRectifyingOn x (Set.Ioo p q) ↔
      ∃ c d : ℝ, 0 < d ∧ ∀ s ∈ Set.Ioo p q,
        (mulDistFun x s ^ 2).val = Real.exp (Real.log s.val ^ 2 + c * Real.log s.val + d) := by
  rw [isMulRectifyingOn_iff_mulDistFun_sq hpq hγ hunit hκ]
  refine exists₂_congr fun c d ↦ and_congr_right fun _ ↦ forall₂_congr fun s _ ↦ ?_
  rw [← mulLog_inj, ← Real.exp_injective.eq_iff, exp_mulLog, mulLog_add, mulLog_add, mulLog_pow,
    mulLog_mul, mulLog_mulOfReal, mulLog_mulOfReal, mulLog_eq_log_val]

private theorem continuousOn_mulLog_mulCurvature {x : MulReal → MulEuclideanSpace 3}
    {p q : MulReal} (hγ : MulVecContDiffOn 3 x (Set.Ioo p q))
    (hκ : ∀ s ∈ Set.Ioo p q, 0 < mulCurvature x s) :
    ContinuousOn (fun u ↦ mulLog (mulCurvature x (mulOfReal u)))
      (Set.Ioo (mulLog p) (mulLog q)) := by
  have hd1_cd := ((mulVecContDiffOn_Ioo_iff 3 x p q).mp hγ).deriv_of_isOpen isOpen_Ioo (m := 2)
    (by norm_num)
  have hd1 := hd1_cd.continuousOn
  have hd2 := (hd1_cd.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).continuousOn
  have hinv := (hd1.norm.pow 2).inv₀ fun u hu ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr
    (InnerProductGeometry.frenetCurvature_pos_iff.mp
      (by simpa [← mulLog_lt_iff] using hκ _ (mem_Ioo_of_mulLog hu))).1)
  exact (hinv.mul ((hd2.sub (hinv.smul ((hd2.inner (𝕜 := ℝ) hd1).smul hd1))).congr
    fun u _ ↦ InnerProductGeometry.curveNormalAccel_def _ u).norm).congr fun u _ ↦ by
    rw [mulLog_mulCurvature, mulLog_mulOfReal, InnerProductGeometry.frenetCurvature_def]; rfl

private theorem continuousOn_mulLog_mulPrinNormComp {x : MulReal → MulEuclideanSpace 3}
    {p q : MulReal} (hγ : MulVecContDiffOn 3 x (Set.Ioo p q))
    (hκ : ∀ s ∈ Set.Ioo p q, 0 < mulCurvature x s) :
    ContinuousOn (fun u ↦ mulLog (mulPrinNormComp x (mulOfReal u)))
      (Set.Ioo (mulLog p) (mulLog q)) := fun u hu ↦ by
  have hs := mem_Ioo_of_mulLog hu
  have hin := hasMulDerivAt_mulInner
    (hγ.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hs).hasMulVecDerivAt
    (hasMulVecDerivAt_mulPrincipalNormal isOpen_Ioo hγ hs (hκ _ hs))
  change HasMulDerivAt (mulPrinNormComp x) _ (mulOfReal u) at hin
  rw [hasMulDerivAt_iff_hasDerivAt_log, mulLog_mulOfReal] at hin
  exact hin.continuousAt.continuousWithinAt

/-- **Proposition (`\ref{chen.pr.4}` arbitrary regular speed)**: a $C^3_*$ regular space curve
with nonvanishing curvature on $(p, q)$ is multiplicatively rectifying if and only if
$\rho(s) = \|\mathbf{x}(s)\|_*$ is nonconstant and $\|\mathbf{x}^{\perp_*}(s)\|_*$ is
constant on $(p, q)$. -/
theorem isMulRectifyingOn_iff_mulDistFun_nonconst_and_mulNormalProj_const_of_regular
    {x : MulReal → MulEuclideanSpace 3} {p q : MulReal} (hpq : p < q)
    (hγ : MulVecContDiffOn 3 x (Set.Ioo p q)) (hreg : IsMulRegularOn x (Set.Ioo p q))
    (hκ : ∀ s ∈ Set.Ioo p q, mulCurvature x s ≠ 0) :
    IsMulRectifyingOn x (Set.Ioo p q) ↔
      (¬ ∃ r : MulReal, ∀ s ∈ Set.Ioo p q, mulDistFun x s = r) ∧
        (∃ m : MulReal, ∀ s ∈ Set.Ioo p q, mulNorm (mulNormalProj x s) = m) := by
  have hκpos : ∀ s ∈ Set.Ioo p q, 0 < mulCurvature x s :=
    fun s hs ↦ (mulCurvature_pos_iff_ne_zero x s).mpr (hκ s hs)
  have hbireg := (isMulBiregularOn_iff_mulCurvature_pos isOpen_Ioo
    (hγ.of_le (by norm_num))).mpr hκpos
  constructor
  · intro hrect; refine ⟨?_, ?_⟩
    · rintro ⟨r, hr⟩; have hs₀ := mid_mem_Ioo hpq
      have htan0 : ∀ s ∈ Set.Ioo p q, mulTanComp x s = 0 := fun s hs ↦ (mul_eq_zero.mp
        ((hasMulDerivAt_mulInner_self (hγ.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hs)
          (hreg s hs)).unique (hasMulDerivAt_congr_on_Ioo (hasMulDerivAt_const (r ^ 2) s) hs
            fun t ht ↦ by rw [← mulDistFun_sq_eq_mulInner, hr t ht]))).resolve_left
        (mul_ne_zero two_mulReal_ne_zero (mt mulNorm_eq_zero_iff.mp (hreg s hs)))
      have h0 := (hasMulDerivAt_mulTanComp isOpen_Ioo (hγ.of_le (by norm_num)) hs₀
        (hreg _ hs₀)).unique (hasMulDerivAt_congr_on_Ioo (hasMulDerivAt_const 0 _) hs₀ htan0)
      rw [hrect.2 _ hs₀, mul_zero, add_zero, mul_one] at h0
      exact hreg _ hs₀ (mulNorm_eq_zero_iff.mp h0)
    · refine ⟨|mulBinormComp x ((p + q) / 2)|, fun s hs ↦ (sq_eq_sq₀ (mulNorm_nonneg _)
        (abs_nonneg _)).mp (by rw [mulNorm_mulNormalProj_sq_of_biregular (hκpos s hs),
          hrect.2 s hs, eq_of_hasMulDerivAt_zero_on_Ioo (f := mulBinormComp x) (fun r hr ↦ by
            simpa [hrect.2 r hr] using hasMulDerivAt_mulBinormComp isOpen_Ioo hγ hr
              (hκpos r hr)) hs (mid_mem_Ioo hpq), zero_pow two_ne_zero, zero_add, sq_abs])⟩
  · rintro ⟨hnonconst, ⟨m, hm⟩⟩
    have hprod : ∀ s ∈ Set.Ioo p q,
        mulTanComp x s * (mulCurvature x s * mulPrinNormComp x s) = 0 := fun s hs ↦ by
      have h0 := (hasMulDerivAt_mulInner_self (hγ.mulVecDifferentiableAt isOpen_Ioo (by norm_num)
        hs) (hreg s hs)).unique (hasMulDerivAt_congr_on_Ioo (((hasMulDerivAt_mulTanComp isOpen_Ioo
          (hγ.of_le (by norm_num)) hs (hreg s hs)).pow 2).add (hasMulDerivAt_const (m ^ 2) s))
          hs fun r hr ↦ by
            rw [mulInner_self_eq_mulTanComp_sq_add_mulNorm_mulNormalProj_sq
              (hγ.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hr) (hreg r hr), hm r hr])
      rw [show ((2 : ℕ) : MulReal) = 2 from rfl, pow_one, add_zero] at h0
      exact (mul_eq_zero.mp (show 2 * mulNorm (mulVecDeriv x s) * (mulTanComp x s *
        (mulCurvature x s * mulPrinNormComp x s)) = 0 by linear_combination h0.symm)).resolve_left
        (mul_ne_zero two_mulReal_ne_zero (mt mulNorm_eq_zero_iff.mp (hreg s hs)))
    let U : Set ℝ := Set.Ioo (mulLog p) (mulLog q)
    let h : ℝ → ℝ := fun u ↦ mulLog (mulPrinNormComp x (mulOfReal u))
    let g : ℝ → ℝ := fun u ↦ mulLog (mulCurvature x (mulOfReal u)) * h u
    have hh_cont := continuousOn_mulLog_mulPrinNormComp hγ hκpos
    have hg_cont := (continuousOn_mulLog_mulCurvature hγ hκpos).mul hh_cont
    have hOpen_ne : ∀ {φ : ℝ → ℝ}, ContinuousOn φ U → ∀ c, IsOpen {u ∈ U | φ u ≠ c} :=
      fun hφ c ↦ isOpen_iff_mem_nhds.mpr fun _ hw ↦ Filter.inter_mem (isOpen_Ioo.mem_nhds hw.1)
        ((hφ.continuousAt (isOpen_Ioo.mem_nhds hw.1)).eventually_ne hw.2)
    have hg_dich : ∀ u ∈ U, h u ≠ 0 → g u = -1 := fun u hu hne ↦ by
      have hs := mem_Ioo_of_mulLog hu
      have htan_nhd : ∀ w ∈ {w ∈ U | h w ≠ 0}, mulTanComp x (mulOfReal w) = 0 := fun w hw ↦
        (mul_eq_zero.mp (hprod _ (mem_Ioo_of_mulLog hw.1))).resolve_right (mul_ne_zero
          (hκ _ (mem_Ioo_of_mulLog hw.1)) (by simpa [h, ← mulLog_inj, mulLog_zero] using hw.2))
      have htan_d := hasMulDerivAt_mulTanComp isOpen_Ioo (hγ.of_le (by norm_num)) hs (hreg _ hs)
      rw [hasMulDerivAt_iff_hasDerivAt_log, mulLog_mulOfReal] at htan_d
      have h0 := htan_d.unique ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.mono ((hOpen_ne hh_cont 0).mem_nhds ⟨hu, hne⟩)
          fun w hw ↦ by dsimp only; rw [htan_nhd w hw, mulLog_zero]))
      have hdiff := hγ.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hs
      rw [mulLog_mul, mulLog_mulNorm, hdiff.toEuclidean_mulVecDeriv, mulLog_add, mulLog_one,
        mulLog_mul, mulLog_mulOfReal] at h0
      have hvn : ‖deriv (fun t ↦ toEuclidean (x (mulOfReal t))) u‖ ≠ 0 :=
        norm_ne_zero_iff.mpr fun hd ↦ hreg _ hs (by
          rw [← toEuclidean_inj, toEuclidean_zero, hdiff.toEuclidean_mulVecDeriv]; simpa using hd)
      dsimp only [g, h]; linarith [(mul_eq_zero.mp h0).resolve_left hvn]
    rcases isPreconnected_iff_subset_of_disjoint.mp (isPreconnected_Ioo : IsPreconnected U)
      {u ∈ U | h u ≠ 0} {u ∈ U | g u ≠ -1} (hOpen_ne hh_cont 0) (hOpen_ne hg_cont (-1))
      (fun u hu ↦ if hh0 : h u = 0 then Or.inr ⟨hu, by simp [g, hh0]⟩ else Or.inl ⟨hu, hh0⟩)
      (Set.eq_empty_iff_forall_notMem.mpr fun u ⟨_, huA, huB⟩ ↦ huB.2 (hg_dich u huA.1 huA.2))
      with hUA | hUB
    · refine False.elim (hnonconst ⟨|m|, fun s hs ↦ (sq_eq_sq₀ (mulDistFun_nonneg x s)
        (abs_nonneg m)).mp ?_⟩)
      have htan0 : mulTanComp x s = 0 := (mul_eq_zero.mp (hprod s hs)).resolve_right (mul_ne_zero
        (hκ s hs) (by simpa [h, mulOfReal_mulLog, ← mulLog_inj, mulLog_zero] using
          (hUA (mulLog_mem_Ioo hs)).2))
      rw [mulDistFun_sq_eq_mulInner, mulInner_self_eq_mulTanComp_sq_add_mulNorm_mulNormalProj_sq
        (hγ.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hs) (hreg s hs), htan0, hm s hs,
        zero_pow two_ne_zero, zero_add, sq_abs]
    · exact ⟨hbireg, fun s hs ↦ not_not.mp fun hne ↦ (hUB (mulLog_mem_Ioo hs)).2
        (hg_dich (mulLog s) (mulLog_mem_Ioo hs)
          (by simpa [h, mulOfReal_mulLog, ← mulLog_inj, mulLog_zero] using hne))⟩

/-- **Proposition (`\ref{chen.pr.4}` unit-speed version)**: a $C^3_*$ unit-speed curve with
$\kappa \neq 0_*$ on $(p, q)$ is multiplicatively rectifying if and only if $\rho(s)$ is
nonconstant and $\|\mathbf{x}^{\perp_*}(s)\|_*$ is constant on $(p, q)$. -/
theorem isMulRectifyingOn_iff_mulDistFun_nonconst_and_mulNormalProj_const
    {x : MulReal → MulEuclideanSpace 3} {p q : MulReal} (hpq : p < q)
    (hγ : MulVecContDiffOn 3 x (Set.Ioo p q)) (hunit : IsMulUnitSpeedOn x (Set.Ioo p q))
    (hκ : ∀ s ∈ Set.Ioo p q, mulCurvature x s ≠ 0) :
    IsMulRectifyingOn x (Set.Ioo p q) ↔
      (¬ ∃ r : MulReal, ∀ s ∈ Set.Ioo p q, mulDistFun x s = r) ∧
        (∃ m : MulReal, ∀ s ∈ Set.Ioo p q, mulNorm (mulNormalProj x s) = m) :=
  isMulRectifyingOn_iff_mulDistFun_nonconst_and_mulNormalProj_const_of_regular hpq hγ
    hunit.isMulRegularOn hκ

end DistanceAndNormalProj

/-! ### 4. Classification via Multiplicative Spherical Curves -/

section SphericalClassification

/-- The half-period multiplicative constant $\pi /_* 2$ expressed as $e^{\pi/2}$. -/
@[expose] noncomputable def mulPiDivTwo : MulReal := mulOfReal (Real.pi / 2)

theorem mulPiDivTwo_def : mulPiDivTwo = mulOfReal (Real.pi / 2) := rfl

private theorem mulPiDivTwo_pos : (0 : MulReal) < mulPiDivTwo := by
  rw [← mulLog_lt_iff, mulLog_zero, mulPiDivTwo_def, mulLog_mulOfReal]; positivity

private theorem zero_mem_Ioo_pi : (0 : MulReal) ∈ Set.Ioo (-mulPiDivTwo) mulPiDivTwo :=
  ⟨neg_lt_zero.mpr mulPiDivTwo_pos, mulPiDivTwo_pos⟩

private theorem cos_mulLog_pos_of_mem_Ioo {s : MulReal}
    (hs : s ∈ Set.Ioo (-mulPiDivTwo) mulPiDivTwo) : 0 < Real.cos (mulLog s) :=
  Real.cos_pos_of_mem_Ioo
    ⟨by simpa [mulPiDivTwo_def, mulLog_neg, mulLog_mulOfReal] using mulLog_lt_iff.mpr hs.1,
     by simpa [mulPiDivTwo_def, mulLog_mulOfReal] using mulLog_lt_iff.mpr hs.2⟩

private theorem cos_mulLog_ne_zero_of_Ioo {s : MulReal}
    (hs : s ∈ Set.Ioo (-mulPiDivTwo) mulPiDivTwo) : Real.cos (mulLog s) ≠ 0 :=
  (cos_mulLog_pos_of_mem_Ioo hs).ne'

private theorem mulSec_pos_of_mem_Ioo {s : MulReal}
    (hs : s ∈ Set.Ioo (-mulPiDivTwo) mulPiDivTwo) : 0 < mulSec s := by
  rw [← mulLog_lt_iff, mulLog_zero, mulLog_mulSec]
  exact inv_pos.mpr (cos_mulLog_pos_of_mem_Ioo hs)

private theorem mulArctan_mem_Ioo (r : MulReal) :
    mulArctan r ∈ Set.Ioo (-mulPiDivTwo) mulPiDivTwo := by
  rw [Set.mem_Ioo, ← mulLog_lt_iff, ← mulLog_lt_iff, mulPiDivTwo_def, mulLog_neg,
    mulLog_mulOfReal, mulLog_mulArctan]
  exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩

private theorem mulArctan_mulTan_of_Ioo {s : MulReal}
    (hs : s ∈ Set.Ioo (-mulPiDivTwo) mulPiDivTwo) : mulArctan (mulTan s) = s :=
  mulArctan_mulTan (by simpa [mulPiDivTwo_def, neg_div] using hs)

private theorem strictMonoOn_mulTan :
    StrictMonoOn mulTan (Set.Ioo (-mulPiDivTwo) mulPiDivTwo) := by
  have hreal : StrictMonoOn Real.tan (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun _ hu ↦ (Real.continuousAt_tan.mpr
      (Real.cos_pos_of_mem_Ioo hu).ne').continuousWithinAt) fun _ hu ↦ by
      rw [interior_Ioo] at hu; have hcos := Real.cos_pos_of_mem_Ioo hu
      rw [(Real.hasStrictDerivAt_tan hcos.ne').hasDerivAt.deriv]; positivity
  intro s₁ hs₁ s₂ hs₂ h12; rw [← mulLog_lt_iff, mulLog_mulTan, mulLog_mulTan]
  exact hreal (by simpa [mulPiDivTwo_def] using mulLog_mem_Ioo hs₁)
    (by simpa [mulPiDivTwo_def] using mulLog_mem_Ioo hs₂) (mulLog_lt_iff.mpr h12)

private theorem mulContDiffOn_mulTan :
    MulContDiffOn 3 mulTan (Set.Ioo (-mulPiDivTwo) mulPiDivTwo) := by
  rw [mulContDiffOn_def, mulLog_image_Ioo]; intro u hu
  exact ((Real.contDiffAt_tan.mpr (Real.cos_pos_of_mem_Ioo (by simpa [mulPiDivTwo_def] using
    hu)).ne').congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)).contDiffWithinAt

private theorem mulContDiffOn_mulCos (k : WithTop ℕ∞) : MulContDiffOn k mulCos Set.univ := by
  rw [mulContDiffOn_def, mulLog_image_univ]
  exact Real.contDiff_cos.contDiffOn.congr fun _ _ ↦ by simp

private theorem mulContDiffOn_mulSin (k : WithTop ℕ∞) : MulContDiffOn k mulSin Set.univ := by
  rw [mulContDiffOn_def, mulLog_image_univ]
  exact Real.contDiff_sin.contDiffOn.congr fun _ _ ↦ by simp

private theorem mulContDiffOn_mulSec :
    MulContDiffOn 3 mulSec (Set.Ioo (-mulPiDivTwo) mulPiDivTwo) := by
  rw [mulContDiffOn_def, mulLog_image_Ioo]
  exact (Real.contDiff_cos.contDiffOn.inv fun u hu ↦ (Real.cos_pos_of_mem_Ioo
    (by simpa [mulPiDivTwo_def] using hu)).ne').congr fun _ _ ↦ by simp

private theorem mulContDiffOn_const (k : WithTop ℕ∞) (c : MulReal) (I : Set MulReal) :
    MulContDiffOn k (fun _ ↦ c) I := by rw [mulContDiffOn_def]; exact contDiffOn_const

private theorem mulContDiffOn_mul {k : WithTop ℕ∞} {f g : MulReal → MulReal} {I : Set MulReal}
    (hf : MulContDiffOn k f I) (hg : MulContDiffOn k g I) :
    MulContDiffOn k (fun s ↦ f s * g s) I := by
  rw [mulContDiffOn_def] at hf hg ⊢; exact (hf.mul hg).congr fun _ _ ↦ by simp

/-- **Theorem (`\ref{chen.th.1}` forward)**: every $C^3_*$ unit-speed multiplicative rectifying
curve on $(p, q)$ admits a $C^3_*$ reparametrization $\mathbf{x}(\sigma(s)) =
(a \cdot_* \sec_* s) \cdot_* \mathbf{y}(s)$ on $(p', q') \subseteq (-\pi /_* 2, \pi /_* 2)$,
where $a > 0_*$ and $\mathbf{y}$ is a $C^3_*$ unit-speed curve on $\mathbb{S}_*^2$. -/
theorem exists_spherical_reparam_of_isMulRectifyingOn {x : MulReal → MulEuclideanSpace 3}
    {p q : MulReal} (hpq : p < q) (hγ : MulVecContDiffOn 3 x (Set.Ioo p q))
    (hunit : IsMulUnitSpeedOn x (Set.Ioo p q)) (hrect : IsMulRectifyingOn x (Set.Ioo p q)) :
    ∃ p' q' a : MulReal, ∃ σ : MulReal → MulReal, ∃ y : MulReal → MulEuclideanSpace 3,
      p' < q' ∧ Set.Ioo p' q' ⊆ Set.Ioo (-mulPiDivTwo) mulPiDivTwo ∧ 0 < a ∧
        StrictMonoOn σ (Set.Ioo p' q') ∧ σ '' Set.Ioo p' q' = Set.Ioo p q ∧
        MulContDiffOn 3 σ (Set.Ioo p' q') ∧ (∀ s ∈ Set.Ioo p' q', 0 < mulDeriv σ s) ∧
        MulVecContDiffOn 3 y (Set.Ioo p' q') ∧ IsMulSphericalOn y (Set.Ioo p' q') 0 1 ∧
        IsMulUnitSpeedOn y (Set.Ioo p' q') ∧
        ∀ s ∈ Set.Ioo p' q', x (σ s) = (a * mulSec s) • y s := by
  obtain ⟨a₀, b₀, hb₀, hcomp⟩ := components_and_torsion_of_isMulRectifyingOn hpq hγ hunit hrect
  have hκ := mulCurvature_pos_of_biregular isOpen_Ioo hγ hrect.isMulBiregularOn
  let a := |b₀|; have ha : 0 < a := abs_pos.mpr hb₀
  let p' := mulArctan ((p + a₀) / a); let q' := mulArctan ((q + a₀) / a)
  let σ : MulReal → MulReal := fun s ↦ a * mulTan s - a₀
  let y : MulReal → MulEuclideanSpace 3 := fun s ↦ (a⁻¹ * mulCos s) • x (σ s)
  have harc_lt {u v : MulReal} (h : u < v) : mulArctan u < mulArctan v := mulLog_lt_iff.mp (by
    simpa [mulLog_mulArctan] using Real.arctan_strictMono (mulLog_lt_iff.mpr h))
  have hp'_mem := mulArctan_mem_Ioo ((p + a₀) / a)
  have hq'_mem := mulArctan_mem_Ioo ((q + a₀) / a)
  have hsub := Set.Ioo_subset_Ioo hp'_mem.1.le hq'_mem.2.le
  have hσ_img : σ '' Set.Ioo p' q' = Set.Ioo p q := by
    ext t; refine ⟨fun ⟨s, hs, hst⟩ ↦ ?_, fun ht ↦ ⟨mulArctan ((t + a₀) / a), ⟨harc_lt
      (div_lt_div_of_pos_right (by linarith [ht.1]) ha), harc_lt (div_lt_div_of_pos_right
      (by linarith [ht.2]) ha)⟩, by dsimp [σ]; rw [mulTan_mulArctan, mul_div_cancel₀ _ ha.ne',
      add_sub_cancel_right]⟩⟩
    have h1 := strictMonoOn_mulTan hp'_mem (hsub hs) hs.1
    have h2 := strictMonoOn_mulTan (hsub hs) hq'_mem hs.2; rw [mulTan_mulArctan] at h1 h2
    rw [← hst]
    exact ⟨by nlinarith [(div_lt_iff₀ ha).mp h1], by nlinarith [(lt_div_iff₀ ha).mp h2]⟩
  have hmaps : Set.MapsTo σ (Set.Ioo p' q') (Set.Ioo p q) :=
    fun s hs ↦ hσ_img ▸ Set.mem_image_of_mem σ hs
  have hσ_cd : MulContDiffOn 3 σ (Set.Ioo p' q') := by
    have ht := mulContDiffOn_mulTan.mono hsub; rw [mulContDiffOn_def] at ht ⊢
    exact (((contDiffOn_const (c := mulLog a)).mul ht).sub
      (contDiffOn_const (c := mulLog a₀))).congr fun _ _ ↦ by simp [σ]
  have hσ_deriv : ∀ s ∈ Set.Ioo p' q', HasMulDerivAt σ (a * mulSec s ^ 2) s := fun s hs ↦ by
    simpa using ((hasMulDerivAt_mulTan (cos_mulLog_ne_zero_of_Ioo (hsub hs))).const_mul a).sub
      (hasMulDerivAt_const a₀ s)
  have hy_cd : MulVecContDiffOn 3 y (Set.Ioo p' q') :=
    mulVecContDiffOn_smul (mulContDiffOn_mul (mulContDiffOn_const 3 a⁻¹ _)
      ((mulContDiffOn_mulCos 3).mono (Set.subset_univ _))) (hγ.comp hσ_cd hmaps)
  have hinv_sec : ∀ s ∈ Set.Ioo p' q', a * mulSec s * (a⁻¹ * mulCos s) = 1 := fun s hs ↦ by
    rw [← mulLog_inj, mulLog_mul, mulLog_mul, mulLog_mul, mulLog_inv, mulLog_mulSec,
      mulLog_mulCos, mulLog_one]; field_simp [show mulLog a ≠ 0 by
      simpa [← mulLog_inj] using ha.ne', cos_mulLog_ne_zero_of_Ioo (hsub hs)]
  have hxy : ∀ s ∈ Set.Ioo p' q', x (σ s) = (a * mulSec s) • y s :=
    fun s hs ↦ by dsimp only [y]; rw [smul_smul, hinv_sec s hs, one_smul]
  have hy_in : ∀ s ∈ Set.Ioo p' q', mulInner (y s) (y s) = 1 := fun s hs ↦ by
    have hm := hmaps hs
    have hx_in : mulInner (x (σ s)) (x (σ s)) = (a * mulSec s) ^ 2 := by
      rw [mulInner_self_eq_mulTanComp_sq_add_mulNorm_mulNormalProj_sq
          (hγ.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hm) (hunit.isMulRegularOn _ hm),
        mulNorm_mulNormalProj_sq_of_biregular (hκ _ hm), hrect.2 _ hm, (hcomp _ hm).1,
        (hcomp _ hm).2.2.1, zero_pow two_ne_zero, zero_add, show σ s + a₀ = a * mulTan s by
          dsimp [σ]; ring, mul_pow a, mul_pow a,
        mulSec_sq_eq_one_add_mulTan_sq (cos_mulLog_ne_zero_of_Ioo (hsub hs))]
      dsimp only [a]; rw [sq_abs]; ring
    dsimp only [y]; rw [mulInner_smul_left, mulInner_smul_right, hx_in,
      show a⁻¹ * mulCos s * (a⁻¹ * mulCos s * (a * mulSec s) ^ 2) =
        (a * mulSec s * (a⁻¹ * mulCos s)) ^ 2 by ring, hinv_sec s hs, one_pow]
  have hy_unit : IsMulUnitSpeedOn y (Set.Ioo p' q') := fun s hs ↦ by
    have hy_d := hy_cd.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hs
    have heq := (hasMulVecDerivAt_comp (hγ.mulVecDifferentiableAt isOpen_Ioo (by norm_num)
      (hmaps hs)).hasMulVecDerivAt (hσ_deriv s hs)).unique (hasMulVecDerivAt_congr_on_Ioo
      (hasMulVecDerivAt_smul ((hasMulDerivAt_mulSec (cos_mulLog_ne_zero_of_Ioo
        (hsub hs))).const_mul a) hy_d.hasMulVecDerivAt) hs hxy)
    have hLin : mulInner ((a * mulSec s ^ 2) • mulVecDeriv x (σ s))
        ((a * mulSec s ^ 2) • mulVecDeriv x (σ s)) = (a * mulSec s ^ 2) ^ 2 := by
      rw [mulInner_smul_left, mulInner_smul_right, ← mulNorm_sq, hunit _ (hmaps hs), one_pow]
      ring
    rw [heq, mulInner_ortho_comb_self (hy_in s hs)
      (mulInner_deriv_zero_of_const hy_d hs hy_in)] at hLin
    rw [mulNorm_def, sub_eq_zero.mp ((mul_eq_zero.mp (by
      linear_combination hLin + (a * mulSec s) ^ 2 * mulSec_sq_eq_one_add_mulTan_sq
        (cos_mulLog_ne_zero_of_Ioo (hsub hs)) : (a * mulSec s) ^ 2 *
        (mulInner (mulVecDeriv y s) (mulVecDeriv y s) - 1) = 0)).resolve_left
      (pow_ne_zero 2 (mul_ne_zero ha.ne' (mulSec_pos_of_mem_Ioo (hsub hs)).ne'))), mulSqrt_one]
  exact ⟨p', q', a, σ, y, harc_lt (div_lt_div_of_pos_right (by linarith) ha), hsub, ha,
    fun _ hs₁ _ hs₂ h12 ↦ sub_lt_sub_right (mul_lt_mul_of_pos_left (strictMonoOn_mulTan
      (hsub hs₁) (hsub hs₂) h12) ha) a₀, hσ_img, hσ_cd, fun s hs ↦ by
      rw [(hσ_deriv s hs).mulDeriv]; exact mul_pos ha
        (pow_pos (mulSec_pos_of_mem_Ioo (hsub hs)) 2), hy_cd,
    fun s hs ↦ by rw [mem_mulSphere_iff, sub_zero, mulNorm_def, hy_in s hs, mulSqrt_one],
    hy_unit, hxy⟩

private theorem mulSec_smul_frame_facts {y : MulReal → MulEuclideanSpace 3} {p q a : MulReal}
    (hsub : Set.Ioo p q ⊆ Set.Ioo (-mulPiDivTwo) mulPiDivTwo) (ha : 0 < a)
    (hy_cd : MulVecContDiffOn 3 y (Set.Ioo p q)) (hy_sph : IsMulSphericalOn y (Set.Ioo p q) 0 1)
    (hy_unit : IsMulUnitSpeedOn y (Set.Ioo p q)) :
    let x := fun s ↦ (a * mulSec s) • y s
    MulVecContDiffOn 3 x (Set.Ioo p q) ∧
      ∀ s ∈ Set.Ioo p q,
        let w := mulCross (y s) (mulVecDeriv y s)
        let β := mulInner (mulVecDeriv2 y s) w
        IsMulRightHandedFrame (y s) (mulVecDeriv y s) w ∧
          mulVecDeriv x s = (a * mulSec s * mulTan s) • y s + (a * mulSec s) • mulVecDeriv y s ∧
          mulNorm (mulVecDeriv x s) = a * mulSec s ^ 2 ∧ mulCurvature y s ^ 2 = 1 + β ^ 2 ∧
          mulVecDeriv2 x s = (2 * mulTan s) • mulVecDeriv x s + (a * mulSec s * β) • w := by
  intro x
  have hy_in : ∀ s ∈ Set.Ioo p q, mulInner (y s) (y s) = 1 :=
    fun s hs ↦ by rw [← mulNorm_sq, ← sub_zero (y s), hy_sph s hs, one_pow]
  have hy_orth : ∀ s ∈ Set.Ioo p q, mulInner (y s) (mulVecDeriv y s) = 0 := fun s hs ↦
    mulInner_deriv_zero_of_const (hy_cd.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hs) hs
      hy_in
  have hy'_in : ∀ s ∈ Set.Ioo p q, mulInner (mulVecDeriv y s) (mulVecDeriv y s) = 1 :=
    fun s hs ↦ by rw [← mulNorm_sq, hy_unit s hs, one_pow]
  have hx_d1 : ∀ s ∈ Set.Ioo p q,
      mulVecDeriv x s = (a * mulSec s * mulTan s) • y s + (a * mulSec s) • mulVecDeriv y s :=
    fun s hs ↦ (hasMulVecDerivAt_smul (((hasMulDerivAt_mulSec
      (cos_mulLog_ne_zero_of_Ioo (hsub hs))).const_mul a).congr_deriv (mul_assoc _ _ _).symm)
      (hy_cd.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hs).hasMulVecDerivAt).mulVecDeriv
  refine ⟨mulVecContDiffOn_smul (mulContDiffOn_mul (mulContDiffOn_const 3 a _)
    (mulContDiffOn_mulSec.mono hsub)) hy_cd, fun s hs ↦ ?_⟩
  let u := y s; let v := mulVecDeriv y s; let w := mulCross u v
  let β := mulInner (mulVecDeriv2 y s) w
  have hcos := cos_mulLog_ne_zero_of_Ioo (hsub hs)
  have hsec_sq := mulSec_sq_eq_one_add_mulTan_sq hcos
  have hf : IsMulRightHandedFrame u v w :=
    ⟨(isMulUnitary_iff_mulInner_self u).mpr (hy_in s hs), hy_unit s hs, hy_orth s hs, rfl⟩
  have hyd := hy_cd.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hs
  have hy'd := (mulVecContDiffOn_mulVecDeriv (m := 2) hy_cd isOpen_Ioo
    (by norm_num)).mulVecDifferentiableAt isOpen_Ioo (by norm_num) hs
  have hy''_u : mulInner (mulVecDeriv2 y s) u = -1 := by
    have h0 := (hasMulDerivAt_mulInner hyd.hasMulVecDerivAt hy'd.hasMulVecDerivAt).unique
      (hasMulDerivAt_congr_on_Ioo (hasMulDerivAt_const 0 s) hs hy_orth)
    rw [hy'_in s hs, ← mulVecDeriv2_def, mulInner_comm u] at h0; linear_combination h0
  have hy''_v : mulInner (mulVecDeriv2 y s) v = 0 := by
    rw [mulVecDeriv2_def, mulInner_comm]; exact mulInner_deriv_zero_of_const hy'd hs hy'_in
  have hy''_eq : mulVecDeriv2 y s = (-1 : MulReal) • u + β • w := by
    simpa [hy''_u, hy''_v] using hf.eq_mulInner_smul_add (mulVecDeriv2 y s)
  have hκ_sq : mulCurvature y s ^ 2 = 1 + β ^ 2 := by
    rw [mulCurvature_of_unitSpeed isOpen_Ioo (hy_cd.of_le (by norm_num)) hy_unit hs, mulNorm_sq,
      hy''_eq, mulInner_ortho_comb_self hf.mulInner_t_t hf.mulInner_t_b, hf.mulInner_b_b]; ring
  have hx_norm : mulNorm (mulVecDeriv x s) = a * mulSec s ^ 2 :=
    (sq_eq_sq₀ (mulNorm_nonneg _) (mul_nonneg ha.le (sq_nonneg _))).mp <| by
      rw [mulNorm_sq, hx_d1 s hs, mulInner_ortho_comb_self hf.mulInner_t_t hf.mulInner_t_n,
        hf.mulInner_n_n]; linear_combination -(a * mulSec s) ^ 2 * hsec_sq
  have hx_d2 : mulVecDeriv2 x s = (2 * mulTan s) • mulVecDeriv x s + (a * mulSec s * β) • w := by
    have hsec_d := ((hasMulDerivAt_mulSec hcos).const_mul a).congr_deriv (mul_assoc _ _ _).symm
    refine (hasMulVecDerivAt_congr_on_Ioo (((hasMulVecDerivAt_smul (hsec_d.mul
      (hasMulDerivAt_mulTan hcos)) hyd.hasMulVecDerivAt).add (hasMulVecDerivAt_smul hsec_d
      hy'd.hasMulVecDerivAt)).congr_deriv ?_) hs hx_d1).mulVecDeriv
    rw [hx_d1 s hs, ← mulVecDeriv2_def, hy''_eq]; dsimp only [u, v, w, β]
    apply MulEuclideanSpace.ext; funext i; simp only [add_coord, smul_coord]
    linear_combination (y s).coord i * (a * mulSec s) * hsec_sq
  exact ⟨hf, hx_d1 s hs, hx_norm, hκ_sq, hx_d2⟩

/-- **Theorem (`\ref{chen.th.1}` biregularity criterion)**:
$\mathbf{x}(s) = (a \cdot_* \sec_* s) \cdot_* \mathbf{y}(s)$ is multiplicatively biregular on
$(p, q)$ if and only if $\kappa_{\mathbf{y}}(s) > 1_*$ everywhere on $(p, q)$. -/
theorem isMulBiregularOn_mulSec_smul_iff_gt_one_curvature
    {y : MulReal → MulEuclideanSpace 3} {p q a : MulReal}
    (hsub : Set.Ioo p q ⊆ Set.Ioo (-mulPiDivTwo) mulPiDivTwo) (ha : 0 < a)
    (hy_cd : MulVecContDiffOn 3 y (Set.Ioo p q)) (hy_sph : IsMulSphericalOn y (Set.Ioo p q) 0 1)
    (hy_unit : IsMulUnitSpeedOn y (Set.Ioo p q)) :
    let x := fun s ↦ (a * mulSec s) • y s
    IsMulBiregularOn x (Set.Ioo p q) ↔ ∀ s ∈ Set.Ioo p q, 1 < mulCurvature y s := by
  intro x; obtain ⟨_, hfacts⟩ := mulSec_smul_frame_facts hsub ha hy_cd hy_sph hy_unit
  rw [isMulBiregularOn_iff_mulCross_ne_zero]; refine forall₂_congr fun s hs ↦ ?_
  obtain ⟨hf, hx1, _, hκ_sq, hx2⟩ := hfacts s hs
  let β := mulInner (mulVecDeriv2 y s) (mulCross (y s) (mulVecDeriv y s))
  have hcr : mulCross (mulVecDeriv x s) (mulVecDeriv2 x s) = ((a * mulSec s) ^ 2 * β) • y s +
      (-(a * mulSec s * (a * mulSec s * mulTan s) * β)) • mulVecDeriv y s +
      (0 : MulReal) • mulCross (y s) (mulVecDeriv y s) := by
    rw [hx2, mulCross_add_right, mulCross_smul_right, mulCross_self, smul_zero, zero_add,
      mulCross_smul_right, hx1, mulCross_add_left, mulCross_smul_left, mulCross_smul_left,
      show mulCross (y s) (mulCross (y s) (mulVecDeriv y s)) = -mulVecDeriv y s by
        rw [mulCross_anticomm, hf.mulCross_b_t], hf.mulCross_n_b]; module
  have hsq : 1 < mulCurvature y s ↔ 1 < mulCurvature y s ^ 2 := ⟨fun h ↦ by nlinarith,
    fun h ↦ by by_contra l; nlinarith [not_lt.mp l, mulCurvature_nonneg y s]⟩
  rw [hcr, ne_eq, hsq, hκ_sq]
  refine ⟨fun h0 ↦ by by_contra l; exact h0 (by simp [show β = 0 from by
    by_contra z; nlinarith [sq_pos_of_ne_zero z, not_lt.mp l]]), fun h1 h0 ↦ ?_⟩
  linarith [sq_eq_zero_iff.mpr ((mul_eq_zero.mp
    (hf.eq_zero_of_linear_comb_eq_zero h0).1).resolve_left (pow_ne_zero 2 (mul_ne_zero ha.ne'
    (mulSec_pos_of_mem_Ioo (hsub hs)).ne')))]

/-- **Theorem (`\ref{chen.th.1}` converse biconditional)**: for a $C^3_*$ unit-speed spherical
curve $\mathbf{y}$ on $(p, q) \subseteq (-\pi /_* 2, \pi /_* 2)$,
$\mathbf{x}(s) = (a \cdot_* \sec_* s) \cdot_* \mathbf{y}(s)$ ($a > 0_*$) is multiplicatively
rectifying on $(p, q)$ if and only if $\kappa_{\mathbf{y}}(s) > 1_*$ everywhere on $(p, q)$. -/
theorem isMulRectifyingOn_mulSec_smul_iff_gt_one_curvature
    {y : MulReal → MulEuclideanSpace 3} {p q a : MulReal} (hpq : p < q)
    (hsub : Set.Ioo p q ⊆ Set.Ioo (-mulPiDivTwo) mulPiDivTwo) (ha : 0 < a)
    (hy_cd : MulVecContDiffOn 3 y (Set.Ioo p q)) (hy_sph : IsMulSphericalOn y (Set.Ioo p q) 0 1)
    (hy_unit : IsMulUnitSpeedOn y (Set.Ioo p q)) :
    let x := fun s ↦ (a * mulSec s) • y s
    IsMulRectifyingOn x (Set.Ioo p q) ↔ ∀ s ∈ Set.Ioo p q, 1 < mulCurvature y s := by
  intro x; obtain ⟨hx_cd, hfacts⟩ := mulSec_smul_frame_facts hsub ha hy_cd hy_sph hy_unit
  have hbir := isMulBiregularOn_mulSec_smul_iff_gt_one_curvature hsub ha hy_cd hy_sph hy_unit
  dsimp only at hbir; refine ⟨fun hrect ↦ hbir.mp hrect.isMulBiregularOn, fun hκy ↦ ?_⟩
  have hbireg := hbir.mpr hκy
  refine (isMulRectifyingOn_iff_mulDistFun_nonconst_and_mulNormalProj_const_of_regular hpq hx_cd
    hbireg.isMulRegularOn ((isMulBiregularOn_iff_mulCurvature_ne_zero isOpen_Ioo
      (hx_cd.of_le (by norm_num))).mp hbireg)).mpr ⟨?_, ⟨a, fun s hs ↦ ?_⟩⟩
  · rintro ⟨r, hr⟩; obtain ⟨s, hs, hs0⟩ := ne_mem_Ioo hpq 0
    have hd := ((hasMulDerivAt_mulSec (cos_mulLog_ne_zero_of_Ioo (hsub hs))).const_mul a).unique
      (hasMulDerivAt_congr_on_Ioo (hasMulDerivAt_const r s) hs fun t ht ↦ by
        rw [← mul_one (a * mulSec t), ← hy_sph t ht, sub_zero,
          ← abs_of_pos (mul_pos ha (mulSec_pos_of_mem_Ioo (hsub ht))), ← mulNorm_smul]
        exact (mulDistFun_def x t).symm ▸ hr t ht)
    have htan0 : mulTan s = 0 := (mul_eq_zero.mp (by linear_combination hd :
      (a * mulSec s) * mulTan s = 0)).resolve_left
      (mul_ne_zero ha.ne' (mulSec_pos_of_mem_Ioo (hsub hs)).ne')
    exact hs0 (by
      simpa [← mulLog_inj, mulArctan_mulTan_of_Ioo (hsub hs)] using congrArg mulArctan htan0)
  · obtain ⟨hf, hx1, hxnorm, _, _⟩ := hfacts s hs
    have hdiff := hx_cd.mulVecDifferentiableAt isOpen_Ioo (by norm_num) hs
    have hxin : mulInner (x s) (x s) = (a * mulSec s) ^ 2 := by
      dsimp only [x]; rw [mulInner_smul_left, mulInner_smul_right, hf.mulInner_t_t]; ring
    have htan_in : mulTanComp x s = a * mulTan s := by
      rw [mulTanComp_def, mulTangent_eq_div_mulNorm hdiff, mulInner_smul_right, hxnorm, hx1]
      dsimp only [x]; rw [mulInner_smul_left, mulInner_add_right, mulInner_smul_right,
        mulInner_smul_right, hf.mulInner_t_t, hf.mulInner_t_n]
      field_simp [ha.ne', (mulSec_pos_of_mem_Ioo (hsub hs)).ne']; ring
    have heq := mulInner_self_eq_mulTanComp_sq_add_mulNorm_mulNormalProj_sq hdiff
      (hbireg.isMulRegularOn s hs); rw [hxin, htan_in] at heq
    exact (sq_eq_sq₀ (mulNorm_nonneg _) ha.le).mp (by
      linear_combination -heq + a ^ 2 * mulSec_sq_eq_one_add_mulTan_sq
        (cos_mulLog_ne_zero_of_Ioo (hsub hs)))

/-- **Theorem (`\ref{chen.th.1}` converse)**: if $\mathbf{y}$ is a $C^3_*$ unit-speed spherical
curve on $(p, q) \subseteq (-\pi /_* 2, \pi /_* 2)$ with $\kappa_{\mathbf{y}} > 1_*$, then
$\mathbf{x}(s) = (a \cdot_* \sec_* s) \cdot_* \mathbf{y}(s)$ ($a > 0_*$) is multiplicatively
rectifying on $(p, q)$. -/
theorem isMulRectifyingOn_mulSec_smul_of_spherical
    {y : MulReal → MulEuclideanSpace 3} {p q a : MulReal} (hpq : p < q)
    (hsub : Set.Ioo p q ⊆ Set.Ioo (-mulPiDivTwo) mulPiDivTwo) (ha : 0 < a)
    (hy_cd : MulVecContDiffOn 3 y (Set.Ioo p q)) (hy_sph : IsMulSphericalOn y (Set.Ioo p q) 0 1)
    (hy_unit : IsMulUnitSpeedOn y (Set.Ioo p q)) (hκ : ∀ s ∈ Set.Ioo p q, 1 < mulCurvature y s) :
    IsMulRectifyingOn (fun s ↦ (a * mulSec s) • y s) (Set.Ioo p q) :=
  (isMulRectifyingOn_mulSec_smul_iff_gt_one_curvature hpq hsub ha hy_cd hy_sph hy_unit).mpr hκ

end SphericalClassification

/-! ### 5. Flagship Introductory Curve and Errata Counterexamples -/

section FlagshipExampleAndErrata

/-- The multiplicative spherical small circle of Section 4 (lines 663–666):
$\mathbf{y}(s) = (e^{1/\sqrt{2}}, e^{\frac{1}{\sqrt{2}}\cos(\log s^{\sqrt{2}})},
e^{\frac{1}{\sqrt{2}}\sin(\log s^{\sqrt{2}})})$. -/
@[expose] noncomputable def exampleSmallCircleSpherical (s : MulReal) : MulEuclideanSpace 3 :=
  ⟨![mulOfReal (1 / Real.sqrt 2),
     mulOfReal ((1 / Real.sqrt 2) * Real.cos (Real.log (s.val ^ Real.sqrt 2))),
     mulOfReal ((1 / Real.sqrt 2) * Real.sin (Real.log (s.val ^ Real.sqrt 2)))]⟩

theorem exampleSmallCircleSpherical_def (s : MulReal) :
    exampleSmallCircleSpherical s =
      ⟨![mulOfReal (1 / Real.sqrt 2),
         mulOfReal ((1 / Real.sqrt 2) * Real.cos (Real.log (s.val ^ Real.sqrt 2))),
         mulOfReal ((1 / Real.sqrt 2) * Real.sin (Real.log (s.val ^ Real.sqrt 2)))]⟩ := rfl

private noncomputable def smallCircleEuc (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![1 / Real.sqrt 2, (1 / Real.sqrt 2) * Real.cos (Real.sqrt 2 * u),
    (1 / Real.sqrt 2) * Real.sin (Real.sqrt 2 * u)]

private theorem toEuclideanCurve_exampleSmallCircleSpherical :
    toEuclideanCurve exampleSmallCircleSpherical = smallCircleEuc := by
  ext u i; rw [toEuclideanCurve_def, toEuclidean_apply, exampleSmallCircleSpherical_def]
  have hlog (f : ℝ → ℝ) : mulLog (mulOfReal ((1 / Real.sqrt 2) *
      f (Real.log ((mulOfReal u).val ^ Real.sqrt 2)))) =
      (1 / Real.sqrt 2) * f (Real.sqrt 2 * u) := by
    rw [mulLog_mulOfReal, val_mulOfReal, Real.log_rpow (Real.exp_pos u), Real.log_exp]
  fin_cases i <;> [simp [smallCircleEuc]; exact hlog _; exact hlog _]

private theorem norm_sq_toLp3 (a b c : ℝ) :
    ‖(toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs]

private theorem hasDerivAt_toLp3 {f₀ f₁ f₂ : ℝ → ℝ} {f₀' f₁' f₂' u : ℝ}
    (h₀ : HasDerivAt f₀ f₀' u) (h₁ : HasDerivAt f₁ f₁' u) (h₂ : HasDerivAt f₂ f₂' u) :
    HasDerivAt (fun t ↦ (toLp 2 ![f₀ t, f₁ t, f₂ t] : EuclideanSpace ℝ (Fin 3)))
      (toLp 2 ![f₀', f₁', f₂']) u := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]; intro i
  rw [show PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L ContinuousLinearMap.toSpanSingleton ℝ
      (toLp 2 ![f₀', f₁', f₂'] : EuclideanSpace ℝ (Fin 3)) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![f₀', f₁', f₂'] : Fin 3 → ℝ) i) from by ext; simp,
    ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i <;> assumption

private theorem hasDerivAt_smallCircleEuc (u : ℝ) :
    HasDerivAt smallCircleEuc
      (toLp 2 ![0, -Real.sin (Real.sqrt 2 * u), Real.cos (Real.sqrt 2 * u)]) u := by
  have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hu := (hasDerivAt_id u).const_mul (Real.sqrt 2)
  have h1 := ((Real.hasDerivAt_cos (Real.sqrt 2 * u)).comp u hu).const_mul (1 / Real.sqrt 2)
  have h2 := ((Real.hasDerivAt_sin (Real.sqrt 2 * u)).comp u hu).const_mul (1 / Real.sqrt 2)
  exact hasDerivAt_toLp3 (hasDerivAt_const u _) (h1.congr_deriv (by field_simp [hsq2]))
    (h2.congr_deriv (by field_simp [hsq2]))

private theorem hasDerivAt_deriv_smallCircleEuc (u : ℝ) :
    HasDerivAt (deriv smallCircleEuc) (toLp 2 ![0, -(Real.sqrt 2 * Real.cos (Real.sqrt 2 * u)),
      -(Real.sqrt 2 * Real.sin (Real.sqrt 2 * u))]) u := by
  rw [show deriv smallCircleEuc = fun t ↦ toLp 2 ![0, -Real.sin (Real.sqrt 2 * t),
      Real.cos (Real.sqrt 2 * t)] from funext fun t ↦ (hasDerivAt_smallCircleEuc t).deriv]
  have hu := (hasDerivAt_id u).const_mul (Real.sqrt 2)
  exact hasDerivAt_toLp3 (hasDerivAt_const u _)
    (((Real.hasDerivAt_sin (Real.sqrt 2 * u)).comp u hu).neg.congr_deriv (by ring))
    (((Real.hasDerivAt_cos (Real.sqrt 2 * u)).comp u hu).congr_deriv (by ring))

theorem exampleSmallCircleSpherical_mem_unitMulSphere2 (s : MulReal) :
    exampleSmallCircleSpherical s ∈ unitMulSphere2 := by
  rw [mem_unitMulSphere2_iff, ← mulLog_inj, mulLog_mulNorm, mulLog_one]
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [← toEuclideanCurve_mulLog, toEuclideanCurve_exampleSmallCircleSpherical, smallCircleEuc,
    norm_sq_toLp3, mul_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  linear_combination (1 / 2 : ℝ) * Real.cos_sq_add_sin_sq (Real.sqrt 2 * mulLog s)

theorem isMulSphericalOn_exampleSmallCircleSpherical :
    IsMulSphericalOn exampleSmallCircleSpherical Set.univ 0 1 := fun s _ ↦ by
  simpa [unitMulSphere2_def] using exampleSmallCircleSpherical_mem_unitMulSphere2 s

theorem mulVecContDiffOn_exampleSmallCircleSpherical :
    MulVecContDiffOn 3 exampleSmallCircleSpherical Set.univ := by
  rw [mulVecContDiffOn_iff_contDiffOn, toEuclideanCurve_exampleSmallCircleSpherical]
  refine ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_)).contDiffOn
  fin_cases i <;> [exact contDiff_const;
    exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id));
    exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))]

theorem isMulUnitSpeedOn_exampleSmallCircleSpherical :
    IsMulUnitSpeedOn exampleSmallCircleSpherical Set.univ := by
  rw [isMulUnitSpeedOn_iff_euclidean (fun _ _ ↦
    mulVecContDiffOn_exampleSmallCircleSpherical.mulVecDifferentiableAt isOpen_univ
      (by norm_num) trivial)]
  intro s _
  rw [toEuclideanCurve_exampleSmallCircleSpherical, (hasDerivAt_smallCircleEuc (mulLog s)).deriv]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [norm_sq_toLp3, neg_sq, zero_pow two_ne_zero, zero_add, Real.sin_sq_add_cos_sq, one_pow])

theorem mulCurvature_exampleSmallCircleSpherical (s : MulReal) :
    mulCurvature exampleSmallCircleSpherical s = mulOfReal (Real.sqrt 2) := by
  rw [mulCurvature_of_unitSpeed isOpen_univ
      (mulVecContDiffOn_exampleSmallCircleSpherical.of_le (by norm_num))
      isMulUnitSpeedOn_exampleSmallCircleSpherical trivial, mulNorm_eq_mulOfReal_norm,
    mulVecContDiffOn_exampleSmallCircleSpherical.toEuclidean_mulVecDeriv2
      isOpen_univ (by norm_num) trivial, toEuclideanCurve_exampleSmallCircleSpherical,
    (hasDerivAt_deriv_smallCircleEuc (mulLog s)).deriv]
  congr 1; rw [← Real.sqrt_sq (norm_nonneg _)]; congr 1
  rw [norm_sq_toLp3, neg_sq, neg_sq, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  linear_combination 2 * Real.cos_sq_add_sin_sq (Real.sqrt 2 * mulLog s)

theorem one_lt_mulCurvature_exampleSmallCircleSpherical (s : MulReal) :
    1 < mulCurvature exampleSmallCircleSpherical s := by
  rw [mulCurvature_exampleSmallCircleSpherical, ← mulLog_lt_iff, mulLog_one, mulLog_mulOfReal]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

/-- The flagship introductory multiplicative rectifying curve of Eq. `\eqref{intro3}`:
$\mathbf{x}(s) = \sec_* s \cdot_* \mathbf{y}(s)$. -/
@[expose] noncomputable def introMulRectifyingCurve (s : MulReal) : MulEuclideanSpace 3 :=
  mulSec s • exampleSmallCircleSpherical s

theorem introMulRectifyingCurve_def (s : MulReal) :
    introMulRectifyingCurve s = mulSec s • exampleSmallCircleSpherical s := rfl

theorem val_introMulRectifyingCurve (s : MulReal) :
    ((introMulRectifyingCurve s).coord 0).val =
        Real.exp ((Real.cos (Real.log s.val))⁻¹ / Real.sqrt 2) ∧
      ((introMulRectifyingCurve s).coord 1).val =
        Real.exp ((Real.cos (Real.log s.val))⁻¹ * Real.cos (Real.log (s.val ^ Real.sqrt 2)) /
          Real.sqrt 2) ∧
      ((introMulRectifyingCurve s).coord 2).val =
        Real.exp ((Real.cos (Real.log s.val))⁻¹ * Real.sin (Real.log (s.val ^ Real.sqrt 2)) /
          Real.sqrt 2) := by
  simp only [introMulRectifyingCurve_def, exampleSmallCircleSpherical_def, smul_coord,
    val_mul_eq_exp, val_mulOfReal, Real.log_exp, mulLog_eq_log_val, mulSec_def, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> ring

theorem mulVecContDiffOn_introMulRectifyingCurve :
    MulVecContDiffOn 3 introMulRectifyingCurve (Set.Ioo (-mulPiDivTwo) mulPiDivTwo) :=
  mulVecContDiffOn_smul mulContDiffOn_mulSec
    (mulVecContDiffOn_exampleSmallCircleSpherical.mono (Set.subset_univ _))

theorem isMulRectifyingOn_introMulRectifyingCurve :
    IsMulRectifyingOn introMulRectifyingCurve (Set.Ioo (-mulPiDivTwo) mulPiDivTwo) := by
  simpa only [one_mul, ← introMulRectifyingCurve_def] using
    isMulRectifyingOn_mulSec_smul_of_spherical (a := 1)
    (neg_lt_self mulPiDivTwo_pos) Set.Subset.rfl zero_lt_one
    (mulVecContDiffOn_exampleSmallCircleSpherical.mono (Set.subset_univ _))
    (isMulSphericalOn_exampleSmallCircleSpherical.mono (Set.subset_univ _))
    (isMulUnitSpeedOn_exampleSmallCircleSpherical.mono (Set.subset_univ _))
    fun s _ ↦ one_lt_mulCurvature_exampleSmallCircleSpherical s

private theorem mulArcLength_introMulRectifyingCurve {s : MulReal}
    (hs : s ∈ Set.Ioo (-mulPiDivTwo) mulPiDivTwo) :
    mulArcLength introMulRectifyingCurve 0 s = mulTan s := by
  have hfacts := (mulSec_smul_frame_facts (a := 1) Set.Subset.rfl zero_lt_one
    (mulVecContDiffOn_exampleSmallCircleSpherical.mono (Set.subset_univ _))
    (isMulSphericalOn_exampleSmallCircleSpherical.mono (Set.subset_univ _))
    (isMulUnitSpeedOn_exampleSmallCircleSpherical.mono (Set.subset_univ _))).2
  have h0 := eq_of_hasMulDerivAt_zero_on_Ioo (fun r hr ↦ by
    have ha := mulArcLength_hasMulDerivAt (mulVecContDiffOn_introMulRectifyingCurve.of_le
      (by norm_num)) zero_mem_Ioo_pi hr
    have hn := (hfacts r hr).2.2.1; simp only [one_mul] at hn
    change mulNorm (mulVecDeriv introMulRectifyingCurve r) = mulSec r ^ 2 at hn
    rw [hn] at ha; simpa using ha.sub (hasMulDerivAt_mulTan (cos_mulLog_ne_zero_of_Ioo hr)))
    hs zero_mem_Ioo_pi
  have htan0 : mulTan 0 = 0 := by rw [← mulLog_inj, mulLog_mulTan, mulLog_zero, Real.tan_zero]
  rw [mulArcLength_self, htan0, sub_zero] at h0; exact sub_eq_zero.mp h0

private theorem exists_introReparam :
    ∃ σ : MulReal → MulReal, σ '' Set.univ = Set.Ioo (-mulPiDivTwo) mulPiDivTwo ∧
      (∀ s : MulReal, mulArcLength introMulRectifyingCurve 0 (σ s) = s) ∧
      MulContDiffOn 3 σ Set.univ ∧ (∀ s : MulReal, 0 < mulDeriv σ s) ∧
      IsMulUnitSpeedOn (introMulRectifyingCurve ∘ σ) Set.univ := by
  have hdom : mulArcLength introMulRectifyingCurve 0 '' Set.Ioo (-mulPiDivTwo) mulPiDivTwo =
      Set.univ := Set.eq_univ_iff_forall.mpr fun t ↦ ⟨mulArctan t, mulArctan_mem_Ioo t, by
    rw [mulArcLength_introMulRectifyingCurve (mulArctan_mem_Ioo t), mulTan_mulArctan]⟩
  have h := exists_mulArcLength_reparam (k := (3 : WithTop ℕ∞)) (by norm_num) (by norm_num)
    mulVecContDiffOn_introMulRectifyingCurve
    isMulRectifyingOn_introMulRectifyingCurve.isMulBiregularOn.isMulRegularOn zero_mem_Ioo_pi
  dsimp only at h; rw [hdom] at h; obtain ⟨σ, _, _, himg, hsσ, _, hcd, hpos, hunit⟩ := h.2.2.2.2
  exact ⟨σ, himg, fun s ↦ hsσ s trivial, hcd, fun s ↦ hpos s trivial, hunit⟩

private noncomputable def introReparam : MulReal → MulReal := Classical.choose exists_introReparam

private theorem introReparam_eq (s : MulReal) : introReparam s = mulArctan s := by
  have hs := Classical.choose_spec exists_introReparam
  have hmem := hs.1 ▸ Set.mem_image_of_mem introReparam (Set.mem_univ s)
  have heq : mulArcLength introMulRectifyingCurve 0 (introReparam s) = s := hs.2.1 s
  rw [← mulArctan_mulTan_of_Ioo hmem, ← mulArcLength_introMulRectifyingCurve hmem, heq]

/-- Unit-speed multiplicative arc-length reparametrization of `introMulRectifyingCurve` over
$\mathbb{R}_*$, constructed via `exists_mulArcLength_reparam`. -/
noncomputable def introUnitSpeedMulRectifyingCurve (s : MulReal) : MulEuclideanSpace 3 :=
  introMulRectifyingCurve (introReparam s)

theorem introUnitSpeedMulRectifyingCurve_eq (s : MulReal) :
    introUnitSpeedMulRectifyingCurve s = introMulRectifyingCurve (mulArctan s) := by
  dsimp only [introUnitSpeedMulRectifyingCurve]; rw [introReparam_eq]

theorem mulVecContDiffOn_introUnitSpeedMulRectifyingCurve :
    MulVecContDiffOn 3 introUnitSpeedMulRectifyingCurve Set.univ :=
  mulVecContDiffOn_introMulRectifyingCurve.comp (Classical.choose_spec exists_introReparam).2.2.1
    fun _ _ ↦ (Classical.choose_spec exists_introReparam).1 ▸ Set.mem_image_of_mem _ trivial

theorem isMulUnitSpeedOn_introUnitSpeedMulRectifyingCurve :
    IsMulUnitSpeedOn introUnitSpeedMulRectifyingCurve Set.univ :=
  (Classical.choose_spec exists_introReparam).2.2.2.2

theorem isMulRectifyingOn_introUnitSpeedMulRectifyingCurve :
    IsMulRectifyingOn introUnitSpeedMulRectifyingCurve Set.univ :=
  have hs := Classical.choose_spec exists_introReparam
  isMulRectifyingOn_comp isOpen_Ioo isOpen_univ (mulVecContDiffOn_introMulRectifyingCurve.of_le
    (by norm_num)) (hs.2.2.1.of_le (by norm_num)) (fun _ _ ↦ hs.1 ▸ Set.mem_image_of_mem _
    trivial) (fun s _ ↦ hs.2.2.2.1 s) isMulRectifyingOn_introMulRectifyingCurve

private theorem mulDistFun_sq_introUnitSpeed (s : MulReal) :
    mulDistFun introUnitSpeedMulRectifyingCurve s ^ 2 = s ^ 2 + 1 := by
  rw [mulDistFun_def, introUnitSpeedMulRectifyingCurve_eq, introMulRectifyingCurve_def,
    mulNorm_smul, mem_unitMulSphere2_iff.mp (exampleSmallCircleSpherical_mem_unitMulSphere2 _),
    mul_one, sq_abs, mulSec_sq_eq_one_add_mulTan_sq_of_mem_Ioo
      (by simpa [mulPiDivTwo_def, neg_div] using mulArctan_mem_Ioo s), mulTan_mulArctan, add_comm]

private theorem mulTanComp_introUnitSpeed (s : MulReal) :
    mulTanComp introUnitSpeedMulRectifyingCurve s = s := by
  have hL := hasMulDerivAt_mulInner_self
    (mulVecContDiffOn_introUnitSpeedMulRectifyingCurve.mulVecDifferentiableAt
      isOpen_univ (by norm_num) (s := s) trivial)
    (isMulUnitSpeedOn_introUnitSpeedMulRectifyingCurve.isMulRegularOn s trivial)
  rw [isMulUnitSpeedOn_introUnitSpeedMulRectifyingCurve s trivial, mul_one] at hL
  exact mul_left_cancel₀ two_mulReal_ne_zero (hL.unique (hasMulDerivAt_congr_on_Ioo (by
    simpa using ((hasMulDerivAt_id s).pow 2).add (hasMulDerivAt_const 1 s) :
      HasMulDerivAt (fun r : MulReal ↦ r ^ 2 + 1) (2 * s) s)
    (⟨by linarith, by linarith⟩ : s ∈ Set.Ioo (s - 1) (s + 1)) fun r _ ↦ by
      rw [← mulDistFun_sq_eq_mulInner, mulDistFun_sq_introUnitSpeed r]))

private theorem ratio_introUnitSpeed :
    ∃ c : MulReal, c ^ 2 = 1 ∧ ∀ s : MulReal,
      mulTorsion introUnitSpeedMulRectifyingCurve s /
        mulCurvature introUnitSpeedMulRectifyingCurve s = c * s := by
  let γ := introUnitSpeedMulRectifyingCurve; let b := mulBinormComp γ 0
  have hκ : ∀ s : MulReal, 0 < mulCurvature γ s := fun s ↦ mulCurvature_pos_of_biregular
    isOpen_univ mulVecContDiffOn_introUnitSpeedMulRectifyingCurve
    isMulRectifyingOn_introUnitSpeedMulRectifyingCurve.isMulBiregularOn s trivial
  have hb_sq : b ^ 2 = 1 := by
    have h0 := mulDistFun_sq_introUnitSpeed 0
    rwa [mulDistFun_sq_eq_mulInner, eq_tan_add_binorm_of_isMulRectifyingOn isOpen_univ
        (mulVecContDiffOn_introUnitSpeedMulRectifyingCurve.of_le (by norm_num))
        isMulRectifyingOn_introUnitSpeedMulRectifyingCurve trivial,
      mulTanComp_introUnitSpeed 0, zero_smul, zero_add, mulInner_smul_left, mulInner_smul_right,
      (isMulRightHandedFrame_frenet (hκ 0)).mulInner_b_b, mul_one, zero_pow two_ne_zero,
      zero_add, ← sq] at h0
  refine ⟨b⁻¹, by rw [inv_pow, hb_sq, inv_one], fun s ↦ ?_⟩
  let J := Set.Ioo (min (0 : MulReal) s - 1) (max 0 s + 1)
  have h0m : 0 ∈ J := ⟨by linarith [min_le_left (0 : MulReal) s], by linarith [le_max_left 0 s]⟩
  have hsm : s ∈ J := ⟨by linarith [min_le_right 0 s], by linarith [le_max_right 0 s]⟩
  obtain ⟨a₁, b₁, hb₁, hcomp⟩ := components_and_torsion_of_isMulRectifyingOn
    (lt_trans h0m.1 h0m.2) (mulVecContDiffOn_introUnitSpeedMulRectifyingCurve.mono
      (Set.subset_univ _)) (isMulUnitSpeedOn_introUnitSpeedMulRectifyingCurve.mono
      (Set.subset_univ _)) (isMulRectifyingOn_introUnitSpeedMulRectifyingCurve.mono
      (Set.subset_univ _))
  have ha₁ : a₁ = 0 := by simpa [mulTanComp_introUnitSpeed 0] using (hcomp 0 h0m).1.symm
  have hrel := (hcomp s hsm).2.2.2.1
  rw [ha₁, add_zero, show b₁ = b from (hcomp 0 h0m).2.2.1.symm] at hrel
  rw [div_eq_iff (hκ s).ne', mul_assoc]; dsimp only [γ]
  rw [hrel, ← mul_assoc, inv_mul_cancel₀ (fun h ↦ by simp [h] at hb_sq), one_mul]

/-- **Counterexample (Erratum 3 to `\ref{chen.pr.1}`)**: `introUnitSpeedMulRectifyingCurve` is
$C^3_*$, unit-speed, and multiplicatively rectifying on all of $\mathbb{R}_*$, yet its
multiplicative torsion vanishes at $0_*$. -/
theorem counterexample_chen_pr_1_torsion_zero_at_origin :
    MulVecContDiffOn 3 introUnitSpeedMulRectifyingCurve Set.univ ∧
      IsMulUnitSpeedOn introUnitSpeedMulRectifyingCurve Set.univ ∧
      IsMulRectifyingOn introUnitSpeedMulRectifyingCurve Set.univ ∧
      mulTorsion introUnitSpeedMulRectifyingCurve 0 = 0 :=
  ⟨mulVecContDiffOn_introUnitSpeedMulRectifyingCurve,
    isMulUnitSpeedOn_introUnitSpeedMulRectifyingCurve,
    isMulRectifyingOn_introUnitSpeedMulRectifyingCurve,
    let ⟨_, _, hr⟩ := ratio_introUnitSpeed
    (div_eq_zero_iff.mp (by simpa using hr 0)).resolve_right (mulCurvature_pos_of_biregular
      isOpen_univ mulVecContDiffOn_introUnitSpeedMulRectifyingCurve
      isMulRectifyingOn_introUnitSpeedMulRectifyingCurve.isMulBiregularOn 0 trivial).ne'⟩

/-- **Counterexample (Erratum 4 formula typo in `\ref{chen.pr.2}`)**: on
`introUnitSpeedMulRectifyingCurve`, $\tau /_* \kappa = c \cdot_* s +_* d$ holds globally with
$c \in \{1_*, -1_*\}$, $d = 0_*$, yet the literal formula $e^{c \log s + \log d}$ differs from
$(\tau(s)/_*\kappa(s))$ at $s = e^1$ because $c \neq \log c$. -/
theorem counterexample_chen_pr_2_exp_typo :
    (∃ c d : MulReal, c ≠ 0 ∧
      ∀ s : MulReal,
        mulTorsion introUnitSpeedMulRectifyingCurve s /
          mulCurvature introUnitSpeedMulRectifyingCurve s = c * s + d) ∧
    ∀ c d : MulReal,
      (∀ s : MulReal,
        mulTorsion introUnitSpeedMulRectifyingCurve s /
          mulCurvature introUnitSpeedMulRectifyingCurve s = c * s + d) →
      Real.exp (c.val * Real.log (mulOfReal 1).val + Real.log d.val) ≠
        (mulTorsion introUnitSpeedMulRectifyingCurve (mulOfReal 1) /
          mulCurvature introUnitSpeedMulRectifyingCurve (mulOfReal 1)).val := by
  obtain ⟨c₀, hc₀_sq, hratio⟩ := ratio_introUnitSpeed
  refine ⟨⟨c₀, 0, fun h0 ↦ by simp [h0] at hc₀_sq, fun s ↦ by rw [hratio s, add_zero]⟩,
    fun c d hcd heq ↦ ?_⟩
  have hd0 : d = 0 := by simpa using (hcd 0).symm.trans (hratio 0)
  have hc_eq : c = c₀ := by simpa [hd0] using (hcd 1).symm.trans (hratio 1)
  rw [hcd (mulOfReal 1), mulOfReal_one, mul_one, hd0, add_zero, val_zero, Real.log_one, add_zero,
    val_one, Real.log_exp, mul_one] at heq
  have heq' : c.val = Real.log c.val := by
    have := congrArg Real.log heq; rwa [Real.log_exp] at this
  rcases sq_eq_one_iff.mp (hc_eq ▸ hc₀_sq) with rfl | rfl
  · rw [val_one, Real.log_exp] at heq'; linarith [Real.add_one_lt_exp one_ne_zero]
  · rw [val_neg_one, Real.log_exp] at heq'; linarith [Real.exp_pos (-1 : ℝ)]

/-- **Counterexample (Erratum 4 untranslated converse to `\ref{chen.pr.2}`)**: translating
`introUnitSpeedMulRectifyingCurve` by `mulStdBasis 3 0` yields a $C^3_*$ unit-speed biregular
curve satisfying $\tau /_* \kappa = c \cdot_* s +_* d$ ($c \neq 0_*$) that is not
multiplicatively rectifying. -/
theorem counterexample_chen_pr_2_untranslated_converse :
    ∃ (γ : MulReal → MulEuclideanSpace 3),
      MulVecContDiffOn 3 γ Set.univ ∧ IsMulUnitSpeedOn γ Set.univ ∧
        IsMulBiregularOn γ Set.univ ∧
        (∃ c d : MulReal, c ≠ 0 ∧ ∀ s : MulReal, mulTorsion γ s / mulCurvature γ s = c * s + d) ∧
        ¬ IsMulRectifyingOn γ Set.univ := by
  let γ₀ := introUnitSpeedMulRectifyingCurve; let v₀ := mulStdBasis 3 0
  let F : MulEuclideanSpace 3 → MulEuclideanSpace 3 := fun w ↦ w + v₀
  have hF := isProperMulRigidMotion_add_const v₀; let γ := F ∘ γ₀
  have hγ₀_cd := mulVecContDiffOn_introUnitSpeedMulRectifyingCurve
  have hγ₀_cd2 : MulVecContDiffOn 2 γ₀ Set.univ := hγ₀_cd.of_le (by norm_num)
  have hγ₀_u := isMulUnitSpeedOn_introUnitSpeedMulRectifyingCurve
  have hγ_cd := mulVecContDiffOn_rigidMotion hF hγ₀_cd
  have hκ_pos : ∀ s : MulReal, 0 < mulCurvature γ₀ s := fun s ↦ mulCurvature_pos_of_biregular
    isOpen_univ hγ₀_cd isMulRectifyingOn_introUnitSpeedMulRectifyingCurve.1 s trivial
  obtain ⟨c, d, hc, hratio⟩ := counterexample_chen_pr_2_exp_typo.1
  refine ⟨γ, hγ_cd, isMulUnitSpeedOn_rigidMotion hF
      (fun _ _ ↦ hγ₀_cd.mulVecDifferentiableAt isOpen_univ (by norm_num) trivial) hγ₀_u,
    (isMulBiregularOn_iff_mulCurvature_pos isOpen_univ (hγ_cd.of_le (by norm_num))).mpr
      fun s _ ↦ (mulCurvature_rigidMotion hF isOpen_univ hγ₀_cd2 trivial).symm ▸ hκ_pos s,
    ⟨c, d, hc, fun s ↦ by rw [mulTorsion_rigidMotion hF isOpen_univ hγ₀_cd trivial (hκ_pos s),
      mulCurvature_rigidMotion hF isOpen_univ hγ₀_cd2 trivial]; exact hratio s⟩, fun hrect ↦ ?_⟩
  have hcoord0 : ∀ u : ℝ,
      mulLog ((γ₀ (mulOfReal u)).coord 0) = Real.sqrt (1 + u ^ 2) / Real.sqrt 2 := fun u ↦ by
    rw [show γ₀ = introUnitSpeedMulRectifyingCurve from rfl, introUnitSpeedMulRectifyingCurve_eq,
      introMulRectifyingCurve_def, smul_coord, mulLog_mul, mulLog_mulSec, mulLog_mulArctan,
      mulLog_mulOfReal, Real.cos_arctan, one_div, inv_inv, exampleSmallCircleSpherical_def]
    simp [mulLog_mulOfReal, div_eq_mul_inv]
  have hd1 : ∀ u : ℝ, mulLog ((mulVecDeriv γ₀ (mulOfReal u)).coord 0) =
      u / (Real.sqrt (1 + u ^ 2) * Real.sqrt 2) := fun u ↦ by
    have hdiv : HasDerivAt (fun t ↦ mulLog ((γ₀ (mulOfReal t)).coord 0))
        (u / (Real.sqrt (1 + u ^ 2) * Real.sqrt 2)) u :=
      (((((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_id u).pow 2)).sqrt
        (by positivity : (0 : ℝ) < 1 + u ^ 2).ne').div_const
        (Real.sqrt 2)).congr_of_eventuallyEq (Eventually.of_forall hcoord0)).congr_deriv
        (by simp; ring)
    rw [mulVecDeriv_coord, mulDeriv_def, mulLog_mulOfReal, mulLog_mulOfReal, hdiv.deriv]
  have hd2 : HasDerivAt (fun t ↦ mulLog ((mulVecDeriv γ₀ (mulOfReal t)).coord 0))
      (1 / Real.sqrt 2) 0 := by
    have hden := (((hasDerivAt_const 0 (1 : ℝ)).add ((hasDerivAt_id 0).pow 2)).sqrt
      (by norm_num)).mul_const (Real.sqrt 2)
    exact (((hasDerivAt_id 0).mul (hden.inv (by dsimp; positivity))).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by simpa [div_eq_mul_inv] using hd1 t)).congr_deriv (by simp)
  have hn0 : (mulPrincipalNormal γ₀ 0).coord 0 ≠ 0 := by
    rw [mulPrincipalNormal_of_unitSpeed isOpen_univ hγ₀_cd2 hγ₀_u trivial, smul_coord,
      ← mulCurvature_of_unitSpeed isOpen_univ hγ₀_cd2 hγ₀_u trivial]
    exact mul_ne_zero (div_ne_zero one_ne_zero (hκ_pos 0).ne') (by
      rw [ne_eq, ← mulLog_inj, mulLog_zero, mulVecDeriv2_def, mulVecDeriv_coord, mulDeriv_def,
        mulLog_zero, mulLog_mulOfReal, hd2.deriv]; positivity)
  have hpn0 := hrect.2 0 trivial; dsimp only [γ] at hpn0
  rw [mulPrinNormComp_def, Function.comp_apply,
    mulPrincipalNormal_rigidMotion hF isOpen_univ hγ₀_cd2 trivial,
    show F (mulPrincipalNormal γ₀ 0) - F 0 = mulPrincipalNormal γ₀ 0 by simp [F],
    show F (γ₀ 0) = γ₀ 0 + v₀ from rfl, mulInner_add_left, ← mulPrinNormComp_def,
    isMulRectifyingOn_introUnitSpeedMulRectifyingCurve.2 0 trivial, zero_add, mulInner_eq_sum,
    Fin.sum_univ_three] at hpn0
  simp only [v₀, mulStdBasis_coord, Fin.isValue, ↓reduceIte, one_mul, Fin.reduceEq, zero_mul,
    add_zero] at hpn0; exact hn0 hpn0

/-- **Counterexample (Erratum 5 to `\ref{chen.th.1}`)**: for the multiplicative great circle
$\mathbf{y}(s) = (\cos_* s, \sin_* s, 0_*)$ on $\mathbb{S}_*^2$ (which has $\kappa_{\mathbf{y}}
\equiv 1_*$, not $> 1_*$), $(1_* \cdot_* \sec_* s) \cdot_* \mathbf{y}(s)$ traces a multiplicative
line through $\mathbf{e}_1$ parallel to $\mathbf{e}_2$, has $\kappa_{\mathbf{x}} \equiv 0_*$,
and is neither biregular nor rectifying. -/
theorem counterexample_chen_th_1_great_circle_collinear :
    ∃ y x : MulReal → MulEuclideanSpace 3,
      let I := Set.Ioo (-mulPiDivTwo) mulPiDivTwo
      MulVecContDiffOn 3 y I ∧ IsMulSphericalOn y I 0 1 ∧ IsMulUnitSpeedOn y I ∧
        (∀ s ∈ I, mulCurvature y s = 1) ∧
        (∀ s ∈ I, x s = (1 * mulSec s) • y s) ∧
        (∀ s ∈ I, x s ∈ mulLine (mulStdBasis 3 0) (mulStdBasis 3 1)) ∧
        (∀ s ∈ I, mulCurvature x s = 0) ∧
        ¬ IsMulBiregularOn x I ∧ ¬ IsMulRectifyingOn x I := by
  let y : MulReal → MulEuclideanSpace 3 := fun s ↦ ⟨![mulCos s, mulSin s, 0]⟩
  let x : MulReal → MulEuclideanSpace 3 := fun s ↦ (1 * mulSec s) • y s
  let I := Set.Ioo (-mulPiDivTwo) mulPiDivTwo
  have hy_cd : MulVecContDiffOn 3 y Set.univ := by
    rw [mulVecContDiffOn_iff_coord]; intro i; fin_cases i <;> [exact mulContDiffOn_mulCos 3;
      exact mulContDiffOn_mulSin 3; exact mulContDiffOn_const 3 0 _]
  have hy_d1 : ∀ s : MulReal, HasMulVecDerivAt y ⟨![-mulSin s, mulCos s, 0]⟩ s := fun s i ↦ by
    fin_cases i <;> [exact hasMulDerivAt_mulCos s; exact hasMulDerivAt_mulSin s;
      exact hasMulDerivAt_const 0 s]
  have hy_d2 : ∀ s : MulReal,
      HasMulVecDerivAt (mulVecDeriv y) ⟨![-mulCos s, -mulSin s, 0]⟩ s := fun s i ↦ by
    rw [show mulVecDeriv y = fun t ↦ ⟨![-mulSin t, mulCos t, 0]⟩ from
      funext fun t ↦ (hy_d1 t).mulVecDeriv]
    fin_cases i <;> [exact (hasMulDerivAt_mulSin s).neg; exact hasMulDerivAt_mulCos s;
      exact hasMulDerivAt_const 0 s]
  have hnorm (a b : MulReal) (h : a ^ 2 + b ^ 2 = 1) : mulNorm ⟨![a, b, 0]⟩ = 1 := by
    rw [mulNorm_def, mulInner_eq_sum, Fin.sum_univ_three]; simp [add_zero, ← sq, h, mulSqrt_one]
  have hy_sph : IsMulSphericalOn y I 0 1 := fun s _ ↦ by
    rw [mem_mulSphere_iff, sub_zero]; exact hnorm _ _ (mulCos_sq_add_mulSin_sq s)
  have hy_unit : IsMulUnitSpeedOn y I := fun s _ ↦ by
    rw [(hy_d1 s).mulVecDeriv]; exact hnorm _ _ (by rw [neg_sq, add_comm, mulCos_sq_add_mulSin_sq])
  have hy_κ : ∀ s ∈ I, mulCurvature y s = 1 := fun s hs ↦ by
    rw [mulCurvature_of_unitSpeed isOpen_Ioo ((hy_cd.mono (Set.subset_univ _)).of_le
      (by norm_num)) hy_unit hs, mulVecDeriv2_def, (hy_d2 s).mulVecDeriv]
    exact hnorm _ _ (by rw [neg_sq, neg_sq, mulCos_sq_add_mulSin_sq])
  have hx_eq : ∀ s ∈ I, x s = ⟨![1, mulTan s, 0]⟩ := fun s hs ↦ by
    have hcos := cos_mulLog_ne_zero_of_Ioo hs
    refine MulEuclideanSpace.ext (funext fun i ↦ ?_); match i with
    | ⟨0, _⟩ => dsimp [x, y]; rw [one_mul, ← mulLog_inj, mulLog_mul, mulLog_mulSec, mulLog_mulCos,
        mulLog_one, inv_mul_cancel₀ hcos]
    | ⟨1, _⟩ => dsimp [x, y]; rw [one_mul, ← mulLog_inj, mulLog_mul, mulLog_mulSec, mulLog_mulSin,
        mulLog_mulTan, Real.tan_eq_sin_div_cos, div_eq_inv_mul]
    | ⟨2, _⟩ => simp [x, y]
  have hx_cd : MulVecContDiffOn 3 x I :=
    mulVecContDiffOn_smul (mulContDiffOn_mul (mulContDiffOn_const 3 1 I) mulContDiffOn_mulSec)
      (hy_cd.mono (Set.subset_univ _))
  have hx_κ : ∀ s ∈ I, mulCurvature x s = 0 := fun s hs ↦ by
    have hdz (j : Fin 3) (c : MulReal) (hc : ∀ r ∈ I, (x r).coord j = c) :
        (mulVecDeriv x s).coord j = 0 ∧ (mulVecDeriv2 x s).coord j = 0 :=
      have hd1 : ∀ r ∈ I, (mulVecDeriv x r).coord j = 0 := fun r hr ↦
        (hasMulDerivAt_congr_on_Ioo (hasMulDerivAt_const c r) hr hc).mulDeriv
      ⟨hd1 s hs, by rw [mulVecDeriv2_def, mulVecDeriv_coord]; exact
        (hasMulDerivAt_congr_on_Ioo (hasMulDerivAt_const (0 : MulReal) s) hs hd1).mulDeriv⟩
    obtain ⟨hx'0, hx''0⟩ := hdz 0 1 fun t ht ↦ congrArg (·.coord 0) (hx_eq t ht)
    obtain ⟨hx'2, hx''2⟩ := hdz 2 0 fun t ht ↦ congrArg (·.coord 2) (hx_eq t ht)
    have hcr : mulCross (mulVecDeriv x s) (mulVecDeriv2 x s) = 0 := by
      refine MulEuclideanSpace.ext (funext fun i ↦ mulLog_inj.mp (Real.exp_injective ?_))
      rw [zero_coord, exp_mulLog, exp_mulLog, val_zero]
      match i with
      | 0 => rw [val_mulCross_zero, hx'2, hx''2]; simp
      | 1 => rw [val_mulCross_one, hx'2, hx''2, hx'0, hx''0]; simp
      | 2 => rw [val_mulCross_two, hx'0, hx''0]; simp
    rw [← mulLog_inj, mulLog_mulCurvature, mulLog_zero,
      InnerProductGeometry.frenetCurvature_eq_norm_crossProduct_div,
      ← hx_cd.toEuclidean_mulVecDeriv isOpen_Ioo (by norm_num) hs,
      ← hx_cd.toEuclidean_mulVecDeriv2 isOpen_Ioo (by norm_num) hs,
      ← InnerProductGeometry.cross3_def, ← toEuclidean_mulCross, hcr, toEuclidean_zero,
      norm_zero, zero_div]
  have hx_nb : ¬ IsMulBiregularOn x I := fun h ↦ (hx_κ 0 zero_mem_Ioo_pi).not_gt
    (mulCurvature_pos_of_biregular isOpen_Ioo hx_cd h 0 zero_mem_Ioo_pi)
  refine ⟨y, x, hy_cd.mono (Set.subset_univ _), hy_sph, hy_unit, hy_κ, fun _ _ ↦ rfl,
    fun s hs ↦ ⟨mulTan s, MulEuclideanSpace.ext (funext fun i ↦ by
      rw [hx_eq s hs]; fin_cases i <;> simp)⟩,
    hx_κ, hx_nb, fun hrect ↦ hx_nb hrect.isMulBiregularOn⟩

end FlagshipExampleAndErrata

end Papers.arxiv_2307_16782
