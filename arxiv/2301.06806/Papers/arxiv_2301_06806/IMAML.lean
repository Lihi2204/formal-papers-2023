module

public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Convex.ConjugateSmoothness
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# iMAML Meta-Objective: Nonconvexity and Nonsmoothness Counterexamples

Formalization of Section 2.3 (Theorems 1 and 2) of Konstantin Mishchenko, Slavomír Hanzely, and
Peter Richtárik, *Convergence of First-Order Algorithms for Meta-Learning with Moreau Envelopes*
(`arXiv:2301.06806v1`, `arxiv.tex`).

For a real-valued task loss `f : H → ℝ` on a real Hilbert space `H` and regularization stepsize
`α > 0`, the implicit MAML (iMAML) meta-objective is `φ(x) = f (z(x))`, where
`z(x) = TauCeti.proximalMap (fun w ↦ (f w : EReal)) α.toNNReal x` minimizes
`z ↦ f(z) + ‖z - x‖ ^ 2 / (2 * α)` and satisfies the implicit fixed-point equation
`z(x) = x - α • ∇ f (z(x))` whenever `f` is convex and Fréchet differentiable. We establish:

1. **General Hilbert-space iMAML meta-objective and fixed-point characterization**:
   `imamlMetaObj`, `imamlMetaObj_def`, `imamlMetaObj_apply`, `imamlProx_fixedPoint`, and
   `imamlMetaObj_eq_apply_sub_smul_grad`.
2. **Nonconvexity of iMAML**: for the convex function
   `imamlNonconvexBase : ℝ → ℝ` with `4 / 3`-Lipschitz gradient and `4`-Lipschitz Hessian,
   `imamlMetaObj imamlNonconvexBase α` fails to be convex on `ℝ` for every `α > 0`. The same
   conclusion lifts to `EuclideanSpace ℝ (Fin d)` for every `0 < d`.
3. **Nonsmoothness of iMAML**: for the convex function
   `imamlNonsmoothBase x = (1 / 2) * x ^ 2 + Real.cos x` with `2`-Lipschitz gradient and
   `1`-Lipschitz Hessian, `imamlMetaObj imamlNonsmoothBase α` fails to have a globally Lipschitz
   gradient for every `α > 0`. The same conclusion lifts to `EuclideanSpace ℝ (Fin d)` for every
   `0 < d`.

## Main declarations

- **General Hilbert-space iMAML interface**:
  `Papers.arxiv_2301_06806.imamlMetaObj`, `Papers.arxiv_2301_06806.imamlMetaObj_def`,
  `Papers.arxiv_2301_06806.imamlMetaObj_apply`,
  `Papers.arxiv_2301_06806.imamlProx_fixedPoint`,
  `Papers.arxiv_2301_06806.imamlMetaObj_eq_apply_sub_smul_grad`.
- **Nonconvexity counterexample (Theorem 1)**:
  `Papers.arxiv_2301_06806.imamlNonconvexBase`,
  `Papers.arxiv_2301_06806.imamlNonconvexBase_def`,
  `Papers.arxiv_2301_06806.imamlNonconvexDeriv`,
  `Papers.arxiv_2301_06806.imamlNonconvexDeriv_def`,
  `Papers.arxiv_2301_06806.imamlNonconvexHess`,
  `Papers.arxiv_2301_06806.imamlNonconvexHess_def`,
  `Papers.arxiv_2301_06806.hasDerivAt_imamlNonconvexBase`,
  `Papers.arxiv_2301_06806.hasDerivAt_imamlNonconvexDeriv`,
  `Papers.arxiv_2301_06806.convexOn_imamlNonconvexBase`,
  `Papers.arxiv_2301_06806.hasLipschitzGrad_imamlNonconvexBase`,
  `Papers.arxiv_2301_06806.hasLipschitzHessian_imamlNonconvexBase`,
  `Papers.arxiv_2301_06806.not_convexOn_imamlMetaObj_nonconvex`,
  `Papers.arxiv_2301_06806.th_imaml_nonconvex`,
  `Papers.arxiv_2301_06806.th_imaml_nonconvex_euclidean`.
- **Nonsmoothness counterexample (Theorem 2)**:
  `Papers.arxiv_2301_06806.imamlNonsmoothBase`,
  `Papers.arxiv_2301_06806.imamlNonsmoothBase_def`,
  `Papers.arxiv_2301_06806.imamlNonsmoothBase_apply`,
  `Papers.arxiv_2301_06806.hasDerivAt_imamlNonsmoothBase`,
  `Papers.arxiv_2301_06806.hasDerivAt_imamlNonsmoothDeriv`,
  `Papers.arxiv_2301_06806.convexOn_imamlNonsmoothBase`,
  `Papers.arxiv_2301_06806.hasLipschitzGrad_imamlNonsmoothBase`,
  `Papers.arxiv_2301_06806.hasLipschitzHessian_imamlNonsmoothBase`,
  `Papers.arxiv_2301_06806.not_hasLipschitzGrad_imamlMetaObj_nonsmooth`,
  `Papers.arxiv_2301_06806.th_imaml_nonsmooth`,
  `Papers.arxiv_2301_06806.th_imaml_nonsmooth_euclidean`.

## Source correspondence

From `arxiv.tex`:

- Section 2.3 (`\label{sec:imaml}`, lines 296–318): `Papers.arxiv_2301_06806.imamlMetaObj`,
  `Papers.arxiv_2301_06806.imamlProx_fixedPoint`,
  `Papers.arxiv_2301_06806.imamlMetaObj_eq_apply_sub_smul_grad`.
- Theorem 1 (`\label{th:imaml_nonconvex}`, lines 312–314; proof lines 907–980):
  `Papers.arxiv_2301_06806.imamlNonconvexBase`,
  `Papers.arxiv_2301_06806.convexOn_imamlNonconvexBase`,
  `Papers.arxiv_2301_06806.hasLipschitzGrad_imamlNonconvexBase`,
  `Papers.arxiv_2301_06806.hasLipschitzHessian_imamlNonconvexBase`,
  `Papers.arxiv_2301_06806.not_convexOn_imamlMetaObj_nonconvex`,
  `Papers.arxiv_2301_06806.th_imaml_nonconvex`,
  `Papers.arxiv_2301_06806.th_imaml_nonconvex_euclidean`.
- Theorem 2 (`\label{th:imaml_nonsmooth}`, lines 316–318; proof lines 982–1012):
  `Papers.arxiv_2301_06806.imamlNonsmoothBase`,
  `Papers.arxiv_2301_06806.convexOn_imamlNonsmoothBase`,
  `Papers.arxiv_2301_06806.hasLipschitzGrad_imamlNonsmoothBase`,
  `Papers.arxiv_2301_06806.hasLipschitzHessian_imamlNonsmoothBase`,
  `Papers.arxiv_2301_06806.not_hasLipschitzGrad_imamlMetaObj_nonsmooth`,
  `Papers.arxiv_2301_06806.th_imaml_nonsmooth`,
  `Papers.arxiv_2301_06806.th_imaml_nonsmooth_euclidean`.

## Formalization Notes

In the proof of `\label{th:imaml_nonconvex}` (lines 971–977 of `arxiv.tex`), the displayed formula
for `\nabla^2 \varphi(x)` omits the scalar factor `\nabla f(z(x))` on the first term, and testing
at the single point `z = 0.4` yields nonconvexity only for `\alpha > 75/2249` (or with the restored
factor `f'(0.4) = 14/375`, for `\alpha` above a positive threshold). Evaluating near the inflection
point `z_1 = 1/3` where `f''(1/3) = 0` and `f'(1/3) = 1/27 > 0` proves nonconvexity of
`imamlMetaObj imamlNonconvexBase α` for every `α > 0`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace TauCeti

/-- Compatibility alias for `PaperLib.Optimization.HasLipschitzHessian`. -/
abbrev HasLipschitzHessian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (ρ : ℝ) (f : E → ℝ) : Prop :=
  PaperLib.Optimization.HasLipschitzHessian ρ f

end TauCeti

namespace Papers.arxiv_2301_06806

/-! ### General Hilbert-space iMAML meta-objective and proximal fixed point -/

section IMAMLDef

variable {H : Type*} [NormedAddCommGroup H]

/-- The iMAML meta-objective `φ(x) = f (z(x))` on a normed additive commutative group `H`, where
`z(x) = TauCeti.proximalMap (fun w ↦ (f w : EReal)) α.toNNReal x` is the proximal operator of `f`
with stepsize `α`. -/
def imamlMetaObj (f : H → ℝ) (α : ℝ) (x : H) : ℝ :=
  f (TauCeti.proximalMap (fun z ↦ (f z : EReal)) α.toNNReal x)

/-- Definitional unfolding of `imamlMetaObj`. -/
theorem imamlMetaObj_def (f : H → ℝ) (α : ℝ) (x : H) :
    imamlMetaObj f α x = f (TauCeti.proximalMap (fun z ↦ (f z : EReal)) α.toNNReal x) := rfl

/-- Evaluation formula for `imamlMetaObj`. -/
@[simp, grind =]
theorem imamlMetaObj_apply (f : H → ℝ) (α : ℝ) (x : H) :
    imamlMetaObj f α x = f (TauCeti.proximalMap (fun z ↦ (f z : EReal)) α.toNNReal x) := rfl

end IMAMLDef

section HilbertIMAML

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Implicit fixed-point characterization of the iMAML inner minimizer.** For a continuous convex
function `f : H → ℝ` on a real Hilbert space with Fréchet derivative `innerSL ℝ (gf z)` at every
`z` and stepsize `0 < α`, a point `z` equals the proximal point
`TauCeti.proximalMap (fun w ↦ (f w : EReal)) α.toNNReal x` if and only if
`z = x - α • gf z`. -/
theorem imamlProx_fixedPoint {f : H → ℝ} {gf : H → H} {α : ℝ} (hconv : ConvexOn ℝ univ f)
    (hcont : Continuous f) (hα : 0 < α)
    (hd : ∀ z : H, HasFDerivAt f (innerSL ℝ (gf z)) z) (x z : H) :
    z = TauCeti.proximalMap (fun w ↦ (f w : EReal)) α.toNNReal x ↔ z = x - α • gf z := by
  have hprop : TauCeti.IsProper (fun w : H ↦ (f w : EReal)) := TauCeti.isProper_coe f
  have hepi : Convex ℝ {p : H × ℝ | (f p.1 : EReal) ≤ p.2} := by
    simpa only [mem_univ, ite_true] using
      (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := (univ : Set H)) (u := f)).1 hconv
  have hlsc : LowerSemicontinuous (fun w : H ↦ (f w : EReal)) :=
    (EReal.continuous_coe_iff.mpr hcont).lowerSemicontinuous
  have hτ : 0 < α.toNNReal := Real.toNNReal_pos.2 hα
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hepi hlsc hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hepi hτ,
    TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hconv (hd z),
    Real.coe_toNNReal α hα.le]
  constructor
  · intro h
    have hmul : α • (α⁻¹ • (x - z)) = α • gf z := congrArg (α • ·) h
    rw [smul_smul, mul_inv_cancel₀ hα.ne', one_smul] at hmul
    exact eq_sub_of_add_eq (by rw [← hmul]; abel)
  · intro h
    have hsub : x - z = α • gf z := (congrArg (x - ·) h).trans (sub_sub_cancel x _)
    rw [hsub, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]

/-- **Explicit iMAML meta-objective display.** Under the hypotheses of `imamlProx_fixedPoint`,
substituting the proximal fixed-point identity `z(x) = x - α • gf (z(x))` yields
`imamlMetaObj f α x = f (x - α • gf (z(x)))`, matching `f_i(x - α ∇ f_i(z_i(x)))`. -/
theorem imamlMetaObj_eq_apply_sub_smul_grad {f : H → ℝ} {gf : H → H} {α : ℝ}
    (hconv : ConvexOn ℝ univ f) (hcont : Continuous f) (hα : 0 < α)
    (hd : ∀ z : H, HasFDerivAt f (innerSL ℝ (gf z)) z) (x : H) :
    imamlMetaObj f α x =
      f (x - α • gf (TauCeti.proximalMap (fun w ↦ (f w : EReal)) α.toNNReal x)) := by
  rw [imamlMetaObj_apply]
  congr 1
  exact (imamlProx_fixedPoint hconv hcont hα hd x _).1 rfl

end HilbertIMAML

/-! ### Private 1D proximal and coordinate-lifting helpers -/

section Helpers

private lemma hasFDerivAt_real_innerSL {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) :
    HasFDerivAt f (innerSL ℝ f') x :=
  PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mp h.hasGradientAt'

private lemma gradient_real_eq {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) :
    gradient f x = f' :=
  h.hasGradientAt'.gradient

private lemma hessianOperator_real_eq {f f' : ℝ → ℝ} {f'' x : ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : HasDerivAt f' f'' x) :
    TauCeti.hessianOperator f x = f'' • ContinuousLinearMap.id ℝ ℝ := by
  rw [← TauCeti.fderiv_gradient,
    show gradient f = f' from funext fun y ↦ gradient_real_eq (hf y)]
  exact (hf'.hasFDerivAt.congr_fderiv (by ext; simp)).fderiv

private lemma hasLipschitzHessian_real_of_hasDerivAt {ρ : ℝ} (hρ : 0 ≤ ρ)
    {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hlip : ∀ x y, |f'' x - f'' y| ≤ ρ * |x - y|) :
    TauCeti.HasLipschitzHessian ρ f := by
  refine ⟨hρ, fun x ↦ (hf x).differentiableAt, ?_, fun x y ↦ ?_⟩
  · rw [show gradient f = f' from funext fun y ↦ gradient_real_eq (hf y)]
    exact fun x ↦ (hf' x).differentiableAt
  · rw [hessianOperator_real_eq hf (hf' x), hessianOperator_real_eq hf (hf' y),
      ← sub_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact hlip x y

/-- Derivative of the 1D proximal map `p(y) = prox_{α f}(y)` at `x = z + α * f'(z)`, proved directly
from `1`-Lipschitzness of `p` and the implicit identity `p(y) + α * f'(p(y)) = y`. -/
private lemma hasDerivAt_proximalMap_real {f f' f'' : ℝ → ℝ} {α : ℝ}
    (hconv : ConvexOn ℝ univ f) (hα : 0 < α)
    (hf : ∀ z, HasDerivAt f (f' z) z) (hf' : ∀ z, HasDerivAt f' (f'' z) z)
    (hf''_nn : ∀ z, 0 ≤ f'' z) (z : ℝ) :
    HasDerivAt (fun y : ℝ ↦ TauCeti.proximalMap (fun w ↦ (f w : EReal)) α.toNNReal y)
      (1 / (1 + α * f'' z)) (z + α * f' z) := by
  set p : ℝ → ℝ := fun y ↦ TauCeti.proximalMap (fun w ↦ (f w : EReal)) α.toNNReal y
  set g : ℝ → ℝ := fun w ↦ w + α * f' w
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun w ↦ (hf w).continuousAt
  have hprop : TauCeti.IsProper (fun w : ℝ ↦ (f w : EReal)) := TauCeti.isProper_coe f
  have hepi : Convex ℝ {q : ℝ × ℝ | (f q.1 : EReal) ≤ q.2} := by
    simpa only [mem_univ, ite_true] using
      (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := (univ : Set ℝ)) (u := f)).1 hconv
  have hlsc : LowerSemicontinuous (fun w : ℝ ↦ (f w : EReal)) :=
    (EReal.continuous_coe_iff.mpr hcont).lowerSemicontinuous
  have hτ : 0 < α.toNNReal := Real.toNNReal_pos.2 hα
  have hfixed : ∀ y w, w = p y ↔ w = y - α * f' w := fun y w ↦ by
    simpa only [p, smul_eq_mul] using
      imamlProx_fixedPoint hconv hcont hα (fun u ↦ hasFDerivAt_real_innerSL (hf u)) y w
  have hgp : ∀ y, g (p y) = y := fun y ↦ by
    have h := (hfixed y (p y)).1 rfl
    simp only [g]; linarith
  have hp_gx : p (g z) = z := ((hfixed (g z) z).2 (by simp only [g]; ring)).symm
  have hp_cont : Continuous p := (TauCeti.lipschitzWith_proximalMap hprop hepi hlsc hτ).continuous
  have hp_inj : ∀ y, y ≠ g z → p y ≠ z := fun y hy heq ↦ hy (by rw [← hgp y, heq])
  have hg_deriv : HasDerivAt g (1 + α * f'' z) z :=
    (hasDerivAt_id' z).fun_add ((hf' z).const_mul α)
  have hden_pos : 0 < 1 + α * f'' z := by nlinarith [hf''_nn z]
  have hp_tendsto : Tendsto p (𝓝[≠] (g z)) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h0 := (hp_cont.continuousAt (x := g z)).tendsto
      rw [hp_gx] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact hp_inj y hy
  have hslope_g : Tendsto (slope g z) (𝓝[≠] z) (𝓝 (1 + α * f'' z)) :=
    hasDerivAt_iff_tendsto_slope.1 hg_deriv
  have hinv_lim : Tendsto (fun y ↦ (slope g z (p y))⁻¹) (𝓝[≠] (g z))
      (𝓝 (1 + α * f'' z)⁻¹) :=
    (hslope_g.comp hp_tendsto).inv₀ hden_pos.ne'
  rw [hasDerivAt_iff_tendsto_slope, one_div]
  refine hinv_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hpy : p y ≠ z := hp_inj y hy
  rw [slope_def_field, slope_def_field, hp_gx, hgp y, inv_div]

/-- Chain-rule derivative of the 1D iMAML meta-objective `imamlMetaObj f α` at
`x = z + α * f'(z)`. -/
private lemma hasDerivAt_imamlMetaObj_real {f f' f'' : ℝ → ℝ} {α : ℝ}
    (hconv : ConvexOn ℝ univ f) (hα : 0 < α)
    (hf : ∀ z, HasDerivAt f (f' z) z) (hf' : ∀ z, HasDerivAt f' (f'' z) z)
    (hf''_nn : ∀ z, 0 ≤ f'' z) (z : ℝ) :
    HasDerivAt (imamlMetaObj f α) (f' z / (1 + α * f'' z)) (z + α * f' z) := by
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun w ↦ (hf w).continuousAt
  have hp_eq : TauCeti.proximalMap (fun w ↦ (f w : EReal)) α.toNNReal (z + α * f' z) = z := by
    symm
    exact (imamlProx_fixedPoint hconv hcont hα (fun u ↦ hasFDerivAt_real_innerSL (hf u))
      (z + α * f' z) z).2 (by simp [smul_eq_mul])
  have hp_deriv := hasDerivAt_proximalMap_real hconv hα hf hf' hf''_nn z
  have hf_at : HasDerivAt f (f' z)
      (TauCeti.proximalMap (fun w ↦ (f w : EReal)) α.toNNReal (z + α * f' z)) := by
    rw [hp_eq]; exact hf z
  have hcomp := hf_at.comp (z + α * f' z) hp_deriv
  have heq : (f ∘ fun y ↦ TauCeti.proximalMap (fun w ↦ (f w : EReal)) α.toNNReal y) =
      imamlMetaObj f α := funext fun y ↦ rfl
  rw [heq] at hcomp
  convert hcomp using 1
  ring

/-- Lifting a 1D function `f : ℝ → ℝ` to coordinate `0` of `EuclideanSpace ℝ (Fin d)` preserves
convexity. -/
private lemma convexOn_lift_coord0 {d : ℕ} (hd : 0 < d) {f : ℝ → ℝ} (hconv : ConvexOn ℝ univ f) :
    ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin d) ↦ f (x ⟨0, hd⟩)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    hconv.2 (mem_univ (x ⟨0, hd⟩)) (mem_univ (y ⟨0, hd⟩)) ha hb hab

/-- Fréchet derivative of the coordinate-`0` lift `x ↦ f (x ⟨0, hd⟩)` on
`EuclideanSpace ℝ (Fin d)`. -/
private lemma hasFDerivAt_lift_coord0 {d : ℕ} (hd : 0 < d) {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ f (y ⟨0, hd⟩))
      (innerSL ℝ (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (f' (x ⟨0, hd⟩)))) x := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i₀)
      (EuclideanSpace.proj (𝕜 := ℝ) i₀) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i₀).hasFDerivAt
  have hcomp := (hf (x i₀)).hasFDerivAt.comp x hproj
  refine hcomp.congr_fderiv ?_
  ext v
  simp [i₀, EuclideanSpace.inner_single_left, mul_comm]

/-- Lifting a 1D function with `L`-Lipschitz gradient to coordinate `0` preserves
`TauCeti.HasLipschitzGrad L`. -/
private lemma hasLipschitzGrad_lift_coord0 {d : ℕ} (hd : 0 < d) {L : ℝ} {f f' : ℝ → ℝ}
    (hL : 0 ≤ L) (hf : ∀ t, HasDerivAt f (f' t) t)
    (hlip : ∀ s t, |f' s - f' t| ≤ L * |s - t|) :
    TauCeti.HasLipschitzGrad L (fun x : EuclideanSpace ℝ (Fin d) ↦ f (x ⟨0, hd⟩))
      (fun x ↦ EuclideanSpace.single (⟨0, hd⟩ : Fin d) (f' (x ⟨0, hd⟩))) := by
  let i₀ : Fin d := ⟨0, hd⟩
  refine ⟨hL, fun x ↦ hasFDerivAt_lift_coord0 hd hf x, fun x y ↦ ?_⟩
  have hsub : EuclideanSpace.single (𝕜 := ℝ) i₀ (f' (x i₀)) -
      EuclideanSpace.single (𝕜 := ℝ) i₀ (f' (y i₀)) =
      EuclideanSpace.single (𝕜 := ℝ) i₀ (f' (x i₀) - f' (y i₀)) := by
    ext i
    by_cases hi : i = i₀
    · subst hi; simp
    · simp [hi]
  change ‖EuclideanSpace.single (𝕜 := ℝ) i₀ (f' (x i₀)) -
    EuclideanSpace.single (𝕜 := ℝ) i₀ (f' (y i₀))‖ ≤ L * ‖x - y‖
  rw [hsub, PiLp.norm_single, Real.norm_eq_abs]
  have hcoord : |x i₀ - y i₀| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i₀
  exact (hlip _ _).trans (mul_le_mul_of_nonneg_left hcoord hL)

/-- Lifting a 1D function with `ρ`-Lipschitz Hessian to coordinate `0` preserves
`TauCeti.HasLipschitzHessian ρ`. -/
private lemma hasLipschitzHessian_lift_coord0 {d : ℕ} (hd : 0 < d) {ρ : ℝ} {f f' f'' : ℝ → ℝ}
    (hρ : 0 ≤ ρ) (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hlip : ∀ s t, |f'' s - f'' t| ≤ ρ * |s - t|) :
    TauCeti.HasLipschitzHessian ρ (fun x : EuclideanSpace ℝ (Fin d) ↦ f (x ⟨0, hd⟩)) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f (x i₀)
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ EuclideanSpace.single i₀ (f' (x i₀))
  have hG_eq : gradient F = G := funext fun x ↦
    (PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mpr
      (hasFDerivAt_lift_coord0 hd hf x)).gradient
  let singleCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i₀).adjoint
  have hsingle_apply : ∀ t : ℝ, singleCLM t = EuclideanSpace.single i₀ t := fun t ↦ by
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_single_left]
    simp [mul_comm]
  have hG_fderiv : ∀ x : EuclideanSpace ℝ (Fin d),
      HasFDerivAt G (f'' (x i₀) • (singleCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i₀))) x :=
    fun x ↦ by
      have hf'_smul : HasFDerivAt f' (f'' (x i₀) • ContinuousLinearMap.id ℝ ℝ) (x i₀) :=
        (hf' (x i₀)).hasFDerivAt.congr_fderiv (by ext; simp)
      have hcomp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ f' (y i₀))
          ((f'' (x i₀) • ContinuousLinearMap.id ℝ ℝ).comp
            (EuclideanSpace.proj (𝕜 := ℝ) i₀)) x :=
        hf'_smul.comp x (EuclideanSpace.proj (𝕜 := ℝ) i₀).hasFDerivAt
      have hcomp2 := singleCLM.hasFDerivAt.comp x hcomp1
      have heq : (singleCLM ∘ fun y : EuclideanSpace ℝ (Fin d) ↦ f' (y i₀)) = G :=
        funext fun y ↦ hsingle_apply (f' (y i₀))
      rw [heq] at hcomp2
      refine hcomp2.congr_fderiv ?_
      ext v i
      simp [ContinuousLinearMap.comp_apply, hsingle_apply]
  have hhess : ∀ x : EuclideanSpace ℝ (Fin d),
      TauCeti.hessianOperator F x =
        f'' (x i₀) • (singleCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i₀)) := fun x ↦ by
    rw [← TauCeti.fderiv_gradient, hG_eq]
    exact (hG_fderiv x).fderiv
  have hcomp_norm : ‖singleCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i₀)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, hsingle_apply, PiLp.norm_single, one_mul]
    exact PiLp.norm_apply_le v i₀
  refine ⟨hρ, fun x ↦ (hasFDerivAt_lift_coord0 hd hf x).differentiableAt, ?_, fun x y ↦ ?_⟩
  · rw [hG_eq]; exact fun x ↦ (hG_fderiv x).differentiableAt
  · rw [hhess x, hhess y, ← sub_smul, norm_smul, Real.norm_eq_abs]
    have hcoord : |x i₀ - y i₀| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i₀
    calc |f'' (x i₀) - f'' (y i₀)| * ‖singleCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i₀)‖
        ≤ |f'' (x i₀) - f'' (y i₀)| * 1 :=
          mul_le_mul_of_nonneg_left hcomp_norm (abs_nonneg _)
      _ = |f'' (x i₀) - f'' (y i₀)| := mul_one _
      _ ≤ ρ * |x i₀ - y i₀| := hlip _ _
      _ ≤ ρ * ‖x - y‖ := mul_le_mul_of_nonneg_left hcoord hρ

/-- On the coordinate-`0` axis `t ↦ EuclideanSpace.single ⟨0, hd⟩ t`, the iMAML meta-objective of
the coordinate-`0` lift `x ↦ f (x ⟨0, hd⟩)` coincides with the 1D iMAML meta-objective of `f`. -/
private lemma imamlMetaObj_lift_coord0_single {d : ℕ} (hd : 0 < d) {f f' : ℝ → ℝ} {α : ℝ}
    (hconv : ConvexOn ℝ univ f) (hα : 0 < α) (hf : ∀ t, HasDerivAt f (f' t) t) (t : ℝ) :
    imamlMetaObj (fun x : EuclideanSpace ℝ (Fin d) ↦ f (x ⟨0, hd⟩)) α
        (EuclideanSpace.single (⟨0, hd⟩ : Fin d) t) =
      imamlMetaObj f α t := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun u ↦ (hf u).continuousAt
  have hcont_d : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ f (x i₀)) :=
    hcont.comp (EuclideanSpace.proj (𝕜 := ℝ) i₀).continuous
  set p1 : ℝ := TauCeti.proximalMap (fun w ↦ (f w : EReal)) α.toNNReal t
  have hp1_eq : p1 = t - α * f' p1 := by
    simpa only [p1, smul_eq_mul] using
      (imamlProx_fixedPoint hconv hcont hα (fun u ↦ hasFDerivAt_real_innerSL (hf u)) t p1).1 rfl
  have hp_d : EuclideanSpace.single (𝕜 := ℝ) i₀ p1 =
      TauCeti.proximalMap
        (fun w : EuclideanSpace ℝ (Fin d) ↦ (f (w i₀) : EReal)) α.toNNReal
        (EuclideanSpace.single i₀ t) := by
    refine (imamlProx_fixedPoint (convexOn_lift_coord0 hd hconv) hcont_d hα
      (fun w ↦ hasFDerivAt_lift_coord0 hd hf w) _ _).2 ?_
    ext i
    by_cases hi : i = i₀
    · subst hi
      simp only [i₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_eq_same]
      exact hp1_eq
    · simp [i₀, hi]
  rw [imamlMetaObj_apply, imamlMetaObj_apply, ← hp_d]
  simp [i₀, p1]

end Helpers

/-! ### Theorem 1: Nonconvexity of the iMAML meta-objective -/

section NonconvexCounterexample

/-- Base 1D task loss for the iMAML nonconvexity counterexample:
`(1 / 4) * x ^ 4 - (1 / 3) * |x| ^ 3 + (1 / 6) * x ^ 2` for `|x| ≤ 1`, and
`(2 / 3) * x ^ 2 - |x| + 5 / 12` for `|x| > 1`. -/
def imamlNonconvexBase (x : ℝ) : ℝ :=
  if |x| ≤ 1 then (1 / 4) * x ^ 4 - (1 / 3) * |x| ^ 3 + (1 / 6) * x ^ 2
  else (2 / 3) * x ^ 2 - |x| + 5 / 12

/-- Definitional unfolding of `imamlNonconvexBase`. -/
theorem imamlNonconvexBase_def (x : ℝ) :
    imamlNonconvexBase x =
      if |x| ≤ 1 then (1 / 4) * x ^ 4 - (1 / 3) * |x| ^ 3 + (1 / 6) * x ^ 2
      else (2 / 3) * x ^ 2 - |x| + 5 / 12 := rfl

/-- First derivative of `imamlNonconvexBase`:
`x ^ 3 - x * |x| + (1 / 3) * x` for `|x| ≤ 1`, and `(4 / 3) * x - sign(x)` for `|x| > 1`. -/
def imamlNonconvexDeriv (x : ℝ) : ℝ :=
  if |x| ≤ 1 then x ^ 3 - x * |x| + (1 / 3) * x
  else if 0 ≤ x then (4 / 3) * x - 1 else (4 / 3) * x + 1

/-- Definitional unfolding of `imamlNonconvexDeriv`. -/
theorem imamlNonconvexDeriv_def (x : ℝ) :
    imamlNonconvexDeriv x =
      if |x| ≤ 1 then x ^ 3 - x * |x| + (1 / 3) * x
      else if 0 ≤ x then (4 / 3) * x - 1 else (4 / 3) * x + 1 := rfl

/-- Second derivative of `imamlNonconvexBase`:
`3 * x ^ 2 - 2 * |x| + 1 / 3` for `|x| ≤ 1`, and `4 / 3` for `|x| > 1`. -/
def imamlNonconvexHess (x : ℝ) : ℝ :=
  if |x| ≤ 1 then 3 * x ^ 2 - 2 * |x| + 1 / 3 else 4 / 3

/-- Definitional unfolding of `imamlNonconvexHess`. -/
theorem imamlNonconvexHess_def (x : ℝ) :
    imamlNonconvexHess x =
      if |x| ≤ 1 then 3 * x ^ 2 - 2 * |x| + 1 / 3 else 4 / 3 := rfl

private lemma imamlNonconvexBase_neg (x : ℝ) :
    imamlNonconvexBase (-x) = imamlNonconvexBase x := by
  simp only [imamlNonconvexBase_def, abs_neg, even_two.neg_pow,
    show Even (4 : ℕ) by decide |>.neg_pow]

private lemma imamlNonconvexDeriv_neg (x : ℝ) :
    imamlNonconvexDeriv (-x) = -imamlNonconvexDeriv x := by
  rw [imamlNonconvexDeriv_def, imamlNonconvexDeriv_def, abs_neg]
  split_ifs with h1 h2 h3
  · ring
  · exfalso
    have hx0 : x = 0 := by linarith
    simp [hx0] at h1
  · ring
  · ring
  · exfalso
    have hx0 : x = 0 := by linarith
    simp [hx0] at h1

private lemma imamlNonconvexHess_neg (x : ℝ) :
    imamlNonconvexHess (-x) = imamlNonconvexHess x := by
  simp only [imamlNonconvexHess_def, abs_neg, even_two.neg_pow]

private lemma imamlNonconvexBase_eq_inner_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    imamlNonconvexBase x = (1 / 4) * x ^ 4 - (1 / 3) * x ^ 3 + (1 / 6) * x ^ 2 := by
  rw [imamlNonconvexBase_def, abs_of_nonneg h0, ite_eq_left_iff.2 fun h ↦ absurd h1 h]

private lemma imamlNonconvexBase_eq_outer_pos {x : ℝ} (h1 : 1 ≤ x) :
    imamlNonconvexBase x = (2 / 3) * x ^ 2 - x + 5 / 12 := by
  rw [imamlNonconvexBase_def, abs_of_nonneg (by linarith : 0 ≤ x)]
  split_ifs with hle
  · have hx : x = 1 := le_antisymm hle h1
    rw [hx]; norm_num
  · rfl

private lemma imamlNonconvexDeriv_eq_inner_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    imamlNonconvexDeriv x = x ^ 3 - x ^ 2 + (1 / 3) * x := by
  rw [imamlNonconvexDeriv_def, abs_of_nonneg h0, ite_eq_left_iff.2 fun h ↦ absurd h1 h]; ring

private lemma imamlNonconvexDeriv_eq_outer_pos {x : ℝ} (h1 : 1 ≤ x) :
    imamlNonconvexDeriv x = (4 / 3) * x - 1 := by
  rw [imamlNonconvexDeriv_def, abs_of_nonneg (by linarith : 0 ≤ x)]
  split_ifs with hle h0
  · have hx : x = 1 := le_antisymm hle h1
    rw [hx]; norm_num
  · rfl
  · linarith

private lemma imamlNonconvexHess_eq_inner_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    imamlNonconvexHess x = 3 * x ^ 2 - 2 * x + 1 / 3 := by
  rw [imamlNonconvexHess_def, abs_of_nonneg h0, ite_eq_left_iff.2 fun h ↦ absurd h1 h]

private lemma imamlNonconvexHess_eq_outer_pos {x : ℝ} (h1 : 1 ≤ x) :
    imamlNonconvexHess x = 4 / 3 := by
  rw [imamlNonconvexHess_def, abs_of_nonneg (by linarith : 0 ≤ x)]
  split_ifs with hle
  · have hx : x = 1 := le_antisymm hle h1
    rw [hx]; norm_num
  · rfl

private lemma hasDerivWithinAt_imamlNonconvexBase_Ici_zero (x : ℝ) (hx : 0 ≤ x) :
    HasDerivWithinAt imamlNonconvexBase (imamlNonconvexDeriv x) (Ici 0) x := by
  have hinner_d : ∀ t : ℝ,
      HasDerivAt (fun y : ℝ ↦ (1 / 4) * y ^ 4 - (1 / 3) * y ^ 3 + (1 / 6) * y ^ 2)
        (t ^ 3 - t ^ 2 + (1 / 3) * t) t := fun t ↦ by
    have h1 := ((hasDerivAt_pow 4 t).const_mul (1 / 4 : ℝ)).fun_sub
      ((hasDerivAt_pow 3 t).const_mul (1 / 3 : ℝ))
    have h2 := h1.fun_add ((hasDerivAt_pow 2 t).const_mul (1 / 6 : ℝ))
    convert h2 using 1; ring
  have houter_d : ∀ t : ℝ,
      HasDerivAt (fun y : ℝ ↦ (2 / 3) * y ^ 2 - y + 5 / 12) ((4 / 3) * t - 1) t := fun t ↦ by
    have h1 := (((hasDerivAt_pow 2 t).const_mul (2 / 3 : ℝ)).fun_sub (hasDerivAt_id' t)).add_const
      (5 / 12 : ℝ)
    convert h1 using 1; ring
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · rw [imamlNonconvexDeriv_eq_inner_nonneg hx hx1.le]
    have hmem : Ico (0 : ℝ) 1 ∈ 𝓝[Ici (0 : ℝ)] x := by
      have : Iio (1 : ℝ) ∈ 𝓝 x := Iio_mem_nhds hx1
      filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with y hy1 hy0
      exact ⟨hy0, hy1⟩
    refine ((hinner_d x).hasDerivWithinAt.mono (subset_univ _)).congr_of_eventuallyEq_of_mem ?_
      (mem_Ici.2 hx)
    filter_upwards [hmem] with y hy
    exact imamlNonconvexBase_eq_inner_nonneg hy.1 hy.2.le
  · have hleft : HasDerivWithinAt imamlNonconvexBase (imamlNonconvexDeriv 1) (Icc 0 1) 1 := by
      rw [imamlNonconvexDeriv_eq_inner_nonneg zero_le_one le_rfl]
      exact (hinner_d 1).hasDerivWithinAt.congr
        (fun y hy ↦ imamlNonconvexBase_eq_inner_nonneg hy.1 hy.2)
        (imamlNonconvexBase_eq_inner_nonneg zero_le_one le_rfl)
    have hright : HasDerivWithinAt imamlNonconvexBase (imamlNonconvexDeriv 1) (Ici 1) 1 := by
      rw [imamlNonconvexDeriv_eq_outer_pos le_rfl]
      exact (houter_d 1).hasDerivWithinAt.congr
        (fun y hy ↦ imamlNonconvexBase_eq_outer_pos hy)
        (imamlNonconvexBase_eq_outer_pos le_rfl)
    have hunion : Icc (0 : ℝ) 1 ∪ Ici 1 = Ici 0 := by
      ext y; simp only [mem_union, mem_Icc, mem_Ici]
      constructor
      · rintro (⟨h0, _⟩ | h1) <;> linarith
      · intro h0
        exact (le_total y 1).elim (fun h1 ↦ Or.inl ⟨h0, h1⟩) Or.inr
    rw [← hunion]
    exact hleft.union hright
  · rw [imamlNonconvexDeriv_eq_outer_pos hx1.le]
    have hmem : Ioi (1 : ℝ) ∈ 𝓝[Ici (0 : ℝ)] x :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hx1)
    refine ((houter_d x).hasDerivWithinAt.mono (subset_univ _)).congr_of_eventuallyEq_of_mem ?_
      (mem_Ici.2 hx)
    filter_upwards [hmem] with y hy
    exact imamlNonconvexBase_eq_outer_pos hy.le

/-- `imamlNonconvexBase` is everywhere differentiable on `ℝ` with derivative
`imamlNonconvexDeriv`. -/
theorem hasDerivAt_imamlNonconvexBase (x : ℝ) :
    HasDerivAt imamlNonconvexBase (imamlNonconvexDeriv x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos := hasDerivWithinAt_imamlNonconvexBase_Ici_zero (-x) (by linarith)
    have hneg_at : HasDerivAt imamlNonconvexBase (imamlNonconvexDeriv (-x)) (-x) :=
      hpos.hasDerivAt (Ici_mem_nhds (by linarith))
    have hcomp : HasDerivAt (fun y : ℝ ↦ imamlNonconvexBase (-y))
        (imamlNonconvexDeriv (-x) * (-1)) x :=
      hneg_at.comp x (hasDerivAt_neg x)
    have heq : (fun y : ℝ ↦ imamlNonconvexBase (-y)) = imamlNonconvexBase :=
      funext imamlNonconvexBase_neg
    rw [heq, imamlNonconvexDeriv_neg] at hcomp
    simpa using hcomp
  · have hright := hasDerivWithinAt_imamlNonconvexBase_Ici_zero 0 le_rfl
    have hright0 : HasDerivWithinAt imamlNonconvexBase (imamlNonconvexDeriv (-0)) (Ici 0) (-0) := by
      simpa only [neg_zero] using hright
    have hmaps : MapsTo (fun y : ℝ ↦ -y) (Iic 0) (Ici 0) := fun y hy ↦
      mem_Ici.2 (neg_nonneg.2 (mem_Iic.1 hy))
    have hleft : HasDerivWithinAt imamlNonconvexBase (imamlNonconvexDeriv 0) (Iic 0) 0 := by
      have hcomp := hright0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt hmaps
      have heq : (imamlNonconvexBase ∘ fun y : ℝ ↦ -y) = imamlNonconvexBase :=
        funext imamlNonconvexBase_neg
      rw [heq, neg_zero] at hcomp
      have hd0 : imamlNonconvexDeriv 0 = 0 := by simp [imamlNonconvexDeriv_def]
      simpa [hd0] using hcomp
    have hunion : Iic (0 : ℝ) ∪ Ici 0 = univ := by
      ext y; simp
    rw [← hasDerivWithinAt_univ, ← hunion]
    exact hleft.union hright
  · exact (hasDerivWithinAt_imamlNonconvexBase_Ici_zero x hx.le).hasDerivAt (Ici_mem_nhds hx)

private lemma hasDerivWithinAt_imamlNonconvexDeriv_Ici_zero (x : ℝ) (hx : 0 ≤ x) :
    HasDerivWithinAt imamlNonconvexDeriv (imamlNonconvexHess x) (Ici 0) x := by
  have hinner_d : ∀ t : ℝ,
      HasDerivAt (fun y : ℝ ↦ y ^ 3 - y ^ 2 + (1 / 3) * y) (3 * t ^ 2 - 2 * t + 1 / 3) t :=
    fun t ↦ by
      have h1 := ((hasDerivAt_pow 3 t).fun_sub (hasDerivAt_pow 2 t)).fun_add
        ((hasDerivAt_id' t).const_mul (1 / 3 : ℝ))
      convert h1 using 1; ring
  have houter_d : ∀ t : ℝ,
      HasDerivAt (fun y : ℝ ↦ (4 / 3) * y - 1) (4 / 3) t := fun t ↦ by
    have h1 := ((hasDerivAt_id' t).const_mul (4 / 3 : ℝ)).sub_const (1 : ℝ)
    simpa only [mul_one] using h1
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · rw [imamlNonconvexHess_eq_inner_nonneg hx hx1.le]
    have hmem : Ico (0 : ℝ) 1 ∈ 𝓝[Ici (0 : ℝ)] x := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx1), self_mem_nhdsWithin] with y hy1 hy0
      exact ⟨hy0, hy1⟩
    refine ((hinner_d x).hasDerivWithinAt.mono (subset_univ _)).congr_of_eventuallyEq_of_mem ?_
      (mem_Ici.2 hx)
    filter_upwards [hmem] with y hy
    exact imamlNonconvexDeriv_eq_inner_nonneg hy.1 hy.2.le
  · have hleft : HasDerivWithinAt imamlNonconvexDeriv (imamlNonconvexHess 1) (Icc 0 1) 1 := by
      rw [imamlNonconvexHess_eq_inner_nonneg zero_le_one le_rfl]
      exact (hinner_d 1).hasDerivWithinAt.congr
        (fun y hy ↦ imamlNonconvexDeriv_eq_inner_nonneg hy.1 hy.2)
        (imamlNonconvexDeriv_eq_inner_nonneg zero_le_one le_rfl)
    have hright : HasDerivWithinAt imamlNonconvexDeriv (imamlNonconvexHess 1) (Ici 1) 1 := by
      rw [imamlNonconvexHess_eq_outer_pos le_rfl]
      exact (houter_d 1).hasDerivWithinAt.congr
        (fun y hy ↦ imamlNonconvexDeriv_eq_outer_pos hy)
        (imamlNonconvexDeriv_eq_outer_pos le_rfl)
    have hunion : Icc (0 : ℝ) 1 ∪ Ici 1 = Ici 0 := by
      ext y; simp only [mem_union, mem_Icc, mem_Ici]
      constructor
      · rintro (⟨h0, _⟩ | h1) <;> linarith
      · intro h0
        exact (le_total y 1).elim (fun h1 ↦ Or.inl ⟨h0, h1⟩) Or.inr
    rw [← hunion]
    exact hleft.union hright
  · rw [imamlNonconvexHess_eq_outer_pos hx1.le]
    have hmem : Ioi (1 : ℝ) ∈ 𝓝[Ici (0 : ℝ)] x := nhdsWithin_le_nhds (Ioi_mem_nhds hx1)
    refine ((houter_d x).hasDerivWithinAt.mono (subset_univ _)).congr_of_eventuallyEq_of_mem ?_
      (mem_Ici.2 hx)
    filter_upwards [hmem] with y hy
    exact imamlNonconvexDeriv_eq_outer_pos hy.le

/-- `imamlNonconvexDeriv` is everywhere differentiable on `ℝ` with derivative
`imamlNonconvexHess`. -/
theorem hasDerivAt_imamlNonconvexDeriv (x : ℝ) :
    HasDerivAt imamlNonconvexDeriv (imamlNonconvexHess x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos := hasDerivWithinAt_imamlNonconvexDeriv_Ici_zero (-x) (by linarith)
    have hneg_at : HasDerivAt imamlNonconvexDeriv (imamlNonconvexHess (-x)) (-x) :=
      hpos.hasDerivAt (Ici_mem_nhds (by linarith))
    have hcomp : HasDerivAt (fun y : ℝ ↦ -imamlNonconvexDeriv (-y))
        (-(imamlNonconvexHess (-x) * (-1))) x :=
      (hneg_at.comp x (hasDerivAt_neg x)).neg
    have heq : (fun y : ℝ ↦ -imamlNonconvexDeriv (-y)) = imamlNonconvexDeriv :=
      funext fun y ↦ by rw [imamlNonconvexDeriv_neg, neg_neg]
    rw [heq, imamlNonconvexHess_neg] at hcomp
    simpa using hcomp
  · have hright := hasDerivWithinAt_imamlNonconvexDeriv_Ici_zero 0 le_rfl
    have hright0 : HasDerivWithinAt imamlNonconvexDeriv (imamlNonconvexHess (-0)) (Ici 0) (-0) := by
      simpa only [neg_zero] using hright
    have hmaps : MapsTo (fun y : ℝ ↦ -y) (Iic 0) (Ici 0) := fun y hy ↦
      mem_Ici.2 (neg_nonneg.2 (mem_Iic.1 hy))
    have hleft : HasDerivWithinAt imamlNonconvexDeriv (imamlNonconvexHess 0) (Iic 0) 0 := by
      have hcomp := (hright0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt hmaps).neg
      have heq : (fun y : ℝ ↦ -imamlNonconvexDeriv (-y)) = imamlNonconvexDeriv :=
        funext fun y ↦ by rw [imamlNonconvexDeriv_neg, neg_neg]
      have hcomp' : HasDerivWithinAt (fun y : ℝ ↦ -imamlNonconvexDeriv (-y))
          (-(imamlNonconvexHess (-0) * (-1))) (Iic 0) 0 := hcomp
      rw [heq, neg_zero] at hcomp'
      simpa using hcomp'
    have hunion : Iic (0 : ℝ) ∪ Ici 0 = univ := by
      ext y; simp
    rw [← hasDerivWithinAt_univ, ← hunion]
    exact hleft.union hright
  · exact (hasDerivWithinAt_imamlNonconvexDeriv_Ici_zero x hx.le).hasDerivAt (Ici_mem_nhds hx)

private lemma imamlNonconvexHess_nonneg (x : ℝ) : 0 ≤ imamlNonconvexHess x := by
  rw [imamlNonconvexHess_def]
  split_ifs with h
  · nlinarith [sq_nonneg (3 * |x| - 1), sq_abs x]
  · norm_num

private lemma imamlNonconvexHess_le (x : ℝ) : imamlNonconvexHess x ≤ 4 / 3 := by
  rw [imamlNonconvexHess_def]
  split_ifs with h
  · nlinarith [abs_nonneg x, sq_abs x]
  · exact le_rfl

/-- `imamlNonconvexBase` is convex on `ℝ`. -/
theorem convexOn_imamlNonconvexBase : ConvexOn ℝ univ imamlNonconvexBase := by
  rw [← strongConvexOn_zero]
  exact PaperLib.Optimization.FirstOrder.strongConvexOn_of_deriv2_ge convex_univ
    (fun x _ ↦ hasDerivAt_imamlNonconvexBase x)
    (fun x _ ↦ hasDerivAt_imamlNonconvexDeriv x)
    (fun x _ ↦ imamlNonconvexHess_nonneg x)

private lemma abs_imamlNonconvexDeriv_sub_le (x y : ℝ) :
    |imamlNonconvexDeriv x - imamlNonconvexDeriv y| ≤ (4 / 3) * |x - y| := by
  have hlip : LipschitzWith (4 / 3 : ℝ≥0) imamlNonconvexDeriv := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun t ↦ (hasDerivAt_imamlNonconvexDeriv t).differentiableAt) fun t ↦ ?_
    rw [(hasDerivAt_imamlNonconvexDeriv t).deriv, ← NNReal.coe_le_coe, coe_nnNorm,
      Real.norm_eq_abs, abs_of_nonneg (imamlNonconvexHess_nonneg t)]
    simpa using imamlNonconvexHess_le t
  simpa [Real.dist_eq] using hlip.dist_le_mul x y

/-- `imamlNonconvexBase` has `(4 / 3)`-Lipschitz gradient `imamlNonconvexDeriv`. -/
theorem hasLipschitzGrad_imamlNonconvexBase :
    TauCeti.HasLipschitzGrad (4 / 3) imamlNonconvexBase imamlNonconvexDeriv :=
  ⟨by norm_num, fun x ↦ hasFDerivAt_real_innerSL (hasDerivAt_imamlNonconvexBase x),
    fun x y ↦ by simpa [Real.norm_eq_abs] using abs_imamlNonconvexDeriv_sub_le x y⟩

private lemma abs_imamlNonconvexHess_sub_le (x y : ℝ) :
    |imamlNonconvexHess x - imamlNonconvexHess y| ≤ 4 * |x - y| := by
  have haux : ∀ u : ℝ, imamlNonconvexHess u =
      3 * (min |u| 1) ^ 2 - 2 * min |u| 1 + 1 / 3 := fun u ↦ by
    rw [imamlNonconvexHess_def]
    split_ifs with hu
    · rw [min_eq_left hu, sq_abs]
    · rw [min_eq_right (le_of_not_ge hu)]; norm_num
  rw [haux x, haux y]
  set a := min |x| 1
  set b := min |y| 1
  have ha0 : 0 ≤ a := le_min (abs_nonneg x) zero_le_one
  have ha1 : a ≤ 1 := min_le_right _ _
  have hb0 : 0 ≤ b := le_min (abs_nonneg y) zero_le_one
  have hb1 : b ≤ 1 := min_le_right _ _
  have hfac : (3 * a ^ 2 - 2 * a + 1 / 3) - (3 * b ^ 2 - 2 * b + 1 / 3) =
      (3 * (a + b) - 2) * (a - b) := by ring
  have hcoeff : |3 * (a + b) - 2| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
  have hmin_lip : |a - b| ≤ |x - y| := by
    have hmin_gen : ∀ u v c : ℝ, |min u c - min v c| ≤ |u - v| := fun u v c ↦ by
      rcases le_total u c with hu | hu <;> rcases le_total v c with hv | hv
      · simp [min_eq_left hu, min_eq_left hv]
      · rw [min_eq_left hu, min_eq_right hv, abs_of_nonpos (by linarith)]
        linarith [neg_le_abs (u - v)]
      · rw [min_eq_right hu, min_eq_left hv, abs_of_nonneg (by linarith)]
        linarith [le_abs_self (u - v)]
      · simp [min_eq_right hu, min_eq_right hv]
    exact (hmin_gen |x| |y| 1).trans (abs_abs_sub_abs_le_abs_sub x y)
  rw [hfac, abs_mul]
  exact (mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hmin_lip (by norm_num))

/-- `imamlNonconvexBase` has `4`-Lipschitz Hessian on `ℝ`. -/
theorem hasLipschitzHessian_imamlNonconvexBase :
    TauCeti.HasLipschitzHessian 4 imamlNonconvexBase :=
  hasLipschitzHessian_real_of_hasDerivAt (by norm_num)
    hasDerivAt_imamlNonconvexBase hasDerivAt_imamlNonconvexDeriv
    abs_imamlNonconvexHess_sub_le

/-- For every stepsize `α > 0`, the iMAML meta-objective `imamlMetaObj imamlNonconvexBase α` is
not convex on `ℝ`. -/
theorem not_convexOn_imamlMetaObj_nonconvex {α : ℝ} (hα : 0 < α) :
    ¬ ConvexOn ℝ univ (imamlMetaObj imamlNonconvexBase α) := by
  intro hconv
  set ε : ℝ := min (1 / 3) (α / 18)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_le1 : ε ≤ 1 / 3 := min_le_left _ _
  have hε_le2 : ε ≤ α / 18 := min_le_right _ _
  set z₁ : ℝ := 1 / 3
  set z₂ : ℝ := 1 / 3 + ε
  have hz₁_0 : 0 ≤ z₁ := by norm_num [z₁]
  have hz₁_1 : z₁ ≤ 1 := by norm_num [z₁]
  have hz₂_0 : 0 ≤ z₂ := by linarith [show z₂ = 1 / 3 + ε from rfl]
  have hz₂_1 : z₂ ≤ 1 := by linarith [show z₂ = 1 / 3 + ε from rfl, show z₁ = 1 / 3 from rfl]
  have hd1 : imamlNonconvexDeriv z₁ = 1 / 27 := by
    rw [imamlNonconvexDeriv_eq_inner_nonneg hz₁_0 hz₁_1]; simp [z₁]; norm_num
  have hh1 : imamlNonconvexHess z₁ = 0 := by
    rw [imamlNonconvexHess_eq_inner_nonneg hz₁_0 hz₁_1]; simp [z₁]; norm_num
  have hd2 : imamlNonconvexDeriv z₂ = 1 / 27 + ε ^ 3 := by
    rw [imamlNonconvexDeriv_eq_inner_nonneg hz₂_0 hz₂_1]; simp only [z₂]; ring
  have hh2 : imamlNonconvexHess z₂ = 3 * ε ^ 2 := by
    rw [imamlNonconvexHess_eq_inner_nonneg hz₂_0 hz₂_1]; simp only [z₂]; ring
  set x₁ : ℝ := z₁ + α * imamlNonconvexDeriv z₁
  set x₂ : ℝ := z₂ + α * imamlNonconvexDeriv z₂
  have hx_lt : x₁ < x₂ := by
    have hε3 : 0 < ε ^ 3 := pow_pos hε_pos 3
    simp only [x₁, x₂, z₁, z₂, hd1, hd2]
    nlinarith
  have hφ1 : HasDerivAt (imamlMetaObj imamlNonconvexBase α) (1 / 27) x₁ := by
    have h := hasDerivAt_imamlMetaObj_real convexOn_imamlNonconvexBase hα
      hasDerivAt_imamlNonconvexBase hasDerivAt_imamlNonconvexDeriv
      imamlNonconvexHess_nonneg z₁
    simpa only [x₁, hd1, hh1, mul_zero, add_zero, div_one] using h
  have hφ2 : HasDerivAt (imamlMetaObj imamlNonconvexBase α)
      ((1 / 27 + ε ^ 3) / (1 + 3 * α * ε ^ 2)) x₂ := by
    have h := hasDerivAt_imamlMetaObj_real convexOn_imamlNonconvexBase hα
      hasDerivAt_imamlNonconvexBase hasDerivAt_imamlNonconvexDeriv
      imamlNonconvexHess_nonneg z₂
    convert h using 1
    rw [hd2, hh2]
    ring
  have hle1 : (1 / 27 : ℝ) ≤ slope (imamlMetaObj imamlNonconvexBase α) x₁ x₂ :=
    hconv.le_slope_of_hasDerivAt (mem_univ x₁) (mem_univ x₂) hx_lt hφ1
  have hle2 : slope (imamlMetaObj imamlNonconvexBase α) x₁ x₂ ≤
      (1 / 27 + ε ^ 3) / (1 + 3 * α * ε ^ 2) :=
    hconv.slope_le_of_hasDerivAt (mem_univ x₁) (mem_univ x₂) hx_lt hφ2
  have hmono : (1 / 27 : ℝ) ≤ (1 / 27 + ε ^ 3) / (1 + 3 * α * ε ^ 2) := hle1.trans hle2
  have hden : 0 < 1 + 3 * α * ε ^ 2 := by positivity
  have hmul := (le_div_iff₀ hden).1 hmono
  have hε_sq : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  have hstrict : ε ^ 3 < (α / 9) * ε ^ 2 := by
    have : ε < α / 9 := by linarith
    nlinarith
  linarith

/-- **Nonconvexity of iMAML on `ℝ`.** There exists a convex function `f : ℝ → ℝ` with Lipschitz
gradient and Lipschitz Hessian such that, for every `α > 0`, the iMAML meta-objective
`imamlMetaObj f α` is not convex on `ℝ`. -/
theorem th_imaml_nonconvex :
    ∃ (f : ℝ → ℝ) (L ρ : ℝ) (g : ℝ → ℝ),
      ConvexOn ℝ univ f ∧
      TauCeti.HasLipschitzGrad L f g ∧
      TauCeti.HasLipschitzHessian ρ f ∧
      ∀ α : ℝ, 0 < α → ¬ ConvexOn ℝ univ (imamlMetaObj f α) :=
  ⟨imamlNonconvexBase, 4 / 3, 4, imamlNonconvexDeriv,
    convexOn_imamlNonconvexBase,
    hasLipschitzGrad_imamlNonconvexBase,
    hasLipschitzHessian_imamlNonconvexBase,
    fun _ hα ↦ not_convexOn_imamlMetaObj_nonconvex hα⟩

/-- **Nonconvexity of iMAML on `EuclideanSpace ℝ (Fin d)`.** For every positive dimension `0 < d`,
there exists a convex function `f : EuclideanSpace ℝ (Fin d) → ℝ` with Lipschitz gradient and
Lipschitz Hessian such that, for every `α > 0`, the iMAML meta-objective `imamlMetaObj f α` is
not convex on `EuclideanSpace ℝ (Fin d)`. -/
theorem th_imaml_nonconvex_euclidean {d : ℕ} (hd : 0 < d) :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (L ρ : ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      ConvexOn ℝ univ f ∧
      TauCeti.HasLipschitzGrad L f g ∧
      TauCeti.HasLipschitzHessian ρ f ∧
      ∀ α : ℝ, 0 < α → ¬ ConvexOn ℝ univ (imamlMetaObj f α) := by
  let i₀ : Fin d := ⟨0, hd⟩
  refine ⟨fun x ↦ imamlNonconvexBase (x i₀), 4 / 3, 4,
    fun x ↦ EuclideanSpace.single i₀ (imamlNonconvexDeriv (x i₀)),
    convexOn_lift_coord0 hd convexOn_imamlNonconvexBase,
    hasLipschitzGrad_lift_coord0 hd (by norm_num)
      hasDerivAt_imamlNonconvexBase abs_imamlNonconvexDeriv_sub_le,
    hasLipschitzHessian_lift_coord0 hd (by norm_num)
      hasDerivAt_imamlNonconvexBase hasDerivAt_imamlNonconvexDeriv abs_imamlNonconvexHess_sub_le,
    fun α hα hconv ↦ not_convexOn_imamlMetaObj_nonconvex hα ?_⟩
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
  have hstep := hconv.2 (mem_univ (EuclideanSpace.single i₀ s))
    (mem_univ (EuclideanSpace.single i₀ t)) ha hb hab
  have hlin : a • EuclideanSpace.single (𝕜 := ℝ) i₀ s +
      b • EuclideanSpace.single (𝕜 := ℝ) i₀ t =
      EuclideanSpace.single i₀ (a * s + b * t) := by
    ext i
    by_cases hi : i = i₀
    · subst hi; simp [smul_eq_mul]
    · simp [hi]
  rw [hlin] at hstep
  dsimp only [i₀] at hstep
  simpa only [imamlMetaObj_lift_coord0_single hd convexOn_imamlNonconvexBase hα
    hasDerivAt_imamlNonconvexBase, smul_eq_mul] using hstep

end NonconvexCounterexample

/-! ### Theorem 2: Nonsmoothness of the iMAML meta-objective -/

section NonsmoothCounterexample

/-- Base 1D task loss for the iMAML nonsmoothness counterexample:
`f(x) = (1 / 2) * x ^ 2 + Real.cos x`. -/
def imamlNonsmoothBase (x : ℝ) : ℝ :=
  (1 / 2) * x ^ 2 + Real.cos x

/-- Definitional unfolding of `imamlNonsmoothBase`. -/
theorem imamlNonsmoothBase_def (x : ℝ) :
    imamlNonsmoothBase x = (1 / 2) * x ^ 2 + Real.cos x := rfl

/-- Evaluation formula for `imamlNonsmoothBase`. -/
@[simp, grind =]
theorem imamlNonsmoothBase_apply (x : ℝ) :
    imamlNonsmoothBase x = (1 / 2) * x ^ 2 + Real.cos x := rfl

/-- `imamlNonsmoothBase` has derivative `x ↦ x - Real.sin x` everywhere on `ℝ`. -/
theorem hasDerivAt_imamlNonsmoothBase (x : ℝ) :
    HasDerivAt imamlNonsmoothBase (x - Real.sin x) x := by
  change HasDerivAt (fun y : ℝ ↦ (1 / 2) * y ^ 2 + Real.cos y) (x - Real.sin x) x
  have h := ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).fun_add (Real.hasDerivAt_cos x)
  convert h using 1
  ring

/-- The derivative `x ↦ x - Real.sin x` of `imamlNonsmoothBase` has derivative
`x ↦ 1 - Real.cos x` everywhere on `ℝ`. -/
theorem hasDerivAt_imamlNonsmoothDeriv (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y - Real.sin y) (1 - Real.cos x) x :=
  (hasDerivAt_id' x).fun_sub (Real.hasDerivAt_sin x)

/-- `imamlNonsmoothBase` is convex on `ℝ`. -/
theorem convexOn_imamlNonsmoothBase : ConvexOn ℝ univ imamlNonsmoothBase := by
  rw [← strongConvexOn_zero]
  exact PaperLib.Optimization.FirstOrder.strongConvexOn_of_deriv2_ge convex_univ
    (fun x _ ↦ hasDerivAt_imamlNonsmoothBase x)
    (fun x _ ↦ hasDerivAt_imamlNonsmoothDeriv x)
    (fun x _ ↦ by linarith [Real.cos_le_one x])

private lemma abs_imamlNonsmoothDeriv_sub_le (x y : ℝ) :
    |(x - Real.sin x) - (y - Real.sin y)| ≤ 2 * |x - y| := by
  have hsin : |Real.sin x - Real.sin y| ≤ |x - y| := Real.abs_sin_sub_sin_le x y
  calc |(x - Real.sin x) - (y - Real.sin y)|
      = |(x - y) - (Real.sin x - Real.sin y)| := by ring_nf
    _ ≤ |x - y| + |Real.sin x - Real.sin y| := abs_sub _ _
    _ ≤ |x - y| + |x - y| := add_le_add_right hsin _
    _ = 2 * |x - y| := by ring

/-- `imamlNonsmoothBase` has `2`-Lipschitz gradient `x ↦ x - Real.sin x`. -/
theorem hasLipschitzGrad_imamlNonsmoothBase :
    TauCeti.HasLipschitzGrad 2 imamlNonsmoothBase (fun x ↦ x - Real.sin x) :=
  ⟨by norm_num, fun x ↦ hasFDerivAt_real_innerSL (hasDerivAt_imamlNonsmoothBase x),
    fun x y ↦ by simpa [Real.norm_eq_abs] using abs_imamlNonsmoothDeriv_sub_le x y⟩

private lemma abs_imamlNonsmoothHess_sub_le (x y : ℝ) :
    |(1 - Real.cos x) - (1 - Real.cos y)| ≤ 1 * |x - y| := by
  have heq : (1 - Real.cos x) - (1 - Real.cos y) = -(Real.cos x - Real.cos y) := by ring
  rw [heq, abs_neg, one_mul]
  exact Real.abs_cos_sub_cos_le x y

/-- `imamlNonsmoothBase` has `1`-Lipschitz Hessian on `ℝ`. -/
theorem hasLipschitzHessian_imamlNonsmoothBase :
    TauCeti.HasLipschitzHessian 1 imamlNonsmoothBase :=
  hasLipschitzHessian_real_of_hasDerivAt zero_le_one
    hasDerivAt_imamlNonsmoothBase hasDerivAt_imamlNonsmoothDeriv
    abs_imamlNonsmoothHess_sub_le

/-- For every stepsize `α > 0`, the iMAML meta-objective `imamlMetaObj imamlNonsmoothBase α` does
not have a globally Lipschitz gradient on `ℝ`. -/
theorem not_hasLipschitzGrad_imamlMetaObj_nonsmooth {α : ℝ} (hα : 0 < α) :
    ¬ ∃ (L : ℝ) (g : ℝ → ℝ),
      TauCeti.HasLipschitzGrad L (imamlMetaObj imamlNonsmoothBase α) g := by
  rintro ⟨L, g, hLip⟩
  have hderiv_eq : ∀ z : ℝ,
      g (z + α * (z - Real.sin z)) = (z - Real.sin z) / (1 + α * (1 - Real.cos z)) := fun z ↦ by
    have hd1 := hasDerivAt_imamlMetaObj_real convexOn_imamlNonsmoothBase hα
      hasDerivAt_imamlNonsmoothBase hasDerivAt_imamlNonsmoothDeriv
      (fun w ↦ by linarith [Real.cos_le_one w]) z
    have hd2 : HasDerivAt (imamlMetaObj imamlNonsmoothBase α)
        (g (z + α * (z - Real.sin z))) (z + α * (z - Real.sin z)) :=
      (PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.2
        (hLip.hasFDerivAt _)).hasDerivAt'
    exact hd2.unique hd1
  set Δ : ℝ := Real.pi / 2 + α * (Real.pi / 2 - 1)
  have hΔ_pos : 0 < Δ := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    simp only [Δ]; nlinarith
  obtain ⟨k, hk⟩ := exists_nat_gt
    (((1 + α) * (L * Δ) + (Real.pi / 2 - 1)) / (2 * Real.pi * α))
  set z₁ : ℝ := 2 * Real.pi * (k : ℝ)
  set z₂ : ℝ := z₁ + Real.pi / 2
  have hsin1 : Real.sin z₁ = 0 := by
    have hz : z₁ = ((2 * k : ℕ) : ℝ) * Real.pi := by
      simp only [z₁, Nat.cast_mul, Nat.cast_ofNat]; ring
    rw [hz, Real.sin_nat_mul_pi]
  have hcos1 : Real.cos z₁ = 1 := by
    have hz : z₁ = ((2 * k : ℕ) : ℝ) * Real.pi := by
      simp only [z₁, Nat.cast_mul, Nat.cast_ofNat]; ring
    rw [hz, Real.cos_nat_mul_pi, pow_mul]
    norm_num
  have hsin2 : Real.sin z₂ = 1 := by
    rw [show z₂ = z₁ + Real.pi / 2 from rfl, Real.sin_add, hsin1, hcos1,
      Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  have hcos2 : Real.cos z₂ = 0 := by
    rw [show z₂ = z₁ + Real.pi / 2 from rfl, Real.cos_add, hsin1, hcos1,
      Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  set x₁ : ℝ := z₁ + α * (z₁ - Real.sin z₁)
  set x₂ : ℝ := z₂ + α * (z₂ - Real.sin z₂)
  have hg1 : g x₁ = z₁ := by
    simpa only [x₁, hsin1, hcos1, sub_zero, sub_self, mul_zero, add_zero, div_one] using
      hderiv_eq z₁
  have hg2 : g x₂ = (z₁ + Real.pi / 2 - 1) / (1 + α) := by
    have h := hderiv_eq z₂
    simp only [x₂, z₂, hsin2, hcos2, sub_zero, mul_one] at h ⊢
    exact h
  have hx_diff : x₁ - x₂ = -Δ := by
    simp only [x₁, x₂, z₂, hsin1, hsin2, Δ]; ring
  have hbound : |g x₁ - g x₂| ≤ L * Δ := by
    have h := hLip.lipschitz x₁ x₂
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hx_diff, abs_neg, abs_of_pos hΔ_pos] at h
    exact h
  have hgap : g x₁ - g x₂ = (2 * Real.pi * α * (k : ℝ) - (Real.pi / 2 - 1)) / (1 + α) := by
    rw [hg1, hg2]
    have h1α : (1 + α) ≠ 0 := by linarith
    field_simp [h1α]
    simp only [z₁]; ring
  have hpi_pos : 0 < 2 * Real.pi * α := by positivity
  have hk_mul : (1 + α) * (L * Δ) + (Real.pi / 2 - 1) < 2 * Real.pi * α * (k : ℝ) := by
    have := (div_lt_iff₀ hpi_pos).1 hk
    linarith
  have hlt : L * Δ < g x₁ - g x₂ := by
    rw [hgap, lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + α)]
    linarith
  have hle : g x₁ - g x₂ ≤ L * Δ := (le_abs_self _).trans hbound
  linarith

/-- **Nonsmoothness of iMAML on `ℝ`.** There exists a convex function `f : ℝ → ℝ` with Lipschitz
gradient and Lipschitz Hessian such that, for every `α > 0`, the iMAML meta-objective
`imamlMetaObj f α` does not have a globally Lipschitz gradient on `ℝ`. -/
theorem th_imaml_nonsmooth :
    ∃ (f : ℝ → ℝ) (L ρ : ℝ) (g : ℝ → ℝ),
      ConvexOn ℝ univ f ∧
      TauCeti.HasLipschitzGrad L f g ∧
      TauCeti.HasLipschitzHessian ρ f ∧
      ∀ α : ℝ, 0 < α →
        ¬ ∃ (Lφ : ℝ) (gφ : ℝ → ℝ), TauCeti.HasLipschitzGrad Lφ (imamlMetaObj f α) gφ :=
  ⟨imamlNonsmoothBase, 2, 1, fun x ↦ x - Real.sin x,
    convexOn_imamlNonsmoothBase,
    hasLipschitzGrad_imamlNonsmoothBase,
    hasLipschitzHessian_imamlNonsmoothBase,
    fun _ hα ↦ not_hasLipschitzGrad_imamlMetaObj_nonsmooth hα⟩

/-- **Nonsmoothness of iMAML on `EuclideanSpace ℝ (Fin d)`.** For every positive dimension `0 < d`,
there exists a convex function `f : EuclideanSpace ℝ (Fin d) → ℝ` with Lipschitz gradient and
Lipschitz Hessian such that, for every `α > 0`, the iMAML meta-objective `imamlMetaObj f α` does
not have a globally Lipschitz gradient on `EuclideanSpace ℝ (Fin d)`. -/
theorem th_imaml_nonsmooth_euclidean {d : ℕ} (hd : 0 < d) :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (L ρ : ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      ConvexOn ℝ univ f ∧
      TauCeti.HasLipschitzGrad L f g ∧
      TauCeti.HasLipschitzHessian ρ f ∧
      ∀ α : ℝ, 0 < α →
        ¬ ∃ (Lφ : ℝ) (gφ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
          TauCeti.HasLipschitzGrad Lφ (imamlMetaObj f α) gφ := by
  let i₀ : Fin d := ⟨0, hd⟩
  refine ⟨fun x ↦ imamlNonsmoothBase (x i₀), 2, 1,
    fun x ↦ EuclideanSpace.single i₀ (x i₀ - Real.sin (x i₀)),
    convexOn_lift_coord0 hd convexOn_imamlNonsmoothBase,
    hasLipschitzGrad_lift_coord0 hd (by norm_num)
      hasDerivAt_imamlNonsmoothBase abs_imamlNonsmoothDeriv_sub_le,
    hasLipschitzHessian_lift_coord0 hd zero_le_one
      hasDerivAt_imamlNonsmoothBase hasDerivAt_imamlNonsmoothDeriv abs_imamlNonsmoothHess_sub_le,
    fun α hα ⟨Lφ, gφ, hLip⟩ ↦ not_hasLipschitzGrad_imamlMetaObj_nonsmooth hα ?_⟩
  let singleCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i₀).adjoint
  have hsingle_apply : ∀ t : ℝ, singleCLM t = EuclideanSpace.single i₀ t := fun t ↦ by
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_single_left]
    simp [mul_comm]
  refine ⟨Lφ, fun t ↦ gφ (EuclideanSpace.single i₀ t) i₀, hLip.nonneg, fun t ↦ ?_,
    fun s t ↦ ?_⟩
  · have hcomp := (hLip.hasFDerivAt (EuclideanSpace.single i₀ t)).comp t
      (singleCLM.hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ (hsingle_apply u).symm))
    have heq : (imamlMetaObj (fun x : EuclideanSpace ℝ (Fin d) ↦ imamlNonsmoothBase (x i₀)) α ∘
        fun u : ℝ ↦ EuclideanSpace.single (𝕜 := ℝ) i₀ u) =
        imamlMetaObj imamlNonsmoothBase α := funext fun u ↦
      imamlMetaObj_lift_coord0_single hd convexOn_imamlNonsmoothBase hα
        hasDerivAt_imamlNonsmoothBase u
    rw [heq] at hcomp
    refine hcomp.congr_fderiv ?_
    ext
    simp [ContinuousLinearMap.comp_apply, hsingle_apply, EuclideanSpace.inner_single_right]
  · have h1 := hLip.lipschitz (EuclideanSpace.single i₀ s) (EuclideanSpace.single i₀ t)
    have hcoord : |gφ (EuclideanSpace.single i₀ s) i₀ - gφ (EuclideanSpace.single i₀ t) i₀| ≤
        ‖gφ (EuclideanSpace.single i₀ s) - gφ (EuclideanSpace.single i₀ t)‖ := by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (gφ (EuclideanSpace.single i₀ s) - gφ (EuclideanSpace.single i₀ t)) i₀
    have hsub : EuclideanSpace.single (𝕜 := ℝ) i₀ s - EuclideanSpace.single (𝕜 := ℝ) i₀ t =
        EuclideanSpace.single (𝕜 := ℝ) i₀ (s - t) := by
      ext i
      by_cases hi : i = i₀
      · subst hi; simp
      · simp [hi]
    have hst : ‖EuclideanSpace.single (𝕜 := ℝ) i₀ s -
        EuclideanSpace.single (𝕜 := ℝ) i₀ t‖ = |s - t| := by
      rw [hsub, PiLp.norm_single, Real.norm_eq_abs]
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact hcoord.trans (h1.trans_eq (by rw [hst]))

end NonsmoothCounterexample

end Papers.arxiv_2301_06806

end
