module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Bonorino, Giovanni Nunes, Álvaro
   Ramos, Jaime Ripoll, Lisandra Sauer, Miriam Telichevesky, "On the non-parabolicity of
   $Sol_3$", arXiv:2312.16302, https://arxiv.org/abs/2312.16302. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Connection
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule

/-!
# Hyperbolic Laplacian, radial 1/4-eigenfunction, and drift-harmonic solution

This module develops the hyperbolic-plane construction used to produce a positive non-constant
harmonic function on `Sol_3`, working on the canonical upper half-plane model
`TauCeti.UpperHalfSpace ℝ` with metric `(dy² + dη²) / η²`.

## Main results

* Coordinate formulas `upperHalfSpace_mgradient_apply`, `upperHalfSpace_laplaceBeltrami_eq`, and
  `upperHalfSpace_laplaceBeltrami_eq_deriv` for the Riemannian gradient and Laplace--Beltrami
  operator on `TauCeti.UpperHalfSpace ℝ`.
* The unit vertical drift field `hypDriftField`, its geodesic orbits `hypDriftOrbit`, the
  horocycle signed distance `horocycleSignedDist` (`∇ s = J`, `‖∇ s‖ = 1`, `Δ s = 1`), and the
  exponential weight `horocycleExpHalf` (`w = e^{s/2}`, `Δ w = (3/4) w`, `⟨∇ w, J⟩ = (1/2) w`).
* The explicit radial `1/4`-eigenfunction `radialEigenfunction` given by the circular average of
  the square root of the Poisson kernel (`C²`, strictly positive, normalized to `1` at `(0, 1)`,
  radial in the hyperbolic distance from `(0, 1)`, solving `Δ v + (1/4) v = 0`, non-constant).
* The drift-harmonic solution `driftHarmonicSolution = v * w`, solving `Δ u - ⟨∇ u, J⟩ = 0` on
  `TauCeti.UpperHalfSpace ℝ` with `u > 0`, `u(0, 1) = 1`, and `u(0, 2) < 1`.

All results are proved under standard Lean axioms.
-/

public section

open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2312_16302

open TauCeti.UpperHalfSpace (height height_pos snd_coe constantField constantField_apply)
open TauCeti.Manifold (mgradient laplaceBeltrami hessian curveVelocity IsGeodesicCurve)

local notation "H2" => TauCeti.UpperHalfSpace ℝ
local notation "P2" => WithLp 2 (ℝ × ℝ)
local notation "JH" => 𝓘(ℝ, WithLp 2 (ℝ × ℝ))

/-! ### Basepoint and coordinate constructors -/

/-- The basepoint `(0, 1)` in the upper half-plane model of the hyperbolic plane. -/
def hypOrigin : H2 := TauCeti.UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) zero_lt_one

/-- Definition of `hypOrigin` as a point of `TauCeti.UpperHalfSpace ℝ`. -/
theorem hypOrigin_def :
    hypOrigin = TauCeti.UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) zero_lt_one := by rfl

/-- Model-space coordinates of `hypOrigin`. -/
@[simp] theorem coe_hypOrigin : (hypOrigin : P2) = WithLp.toLp 2 (0, 1) := by
  rw [hypOrigin_def]; exact TauCeti.UpperHalfSpace.coe_mk _ _

/-- The height coordinate of `hypOrigin` is `1`. -/
@[simp] theorem height_hypOrigin : height hypOrigin = 1 := by
  rw [hypOrigin_def]; exact TauCeti.UpperHalfSpace.height_mk _ _

/-- Construct a point `(y, η)` of the upper half-plane from coordinates with `0 < η`. -/
def hypMk (y η : ℝ) (hη : 0 < η) : H2 := TauCeti.UpperHalfSpace.mk (WithLp.toLp 2 (y, η)) hη

/-- Definition of `hypMk` in terms of `TauCeti.UpperHalfSpace.mk`. -/
theorem hypMk_def (y η : ℝ) (hη : 0 < η) :
    hypMk y η hη = TauCeti.UpperHalfSpace.mk (WithLp.toLp 2 (y, η)) hη := by rfl

/-- Model-space coordinates of `hypMk y η hη`. -/
@[simp] theorem coe_hypMk (y η : ℝ) (hη : 0 < η) : (hypMk y η hη : P2) = WithLp.toLp 2 (y, η) := by
  rw [hypMk_def]; exact TauCeti.UpperHalfSpace.coe_mk _ _

/-- The height coordinate of `hypMk y η hη` is `η`. -/
@[simp] theorem height_hypMk (y η : ℝ) (hη : 0 < η) : height (hypMk y η hη) = η := by
  rw [hypMk_def]; exact TauCeti.UpperHalfSpace.height_mk _ _

/-! ### Part 1: Coordinate gradient and Laplace--Beltrami operator on `UpperHalfSpace ℝ` -/

private def e1 : P2 := WithLp.toLp 2 (1, 0)
private def e2 : P2 := WithLp.toLp 2 (0, 1)

private lemma mvfderiv_coe_apply (x : H2) (v : TangentSpace JH x) :
    mvfderiv JH (TauCeti.UpperHalfSpace.coe : H2 → P2) x v = tangentSpaceCastModel JH x v :=
  TauCeti.mvfderiv_apply_of_eventuallyEq_extChartAt
    (Filter.Eventually.of_forall fun y ↦ by simp [extChartAt]) v

private lemma mvfderiv_comp_coe {f : H2 → ℝ} {F : P2 → ℝ} {L : P2 →L[ℝ] ℝ} {x : H2}
    (hf : ∀ q : H2, f q = F (q : P2)) (hF : HasFDerivAt F L (x : P2)) (v : TangentSpace JH x) :
    mvfderiv JH f x v = L (tangentSpaceCastModel JH x v) := by
  rw [show f = F ∘ TauCeti.UpperHalfSpace.coe from funext hf,
    TauCeti.mvfderiv_comp_apply_of_differentiableAt hF.differentiableAt
      (TauCeti.UpperHalfSpace.contMDiff_coe.mdifferentiableAt (by simp)) v,
    mvfderiv_coe_apply, hF.fderiv]

private lemma p2_decomp (u : P2) : u = u.fst • e1 + u.snd • e2 :=
  (WithLp.ext_iff 2).2 (by ext <;> simp [e1, e2])

/-- Coordinate formula for the Riemannian gradient on `TauCeti.UpperHalfSpace ℝ`: if `f` agrees
with a coordinate function `F` having Fréchet derivative `L` at `x`, then `∇ f(x)` is
`η² (L(1, 0), L(0, 1))` in the model-space identification. -/
theorem upperHalfSpace_mgradient_apply {f : H2 → ℝ} {F : P2 → ℝ} {L : P2 →L[ℝ] ℝ} {x : H2}
    (hf : ∀ q : H2, f q = F (q : P2)) (hF : HasFDerivAt F L (x : P2)) :
    tangentSpaceCastModel JH x (mgradient JH f x) =
      (height x) ^ 2 • WithLp.toLp 2 (L (WithLp.toLp 2 (1, 0)), L (WithLp.toLp 2 (0, 1))) := by
  apply ext_inner_right ℝ; intro u
  have hinner := TauCeti.Manifold.inner_mgradient (I := JH) (f := f) (x := x) (constantField u x)
  rw [TauCeti.UpperHalfSpace.inner_def, constantField_apply, ContinuousLinearEquiv.apply_symm_apply,
    mvfderiv_comp_coe hf hF, ContinuousLinearEquiv.apply_symm_apply,
    div_eq_iff (pow_ne_zero 2 (height_pos x).ne')] at hinner
  rw [show inner ℝ (tangentSpaceCastModel JH x (mgradient JH f x)) u = height x ^ 2 * L u by
    linarith, real_inner_smul_left]
  congr 1; conv_lhs => rw [p2_decomp u]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; simp [e1, e2]

private lemma upperHalfSpace_orthonormal_vec (x : H2) :
    Orthonormal ℝ (fun i : Fin 2 ↦ height x • constantField (if i = 0 then e1 else e2) x) := by
  rw [orthonormal_iff_ite]; intro i j
  rw [real_inner_smul_left, real_inner_smul_right, TauCeti.UpperHalfSpace.inner_def]
  simp only [constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hne : height x ≠ 0 := (height_pos x).ne'
  fin_cases i <;> fin_cases j <;> simp [e1, e2] <;> field_simp [hne]

private lemma finrank_tangentSpace_H2 (x : H2) :
    Module.finrank ℝ (TangentSpace JH x) = Fintype.card (Fin 2) := by
  rw [(tangentSpaceCastModel JH x).toLinearEquiv.finrank_eq,
    (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]; simp

/-- Coordinate formula for the Laplace--Beltrami operator on `TauCeti.UpperHalfSpace ℝ` in terms
of iterated Fréchet derivatives along the standard coordinate directions. -/
theorem upperHalfSpace_laplaceBeltrami_eq {f : H2 → ℝ} {F : P2 → ℝ} {x : H2}
    (hf : ∀ q : H2, f q = F (q : P2)) (hF : ContDiffAt ℝ 2 F (x : P2)) :
    laplaceBeltrami JH f x =
      (height x) ^ 2 *
        (fderiv ℝ (fun p : P2 ↦ fderiv ℝ F p (WithLp.toLp 2 (1, 0))) (x : P2)
            (WithLp.toLp 2 (1, 0)) +
          fderiv ℝ (fun p : P2 ↦ fderiv ℝ F p (WithLp.toLp 2 (0, 1))) (x : P2)
            (WithLp.toLp 2 (0, 1))) := by
  let b0 := basisOfOrthonormalOfCardEqFinrank (upperHalfSpace_orthonormal_vec x)
    (finrank_tangentSpace_H2 x).symm
  let b := b0.toOrthonormalBasis (by
    simpa [b0, coe_basisOfOrthonormalOfCardEqFinrank] using upperHalfSpace_orthonormal_vec x)
  rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian JH f x b, Fin.sum_univ_two]
  have hb0 : b 0 = height x • constantField e1 x := by
    simp [b, b0, coe_basisOfOrthonormalOfCardEqFinrank]
  have hb1 : b 1 = height x • constantField e2 x := by
    simp [b, b0, coe_basisOfOrthonormalOfCardEqFinrank]
  rw [hb0, hb1]; simp only [TauCeti.Manifold.hessian_smul_left, TauCeti.Manifold.hessian_smul_right]
  have hf_cmd : ContMDiffAt JH 𝓘(ℝ) 2 f x := by
    rw [show f = F ∘ TauCeti.UpperHalfSpace.coe from funext hf]
    exact hF.contMDiffAt.comp x (TauCeti.UpperHalfSpace.contMDiff_coe.of_le (by simp) x)
  have hev : ∀ᶠ p in 𝓝 (x : P2), DifferentiableAt ℝ F p :=
    (hF.eventually (by norm_num)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have hH (u : P2) : hessian JH f x (constantField u x) (constantField u x) =
      fderiv ℝ (fun p : P2 ↦ fderiv ℝ F p u) (x : P2) u -
        mvfderiv JH f x (CovariantDerivative.leviCivitaConnection JH H2
          (constantField u) x (constantField u x)) := by
    rw [TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub x hf_cmd (constantField u) (constantField u)
      ((TauCeti.UpperHalfSpace.contMDiff_constantField u x).mdifferentiableAt (by simp))]
    congr 1
    have hevH : (fun y : H2 ↦ mvfderiv JH f y (constantField u y)) =ᶠ[𝓝 x]
        fun y : H2 ↦ fderiv ℝ F (y : P2) u := by
      filter_upwards [TauCeti.UpperHalfSpace.contMDiff_coe.continuous.continuousAt.eventually hev]
        with y hy
      rw [mvfderiv_comp_coe hf hy.hasFDerivAt, constantField_apply,
        ContinuousLinearEquiv.apply_symm_apply]
    rw [Filter.EventuallyEq.mvfderiv_eq hevH]
    have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ F) (x : P2) := by
      simpa using hF.fderiv_right (m := 1) (by norm_num)
    have hdu : DifferentiableAt ℝ (fun p : P2 ↦ fderiv ℝ F p u) (x : P2) :=
      (ContinuousLinearMap.apply ℝ ℝ u).differentiableAt.comp (x : P2)
        (hcd1.differentiableAt one_ne_zero)
    rw [mvfderiv_comp_coe (fun _ ↦ rfl) hdu.hasFDerivAt, constantField_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [hH e1, hH e2]
  have hconn : CovariantDerivative.leviCivitaConnection JH H2 (constantField e1) x
        (constantField e1 x) +
      CovariantDerivative.leviCivitaConnection JH H2 (constantField e2) x
        (constantField e2 x) = 0 := by
    apply (tangentSpaceCastModel JH x).injective
    rw [map_add, map_zero]
    simp only [constantField_apply, TauCeti.UpperHalfSpace.leviCivitaConnection_const_apply]
    exact (WithLp.ext_iff 2).2 (by ext <;> simp [e1, e2])
  have hcancel : mvfderiv JH f x (CovariantDerivative.leviCivitaConnection JH H2
        (constantField e1) x (constantField e1 x)) +
      mvfderiv JH f x (CovariantDerivative.leviCivitaConnection JH H2
        (constantField e2) x (constantField e2 x)) = 0 := by
    rw [← map_add, hconn, map_zero]
  change _ = height x ^ 2 *
    (fderiv ℝ (fun p : P2 ↦ fderiv ℝ F p e1) (x : P2) e1 +
      fderiv ℝ (fun p : P2 ↦ fderiv ℝ F p e2) (x : P2) e2)
  linear_combination -(height x ^ 2) * hcancel

private lemma deriv2_comp_line {F : P2 → ℝ} {γ : ℝ → P2} {v : P2} {t₀ : ℝ} {p₀ : P2}
    (hF : ContDiffAt ℝ 2 F p₀) (hγc : Continuous γ) (hγ0 : γ t₀ = p₀)
    (hγd : ∀ t, HasDerivAt γ v t) :
    deriv (fun t ↦ deriv (fun t' ↦ F (γ t')) t) t₀ =
      fderiv ℝ (fun p : P2 ↦ fderiv ℝ F p v) p₀ v := by
  have hev : ∀ᶠ p in 𝓝 p₀, DifferentiableAt ℝ F p :=
    (hF.eventually (by norm_num)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have hγt : Tendsto γ (𝓝 t₀) (𝓝 p₀) := hγ0 ▸ (hγc.continuousAt (x := t₀)).tendsto
  have hev1 : (fun t ↦ deriv (fun t' ↦ F (γ t')) t) =ᶠ[𝓝 t₀] fun t ↦ fderiv ℝ F (γ t) v := by
    filter_upwards [hγt.eventually hev] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hγd t)).deriv
  rw [hev1.deriv_eq]
  have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ F) p₀ := by
    simpa using hF.fderiv_right (m := 1) (by norm_num)
  have hdv : DifferentiableAt ℝ (fun p : P2 ↦ fderiv ℝ F p v) p₀ :=
    (ContinuousLinearMap.apply ℝ ℝ v).differentiableAt.comp p₀ (hcd1.differentiableAt one_ne_zero)
  have hdv' : HasFDerivAt (fun p : P2 ↦ fderiv ℝ F p v)
      (fderiv ℝ (fun p : P2 ↦ fderiv ℝ F p v) p₀) (γ t₀) := by
    rw [hγ0]; exact hdv.hasFDerivAt
  exact (hdv'.comp_hasDerivAt t₀ (hγd t₀)).deriv

/-- Coordinate formula for the Laplace--Beltrami operator on `TauCeti.UpperHalfSpace ℝ` in terms
of repeated scalar partial derivatives `∂_y² F + ∂_η² F`. -/
theorem upperHalfSpace_laplaceBeltrami_eq_deriv {f : H2 → ℝ} {F : P2 → ℝ} {x : H2}
    (hf : ∀ q : H2, f q = F (q : P2)) (hF : ContDiffAt ℝ 2 F (x : P2)) :
    laplaceBeltrami JH f x =
      height x ^ 2 *
        (deriv (fun y ↦ deriv (fun y' ↦ F (WithLp.toLp 2 (y', height x))) y) (x : P2).fst +
          deriv (fun η ↦ deriv (fun η' ↦ F (WithLp.toLp 2 ((x : P2).fst, η'))) η) (height x)) := by
  rw [upperHalfSpace_laplaceBeltrami_eq hf hF]
  let toLpE := (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toContinuousLinearEquiv
  have hx : WithLp.toLp 2 ((x : P2).fst, height x) = (x : P2) :=
    (WithLp.ext_iff 2).2 (Prod.ext rfl (snd_coe x).symm)
  have h1 := deriv2_comp_line (γ := fun y ↦ WithLp.toLp 2 (y, height x)) (v := e1) hF
    (toLpE.continuous.comp (continuous_id.prodMk continuous_const)) hx
    (fun y ↦ toLpE.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_id y).prodMk (hasDerivAt_const y _)))
  have h2 := deriv2_comp_line (γ := fun η ↦ WithLp.toLp 2 ((x : P2).fst, η)) (v := e2) hF
    (toLpE.continuous.comp (continuous_const.prodMk continuous_id)) hx
    (fun η ↦ toLpE.hasFDerivAt.comp_hasDerivAt η ((hasDerivAt_const η _).prodMk (hasDerivAt_id η)))
  rw [h1, h2]; rfl

/-! ### Part 2: Drift vector field, geodesic orbits, horocycle distance, and exponential weight -/

/-- The unit downward vertical drift vector field `-η ∂_η` on `TauCeti.UpperHalfSpace ℝ`. -/
def hypDriftField (x : H2) : TangentSpace JH x :=
  (-(height x)) • constantField (WithLp.toLp 2 (0, 1)) x

/-- Explicit formula for `hypDriftField`. -/
theorem hypDriftField_def (x : H2) :
    hypDriftField x = (-(height x)) • constantField (WithLp.toLp 2 (0, 1)) x := by rfl

/-- The drift vector field has unit hyperbolic norm everywhere. -/
theorem norm_hypDriftField (x : H2) : ‖hypDriftField x‖ = 1 := by
  rw [hypDriftField_def, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (height_pos x),
    TauCeti.UpperHalfSpace.norm_def, constantField_apply, ContinuousLinearEquiv.apply_symm_apply]
  have h1 : ‖(WithLp.toLp 2 (0, 1) : P2)‖ = 1 := by rw [WithLp.prod_norm_eq_of_L2]; norm_num
  rw [h1, mul_one_div_cancel (height_pos x).ne']

/-- The vertical integral curve `t ↦ (y₀, η₀ e^{-t})` of the drift field `hypDriftField`. -/
def hypDriftOrbit (y₀ η₀ : ℝ) (hη₀ : 0 < η₀) (t : ℝ) : H2 :=
  hypMk y₀ (η₀ * Real.exp (-t)) (mul_pos hη₀ (Real.exp_pos _))

/-- Explicit definition of `hypDriftOrbit`. -/
theorem hypDriftOrbit_def (y₀ η₀ : ℝ) (hη₀ : 0 < η₀) (t : ℝ) :
    hypDriftOrbit y₀ η₀ hη₀ t = hypMk y₀ (η₀ * Real.exp (-t)) (mul_pos hη₀ (Real.exp_pos _)) := by
  rfl

/-- Model-space coordinates of `hypDriftOrbit`. -/
@[simp] theorem coe_hypDriftOrbit (y₀ η₀ : ℝ) (hη₀ : 0 < η₀) (t : ℝ) :
    (hypDriftOrbit y₀ η₀ hη₀ t : P2) = WithLp.toLp 2 (y₀, η₀ * Real.exp (-t)) := by
  rw [hypDriftOrbit_def, coe_hypMk]

/-- Height coordinate of `hypDriftOrbit`. -/
@[simp] theorem height_hypDriftOrbit (y₀ η₀ : ℝ) (hη₀ : 0 < η₀) (t : ℝ) :
    height (hypDriftOrbit y₀ η₀ hη₀ t) = η₀ * Real.exp (-t) := by
  rw [hypDriftOrbit_def, height_hypMk]

private lemma hasDerivAt_coe_hypDriftOrbit (y₀ η₀ : ℝ) (hη₀ : 0 < η₀) (t : ℝ) :
    HasDerivAt (fun s ↦ (hypDriftOrbit y₀ η₀ hη₀ s : P2))
      (WithLp.toLp 2 (0, -(η₀ * Real.exp (-t)))) t := by
  rw [show (fun s ↦ (hypDriftOrbit y₀ η₀ hη₀ s : P2)) =
      fun s ↦ WithLp.toLp 2 (y₀, η₀ * Real.exp (-s)) from funext (coe_hypDriftOrbit y₀ η₀ hη₀)]
  have hexp : HasDerivAt (fun s : ℝ ↦ η₀ * Real.exp (-s)) (-(η₀ * Real.exp (-t))) t := by
    simpa [mul_neg, neg_mul] using ((hasDerivAt_neg t).exp).const_mul η₀
  exact (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
    t ((hasDerivAt_const t y₀).prodMk hexp)

private lemma hasDerivAt_deriv_coe_hypDriftOrbit (η₀ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (WithLp.toLp 2 (0, -(η₀ * Real.exp (-s))) : P2))
      (WithLp.toLp 2 (0, η₀ * Real.exp (-t))) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ -(η₀ * Real.exp (-s))) (η₀ * Real.exp (-t)) t := by
    have h1 := (((hasDerivAt_neg t).exp).const_mul η₀).neg
    rw [show (-fun s : ℝ ↦ η₀ * Real.exp (-s)) = fun s ↦ -(η₀ * Real.exp (-s)) from rfl] at h1
    simpa [mul_neg, neg_mul] using h1
  exact (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
    t ((hasDerivAt_const t (0 : ℝ)).prodMk hexp)

private lemma contMDiff_hypDriftOrbit (y₀ η₀ : ℝ) (hη₀ : 0 < η₀) :
    ContMDiff 𝓘(ℝ, ℝ) JH 2 (hypDriftOrbit y₀ η₀ hη₀) := by
  refine TauCeti.UpperHalfSpace.contMDiff_coe_comp_iff.mp ?_
  rw [show TauCeti.UpperHalfSpace.coe ∘ hypDriftOrbit y₀ η₀ hη₀ =
      fun s ↦ WithLp.toLp 2 (y₀, η₀ * Real.exp (-s)) from funext (coe_hypDriftOrbit y₀ η₀ hη₀)]
  exact ((WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_const.prodMk (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)))).contMDiff

/-- The curve `hypDriftOrbit` is an integral curve of `hypDriftField`. -/
theorem curveVelocity_hypDriftOrbit (y₀ η₀ : ℝ) (hη₀ : 0 < η₀) (t : ℝ) :
    curveVelocity JH (hypDriftOrbit y₀ η₀ hη₀) t = hypDriftField (hypDriftOrbit y₀ η₀ hη₀ t) := by
  have hcmd := contMDiff_hypDriftOrbit y₀ η₀ hη₀
  have hmap := TauCeti.Manifold.curveVelocityWithin_map (I := JH) (J := JH)
    (f := TauCeti.UpperHalfSpace.coe) (γ := hypDriftOrbit y₀ η₀ hη₀) (s := Set.univ) (t := t)
    (TauCeti.UpperHalfSpace.contMDiff_coe.mdifferentiableAt (by simp)) uniqueDiffWithinAt_univ
    (hcmd.mdifferentiable (by norm_num) t).mdifferentiableWithinAt
  rw [TauCeti.Manifold.curveVelocityWithin_of_mem_nhds Filter.univ_mem,
    TauCeti.Manifold.curveVelocityWithin_of_mem_nhds Filter.univ_mem,
    TauCeti.Manifold.curveVelocity_eq_deriv] at hmap
  apply (tangentSpaceCastModel JH (hypDriftOrbit y₀ η₀ hη₀ t)).injective
  rw [← mvfderiv_coe_apply, mvfderiv_apply_eq_mfderiv_apply, ← hmap]
  change deriv (fun s ↦ (hypDriftOrbit y₀ η₀ hη₀ s : P2)) t = _
  rw [(hasDerivAt_coe_hypDriftOrbit y₀ η₀ hη₀ t).deriv, hypDriftField_def, map_smul,
    constantField_apply, ContinuousLinearEquiv.apply_symm_apply, height_hypDriftOrbit]
  exact (WithLp.ext_iff 2).2 (by ext <;> simp)

/-- Every orbit `t ↦ (y₀, η₀ e^{-t})` of `hypDriftField` is a unit-speed geodesic of `ℍ²`. -/
theorem isGeodesicCurve_hypDriftOrbit (y₀ η₀ : ℝ) (hη₀ : 0 < η₀) :
    IsGeodesicCurve JH (hypDriftOrbit y₀ η₀ hη₀) := by
  rw [← TauCeti.Manifold.isGeodesicCurveOn_univ,
    TauCeti.Manifold.isGeodesicCurveOn_iff_chart uniqueDiffOn_univ]
  refine ⟨contMDiffOn_univ.mpr (contMDiff_hypDriftOrbit y₀ η₀ hη₀), fun t _ ↦ ?_⟩
  have hcomp : extChartAt JH (hypDriftOrbit y₀ η₀ hη₀ t) ∘ hypDriftOrbit y₀ η₀ hη₀ =
      fun s ↦ (hypDriftOrbit y₀ η₀ hη₀ s : P2) := funext fun s ↦ by simp [extChartAt]
  have hd1 : derivWithin (extChartAt JH (hypDriftOrbit y₀ η₀ hη₀ t) ∘ hypDriftOrbit y₀ η₀ hη₀)
      Set.univ = fun s ↦ (WithLp.toLp 2 (0, -(η₀ * Real.exp (-s))) : P2) :=
    funext fun s ↦ by rw [derivWithin_univ, hcomp, (hasDerivAt_coe_hypDriftOrbit y₀ η₀ hη₀ s).deriv]
  rw [hd1, derivWithin_univ, (hasDerivAt_deriv_coe_hypDriftOrbit η₀ t).deriv,
    TauCeti.UpperHalfSpace.christoffelMap_leviCivitaConnection_apply]
  simp only [height_hypDriftOrbit]
  set c := -(η₀ * Real.exp (-t))
  have hcc : inner ℝ (WithLp.toLp 2 ((0 : ℝ), c)) (WithLp.toLp 2 ((0 : ℝ), c)) = c ^ 2 := by
    rw [WithLp.prod_inner_apply]
    simp [sq]
  have hsnd : (WithLp.toLp 2 ((0 : ℝ), c) : P2).snd = c := rfl
  rw [hcc, hsnd]
  have hpos : η₀ * Real.exp (-t) ≠ 0 := (mul_pos hη₀ (Real.exp_pos (-t))).ne'
  apply (WithLp.ext_iff 2).2
  apply Prod.ext
  · change 0 + (η₀ * Real.exp (-t))⁻¹ * (c ^ 2 * 0 - c * 0 - c * 0) = 0
    ring
  · change η₀ * Real.exp (-t) + (η₀ * Real.exp (-t))⁻¹ * (c ^ 2 * 1 - c * c - c * c) = 0
    dsimp [c]
    field_simp [hpos]
    ring

/-- The horocycle signed distance function `s(y, η) = -log η` on `TauCeti.UpperHalfSpace ℝ`. -/
def horocycleSignedDist (x : H2) : ℝ := -Real.log (height x)

/-- Explicit formula for `horocycleSignedDist`. -/
theorem horocycleSignedDist_def (x : H2) : horocycleSignedDist x = -Real.log (height x) := by rfl

/-- The horocycle signed distance function is smooth. -/
theorem contMDiff_horocycleSignedDist : ContMDiff JH 𝓘(ℝ) ∞ horocycleSignedDist := by
  intro x
  rw [show horocycleSignedDist = (fun p : P2 ↦ -Real.log p.snd) ∘ TauCeti.UpperHalfSpace.coe from
    funext fun q ↦ by rw [Function.comp_apply, horocycleSignedDist_def, snd_coe]]
  have hne : (WithLp.sndL 2 ℝ ℝ ℝ) (x : P2) ≠ 0 := by
    simp only [WithLp.sndL_apply, snd_coe]; exact (height_pos x).ne'
  have h1 : ContDiffAt ℝ ∞ (fun p : P2 ↦ -Real.log p.snd) (x : P2) :=
    ((Real.contDiffAt_log.mpr hne).comp (x : P2) (WithLp.sndL 2 ℝ ℝ ℝ).contDiff.contDiffAt).neg
  exact h1.contMDiffAt.comp x (TauCeti.UpperHalfSpace.contMDiff_coe.of_le le_top x)

/-- The Riemannian gradient of the horocycle signed distance equals `hypDriftField`. -/
theorem mgradient_horocycleSignedDist (x : H2) :
    mgradient JH horocycleSignedDist x = hypDriftField x := by
  let F : P2 → ℝ := fun p ↦ -Real.log p.snd
  have hf : ∀ q : H2, horocycleSignedDist q = F (q : P2) := fun q ↦ by
    rw [horocycleSignedDist_def]; simp [F]
  have hlog : HasDerivAt (fun t ↦ -Real.log t) (-(height x)⁻¹) ((x : P2).snd) := by
    rw [snd_coe]; exact (Real.hasDerivAt_log (height_pos x).ne').neg
  have hF := hlog.comp_hasFDerivAt (x : P2) (WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt
  apply (tangentSpaceCastModel JH x).injective
  rw [upperHalfSpace_mgradient_apply hf hF, hypDriftField_def, map_smul, constantField_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  have hne : height x ≠ 0 := (height_pos x).ne'
  apply (WithLp.ext_iff 2).2
  ext
  · simp
  · simp; field_simp [hne]

/-- The horocycle signed distance has unit gradient everywhere. -/
theorem norm_mgradient_horocycleSignedDist (x : H2) :
    ‖mgradient JH horocycleSignedDist x‖ = 1 := by
  rw [mgradient_horocycleSignedDist, norm_hypDriftField]

/-- The Laplace--Beltrami operator of the horocycle signed distance is identically `1`. -/
theorem laplaceBeltrami_horocycleSignedDist (x : H2) :
    laplaceBeltrami JH horocycleSignedDist x = 1 := by
  let F : P2 → ℝ := fun p ↦ -Real.log p.snd
  have hf : ∀ q : H2, horocycleSignedDist q = F (q : P2) := fun q ↦ by
    rw [horocycleSignedDist_def]; simp [F]
  have hne : (WithLp.sndL 2 ℝ ℝ ℝ) (x : P2) ≠ 0 := by
    simp only [WithLp.sndL_apply, snd_coe]; exact (height_pos x).ne'
  have hF : ContDiffAt ℝ 2 F (x : P2) :=
    (((Real.contDiffAt_log.mpr hne).comp (x : P2)
      (WithLp.sndL 2 ℝ ℝ ℝ).contDiff.contDiffAt).neg).of_le le_top
  rw [upperHalfSpace_laplaceBeltrami_eq_deriv hf hF]
  have h1 : deriv (fun y ↦ deriv (fun y' ↦ F (WithLp.toLp 2 (y', height x))) y) (x : P2).fst =
      0 := by simp [F]
  have h2 : deriv (fun η ↦ deriv (fun η' ↦ F (WithLp.toLp 2 ((x : P2).fst, η'))) η) (height x) =
      (height x ^ 2)⁻¹ := by
    have hev : (fun η ↦ deriv (fun η' ↦ F (WithLp.toLp 2 ((x : P2).fst, η'))) η) =ᶠ[𝓝 (height x)]
        fun η ↦ -η⁻¹ := by
      filter_upwards [isOpen_Ioi.mem_nhds (height_pos x)] with η hη
      exact ((Real.hasDerivAt_log hη.ne').neg).deriv
    rw [hev.deriv_eq]
    simp
  rw [h1, h2, zero_add, mul_inv_cancel₀ (pow_ne_zero 2 (height_pos x).ne')]

/-- The exponential horocycle weight `w(x) = e^{s(x) / 2}` on `TauCeti.UpperHalfSpace ℝ`. -/
def horocycleExpHalf (x : H2) : ℝ := Real.exp (horocycleSignedDist x / 2)

/-- Explicit definition of `horocycleExpHalf`. -/
theorem horocycleExpHalf_def (x : H2) :
    horocycleExpHalf x = Real.exp (horocycleSignedDist x / 2) := by rfl

/-- The exponential horocycle weight is strictly positive. -/
theorem horocycleExpHalf_pos (x : H2) : 0 < horocycleExpHalf x := Real.exp_pos _

/-- Coordinate expression `w(y, η) = η^{-1/2}` for the exponential horocycle weight. -/
theorem horocycleExpHalf_eq_rpow (x : H2) : horocycleExpHalf x = (height x) ^ (-1 / 2 : ℝ) := by
  rw [horocycleExpHalf_def, horocycleSignedDist_def, Real.rpow_def_of_pos (height_pos x)]
  congr 1; ring

/-- The exponential horocycle weight is smooth. -/
theorem contMDiff_horocycleExpHalf : ContMDiff JH 𝓘(ℝ) ∞ horocycleExpHalf :=
  (Real.contDiff_exp.comp (contDiff_id.div_const 2)).contMDiff.comp contMDiff_horocycleSignedDist

/-- Gradient identity `∇ w = (1 / 2) w ∇ s`. -/
theorem mgradient_horocycleExpHalf (x : H2) :
    mgradient JH horocycleExpHalf x =
      ((1 / 2 : ℝ) * horocycleExpHalf x) • mgradient JH horocycleSignedDist x := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (t / 2)) ((1 / 2 : ℝ) * horocycleExpHalf x)
      (horocycleSignedDist x) := by
    simpa [horocycleExpHalf_def, mul_comm] using
      ((hasDerivAt_id (horocycleSignedDist x)).div_const 2).exp
  exact TauCeti.Manifold.mgradient_comp_hasDerivAt (I := JH) (f := horocycleSignedDist)
    hd (contMDiff_horocycleSignedDist.mdifferentiable (by simp) x)

/-- Laplacian eigenvalue identity `Δ w = (3 / 4) w`. -/
theorem laplaceBeltrami_horocycleExpHalf (x : H2) :
    laplaceBeltrami JH horocycleExpHalf x = (3 / 4 : ℝ) * horocycleExpHalf x := by
  let h : ℝ → ℝ := fun t ↦ Real.exp (t / 2)
  have hh : ContDiffOn ℝ 2 h Set.univ :=
    (Real.contDiff_exp.comp (contDiff_id.div_const 2)).contDiffOn.of_le le_top
  have hd1 : ∀ t, deriv h t = (1 / 2 : ℝ) * Real.exp (t / 2) := fun t ↦ by
    have := (((hasDerivAt_id t).div_const 2).exp).deriv
    change deriv (fun y ↦ Real.exp (y / 2)) t = _
    rw [show (fun y : ℝ ↦ Real.exp (y / 2)) = fun y ↦ Real.exp (id y / 2) from rfl, this]
    simp only [id_eq]; ring
  have hd2 : deriv (deriv h) (horocycleSignedDist x) = (1 / 4 : ℝ) * horocycleExpHalf x := by
    rw [show deriv h = fun t ↦ (1 / 2 : ℝ) * Real.exp (t / 2) from funext hd1]
    have h1 := (((hasDerivAt_id (horocycleSignedDist x)).div_const 2).exp).const_mul (1 / 2 : ℝ)
    rw [show (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (t / 2)) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (id t / 2) from rfl, h1.deriv, horocycleExpHalf_def]
    simp only [id_eq]; ring
  have hlap := TauCeti.Manifold.laplaceBeltrami_comp JH isOpen_univ hh
    (contMDiff_horocycleSignedDist.of_le (by simp)) (fun _ ↦ Set.mem_univ _) x
  rw [show h ∘ horocycleSignedDist = horocycleExpHalf from rfl, hd1, hd2,
    laplaceBeltrami_horocycleSignedDist, norm_mgradient_horocycleSignedDist] at hlap
  rw [hlap, horocycleExpHalf_def]; ring

/-- Directional derivative of `w` along `hypDriftField`: `⟨∇ w, J⟩ = (1 / 2) w`. -/
theorem inner_mgradient_horocycleExpHalf_hypDriftField (x : H2) :
    inner ℝ (mgradient JH horocycleExpHalf x) (hypDriftField x) =
      (1 / 2 : ℝ) * horocycleExpHalf x := by
  rw [mgradient_horocycleExpHalf, mgradient_horocycleSignedDist, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_hypDriftField]; ring

/-! ### Part 3: Explicit radial `1/4`-eigenfunction of the hyperbolic plane -/

/-- Denominator `(y sin θ + cos θ)² + η² sin² θ` of the Poisson kernel on `ℍ²`. -/
def poissonDenom (y η θ : ℝ) : ℝ := (y * Real.sin θ + Real.cos θ) ^ 2 + η ^ 2 * Real.sin θ ^ 2

/-- Explicit formula for `poissonDenom`. -/
theorem poissonDenom_def (y η θ : ℝ) :
    poissonDenom y η θ = (y * Real.sin θ + Real.cos θ) ^ 2 + η ^ 2 * Real.sin θ ^ 2 := by rfl

/-- The Poisson kernel denominator is strictly positive whenever `0 < η`. -/
theorem poissonDenom_pos {y η : ℝ} (hη : 0 < η) (θ : ℝ) : 0 < poissonDenom y η θ := by
  rw [poissonDenom_def]
  by_cases hs : Real.sin θ = 0
  · have hc : Real.cos θ ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq θ, sq_eq_zero_iff.mpr hs]
    simp [hs, hc]
  · nlinarith [sq_nonneg (y * Real.sin θ + Real.cos θ),
      mul_pos (sq_pos_of_pos hη) (sq_pos_of_ne_zero hs)]

/-- Square root of the Poisson kernel `(η / poissonDenom y η θ)^(1/2)` on `ℍ²`. -/
def poissonHalfKernel (y η θ : ℝ) : ℝ := (η / poissonDenom y η θ) ^ (1 / 2 : ℝ)

/-- Explicit formula for `poissonHalfKernel`. -/
theorem poissonHalfKernel_def (y η θ : ℝ) :
    poissonHalfKernel y η θ = (η / poissonDenom y η θ) ^ (1 / 2 : ℝ) := by rfl

/-- The square root of the Poisson kernel is strictly positive for `0 < η`. -/
theorem poissonHalfKernel_pos {y η : ℝ} (hη : 0 < η) (θ : ℝ) : 0 < poissonHalfKernel y η θ :=
  Real.rpow_pos_of_pos (div_pos hη (poissonDenom_pos hη θ)) _

/-- Coordinate version of the radial `1/4`-eigenfunction on `WithLp 2 (ℝ × ℝ)`. -/
def radialEigenfunctionCoord (p : P2) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonHalfKernel p.fst p.snd θ

/-- Explicit formula for `radialEigenfunctionCoord`. -/
theorem radialEigenfunctionCoord_def (p : P2) :
    radialEigenfunctionCoord p =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonHalfKernel p.fst p.snd θ := by rfl

/-- The explicit radial `1/4`-eigenfunction of `TauCeti.UpperHalfSpace ℝ`, normalized at
`hypOrigin`. -/
def radialEigenfunction (x : H2) : ℝ := radialEigenfunctionCoord (x : P2)

/-- Explicit formula for `radialEigenfunction`. -/
theorem radialEigenfunction_def (x : H2) :
    radialEigenfunction x = radialEigenfunctionCoord (x : P2) := by rfl

private lemma poissonHalfKernel_eq_mul {y η : ℝ} (hη : 0 < η) (θ : ℝ) :
    poissonHalfKernel y η θ = η ^ (1 / 2 : ℝ) * (poissonDenom y η θ) ^ (-1 / 2 : ℝ) := by
  have hD := poissonDenom_pos (y := y) hη θ
  rw [poissonHalfKernel_def, Real.div_rpow hη.le hD.le, div_eq_mul_inv,
    ← Real.rpow_neg hD.le, neg_div]

private lemma continuous_poissonDenom_rpow {y η : ℝ} (hη : 0 < η) (p : ℝ) :
    Continuous (fun θ ↦ poissonDenom y η θ ^ p) := by
  have hD : Continuous (fun θ ↦ poissonDenom y η θ) := by
    simp_rw [poissonDenom_def]; fun_prop
  exact hD.rpow continuous_const fun θ ↦ Or.inl (poissonDenom_pos hη θ).ne'

private def kernelDy (y η θ : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * η ^ (1 / 2 : ℝ) * (2 * Real.sin θ * (y * Real.sin θ + Real.cos θ)) *
    (poissonDenom y η θ) ^ (-3 / 2 : ℝ)

private def kernelDyy (y η θ : ℝ) : ℝ :=
  η ^ (1 / 2 : ℝ) * (-(Real.sin θ ^ 2) * (poissonDenom y η θ) ^ (-3 / 2 : ℝ) +
    3 * Real.sin θ ^ 2 * (y * Real.sin θ + Real.cos θ) ^ 2 * (poissonDenom y η θ) ^ (-5 / 2 : ℝ))

private def kernelDeta (y η θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * η ^ (-1 / 2 : ℝ) * (poissonDenom y η θ) ^ (-1 / 2 : ℝ) -
    Real.sin θ ^ 2 * η ^ (3 / 2 : ℝ) * (poissonDenom y η θ) ^ (-3 / 2 : ℝ)

private def kernelDetaeta (y η θ : ℝ) : ℝ :=
  -(1 / 4 : ℝ) * η ^ (-3 / 2 : ℝ) * (poissonDenom y η θ) ^ (-1 / 2 : ℝ) -
    2 * Real.sin θ ^ 2 * η ^ (1 / 2 : ℝ) * (poissonDenom y η θ) ^ (-3 / 2 : ℝ) +
    3 * Real.sin θ ^ 4 * η ^ (5 / 2 : ℝ) * (poissonDenom y η θ) ^ (-5 / 2 : ℝ)

private lemma hasDerivAt_poissonDenom_y (y η θ : ℝ) :
    HasDerivAt (fun y' ↦ poissonDenom y' η θ)
      (2 * Real.sin θ * (y * Real.sin θ + Real.cos θ)) y := by
  rw [show (fun y' ↦ poissonDenom y' η θ) =
      fun y' ↦ (y' * Real.sin θ + Real.cos θ) ^ 2 + η ^ 2 * Real.sin θ ^ 2 from
    funext fun _ ↦ poissonDenom_def _ _ _]
  have h1 : HasDerivAt (fun y' ↦ y' * Real.sin θ + Real.cos θ) (Real.sin θ) y := by
    simpa using ((hasDerivAt_id y).mul_const (Real.sin θ)).add_const (Real.cos θ)
  convert (h1.fun_pow 2).add_const (η ^ 2 * Real.sin θ ^ 2) using 1; ring

private lemma hasDerivAt_poissonDenom_eta (y η θ : ℝ) :
    HasDerivAt (fun η' ↦ poissonDenom y η' θ) (2 * η * Real.sin θ ^ 2) η := by
  rw [show (fun η' ↦ poissonDenom y η' θ) =
      fun η' ↦ (y * Real.sin θ + Real.cos θ) ^ 2 + η' ^ 2 * Real.sin θ ^ 2 from
    funext fun _ ↦ poissonDenom_def _ _ _]
  convert (((hasDerivAt_id' η).fun_pow 2).mul_const (Real.sin θ ^ 2)).const_add
    ((y * Real.sin θ + Real.cos θ) ^ 2) using 1
  ring

private lemma rpow_add_one {x : ℝ} (hx : 0 < x) (p : ℝ) : x ^ (p + 1) = x ^ p * x := by
  rw [Real.rpow_add hx, Real.rpow_one]

private lemma hasDerivAt_poissonHalfKernel_y {y η : ℝ} (hη : 0 < η) (θ : ℝ) :
    HasDerivAt (fun y' ↦ poissonHalfKernel y' η θ) (kernelDy y η θ) y := by
  rw [show (fun y' ↦ poissonHalfKernel y' η θ) =
      fun y' ↦ η ^ (1 / 2 : ℝ) * (poissonDenom y' η θ) ^ (-1 / 2 : ℝ) from
    funext fun y' ↦ poissonHalfKernel_eq_mul hη θ]
  convert ((hasDerivAt_poissonDenom_y y η θ).rpow_const (p := (-1 / 2 : ℝ))
    (Or.inl (poissonDenom_pos hη θ).ne')).const_mul (η ^ (1 / 2 : ℝ)) using 1
  rw [kernelDy]; norm_num; ring

private lemma hasDerivAt_kernelDy_y {y η : ℝ} (hη : 0 < η) (θ : ℝ) :
    HasDerivAt (fun y' ↦ kernelDy y' η θ) (kernelDyy y η θ) y := by
  have hlin : HasDerivAt (fun y' ↦ 2 * Real.sin θ * (y' * Real.sin θ + Real.cos θ))
      (2 * Real.sin θ ^ 2) y := by
    have h1 : HasDerivAt (fun y' ↦ y' * Real.sin θ + Real.cos θ) (Real.sin θ) y := by
      simpa using ((hasDerivAt_id y).mul_const (Real.sin θ)).add_const (Real.cos θ)
    convert h1.const_mul (2 * Real.sin θ) using 1; ring
  have hpow := (hasDerivAt_poissonDenom_y y η θ).rpow_const (p := (-3 / 2 : ℝ))
    (Or.inl (poissonDenom_pos hη θ).ne')
  rw [show (fun y' ↦ kernelDy y' η θ) = fun y' ↦ (-(1 / 2 : ℝ) * η ^ (1 / 2 : ℝ)) *
      ((2 * Real.sin θ * (y' * Real.sin θ + Real.cos θ)) * (poissonDenom y' η θ) ^ (-3 / 2 : ℝ))
    from funext fun _ ↦ by simp only [kernelDy, mul_assoc]]
  convert (hlin.mul hpow).const_mul (-(1 / 2 : ℝ) * η ^ (1 / 2 : ℝ)) using 1
  rw [kernelDyy]; norm_num; ring

private lemma hasDerivAt_poissonHalfKernel_eta {y η : ℝ} (hη : 0 < η) (θ : ℝ) :
    HasDerivAt (fun η' ↦ poissonHalfKernel y η' θ) (kernelDeta y η θ) η := by
  have hev : (fun η' ↦ poissonHalfKernel y η' θ) =ᶠ[𝓝 η]
      fun η' ↦ η' ^ (1 / 2 : ℝ) * (poissonDenom y η' θ) ^ (-1 / 2 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hη] with η' hη'; exact poissonHalfKernel_eq_mul hη' θ
  have h1 := (hasDerivAt_id' η).rpow_const (p := (1 / 2 : ℝ)) (Or.inl hη.ne')
  have h2 := (hasDerivAt_poissonDenom_eta y η θ).rpow_const (p := (-1 / 2 : ℝ))
    (Or.inl (poissonDenom_pos hη θ).ne')
  convert (h1.fun_mul h2).congr_of_eventuallyEq hev using 1
  have h32 : η ^ (3 / 2 : ℝ) = η ^ (1 / 2 : ℝ) * η := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, rpow_add_one hη]
  rw [kernelDeta, h32]; norm_num; ring

private lemma hasDerivAt_kernelDeta_eta {y η : ℝ} (hη : 0 < η) (θ : ℝ) :
    HasDerivAt (fun η' ↦ kernelDeta y η' θ) (kernelDetaeta y η θ) η := by
  have hD := poissonDenom_pos (y := y) hη θ
  have ht1 := (((hasDerivAt_id' η).rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hη.ne')).fun_mul
    ((hasDerivAt_poissonDenom_eta y η θ).rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hD.ne'))).const_mul
    (1 / 2 : ℝ)
  have ht2 := (((hasDerivAt_id' η).rpow_const (p := (3 / 2 : ℝ)) (Or.inl hη.ne')).fun_mul
    ((hasDerivAt_poissonDenom_eta y η θ).rpow_const (p := (-3 / 2 : ℝ)) (Or.inl hD.ne'))).const_mul
    (Real.sin θ ^ 2)
  rw [show (fun η' ↦ kernelDeta y η' θ) =
      fun η' ↦ (1 / 2 : ℝ) * (η' ^ (-1 / 2 : ℝ) * (poissonDenom y η' θ) ^ (-1 / 2 : ℝ)) -
        Real.sin θ ^ 2 * (η' ^ (3 / 2 : ℝ) * (poissonDenom y η' θ) ^ (-3 / 2 : ℝ)) from
    funext fun _ ↦ by simp only [kernelDeta, mul_assoc]]
  convert ht1.fun_sub ht2 using 1
  have h12 : η ^ (1 / 2 : ℝ) = η ^ (-1 / 2 : ℝ) * η := by
    rw [show (1 / 2 : ℝ) = (-1 / 2 : ℝ) + 1 by norm_num, rpow_add_one hη]
  have h52 : η ^ (5 / 2 : ℝ) = η ^ (3 / 2 : ℝ) * η := by
    rw [show (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 by norm_num, rpow_add_one hη]
  dsimp [kernelDetaeta]
  rw [h52]
  norm_num [neg_div]
  rw [h12]
  norm_num [neg_div]
  ring

private lemma kernelDyy_add_kernelDetaeta {y η : ℝ} (hη : 0 < η) (θ : ℝ) :
    η ^ 2 * (kernelDyy y η θ + kernelDetaeta y η θ) =
      -(1 / 4 : ℝ) * poissonHalfKernel y η θ := by
  rw [kernelDyy, kernelDetaeta, poissonHalfKernel_eq_mul hη θ]
  set D := poissonDenom y η θ with hD_def
  have hD : 0 < D := poissonDenom_pos hη θ
  have hηm32 : η ^ (-3 / 2 : ℝ) = η ^ (1 / 2 : ℝ) * (η ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast η 2, ← Real.rpow_neg hη.le, ← Real.rpow_add hη]; norm_num
  have hη52 : η ^ (5 / 2 : ℝ) = η ^ (1 / 2 : ℝ) * η ^ 2 := by
    rw [← Real.rpow_natCast η 2, ← Real.rpow_add hη]; norm_num
  have hDm32 : D ^ (-3 / 2 : ℝ) = D ^ (-1 / 2 : ℝ) * D⁻¹ := by
    rw [← Real.rpow_neg_one D, ← Real.rpow_add hD]; norm_num
  have hDm52 : D ^ (-5 / 2 : ℝ) = D ^ (-1 / 2 : ℝ) * (D ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast D 2, ← Real.rpow_neg hD.le, ← Real.rpow_add hD]; norm_num
  rw [hηm32, hη52, hDm32, hDm52]
  have hDsum : (y * Real.sin θ + Real.cos θ) ^ 2 + η ^ 2 * Real.sin θ ^ 2 = D := by
    rw [hD_def, poissonDenom_def]
  field_simp [hη.ne', hD.ne']
  rw [← hDsum]; ring

/-- Pointwise hyperbolic Laplacian eigenfunction identity for the square root of the Poisson
kernel at every fixed angle `θ`. -/
theorem poissonHalfKernel_laplacian {y η : ℝ} (hη : 0 < η) (θ : ℝ) :
    η ^ 2 * (deriv (fun y' ↦ deriv (fun y'' ↦ poissonHalfKernel y'' η θ) y') y +
      deriv (fun η' ↦ deriv (fun η'' ↦ poissonHalfKernel y η'' θ) η') η) =
      -(1 / 4 : ℝ) * poissonHalfKernel y η θ := by
  have hy1 : (fun y' ↦ deriv (fun y'' ↦ poissonHalfKernel y'' η θ) y') =
      fun y' ↦ kernelDy y' η θ := funext fun _ ↦ (hasDerivAt_poissonHalfKernel_y hη θ).deriv
  have heta1 : (fun η' ↦ deriv (fun η'' ↦ poissonHalfKernel y η'' θ) η') =ᶠ[𝓝 η]
      fun η' ↦ kernelDeta y η' θ := by
    filter_upwards [isOpen_Ioi.mem_nhds hη] with η' hη'
    exact (hasDerivAt_poissonHalfKernel_eta hη' θ).deriv
  rw [hy1, (hasDerivAt_kernelDy_y hη θ).deriv, heta1.deriv_eq,
    (hasDerivAt_kernelDeta_eta hη θ).deriv]
  exact kernelDyy_add_kernelDetaeta hη θ

private lemma contDiffOn_poissonHalfKernel_uncurry :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : P2 × ℝ ↦ poissonHalfKernel q.1.fst q.1.snd q.2)
      ({p : P2 | 0 < p.snd} ×ˢ Set.uIcc 0 (2 * Real.pi)) := by
  have hDen : ContDiff ℝ (⊤ : ℕ∞) (fun q : P2 × ℝ ↦ poissonDenom q.1.fst q.1.snd q.2) := by
    have hfst : ContDiff ℝ (⊤ : ℕ∞) (fun q : P2 × ℝ ↦ q.1.fst) :=
      (WithLp.fstL 2 ℝ ℝ ℝ).contDiff.comp contDiff_fst
    have hsnd : ContDiff ℝ (⊤ : ℕ∞) (fun q : P2 × ℝ ↦ q.1.snd) :=
      (WithLp.sndL 2 ℝ ℝ ℝ).contDiff.comp contDiff_fst
    have hsin : ContDiff ℝ (⊤ : ℕ∞) (fun q : P2 × ℝ ↦ Real.sin q.2) :=
      Real.contDiff_sin.comp contDiff_snd
    have hcos : ContDiff ℝ (⊤ : ℕ∞) (fun q : P2 × ℝ ↦ Real.cos q.2) :=
      Real.contDiff_cos.comp contDiff_snd
    exact (((hfst.mul hsin).add hcos).pow 2).add ((hsnd.pow 2).mul (hsin.pow 2))
  intro q hq
  have hη : 0 < q.1.snd := hq.1
  have hD := poissonDenom_pos (y := q.1.fst) hη q.2
  have hdiv : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun r : P2 × ℝ ↦ r.1.snd / poissonDenom r.1.fst r.1.snd r.2) q :=
    (((WithLp.sndL 2 ℝ ℝ ℝ).contDiff.comp contDiff_fst).contDiffAt).div hDen.contDiffAt hD.ne'
  exact ((Real.contDiffAt_rpow_const_of_ne (div_pos hη hD).ne').comp q hdiv).contDiffWithinAt

/-- The coordinate radial eigenfunction is `C²` on the upper half-plane `{p | 0 < p.snd}`. -/
theorem contDiffOn_radialEigenfunctionCoord :
    ContDiffOn ℝ 2 radialEigenfunctionCoord {p : P2 | 0 < p.snd} := by
  have hopen : IsOpen {p : P2 | 0 < p.snd} :=
    isOpen_lt continuous_const (WithLp.continuous_snd 2 ℝ ℝ)
  have h2 : ContDiffOn ℝ (2 : ℕ∞)
      (Function.uncurry fun p : P2 ↦ fun θ : ℝ ↦ poissonHalfKernel p.fst p.snd θ)
      ({p : P2 | 0 < p.snd} ×ˢ Set.uIcc 0 (2 * Real.pi)) :=
    contDiffOn_poissonHalfKernel_uncurry.of_le (by simp)
  exact contDiffOn_const.mul (h2.parametric_intervalIntegral (μ := (volume : Measure ℝ)) hopen)

/-- The radial `1/4`-eigenfunction is `C²` on `TauCeti.UpperHalfSpace ℝ`. -/
theorem contMDiff_radialEigenfunction : ContMDiff JH 𝓘(ℝ) 2 radialEigenfunction := by
  intro x
  have hopen : IsOpen {p : P2 | 0 < p.snd} :=
    isOpen_lt continuous_const (WithLp.continuous_snd 2 ℝ ℝ)
  have hxmem : (x : P2) ∈ {p : P2 | 0 < p.snd} := by
    change 0 < (x : P2).snd; rw [snd_coe]; exact height_pos x
  have hcd := (contDiffOn_radialEigenfunctionCoord (x : P2) hxmem).contDiffAt (hopen.mem_nhds hxmem)
  exact hcd.contMDiffAt.comp x (TauCeti.UpperHalfSpace.contMDiff_coe.of_le (by simp) x)

private lemma hasDerivAt_intervalIntegral_of_contDiffOn {g : ℝ → ℝ → ℝ} {s : Set ℝ} {x₀ a b : ℝ}
    (hs : IsOpen s) (hx₀ : x₀ ∈ s) (hg : ContDiffOn ℝ 1 g.uncurry (s ×ˢ Set.uIcc a b)) :
    HasDerivAt (fun x ↦ ∫ θ in a..b, g x θ) (∫ θ in a..b, deriv (fun x ↦ g x θ) x₀) x₀ := by
  have hf := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := (volume : Measure ℝ))
    (hs.mem_nhds hx₀) hg).hasDerivAt
  have hcont : ContinuousOn (fun θ ↦ fderiv ℝ (fun x ↦ g x θ) x₀) (Set.uIcc a b) :=
    ((hg.fderiv_left hs (n := 0)).continuousOn).comp
      (continuous_const.prodMk continuous_id).continuousOn fun θ hθ ↦ ⟨hx₀, hθ⟩
  have heval := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := (volume : Measure ℝ)))
  simpa [ContinuousLinearMap.apply_apply, fderiv_apply_one_eq_deriv] using heval ▸ hf

private lemma deriv2_radialEigenfunctionCoord_y {y η : ℝ} (hη : 0 < η) :
    deriv (fun y' ↦ deriv (fun y'' ↦ radialEigenfunctionCoord (WithLp.toLp 2 (y'', η))) y') y =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), kernelDyy y η θ := by
  have h1 : ContDiffOn ℝ 1 (Function.uncurry fun y' θ ↦ poissonHalfKernel y' η θ)
      (Set.univ ×ˢ Set.uIcc 0 (2 * Real.pi)) := by
    have hcomp : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ ((WithLp.toLp 2 (q.1, η) : P2), q.2)) :=
      ((WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
        (contDiff_fst.prodMk contDiff_const)).prodMk contDiff_snd
    exact (contDiffOn_poissonHalfKernel_uncurry.of_le (by simp)).comp hcomp.contDiffOn
      fun q hq ↦ ⟨hη, hq.2⟩
  have h2 : ContDiffOn ℝ 1 (Function.uncurry fun y' θ ↦ kernelDy y' η θ)
      (Set.univ ×ˢ Set.uIcc 0 (2 * Real.pi)) := by
    have hsin : ContDiff ℝ 1 (fun r : ℝ × ℝ ↦ Real.sin r.2) := Real.contDiff_sin.comp contDiff_snd
    have hcos : ContDiff ℝ 1 (fun r : ℝ × ℝ ↦ Real.cos r.2) := Real.contDiff_cos.comp contDiff_snd
    have hDen : ContDiff ℝ 1 (fun r : ℝ × ℝ ↦ poissonDenom r.1 η r.2) :=
      (((contDiff_fst.mul hsin).add hcos).pow 2).add (contDiff_const.mul (hsin.pow 2))
    have hlin : ContDiff ℝ 1 (fun r : ℝ × ℝ ↦ -(1 / 2 : ℝ) * η ^ (1 / 2 : ℝ) *
        (2 * Real.sin r.2 * (r.1 * Real.sin r.2 + Real.cos r.2))) :=
      contDiff_const.mul ((contDiff_const.mul hsin).mul ((contDiff_fst.mul hsin).add hcos))
    intro q _
    have hD := poissonDenom_pos (y := q.1) hη q.2
    exact (hlin.contDiffAt.mul ((Real.contDiffAt_rpow_const_of_ne (n := 1) hD.ne').comp q
      hDen.contDiffAt)).contDiffWithinAt
  have hd1 : (fun y' ↦ deriv (fun y'' ↦ radialEigenfunctionCoord (WithLp.toLp 2 (y'', η))) y') =
      fun y' ↦ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), kernelDy y' η θ := by
    funext y'
    change deriv (fun y'' ↦ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonHalfKernel y'' η θ) y' = _
    rw [((hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ (Set.mem_univ y') h1).const_mul
      (2 * Real.pi)⁻¹).deriv]
    congr 1; exact intervalIntegral.integral_congr fun θ _ ↦
      (hasDerivAt_poissonHalfKernel_y hη θ).deriv
  rw [hd1, ((hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ (Set.mem_univ y) h2).const_mul
    (2 * Real.pi)⁻¹).deriv]
  congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ (hasDerivAt_kernelDy_y hη θ).deriv

private lemma deriv2_radialEigenfunctionCoord_eta {y η : ℝ} (hη : 0 < η) :
    deriv (fun η' ↦ deriv (fun η'' ↦ radialEigenfunctionCoord (WithLp.toLp 2 (y, η''))) η') η =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), kernelDetaeta y η θ := by
  have h1 : ContDiffOn ℝ 1 (Function.uncurry fun η' θ ↦ poissonHalfKernel y η' θ)
      (Set.Ioi 0 ×ˢ Set.uIcc 0 (2 * Real.pi)) := by
    have hcomp : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ ((WithLp.toLp 2 (y, q.1) : P2), q.2)) :=
      ((WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
        (contDiff_const.prodMk contDiff_fst)).prodMk contDiff_snd
    exact (contDiffOn_poissonHalfKernel_uncurry.of_le (by simp)).comp hcomp.contDiffOn
      fun q hq ↦ ⟨hq.1, hq.2⟩
  have h2 : ContDiffOn ℝ 1 (Function.uncurry fun η' θ ↦ kernelDeta y η' θ)
      (Set.Ioi 0 ×ˢ Set.uIcc 0 (2 * Real.pi)) := by
    have hsin : ContDiff ℝ 1 (fun r : ℝ × ℝ ↦ Real.sin r.2) := Real.contDiff_sin.comp contDiff_snd
    have hcos : ContDiff ℝ 1 (fun r : ℝ × ℝ ↦ Real.cos r.2) := Real.contDiff_cos.comp contDiff_snd
    have hDen : ContDiff ℝ 1 (fun r : ℝ × ℝ ↦ poissonDenom y r.1 r.2) :=
      (((contDiff_const.mul hsin).add hcos).pow 2).add ((contDiff_fst.pow 2).mul (hsin.pow 2))
    intro q hq
    have hqη : 0 < q.1 := hq.1
    have hD := poissonDenom_pos (y := y) hqη q.2
    have ha1 := (Real.contDiffAt_rpow_const_of_ne (n := 1) (p := (-1 / 2 : ℝ)) hqη.ne').comp q
      (contDiffAt_fst (n := 1))
    have ha2 := (Real.contDiffAt_rpow_const_of_ne (n := 1) (p := (-1 / 2 : ℝ)) hD.ne').comp q
      hDen.contDiffAt
    have hb1 := (Real.contDiffAt_rpow_const_of_ne (n := 1) (p := (3 / 2 : ℝ)) hqη.ne').comp q
      (contDiffAt_fst (n := 1))
    have hb2 := (Real.contDiffAt_rpow_const_of_ne (n := 1) (p := (-3 / 2 : ℝ)) hD.ne').comp q
      hDen.contDiffAt
    exact (((contDiffAt_const.mul ha1).mul ha2).sub
      (((hsin.pow 2).contDiffAt.mul hb1).mul hb2)).contDiffWithinAt
  have hd1 : (fun η' ↦ deriv (fun η'' ↦ radialEigenfunctionCoord (WithLp.toLp 2 (y, η''))) η')
      =ᶠ[𝓝 η] fun η' ↦ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), kernelDeta y η' θ := by
    filter_upwards [isOpen_Ioi.mem_nhds hη] with η' hη'
    change deriv (fun η'' ↦ (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonHalfKernel y η'' θ) η' = _
    rw [((hasDerivAt_intervalIntegral_of_contDiffOn isOpen_Ioi hη' h1).const_mul
      (2 * Real.pi)⁻¹).deriv]
    congr 1; exact intervalIntegral.integral_congr fun θ _ ↦
      (hasDerivAt_poissonHalfKernel_eta hη' θ).deriv
  rw [hd1.deriv_eq, ((hasDerivAt_intervalIntegral_of_contDiffOn isOpen_Ioi hη h2).const_mul
    (2 * Real.pi)⁻¹).deriv]
  congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ (hasDerivAt_kernelDeta_eta hη θ).deriv

/-- The radial eigenfunction satisfies the hyperbolic eigenvalue equation `Δ v + (1 / 4) v = 0`. -/
theorem laplaceBeltrami_radialEigenfunction (x : H2) :
    laplaceBeltrami JH radialEigenfunction x + (1 / 4 : ℝ) * radialEigenfunction x = 0 := by
  have hopen : IsOpen {p : P2 | 0 < p.snd} :=
    isOpen_lt continuous_const (WithLp.continuous_snd 2 ℝ ℝ)
  have hxmem : (x : P2) ∈ {p : P2 | 0 < p.snd} := by
    change 0 < (x : P2).snd; rw [snd_coe]; exact height_pos x
  have hcd := (contDiffOn_radialEigenfunctionCoord (x : P2) hxmem).contDiffAt (hopen.mem_nhds hxmem)
  rw [upperHalfSpace_laplaceBeltrami_eq_deriv radialEigenfunction_def hcd]
  set y := (x : P2).fst; set η := height x; have hη : 0 < η := height_pos x
  rw [deriv2_radialEigenfunctionCoord_y hη, deriv2_radialEigenfunctionCoord_eta hη]
  have hcont_y : Continuous (fun θ ↦ kernelDyy y η θ) := by
    dsimp [kernelDyy]
    exact continuous_const.mul (((Real.continuous_sin.pow 2).neg.mul
      (continuous_poissonDenom_rpow hη (-3 / 2))).add
      (((continuous_const.mul (Real.continuous_sin.pow 2)).mul
        (((continuous_const.mul Real.continuous_sin).add Real.continuous_cos).pow 2)).mul
        (continuous_poissonDenom_rpow hη (-5 / 2))))
  have hcont_eta : Continuous (fun θ ↦ kernelDetaeta y η θ) := by
    dsimp [kernelDetaeta]
    exact (((continuous_const.mul (continuous_poissonDenom_rpow hη (-1 / 2))).sub
      (((continuous_const.mul (Real.continuous_sin.pow 2)).mul continuous_const).mul
        (continuous_poissonDenom_rpow hη (-3 / 2)))).add
      (((continuous_const.mul (Real.continuous_sin.pow 4)).mul continuous_const).mul
        (continuous_poissonDenom_rpow hη (-5 / 2))))
  have hsum :
      η ^ 2 * ((2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), kernelDyy y η θ) +
          (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), kernelDetaeta y η θ)) =
        (2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), (-(1 / 4 : ℝ) * poissonHalfKernel y η θ) := by
    rw [← mul_add, ← mul_assoc, mul_comm (η ^ 2), mul_assoc,
      ← intervalIntegral.integral_add (hcont_y.intervalIntegrable _ _)
        (hcont_eta.intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ kernelDyy_add_kernelDetaeta hη θ
  rw [hsum, intervalIntegral.integral_const_mul, radialEigenfunction_def,
    radialEigenfunctionCoord_def, snd_coe]
  ring

/-- The radial eigenfunction is strictly positive everywhere on `TauCeti.UpperHalfSpace ℝ`. -/
theorem radialEigenfunction_pos (x : H2) : 0 < radialEigenfunction x := by
  rw [radialEigenfunction_def, radialEigenfunctionCoord_def, snd_coe]
  set y := (x : P2).fst; set η := height x; have hη : 0 < η := height_pos x
  have hcont : Continuous (fun θ ↦ poissonHalfKernel y η θ) := by
    rw [show (fun θ ↦ poissonHalfKernel y η θ) =
        fun θ ↦ η ^ (1 / 2 : ℝ) * poissonDenom y η θ ^ (-1 / 2 : ℝ) from
      funext fun θ ↦ poissonHalfKernel_eq_mul hη θ]
    exact continuous_const.mul (continuous_poissonDenom_rpow hη (-1 / 2))
  have hint : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonHalfKernel y η θ := by
    calc (0 : ℝ) = ∫ _θ in (0 : ℝ)..(2 * Real.pi), (0 : ℝ) := by simp
      _ < ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonHalfKernel y η θ :=
          intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by positivity)
            continuousOn_const hcont.continuousOn (fun θ _ ↦ (poissonHalfKernel_pos hη θ).le)
            ⟨0, ⟨le_rfl, by positivity⟩, poissonHalfKernel_pos hη 0⟩
  exact mul_pos (inv_pos.mpr (by positivity)) hint

/-- Normalization at the basepoint: `radialEigenfunction hypOrigin = 1`. -/
theorem radialEigenfunction_origin : radialEigenfunction hypOrigin = 1 := by
  rw [radialEigenfunction_def, radialEigenfunctionCoord_def, coe_hypOrigin]
  change (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonHalfKernel 0 1 θ = 1
  have hker : ∀ θ, poissonHalfKernel 0 1 θ = 1 := fun θ ↦ by
    rw [poissonHalfKernel_def, poissonDenom_def]
    have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq θ]
    simp [hsc]
  simp only [hker, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (mul_pos two_pos Real.pi_pos).ne'

/-- The hyperbolic cosine of the hyperbolic distance from `hypOrigin` to `x`. -/
def hypCoshDistOrigin (x : H2) : ℝ :=
  ((x : P2).fst ^ 2 + (height x) ^ 2 + 1) / (2 * height x)

/-- Explicit formula for `hypCoshDistOrigin`. -/
theorem hypCoshDistOrigin_def (x : H2) :
    hypCoshDistOrigin x = ((x : P2).fst ^ 2 + (height x) ^ 2 + 1) / (2 * height x) := by rfl

/-- `hypCoshDistOrigin x ≥ 1` for every `x` in the upper half-plane. -/
theorem one_le_hypCoshDistOrigin (x : H2) : 1 ≤ hypCoshDistOrigin x := by
  rw [hypCoshDistOrigin_def, one_le_div (mul_pos two_pos (height_pos x))]
  nlinarith [sq_nonneg ((x : P2).fst), sq_nonneg (height x - 1)]

/-- The hyperbolic distance from `hypOrigin` to `x` in `TauCeti.UpperHalfSpace ℝ`. -/
def hypDistOrigin (x : H2) : ℝ := Real.arcosh (hypCoshDistOrigin x)

/-- Explicit formula for `hypDistOrigin`. -/
theorem hypDistOrigin_def (x : H2) : hypDistOrigin x = Real.arcosh (hypCoshDistOrigin x) := by rfl

private lemma exists_angle_of_sq_add_sq {a b R : ℝ} (hR : 0 ≤ R) (hab : a ^ 2 + b ^ 2 = R ^ 2) :
    ∃ α : ℝ, a = R * Real.cos α ∧ b = R * Real.sin α := by
  rcases hR.eq_or_lt with rfl | hRpos
  · exact ⟨0, by simp [show a = 0 by nlinarith], by simp [show b = 0 by nlinarith]⟩
  · let u := a / R; let v := b / R
    have huv : u ^ 2 + v ^ 2 = 1 := by simp only [u, v]; field_simp [hRpos.ne']; linarith
    have hu1 : -1 ≤ u := by nlinarith [sq_nonneg v]
    have hu2 : u ≤ 1 := by nlinarith [sq_nonneg v]
    refine ⟨if 0 ≤ v then Real.arccos u else -Real.arccos u, ?_, ?_⟩
    · split_ifs <;> simp [Real.cos_arccos hu1 hu2, u, mul_div_cancel₀ _ hRpos.ne']
    · split_ifs with hv
      · rw [Real.sin_arccos, show 1 - u ^ 2 = v ^ 2 by linarith, Real.sqrt_sq hv]
        simp [v, mul_div_cancel₀ _ hRpos.ne']
      · push Not at hv
        rw [Real.sin_neg, Real.sin_arccos, show 1 - u ^ 2 = v ^ 2 by linarith,
          Real.sqrt_sq_eq_abs, abs_of_neg hv, neg_neg]
        simp [v, mul_div_cancel₀ _ hRpos.ne']

/-- Radial representation of `radialEigenfunction` in terms of `hypDistOrigin x`. -/
theorem radialEigenfunction_eq_radial (x : H2) :
    radialEigenfunction x =
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (Real.cosh (hypDistOrigin x) - Real.sinh (hypDistOrigin x) * Real.cos φ) ^
          (-1 / 2 : ℝ) := by
  set y := (x : P2).fst; set η := height x; have hη : 0 < η := height_pos x
  have hc1 := one_le_hypCoshDistOrigin x
  have hcosh : Real.cosh (hypDistOrigin x) = (y ^ 2 + η ^ 2 + 1) / (2 * η) := by
    rw [hypDistOrigin_def, Real.cosh_arcosh hc1, hypCoshDistOrigin_def]
  have hsinh_nonneg : 0 ≤ Real.sinh (hypDistOrigin x) := by
    rw [Real.sinh_nonneg_iff, hypDistOrigin_def]; exact Real.arcosh_nonneg hc1
  let a := (y ^ 2 + η ^ 2 - 1) / (2 * η); let b := -y / η
  have hab : a ^ 2 + b ^ 2 = Real.sinh (hypDistOrigin x) ^ 2 := by
    have hsq : Real.sinh (hypDistOrigin x) ^ 2 = Real.cosh (hypDistOrigin x) ^ 2 - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq (hypDistOrigin x)]
    rw [hsq, hcosh]; simp only [a, b]; field_simp [hη.ne']; ring
  obtain ⟨α, hαa, hαb⟩ := exists_angle_of_sq_add_sq hsinh_nonneg hab
  let Φ : ℝ → ℝ := fun φ ↦
    (Real.cosh (hypDistOrigin x) - Real.sinh (hypDistOrigin x) * Real.cos φ) ^ (-1 / 2 : ℝ)
  have hker : ∀ θ, poissonHalfKernel y η θ = Φ (2 * θ + (-α)) := fun θ ↦ by
    have hD := poissonDenom_pos (y := y) hη θ
    rw [poissonHalfKernel_def, show (η / poissonDenom y η θ) ^ (1 / 2 : ℝ) =
        (poissonDenom y η θ / η) ^ (-1 / 2 : ℝ) by
      rw [neg_div, Real.rpow_neg (div_nonneg hD.le hη.le), ← Real.inv_rpow (div_nonneg hD.le hη.le),
        inv_div]]
    congr 1
    rw [poissonDenom_def, ← sub_eq_add_neg, Real.cos_sub, mul_add,
      mul_left_comm (Real.sinh (hypDistOrigin x)) (Real.cos (2 * θ)) (Real.cos α),
      mul_left_comm (Real.sinh (hypDistOrigin x)) (Real.sin (2 * θ)) (Real.sin α),
      ← hαa, ← hαb, hcosh, Real.cos_two_mul, Real.sin_two_mul]
    simp only [a, b]; field_simp [hη.ne']; nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [radialEigenfunction_def, radialEigenfunctionCoord_def, snd_coe]
  change (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), poissonHalfKernel y η θ =
    (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), Φ φ
  congr 1; simp_rw [hker]
  rw [intervalIntegral.integral_comp_mul_add Φ (c := 2) (by norm_num) (-α)]
  have hper : Function.Periodic Φ (2 * Real.pi) := fun φ ↦ by simp [Φ, Real.cos_add_two_pi]
  have hcontΦ : Continuous Φ := by
    have hpos : ∀ φ, 0 < Real.cosh (hypDistOrigin x) - Real.sinh (hypDistOrigin x) * Real.cos φ :=
      fun φ ↦ by linarith [mul_le_of_le_one_right hsinh_nonneg (Real.cos_le_one φ),
        Real.sinh_lt_cosh (hypDistOrigin x)]
    exact (continuous_const.sub (continuous_const.mul Real.continuous_cos)).rpow continuous_const
      fun φ ↦ Or.inl (hpos φ).ne'
  have hbd : 2 * (2 * Real.pi) + -α = (-α) + (2 : ℤ) • (2 * Real.pi) := by simp; ring
  rw [show 2 * (0 : ℝ) + -α = -α by ring, hbd,
    hper.intervalIntegral_add_zsmul_eq 2 (-α) (fun _ _ ↦ hcontΦ.intervalIntegrable _ _),
    hper.intervalIntegral_add_eq (-α) 0, zero_add]
  simp only [zsmul_eq_mul, Int.cast_ofNat, smul_eq_mul]; ring

/-- The radial `1/4`-eigenfunction is non-constant on `TauCeti.UpperHalfSpace ℝ`. -/
theorem radialEigenfunction_nonconstant :
    ∃ p q : H2, radialEigenfunction p ≠ radialEigenfunction q := by
  by_contra h; push Not at h
  have hconst : radialEigenfunction = fun _ ↦ radialEigenfunction hypOrigin :=
    funext fun p ↦ h p hypOrigin
  have hlap := laplaceBeltrami_radialEigenfunction hypOrigin
  rw [hconst, TauCeti.Manifold.laplaceBeltrami_const, ← hconst, radialEigenfunction_origin] at hlap
  norm_num at hlap

/-! ### Part 4: Drift operator `L(f) = Δ f - ⟨∇ f, J⟩` and drift-harmonic solution `u = v w` -/

/-- The drift elliptic operator `L(f) = Δ f - ⟨∇ f, J⟩` on `TauCeti.UpperHalfSpace ℝ`. -/
def driftOperator (f : H2 → ℝ) (x : H2) : ℝ :=
  laplaceBeltrami JH f x - inner ℝ (mgradient JH f x) (hypDriftField x)

/-- Explicit formula for `driftOperator`. -/
theorem driftOperator_def (f : H2 → ℝ) (x : H2) :
    driftOperator f x =
      laplaceBeltrami JH f x - inner ℝ (mgradient JH f x) (hypDriftField x) := by rfl

/-- The positive non-constant drift-harmonic solution `u = v * w` on `TauCeti.UpperHalfSpace ℝ`. -/
def driftHarmonicSolution (x : H2) : ℝ := radialEigenfunction x * horocycleExpHalf x

/-- Explicit formula for `driftHarmonicSolution`. -/
theorem driftHarmonicSolution_def (x : H2) :
    driftHarmonicSolution x = radialEigenfunction x * horocycleExpHalf x := by rfl

/-- The drift-harmonic solution `u = v * w` is `C²`. -/
theorem contMDiff_driftHarmonicSolution : ContMDiff JH 𝓘(ℝ) 2 driftHarmonicSolution :=
  contMDiff_radialEigenfunction.mul (contMDiff_horocycleExpHalf.of_le (by simp))

/-- The drift-harmonic solution `u = v * w` is strictly positive everywhere. -/
theorem driftHarmonicSolution_pos (x : H2) : 0 < driftHarmonicSolution x :=
  mul_pos (radialEigenfunction_pos x) (horocycleExpHalf_pos x)

/-- Formula for the hyperbolic Laplacian of `u = v * w`. -/
theorem laplaceBeltrami_driftHarmonicSolution (x : H2) :
    laplaceBeltrami JH driftHarmonicSolution x =
      (1 / 2 : ℝ) * radialEigenfunction x * horocycleExpHalf x +
        horocycleExpHalf x * inner ℝ (mgradient JH radialEigenfunction x) (hypDriftField x) := by
  have hmul : driftHarmonicSolution = radialEigenfunction * horocycleExpHalf := rfl
  rw [hmul, TauCeti.Manifold.laplaceBeltrami_mul JH contMDiff_radialEigenfunction
    (contMDiff_horocycleExpHalf.of_le (by simp)) x, laplaceBeltrami_horocycleExpHalf,
    mgradient_horocycleExpHalf, mgradient_horocycleSignedDist, real_inner_smul_right]
  linear_combination horocycleExpHalf x * laplaceBeltrami_radialEigenfunction x

/-- Formula for the drift derivative `⟨∇ u, J⟩` of `u = v * w`. -/
theorem inner_mgradient_driftHarmonicSolution_hypDriftField (x : H2) :
    inner ℝ (mgradient JH driftHarmonicSolution x) (hypDriftField x) =
      (1 / 2 : ℝ) * radialEigenfunction x * horocycleExpHalf x +
        horocycleExpHalf x * inner ℝ (mgradient JH radialEigenfunction x) (hypDriftField x) := by
  have hmul : driftHarmonicSolution = radialEigenfunction * horocycleExpHalf := rfl
  rw [hmul, TauCeti.Manifold.mgradient_mul
    (contMDiff_radialEigenfunction.mdifferentiable (by norm_num))
    (contMDiff_horocycleExpHalf.mdifferentiable (by simp)),
    inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_mgradient_horocycleExpHalf_hypDriftField]; ring

/-- The product `u = v * w` solves the drift elliptic equation `Δ u - ⟨∇ u, J⟩ = 0`. -/
theorem driftOperator_driftHarmonicSolution (x : H2) :
    driftOperator driftHarmonicSolution x = 0 := by
  rw [driftOperator_def, laplaceBeltrami_driftHarmonicSolution,
    inner_mgradient_driftHarmonicSolution_hypDriftField, sub_self]

/-- Value of the drift-harmonic solution at the basepoint: `u(0, 1) = 1`. -/
theorem driftHarmonicSolution_origin : driftHarmonicSolution hypOrigin = 1 := by
  rw [driftHarmonicSolution_def, radialEigenfunction_origin, horocycleExpHalf_def,
    horocycleSignedDist_def, height_hypOrigin]; simp

/-- At `(0, 2)`, the drift-harmonic solution is strictly less than `1`. -/
theorem driftHarmonicSolution_two_lt_one :
    driftHarmonicSolution (hypMk 0 2 (by norm_num)) < 1 := by
  rw [driftHarmonicSolution_def, radialEigenfunction_def, radialEigenfunctionCoord_def,
    horocycleExpHalf_eq_rpow, coe_hypMk, height_hypMk]
  have h2 : (0 : ℝ) < 2 := by norm_num
  change (2 * Real.pi)⁻¹ *
      (∫ θ in (0 : ℝ)..(2 * Real.pi), poissonHalfKernel 0 2 θ) * (2 : ℝ) ^ (-1 / 2 : ℝ) < 1
  have hrew : (2 * Real.pi)⁻¹ *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), poissonHalfKernel 0 2 θ) * (2 : ℝ) ^ (-1 / 2 : ℝ) =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (poissonDenom 0 2 θ) ^ (-1 / 2 : ℝ) := by
    rw [mul_assoc, ← intervalIntegral.integral_mul_const]; congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [poissonHalfKernel_eq_mul h2 θ, mul_right_comm, ← Real.rpow_add h2]; norm_num
  rw [hrew]
  have hDge : ∀ θ, 1 ≤ poissonDenom 0 2 θ := fun θ ↦ by
    rw [poissonDenom_def]; nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
  have hle : ∀ θ, (poissonDenom 0 2 θ) ^ (-1 / 2 : ℝ) ≤ 1 := fun θ ↦ by
    rw [neg_div, Real.rpow_neg (by linarith [hDge θ])]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (hDge θ) (by norm_num))
  have hlt_pt : (poissonDenom 0 2 (Real.pi / 2)) ^ (-1 / 2 : ℝ) < 1 := by
    have hD4 : poissonDenom 0 2 (Real.pi / 2) = 4 := by
      rw [poissonDenom_def, Real.sin_pi_div_two, Real.cos_pi_div_two]; norm_num
    rw [hD4, neg_div, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hint : (∫ θ in (0 : ℝ)..(2 * Real.pi), (poissonDenom 0 2 θ) ^ (-1 / 2 : ℝ)) <
      ∫ _θ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by positivity)
      (continuous_poissonDenom_rpow h2 (-1 / 2)).continuousOn continuousOn_const
      (fun θ _ ↦ hle θ) ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, hlt_pt⟩
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (poissonDenom 0 2 θ) ^ (-1 / 2 : ℝ)
      < (2 * Real.pi)⁻¹ * ∫ _θ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) :=
        mul_lt_mul_of_pos_left hint (inv_pos.mpr h2pi)
    _ = 1 := by
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
        exact inv_mul_cancel₀ h2pi.ne'

/-- The drift-harmonic solution `u = v * w` is non-constant on `TauCeti.UpperHalfSpace ℝ`. -/
theorem driftHarmonicSolution_nonconstant :
    ∃ p q : H2, driftHarmonicSolution p ≠ driftHarmonicSolution q :=
  ⟨hypOrigin, hypMk 0 2 (by norm_num), by
    rw [driftHarmonicSolution_origin]; exact ne_of_gt driftHarmonicSolution_two_lt_one⟩

end Papers.arxiv_2312_16302

end
