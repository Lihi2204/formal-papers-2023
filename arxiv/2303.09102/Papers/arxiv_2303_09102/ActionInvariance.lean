module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Dorodnitsyn, R. V. Kozlov, S. V.
   Meleshko, "Symmetries and first integrals for variational ODEs with delay", arXiv:2303.09102
   (v1), https://arxiv.org/abs/2303.09102v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2303_09102.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Infinitesimal Invariance of Delay Action Functionals

Infinitesimal invariance criterion for first-order single-delay action functionals along smooth
one-parameter Lie point transformation flows, prolonged first-order jet velocities, cubic Hermite
two-point 1-jet realization, equivalence of elementary-action and delay-functional invariance with
`X(L) + L D_t(ξ) = 0`, and a global smooth point-symmetry flow witness.

## Main declarations

- `lagInvarianceExpr_eq_coord`, `lagInvarianceExpr_of_nodelay`: coordinate expansion of
  `X(L) + L D_t(ξ)` and its classical delay-free reduction.
- `IsPointSymmetryFlow`, `prolongFlowJet1`, `transformedActionDensity`,
  `hasDerivAt_prolongFlowJet1`, `hasDerivAt_transformedActionDensity`: one-parameter point
  symmetry flows, prolonged 1-jet actions, and the exact Lie-derivative identity along flows.
- `elementaryAction_invariant_iff`, `delayAction_invariant_of_lagInvarianceExpr`,
  `exists_contDiff_curveJet1_pair`, `lagInvarianceExpr_eq_zero_of_delayAction_hasDerivAt_zero`,
  `delayAction_invariant_iff`: characterization of elementary-action and delay-functional
  invariance by `X(L) + L D_t(ξ) = 0`.
- `translationScalingFlow_isPointSymmetryFlow`: global smooth flow witness for `β ∂_t + γ u ∂_u`
  with nowhere-vanishing horizontal total derivative `D_t f = 1`.

## Source correspondence

`arxiv2.tex` (`arXiv:2303.09102v1`):
- , , , ,
  .

## Formalization Notes

None for the results formalized in this module.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2303_09102

/-! ### 1. Smoothness and delay-free partial derivative helpers -/

private lemma contDiff_one_deriv {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (deriv u) :=
  (hu.of_le (by norm_num : ((1 : ℕ∞) + 1 : WithTop ℕ∞) ≤ 2)).deriv'

private lemma lagPartialTm_nodelay (L₀ : PtJet1 → ℝ) (p : LagJet) :
    lagPartialTm (fun r ↦ L₀ r.1) p = 0 := by simp [lagPartialTm_def]

private lemma lagPartialUm_nodelay (L₀ : PtJet1 → ℝ) (p : LagJet) :
    lagPartialUm (fun r ↦ L₀ r.1) p = 0 := by simp [lagPartialUm_def]

private lemma lagPartialVm_nodelay (L₀ : PtJet1 → ℝ) (p : LagJet) :
    lagPartialVm (fun r ↦ L₀ r.1) p = 0 := by simp [lagPartialVm_def]

/-! ### 2. Infinitesimal invariance of delay functionals -/

/-- Six-term coordinate expansion of the infinitesimal delay-Lagrangian invariance expression
`X(L) + L D_t(ξ)`. -/
theorem lagInvarianceExpr_eq_coord (X : Manifold.PointVectorField 1) {L : LagJet → ℝ}
    {p : LagJet} (hL : DifferentiableAt ℝ L p) :
    lagInvarianceExpr X L p =
      xiCoeff X p.1.1 p.1.2.1 * lagPartialT L p +
      xiCoeff X p.2.1 p.2.2.1 * lagPartialTm L p +
      etaCoeff X p.1.1 p.1.2.1 * lagPartialU L p +
      etaCoeff X p.2.1 p.2.2.1 * lagPartialUm L p +
      zeta1 X p.1.1 p.1.2.1 p.1.2.2 * lagPartialV L p +
      zeta1 X p.2.1 p.2.2.1 p.2.2.2 * lagPartialVm L p +
      L p * totalDerivPt1 (fun s ↦ xiCoeff X s.1 s.2) p.1.1 p.1.2.1 p.1.2.2 := by
  rw [lagInvarianceExpr_def, prolongLag_eq_coord X hL]

/-- Classical delay-free reduction of `X(L) + L D_t(ξ)` when `L` depends only on `(t, u, u̇)`. -/
theorem lagInvarianceExpr_of_nodelay (X : Manifold.PointVectorField 1) {L₀ : PtJet1 → ℝ}
    {p : LagJet} (hL₀ : DifferentiableAt ℝ L₀ p.1) :
    lagInvarianceExpr X (fun r ↦ L₀ r.1) p =
      xiCoeff X p.1.1 p.1.2.1 * lagPartialT (fun r ↦ L₀ r.1) p +
      etaCoeff X p.1.1 p.1.2.1 * lagPartialU (fun r ↦ L₀ r.1) p +
      zeta1 X p.1.1 p.1.2.1 p.1.2.2 * lagPartialV (fun r ↦ L₀ r.1) p +
      L₀ p.1 * totalDerivPt1 (fun s ↦ xiCoeff X s.1 s.2) p.1.1 p.1.2.1 p.1.2.2 := by
  have hL : DifferentiableAt ℝ (fun r : LagJet ↦ L₀ r.1) p := hL₀.comp p differentiableAt_fst
  rw [lagInvarianceExpr_eq_coord X hL, lagPartialTm_nodelay, lagPartialUm_nodelay,
    lagPartialVm_nodelay]
  ring

/-- Smooth one-parameter Lie point transformation flow `(t, u) ↦ (f(t, u, a), g(t, u, a))`
generated by a planar point vector field `X` over a parameter set `J ⊆ ℝ` containing `0`. -/
def IsPointSymmetryFlow (X : Manifold.PointVectorField 1) (J : Set ℝ)
    (f g : ℝ → ℝ → ℝ → ℝ) : Prop :=
  0 ∈ J ∧
  (∀ t u : ℝ, f t u 0 = t ∧ g t u 0 = u) ∧
  ContDiff ℝ 2 (fun p : (ℝ × ℝ) × ℝ ↦ f p.1.1 p.1.2 p.2) ∧
  ContDiff ℝ 2 (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2) ∧
  ∀ a ∈ J, ∀ t u : ℝ,
    HasDerivAt (fun s ↦ f t u s) (xiCoeff X (f t u a) (g t u a)) a ∧
    HasDerivAt (fun s ↦ g t u s) (etaCoeff X (f t u a) (g t u a)) a

lemma isPointSymmetryFlow_def (X : Manifold.PointVectorField 1) (J : Set ℝ)
    (f g : ℝ → ℝ → ℝ → ℝ) :
    IsPointSymmetryFlow X J f g =
      (0 ∈ J ∧
      (∀ t u : ℝ, f t u 0 = t ∧ g t u 0 = u) ∧
      ContDiff ℝ 2 (fun p : (ℝ × ℝ) × ℝ ↦ f p.1.1 p.1.2 p.2) ∧
      ContDiff ℝ 2 (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2) ∧
      ∀ a ∈ J, ∀ t u : ℝ,
        HasDerivAt (fun s ↦ f t u s) (xiCoeff X (f t u a) (g t u a)) a ∧
        HasDerivAt (fun s ↦ g t u s) (etaCoeff X (f t u a) (g t u a)) a) := by rfl

/-- Prolonged first-order single-point jet transformation `(f, g, D_t g / D_t f)` at parameter
`a`. -/
noncomputable def prolongFlowJet1 (f g : ℝ → ℝ → ℝ → ℝ) (a : ℝ) (q : PtJet1) : PtJet1 :=
  (f q.1 q.2.1 a, g q.1 q.2.1 a,
    totalDerivPt1 (fun p ↦ g p.1 p.2 a) q.1 q.2.1 q.2.2 /
      totalDerivPt1 (fun p ↦ f p.1 p.2 a) q.1 q.2.1 q.2.2)

lemma prolongFlowJet1_def (f g : ℝ → ℝ → ℝ → ℝ) (a : ℝ) (q : PtJet1) :
    prolongFlowJet1 f g a q =
      (f q.1 q.2.1 a, g q.1 q.2.1 a,
        totalDerivPt1 (fun p ↦ g p.1 p.2 a) q.1 q.2.1 q.2.2 /
          totalDerivPt1 (fun p ↦ f p.1 p.2 a) q.1 q.2.1 q.2.2) := by rfl

/-- Transformed elementary action density `L(q*, (q⁻)*) D_t f(q, a)` pulled back to the original
jet coordinates `(q, q⁻)`. -/
noncomputable def transformedActionDensity (L : LagJet → ℝ) (f g : ℝ → ℝ → ℝ → ℝ) (a : ℝ)
    (p : LagJet) : ℝ :=
  L (prolongFlowJet1 f g a p.1, prolongFlowJet1 f g a p.2) *
    totalDerivPt1 (fun r ↦ f r.1 r.2 a) p.1.1 p.1.2.1 p.1.2.2

lemma transformedActionDensity_def (L : LagJet → ℝ) (f g : ℝ → ℝ → ℝ → ℝ) (a : ℝ)
    (p : LagJet) :
    transformedActionDensity L f g a p =
      L (prolongFlowJet1 f g a p.1, prolongFlowJet1 f g a p.2) *
        totalDerivPt1 (fun r ↦ f r.1 r.2 a) p.1.1 p.1.2.1 p.1.2.2 := by rfl

/-- At parameter `a = 0`, `D_t f(t, u, 0) = 1` for any point symmetry flow. -/
theorem totalDerivPt1_flow_zero {X : Manifold.PointVectorField 1} {J : Set ℝ}
    {f g : ℝ → ℝ → ℝ → ℝ} (hflow : IsPointSymmetryFlow X J f g) (t u v : ℝ) :
    totalDerivPt1 (fun r ↦ f r.1 r.2 0) t u v = 1 := by
  have hf0 : (fun r : ℝ × ℝ ↦ f r.1 r.2 0) = ContinuousLinearMap.fst ℝ ℝ ℝ :=
    funext fun r ↦ (hflow.2.1 r.1 r.2).1
  rw [totalDerivPt1_def, hf0, (ContinuousLinearMap.fst ℝ ℝ ℝ).fderiv]
  rfl

/-- At parameter `a = 0`, `D_t g(t, u, 0) = v` for any point symmetry flow. -/
theorem totalDerivPt1_flow_g_zero {X : Manifold.PointVectorField 1} {J : Set ℝ}
    {f g : ℝ → ℝ → ℝ → ℝ} (hflow : IsPointSymmetryFlow X J f g) (t u v : ℝ) :
    totalDerivPt1 (fun r ↦ g r.1 r.2 0) t u v = v := by
  have hg0 : (fun r : ℝ × ℝ ↦ g r.1 r.2 0) = ContinuousLinearMap.snd ℝ ℝ ℝ :=
    funext fun r ↦ (hflow.2.1 r.1 r.2).2
  rw [totalDerivPt1_def, hg0, (ContinuousLinearMap.snd ℝ ℝ ℝ).fderiv]
  rfl

/-- At parameter `a = 0`, the prolonged flow jet map is the identity. -/
theorem prolongFlowJet1_zero {X : Manifold.PointVectorField 1} {J : Set ℝ}
    {f g : ℝ → ℝ → ℝ → ℝ} (hflow : IsPointSymmetryFlow X J f g) (q : PtJet1) :
    prolongFlowJet1 f g 0 q = q := by
  rcases q with ⟨t, u, v⟩
  rw [prolongFlowJet1_def, (hflow.2.1 t u).1, (hflow.2.1 t u).2,
    totalDerivPt1_flow_zero hflow, totalDerivPt1_flow_g_zero hflow, div_one]

/-- At parameter `a = 0`, the transformed elementary action density reduces to `L p`. -/
theorem transformedActionDensity_zero {X : Manifold.PointVectorField 1} {J : Set ℝ}
    {f g : ℝ → ℝ → ℝ → ℝ} (hflow : IsPointSymmetryFlow X J f g) (L : LagJet → ℝ)
    (p : LagJet) :
    transformedActionDensity L f g 0 p = L p := by
  rw [transformedActionDensity_def, prolongFlowJet1_zero hflow, prolongFlowJet1_zero hflow,
    totalDerivPt1_flow_zero hflow, mul_one]

private lemma totalDerivPt1_eq_fderiv_uncurry {F : ℝ → ℝ → ℝ → ℝ}
    (hF : Differentiable ℝ (fun z : (ℝ × ℝ) × ℝ ↦ F z.1.1 z.1.2 z.2)) (t u v s : ℝ) :
    totalDerivPt1 (fun r ↦ F r.1 r.2 s) t u v =
      fderiv ℝ (fun z : (ℝ × ℝ) × ℝ ↦ F z.1.1 z.1.2 z.2) ((t, u), s) ((1, v), 0) := by
  let H : (ℝ × ℝ) × ℝ → ℝ := fun z ↦ F z.1.1 z.1.2 z.2
  have hin : HasFDerivAt (fun r : ℝ × ℝ ↦ (r, s))
      (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ) (t, u) :=
    (hasFDerivAt_id (t, u)).prodMk (hasFDerivAt_const s (t, u))
  rw [totalDerivPt1_def, show (fun r : ℝ × ℝ ↦ F r.1 r.2 s) = H ∘ fun r ↦ (r, s) from rfl,
    ((hF ((t, u), s)).hasFDerivAt.comp (t, u) hin).fderiv]
  rfl

private lemma hasDerivAt_totalDerivPt1_flow {F f g : ℝ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {a t u v : ℝ}
    (hF : ContDiff ℝ 2 (fun z : (ℝ × ℝ) × ℝ ↦ F z.1.1 z.1.2 z.2))
    (hf : ContDiff ℝ 2 (fun z : (ℝ × ℝ) × ℝ ↦ f z.1.1 z.1.2 z.2))
    (hg : ContDiff ℝ 2 (fun z : (ℝ × ℝ) × ℝ ↦ g z.1.1 z.1.2 z.2))
    (hφ : DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ φ r.1 r.2) (f t u a, g t u a))
    (hF_eq : ∀ t' u' : ℝ, HasDerivAt (fun s ↦ F t' u' s) (φ (f t' u' a) (g t' u' a)) a)
    (hDf : totalDerivPt1 (fun r ↦ f r.1 r.2 a) t u v ≠ 0) :
    HasDerivAt (fun s ↦ totalDerivPt1 (fun r ↦ F r.1 r.2 s) t u v)
      (totalDerivPt1 (fun r ↦ f r.1 r.2 a) t u v *
        totalDerivPt1 (fun r ↦ φ r.1 r.2) (f t u a) (g t u a)
          (totalDerivPt1 (fun r ↦ g r.1 r.2 a) t u v /
            totalDerivPt1 (fun r ↦ f r.1 r.2 a) t u v)) a := by
  let H : (ℝ × ℝ) × ℝ → ℝ := fun z ↦ F z.1.1 z.1.2 z.2
  have hH_diff : Differentiable ℝ H := hF.differentiable (by norm_num)
  have hDF_diff : Differentiable ℝ (fderiv ℝ H) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hfun_eq : (fun s ↦ totalDerivPt1 (fun r ↦ F r.1 r.2 s) t u v) =
      fun s ↦ fderiv ℝ H ((t, u), s) ((1, v), 0) :=
    funext fun s ↦ totalDerivPt1_eq_fderiv_uncurry hH_diff t u v s
  have hd1 : HasDerivAt (fun s ↦ fderiv ℝ H ((t, u), s) ((1, v), 0))
      (fderiv ℝ (fderiv ℝ H) ((t, u), a) ((0, 0), 1) ((1, v), 0)) a := by
    have h1 := (hDF_diff ((t, u), a)).hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_const a (t, u)).prodMk (hasDerivAt_id a))
    exact (ContinuousLinearMap.apply ℝ ℝ (((1, v), 0) : (ℝ × ℝ) × ℝ)).hasFDerivAt.comp_hasDerivAt
      a h1
  have hsymm : fderiv ℝ (fderiv ℝ H) ((t, u), a) ((0, 0), 1) ((1, v), 0) =
      fderiv ℝ (fderiv ℝ H) ((t, u), a) ((1, v), 0) ((0, 0), 1) :=
    (hF.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  have hslice_eq : (fun r : ℝ × ℝ ↦ fderiv ℝ H (r, a) ((0, 0), 1)) =
      fun r : ℝ × ℝ ↦ φ (f r.1 r.2 a) (g r.1 r.2 a) := by
    funext r
    have hs := (hH_diff (r, a)).hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_const a r).prodMk (hasDerivAt_id a))
    exact hs.unique (hF_eq r.1 r.2)
  have hd_lhs : HasFDerivAt (fun r : ℝ × ℝ ↦ fderiv ℝ H (r, a) ((0, 0), 1))
      ((ContinuousLinearMap.apply ℝ ℝ (((0, 0), 1) : (ℝ × ℝ) × ℝ)).comp
        ((fderiv ℝ (fderiv ℝ H) ((t, u), a)).comp
          (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ))) (t, u) := by
    have hin : HasFDerivAt (fun r : ℝ × ℝ ↦ (r, a))
        (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ) (t, u) :=
      (hasFDerivAt_id (t, u)).prodMk (hasFDerivAt_const a (t, u))
    exact (ContinuousLinearMap.apply ℝ ℝ (((0, 0), 1) : (ℝ × ℝ) × ℝ)).hasFDerivAt.comp
      (t, u) ((hDF_diff ((t, u), a)).hasFDerivAt.comp (t, u) hin)
  have hf_diff : DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ f r.1 r.2 a) (t, u) := by
    rw [show (fun r : ℝ × ℝ ↦ f r.1 r.2 a) =
        (fun z : (ℝ × ℝ) × ℝ ↦ f z.1.1 z.1.2 z.2) ∘ fun r ↦ (r, a) from rfl]
    exact (hf.differentiable (by norm_num) ((t, u), a)).comp (t, u)
      (differentiableAt_id.prodMk (differentiableAt_const a))
  have hg_diff : DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ g r.1 r.2 a) (t, u) := by
    rw [show (fun r : ℝ × ℝ ↦ g r.1 r.2 a) =
        (fun z : (ℝ × ℝ) × ℝ ↦ g z.1.1 z.1.2 z.2) ∘ fun r ↦ (r, a) from rfl]
    exact (hg.differentiable (by norm_num) ((t, u), a)).comp (t, u)
      (differentiableAt_id.prodMk (differentiableAt_const a))
  have hd_rhs : HasFDerivAt (fun r : ℝ × ℝ ↦ φ (f r.1 r.2 a) (g r.1 r.2 a))
      ((fderiv ℝ (fun q : ℝ × ℝ ↦ φ q.1 q.2) (f t u a, g t u a)).comp
        ((fderiv ℝ (fun r : ℝ × ℝ ↦ f r.1 r.2 a) (t, u)).prod
          (fderiv ℝ (fun r : ℝ × ℝ ↦ g r.1 r.2 a) (t, u)))) (t, u) := by
    rw [show (fun r : ℝ × ℝ ↦ φ (f r.1 r.2 a) (g r.1 r.2 a)) =
        (fun q : ℝ × ℝ ↦ φ q.1 q.2) ∘ fun r ↦ (f r.1 r.2 a, g r.1 r.2 a) from rfl]
    exact hφ.hasFDerivAt.comp (t, u) (hf_diff.hasFDerivAt.prodMk hg_diff.hasFDerivAt)
  have happ := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (1, v))
    ((hd_lhs.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun hslice_eq.symm))).unique
      hd_rhs)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.prod_apply] at happ
  rw [hfun_eq]
  refine hd1.congr_deriv ?_
  rw [hsymm, happ, ← totalDerivPt1_def, ← totalDerivPt1_def]
  have hvec : (totalDerivPt1 (fun r ↦ f r.1 r.2 a) t u v,
      totalDerivPt1 (fun r ↦ g r.1 r.2 a) t u v) =
      totalDerivPt1 (fun r ↦ f r.1 r.2 a) t u v •
        ((1 : ℝ), totalDerivPt1 (fun r ↦ g r.1 r.2 a) t u v /
          totalDerivPt1 (fun r ↦ f r.1 r.2 a) t u v) := by
    ext
    · simp
    · simp [mul_div_cancel₀ _ hDf]
  rw [hvec, map_smul, smul_eq_mul]
  simp [totalDerivPt1_def]

/-- Exact derivative of the prolonged 1-jet flow `s ↦ prolongFlowJet1 f g s q` along a point
symmetry flow `hflow`: its velocity vector is `(ξ, η, ζ₁)` at the prolonged jet. -/
theorem hasDerivAt_prolongFlowJet1 {X : Manifold.PointVectorField 1} {J : Set ℝ}
    {f g : ℝ → ℝ → ℝ → ℝ} (hflow : IsPointSymmetryFlow X J f g) {a : ℝ} (ha : a ∈ J)
    {q : PtJet1}
    (hξ : DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ xiCoeff X r.1 r.2)
      (f q.1 q.2.1 a, g q.1 q.2.1 a))
    (hη : DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ etaCoeff X r.1 r.2)
      (f q.1 q.2.1 a, g q.1 q.2.1 a))
    (hDf : totalDerivPt1 (fun r ↦ f r.1 r.2 a) q.1 q.2.1 q.2.2 ≠ 0) :
    HasDerivAt (fun s ↦ prolongFlowJet1 f g s q) (chi1 X (prolongFlowJet1 f g a q)) a := by
  rcases q with ⟨t, u, v⟩
  have hbase := hflow.2.2.2.2 a ha t u
  have hd_f := hasDerivAt_totalDerivPt1_flow hflow.2.2.1 hflow.2.2.1 hflow.2.2.2.1 hξ
    (fun t' u' ↦ (hflow.2.2.2.2 a ha t' u').1) hDf
  have hd_g := hasDerivAt_totalDerivPt1_flow hflow.2.2.2.1 hflow.2.2.1 hflow.2.2.2.1 hη
    (fun t' u' ↦ (hflow.2.2.2.2 a ha t' u').2) hDf
  have hd_v : HasDerivAt
      (fun s ↦ totalDerivPt1 (fun p ↦ g p.1 p.2 s) t u v /
        totalDerivPt1 (fun p ↦ f p.1 p.2 s) t u v)
      (zeta1 X (f t u a) (g t u a)
        (totalDerivPt1 (fun p ↦ g p.1 p.2 a) t u v /
          totalDerivPt1 (fun p ↦ f p.1 p.2 a) t u v)) a := by
    refine (hd_g.div hd_f hDf).congr_deriv ?_
    rw [zeta1_eq_totalDerivPt1]
    field_simp [hDf]
  rw [show (fun s ↦ prolongFlowJet1 f g s (t, u, v)) = fun s ↦
      (f t u s, g t u s, totalDerivPt1 (fun p ↦ g p.1 p.2 s) t u v /
        totalDerivPt1 (fun p ↦ f p.1 p.2 s) t u v) from
      funext fun s ↦ prolongFlowJet1_def _ _ _ _,
    chi1_def, prolongFlowJet1_def]
  exact hbase.1.prodMk (hbase.2.prodMk hd_v)

/-- Exact Lie-derivative identity for the transformed elementary action density along a smooth
one-parameter point symmetry flow. -/
theorem hasDerivAt_transformedActionDensity {X : Manifold.PointVectorField 1} {J : Set ℝ}
    {f g : ℝ → ℝ → ℝ → ℝ} (hflow : IsPointSymmetryFlow X J f g) {a : ℝ} (ha : a ∈ J)
    {L : LagJet → ℝ} {p : LagJet}
    (hL : DifferentiableAt ℝ L (prolongFlowJet1 f g a p.1, prolongFlowJet1 f g a p.2))
    (hξ1 : DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ xiCoeff X r.1 r.2)
      (f p.1.1 p.1.2.1 a, g p.1.1 p.1.2.1 a))
    (hη1 : DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ etaCoeff X r.1 r.2)
      (f p.1.1 p.1.2.1 a, g p.1.1 p.1.2.1 a))
    (hξ2 : DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ xiCoeff X r.1 r.2)
      (f p.2.1 p.2.2.1 a, g p.2.1 p.2.2.1 a))
    (hη2 : DifferentiableAt ℝ (fun r : ℝ × ℝ ↦ etaCoeff X r.1 r.2)
      (f p.2.1 p.2.2.1 a, g p.2.1 p.2.2.1 a))
    (hDf1 : totalDerivPt1 (fun r ↦ f r.1 r.2 a) p.1.1 p.1.2.1 p.1.2.2 ≠ 0)
    (hDf2 : totalDerivPt1 (fun r ↦ f r.1 r.2 a) p.2.1 p.2.2.1 p.2.2.2 ≠ 0) :
    HasDerivAt (fun s ↦ transformedActionDensity L f g s p)
      (lagInvarianceExpr X L (prolongFlowJet1 f g a p.1, prolongFlowJet1 f g a p.2) *
        totalDerivPt1 (fun r ↦ f r.1 r.2 a) p.1.1 p.1.2.1 p.1.2.2) a := by
  have hLcomp : HasDerivAt (fun s ↦ L (prolongFlowJet1 f g s p.1, prolongFlowJet1 f g s p.2))
      (prolongLag X L (prolongFlowJet1 f g a p.1, prolongFlowJet1 f g a p.2)) a := by
    rw [prolongLag_def]
    exact hL.hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_prolongFlowJet1 hflow ha hξ1 hη1 hDf1).prodMk
        (hasDerivAt_prolongFlowJet1 hflow ha hξ2 hη2 hDf2))
  have hd_f := hasDerivAt_totalDerivPt1_flow hflow.2.2.1 hflow.2.2.1 hflow.2.2.2.1 hξ1
    (fun t' u' ↦ (hflow.2.2.2.2 a ha t' u').1) hDf1
  rw [show (fun s ↦ transformedActionDensity L f g s p) = fun s ↦
      L (prolongFlowJet1 f g s p.1, prolongFlowJet1 f g s p.2) *
        totalDerivPt1 (fun r ↦ f r.1 r.2 s) p.1.1 p.1.2.1 p.1.2.2 from
    funext fun s ↦ transformedActionDensity_def _ _ _ _ _]
  refine (hLcomp.mul hd_f).congr_deriv ?_
  rw [lagInvarianceExpr_def, prolongFlowJet1_def]
  ring

/-- Invariance of the elementary action `L(q*, (q⁻)*) D_t f = L(q, q⁻)` on an open connected
parameter neighborhood `J₀ ⊆ J` of `0` holds if and only if `X(L) + L D_t(ξ) = 0` everywhere on
`LagJet`. -/
theorem elementaryAction_invariant_iff {X : Manifold.PointVectorField 1} {J J₀ : Set ℝ}
    {f g : ℝ → ℝ → ℝ → ℝ} {L : LagJet → ℝ}
    (hflow : IsPointSymmetryFlow X J f g) (hJ₀_open : IsOpen J₀) (hJ₀_conn : IsPreconnected J₀)
    (hJ₀_sub : J₀ ⊆ J) (h0 : 0 ∈ J₀) (hL : Differentiable ℝ L)
    (hξ : Differentiable ℝ (fun r : ℝ × ℝ ↦ xiCoeff X r.1 r.2))
    (hη : Differentiable ℝ (fun r : ℝ × ℝ ↦ etaCoeff X r.1 r.2))
    (hDf : ∀ a ∈ J₀, ∀ q : PtJet1,
      totalDerivPt1 (fun r ↦ f r.1 r.2 a) q.1 q.2.1 q.2.2 ≠ 0) :
    (∀ a ∈ J₀, ∀ p : LagJet, transformedActionDensity L f g a p = L p) ↔
      ∀ p : LagJet, lagInvarianceExpr X L p = 0 := by
  constructor
  · intro hinv p
    have hd := hasDerivAt_transformedActionDensity hflow hflow.1 (p := p) (hL _) (hξ _) (hη _)
      (hξ _) (hη _) (hDf 0 h0 p.1) (hDf 0 h0 p.2)
    rw [prolongFlowJet1_zero hflow, prolongFlowJet1_zero hflow,
      totalDerivPt1_flow_zero hflow, mul_one] at hd
    have hconst : (fun s ↦ transformedActionDensity L f g s p) =ᶠ[𝓝 0] fun _ ↦ L p := by
      filter_upwards [hJ₀_open.mem_nhds h0] with a ha; exact hinv a ha p
    exact hd.unique ((hasDerivAt_const (0 : ℝ) (L p)).congr_of_eventuallyEq hconst)
  · intro hzero a ha p
    have hd : ∀ s ∈ J₀, HasDerivAt (fun r ↦ transformedActionDensity L f g r p) 0 s := by
      intro s hs
      have hds := hasDerivAt_transformedActionDensity hflow (hJ₀_sub hs) (p := p) (hL _)
        (hξ _) (hη _) (hξ _) (hη _) (hDf s hs p.1) (hDf s hs p.2)
      rwa [hzero _, zero_mul] at hds
    rw [hJ₀_open.is_const_of_deriv_eq_zero hJ₀_conn
      (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hd s hs).deriv) ha h0, transformedActionDensity_zero hflow]

/-- Sufficiency of `X(L) + L D_t(ξ) = 0` for invariance of the delay action functional over any
subinterval `[t₁, t₂]` and any trajectory `u`. -/
theorem delayAction_invariant_of_lagInvarianceExpr {X : Manifold.PointVectorField 1}
    {J J₀ : Set ℝ} {f g : ℝ → ℝ → ℝ → ℝ} {L : LagJet → ℝ}
    (hflow : IsPointSymmetryFlow X J f g) (hJ₀_open : IsOpen J₀) (hJ₀_conn : IsPreconnected J₀)
    (hJ₀_sub : J₀ ⊆ J) (h0 : 0 ∈ J₀) (hL : Differentiable ℝ L)
    (hξ : Differentiable ℝ (fun r : ℝ × ℝ ↦ xiCoeff X r.1 r.2))
    (hη : Differentiable ℝ (fun r : ℝ × ℝ ↦ etaCoeff X r.1 r.2))
    (hDf : ∀ a ∈ J₀, ∀ q : PtJet1,
      totalDerivPt1 (fun r ↦ f r.1 r.2 a) q.1 q.2.1 q.2.2 ≠ 0)
    (hzero : ∀ p : LagJet, lagInvarianceExpr X L p = 0)
    {a : ℝ} (ha : a ∈ J₀) (τ : ℝ) (u : ℝ → ℝ) (t₁ t₂ : ℝ) :
    ∫ t in t₁..t₂, transformedActionDensity L f g a (curveLagJet u τ t) =
      delayActionFunctional L τ u t₁ t₂ := by
  have helem := (elementaryAction_invariant_iff hflow hJ₀_open hJ₀_conn hJ₀_sub h0 hL hξ hη
    hDf).mpr hzero
  rw [delayActionFunctional_def]
  exact intervalIntegral.integral_congr fun t _ ↦ helem a ha (curveLagJet u τ t)

/-- Cubic Hermite interpolation: given distinct times `t₁ ≠ t₂` and arbitrary prescribed values
and velocities `(u₁, v₁)` and `(u₂, v₂)`, there exists a `C^∞` curve realizing both 1-jets. -/
theorem exists_contDiff_curveJet1_pair {t₁ t₂ : ℝ} (hne : t₁ ≠ t₂) (u₁ v₁ u₂ v₂ : ℝ) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ curveJet1 u t₁ = (t₁, u₁, v₁) ∧
      curveJet1 u t₂ = (t₂, u₂, v₂) := by
  let h : ℝ := t₂ - t₁
  have hh : h ≠ 0 := sub_ne_zero.mpr hne.symm
  let s : ℝ → ℝ := fun t ↦ (t - t₁) / h
  let h00 : ℝ → ℝ := fun r ↦ 2 * r ^ 3 - 3 * r ^ 2 + 1
  let h10 : ℝ → ℝ := fun r ↦ r ^ 3 - 2 * r ^ 2 + r
  let h01 : ℝ → ℝ := fun r ↦ -2 * r ^ 3 + 3 * r ^ 2
  let h11 : ℝ → ℝ := fun r ↦ r ^ 3 - r ^ 2
  let u : ℝ → ℝ := fun t ↦
    u₁ * h00 (s t) + (h * v₁) * h10 (s t) + u₂ * h01 (s t) + (h * v₂) * h11 (s t)
  have hs_cd : ContDiff ℝ ∞ s := (contDiff_id.sub contDiff_const).div_const h
  have hu_cd : ContDiff ℝ ∞ u := by
    have c00 : ContDiff ℝ ∞ h00 :=
      ((contDiff_const.mul (contDiff_id.pow 3)).sub
        (contDiff_const.mul (contDiff_id.pow 2))).add contDiff_const
    have c10 : ContDiff ℝ ∞ h10 :=
      ((contDiff_id.pow 3).sub (contDiff_const.mul (contDiff_id.pow 2))).add contDiff_id
    have c01 : ContDiff ℝ ∞ h01 :=
      (contDiff_const.mul (contDiff_id.pow 3)).add (contDiff_const.mul (contDiff_id.pow 2))
    have c11 : ContDiff ℝ ∞ h11 := (contDiff_id.pow 3).sub (contDiff_id.pow 2)
    exact (((contDiff_const.mul (c00.comp hs_cd)).add
      (contDiff_const.mul (c10.comp hs_cd))).add
      (contDiff_const.mul (c01.comp hs_cd))).add (contDiff_const.mul (c11.comp hs_cd))
  have hs_d : ∀ t, HasDerivAt s (1 / h) t := fun t ↦ by
    simpa [s] using ((hasDerivAt_id t).sub_const t₁).div_const h
  have hu_d : ∀ t, HasDerivAt u
      ((u₁ * (6 * s t ^ 2 - 6 * s t) + (h * v₁) * (3 * s t ^ 2 - 4 * s t + 1) +
        u₂ * (-6 * s t ^ 2 + 6 * s t) + (h * v₂) * (3 * s t ^ 2 - 2 * s t)) * (1 / h)) t := by
    intro t
    have d00 : HasDerivAt h00 (6 * s t ^ 2 - 6 * s t) (s t) :=
      ((((hasDerivAt_pow 3 (s t)).const_mul 2).fun_sub
        ((hasDerivAt_pow 2 (s t)).const_mul 3)).add_const 1).congr_deriv (by ring)
    have d10 : HasDerivAt h10 (3 * s t ^ 2 - 4 * s t + 1) (s t) :=
      (((hasDerivAt_pow 3 (s t)).fun_sub ((hasDerivAt_pow 2 (s t)).const_mul 2)).fun_add
        (hasDerivAt_id (s t))).congr_deriv (by ring)
    have d01 : HasDerivAt h01 (-6 * s t ^ 2 + 6 * s t) (s t) :=
      (((hasDerivAt_pow 3 (s t)).const_mul (-2)).fun_add
        ((hasDerivAt_pow 2 (s t)).const_mul 3)).congr_deriv (by ring)
    have d11 : HasDerivAt h11 (3 * s t ^ 2 - 2 * s t) (s t) :=
      ((hasDerivAt_pow 3 (s t)).fun_sub (hasDerivAt_pow 2 (s t))).congr_deriv (by ring)
    have hsum := (((d00.comp t (hs_d t)).const_mul u₁).fun_add
      ((d10.comp t (hs_d t)).const_mul (h * v₁))).fun_add
      (((d01.comp t (hs_d t)).const_mul u₂).fun_add ((d11.comp t (hs_d t)).const_mul (h * v₂)))
    have hu_eq : u = fun r ↦
        (u₁ * (h00 ∘ s) r + (h * v₁) * (h10 ∘ s) r) +
          (u₂ * (h01 ∘ s) r + (h * v₂) * (h11 ∘ s) r) := by
      funext r; simp only [u, Function.comp_apply]; ring
    rw [hu_eq]
    exact hsum.congr_deriv (by ring)
  have hs1 : s t₁ = 0 := by simp [s]
  have hs2 : s t₂ = 1 := by simp [s, h, div_self hh]
  refine ⟨u, hu_cd, ?_, ?_⟩
  · rw [curveJet1_def, (hu_d t₁).deriv]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp [u, h00, h10, h01, h11, hs1]
    · rw [hs1]; field_simp [hh]; ring
  · rw [curveJet1_def, (hu_d t₂).deriv]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp [u, h00, h10, h01, h11, hs2]; ring
    · rw [hs2]; field_simp [hh]; ring

private lemma contDiff_totalDerivPt1_flow_curve {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 2 (fun z : (ℝ × ℝ) × ℝ ↦ F z.1.1 z.1.2 z.2))
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (c : ℝ) :
    ContDiff ℝ 1 (fun z : ℝ × ℝ ↦
      totalDerivPt1 (fun r ↦ F r.1 r.2 z.1) (z.2 - c) (u (z.2 - c)) (deriv u (z.2 - c))) := by
  let H : (ℝ × ℝ) × ℝ → ℝ := fun w ↦ F w.1.1 w.1.2 w.2
  rw [show (fun z : ℝ × ℝ ↦
      totalDerivPt1 (fun r ↦ F r.1 r.2 z.1) (z.2 - c) (u (z.2 - c)) (deriv u (z.2 - c))) =
      fun z : ℝ × ℝ ↦ fderiv ℝ H (((z.2 - c, u (z.2 - c)), z.1)) ((1, deriv u (z.2 - c)), 0) from
    funext fun z ↦ totalDerivPt1_eq_fderiv_uncurry (hF.differentiable (by norm_num)) _ _ _ _]
  have hsh : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ z.2 - c) := contDiff_snd.sub contDiff_const
  exact ((hF.fderiv_right (m := 1) (by norm_num)).comp
    ((hsh.prodMk ((hu.of_le one_le_two).comp hsh)).prodMk contDiff_fst)).clm_apply
      ((contDiff_const.prodMk ((contDiff_one_deriv hu).comp hsh)).prodMk contDiff_const)

/-- Derivative at `a = 0` of the transformed delay action functional along any `C²` curve `u`. -/
theorem hasDerivAt_transformedDelayAction_zero {X : Manifold.PointVectorField 1} {J : Set ℝ}
    {f g : ℝ → ℝ → ℝ → ℝ} {L : LagJet → ℝ}
    (hflow : IsPointSymmetryFlow X J f g) (hL : ContDiff ℝ 1 L)
    (hξ : Differentiable ℝ (fun r : ℝ × ℝ ↦ xiCoeff X r.1 r.2))
    (hη : Differentiable ℝ (fun r : ℝ × ℝ ↦ etaCoeff X r.1 r.2))
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (τ t₁ t₂ : ℝ) :
    HasDerivAt (fun a ↦ ∫ t in t₁..t₂, transformedActionDensity L f g a (curveLagJet u τ t))
      (∫ t in t₁..t₂, lagInvarianceExpr X L (curveLagJet u τ t)) 0 := by
  let Df0 : ℝ × ℝ → ℝ := fun z ↦
    totalDerivPt1 (fun r ↦ f r.1 r.2 z.1) z.2 (u z.2) (deriv u z.2)
  let Dfm : ℝ × ℝ → ℝ := fun z ↦
    totalDerivPt1 (fun r ↦ f r.1 r.2 z.1) (z.2 - τ) (u (z.2 - τ)) (deriv u (z.2 - τ))
  let G : ℝ × ℝ → ℝ := fun z ↦ transformedActionDensity L f g z.1 (curveLagJet u τ z.2)
  have hDf0_cd : ContDiff ℝ 1 Df0 := by
    simpa [Df0] using contDiff_totalDerivPt1_flow_curve hflow.2.2.1 hu 0
  have hDfm_cd : ContDiff ℝ 1 Dfm := contDiff_totalDerivPt1_flow_curve hflow.2.2.1 hu τ
  let U : Set (ℝ × ℝ) := {z | Df0 z ≠ 0 ∧ Dfm z ≠ 0}
  have hU_open : IsOpen U :=
    (isOpen_ne_fun hDf0_cd.continuous continuous_const).inter
      (isOpen_ne_fun hDfm_cd.continuous continuous_const)
  have hsub : ({0} : Set ℝ) ×ˢ Set.uIcc t₁ t₂ ⊆ U := by
    rintro ⟨a, t⟩ ⟨ha, _⟩; obtain rfl : a = 0 := ha
    exact ⟨by simp [Df0, totalDerivPt1_flow_zero hflow],
      by simp [Dfm, totalDerivPt1_flow_zero hflow]⟩
  have hG_cd : ContDiffOn ℝ 1 G U := by
    have hq : ∀ c : ℝ, (∀ z ∈ U, totalDerivPt1 (fun r ↦ f r.1 r.2 z.1)
        (z.2 - c) (u (z.2 - c)) (deriv u (z.2 - c)) ≠ 0) →
        ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ prolongFlowJet1 f g z.1 (curveJet1 u (z.2 - c))) U := by
      intro c hne
      have hsh : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ ((z.2 - c, u (z.2 - c)), z.1)) :=
        ((contDiff_snd.sub contDiff_const).prodMk
          ((hu.of_le one_le_two).comp (contDiff_snd.sub contDiff_const))).prodMk contDiff_fst
      have heq_q : (fun z : ℝ × ℝ ↦ prolongFlowJet1 f g z.1 (curveJet1 u (z.2 - c))) =
          fun z : ℝ × ℝ ↦ (f (z.2 - c) (u (z.2 - c)) z.1, g (z.2 - c) (u (z.2 - c)) z.1,
            totalDerivPt1 (fun r ↦ g r.1 r.2 z.1) (z.2 - c) (u (z.2 - c)) (deriv u (z.2 - c)) /
              totalDerivPt1 (fun r ↦ f r.1 r.2 z.1) (z.2 - c) (u (z.2 - c))
                (deriv u (z.2 - c))) :=
        funext fun z ↦ by simp [prolongFlowJet1_def, curveJet1_def]
      rw [heq_q]
      exact ((hflow.2.2.1.of_le one_le_two).comp hsh).contDiffOn.prodMk
        (((hflow.2.2.2.1.of_le one_le_two).comp hsh).contDiffOn.prodMk
          ((contDiff_totalDerivPt1_flow_curve hflow.2.2.2.1 hu c).contDiffOn.div
            (contDiff_totalDerivPt1_flow_curve hflow.2.2.1 hu c).contDiffOn hne))
    have hq1 : ContDiffOn ℝ 1
        (fun z : ℝ × ℝ ↦ prolongFlowJet1 f g z.1 (curveJet1 u z.2)) U := by
      simpa using hq 0 (fun z hz ↦ by simpa [Df0] using hz.1)
    have hq2 := hq τ (fun z hz ↦ hz.2)
    have hG_eq : G = fun z : ℝ × ℝ ↦
        L (prolongFlowJet1 f g z.1 (curveJet1 u z.2),
          prolongFlowJet1 f g z.1 (curveJet1 u (z.2 - τ))) * Df0 z :=
      funext fun z ↦ by
        simp [G, transformedActionDensity_def, curveLagJet_def, curveJet1_def, Df0]
    rw [hG_eq]
    exact (hL.comp_contDiffOn (hq1.prodMk hq2)).mul hDf0_cd.contDiffOn
  obtain ⟨-, hderiv⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hU_open hG_cd hsub
  refine hderiv.congr_deriv (intervalIntegral.integral_congr fun t ht ↦ ?_)
  have hmem : ((0, t) : ℝ × ℝ) ∈ U := hsub ⟨rfl, ht⟩
  have hGdiff : DifferentiableAt ℝ G (0, t) :=
    ((hG_cd (0, t) hmem).differentiableWithinAt one_ne_zero).differentiableAt
      (hU_open.mem_nhds hmem)
  have hslice : HasDerivAt (fun a : ℝ ↦ G (a, t)) (fderiv ℝ G (0, t) (1, 0)) (0 : ℝ) := by
    simpa [Function.comp_def] using
      hGdiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t))
  have hlie := hasDerivAt_transformedActionDensity hflow hflow.1 (p := curveLagJet u τ t)
    (hL.differentiable one_ne_zero _) (hξ _) (hη _) (hξ _) (hη _)
    (by simp [totalDerivPt1_flow_zero hflow]) (by simp [totalDerivPt1_flow_zero hflow])
  rw [prolongFlowJet1_zero hflow, prolongFlowJet1_zero hflow,
    totalDerivPt1_flow_zero hflow, mul_one] at hlie
  exact hslice.unique hlie

private lemma continuous_lagInvarianceExpr {X : Manifold.PointVectorField 1} {L : LagJet → ℝ}
    (hL : ContDiff ℝ 1 L)
    (hξ : ContDiff ℝ 1 (fun r : ℝ × ℝ ↦ xiCoeff X r.1 r.2))
    (hη : ContDiff ℝ 1 (fun r : ℝ × ℝ ↦ etaCoeff X r.1 r.2)) :
    Continuous (lagInvarianceExpr X L) := by
  have hD : ∀ {F : ℝ × ℝ → ℝ}, ContDiff ℝ 1 F →
      Continuous (fun q : PtJet1 ↦ totalDerivPt1 F q.1 q.2.1 q.2.2) := by
    intro F hF
    rw [show (fun q : PtJet1 ↦ totalDerivPt1 F q.1 q.2.1 q.2.2) =
        fun q ↦ fderiv ℝ F (q.1, q.2.1) (1, q.2.2) from
      funext fun _ ↦ totalDerivPt1_def _ _ _ _]
    exact ((hF.continuous_fderiv one_ne_zero).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).clm_apply
        (continuous_const.prodMk (continuous_snd.comp continuous_snd))
  have hchi1 : Continuous (chi1 X) := by
    have hce : chi1 X = fun q ↦ (xiCoeff X q.1 q.2.1, etaCoeff X q.1 q.2.1,
        totalDerivPt1 (fun r ↦ etaCoeff X r.1 r.2) q.1 q.2.1 q.2.2 -
          q.2.2 * totalDerivPt1 (fun r ↦ xiCoeff X r.1 r.2) q.1 q.2.1 q.2.2) :=
      funext fun q ↦ by rw [chi1_def, zeta1_eq_totalDerivPt1]
    rw [hce]
    exact (hξ.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      ((hη.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        ((hD hη).sub ((continuous_snd.comp continuous_snd).mul (hD hξ))))
  have hle : lagInvarianceExpr X L = fun p ↦ fderiv ℝ L p (chi1 X p.1, chi1 X p.2) +
      L p * totalDerivPt1 (fun s ↦ xiCoeff X s.1 s.2) p.1.1 p.1.2.1 p.1.2.2 :=
    funext fun p ↦ by rw [lagInvarianceExpr_def, prolongLag_def]
  rw [hle]
  exact ((hL.continuous_fderiv one_ne_zero).clm_apply
    ((hchi1.comp continuous_fst).prodMk (hchi1.comp continuous_snd))).add
      (hL.continuous.mul ((hD hξ).comp continuous_fst))

/-- Necessity of `X(L) + L D_t(ξ) = 0` on the constant-delay locus `t - t⁻ = τ` (`τ ≠ 0`) when the
transformed delay action functional has vanishing derivative at `a = 0` for all `C²` curves and
subintervals. -/
theorem lagInvarianceExpr_eq_zero_of_delayAction_hasDerivAt_zero
    {X : Manifold.PointVectorField 1} {J : Set ℝ} {f g : ℝ → ℝ → ℝ → ℝ} {L : LagJet → ℝ}
    (hflow : IsPointSymmetryFlow X J f g) (hL : ContDiff ℝ 1 L)
    (hξ : ContDiff ℝ 1 (fun r : ℝ × ℝ ↦ xiCoeff X r.1 r.2))
    (hη : ContDiff ℝ 1 (fun r : ℝ × ℝ ↦ etaCoeff X r.1 r.2))
    {τ : ℝ} (hτ : τ ≠ 0)
    (hstat : ∀ u : ℝ → ℝ, ContDiff ℝ 2 u → ∀ t₁ t₂ : ℝ,
      HasDerivAt
        (fun a ↦ ∫ t in t₁..t₂, transformedActionDensity L f g a (curveLagJet u τ t)) 0 0)
    {p : LagJet} (hdelay : p.1.1 - p.2.1 = τ) :
    lagInvarianceExpr X L p = 0 := by
  have hne : p.1.1 ≠ p.2.1 := fun heq ↦ hτ (by linarith)
  obtain ⟨u, hu_inf, hjet1, hjet2⟩ :=
    exists_contDiff_curveJet1_pair hne p.1.2.1 p.1.2.2 p.2.2.1 p.2.2.2
  have hu2 : ContDiff ℝ 2 u := hu_inf.of_le (by simp)
  have hint_zero : ∀ t₂ : ℝ, ∫ t in p.1.1..t₂, lagInvarianceExpr X L (curveLagJet u τ t) = 0 :=
    fun t₂ ↦ (hasDerivAt_transformedDelayAction_zero hflow hL (hξ.differentiable one_ne_zero)
      (hη.differentiable one_ne_zero) hu2 τ p.1.1 t₂).unique (hstat u hu2 p.1.1 t₂)
  have hj1 : Continuous (curveJet1 u) := by
    rw [show curveJet1 u = fun t ↦ (t, u t, deriv u t) from funext (curveJet1_def u)]
    exact continuous_id.prodMk (hu2.continuous.prodMk (hu2.continuous_deriv one_le_two))
  have hcont : Continuous (fun t ↦ lagInvarianceExpr X L (curveLagJet u τ t)) := by
    refine (continuous_lagInvarianceExpr hL hξ hη).comp ?_
    rw [show curveLagJet u τ = fun t ↦ (curveJet1 u t, curveJet1 u (t - τ)) from
      funext (curveLagJet_def u τ)]
    exact hj1.prodMk (hj1.comp (continuous_id.sub continuous_const))
  have hftc := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable p.1.1 p.1.1)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hconst_d : HasDerivAt (fun t₂ ↦ ∫ t in p.1.1..t₂,
      lagInvarianceExpr X L (curveLagJet u τ t)) 0 p.1.1 := by
    simpa [hint_zero] using hasDerivAt_const p.1.1 (0 : ℝ)
  have hval := hftc.unique hconst_d
  have hp_eq : curveLagJet u τ p.1.1 = p := by
    rw [curveLagJet_def, show p.1.1 - τ = p.2.1 by linarith, hjet1, hjet2]
  rwa [hp_eq] at hval

/-- Characterization of delay action functional invariance: on an open connected parameter
neighborhood `J₀ ⊆ J` of `0` with `D_t f ≠ 0`, invariance of the delay action functional over all
nonzero delays `τ`, `C²` curves `u`, and subintervals `[t₁, t₂]` holds if and only if
`X(L) + L D_t(ξ) = 0` everywhere on `LagJet`. -/
theorem delayAction_invariant_iff {X : Manifold.PointVectorField 1} {J J₀ : Set ℝ}
    {f g : ℝ → ℝ → ℝ → ℝ} {L : LagJet → ℝ}
    (hflow : IsPointSymmetryFlow X J f g) (hJ₀_open : IsOpen J₀) (hJ₀_conn : IsPreconnected J₀)
    (hJ₀_sub : J₀ ⊆ J) (h0 : 0 ∈ J₀) (hL : ContDiff ℝ 1 L)
    (hξ : ContDiff ℝ 1 (fun r : ℝ × ℝ ↦ xiCoeff X r.1 r.2))
    (hη : ContDiff ℝ 1 (fun r : ℝ × ℝ ↦ etaCoeff X r.1 r.2))
    (hDf : ∀ a ∈ J₀, ∀ q : PtJet1,
      totalDerivPt1 (fun r ↦ f r.1 r.2 a) q.1 q.2.1 q.2.2 ≠ 0) :
    (∀ τ : ℝ, τ ≠ 0 → ∀ a ∈ J₀, ∀ u : ℝ → ℝ, ContDiff ℝ 2 u → ∀ t₁ t₂ : ℝ,
      ∫ t in t₁..t₂, transformedActionDensity L f g a (curveLagJet u τ t) =
        delayActionFunctional L τ u t₁ t₂) ↔
      ∀ p : LagJet, lagInvarianceExpr X L p = 0 := by
  constructor
  · intro hinv p
    have hne_zero : ∀ q : LagJet, q.1.1 ≠ q.2.1 → lagInvarianceExpr X L q = 0 := by
      intro q hq
      have hτ : q.1.1 - q.2.1 ≠ 0 := sub_ne_zero.mpr hq
      refine lagInvarianceExpr_eq_zero_of_delayAction_hasDerivAt_zero hflow hL hξ hη hτ ?_ rfl
      intro u hu t₁ t₂
      have hev : (fun a ↦ ∫ t in t₁..t₂,
          transformedActionDensity L f g a (curveLagJet u (q.1.1 - q.2.1) t)) =ᶠ[𝓝 0]
          fun _ ↦ delayActionFunctional L (q.1.1 - q.2.1) u t₁ t₂ := by
        filter_upwards [hJ₀_open.mem_nhds h0] with a ha
        exact hinv (q.1.1 - q.2.1) hτ a ha u hu t₁ t₂
      exact (hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev
    by_cases hp : p.1.1 ≠ p.2.1
    · exact hne_zero p hp
    · push Not at hp
      let seq : ℕ → LagJet := fun n ↦ (p.1, (p.2.1 - ((n : ℝ) + 1)⁻¹, p.2.2.1, p.2.2.2))
      have htend : Tendsto seq atTop (𝓝 p) := by
        have hinv_t : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
          simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hsub_t : Tendsto (fun n : ℕ ↦ p.2.1 - ((n : ℝ) + 1)⁻¹) atTop (𝓝 p.2.1) := by
          simpa using tendsto_const_nhds.sub hinv_t
        exact tendsto_const_nhds.prodMk_nhds
          (hsub_t.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds))
      have hseq_zero : ∀ n : ℕ, lagInvarianceExpr X L (seq n) = 0 := fun n ↦
        hne_zero (seq n) (by
          have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
          simp only [seq]; linarith)
      have hlim0 : Tendsto (fun n ↦ lagInvarianceExpr X L (seq n)) atTop (𝓝 0) := by
        simp only [hseq_zero]; exact tendsto_const_nhds
      exact tendsto_nhds_unique (((continuous_lagInvarianceExpr hL hξ hη).tendsto p).comp htend)
        hlim0
  · intro hzero τ _ a ha u _ t₁ t₂
    exact delayAction_invariant_of_lagInvarianceExpr hflow hJ₀_open hJ₀_conn hJ₀_sub h0
      (hL.differentiable one_ne_zero) (hξ.differentiable one_ne_zero)
      (hη.differentiable one_ne_zero) hDf hzero ha τ u t₁ t₂

/-- Non-degenerate smooth point-symmetry flow witness: for any `β γ : ℝ`, the time-translation
and vertical-scaling generator `β ∂_t + γ u ∂_u` integrates globally on `ℝ` to
`(t + β a, e^{γ a} u)` with `C¹` coefficients and unit horizontal derivative `D_t f = 1 ≠ 0`,
jointly inhabiting the flow and regularity hypotheses of `elementaryAction_invariant_iff` and
`delayAction_invariant_iff`. -/
theorem translationScalingFlow_isPointSymmetryFlow (β γ : ℝ) :
    IsPointSymmetryFlow (mkProjectableSymmetry (fun _ ↦ β) (fun _ u ↦ γ * u)) Set.univ
      (fun t _ a ↦ t + β * a) (fun _ u a ↦ Real.exp (γ * a) * u) ∧
    ContDiff ℝ 1
      (fun r : ℝ × ℝ ↦ xiCoeff (mkProjectableSymmetry (fun _ ↦ β) (fun _ u ↦ γ * u)) r.1 r.2) ∧
    ContDiff ℝ 1
      (fun r : ℝ × ℝ ↦ etaCoeff (mkProjectableSymmetry (fun _ ↦ β) (fun _ u ↦ γ * u)) r.1 r.2) ∧
    ∀ a ∈ (Set.univ : Set ℝ), ∀ q : PtJet1,
      totalDerivPt1 (fun r : ℝ × ℝ ↦ r.1 + β * a) q.1 q.2.1 q.2.2 = 1 ∧
        totalDerivPt1 (fun r : ℝ × ℝ ↦ r.1 + β * a) q.1 q.2.1 q.2.2 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isPointSymmetryFlow_def]
    refine ⟨Set.mem_univ 0, fun t u ↦ ⟨by simp, by simp⟩,
      (contDiff_fst.comp contDiff_fst).add (contDiff_const.mul contDiff_snd),
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)).mul
        (contDiff_snd.comp contDiff_fst),
      fun a _ t u ↦ ⟨?_, ?_⟩⟩
    · simp only [xiCoeff_mkProjectableSymmetry]
      simpa using ((hasDerivAt_id a).const_mul β).const_add t
    · simp only [etaCoeff_mkProjectableSymmetry]
      have hexp : HasDerivAt (fun s ↦ Real.exp (γ * s)) (Real.exp (γ * a) * γ) a := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_exp (γ * a)).comp a ((hasDerivAt_id a).const_mul γ)
      exact (hexp.mul_const u).congr_deriv (by ring)
  · simp only [xiCoeff_mkProjectableSymmetry]
    exact contDiff_const
  · simp only [etaCoeff_mkProjectableSymmetry]
    exact contDiff_const.mul contDiff_snd
  · intro a _ q
    have hf : HasFDerivAt (fun r : ℝ × ℝ ↦ r.1 + β * a)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (q.1, q.2.1) := by
      simpa using (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.add_const (β * a)
    have hval : totalDerivPt1 (fun r : ℝ × ℝ ↦ r.1 + β * a) q.1 q.2.1 q.2.2 = 1 := by
      rw [totalDerivPt1_def, hf.fderiv]; rfl
    exact ⟨hval, hval ▸ one_ne_zero⟩

end Papers.arxiv_2303_09102
