module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Kumar Danisetty, Santhosh Reddy
   Mylaram, Pawan Kumar, "Adaptive Consensus Optimization Method for GANs", arXiv:2304.10317
   (v1), https://arxiv.org/abs/2304.10317v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DiscreteStability.Ostrowski
public import Papers.arxiv_2304_10317.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Section 3 Taylor Gradient Updates, Partial-Gradient Derivatives, and Spectral Helpers

Formalizes the first-order Taylor gradient expansions of Section 3 (`\eqref{deriv}`,
`\eqref{updatex}`, `\eqref{updatey}`) of S. K. Danisetty, S. R. Mylaram, and P. Kumar,
*Adaptive Consensus Optimization Method for GANs* (`arXiv:2304.10317v1`), together with the
partial-gradient and Hessian-vector Fréchet derivatives, mixed-partial transpose discrepancy
witness, and block-triangular complexified-spectrum lemmas used by Section 3.1.1 (ACOM-RMSProp),
Section 3.1.2 (ACOM-ADAM), and the state-lagged ACOM dynamics.

## Main declarations

- `slice_taylor_firstOrder_isLittleO`, `acomGradUpdateX_taylor_isLittleO`,
  `acomGradUpdateY_taylor_isLittleO`.
- `hasFDerivAt_gradXVec`, `gradXVec_fderiv_apply`, `hasFDerivAt_gradYVec`,
  `gradYVec_fderiv_apply`, `hasFDerivAt_acomGradUpdateX`, `hasFDerivAt_acomGradUpdateY`.
- `hasFDerivAt_hessianXX_sub_mulVec_at_diag`, `hasFDerivAt_hessianYY_sub_mulVec_at_diag`.
- `hessianYX_ne_hessianXY_counterexample`.
- `complexifiedSpectrum_conj_toLin'`, `mem_complexifiedSpectrum_fromBlocks_zero₁₂`,
  `mem_complexifiedSpectrum_fromBlocks_zero`, `mem_complexifiedSpectrum_smul_iff`,
  `mem_complexifiedSpectrum_smul_one_iff`.

## Source correspondence

- `paper_arxiv.tex:131-147` (`\eqref{deriv}`, `\eqref{updatex}`, `\eqref{updatey}`):
  `slice_taylor_firstOrder_isLittleO`, `acomGradUpdateX_taylor_isLittleO`,
  `acomGradUpdateY_taylor_isLittleO`.
- `paper_arxiv.tex:174-236` & `paper_arxiv.tex:259-368`: `hasFDerivAt_gradXVec`,
  `gradXVec_fderiv_apply`, `hasFDerivAt_gradYVec`, `gradYVec_fderiv_apply`,
  `hasFDerivAt_acomGradUpdateX`, `hasFDerivAt_acomGradUpdateY`,
  `hasFDerivAt_hessianXX_sub_mulVec_at_diag`, `hasFDerivAt_hessianYY_sub_mulVec_at_diag`,
  `hessianYX_ne_hessianXY_counterexample`, `complexifiedSpectrum_conj_toLin'`,
  `mem_complexifiedSpectrum_fromBlocks_zero₁₂`, `mem_complexifiedSpectrum_fromBlocks_zero`,
  `mem_complexifiedSpectrum_smul_iff`, `mem_complexifiedSpectrum_smul_one_iff`.

## Formalization Notes

In `paper_arxiv.tex:179, 205, 232, 290, 324, 364`, the `(2, 1)` Jacobian blocks write
`D_{xy}^2 g` where exact differentiation requires `D_{yx}^2 g = (D_{xy}^2 g)ᵀ`;
`hessianYX_ne_hessianXY_counterexample` witnesses `hessianYX g 0 0 ≠ hessianXY g 0 0` on
`ℝ^2 × ℝ^2`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2304_10317

open Matrix
open scoped Topology Gradient InnerProductSpace

private lemma euclideanSpace_eq_sum_single {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    v = ∑ j : Fin k, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- First-order Taylor expansion of `x' ↦ f(x', y)` around `x`:
`f(x + Δx, y) - f(x, y) - ⟪∇_x f(x, y), Δx⟫ = o(‖Δx‖)` as `Δx → 0`. -/
theorem slice_taylor_firstOrder_isLittleO {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ (fun x' ↦ f (x', y)) x) :
    (fun Δx : EuclideanSpace ℝ (Fin m) ↦
      f (x + Δx, y) - f (x, y) - ⟪∇ (fun x' ↦ f (x', y)) x, Δx⟫_ℝ) =o[𝓝 0]
      (fun Δx : EuclideanSpace ℝ (Fin m) ↦ Δx) := by
  have hgrad := hf.hasGradientAt
  rw [hasGradientAt_iff_isLittleO] at hgrad
  have hshift : Filter.Tendsto (fun Δx : EuclideanSpace ℝ (Fin m) ↦ x + Δx) (𝓝 0) (𝓝 x) := by
    simpa only [add_zero, id_eq] using
      (tendsto_const_nhds (x := x)).add (Filter.tendsto_id (x := 𝓝 (0 : EuclideanSpace ℝ (Fin m))))
  refine (hgrad.comp_tendsto hshift).congr' (Filter.Eventually.of_forall fun Δx ↦ ?_)
    (Filter.Eventually.of_forall fun Δx ↦ by simp)
  simp

/-- First-order Taylor gradient expansion in `x`:
`∇_x f(x + Δx, y) - (∇_x f(x, y) + D_{xx}^2 f(x, y) Δx) = o(‖Δx‖)` as `Δx → 0`. -/
theorem acomGradUpdateX_taylor_isLittleO {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (fun x' ↦ f (x', y)) x) :
    (fun Δx : EuclideanSpace ℝ (Fin m) ↦
      gradXVec f (x + Δx) y - acomGradUpdateX f x y Δx.ofLp) =o[𝓝 0]
      (fun Δx : EuclideanSpace ℝ (Fin m) ↦ Δx) := by
  let g : EuclideanSpace ℝ (Fin m) → ℝ := fun x' ↦ f (x', y)
  have hg2 : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let toDualInv :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.toContinuousLinearMap
  have hgrad_fd : HasFDerivAt (∇ g) (toDualInv.comp (fderiv ℝ (fderiv ℝ g) x)) x :=
    toDualInv.hasFDerivAt.comp x hg2.hasFDerivAt
  have hshift : Filter.Tendsto (fun Δx : EuclideanSpace ℝ (Fin m) ↦ x + Δx) (𝓝 0) (𝓝 x) := by
    simpa only [add_zero, id_eq] using
      (tendsto_const_nhds (x := x)).add (Filter.tendsto_id (x := 𝓝 (0 : EuclideanSpace ℝ (Fin m))))
  have ho := hgrad_fd.isLittleO.comp_tendsto hshift
  have hlin : ∀ Δx : EuclideanSpace ℝ (Fin m),
      ((toDualInv.comp (fderiv ℝ (fderiv ℝ g) x)) Δx).ofLp =
        GameTheory.hessianXX f x y *ᵥ Δx.ofLp := by
    intro Δx
    ext i
    rw [GameTheory.hessianXX_def]
    have hsum : Δx = ∑ k : Fin m, Δx.ofLp k • EuclideanSpace.single k (1 : ℝ) :=
      euclideanSpace_eq_sum_single Δx
    have hinner : ((toDualInv (fderiv ℝ (fderiv ℝ g) x Δx)).ofLp i) =
        ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
          (fderiv ℝ (fderiv ℝ g) x Δx), EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
      simpa [toDualInv] using
        (EuclideanSpace.inner_single_right i (1 : ℝ)
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
            (fderiv ℝ (fderiv ℝ g) x Δx))).symm
    change (toDualInv (fderiv ℝ (fderiv ℝ g) x Δx)).ofLp i =
      (Optimization.hessianMatrix g x *ᵥ Δx.ofLp) i
    rw [hinner, InnerProductSpace.toDual_symm_apply]
    conv_lhs => rw [hsum]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm, ← Optimization.hessianMatrix_apply]
    congr 1
    exact (Optimization.hessianMatrix_isSymm hf).apply i k
  let ofLpCLM : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → ℝ) :=
    (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap
  refine ((ofLpCLM.isBigO_comp _ _).trans_isLittleO ho).congr'
    (Filter.Eventually.of_forall fun Δx ↦ ?_)
    (Filter.Eventually.of_forall fun Δx ↦ by simp)
  ext i
  have hli := congrFun (hlin Δx) i
  change ((∇ g (x + Δx) - ∇ g x -
    (toDualInv.comp (fderiv ℝ (fderiv ℝ g) x)) (x + Δx - x)).ofLp i) =
    (gradXVec f (x + Δx) y - acomGradUpdateX f x y Δx.ofLp) i
  rw [add_sub_cancel_left]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, hli, acomGradUpdateX_apply, gradXVec_apply, g]
  ring

/-- First-order Taylor gradient expansion in `y`:
`∇_y g(x, y + Δy) - (∇_y g(x, y) + D_{yy}^2 g(x, y) Δy) = o(‖Δy‖)` as `Δy → 0`. -/
theorem acomGradUpdateY_taylor_isLittleO {m n : ℕ}
    {g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} {y : EuclideanSpace ℝ (Fin n)}
    (hg : ContDiffAt ℝ 2 (fun y' ↦ g (x, y')) y) :
    (fun Δy : EuclideanSpace ℝ (Fin n) ↦
      gradYVec g x (y + Δy) - acomGradUpdateY g x y Δy.ofLp) =o[𝓝 0]
      (fun Δy : EuclideanSpace ℝ (Fin n) ↦ Δy) := by
  let φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ := fun q ↦ g (q.2, q.1)
  have hslice : ContDiffAt ℝ 2 (fun y' ↦ φ (y', x)) y := hg
  simpa [φ, gradXVec_def, gradYVec_def, acomGradUpdateX_def, acomGradUpdateY_def,
    GameTheory.hessianXX_def, GameTheory.hessianYY_def] using
    acomGradUpdateX_taylor_isLittleO hslice

/-! ### Partial-Gradient and Hessian-Vector Fréchet Derivatives -/

private lemma hessianXX_apply_eq_sndFDeriv {m n : ℕ}
    {u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin m)} {ybar : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u (xbar, ybar)) (i k : Fin m) :
    GameTheory.hessianXX u xbar ybar i k =
      fderiv ℝ (fderiv ℝ u) (xbar, ybar)
        (EuclideanSpace.single i (1 : ℝ), 0) (EuclideanSpace.single k (1 : ℝ), 0) := by
  have hslice : ContDiffAt ℝ 2 (fun x' ↦ u (x', ybar)) xbar :=
    hu.comp xbar (contDiffAt_id.prodMk contDiffAt_const)
  have hpt : ∀ᶠ x' in 𝓝 xbar, DifferentiableAt ℝ u (x', ybar) :=
    ((continuous_id.prodMk continuous_const).continuousAt.tendsto (x := xbar)).eventually
      ((hu.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by norm_num))
  have h1 : HasFDerivAt
      (fun x' ↦ fderiv ℝ (fun z ↦ u (z, ybar)) x' (EuclideanSpace.single k (1 : ℝ)))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ (fun z ↦ u (z, ybar))) xbar)) xbar :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).hasFDerivAt.comp xbar
      (((hslice.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt)
  have hu2 : DifferentiableAt ℝ (fderiv ℝ u) (xbar, ybar) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 : HasFDerivAt (fun x' ↦ fderiv ℝ u (x', ybar) (EuclideanSpace.single k (1 : ℝ), 0))
      (((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single k (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))).comp
        (fderiv ℝ (fderiv ℝ u) (xbar, ybar))).comp (ContinuousLinearMap.inl ℝ _ _)) xbar := by
    have hpair : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin m) ↦ (x', ybar))
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).prod 0) xbar :=
      (hasFDerivAt_id xbar).prodMk (hasFDerivAt_const ybar xbar)
    refine ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single k (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))).hasFDerivAt.comp
      (xbar, ybar) hu2.hasFDerivAt |>.comp xbar hpair).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun w ↦ by simp
  have hev : (fun x' ↦ fderiv ℝ u (x', ybar) (EuclideanSpace.single k (1 : ℝ), 0)) =ᶠ[𝓝 xbar]
      fun x' ↦ fderiv ℝ (fun z ↦ u (z, ybar)) x' (EuclideanSpace.single k (1 : ℝ)) := by
    refine hpt.mono fun x' hx' ↦ ?_
    have hc : HasFDerivAt (fun z ↦ u (z, ybar))
        ((fderiv ℝ u (x', ybar)).comp (ContinuousLinearMap.inl ℝ _ _)) x' :=
      hx'.hasFDerivAt.comp x' ((hasFDerivAt_id x').prodMk (hasFDerivAt_const ybar x'))
    change (fderiv ℝ u (x', ybar)) (EuclideanSpace.single k (1 : ℝ), 0) =
      fderiv ℝ (fun z ↦ u (z, ybar)) x' (EuclideanSpace.single k (1 : ℝ))
    rw [hc.fderiv]; rfl
  have heval := congrArg (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single i (1 : ℝ))) ((h2.congr_of_eventuallyEq hev.symm).unique h1)
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.inl_apply] at heval
  rw [GameTheory.hessianXX_def, Optimization.hessianMatrix_apply]
  exact heval.symm

private lemma hessianYY_apply_eq_sndFDeriv {m n : ℕ}
    {u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin m)} {ybar : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u (xbar, ybar)) (j l : Fin n) :
    GameTheory.hessianYY u xbar ybar j l =
      fderiv ℝ (fderiv ℝ u) (xbar, ybar)
        (0, EuclideanSpace.single j (1 : ℝ)) (0, EuclideanSpace.single l (1 : ℝ)) := by
  have hslice : ContDiffAt ℝ 2 (fun y' ↦ u (xbar, y')) ybar :=
    hu.comp ybar (contDiffAt_const.prodMk contDiffAt_id)
  have hpt : ∀ᶠ y' in 𝓝 ybar, DifferentiableAt ℝ u (xbar, y') :=
    ((continuous_const.prodMk continuous_id).continuousAt.tendsto (x := ybar)).eventually
      ((hu.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by norm_num))
  have h1 : HasFDerivAt
      (fun y' ↦ fderiv ℝ (fun z ↦ u (xbar, z)) y' (EuclideanSpace.single l (1 : ℝ)))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ (fun z ↦ u (xbar, z))) ybar)) ybar :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ))).hasFDerivAt.comp ybar
      (((hslice.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt)
  have hu2 : DifferentiableAt ℝ (fderiv ℝ u) (xbar, ybar) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 : HasFDerivAt (fun y' ↦ fderiv ℝ u (xbar, y') (0, EuclideanSpace.single l (1 : ℝ)))
      (((ContinuousLinearMap.apply ℝ ℝ
        ((0 : EuclideanSpace ℝ (Fin m)), EuclideanSpace.single l (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ u) (xbar, ybar))).comp (ContinuousLinearMap.inr ℝ _ _)) ybar := by
    have hpair : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin n) ↦ (xbar, y'))
        ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) ybar :=
      (hasFDerivAt_const xbar ybar).prodMk (hasFDerivAt_id ybar)
    refine ((ContinuousLinearMap.apply ℝ ℝ
      ((0 : EuclideanSpace ℝ (Fin m)), EuclideanSpace.single l (1 : ℝ))).hasFDerivAt.comp
      (xbar, ybar) hu2.hasFDerivAt |>.comp ybar hpair).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun w ↦ by simp
  have hev : (fun y' ↦ fderiv ℝ u (xbar, y') (0, EuclideanSpace.single l (1 : ℝ))) =ᶠ[𝓝 ybar]
      fun y' ↦ fderiv ℝ (fun z ↦ u (xbar, z)) y' (EuclideanSpace.single l (1 : ℝ)) := by
    refine hpt.mono fun y' hy' ↦ ?_
    have hc : HasFDerivAt (fun z ↦ u (xbar, z))
        ((fderiv ℝ u (xbar, y')).comp (ContinuousLinearMap.inr ℝ _ _)) y' :=
      hy'.hasFDerivAt.comp y' ((hasFDerivAt_const xbar y').prodMk (hasFDerivAt_id y'))
    change (fderiv ℝ u (xbar, y')) (0, EuclideanSpace.single l (1 : ℝ)) =
      fderiv ℝ (fun z ↦ u (xbar, z)) y' (EuclideanSpace.single l (1 : ℝ))
    rw [hc.fderiv]; rfl
  have heval := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single j (1 : ℝ))) ((h2.congr_of_eventuallyEq hev.symm).unique h1)
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.inr_apply] at heval
  rw [GameTheory.hessianYY_def, Optimization.hessianMatrix_apply]
  exact heval.symm

/-- Fréchet derivative of `p ↦ gradXVec u p.1 p.2 i` at a `C^2` point `(xbar, ybar)`. -/
theorem hasFDerivAt_gradXVec {m n : ℕ}
    {u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin m)} {ybar : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u (xbar, ybar)) (i : Fin m) :
    HasFDerivAt (fun p ↦ gradXVec u p.1 p.2 i)
      ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))).comp
        (fderiv ℝ (fderiv ℝ u) (xbar, ybar))) (xbar, ybar) := by
  have hu_ev : ∀ᶠ p in 𝓝 (xbar, ybar), DifferentiableAt ℝ u p :=
    (hu.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
  have hu2 : DifferentiableAt ℝ (fderiv ℝ u) (xbar, ybar) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev : (fun p ↦ fderiv ℝ u p (EuclideanSpace.single i (1 : ℝ), 0)) =ᶠ[𝓝 (xbar, ybar)]
      fun p ↦ gradXVec u p.1 p.2 i := by
    refine hu_ev.mono fun p hp ↦ ?_
    have hcomp : HasFDerivAt (fun x' ↦ u (x', p.2))
        ((fderiv ℝ u p).comp (ContinuousLinearMap.inl ℝ _ _)) p.1 :=
      hp.hasFDerivAt.comp p.1 ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))
    dsimp only
    have hin : (∇ (fun x' ↦ u (x', p.2)) p.1).ofLp i =
        ⟪∇ (fun x' ↦ u (x', p.2)) p.1, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
      simpa using (EuclideanSpace.inner_single_right i (1 : ℝ)
        (∇ (fun x' ↦ u (x', p.2)) p.1)).symm
    rw [gradXVec_apply, hin, gradient, InnerProductSpace.toDual_symm_apply, hcomp.fderiv]
    rfl
  exact ((ContinuousLinearMap.apply ℝ ℝ
    (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))).hasFDerivAt.comp
    (xbar, ybar) hu2.hasFDerivAt).congr_of_eventuallyEq hev.symm

/-- Matrix-entry evaluation of the Fréchet derivative of `p ↦ gradXVec u p.1 p.2 i`. -/
theorem gradXVec_fderiv_apply {m n : ℕ}
    {u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin m)} {ybar : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u (xbar, ybar)) (i : Fin m)
    (v : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))).comp
      (fderiv ℝ (fderiv ℝ u) (xbar, ybar))) v =
      ∑ k : Fin m, v.1.ofLp k * GameTheory.hessianXX u xbar ybar i k +
        ∑ j : Fin n, v.2.ofLp j * GameTheory.hessianXY u xbar ybar i j := by
  have hv₁ := euclideanSpace_eq_sum_single v.1
  have hv₂ := euclideanSpace_eq_sum_single v.2
  have hv_eq : v =
      ∑ k : Fin m, v.1.ofLp k • (EuclideanSpace.single k (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) +
        ∑ j : Fin n,
          v.2.ofLp j • ((0 : EuclideanSpace ℝ (Fin m)), EuclideanSpace.single j (1 : ℝ)) := by
    refine Prod.ext ?_ ?_ <;>
      simp [Prod.fst_sum, Prod.snd_sum, ← hv₁, ← hv₂]
  conv_lhs => rw [hv_eq]
  simp only [map_add, map_sum, map_smul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [hessianXX_apply_eq_sndFDeriv hu i k]
    exact hu.isSymmSndFDerivAt (by norm_num) |>.eq
      (EuclideanSpace.single k (1 : ℝ), 0) (EuclideanSpace.single i (1 : ℝ), 0)
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [GameTheory.hessianXY_apply]
    exact hu.isSymmSndFDerivAt (by norm_num) |>.eq
      (0, EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ), 0)

/-- Fréchet derivative of `p ↦ gradYVec u p.1 p.2 j` at a `C^2` point `(xbar, ybar)`. -/
theorem hasFDerivAt_gradYVec {m n : ℕ}
    {u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin m)} {ybar : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u (xbar, ybar)) (j : Fin n) :
    HasFDerivAt (fun p ↦ gradYVec u p.1 p.2 j)
      ((ContinuousLinearMap.apply ℝ ℝ
        ((0 : EuclideanSpace ℝ (Fin m)), EuclideanSpace.single j (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ u) (xbar, ybar))) (xbar, ybar) := by
  have hu_ev : ∀ᶠ p in 𝓝 (xbar, ybar), DifferentiableAt ℝ u p :=
    (hu.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
  have hu2 : DifferentiableAt ℝ (fderiv ℝ u) (xbar, ybar) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev : (fun p ↦ fderiv ℝ u p (0, EuclideanSpace.single j (1 : ℝ))) =ᶠ[𝓝 (xbar, ybar)]
      fun p ↦ gradYVec u p.1 p.2 j := by
    refine hu_ev.mono fun p hp ↦ ?_
    have hcomp : HasFDerivAt (fun y' ↦ u (p.1, y'))
        ((fderiv ℝ u p).comp (ContinuousLinearMap.inr ℝ _ _)) p.2 :=
      hp.hasFDerivAt.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
    dsimp only
    have hin : (∇ (fun y' ↦ u (p.1, y')) p.2).ofLp j =
        ⟪∇ (fun y' ↦ u (p.1, y')) p.2, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
      simpa using (EuclideanSpace.inner_single_right j (1 : ℝ)
        (∇ (fun y' ↦ u (p.1, y')) p.2)).symm
    rw [gradYVec_apply, hin, gradient, InnerProductSpace.toDual_symm_apply, hcomp.fderiv]
    rfl
  exact ((ContinuousLinearMap.apply ℝ ℝ
    ((0 : EuclideanSpace ℝ (Fin m)), EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp
    (xbar, ybar) hu2.hasFDerivAt).congr_of_eventuallyEq hev.symm

/-- Matrix-entry evaluation of the Fréchet derivative of `p ↦ gradYVec u p.1 p.2 j`. -/
theorem gradYVec_fderiv_apply {m n : ℕ}
    {u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin m)} {ybar : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 2 u (xbar, ybar)) (j : Fin n)
    (v : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    ((ContinuousLinearMap.apply ℝ ℝ
      ((0 : EuclideanSpace ℝ (Fin m)), EuclideanSpace.single j (1 : ℝ))).comp
      (fderiv ℝ (fderiv ℝ u) (xbar, ybar))) v =
      ∑ i : Fin m, v.1.ofLp i * hessianYX u xbar ybar j i +
        ∑ l : Fin n, v.2.ofLp l * GameTheory.hessianYY u xbar ybar j l := by
  have hv₁ := euclideanSpace_eq_sum_single v.1
  have hv₂ := euclideanSpace_eq_sum_single v.2
  have hv_eq : v =
      ∑ i : Fin m, v.1.ofLp i • (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) +
        ∑ l : Fin n,
          v.2.ofLp l • ((0 : EuclideanSpace ℝ (Fin m)), EuclideanSpace.single l (1 : ℝ)) := by
    refine Prod.ext ?_ ?_ <;>
      simp [Prod.fst_sum, Prod.snd_sum, ← hv₁, ← hv₂]
  conv_lhs => rw [hv_eq]
  simp only [map_add, map_sum, map_smul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [hessianYX_apply]
    exact hu.isSymmSndFDerivAt (by norm_num) |>.eq
      (EuclideanSpace.single i (1 : ℝ), 0) (0, EuclideanSpace.single j (1 : ℝ))
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    rw [hessianYY_apply_eq_sndFDeriv hu j l]
    exact hu.isSymmSndFDerivAt (by norm_num) |>.eq
      (0, EuclideanSpace.single l (1 : ℝ)) (0, EuclideanSpace.single j (1 : ℝ))

private lemma differentiableAt_hessianXX_entry {m n : ℕ}
    {u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin m)} {ybar : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 3 u (xbar, ybar)) (i k : Fin m) :
    DifferentiableAt ℝ (fun p ↦ GameTheory.hessianXX u p.1 p.2 i k) (xbar, ybar) := by
  have hu2_ev : ∀ᶠ p in 𝓝 (xbar, ybar), ContDiffAt ℝ 2 u p :=
    (hu.of_le (by norm_num)).eventually (by simp)
  have hu3 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) (xbar, ybar) :=
    ((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  have h1 : DifferentiableAt ℝ
      (fun p ↦ fderiv ℝ (fderiv ℝ u) p (EuclideanSpace.single i (1 : ℝ), 0)) (xbar, ybar) :=
    (hu3.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).differentiableAt
  have h2 : DifferentiableAt ℝ (fun p ↦ fderiv ℝ (fderiv ℝ u) p
      (EuclideanSpace.single i (1 : ℝ), 0) (EuclideanSpace.single k (1 : ℝ), 0)) (xbar, ybar) :=
    (h1.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).differentiableAt
  exact h2.congr_of_eventuallyEq (hu2_ev.mono fun p hp ↦ hessianXX_apply_eq_sndFDeriv hp i k)

private lemma differentiableAt_hessianYY_entry {m n : ℕ}
    {u : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin m)} {ybar : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ 3 u (xbar, ybar)) (j l : Fin n) :
    DifferentiableAt ℝ (fun p ↦ GameTheory.hessianYY u p.1 p.2 j l) (xbar, ybar) := by
  have hu2_ev : ∀ᶠ p in 𝓝 (xbar, ybar), ContDiffAt ℝ 2 u p :=
    (hu.of_le (by norm_num)).eventually (by simp)
  have hu3 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) (xbar, ybar) :=
    ((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  have h1 : DifferentiableAt ℝ
      (fun p ↦ fderiv ℝ (fderiv ℝ u) p (0, EuclideanSpace.single j (1 : ℝ))) (xbar, ybar) :=
    (hu3.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).differentiableAt
  have h2 : DifferentiableAt ℝ (fun p ↦ fderiv ℝ (fderiv ℝ u) p
      (0, EuclideanSpace.single j (1 : ℝ)) (0, EuclideanSpace.single l (1 : ℝ))) (xbar, ybar) :=
    (h1.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).differentiableAt
  exact h2.congr_of_eventuallyEq (hu2_ev.mono fun p hp ↦ hessianYY_apply_eq_sndFDeriv hp j l)

private lemma prod_clm_expand {m n : ℕ}
    (L : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    L v = ∑ k : Fin m, v.1.ofLp k * L (EuclideanSpace.single k (1 : ℝ), 0) +
      ∑ l : Fin n, v.2.ofLp l * L (0, EuclideanSpace.single l (1 : ℝ)) := by
  have hv₁ := euclideanSpace_eq_sum_single v.1
  have hv₂ := euclideanSpace_eq_sum_single v.2
  have hv_eq : v =
      ∑ k : Fin m, v.1.ofLp k • (EuclideanSpace.single k (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) +
        ∑ l : Fin n,
          v.2.ofLp l • ((0 : EuclideanSpace ℝ (Fin m)), EuclideanSpace.single l (1 : ℝ)) := by
    refine Prod.ext ?_ ?_ <;>
      simp [Prod.fst_sum, Prod.snd_sum, ← hv₁, ← hv₂]
  conv_lhs => rw [hv_eq]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]

/-- Fréchet derivative of `p ↦ acomGradUpdateX f p.1 p.2 Δx i` at a `C^3` point `(xbar, ybar)`
for arbitrary `Δx`. -/
theorem hasFDerivAt_acomGradUpdateX {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin m)} {ybar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 3 f (xbar, ybar)) (Δx : Fin m → ℝ) (i : Fin m) :
    ∃ L : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ,
      HasFDerivAt (fun p ↦ acomGradUpdateX f p.1 p.2 Δx i) L (xbar, ybar) ∧
        ∀ v, L v =
          ∑ k : Fin m, v.1.ofLp k * (GameTheory.hessianXX f xbar ybar i k +
              fderiv ℝ (fun x' ↦ (GameTheory.hessianXX f x' ybar *ᵥ Δx) i) xbar
                (EuclideanSpace.single k (1 : ℝ))) +
            ∑ l : Fin n, v.2.ofLp l * (GameTheory.hessianXY f xbar ybar i l +
              fderiv ℝ (fun y' ↦ (GameTheory.hessianXX f xbar y' *ᵥ Δx) i) ybar
                (EuclideanSpace.single l (1 : ℝ))) := by
  have hf2 : ContDiffAt ℝ 2 f (xbar, ybar) := hf.of_le (by norm_num)
  have hdiff_hess : DifferentiableAt ℝ
      (fun p ↦ (GameTheory.hessianXX f p.1 p.2 *ᵥ Δx) i) (xbar, ybar) := by
    change DifferentiableAt ℝ (fun p ↦ ∑ k : Fin m, GameTheory.hessianXX f p.1 p.2 i k * Δx k)
      (xbar, ybar)
    exact DifferentiableAt.fun_sum fun k _ ↦ (differentiableAt_hessianXX_entry hf i k).mul_const _
  set Lh := fderiv ℝ (fun p ↦ (GameTheory.hessianXX f p.1 p.2 *ᵥ Δx) i) (xbar, ybar)
  let Lg := (ContinuousLinearMap.apply ℝ ℝ
    (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))).comp
    (fderiv ℝ (fderiv ℝ f) (xbar, ybar))
  refine ⟨Lg + Lh, ((hasFDerivAt_gradXVec hf2 i).add hdiff_hess.hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ show acomGradUpdateX f p.1 p.2 Δx i =
      gradXVec f p.1 p.2 i + (GameTheory.hessianXX f p.1 p.2 *ᵥ Δx) i from
      acomGradUpdateX_apply f p.1 p.2 Δx i),
    fun v ↦ ?_⟩
  have hLh_x : ∀ k, Lh (EuclideanSpace.single k (1 : ℝ), 0) =
      fderiv ℝ (fun x' ↦ (GameTheory.hessianXX f x' ybar *ᵥ Δx) i) xbar
        (EuclideanSpace.single k (1 : ℝ)) := fun k ↦ by
    have hcomp : HasFDerivAt (fun x' ↦ (GameTheory.hessianXX f x' ybar *ᵥ Δx) i)
        (Lh.comp (ContinuousLinearMap.inl ℝ _ _)) xbar := by
      have hp : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin m) ↦ (x', ybar))
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
          xbar :=
        ((hasFDerivAt_id xbar).prodMk (hasFDerivAt_const ybar xbar)).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ by simp)
      exact hdiff_hess.hasFDerivAt.comp xbar hp
    rw [hcomp.fderiv]
    rfl
  have hLh_y : ∀ l, Lh (0, EuclideanSpace.single l (1 : ℝ)) =
      fderiv ℝ (fun y' ↦ (GameTheory.hessianXX f xbar y' *ᵥ Δx) i) ybar
        (EuclideanSpace.single l (1 : ℝ)) := fun l ↦ by
    have hcomp : HasFDerivAt (fun y' ↦ (GameTheory.hessianXX f xbar y' *ᵥ Δx) i)
        (Lh.comp (ContinuousLinearMap.inr ℝ _ _)) ybar := by
      have hp : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin n) ↦ (xbar, y'))
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
          ybar :=
        ((hasFDerivAt_const xbar ybar).prodMk (hasFDerivAt_id ybar)).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ by simp)
      exact hdiff_hess.hasFDerivAt.comp ybar hp
    rw [hcomp.fderiv]
    rfl
  rw [add_apply]
  dsimp only [Lg]
  rw [gradXVec_fderiv_apply hf2 i v, prod_clm_expand Lh v]
  simp only [hLh_x, hLh_y, mul_add, Finset.sum_add_distrib]
  ring

/-- Fréchet derivative of `p ↦ acomGradUpdateY g p.1 p.2 Δy j` at a `C^3` point `(xbar, ybar)`
for arbitrary `Δy`. -/
theorem hasFDerivAt_acomGradUpdateY {m n : ℕ}
    {g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin m)} {ybar : EuclideanSpace ℝ (Fin n)}
    (hg : ContDiffAt ℝ 3 g (xbar, ybar)) (Δy : Fin n → ℝ) (j : Fin n) :
    ∃ L : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ,
      HasFDerivAt (fun p ↦ acomGradUpdateY g p.1 p.2 Δy j) L (xbar, ybar) ∧
        ∀ v, L v =
          ∑ k : Fin m, v.1.ofLp k * (hessianYX g xbar ybar j k +
              fderiv ℝ (fun x' ↦ (GameTheory.hessianYY g x' ybar *ᵥ Δy) j) xbar
                (EuclideanSpace.single k (1 : ℝ))) +
            ∑ l : Fin n, v.2.ofLp l * (GameTheory.hessianYY g xbar ybar j l +
              fderiv ℝ (fun y' ↦ (GameTheory.hessianYY g xbar y' *ᵥ Δy) j) ybar
                (EuclideanSpace.single l (1 : ℝ))) := by
  have hg2 : ContDiffAt ℝ 2 g (xbar, ybar) := hg.of_le (by norm_num)
  have hdiff_hess : DifferentiableAt ℝ
      (fun p ↦ (GameTheory.hessianYY g p.1 p.2 *ᵥ Δy) j) (xbar, ybar) := by
    change DifferentiableAt ℝ (fun p ↦ ∑ l : Fin n, GameTheory.hessianYY g p.1 p.2 j l * Δy l)
      (xbar, ybar)
    exact DifferentiableAt.fun_sum fun l _ ↦ (differentiableAt_hessianYY_entry hg j l).mul_const _
  set Lh := fderiv ℝ (fun p ↦ (GameTheory.hessianYY g p.1 p.2 *ᵥ Δy) j) (xbar, ybar)
  let Lg := (ContinuousLinearMap.apply ℝ ℝ
    ((0 : EuclideanSpace ℝ (Fin m)), EuclideanSpace.single j (1 : ℝ))).comp
    (fderiv ℝ (fderiv ℝ g) (xbar, ybar))
  refine ⟨Lg + Lh, ((hasFDerivAt_gradYVec hg2 j).add hdiff_hess.hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ show acomGradUpdateY g p.1 p.2 Δy j =
      gradYVec g p.1 p.2 j + (GameTheory.hessianYY g p.1 p.2 *ᵥ Δy) j from
      acomGradUpdateY_apply g p.1 p.2 Δy j),
    fun v ↦ ?_⟩
  have hLh_x : ∀ k, Lh (EuclideanSpace.single k (1 : ℝ), 0) =
      fderiv ℝ (fun x' ↦ (GameTheory.hessianYY g x' ybar *ᵥ Δy) j) xbar
        (EuclideanSpace.single k (1 : ℝ)) := fun k ↦ by
    have hcomp : HasFDerivAt (fun x' ↦ (GameTheory.hessianYY g x' ybar *ᵥ Δy) j)
        (Lh.comp (ContinuousLinearMap.inl ℝ _ _)) xbar := by
      have hp : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin m) ↦ (x', ybar))
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
          xbar :=
        ((hasFDerivAt_id xbar).prodMk (hasFDerivAt_const ybar xbar)).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ by simp)
      exact hdiff_hess.hasFDerivAt.comp xbar hp
    rw [hcomp.fderiv]
    rfl
  have hLh_y : ∀ l, Lh (0, EuclideanSpace.single l (1 : ℝ)) =
      fderiv ℝ (fun y' ↦ (GameTheory.hessianYY g xbar y' *ᵥ Δy) j) ybar
        (EuclideanSpace.single l (1 : ℝ)) := fun l ↦ by
    have hcomp : HasFDerivAt (fun y' ↦ (GameTheory.hessianYY g xbar y' *ᵥ Δy) j)
        (Lh.comp (ContinuousLinearMap.inr ℝ _ _)) ybar := by
      have hp : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin n) ↦ (xbar, y'))
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
          ybar :=
        ((hasFDerivAt_const xbar ybar).prodMk (hasFDerivAt_id ybar)).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ by simp)
      exact hdiff_hess.hasFDerivAt.comp ybar hp
    rw [hcomp.fderiv]
    rfl
  rw [add_apply]
  dsimp only [Lg]
  rw [gradYVec_fderiv_apply hg2 j v, prod_clm_expand Lh v]
  simp only [hLh_x, hLh_y, mul_add, Finset.sum_add_distrib]
  ring

private lemma hasFDerivAt_continuous_mul_vanishing {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ ψ : E → ℝ} {p₀ : E} {ψ' : E →L[ℝ] ℝ}
    (hφ : ContinuousAt φ p₀) (hψ₀ : ψ p₀ = 0) (hψ : HasFDerivAt ψ ψ' p₀) :
    HasFDerivAt (fun p ↦ φ p * ψ p) (φ p₀ • ψ') p₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hφ_o : (fun h : E ↦ φ (p₀ + h) - φ p₀) =o[𝓝 0] (fun _ : E ↦ (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_one_iff]
    have ht : Filter.Tendsto (fun h : E ↦ p₀ + h) (𝓝 0) (𝓝 p₀) := by
      simpa only [add_zero, id_eq] using
        (tendsto_const_nhds (x := p₀)).add (Filter.tendsto_id (x := 𝓝 (0 : E)))
    simpa using (hφ.tendsto.comp ht).sub_const (φ p₀)
  have hψ_o : (fun h : E ↦ ψ (p₀ + h) - ψ' h) =o[𝓝 0] (fun h : E ↦ h) := by
    simpa [hψ₀] using hasFDerivAt_iff_isLittleO_nhds_zero.mp hψ
  have hψ_O : (fun h : E ↦ ψ (p₀ + h)) =O[𝓝 0] (fun h : E ↦ ‖h‖) := by
    have hsum := hψ_o.isBigO.add (ψ'.isBigO_id (𝓝 (0 : E)))
    exact (hsum.congr' (Filter.Eventually.of_forall fun h ↦ by ring)
      Filter.EventuallyEq.rfl).norm_right
  have hprod : (fun h : E ↦ (φ (p₀ + h) - φ p₀) * ψ (p₀ + h)) =o[𝓝 0] (fun h : E ↦ h) := by
    have h1 := hφ_o.mul_isBigO hψ_O
    rw [show (fun x : E ↦ (1 : ℝ) * ‖x‖) = (fun x : E ↦ ‖x‖) from funext fun _ ↦ one_mul _] at h1
    exact h1.trans_isBigO (Asymptotics.isBigO_refl (fun h : E ↦ h) (𝓝 0)).norm_left
  have hlin : (fun h : E ↦ φ p₀ * (ψ (p₀ + h) - ψ' h)) =o[𝓝 0] (fun h : E ↦ h) :=
    hψ_o.const_mul_left (φ p₀)
  refine (hprod.add hlin).congr' (Filter.Eventually.of_forall fun h ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only
  rw [hψ₀, mul_zero, sub_zero, smul_apply, smul_eq_mul]
  ring

/-- Fréchet derivative of `((x, y, xPrev) ↦ (hessianXX f x y *ᵥ (x - xPrev).ofLp) i)` at a
stationary diagonal point `(xbar, ybar, xbar)` assuming only `ContDiffAt ℝ 2`. -/
theorem hasFDerivAt_hessianXX_sub_mulVec_at_diag {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin m)} {ybar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (xbar, ybar)) (i : Fin m) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m) ↦ (GameTheory.hessianXX f q.1 q.2.1 *ᵥ (q.1 - q.2.2).ofLp) i)
      (∑ k : Fin m, GameTheory.hessianXX f xbar ybar i k •
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp
          (ContinuousLinearMap.fst ℝ _ _ -
            (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
      (xbar, ybar, xbar) := by
  let pXY : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let diffX : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin m)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ContinuousLinearMap.fst ℝ _ _ -
      (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hf2_ev : ∀ᶠ p in 𝓝 (xbar, ybar), ContDiffAt ℝ 2 f p := hf.eventually (by simp)
  have hcont2 : ContinuousAt (fderiv ℝ (fderiv ℝ f)) (xbar, ybar) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have hterm : ∀ k : Fin m, HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        GameTheory.hessianXX f q.1 q.2.1 i k * (q.1 - q.2.2).ofLp k)
      (GameTheory.hessianXX f xbar ybar i k • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp diffX))
      (xbar, ybar, xbar) := fun k ↦ by
    let entryFn : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) → ℝ :=
      fun p ↦ GameTheory.hessianXX f p.1 p.2 i k
    let φ : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m)) → ℝ := fun q ↦ GameTheory.hessianXX f q.1 q.2.1 i k
    let L : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) k).comp diffX
    have hcont_h : ContinuousAt entryFn (xbar, ybar) := by
      have hcont_snd : ContinuousAt
          (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
            fderiv ℝ (fderiv ℝ f) p (EuclideanSpace.single i (1 : ℝ), 0)
              (EuclideanSpace.single k (1 : ℝ), 0)) (xbar, ybar) :=
        (hcont2.clm_apply continuousAt_const).clm_apply continuousAt_const
      exact hcont_snd.congr (hf2_ev.mono fun p hp ↦ (hessianXX_apply_eq_sndFDeriv hp i k).symm)
    have hpXY_pt : pXY (xbar, ybar, xbar) = (xbar, ybar) := by simp [pXY]
    have hcont_comp : ContinuousAt (fun q ↦ entryFn (pXY q)) (xbar, ybar, xbar) :=
      (hpXY_pt ▸ hcont_h).tendsto.comp
        (pXY.continuous.continuousAt (x := (xbar, ybar, xbar))).tendsto
    have hcont_entry : ContinuousAt φ (xbar, ybar, xbar) :=
      hcont_comp.congr (Filter.Eventually.of_forall fun q ↦ by simp [entryFn, φ, pXY])
    have hL0 : L (xbar, ybar, xbar) = 0 := by simp [L, diffX]
    have hL_eq : ∀ q, L q = (q.1 - q.2.2).ofLp k := fun q ↦ by simp [L, diffX]
    exact (hasFDerivAt_continuous_mul_vanishing (φ := φ) (ψ := L) hcont_entry hL0
      L.hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦ by dsimp only [φ]; rw [hL_eq])
  exact (HasFDerivAt.fun_sum fun k _ ↦ hterm k).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ by simp [Matrix.mulVec, dotProduct])

/-- Fréchet derivative of `((x, y, yPrev) ↦ (hessianYY g x y *ᵥ (y - yPrev).ofLp) j)` at a
stationary diagonal point `(xbar, ybar, ybar)` assuming only `ContDiffAt ℝ 2`. -/
theorem hasFDerivAt_hessianYY_sub_mulVec_at_diag {m n : ℕ}
    {g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin m)} {ybar : EuclideanSpace ℝ (Fin n)}
    (hg : ContDiffAt ℝ 2 g (xbar, ybar)) (j : Fin n) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) ↦ (GameTheory.hessianYY g q.1 q.2.1 *ᵥ (q.2.1 - q.2.2).ofLp) j)
      (∑ l : Fin n, GameTheory.hessianYY g xbar ybar j l •
        ((EuclideanSpace.proj (𝕜 := ℝ) l).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _) -
            (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
      (xbar, ybar, ybar) := by
  let pXY : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let diffY : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _) -
      (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hg2_ev : ∀ᶠ p in 𝓝 (xbar, ybar), ContDiffAt ℝ 2 g p := hg.eventually (by simp)
  have hcont2 : ContinuousAt (fderiv ℝ (fderiv ℝ g)) (xbar, ybar) :=
    ((hg.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have hterm : ∀ l : Fin n, HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        GameTheory.hessianYY g q.1 q.2.1 j l * (q.2.1 - q.2.2).ofLp l)
      (GameTheory.hessianYY g xbar ybar j l • ((EuclideanSpace.proj (𝕜 := ℝ) l).comp diffY))
      (xbar, ybar, ybar) := fun l ↦ by
    let entryFn : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) → ℝ :=
      fun p ↦ GameTheory.hessianYY g p.1 p.2 j l
    let φ : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n)) → ℝ := fun q ↦ GameTheory.hessianYY g q.1 q.2.1 j l
    let L : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) l).comp diffY
    have hcont_h : ContinuousAt entryFn (xbar, ybar) := by
      have hcont_snd : ContinuousAt
          (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
            fderiv ℝ (fderiv ℝ g) p (0, EuclideanSpace.single j (1 : ℝ))
              (0, EuclideanSpace.single l (1 : ℝ))) (xbar, ybar) :=
        (hcont2.clm_apply continuousAt_const).clm_apply continuousAt_const
      exact hcont_snd.congr (hg2_ev.mono fun p hp ↦ (hessianYY_apply_eq_sndFDeriv hp j l).symm)
    have hpXY_pt : pXY (xbar, ybar, ybar) = (xbar, ybar) := by simp [pXY]
    have hcont_comp : ContinuousAt (fun q ↦ entryFn (pXY q)) (xbar, ybar, ybar) :=
      (hpXY_pt ▸ hcont_h).tendsto.comp
        (pXY.continuous.continuousAt (x := (xbar, ybar, ybar))).tendsto
    have hcont_entry : ContinuousAt φ (xbar, ybar, ybar) :=
      hcont_comp.congr (Filter.Eventually.of_forall fun q ↦ by simp [entryFn, φ, pXY])
    have hL0 : L (xbar, ybar, ybar) = 0 := by simp [L, diffY]
    have hL_eq : ∀ q, L q = (q.2.1 - q.2.2).ofLp l := fun q ↦ by simp [L, diffY]
    exact (hasFDerivAt_continuous_mul_vanishing (φ := φ) (ψ := L) hcont_entry hL0
      L.hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦ by dsimp only [φ]; rw [hL_eq])
  exact (HasFDerivAt.fun_sum fun l _ ↦ hterm l).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ by simp [Matrix.mulVec, dotProduct])

/-- Mixed-partial transpose discrepancy witness: for `g(x, y) = x₀ y₁` on `ℝ^2 × ℝ^2`,
`hessianYX g 0 0 1 0 = 1` whereas `GameTheory.hessianXY g 0 0 1 0 = 0`, showing
`hessianYX g 0 0 ≠ GameTheory.hessianXY g 0 0`. -/
theorem hessianYX_ne_hessianXY_counterexample :
    let g : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun p ↦ p.1.ofLp 0 * p.2.ofLp 1
    ContDiff ℝ ⊤ g ∧ hessianYX g 0 0 1 0 = 1 ∧ GameTheory.hessianXY g 0 0 1 0 = 0 ∧
      hessianYX g 0 0 ≠ GameTheory.hessianXY g 0 0 := by
  let L₁ : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)
  let L₂ : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.snd ℝ _ _)
  let g : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ p.1.ofLp 0 * p.2.ofLp 1
  have hg_eq : g = fun p ↦ L₁ p * L₂ p := rfl
  have hCinf : ContDiff ℝ ⊤ g := by
    rw [hg_eq]; exact L₁.contDiff.mul L₂.contDiff
  let H := L₂.smulRight L₁ + L₁.smulRight L₂
  have hfd : fderiv ℝ g = fun p ↦ L₂ p • L₁ + L₁ p • L₂ := funext fun p ↦
    ((L₁.hasFDerivAt (x := p)).mul (L₂.hasFDerivAt (x := p))).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp [add_comm]) |>.fderiv
  have hfd2 : fderiv ℝ (fderiv ℝ g) (0, 0) = H := by
    rw [hfd]
    exact (((L₂.hasFDerivAt (x := (0, 0))).smul_const L₁).add
      ((L₁.hasFDerivAt (x := (0, 0))).smul_const L₂)).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp [H, L₁, L₂]) |>.fderiv
  have hyx10 : hessianYX g 0 0 1 0 = 1 := by
    rw [hessianYX_apply, hfd2]; simp [H, L₁, L₂]
  have hxy10 : GameTheory.hessianXY g 0 0 1 0 = 0 := by
    rw [GameTheory.hessianXY_apply, hfd2]; simp [H, L₁, L₂]
  exact ⟨hCinf, hyx10, hxy10, fun h ↦ by
    have heq := congrFun (congrFun h 1) 0
    rw [hyx10, hxy10] at heq
    exact one_ne_zero heq⟩

/-- Similarity invariance of `Dynamics.complexifiedSpectrum` between a finite-dimensional real
module `V` and a matrix space `ι → ℝ`. -/
theorem complexifiedSpectrum_conj_toLin' {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι]
    (e : V ≃ₗ[ℝ] (ι → ℝ)) (L : V →ₗ[ℝ] V) (M : Matrix ι ι ℝ)
    (hconj : e.conj L = Matrix.toLin' M) :
    Dynamics.complexifiedSpectrum L = Dynamics.complexifiedSpectrum (Matrix.toLin' M) := by
  ext z
  simp only [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly]
  rw [← hconj, LinearEquiv.charpoly_conj]

/-- Complexified spectrum of a lower block-triangular matrix `[[A₁, 0], [A₂₁, A₂₂]]`. -/
theorem mem_complexifiedSpectrum_fromBlocks_zero₁₂ {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A₁ : Matrix m m ℝ) (A₂₁ : Matrix n m ℝ) (A₂₂ : Matrix n n ℝ) (μ : ℂ) :
    μ ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' (Matrix.fromBlocks A₁ 0 A₂₁ A₂₂)) ↔
      μ ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' A₁) ∨
        μ ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' A₂₂) := by
  rw [Dynamics.complexifiedSpectrum_toLin'_fromBlocks_zero₁₂, Set.mem_union]

/-- Complexified spectrum of a block-diagonal matrix `[[A₁, 0], [0, A₂]]`. -/
theorem mem_complexifiedSpectrum_fromBlocks_zero {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A₁ : Matrix m m ℝ) (A₂ : Matrix n n ℝ) (μ : ℂ) :
    μ ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' (Matrix.fromBlocks A₁ 0 0 A₂)) ↔
      μ ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' A₁) ∨
        μ ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' A₂) :=
  mem_complexifiedSpectrum_fromBlocks_zero₁₂ A₁ 0 A₂ μ

/-- Complexified spectrum of `c • A` for `c ≠ 0`: `μ ∈ σ_ℂ(c A) ↔ ∃ ν ∈ σ_ℂ(A), μ = c * ν`. -/
theorem mem_complexifiedSpectrum_smul_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {c : ℝ} (hc : c ≠ 0) (μ : ℂ) :
    μ ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' (c • A)) ↔
      ∃ ν ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' A), μ = (c : ℂ) * ν := by
  have hlin : Matrix.toLin' (c • A) = c • Matrix.toLin' A := map_smul Matrix.toLin' c A
  rw [hlin]
  constructor
  · intro hμ
    have hshift := (Dynamics.mem_complexifiedSpectrum_id_add_smul_iff
      (c • Matrix.toLin' A) one_ne_zero (1 + μ)).mpr ⟨μ, hμ, by simp⟩
    have h1 : 1 + μ ∈ Dynamics.complexifiedSpectrum (LinearMap.id + c • Matrix.toLin' A) := by
      simpa [one_smul] using hshift
    rcases (Dynamics.mem_complexifiedSpectrum_id_add_smul_iff (Matrix.toLin' A) hc (1 + μ)).mp h1
      with ⟨ν, hν, heq⟩
    exact ⟨ν, hν, by linear_combination heq⟩
  · rintro ⟨ν, hν, rfl⟩
    have h1 : 1 + (c : ℂ) * ν ∈
        Dynamics.complexifiedSpectrum (LinearMap.id + c • Matrix.toLin' A) :=
      (Dynamics.mem_complexifiedSpectrum_id_add_smul_iff (Matrix.toLin' A) hc _).mpr ⟨ν, hν, rfl⟩
    have h2 : 1 + (c : ℂ) * ν ∈
        Dynamics.complexifiedSpectrum (LinearMap.id + (1 : ℝ) • (c • Matrix.toLin' A)) := by
      simpa [one_smul] using h1
    rcases (Dynamics.mem_complexifiedSpectrum_id_add_smul_iff
      (c • Matrix.toLin' A) one_ne_zero _).mp h2 with ⟨w, hw, heq⟩
    have hw_eq : w = (c : ℂ) * ν := by simpa using heq.symm
    rwa [← hw_eq]

/-- Complexified spectrum of `c • (1 : Matrix ι ι ℝ)`: `μ ∈ σ_ℂ(c I) ↔ Nonempty ι ∧ μ = c`. -/
theorem mem_complexifiedSpectrum_smul_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (μ : ℂ) :
    μ ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' (c • (1 : Matrix ι ι ℝ))) ↔
      Nonempty ι ∧ μ = (c : ℂ) := by
  have hdiag : (c • (1 : Matrix ι ι ℝ)) = Matrix.diagonal (fun _ : ι ↦ c) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  rw [hdiag, Dynamics.mem_complexifiedSpectrum_toLin'_diagonal_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i⟩, hi.symm⟩, fun ⟨⟨i⟩, hi⟩ ↦ ⟨i, hi.symm⟩⟩

end Papers.arxiv_2304_10317
