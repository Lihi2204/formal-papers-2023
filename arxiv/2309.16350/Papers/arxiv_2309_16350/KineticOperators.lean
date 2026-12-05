/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manfredini, Stefano Pagliarani,
   Sergio Polidoro, "Intrinsic H\"older spaces for fractional kinetic operators",
   arXiv:2309.16350, https://arxiv.org/abs/2309.16350, DOI:
   https://doi.org/10.1007/s00028-025-01062-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.KineticTransport.GalileanGroup
public import TauCeti.Analysis.ODE.GlobalSolution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Galilean Phase Space, Lie Vector Fields, and Nonlocal Kinetic Operators

Phase-space carriers, Lipschitz ODE integral curves, Lie directional derivatives along
$Z_1, \dots, Z_d$ and $Y$, the Hörmander commutator $[\partial_{v_j}, Y] = \partial_{x_j}$ with
bracket span of rank $2d + 1$, and the nonlocal kinetic operators $\mathcal{L}$, $\mathcal{L}_s$,
and $\mathcal{L}_{s,p}$ with left-translation invariance and anisotropic dilation homogeneity.

## Source correspondence

* `ManfrediniPagliaraniPolidoro_arxiv.tex` (`arXiv:2309.16350`):
  - Section 1: `\eqref{e1}` (`kineticNonlocalOp`), `\eqref{eq:Y}` (`driftFieldVec`, `YDeriv`),
    `\eqref{e1_prot}`–`\eqref{eq:kernel_prot}` (`fractionalLaplacianKernel`,
    `fractionalKineticOp`), `\eqref{eq:Z_fields}` (`velFieldVec`, `ZiDeriv`),
    `\eqref{eq:hormander}` (`hormander_bracket_span`), `\eqref{eq:commutator}`
    (`ZiDeriv_YDeriv_sub_YDeriv_ZiDeriv`), `\eqref{e1_prot-p}`–`\eqref{eq:kernel_prot-p}`
    (`nonlinearFractionalKineticOp`).
  - Section 2.1: `\eqref{eq:translation}` (`leftTranslate`), `\eqref{eq:translation_invariance}`
    (`fractionalKineticOp_leftTranslate`), `\eqref{eq:dilation}`–`\eqref{eq:dilation_invariance}`
    (`dilateFun`, `YDeriv_dilateFun`, `fractionalKineticOp_dilateFun`),
    `\eqref{eq:def_curva_integrale_campo}` (`globalSolution_driftFieldVec`,
    `globalSolution_velFieldVec`), Definition `def:intrinsic_alpha_Holder3`
    (`LieDifferentiableAt`, `lieDeriv`).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Papers.arxiv_2309_16350

open KineticTransport

/-! ### 1. Canonical Phase Space and Galilean Group Actions -/

/-- The $d$-dimensional Euclidean space $\mathbb{R}^d$ for spatial and velocity variables. -/
abbrev VecSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The $(2d + 1)$-dimensional Galilean phase space $\mathbb{R} \times \mathbb{R}^{2d}$. -/
abbrev PhaseSpace (d : ℕ) := GalileanGroup (VecSpace d)

/-- Left Galilean translation $u^{(z_1)}(z_2) = u(z_1 \circ z_2)$. -/
def leftTranslate {d : ℕ} (z₁ : PhaseSpace d) (u : PhaseSpace d → ℝ) (z₂ : PhaseSpace d) : ℝ :=
  u (z₁ * z₂)

@[simp]
theorem leftTranslate_one {d : ℕ} (u : PhaseSpace d → ℝ) :
    leftTranslate (1 : PhaseSpace d) u = u :=
  funext fun z ↦ congrArg u (one_mul z)

theorem leftTranslate_mul {d : ℕ} (z₁ z₂ : PhaseSpace d) (u : PhaseSpace d → ℝ) :
    leftTranslate z₂ (leftTranslate z₁ u) = leftTranslate (z₁ * z₂) u :=
  funext fun z ↦ congrArg u (mul_assoc z₁ z₂ z).symm

/-- Anisotropic Galilean dilation $u^{(\lambda)}(z) = u(D_\lambda^{(\theta)} z)$. -/
def dilateFun {d : ℕ} (θ lam : ℝ) (u : PhaseSpace d → ℝ) (z : PhaseSpace d) : ℝ :=
  u (GalileanGroup.dilation θ lam z)

@[simp]
theorem dilateFun_scale_one {d : ℕ} (θ : ℝ) (u : PhaseSpace d → ℝ) : dilateFun θ 1 u = u :=
  funext fun z ↦ congrArg u (GalileanGroup.dilation_scale_one θ z)

/-! ### 2. Lipschitz Vector Fields, ODE Integral Curves, and Lie Differentiability -/

/-- Lie differentiability of `u : F → ℝ` at `z` along the ODE flow of a globally Lipschitz
vector field `X : F → F` on a real Banach space `F`. -/
def LieDifferentiableAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (X : F → F) {K : ℝ≥0} (hX : LipschitzWith K X) (u : F → ℝ) (z : F) : Prop :=
  DifferentiableAt ℝ (fun τ ↦ u (ODE.globalSolution X hX z τ)) 0

/-- Lie derivative $(X u)(z) = \left.\frac{d}{d\tau} u(e^{\tau X}(z))\right|_{\tau = 0}$ along
the global ODE flow of a Lipschitz vector field `X`. -/
def lieDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (X : F → F) {K : ℝ≥0} (hX : LipschitzWith K X) (u : F → ℝ) (z : F) : ℝ :=
  deriv (fun τ ↦ u (ODE.globalSolution X hX z τ)) 0

@[simp, grind =]
theorem lieDeriv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (X : F → F) {K : ℝ≥0} (hX : LipschitzWith K X) (u : F → ℝ) (z : F) :
    lieDeriv X hX u z = deriv (fun τ ↦ u (ODE.globalSolution X hX z τ)) 0 := rfl

/-- Coordinate vector field $(1, v, 0)$ for the kinetic drift $Y = \partial_t + \langle v,
\nabla_x \rangle$. -/
def driftFieldVec (d : ℕ) (p : ℝ × VecSpace d × VecSpace d) : ℝ × VecSpace d × VecSpace d :=
  (1, p.2.2, 0)

@[simp, grind =]
theorem driftFieldVec_apply (d : ℕ) (p : ℝ × VecSpace d × VecSpace d) :
    driftFieldVec d p = (1, p.2.2, 0) := rfl

/-- Coordinate vector field $(0, 0, h)$ for $Z_h = \langle h, \nabla_v \rangle$. -/
def velFieldVec {d : ℕ} (h : VecSpace d) (_p : ℝ × VecSpace d × VecSpace d) :
    ℝ × VecSpace d × VecSpace d :=
  (0, 0, h)

@[simp, grind =]
theorem velFieldVec_apply {d : ℕ} (h : VecSpace d) (p : ℝ × VecSpace d × VecSpace d) :
    velFieldVec h p = (0, 0, h) := rfl

/-- The drift vector field `driftFieldVec d` is globally $1$-Lipschitz. -/
theorem lipschitzWith_driftFieldVec (d : ℕ) : LipschitzWith 1 (driftFieldVec d) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq]
  simp only [driftFieldVec_apply, dist_self, max_eq_right dist_nonneg, Prod.dist_eq,
    max_eq_left dist_nonneg]
  exact (le_max_right _ _).trans (le_max_right _ _)

/-- Every constant velocity vector field `velFieldVec h` is $0$-Lipschitz. -/
theorem lipschitzWith_velFieldVec {d : ℕ} (h : VecSpace d) : LipschitzWith 0 (velFieldVec h) :=
  LipschitzWith.const (0, 0, h)

private lemma hasDerivAt_expY_coord {d : ℕ} (z : PhaseSpace d) (τ : ℝ) :
    HasDerivAt (fun s ↦ GalileanGroup.equivProd (GalileanGroup.expY s z)) (1, z.v, 0) τ := by
  have ht : HasDerivAt (fun s : ℝ ↦ z.t + s) 1 τ := (hasDerivAt_id τ).const_add z.t
  have hx : HasDerivAt (fun s : ℝ ↦ z.x + s • z.v) z.v τ := by
    simpa using ((hasDerivAt_id τ).smul_const z.v).const_add z.x
  have hv : HasDerivAt (fun _ : ℝ ↦ z.v) (0 : VecSpace d) τ := hasDerivAt_const τ z.v
  exact ht.prodMk (hx.prodMk hv)

private lemma hasDerivAt_expZ_coord {d : ℕ} (h : VecSpace d) (z : PhaseSpace d) (τ : ℝ) :
    HasDerivAt (fun s ↦ GalileanGroup.equivProd (GalileanGroup.expZ h s z)) (0, 0, h) τ := by
  have ht : HasDerivAt (fun _ : ℝ ↦ z.t) (0 : ℝ) τ := hasDerivAt_const τ z.t
  have hx : HasDerivAt (fun _ : ℝ ↦ z.x) (0 : VecSpace d) τ := hasDerivAt_const τ z.x
  have hv : HasDerivAt (fun s : ℝ ↦ z.v + s • h) h τ := by
    simpa using ((hasDerivAt_id τ).smul_const h).const_add z.v
  exact ht.prodMk (hx.prodMk hv)

/-- The global ODE integral curve of `driftFieldVec d` starting at `equivProd z` agrees with
`GalileanGroup.expY`. -/
theorem globalSolution_driftFieldVec {d : ℕ} (z : PhaseSpace d) (τ : ℝ) :
    ODE.globalSolution (driftFieldVec d) (lipschitzWith_driftFieldVec d)
        (GalileanGroup.equivProd z) τ =
      GalileanGroup.equivProd (GalileanGroup.expY τ z) := by
  let γ : ℝ → ℝ × VecSpace d × VecSpace d :=
    fun s ↦ GalileanGroup.equivProd (GalileanGroup.expY s z)
  have hγ : ∀ s, HasDerivAt γ (driftFieldVec d (γ s)) s := fun s ↦ by
    simpa [γ, driftFieldVec_apply] using hasDerivAt_expY_coord z s
  have h0 : γ 0 = GalileanGroup.equivProd z := by simp [γ]
  simpa [γ, h0] using
    (congrFun (ODE.eq_globalSolution (driftFieldVec d) (lipschitzWith_driftFieldVec d) hγ) τ).symm

/-- The global ODE integral curve of `velFieldVec h` starting at `equivProd z` agrees with
`GalileanGroup.expZ h`. -/
theorem globalSolution_velFieldVec {d : ℕ} (h : VecSpace d) (z : PhaseSpace d) (τ : ℝ) :
    ODE.globalSolution (velFieldVec h) (lipschitzWith_velFieldVec h)
        (GalileanGroup.equivProd z) τ =
      GalileanGroup.equivProd (GalileanGroup.expZ h τ z) := by
  let γ : ℝ → ℝ × VecSpace d × VecSpace d :=
    fun s ↦ GalileanGroup.equivProd (GalileanGroup.expZ h s z)
  have hγ : ∀ s, HasDerivAt γ (velFieldVec h (γ s)) s := fun s ↦ by
    simpa [γ, velFieldVec_apply] using hasDerivAt_expZ_coord h z s
  have h0 : γ 0 = GalileanGroup.equivProd z := by simp [γ]
  simpa [γ, h0] using
    (congrFun (ODE.eq_globalSolution (velFieldVec h) (lipschitzWith_velFieldVec h) hγ) τ).symm

/-! ### 3. Directional Lie Derivatives on Phase Space -/

/-- Differentiability of `u` at `z` along the kinetic drift flow `expY`. -/
def YDifferentiableAt {d : ℕ} (u : PhaseSpace d → ℝ) (z : PhaseSpace d) : Prop :=
  DifferentiableAt ℝ (fun τ : ℝ ↦ u (GalileanGroup.expY τ z)) 0

/-- Lie derivative $(Y u)(z) = \left.\frac{d}{d\tau} u(e^{\tau Y}(z))\right|_{\tau = 0}$ along
$Y = \partial_t + \langle v, \nabla_x \rangle$. -/
def YDeriv {d : ℕ} (u : PhaseSpace d → ℝ) (z : PhaseSpace d) : ℝ :=
  deriv (fun τ : ℝ ↦ u (GalileanGroup.expY τ z)) 0

/-- Differentiability of `u` at `z` along the velocity directional flow `expZ h`. -/
def ZDifferentiableAt {d : ℕ} (h : VecSpace d) (u : PhaseSpace d → ℝ) (z : PhaseSpace d) : Prop :=
  DifferentiableAt ℝ (fun τ : ℝ ↦ u (GalileanGroup.expZ h τ z)) 0

/-- Lie derivative $(Z_h u)(z) = \left.\frac{d}{d\tau} u(e^{\tau Z_h}(z))\right|_{\tau = 0}$ along
$h \in \mathbb{R}^d$. -/
def ZDeriv {d : ℕ} (h : VecSpace d) (u : PhaseSpace d → ℝ) (z : PhaseSpace d) : ℝ :=
  deriv (fun τ : ℝ ↦ u (GalileanGroup.expZ h τ z)) 0

/-- Standard $i$-th canonical basis vector $e_i \in \mathbb{R}^d$. -/
def coordBasis {d : ℕ} (i : Fin d) : VecSpace d := EuclideanSpace.single i 1

@[simp, grind =]
theorem coordBasis_apply {d : ℕ} (i j : Fin d) :
    (coordBasis i).ofLp j = if j = i then 1 else 0 := by simp [coordBasis]

/-- Differentiability of `u` at `z` along the $i$-th velocity field $Z_i = \partial_{v_i}$. -/
def ZiDifferentiableAt {d : ℕ} (i : Fin d) (u : PhaseSpace d → ℝ) (z : PhaseSpace d) : Prop :=
  ZDifferentiableAt (coordBasis i) u z

/-- Primary velocity partial derivative $Z_i u(z) = \partial_{v_i} u(z)$. -/
def ZiDeriv {d : ℕ} (i : Fin d) (u : PhaseSpace d → ℝ) (z : PhaseSpace d) : ℝ :=
  ZDeriv (coordBasis i) u z

/-- Differentiability of `u` at `z` along the spatial direction $h \in \mathbb{R}^d$. -/
def XDifferentiableAt {d : ℕ} (h : VecSpace d) (u : PhaseSpace d → ℝ) (z : PhaseSpace d) : Prop :=
  DifferentiableAt ℝ (fun τ : ℝ ↦ u ⟨z.t, z.x + τ • h, z.v⟩) 0

/-- Spatial directional derivative $\langle h, \nabla_x u \rangle(z)$. -/
def XDeriv {d : ℕ} (h : VecSpace d) (u : PhaseSpace d → ℝ) (z : PhaseSpace d) : ℝ :=
  deriv (fun τ : ℝ ↦ u ⟨z.t, z.x + τ • h, z.v⟩) 0

/-- Differentiability of `u` at `z` along the $i$-th spatial coordinate $\partial_{x_i}$. -/
def XiDifferentiableAt {d : ℕ} (i : Fin d) (u : PhaseSpace d → ℝ) (z : PhaseSpace d) : Prop :=
  XDifferentiableAt (coordBasis i) u z

/-- Spatial coordinate partial derivative $\partial_{x_i} u(z)$. -/
def XiDeriv {d : ℕ} (i : Fin d) (u : PhaseSpace d → ℝ) (z : PhaseSpace d) : ℝ :=
  XDeriv (coordBasis i) u z

theorem yDifferentiableAt_iff_lieDifferentiableAt {d : ℕ} (u : PhaseSpace d → ℝ)
    (z : PhaseSpace d) :
    YDifferentiableAt u z ↔
      LieDifferentiableAt (driftFieldVec d) (lipschitzWith_driftFieldVec d)
        (u ∘ GalileanGroup.equivProd.symm) (GalileanGroup.equivProd z) := by
  simp only [YDifferentiableAt, LieDifferentiableAt, Function.comp_apply,
    globalSolution_driftFieldVec, Equiv.symm_apply_apply]

theorem yDeriv_eq_lieDeriv {d : ℕ} (u : PhaseSpace d → ℝ) (z : PhaseSpace d) :
    YDeriv u z =
      lieDeriv (driftFieldVec d) (lipschitzWith_driftFieldVec d)
        (u ∘ GalileanGroup.equivProd.symm) (GalileanGroup.equivProd z) := by
  simp only [YDeriv, lieDeriv, Function.comp_apply, globalSolution_driftFieldVec,
    Equiv.symm_apply_apply]

theorem zDifferentiableAt_iff_lieDifferentiableAt {d : ℕ} (h : VecSpace d) (u : PhaseSpace d → ℝ)
    (z : PhaseSpace d) :
    ZDifferentiableAt h u z ↔
      LieDifferentiableAt (velFieldVec h) (lipschitzWith_velFieldVec h)
        (u ∘ GalileanGroup.equivProd.symm) (GalileanGroup.equivProd z) := by
  simp only [ZDifferentiableAt, LieDifferentiableAt, Function.comp_apply,
    globalSolution_velFieldVec, Equiv.symm_apply_apply]

theorem zDeriv_eq_lieDeriv {d : ℕ} (h : VecSpace d) (u : PhaseSpace d → ℝ) (z : PhaseSpace d) :
    ZDeriv h u z =
      lieDeriv (velFieldVec h) (lipschitzWith_velFieldVec h)
        (u ∘ GalileanGroup.equivProd.symm) (GalileanGroup.equivProd z) := by
  simp only [ZDeriv, lieDeriv, Function.comp_apply, globalSolution_velFieldVec,
    Equiv.symm_apply_apply]

/-! ### 4. Linearity, Left-Translation Equivariance, and Dilation Homogeneity -/

@[simp] theorem YDeriv_const {d : ℕ} (c : ℝ) (z : PhaseSpace d) : YDeriv (fun _ ↦ c) z = 0 := by
  simp [YDeriv]

theorem YDeriv_add {d : ℕ} {u w : PhaseSpace d → ℝ} {z : PhaseSpace d}
    (hu : YDifferentiableAt u z) (hw : YDifferentiableAt w z) :
    YDeriv (u + w) z = YDeriv u z + YDeriv w z := deriv_add hu hw

theorem YDeriv_smul {d : ℕ} (c : ℝ) (u : PhaseSpace d → ℝ) (z : PhaseSpace d) :
    YDeriv (c • u) z = c * YDeriv u z := deriv_const_mul_field c

@[simp] theorem ZDeriv_const {d : ℕ} (h : VecSpace d) (c : ℝ) (z : PhaseSpace d) :
    ZDeriv h (fun _ ↦ c) z = 0 := by simp [ZDeriv]

theorem ZDeriv_add {d : ℕ} {h : VecSpace d} {u w : PhaseSpace d → ℝ} {z : PhaseSpace d}
    (hu : ZDifferentiableAt h u z) (hw : ZDifferentiableAt h w z) :
    ZDeriv h (u + w) z = ZDeriv h u z + ZDeriv h w z := deriv_add hu hw

theorem ZDeriv_smul {d : ℕ} (h : VecSpace d) (c : ℝ) (u : PhaseSpace d → ℝ) (z : PhaseSpace d) :
    ZDeriv h (c • u) z = c * ZDeriv h u z := deriv_const_mul_field c

@[simp] theorem ZiDeriv_const {d : ℕ} (i : Fin d) (c : ℝ) (z : PhaseSpace d) :
    ZiDeriv i (fun _ ↦ c) z = 0 := ZDeriv_const (coordBasis i) c z

theorem ZiDeriv_add {d : ℕ} {i : Fin d} {u w : PhaseSpace d → ℝ} {z : PhaseSpace d}
    (hu : ZiDifferentiableAt i u z) (hw : ZiDifferentiableAt i w z) :
    ZiDeriv i (u + w) z = ZiDeriv i u z + ZiDeriv i w z := ZDeriv_add hu hw

theorem ZiDeriv_smul {d : ℕ} (i : Fin d) (c : ℝ) (u : PhaseSpace d → ℝ) (z : PhaseSpace d) :
    ZiDeriv i (c • u) z = c * ZiDeriv i u z := ZDeriv_smul (coordBasis i) c u z

@[simp] theorem XiDeriv_const {d : ℕ} (i : Fin d) (c : ℝ) (z : PhaseSpace d) :
    XiDeriv i (fun _ ↦ c) z = 0 := by simp [XiDeriv, XDeriv]

theorem XiDeriv_add {d : ℕ} {i : Fin d} {u w : PhaseSpace d → ℝ} {z : PhaseSpace d}
    (hu : XiDifferentiableAt i u z) (hw : XiDifferentiableAt i w z) :
    XiDeriv i (u + w) z = XiDeriv i u z + XiDeriv i w z := deriv_add hu hw

theorem XiDeriv_smul {d : ℕ} (i : Fin d) (c : ℝ) (u : PhaseSpace d → ℝ) (z : PhaseSpace d) :
    XiDeriv i (c • u) z = c * XiDeriv i u z := deriv_const_mul_field c

/-- Left-translation equivariance $(Y u^{(z_1)})(z_2) = (Y u)(z_1 \circ z_2)$. -/
theorem YDeriv_leftTranslate {d : ℕ} (z₁ : PhaseSpace d) (u : PhaseSpace d → ℝ)
    (z₂ : PhaseSpace d) : YDeriv (leftTranslate z₁ u) z₂ = YDeriv u (z₁ * z₂) := by
  simp only [YDeriv, leftTranslate, GalileanGroup.mul_expY]

/-- Left-translation equivariance $(Z_h u^{(z_1)})(z_2) = (Z_h u)(z_1 \circ z_2)$. -/
theorem ZDeriv_leftTranslate {d : ℕ} (h : VecSpace d) (z₁ : PhaseSpace d)
    (u : PhaseSpace d → ℝ) (z₂ : PhaseSpace d) :
    ZDeriv h (leftTranslate z₁ u) z₂ = ZDeriv h u (z₁ * z₂) := by
  simp only [ZDeriv, leftTranslate, GalileanGroup.mul_expZ]

/-- Left-translation equivariance $(Z_i u^{(z_1)})(z_2) = (Z_i u)(z_1 \circ z_2)$. -/
theorem ZiDeriv_leftTranslate {d : ℕ} (i : Fin d) (z₁ : PhaseSpace d)
    (u : PhaseSpace d → ℝ) (z₂ : PhaseSpace d) :
    ZiDeriv i (leftTranslate z₁ u) z₂ = ZiDeriv i u (z₁ * z₂) :=
  ZDeriv_leftTranslate (coordBasis i) z₁ u z₂

/-- Intertwining of anisotropic dilation $D_\lambda^{(\theta)}$ with the drift flow `expY`. -/
theorem dilation_expY {d : ℕ} {θ lam : ℝ} (hlam : 0 < lam) (τ : ℝ) (z : PhaseSpace d) :
    GalileanGroup.dilation θ lam (GalileanGroup.expY τ z) =
      GalileanGroup.expY (lam ^ θ * τ) (GalileanGroup.dilation θ lam z) := by
  ext
  · simp [mul_add]
  · simp only [GalileanGroup.dilation_x, GalileanGroup.expY_x, GalileanGroup.dilation_v,
      smul_add, smul_smul]
    rw [Real.rpow_add hlam θ 1, Real.rpow_one]
    have hsc : lam ^ θ * lam * τ = lam ^ θ * τ * lam := by ring
    rw [hsc]
  · simp

/-- Intertwining of anisotropic dilation $D_\lambda^{(\theta)}$ with the velocity flow `expZ`. -/
theorem dilation_expZ {d : ℕ} (θ lam : ℝ) (h : VecSpace d) (τ : ℝ) (z : PhaseSpace d) :
    GalileanGroup.dilation θ lam (GalileanGroup.expZ h τ z) =
      GalileanGroup.expZ h (lam * τ) (GalileanGroup.dilation θ lam z) := by
  ext <;> simp [smul_add, smul_smul]

/-- Degree-$\theta$ dilation homogeneity $(Y u^{(\lambda)})(z) = \lambda^\theta (Y u)(D_\lambda z)$
for $\lambda > 0$. -/
theorem YDeriv_dilateFun {d : ℕ} {θ lam : ℝ} (hlam : 0 < lam) (u : PhaseSpace d → ℝ)
    (z : PhaseSpace d) :
    YDeriv (dilateFun θ lam u) z = lam ^ θ * YDeriv u (GalileanGroup.dilation θ lam z) := by
  have hfun : (fun τ : ℝ ↦ dilateFun θ lam u (GalileanGroup.expY τ z)) =
      fun τ ↦ u (GalileanGroup.expY (lam ^ θ * τ) (GalileanGroup.dilation θ lam z)) := by
    ext τ; simp [dilateFun, dilation_expY hlam]
  rw [YDeriv, YDeriv, hfun]
  simpa [smul_eq_mul] using
    (deriv_comp_mul_left (c := lam ^ θ)
      (f := fun s ↦ u (GalileanGroup.expY s (GalileanGroup.dilation θ lam z))) (x := 0))

/-- Degree-$1$ dilation homogeneity $(Z_h u^{(\lambda)})(z) = \lambda (Z_h u)(D_\lambda z)$. -/
theorem ZDeriv_dilateFun {d : ℕ} (θ lam : ℝ) (h : VecSpace d) (u : PhaseSpace d → ℝ)
    (z : PhaseSpace d) :
    ZDeriv h (dilateFun θ lam u) z = lam * ZDeriv h u (GalileanGroup.dilation θ lam z) := by
  have hfun : (fun τ : ℝ ↦ dilateFun θ lam u (GalileanGroup.expZ h τ z)) =
      fun τ ↦ u (GalileanGroup.expZ h (lam * τ) (GalileanGroup.dilation θ lam z)) := by
    ext τ; simp [dilateFun, dilation_expZ]
  rw [ZDeriv, ZDeriv, hfun]
  simpa [smul_eq_mul] using
    (deriv_comp_mul_left (c := lam)
      (f := fun s ↦ u (GalileanGroup.expZ h s (GalileanGroup.dilation θ lam z))) (x := 0))

/-! ### 5. Hörmander Commutator Identity and Bracket Span of Rank $2d + 1$ -/

private lemma YDeriv_eq_fderiv {d : ℕ} {U : ℝ × VecSpace d × VecSpace d → ℝ}
    (hU : Differentiable ℝ U) (z : PhaseSpace d) :
    YDeriv (U ∘ GalileanGroup.equivProd) z =
      fderiv ℝ U (GalileanGroup.equivProd z) (1, z.v, 0) := by
  have hd := (hU _).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_expY_coord z 0)
  simp only [GalileanGroup.expY_zero] at hd
  exact hd.deriv

private lemma ZiDeriv_eq_fderiv {d : ℕ} (j : Fin d) {U : ℝ × VecSpace d × VecSpace d → ℝ}
    (hU : Differentiable ℝ U) (z : PhaseSpace d) :
    ZiDeriv j (U ∘ GalileanGroup.equivProd) z =
      fderiv ℝ U (GalileanGroup.equivProd z) (0, 0, coordBasis j) := by
  have hd := (hU _).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_expZ_coord (coordBasis j) z 0)
  simp only [GalileanGroup.expZ_zero] at hd
  exact hd.deriv

private lemma XiDeriv_eq_fderiv {d : ℕ} (j : Fin d) {U : ℝ × VecSpace d × VecSpace d → ℝ}
    (hU : Differentiable ℝ U) (z : PhaseSpace d) :
    XiDeriv j (U ∘ GalileanGroup.equivProd) z =
      fderiv ℝ U (GalileanGroup.equivProd z) (0, coordBasis j, 0) := by
  have hcoord : HasDerivAt (fun s : ℝ ↦ (z.t, z.x + s • coordBasis j, z.v))
      (0, coordBasis j, 0) 0 := by
    have ht : HasDerivAt (fun _ : ℝ ↦ z.t) (0 : ℝ) 0 := hasDerivAt_const 0 z.t
    have hx : HasDerivAt (fun s : ℝ ↦ z.x + s • coordBasis j) (coordBasis j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (coordBasis j)).const_add z.x
    have hv : HasDerivAt (fun _ : ℝ ↦ z.v) (0 : VecSpace d) 0 := hasDerivAt_const 0 z.v
    exact ht.prodMk (hx.prodMk hv)
  have hd := (hU _).hasFDerivAt.comp_hasDerivAt 0 hcoord
  simp only [zero_smul, add_zero] at hd
  exact hd.deriv

/-- The Hörmander commutator identity $[Z_j, Y] u(z) = \partial_{x_j} u(z)$ for any $C^2$ function
`u` on phase space. -/
theorem ZiDeriv_YDeriv_sub_YDeriv_ZiDeriv {d : ℕ} (j : Fin d) {u : PhaseSpace d → ℝ}
    (hu : ContDiff ℝ 2 (u ∘ GalileanGroup.equivProd.symm)) (z : PhaseSpace d) :
    ZiDeriv j (YDeriv u) z - YDeriv (ZiDeriv j u) z = XiDeriv j u z := by
  let U := u ∘ GalileanGroup.equivProd.symm
  have huU : u = U ∘ GalileanGroup.equivProd := by ext w; simp [U]
  rw [huU]
  have hU1 : Differentiable ℝ U := hu.differentiable (by decide)
  have hUf : Differentiable ℝ (fderiv ℝ U) :=
    (hu.fderiv_right (m := 1) le_rfl).differentiable (by decide)
  let p := GalileanGroup.equivProd z
  have hZY : ZiDeriv j (YDeriv (U ∘ GalileanGroup.equivProd)) z =
      fderiv ℝ (fderiv ℝ U) p (0, 0, coordBasis j) (1, z.v, 0) +
        fderiv ℝ U p (0, coordBasis j, 0) := by
    have hfun :
        (fun s : ℝ ↦ YDeriv (U ∘ GalileanGroup.equivProd)
          (GalileanGroup.expZ (coordBasis j) s z)) =
        fun s : ℝ ↦
          fderiv ℝ U (GalileanGroup.equivProd (GalileanGroup.expZ (coordBasis j) s z))
            (1, z.v + s • coordBasis j, 0) := by
      ext s; rw [YDeriv_eq_fderiv hU1]; rfl
    have hL := (hUf _).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_expZ_coord (coordBasis j) z 0)
    simp only [GalileanGroup.expZ_zero] at hL
    have hw : HasDerivAt (fun s : ℝ ↦ ((1 : ℝ), z.v + s • coordBasis j, (0 : VecSpace d)))
        (0, coordBasis j, 0) 0 := by
      have ht : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 0 := hasDerivAt_const 0 1
      have hx : HasDerivAt (fun s : ℝ ↦ z.v + s • coordBasis j) (coordBasis j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (coordBasis j)).const_add z.v
      have hv : HasDerivAt (fun _ : ℝ ↦ (0 : VecSpace d)) 0 0 := hasDerivAt_const 0 0
      exact ht.prodMk (hx.prodMk hv)
    have hpair := hL.clm_apply hw
    rw [ZiDeriv, ZDeriv, hfun]
    simpa [p] using hpair.deriv
  have hYZ : YDeriv (ZiDeriv j (U ∘ GalileanGroup.equivProd)) z =
      fderiv ℝ (fderiv ℝ U) p (1, z.v, 0) (0, 0, coordBasis j) := by
    have hfun :
        (fun s : ℝ ↦ ZiDeriv j (U ∘ GalileanGroup.equivProd) (GalileanGroup.expY s z)) =
        fun s : ℝ ↦
          fderiv ℝ U (GalileanGroup.equivProd (GalileanGroup.expY s z)) (0, 0, coordBasis j) := by
      ext s; rw [ZiDeriv_eq_fderiv j hU1]
    have hL := (hUf _).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_expY_coord z 0)
    simp only [GalileanGroup.expY_zero] at hL
    have hpair := hL.clm_apply (hasDerivAt_const 0 ((0 : ℝ), (0 : VecSpace d), coordBasis j))
    rw [YDeriv, hfun]
    simpa [p] using hpair.deriv
  have hsymm : fderiv ℝ (fderiv ℝ U) p (0, 0, coordBasis j) (1, z.v, 0) =
      fderiv ℝ (fderiv ℝ U) p (1, z.v, 0) (0, 0, coordBasis j) :=
    (hu.contDiffAt (x := p)).isSymmSndFDerivAt (by simp) |>.eq _ _
  rw [hZY, hYZ, hsymm, XiDeriv_eq_fderiv j hU1]
  ring

/-- The commutator vector field $[Z_j, Y] = \partial_{x_j}$ on $\mathbb{R} \times \mathbb{R}^{2d}$.
-/
def commFieldVec {d : ℕ} (j : Fin d) (_p : ℝ × VecSpace d × VecSpace d) :
    ℝ × VecSpace d × VecSpace d := (0, coordBasis j, 0)

@[simp, grind =]
theorem commFieldVec_apply {d : ℕ} (j : Fin d) (p : ℝ × VecSpace d × VecSpace d) :
    commFieldVec j p = (0, coordBasis j, 0) := rfl

/-- Vector-field Lie bracket identity $DY(p)[Z_j(p)] - DZ_j(p)[Y(p)] = [Z_j, Y](p)$. -/
theorem fderiv_lieBracket_vel_drift {d : ℕ} (j : Fin d) (p : ℝ × VecSpace d × VecSpace d) :
    fderiv ℝ (driftFieldVec d) p (velFieldVec (coordBasis j) p) -
      fderiv ℝ (velFieldVec (coordBasis j)) p (driftFieldVec d p) = commFieldVec j p := by
  let projV : (ℝ × VecSpace d × VecSpace d) →L[ℝ] VecSpace d :=
    (ContinuousLinearMap.snd ℝ (VecSpace d) (VecSpace d)).comp
      (ContinuousLinearMap.snd ℝ ℝ (VecSpace d × VecSpace d))
  have hY : HasFDerivAt (driftFieldVec d)
      ((0 : (ℝ × VecSpace d × VecSpace d) →L[ℝ] ℝ).prod
        (projV.prod (0 : (ℝ × VecSpace d × VecSpace d) →L[ℝ] VecSpace d))) p := by
    have ht : HasFDerivAt (fun _ : ℝ × VecSpace d × VecSpace d ↦ (1 : ℝ)) 0 p :=
      hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) p
    have hx : HasFDerivAt (fun q : ℝ × VecSpace d × VecSpace d ↦ q.2.2) projV p :=
      projV.hasFDerivAt
    have hv : HasFDerivAt (fun _ : ℝ × VecSpace d × VecSpace d ↦ (0 : VecSpace d)) 0 p :=
      hasFDerivAt_const (𝕜 := ℝ) (0 : VecSpace d) p
    exact ht.prodMk (hx.prodMk hv)
  have hZ : HasFDerivAt (velFieldVec (coordBasis j)) 0 p :=
    hasFDerivAt_const (𝕜 := ℝ) ((0 : ℝ), (0 : VecSpace d), coordBasis j) p
  rw [hY.fderiv, hZ.fderiv]
  simp [projV, velFieldVec_apply, commFieldVec_apply]

/-- Hörmander bracket-generating condition: at every $p \in \mathbb{R} \times \mathbb{R}^{2d}$,
the $2d + 1$ fields $\{Z_1, \dots, Z_d, Y, [Z_1, Y], \dots, [Z_d, Y]\}$ span $\mathbb{R} \times
\mathbb{R}^d \times \mathbb{R}^d$. -/
theorem hormander_bracket_span (d : ℕ) (p : ℝ × VecSpace d × VecSpace d) :
    Submodule.span ℝ
      (Set.range (fun j : Fin d ↦ velFieldVec (coordBasis j) p) ∪
        {driftFieldVec d p} ∪
        Set.range (fun j : Fin d ↦ commFieldVec j p)) = ⊤ := by
  let S : Set (ℝ × VecSpace d × VecSpace d) :=
    Set.range (fun j : Fin d ↦ velFieldVec (coordBasis j) p) ∪
      {driftFieldVec d p} ∪
      Set.range (fun j : Fin d ↦ commFieldVec j p)
  have hcoord : ∀ w : VecSpace d, ∑ j : Fin d, w.ofLp j • coordBasis j = w := fun w ↦ by
    simpa [coordBasis] using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w
  have hv_mem : ∀ w : VecSpace d, ((0 : ℝ), (0 : VecSpace d), w) ∈ Submodule.span ℝ S :=
    fun w ↦ by
      have hsum : ∀ s : Finset (Fin d),
          ∑ j ∈ s, w.ofLp j • velFieldVec (coordBasis j) p =
            (0, 0, ∑ j ∈ s, w.ofLp j • coordBasis j) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
          simp only [velFieldVec_apply, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
      rw [← hcoord w, ← hsum Finset.univ]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inl ⟨j, rfl⟩)))
  have hx_mem : ∀ w : VecSpace d, ((0 : ℝ), w, (0 : VecSpace d)) ∈ Submodule.span ℝ S :=
    fun w ↦ by
      have hsum : ∀ s : Finset (Fin d),
          ∑ j ∈ s, w.ofLp j • commFieldVec j p =
            (0, ∑ j ∈ s, w.ofLp j • coordBasis j, 0) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
          simp only [commFieldVec_apply, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
      rw [← hcoord w, ← hsum Finset.univ]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨j, rfl⟩))
  have ht_unit : ((1 : ℝ), (0 : VecSpace d), (0 : VecSpace d)) ∈ Submodule.span ℝ S := by
    have hY : driftFieldVec d p ∈ Submodule.span ℝ S :=
      Submodule.subset_span (Or.inl (Or.inr rfl))
    have hsub := Submodule.sub_mem _ hY (hx_mem p.2.2)
    have heq : driftFieldVec d p - ((0 : ℝ), p.2.2, (0 : VecSpace d)) = (1, 0, 0) := by
      ext <;> simp
    rwa [heq] at hsub
  rw [eq_top_iff]
  rintro ⟨qt, qx, qv⟩ _
  have ht : (qt, (0 : VecSpace d), (0 : VecSpace d)) ∈ Submodule.span ℝ S := by
    have hsmul := Submodule.smul_mem _ qt ht_unit
    have heq : qt • ((1 : ℝ), (0 : VecSpace d), (0 : VecSpace d)) = (qt, 0, 0) := by
      ext <;> simp
    rwa [heq] at hsmul
  have hsum := Submodule.add_mem _ (Submodule.add_mem _ ht (hx_mem qx)) (hv_mem qv)
  have heq : ((qt, (0 : VecSpace d), (0 : VecSpace d)) + (0, qx, 0)) + (0, 0, qv) =
      (qt, qx, qv) := by ext <;> simp
  rwa [heq] at hsum

/-! ### 6. Nonlocal Kinetic Operators and Invariance Properties -/

/-- General linear nonlocal kinetic operator
$(\mathcal{L} u)(t, x, v) = \int_{\mathbb{R}^d} K(t, x, v, v')(u(t, x, v') - u(t, x, v))\,dv' +
(Y u)(t, x, v)$. -/
def kineticNonlocalOp {d : ℕ} (K : PhaseSpace d → VecSpace d → ℝ)
    (u : PhaseSpace d → ℝ) (z : PhaseSpace d) : ℝ :=
  (∫ v' : VecSpace d, K z v' * (u ⟨z.t, z.x, v'⟩ - u z)) + YDeriv u z

/-- Fractional Laplacian kernel $K_{d,s,c}(z, v') = c / |v - v'|^{d + 2s}$ in velocity. -/
def fractionalLaplacianKernel (d : ℕ) (s c : ℝ) (z : PhaseSpace d) (v' : VecSpace d) : ℝ :=
  c / ‖z.v - v'‖ ^ ((d : ℝ) + 2 * s)

/-- Fractional kinetic Fokker–Planck operator $\mathcal{L}_s = (-\Delta_v)^s + Y$. -/
def fractionalKineticOp (d : ℕ) (s c : ℝ) : (PhaseSpace d → ℝ) → PhaseSpace d → ℝ :=
  kineticNonlocalOp (fractionalLaplacianKernel d s c)

@[simp, grind =] theorem fractionalKineticOp_apply (d : ℕ) (s c : ℝ) (u : PhaseSpace d → ℝ)
    (z : PhaseSpace d) :
    fractionalKineticOp d s c u z =
      (∫ v' : VecSpace d,
        (c / ‖z.v - v'‖ ^ ((d : ℝ) + 2 * s)) * (u ⟨z.t, z.x, v'⟩ - u z)) + YDeriv u z := rfl

/-- Nonlinear fractional $p$-Laplacian kinetic operator $\mathcal{L}_{s,p} = (-\Delta_v)_p^s + Y$.
-/
def nonlinearFractionalKineticOp (d : ℕ) (s p c : ℝ)
    (u : PhaseSpace d → ℝ) (z : PhaseSpace d) : ℝ :=
  (∫ v' : VecSpace d,
    (c / ‖z.v - v'‖ ^ ((d : ℝ) + p * s)) *
      |u z - u ⟨z.t, z.x, v'⟩| ^ (p - 2) * (u z - u ⟨z.t, z.x, v'⟩)) + YDeriv u z

/-- Left-translation invariance $(\mathcal{L}_s u^{(z_1)})(z_2) = (\mathcal{L}_s u)(z_1 \circ
z_2)$ of the fractional kinetic operator $\mathcal{L}_s$. -/
theorem fractionalKineticOp_leftTranslate (d : ℕ) (s c : ℝ)
    (z₁ : PhaseSpace d) (u : PhaseSpace d → ℝ) (z₂ : PhaseSpace d) :
    fractionalKineticOp d s c (leftTranslate z₁ u) z₂ =
      fractionalKineticOp d s c u (z₁ * z₂) := by
  let g : VecSpace d → ℝ := fun w ↦
    (c / ‖(z₁ * z₂).v - w‖ ^ ((d : ℝ) + 2 * s)) * (u ⟨(z₁ * z₂).t, (z₁ * z₂).x, w⟩ - u (z₁ * z₂))
  have hint :
      (∫ v' : VecSpace d, (c / ‖z₂.v - v'‖ ^ ((d : ℝ) + 2 * s)) *
        (leftTranslate z₁ u ⟨z₂.t, z₂.x, v'⟩ - leftTranslate z₁ u z₂)) =
      ∫ w : VecSpace d, g w := by
    have hfun :
        (fun v' : VecSpace d ↦ (c / ‖z₂.v - v'‖ ^ ((d : ℝ) + 2 * s)) *
          (leftTranslate z₁ u ⟨z₂.t, z₂.x, v'⟩ - leftTranslate z₁ u z₂)) =
        fun v' : VecSpace d ↦ g (z₁.v + v') := by
      ext v'
      have hv : z₂.v - v' = (z₁ * z₂).v - (z₁.v + v') := by simp only [GalileanGroup.mul_v]; abel
      have hz : z₁ * (⟨z₂.t, z₂.x, v'⟩ : PhaseSpace d) =
          ⟨(z₁ * z₂).t, (z₁ * z₂).x, z₁.v + v'⟩ := by ext <;> simp
      simp only [g, leftTranslate, hv, hz]
    rw [hfun, integral_add_left_eq_self g z₁.v]
  simp only [fractionalKineticOp_apply, hint, YDeriv_leftTranslate, g]

/-- Degree-$2s$ anisotropic dilation homogeneity $(\mathcal{L}_s u^{(\lambda)})(z) =
\lambda^{2s} (\mathcal{L}_s u)(D_\lambda^{(2s)} z)$ for $\lambda > 0$. -/
theorem fractionalKineticOp_dilateFun (d : ℕ) {s lam : ℝ} (hlam : 0 < lam) (c : ℝ)
    (u : PhaseSpace d → ℝ) (z : PhaseSpace d) :
    fractionalKineticOp d s c (dilateFun (2 * s) lam u) z =
      lam ^ (2 * s) * fractionalKineticOp d s c u (GalileanGroup.dilation (2 * s) lam z) := by
  let z' := GalileanGroup.dilation (2 * s) lam z
  let h : VecSpace d → ℝ := fun w ↦
    (c / ‖z'.v - w‖ ^ ((d : ℝ) + 2 * s)) * (u ⟨z'.t, z'.x, w⟩ - u z')
  have hpow_ne : lam ^ ((d : ℝ) + 2 * s) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  have hint_eq :
      (∫ v' : VecSpace d, (c / ‖z.v - v'‖ ^ ((d : ℝ) + 2 * s)) *
        (dilateFun (2 * s) lam u ⟨z.t, z.x, v'⟩ - dilateFun (2 * s) lam u z)) =
      lam ^ ((d : ℝ) + 2 * s) * ∫ v' : VecSpace d, h (lam • v') := by
    rw [← integral_const_mul]
    congr 1 with v'
    have hnorm : ‖z'.v - lam • v'‖ = lam * ‖z.v - v'‖ := by
      have hv : z'.v - lam • v' = lam • (z.v - v') := by simp [z', smul_sub]
      rw [hv, norm_smul, Real.norm_of_nonneg hlam.le]
    have hrpow : ‖z'.v - lam • v'‖ ^ ((d : ℝ) + 2 * s) =
        lam ^ ((d : ℝ) + 2 * s) * ‖z.v - v'‖ ^ ((d : ℝ) + 2 * s) := by
      rw [hnorm, Real.mul_rpow hlam.le (norm_nonneg _)]
    have hpt : GalileanGroup.dilation (2 * s) lam ⟨z.t, z.x, v'⟩ =
        ⟨z'.t, z'.x, lam • v'⟩ := by ext <;> simp [z']
    simp only [h, dilateFun, hpt, hrpow, z']
    field_simp [hpow_ne]
  have hscale :
      lam ^ ((d : ℝ) + 2 * s) * ∫ v' : VecSpace d, h (lam • v') =
        lam ^ (2 * s) * ∫ w : VecSpace d, h w := by
    rw [volume.integral_comp_smul_of_nonneg h lam (hR := hlam.le), finrank_euclideanSpace_fin,
      smul_eq_mul, ← mul_assoc]
    congr 1
    rw [← Real.rpow_natCast lam d, Real.rpow_add hlam, mul_right_comm,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hlam (d : ℝ)).ne', one_mul]
  simp only [fractionalKineticOp_apply, hint_eq, hscale, YDeriv_dilateFun hlam, z', h]
  ring

end Papers.arxiv_2309_16350
