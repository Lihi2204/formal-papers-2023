/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manfredini, Stefano Pagliarani,
   Sergio Polidoro, "Intrinsic H\"older spaces for fractional kinetic operators",
   arXiv:2309.16350 (v2), https://arxiv.org/abs/2309.16350, DOI:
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
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import PaperLib.Analysis.FractionalPLaplacian.Basic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Galilean Phase Space, Lie Vector Fields, and Nonlocal Kinetic Operators

Phase-space carriers, Lipschitz ODE integral curves, Lie directional derivatives along
$Z_1, \dots, Z_d$ and $Y$, the Hörmander commutator $[\partial_{v_j}, Y] = \partial_{x_j}$ with
bracket span of rank $2d + 1$, and the Cauchy principal value nonlocal kinetic operators
$\mathcal{L}$, $\mathcal{L}_s$, and $\mathcal{L}_{s,p}$ with left-translation invariance,
anisotropic dilation homogeneity, convergence on $C^2$-in-velocity bounded functions, and a
non-Bochner-integrable witness (`exists_fractionalKineticOp_pv_nonintegrable`).

## Source correspondence

* `ManfrediniPagliaraniPolidoro_arxiv.tex` (`arXiv:2309.16350v2`):
  - Section 1: Eq. (1) (`pvVelocityIntegral`, `kineticNonlocalOp`), Eq. (2)
    (`driftFieldVec`, `YDeriv`), Eqs. (3)–(4)
    (`fractionalLaplacianKernel`, `fractionalKineticOp`), Eq. (5) (`velFieldVec`,
    `ZiDeriv`), Eq. (6) (`hormander_bracket_span`), Eq. (7)
    (`ZiDeriv_YDeriv_sub_YDeriv_ZiDeriv`), Eqs. (8)–(9)
    (`nonlinearFractionalKineticOp`).
  - Section 2.1: Eq. (10) (`leftTranslate`), Eq. (11)
    (`fractionalKineticOp_leftTranslate`), Eqs. (14)–(15)
    (`dilateFun`, `YDeriv_dilateFun`, `fractionalKineticOp_dilateFun`),
    Eq. (23) (`globalSolution_driftFieldVec`,
    `globalSolution_velFieldVec`), Definition 1 (`def:intrinsic_alpha_Holder3`)
    (`LieDifferentiableAt`, `lieDeriv`).
-/

public section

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

theorem leftTranslate_apply {d : ℕ} (z₁ : PhaseSpace d) (u : PhaseSpace d → ℝ)
    (z₂ : PhaseSpace d) : leftTranslate z₁ u z₂ = u (z₁ * z₂) := by rfl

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

theorem dilateFun_apply {d : ℕ} (θ lam : ℝ) (u : PhaseSpace d → ℝ) (z : PhaseSpace d) :
    dilateFun θ lam u z = u (GalileanGroup.dilation θ lam z) := by rfl

@[simp]
theorem dilateFun_scale_one {d : ℕ} (θ : ℝ) (u : PhaseSpace d → ℝ) : dilateFun θ 1 u = u :=
  funext fun z ↦ congrArg u (GalileanGroup.dilation_scale_one θ z)

/-! ### 2. Lipschitz Vector Fields, ODE Integral Curves, and Lie Differentiability -/

/-- Lie differentiability of `u : F → ℝ` at `z` along the ODE flow of a globally Lipschitz
vector field `X : F → F` on a real Banach space `F`. -/
def LieDifferentiableAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (X : F → F) {K : ℝ≥0} (hX : LipschitzWith K X) (u : F → ℝ) (z : F) : Prop :=
  DifferentiableAt ℝ (fun τ ↦ u (ODE.globalSolution X hX z τ)) 0

theorem lieDifferentiableAt_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (X : F → F) {K : ℝ≥0} (hX : LipschitzWith K X) (u : F → ℝ) (z : F) :
    LieDifferentiableAt X hX u z ↔
      DifferentiableAt ℝ (fun τ ↦ u (ODE.globalSolution X hX z τ)) 0 := by rfl

/-- Lie derivative $(X u)(z) = \left.\frac{d}{d\tau} u(e^{\tau X}(z))\right|_{\tau = 0}$ along
the global ODE flow of a Lipschitz vector field `X`. -/
def lieDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (X : F → F) {K : ℝ≥0} (hX : LipschitzWith K X) (u : F → ℝ) (z : F) : ℝ :=
  deriv (fun τ ↦ u (ODE.globalSolution X hX z τ)) 0

@[simp, grind =]
theorem lieDeriv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (X : F → F) {K : ℝ≥0} (hX : LipschitzWith K X) (u : F → ℝ) (z : F) :
    lieDeriv X hX u z = deriv (fun τ ↦ u (ODE.globalSolution X hX z τ)) 0 := by rfl

/-- Coordinate vector field $(1, v, 0)$ for the kinetic drift $Y = \partial_t + \langle v,
\nabla_x \rangle$. -/
def driftFieldVec (d : ℕ) (p : ℝ × VecSpace d × VecSpace d) : ℝ × VecSpace d × VecSpace d :=
  (1, p.2.2, 0)

@[simp, grind =]
theorem driftFieldVec_apply (d : ℕ) (p : ℝ × VecSpace d × VecSpace d) :
    driftFieldVec d p = (1, p.2.2, 0) := by rfl

/-- Coordinate vector field $(0, 0, h)$ for $Z_h = \langle h, \nabla_v \rangle$. -/
def velFieldVec {d : ℕ} (h : VecSpace d) (_p : ℝ × VecSpace d × VecSpace d) :
    ℝ × VecSpace d × VecSpace d :=
  (0, 0, h)

@[simp, grind =]
theorem velFieldVec_apply {d : ℕ} (h : VecSpace d) (p : ℝ × VecSpace d × VecSpace d) :
    velFieldVec h p = (0, 0, h) := by rfl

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
@[expose] def YDifferentiableAt {d : ℕ} (u : PhaseSpace d → ℝ) (z : PhaseSpace d) : Prop :=
  DifferentiableAt ℝ (fun τ : ℝ ↦ u (GalileanGroup.expY τ z)) 0

/-- Lie derivative $(Y u)(z) = \left.\frac{d}{d\tau} u(e^{\tau Y}(z))\right|_{\tau = 0}$ along
$Y = \partial_t + \langle v, \nabla_x \rangle$. -/
@[expose] def YDeriv {d : ℕ} (u : PhaseSpace d → ℝ) (z : PhaseSpace d) : ℝ :=
  deriv (fun τ : ℝ ↦ u (GalileanGroup.expY τ z)) 0

/-- Differentiability of `u` at `z` along the velocity directional flow `expZ h`. -/
@[expose] def ZDifferentiableAt {d : ℕ} (h : VecSpace d) (u : PhaseSpace d → ℝ)
    (z : PhaseSpace d) : Prop :=
  DifferentiableAt ℝ (fun τ : ℝ ↦ u (GalileanGroup.expZ h τ z)) 0

/-- Lie derivative $(Z_h u)(z) = \left.\frac{d}{d\tau} u(e^{\tau Z_h}(z))\right|_{\tau = 0}$ along
$h \in \mathbb{R}^d$. -/
@[expose] def ZDeriv {d : ℕ} (h : VecSpace d) (u : PhaseSpace d → ℝ) (z : PhaseSpace d) : ℝ :=
  deriv (fun τ : ℝ ↦ u (GalileanGroup.expZ h τ z)) 0

/-- Standard $i$-th canonical basis vector $e_i \in \mathbb{R}^d$. -/
@[expose] def coordBasis {d : ℕ} (i : Fin d) : VecSpace d := EuclideanSpace.single i 1

@[simp, grind =]
theorem coordBasis_apply {d : ℕ} (i j : Fin d) :
    (coordBasis i).ofLp j = if j = i then 1 else 0 := by simp [coordBasis]

/-- Differentiability of `u` at `z` along the $i$-th velocity field $Z_i = \partial_{v_i}$. -/
@[expose] def ZiDifferentiableAt {d : ℕ} (i : Fin d) (u : PhaseSpace d → ℝ)
    (z : PhaseSpace d) : Prop :=
  ZDifferentiableAt (coordBasis i) u z

/-- Primary velocity partial derivative $Z_i u(z) = \partial_{v_i} u(z)$. -/
@[expose] def ZiDeriv {d : ℕ} (i : Fin d) (u : PhaseSpace d → ℝ) (z : PhaseSpace d) : ℝ :=
  ZDeriv (coordBasis i) u z

/-- Differentiability of `u` at `z` along the spatial direction $h \in \mathbb{R}^d$. -/
@[expose] def XDifferentiableAt {d : ℕ} (h : VecSpace d) (u : PhaseSpace d → ℝ)
    (z : PhaseSpace d) : Prop :=
  DifferentiableAt ℝ (fun τ : ℝ ↦ u ⟨z.t, z.x + τ • h, z.v⟩) 0

/-- Spatial directional derivative $\langle h, \nabla_x u \rangle(z)$. -/
@[expose] def XDeriv {d : ℕ} (h : VecSpace d) (u : PhaseSpace d → ℝ) (z : PhaseSpace d) : ℝ :=
  deriv (fun τ : ℝ ↦ u ⟨z.t, z.x + τ • h, z.v⟩) 0

/-- Differentiability of `u` at `z` along the $i$-th spatial coordinate $\partial_{x_i}$. -/
@[expose] def XiDifferentiableAt {d : ℕ} (i : Fin d) (u : PhaseSpace d → ℝ)
    (z : PhaseSpace d) : Prop :=
  XDifferentiableAt (coordBasis i) u z

/-- Spatial coordinate partial derivative $\partial_{x_i} u(z)$. -/
@[expose] def XiDeriv {d : ℕ} (i : Fin d) (u : PhaseSpace d → ℝ) (z : PhaseSpace d) : ℝ :=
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
    commFieldVec j p = (0, coordBasis j, 0) := by rfl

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

/-! ### 6. Nonlocal Kinetic Operators (Cauchy Principal Value) and Invariance Properties -/

/-- Cauchy principal value convergence along velocity spheres `(Metric.ball v ε)ᶜ` as `ε → 0⁺`. -/
def HasPVVelocityIntegral {d : ℕ} (v : VecSpace d) (f : VecSpace d → ℝ) (L : ℝ) : Prop :=
  Filter.Tendsto (fun ε : ℝ ↦ ∫ v' in (Metric.ball v ε)ᶜ, f v')
    (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds L)

theorem hasPVVelocityIntegral_iff {d : ℕ} (v : VecSpace d) (f : VecSpace d → ℝ) (L : ℝ) :
    HasPVVelocityIntegral v f L ↔
      Filter.Tendsto (fun ε : ℝ ↦ ∫ v' in (Metric.ball v ε)ᶜ, f v')
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds L) := by rfl

/-- Cauchy principal value velocity integral
$\mathrm{P.V.}\int_{\mathbb{R}^d} f(v')\,dv' = \lim_{\varepsilon \to 0^+}
\int_{\|v - v'\| \ge \varepsilon} f(v')\,dv'$. -/
def pvVelocityIntegral {d : ℕ} (v : VecSpace d) (f : VecSpace d → ℝ) : ℝ := by
  classical
  exact if h : ∃ L : ℝ, HasPVVelocityIntegral v f L then Classical.choose h else 0

theorem pvVelocityIntegral_eq_of_tendsto {d : ℕ} {v : VecSpace d} {f : VecSpace d → ℝ} {L : ℝ}
    (h : HasPVVelocityIntegral v f L) : pvVelocityIntegral v f = L := by
  classical
  unfold pvVelocityIntegral
  split_ifs with hex
  · exact tendsto_nhds_unique (Classical.choose_spec hex) h
  · exact absurd ⟨L, h⟩ hex

theorem pvVelocityIntegral_eq_zero_of_not_exists {d : ℕ} {v : VecSpace d} {f : VecSpace d → ℝ}
    (h : ¬ ∃ L : ℝ, HasPVVelocityIntegral v f L) : pvVelocityIntegral v f = 0 := by
  classical
  simp [pvVelocityIntegral, h]

private lemma pvVelocityIntegral_congr_trunc {d₁ d₂ : ℕ}
    {v₁ : VecSpace d₁} {f₁ : VecSpace d₁ → ℝ}
    {v₂ : VecSpace d₂} {f₂ : VecSpace d₂ → ℝ}
    (htrunc : ∀ ε : ℝ,
      (∫ v' in (Metric.ball v₁ ε)ᶜ, f₁ v') = ∫ w in (Metric.ball v₂ ε)ᶜ, f₂ w) :
    pvVelocityIntegral v₁ f₁ = pvVelocityIntegral v₂ f₂ := by
  have hiff : (∃ L : ℝ, HasPVVelocityIntegral v₁ f₁ L) ↔
      ∃ L : ℝ, HasPVVelocityIntegral v₂ f₂ L := by
    simp only [HasPVVelocityIntegral, htrunc]
  by_cases hex : ∃ L : ℝ, HasPVVelocityIntegral v₁ f₁ L
  · obtain ⟨L, hL⟩ := hex
    have hL₂ : HasPVVelocityIntegral v₂ f₂ L := by
      simpa only [HasPVVelocityIntegral, htrunc] using hL
    rw [pvVelocityIntegral_eq_of_tendsto hL, pvVelocityIntegral_eq_of_tendsto hL₂]
  · rw [pvVelocityIntegral_eq_zero_of_not_exists hex,
      pvVelocityIntegral_eq_zero_of_not_exists (fun h ↦ hex (hiff.mpr h))]

theorem pvVelocityIntegral_const_mul {d : ℕ} (v : VecSpace d) (c : ℝ) (f : VecSpace d → ℝ) :
    pvVelocityIntegral v (fun v' ↦ c * f v') = c * pvVelocityIntegral v f := by
  have htrunc : ∀ ε : ℝ,
      (∫ v' in (Metric.ball v ε)ᶜ, c * f v') = c * ∫ v' in (Metric.ball v ε)ᶜ, f v' :=
    fun ε ↦ integral_const_mul c _
  by_cases hc : c = 0
  · subst hc
    have h0 : HasPVVelocityIntegral v (fun _ ↦ (0 : ℝ)) 0 := by
      simp only [HasPVVelocityIntegral, integral_zero]
      exact tendsto_const_nhds
    simp [pvVelocityIntegral_eq_of_tendsto h0]
  · by_cases hex : ∃ L : ℝ, HasPVVelocityIntegral v f L
    · obtain ⟨L, hL⟩ := hex
      have hL' : HasPVVelocityIntegral v (fun v' ↦ c * f v') (c * L) := by
        simpa only [HasPVVelocityIntegral, htrunc] using hL.const_mul c
      rw [pvVelocityIntegral_eq_of_tendsto hL, pvVelocityIntegral_eq_of_tendsto hL']
    · have hnex : ¬ ∃ L : ℝ, HasPVVelocityIntegral v (fun v' ↦ c * f v') L := by
        rintro ⟨L, hL⟩
        apply hex
        refine ⟨c⁻¹ * L, ?_⟩
        have hL' := hL.const_mul c⁻¹
        simpa only [HasPVVelocityIntegral, htrunc, inv_mul_cancel_left₀ hc] using hL'
      rw [pvVelocityIntegral_eq_zero_of_not_exists hnex,
        pvVelocityIntegral_eq_zero_of_not_exists hex, mul_zero]

private lemma setIntegral_compl_ball_add_left {d : ℕ} (v w : VecSpace d) (g : VecSpace d → ℝ)
    (ε : ℝ) :
    (∫ v' in (Metric.ball v ε)ᶜ, g (w + v')) = ∫ u in (Metric.ball (w + v) ε)ᶜ, g u := by
  have hind :
      (fun v' : VecSpace d ↦ ((Metric.ball v ε)ᶜ).indicator (fun x ↦ g (w + x)) v') =
      fun v' : VecSpace d ↦ ((Metric.ball (w + v) ε)ᶜ).indicator g (w + v') := by
    ext v'
    have hmem : v' ∈ (Metric.ball v ε)ᶜ ↔ w + v' ∈ (Metric.ball (w + v) ε)ᶜ := by
      simp [Metric.mem_ball, dist_eq_norm, add_sub_add_left_eq_sub]
    by_cases hv : v' ∈ (Metric.ball v ε)ᶜ
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (hmem.mp hv)]
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem (mt hmem.mpr hv)]
  rw [← integral_indicator measurableSet_ball.compl, hind,
    integral_add_left_eq_self (((Metric.ball (w + v) ε)ᶜ).indicator g) w,
    integral_indicator measurableSet_ball.compl]

private lemma setIntegral_compl_ball_smul {d : ℕ} {lam : ℝ} (hlam : 0 < lam) (v : VecSpace d)
    (h : VecSpace d → ℝ) (ε : ℝ) :
    (∫ v' in (Metric.ball v ε)ᶜ, h (lam • v')) =
      (lam ^ d)⁻¹ * ∫ u in (Metric.ball (lam • v) (lam * ε))ᶜ, h u := by
  have hind :
      (fun v' : VecSpace d ↦ ((Metric.ball v ε)ᶜ).indicator (fun x ↦ h (lam • x)) v') =
      fun v' : VecSpace d ↦ ((Metric.ball (lam • v) (lam * ε))ᶜ).indicator h (lam • v') := by
    ext v'
    have hdist : dist (lam • v') (lam • v) = lam * dist v' v := by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hlam.le]
    have hmem : v' ∈ (Metric.ball v ε)ᶜ ↔ lam • v' ∈ (Metric.ball (lam • v) (lam * ε))ᶜ := by
      simp only [Set.mem_compl_iff, Metric.mem_ball, hdist, not_lt]
      exact (mul_le_mul_iff_right₀ hlam).symm
    by_cases hv : v' ∈ (Metric.ball v ε)ᶜ
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (hmem.mp hv)]
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem (mt hmem.mpr hv)]
  rw [← integral_indicator measurableSet_ball.compl, hind,
    volume.integral_comp_smul_of_nonneg (((Metric.ball (lam • v) (lam * ε))ᶜ).indicator h)
      lam (hR := hlam.le),
    finrank_euclideanSpace_fin, smul_eq_mul, integral_indicator measurableSet_ball.compl]

private lemma tendsto_nhdsWithin_Ioi_zero_mul {lam : ℝ} (hlam : 0 < lam) :
    Filter.Tendsto (fun ε : ℝ ↦ lam * ε) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : ContinuousAt (fun ε : ℝ ↦ lam * ε) 0 :=
      (continuous_const_mul lam).continuousAt
    simpa only [mul_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact mul_pos hlam hε

/-- When a velocity integrand is Bochner-integrable (for $d \ge 1$), the Cauchy principal value
converges to and equals the Bochner integral. -/
theorem pvVelocityIntegral_eq_integral {d : ℕ} [NeZero d] (v : VecSpace d)
    {f : VecSpace d → ℝ} (hf : Integrable f) :
    HasPVVelocityIntegral v f (∫ v' : VecSpace d, f v') ∧
      pvVelocityIntegral v f = ∫ v' : VecSpace d, f v' := by
  have hlim : HasPVVelocityIntegral v f (∫ v' : VecSpace d, f v') := by
    have hrew : (fun ε : ℝ ↦ ∫ v' in (Metric.ball v ε)ᶜ, f v') =
        fun ε : ℝ ↦ ∫ v' : VecSpace d, ((Metric.ball v ε)ᶜ).indicator f v' :=
      funext fun ε ↦ (integral_indicator measurableSet_ball.compl).symm
    rw [HasPVVelocityIntegral, hrew]
    refine tendsto_integral_filter_of_dominated_convergence (fun v' ↦ ‖f v'‖)
      (Filter.Eventually.of_forall fun ε ↦ hf.1.indicator measurableSet_ball.compl)
      (Filter.Eventually.of_forall fun ε ↦ Filter.Eventually.of_forall fun v' ↦ by
        rw [norm_indicator_eq_indicator_norm]
        by_cases hv : v' ∈ (Metric.ball v ε)ᶜ <;> simp [hv])
      hf.norm ?_
    have hsingleton : ({v} : Set (VecSpace d))ᶜ ∈ ae (volume : Measure (VecSpace d)) := by
      rw [mem_ae_iff, compl_compl]
      exact measure_singleton v
    filter_upwards [hsingleton] with v' hv'
    have hpos : 0 < dist v' v := dist_pos.mpr hv'
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
    have hmem : v' ∈ (Metric.ball v ε)ᶜ := by
      simp only [Set.mem_compl_iff, Metric.mem_ball, not_lt]; exact hε.2.le
    exact (Set.indicator_of_mem hmem f).symm
  exact ⟨hlim, pvVelocityIntegral_eq_of_tendsto hlim⟩

/-- Truncated linear nonlocal kinetic integral on `(Metric.ball z.v ε)ᶜ`. -/
def kineticNonlocalOpTrunc {d : ℕ} (K : PhaseSpace d → VecSpace d → ℝ)
    (u : PhaseSpace d → ℝ) (z : PhaseSpace d) (ε : ℝ) : ℝ :=
  ∫ v' in (Metric.ball z.v ε)ᶜ, K z v' * (u ⟨z.t, z.x, v'⟩ - u z)

theorem kineticNonlocalOpTrunc_apply {d : ℕ} (K : PhaseSpace d → VecSpace d → ℝ)
    (u : PhaseSpace d → ℝ) (z : PhaseSpace d) (ε : ℝ) :
    kineticNonlocalOpTrunc K u z ε =
      ∫ v' in (Metric.ball z.v ε)ᶜ, K z v' * (u ⟨z.t, z.x, v'⟩ - u z) := by rfl

/-- General linear nonlocal kinetic operator interpreted via Cauchy principal value:
$(\mathcal{L} u)(t, x, v) = \mathrm{P.V.}\int_{\mathbb{R}^d}
K(t, x, v, v')(u(t, x, v') - u(t, x, v))\,dv' + (Y u)(t, x, v)$. -/
def kineticNonlocalOp {d : ℕ} (K : PhaseSpace d → VecSpace d → ℝ)
    (u : PhaseSpace d → ℝ) (z : PhaseSpace d) : ℝ :=
  pvVelocityIntegral z.v (fun v' ↦ K z v' * (u ⟨z.t, z.x, v'⟩ - u z)) + YDeriv u z

theorem kineticNonlocalOp_apply {d : ℕ} (K : PhaseSpace d → VecSpace d → ℝ)
    (u : PhaseSpace d → ℝ) (z : PhaseSpace d) :
    kineticNonlocalOp K u z =
      pvVelocityIntegral z.v (fun v' ↦ K z v' * (u ⟨z.t, z.x, v'⟩ - u z)) + YDeriv u z := by rfl

/-- Fractional Laplacian kernel $K_{d,s,c}(z, v') = c / |v - v'|^{d + 2s}$ in velocity. -/
def fractionalLaplacianKernel (d : ℕ) (s c : ℝ) (z : PhaseSpace d) (v' : VecSpace d) : ℝ :=
  c / ‖z.v - v'‖ ^ ((d : ℝ) + 2 * s)

theorem fractionalLaplacianKernel_apply (d : ℕ) (s c : ℝ) (z : PhaseSpace d)
    (v' : VecSpace d) :
    fractionalLaplacianKernel d s c z v' = c / ‖z.v - v'‖ ^ ((d : ℝ) + 2 * s) := by rfl

/-- Fractional kinetic Fokker–Planck operator $\mathcal{L}_s = (-\Delta_v)^s + Y$. -/
def fractionalKineticOp (d : ℕ) (s c : ℝ) : (PhaseSpace d → ℝ) → PhaseSpace d → ℝ :=
  kineticNonlocalOp (fractionalLaplacianKernel d s c)

@[simp, grind =] theorem fractionalKineticOp_apply (d : ℕ) (s c : ℝ) (u : PhaseSpace d → ℝ)
    (z : PhaseSpace d) :
    fractionalKineticOp d s c u z =
      pvVelocityIntegral z.v
        (fun v' ↦ (c / ‖z.v - v'‖ ^ ((d : ℝ) + 2 * s)) * (u ⟨z.t, z.x, v'⟩ - u z)) +
        YDeriv u z := by rfl

/-- Nonlinear fractional $p$-Laplacian kinetic operator
$\mathcal{L}_{s,p} = (-\Delta_v)_p^s + Y$ interpreted via Cauchy principal value. -/
def nonlinearFractionalKineticOp (d : ℕ) (s p c : ℝ)
    (u : PhaseSpace d → ℝ) (z : PhaseSpace d) : ℝ :=
  pvVelocityIntegral z.v
    (fun v' ↦ (c / ‖z.v - v'‖ ^ ((d : ℝ) + p * s)) *
      |u z - u ⟨z.t, z.x, v'⟩| ^ (p - 2) * (u z - u ⟨z.t, z.x, v'⟩)) + YDeriv u z

theorem nonlinearFractionalKineticOp_apply (d : ℕ) (s p c : ℝ) (u : PhaseSpace d → ℝ)
    (z : PhaseSpace d) :
    nonlinearFractionalKineticOp d s p c u z =
      pvVelocityIntegral z.v
        (fun v' ↦ (c / ‖z.v - v'‖ ^ ((d : ℝ) + p * s)) *
          |u z - u ⟨z.t, z.x, v'⟩| ^ (p - 2) * (u z - u ⟨z.t, z.x, v'⟩)) + YDeriv u z := by rfl

/-- Left-translation invariance $(\mathcal{L}_s u^{(z_1)})(z_2) = (\mathcal{L}_s u)(z_1 \circ
z_2)$ of the fractional kinetic operator $\mathcal{L}_s$. -/
theorem fractionalKineticOp_leftTranslate (d : ℕ) (s c : ℝ)
    (z₁ : PhaseSpace d) (u : PhaseSpace d → ℝ) (z₂ : PhaseSpace d) :
    fractionalKineticOp d s c (leftTranslate z₁ u) z₂ =
      fractionalKineticOp d s c u (z₁ * z₂) := by
  let g : VecSpace d → ℝ := fun w ↦
    (c / ‖(z₁ * z₂).v - w‖ ^ ((d : ℝ) + 2 * s)) * (u ⟨(z₁ * z₂).t, (z₁ * z₂).x, w⟩ - u (z₁ * z₂))
  have hfun :
      (fun v' : VecSpace d ↦ (c / ‖z₂.v - v'‖ ^ ((d : ℝ) + 2 * s)) *
        (leftTranslate z₁ u ⟨z₂.t, z₂.x, v'⟩ - leftTranslate z₁ u z₂)) =
      fun v' : VecSpace d ↦ g (z₁.v + v') := by
    ext v'
    have hv : z₂.v - v' = (z₁ * z₂).v - (z₁.v + v') := by simp only [GalileanGroup.mul_v]; abel
    have hz : z₁ * (⟨z₂.t, z₂.x, v'⟩ : PhaseSpace d) =
        ⟨(z₁ * z₂).t, (z₁ * z₂).x, z₁.v + v'⟩ := by ext <;> simp
    simp only [g, leftTranslate, hv, hz]
  have hpv :
      pvVelocityIntegral z₂.v (fun v' ↦ (c / ‖z₂.v - v'‖ ^ ((d : ℝ) + 2 * s)) *
        (leftTranslate z₁ u ⟨z₂.t, z₂.x, v'⟩ - leftTranslate z₁ u z₂)) =
      pvVelocityIntegral (z₁ * z₂).v g := by
    refine pvVelocityIntegral_congr_trunc fun ε ↦ ?_
    rw [hfun, setIntegral_compl_ball_add_left z₂.v z₁.v g ε, show z₁.v + z₂.v = (z₁ * z₂).v
      from rfl]
  simp only [fractionalKineticOp_apply, hpv, YDeriv_leftTranslate, g]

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
  have hfun :
      (fun v' : VecSpace d ↦ (c / ‖z.v - v'‖ ^ ((d : ℝ) + 2 * s)) *
        (dilateFun (2 * s) lam u ⟨z.t, z.x, v'⟩ - dilateFun (2 * s) lam u z)) =
      fun v' : VecSpace d ↦ lam ^ ((d : ℝ) + 2 * s) * h (lam • v') := by
    ext v'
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
  have hscale_factor : lam ^ ((d : ℝ) + 2 * s) * (lam ^ d)⁻¹ = lam ^ (2 * s) := by
    rw [← Real.rpow_natCast lam d, Real.rpow_add hlam, mul_right_comm,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hlam (d : ℝ)).ne', one_mul]
  have htrunc : ∀ ε : ℝ,
      (∫ v' in (Metric.ball z.v ε)ᶜ, h (lam • v')) =
        (lam ^ d)⁻¹ * ∫ w in (Metric.ball z'.v (lam * ε))ᶜ, h w := fun ε ↦ by
    simpa [z'] using setIntegral_compl_ball_smul hlam z.v h ε
  have hpv_shift :
      pvVelocityIntegral z.v (fun v' ↦ h (lam • v')) =
        (lam ^ d)⁻¹ * pvVelocityIntegral z'.v h := by
    have hlim_iff :
        (∃ L : ℝ, HasPVVelocityIntegral z.v (fun v' ↦ h (lam • v')) L) ↔
          ∃ L' : ℝ, HasPVVelocityIntegral z'.v h L' := by
      constructor
      · rintro ⟨L, hL⟩
        refine ⟨lam ^ d * L, ?_⟩
        have hL' : Filter.Tendsto (fun ε : ℝ ↦ ∫ w in (Metric.ball z'.v (lam * ε))ᶜ, h w)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (lam ^ d * L)) := by
          have hLmul := hL.const_mul (lam ^ d)
          have hne : (lam ^ d : ℝ) ≠ 0 := (pow_pos hlam d).ne'
          simpa only [HasPVVelocityIntegral, htrunc, mul_inv_cancel_left₀ hne] using hLmul
        have hcomp := hL'.comp (tendsto_nhdsWithin_Ioi_zero_mul (inv_pos.mpr hlam))
        simpa only [HasPVVelocityIntegral, Function.comp_def, mul_inv_cancel_left₀ hlam.ne']
          using hcomp
      · rintro ⟨L', hL'⟩
        refine ⟨(lam ^ d)⁻¹ * L', ?_⟩
        have hcomp := (hL'.comp (tendsto_nhdsWithin_Ioi_zero_mul hlam)).const_mul (lam ^ d)⁻¹
        simpa only [HasPVVelocityIntegral, Function.comp_def, htrunc] using hcomp
    by_cases hex : ∃ L' : ℝ, HasPVVelocityIntegral z'.v h L'
    · obtain ⟨L', hL'⟩ := hex
      have hL : HasPVVelocityIntegral z.v (fun v' ↦ h (lam • v')) ((lam ^ d)⁻¹ * L') := by
        have hcomp := (hL'.comp (tendsto_nhdsWithin_Ioi_zero_mul hlam)).const_mul (lam ^ d)⁻¹
        simpa only [HasPVVelocityIntegral, Function.comp_def, htrunc] using hcomp
      rw [pvVelocityIntegral_eq_of_tendsto hL, pvVelocityIntegral_eq_of_tendsto hL']
    · rw [pvVelocityIntegral_eq_zero_of_not_exists (fun h1 ↦ hex (hlim_iff.mp h1)),
        pvVelocityIntegral_eq_zero_of_not_exists hex, mul_zero]
  have hpv :
      pvVelocityIntegral z.v (fun v' ↦ (c / ‖z.v - v'‖ ^ ((d : ℝ) + 2 * s)) *
        (dilateFun (2 * s) lam u ⟨z.t, z.x, v'⟩ - dilateFun (2 * s) lam u z)) =
      lam ^ (2 * s) * pvVelocityIntegral z'.v h := by
    rw [hfun, pvVelocityIntegral_const_mul, hpv_shift, ← mul_assoc, hscale_factor]
  simp only [fractionalKineticOp_apply, hpv, YDeriv_dilateFun hlam, z', h]
  ring

/-- Cauchy principal value convergence of `fractionalKineticOp` for every $s \in (0, 1)$, $d \ge 1$,
and bounded $C^2$-in-velocity function `u` (including the non-Bochner-integrable regime
$s \in [1/2, 1)$). -/
theorem hasPVVelocityIntegral_fractionalKineticOp {d : ℕ} [NeZero d] {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (c : ℝ) {u : PhaseSpace d → ℝ} {z : PhaseSpace d}
    (hc2 : ContDiff ℝ 2 (fun v' : VecSpace d ↦ u ⟨z.t, z.x, v'⟩))
    {M : ℝ} (hbdd : ∀ v' : VecSpace d, |u ⟨z.t, z.x, v'⟩| ≤ M) :
    ∃ L : ℝ, HasPVVelocityIntegral z.v
      (fun v' ↦ (c / ‖z.v - v'‖ ^ ((d : ℝ) + 2 * s)) * (u ⟨z.t, z.x, v'⟩ - u z)) L := by
  let g : VecSpace d → ℝ := fun v' ↦ u ⟨z.t, z.x, v'⟩
  have hc11 : TauCeti.PDE.IsLocallyC11 Set.univ g :=
    TauCeti.PDE.isLocallyC11_of_contDiff isOpen_univ hc2
  have htail : TauCeti.PDE.MemFracPTail s 2 g :=
    TauCeti.PDE.memFracPTail_of_bounded hs0 (by norm_num) hc2.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall hbdd)
  have hpv := TauCeti.PDE.hasFracPLaplacianPV_iff.mp
    (TauCeti.PDE.hasFracPLaplacianPV_of_isLocallyC11 hs0 hs1 le_rfl hc11 htail
      (Set.mem_univ z.v))
  have htrunc : ∀ ε : ℝ,
      (∫ v' in (Metric.ball z.v ε)ᶜ,
        (c / ‖z.v - v'‖ ^ ((d : ℝ) + 2 * s)) * (u ⟨z.t, z.x, v'⟩ - u z)) =
      (-c) * TauCeti.PDE.fracPLaplacianTrunc s 2 g z.v ε := fun ε ↦ by
    rw [TauCeti.PDE.fracPLaplacianTrunc_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball.compl fun v' _ ↦ ?_
    have hphi : PaperLib.PDE.porosityPhi (2 - 1) (g z.v - g v') = u z - u ⟨z.t, z.x, v'⟩ := by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, PaperLib.PDE.porosityPhi_one]
    rw [hphi, show (d : ℝ) + s * 2 = (d : ℝ) + 2 * s by ring]
    ring
  refine ⟨(-c) * TauCeti.PDE.fracPLaplacianPV s 2 g z.v, ?_⟩
  simpa only [HasPVVelocityIntegral, htrunc] using hpv.const_mul (-c)

/-- Cauchy principal value convergence of `nonlinearFractionalKineticOp` for every $s \in (0, 1)$,
$p \ge 2$, $d \ge 1$, and bounded $C^2$-in-velocity function `u`. -/
theorem hasPVVelocityIntegral_nonlinearFractionalKineticOp {d : ℕ} [NeZero d] {s p : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp : 2 ≤ p) (c : ℝ) {u : PhaseSpace d → ℝ} {z : PhaseSpace d}
    (hc2 : ContDiff ℝ 2 (fun v' : VecSpace d ↦ u ⟨z.t, z.x, v'⟩))
    {M : ℝ} (hbdd : ∀ v' : VecSpace d, |u ⟨z.t, z.x, v'⟩| ≤ M) :
    ∃ L : ℝ, HasPVVelocityIntegral z.v
      (fun v' ↦ (c / ‖z.v - v'‖ ^ ((d : ℝ) + p * s)) *
        |u z - u ⟨z.t, z.x, v'⟩| ^ (p - 2) * (u z - u ⟨z.t, z.x, v'⟩)) L := by
  let g : VecSpace d → ℝ := fun v' ↦ u ⟨z.t, z.x, v'⟩
  have hc11 : TauCeti.PDE.IsLocallyC11 Set.univ g :=
    TauCeti.PDE.isLocallyC11_of_contDiff isOpen_univ hc2
  have htail : TauCeti.PDE.MemFracPTail s p g :=
    TauCeti.PDE.memFracPTail_of_bounded hs0 (by linarith) hc2.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall hbdd)
  have hpv := TauCeti.PDE.hasFracPLaplacianPV_iff.mp
    (TauCeti.PDE.hasFracPLaplacianPV_of_isLocallyC11 hs0 hs1 hp hc11 htail
      (Set.mem_univ z.v))
  have htrunc : ∀ ε : ℝ,
      (∫ v' in (Metric.ball z.v ε)ᶜ,
        (c / ‖z.v - v'‖ ^ ((d : ℝ) + p * s)) *
          |u z - u ⟨z.t, z.x, v'⟩| ^ (p - 2) * (u z - u ⟨z.t, z.x, v'⟩)) =
      c * TauCeti.PDE.fracPLaplacianTrunc s p g z.v ε := fun ε ↦ by
    rw [TauCeti.PDE.fracPLaplacianTrunc_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball.compl fun v' _ ↦ ?_
    have hphi : PaperLib.PDE.porosityPhi (p - 1) (g z.v - g v') =
        |u z - u ⟨z.t, z.x, v'⟩| ^ (p - 2) * (u z - u ⟨z.t, z.x, v'⟩) := by
      rw [PaperLib.PDE.porosityPhi_def, show (p - 1) - 1 = p - 2 by ring]
    rw [hphi, show (d : ℝ) + s * p = (d : ℝ) + p * s by ring]
    ring
  refine ⟨c * TauCeti.PDE.fracPLaplacianPV s p g z.v, ?_⟩
  simpa only [HasPVVelocityIntegral, htrunc] using hpv.const_mul c

/-- Non-triviality witness in the singular non-Bochner-integrable regime ($d = 1$, $s = 3/4$):
there exists a bounded smooth function `u` for which the fractional Laplacian integrand at
`z = (0, 0, 0)` is NOT Bochner-integrable on $\mathbb{R}$, yet its Cauchy principal value
converges and `fractionalKineticOp 1 (3 / 4) 1 u 1 ≠ 0` (in fact `< 0`). -/
theorem exists_fractionalKineticOp_pv_nonintegrable :
    ∃ (u : PhaseSpace 1 → ℝ) (z : PhaseSpace 1),
      (¬ Integrable (fun v' : VecSpace 1 ↦
        ((1 : ℝ) / ‖z.v - v'‖ ^ ((1 : ℝ) + 2 * (3 / 4))) * (u ⟨z.t, z.x, v'⟩ - u z))) ∧
      (∃ L : ℝ, HasPVVelocityIntegral z.v
        (fun v' ↦ ((1 : ℝ) / ‖z.v - v'‖ ^ ((1 : ℝ) + 2 * (3 / 4))) * (u ⟨z.t, z.x, v'⟩ - u z))
        L) ∧
      fractionalKineticOp 1 (3 / 4) 1 u z ≠ 0 := by
  let u : PhaseSpace 1 → ℝ := fun z ↦
    (1 + ‖z.v‖ ^ 2)⁻¹ + (1 / 2 : ℝ) * (z.v 0) * (1 + ‖z.v‖ ^ 2)⁻¹
  let z₀ : PhaseSpace 1 := 1
  have hz₀_t : z₀.t = 0 := rfl
  have hz₀_x : z₀.x = 0 := rfl
  have hz₀_v : z₀.v = 0 := rfl
  have hu0 : u z₀ = 1 := by simp [u, hz₀_v]
  have hY0 : YDeriv u z₀ = 0 := by
    have hconst : (fun τ : ℝ ↦ u (GalileanGroup.expY τ z₀)) = fun _ ↦ u z₀ :=
      funext fun τ ↦ by simp [u, hz₀_v]
    rw [YDeriv, hconst, deriv_const]
  have hc2 : ContDiff ℝ 2 (fun v' : VecSpace 1 ↦ u ⟨z₀.t, z₀.x, v'⟩) := by
    have hden : ∀ v' : VecSpace 1, 1 + ‖v'‖ ^ 2 ≠ 0 := fun v' ↦ by positivity
    have hcoord : ContDiff ℝ 2 (fun v' : VecSpace 1 ↦ (v' 0 : ℝ)) :=
      ((EuclideanSpace.proj (0 : Fin 1) : VecSpace 1 →L[ℝ] ℝ).contDiff).of_le le_top
    have hinner : ContDiff ℝ 2 (fun v' : VecSpace 1 ↦ ‖v'‖ ^ 2) := by
      have h : (fun v' : VecSpace 1 ↦ ‖v'‖ ^ 2) = fun v' ↦ (v' 0 : ℝ) ^ 2 := by
        ext v'
        rw [EuclideanSpace.norm_sq_eq, Finset.univ_unique, Finset.sum_singleton,
          Fin.default_eq_zero, Real.norm_eq_abs, sq_abs]
      rw [h]
      exact hcoord.pow 2
    have hnorm2 : ContDiff ℝ 2 (fun v' : VecSpace 1 ↦ 1 + ‖v'‖ ^ 2) :=
      contDiff_const.add hinner
    have hinv : ContDiff ℝ 2 (fun v' : VecSpace 1 ↦ (1 + ‖v'‖ ^ 2)⁻¹) :=
      hnorm2.inv hden
    exact hinv.add ((contDiff_const.mul hcoord).mul hinv)
  have hbdd : ∀ v' : VecSpace 1, |u ⟨z₀.t, z₀.x, v'⟩| ≤ 2 := fun v' ↦ by
    have h1 : |(1 + ‖v'‖ ^ 2)⁻¹| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖v'‖])
    have h2 : |v' 0| * (1 + ‖v'‖ ^ 2)⁻¹ ≤ 1 := by
      have hle : |v' 0| ≤ ‖v'‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v' 0
      have hsq : ‖v'‖ ≤ 1 + ‖v'‖ ^ 2 := by nlinarith [sq_nonneg (‖v'‖ - 1 / 2)]
      calc |v' 0| * (1 + ‖v'‖ ^ 2)⁻¹ ≤ (1 + ‖v'‖ ^ 2) * (1 + ‖v'‖ ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (hle.trans hsq) (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    calc |u ⟨z₀.t, z₀.x, v'⟩|
      _ ≤ |(1 + ‖v'‖ ^ 2)⁻¹| + |(1 / 2 : ℝ) * (v' 0) * (1 + ‖v'‖ ^ 2)⁻¹| := abs_add_le _ _
      _ = |(1 + ‖v'‖ ^ 2)⁻¹| + (1 / 2 : ℝ) * (|v' 0| * (1 + ‖v'‖ ^ 2)⁻¹) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_nonneg (by positivity : 0 ≤ (1 + ‖v'‖ ^ 2)⁻¹), mul_assoc]
      _ ≤ 1 + (1 / 2 : ℝ) * 1 := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ ≤ 2 := by norm_num
  obtain ⟨L, hL⟩ := hasPVVelocityIntegral_fractionalKineticOp
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1) 1 hc2 hbdd
  let g_even : VecSpace 1 → ℝ := fun v' ↦ -(‖v'‖ ^ 2 / ((1 + ‖v'‖ ^ 2) * ‖v'‖ ^ (5 / 2 : ℝ)))
  let g_odd : VecSpace 1 → ℝ :=
    fun v' ↦ ((1 / 2 : ℝ) * (v' 0) * (1 + ‖v'‖ ^ 2)⁻¹) / ‖v'‖ ^ (5 / 2 : ℝ)
  let f : VecSpace 1 → ℝ := fun v' ↦
    ((1 : ℝ) / ‖z₀.v - v'‖ ^ (((1 : ℕ) : ℝ) + 2 * (3 / 4))) * (u ⟨z₀.t, z₀.x, v'⟩ - u z₀)
  have hf_eq : f = g_even + g_odd := by
    ext v'
    have hsub : (1 + ‖v'‖ ^ 2)⁻¹ - 1 = -(‖v'‖ ^ 2 / (1 + ‖v'‖ ^ 2)) := by
      field_simp [show (1 + ‖v'‖ ^ 2 : ℝ) ≠ 0 by positivity]; ring
    dsimp [f, g_even, g_odd]
    rw [hu0, hz₀_v, zero_sub, norm_neg, show (((1 : ℕ) : ℝ) + 2 * (3 / 4)) = 5 / 2 by norm_num]
    dsimp [u]
    rw [show (1 + ‖v'‖ ^ 2)⁻¹ + 1 / 2 * v' 0 * (1 + ‖v'‖ ^ 2)⁻¹ - 1 =
      ((1 + ‖v'‖ ^ 2)⁻¹ - 1) + 1 / 2 * v' 0 * (1 + ‖v'‖ ^ 2)⁻¹ by ring, hsub]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hmeas_even : Measurable g_even := by
    have h1 : Measurable (fun v' : VecSpace 1 ↦ ‖v'‖ ^ 2) := (continuous_norm.pow 2).measurable
    have h2 : Measurable (fun v' : VecSpace 1 ↦ (1 + ‖v'‖ ^ 2) * ‖v'‖ ^ (5 / 2 : ℝ)) :=
      ((continuous_const.add (continuous_norm.pow 2)).mul
        (continuous_norm.rpow_const (fun _ ↦ Or.inr (by norm_num)))).measurable
    exact (h1.div h2).neg
  have hmeas_odd : Measurable g_odd := by
    have hcoord : Measurable (fun v' : VecSpace 1 ↦ (v' 0 : ℝ)) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
    have hinv_cont : Continuous (fun v' : VecSpace 1 ↦ (1 + ‖v'‖ ^ 2)⁻¹) :=
      (continuous_const.add (continuous_norm.pow 2)).inv₀ fun x ↦
        (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖x‖)).ne'
    have h1 : Measurable (fun v' : VecSpace 1 ↦ (1 / 2 : ℝ) * (v' 0) * (1 + ‖v'‖ ^ 2)⁻¹) :=
      (measurable_const.mul hcoord).mul hinv_cont.measurable
    exact h1.div (continuous_norm.rpow_const (fun _ ↦ Or.inr (by norm_num))).measurable
  have hg_even_int : Integrable g_even := by
    have hball : IntegrableOn g_even (Metric.ball 0 1) := by
      have hint1 : IntegrableOn (fun v' : VecSpace 1 ↦ ‖v'‖ ^ (-1 / 2 : ℝ)) (Metric.ball 0 1) :=
        TauCeti.integrableOn_norm_rpow_ball (by simp only [finrank_euclideanSpace_fin]; norm_num)
      refine hint1.mono' hmeas_even.aestronglyMeasurable (Filter.Eventually.of_forall fun v' ↦ ?_)
      by_cases hv : v' = 0
      · subst hv; simp [g_even]
      · have hpos : 0 < ‖v'‖ := norm_pos_iff.mpr hv
        have hden : 1 ≤ 1 + ‖v'‖ ^ 2 := by linarith [sq_nonneg ‖v'‖]
        rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
        have hpow : ‖v'‖ ^ 2 / ‖v'‖ ^ (5 / 2 : ℝ) = ‖v'‖ ^ (-1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast ‖v'‖ 2, ← Real.rpow_sub hpos]; norm_num
        calc ‖v'‖ ^ 2 / ((1 + ‖v'‖ ^ 2) * ‖v'‖ ^ (5 / 2 : ℝ))
          _ = (1 + ‖v'‖ ^ 2)⁻¹ * (‖v'‖ ^ 2 / ‖v'‖ ^ (5 / 2 : ℝ)) := by
              simp only [div_eq_mul_inv, mul_inv_rev]; ring
          _ ≤ 1 * ‖v'‖ ^ (-1 / 2 : ℝ) :=
            mul_le_mul (inv_le_one_of_one_le₀ hden) hpow.le (by positivity) zero_le_one
          _ = ‖v'‖ ^ (-1 / 2 : ℝ) := one_mul _
    have hcompl : IntegrableOn g_even (Metric.closedBall (0 : VecSpace 1) (1 / 2))ᶜ := by
      have hint2 : IntegrableOn (fun v' : VecSpace 1 ↦ ‖v'‖ ^ (-5 / 2 : ℝ))
          (Metric.closedBall (0 : VecSpace 1) (1 / 2))ᶜ :=
        (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr
          (by simp only [finrank_euclideanSpace_fin]; norm_num)
      refine hint2.mono' hmeas_even.aestronglyMeasurable (Filter.Eventually.of_forall fun v' ↦ ?_)
      by_cases hv : v' = 0
      · subst hv; simp [g_even]
      · have hpos : 0 < ‖v'‖ := norm_pos_iff.mpr hv
        have hle1 : ‖v'‖ ^ 2 / (1 + ‖v'‖ ^ 2) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith)
        rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
        calc ‖v'‖ ^ 2 / ((1 + ‖v'‖ ^ 2) * ‖v'‖ ^ (5 / 2 : ℝ))
          _ = (‖v'‖ ^ 2 / (1 + ‖v'‖ ^ 2)) * (‖v'‖ ^ (5 / 2 : ℝ))⁻¹ := by
              simp only [div_eq_mul_inv, mul_inv_rev]; ring
          _ ≤ 1 * ‖v'‖ ^ (-5 / 2 : ℝ) := by
            rw [show (-5 / 2 : ℝ) = -(5 / 2 : ℝ) by ring, ← Real.rpow_neg hpos.le]
            exact mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg hpos.le _)
          _ = ‖v'‖ ^ (-5 / 2 : ℝ) := one_mul _
    have hunion : Metric.ball (0 : VecSpace 1) 1 ∪ (Metric.closedBall (0 : VecSpace 1) (1 / 2))ᶜ =
        Set.univ := by
      ext v'
      simp only [Set.mem_union, Metric.mem_ball, Set.mem_compl_iff, Metric.mem_closedBall,
        not_le, dist_zero_right, Set.mem_univ, iff_true]
      rcases lt_or_ge ‖v'‖ 1 with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    rw [← integrableOn_univ, ← hunion]
    exact hball.union hcompl
  have hg_odd_not_int : ¬ Integrable g_odd := by
    intro hodd_int
    have hball_odd : IntegrableOn g_odd (Metric.ball 0 1) := hodd_int.integrableOn
    have hball_rpow :
        IntegrableOn (fun v' : VecSpace 1 ↦ ‖v'‖ ^ (-3 / 2 : ℝ)) (Metric.ball 0 1) := by
      have hsub : IntegrableOn (fun v' : VecSpace 1 ↦ 4 * |g_odd v'|) (Metric.ball 0 1) :=
        IntegrableOn.congr_fun (hball_odd.norm.const_mul 4)
          (fun v' _ ↦ by simp [Real.norm_eq_abs]) measurableSet_ball
      refine hsub.mono' (continuous_norm.measurable.pow_const _).aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_ball]
      have hne0 : ∀ᵐ v' : VecSpace 1 ∂volume, v' ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [hne0] with v' hv0 hv_ball
      have hpos : 0 < ‖v'‖ := norm_pos_iff.mpr hv0
      have hnorm1 : |v' 0| = ‖v'‖ := by
        rw [EuclideanSpace.norm_eq, Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero,
          Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      have hlt1 : ‖v'‖ < 1 := by simpa [Metric.mem_ball] using hv_ball
      have hden : 1 + ‖v'‖ ^ 2 ≤ 2 := by nlinarith
      have hinv : (1 / 2 : ℝ) ≤ (1 + ‖v'‖ ^ 2)⁻¹ := by
        rw [one_div]; exact (inv_anti₀ (by positivity) hden)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
      have hpow : ‖v'‖ ^ (-3 / 2 : ℝ) = ‖v'‖ / ‖v'‖ ^ (5 / 2 : ℝ) := by
        have h1 : ‖v'‖ ^ (-3 / 2 : ℝ) = ‖v'‖ ^ (1 : ℝ) / ‖v'‖ ^ (5 / 2 : ℝ) := by
          rw [← Real.rpow_sub hpos]; norm_num
        simpa [Real.rpow_one] using h1
      have habs_odd : |g_odd v'| = (1 / 2 : ℝ) * ‖v'‖ * (1 + ‖v'‖ ^ 2)⁻¹ / ‖v'‖ ^ (5 / 2 : ℝ) := by
        simp only [g_odd, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_nonneg (by positivity : 0 ≤ (1 + ‖v'‖ ^ 2)⁻¹),
          abs_of_nonneg (Real.rpow_nonneg hpos.le _), hnorm1]
      rw [hpow, habs_odd]
      calc ‖v'‖ / ‖v'‖ ^ (5 / 2 : ℝ)
        _ = 4 * ((1 / 2 : ℝ) * ‖v'‖ * (1 / 2 : ℝ) / ‖v'‖ ^ (5 / 2 : ℝ)) := by ring
        _ ≤ 4 * ((1 / 2 : ℝ) * ‖v'‖ * (1 + ‖v'‖ ^ 2)⁻¹ / ‖v'‖ ^ (5 / 2 : ℝ)) := by gcongr
    have hiff := (TauCeti.integrableOn_norm_rpow_ball_iff (E := VecSpace 1) (mu := volume)
      (by norm_num : (0 : ℝ) < 1)).mp hball_rpow
    simp only [finrank_euclideanSpace_fin, Nat.cast_one] at hiff
    linarith
  have hf_not_int : ¬ Integrable f := fun hf_int ↦ by
    apply hg_odd_not_int
    have heq : g_odd = f - g_even := by
      rw [hf_eq]; ext v'; simp [Pi.sub_apply]
    rw [heq]; exact hf_int.sub hg_even_int
  have hneg_even : ∀ ε : ℝ, 0 < ε →
      (∫ v' in (Metric.ball z₀.v ε)ᶜ, f v') =
        ∫ v' in (Metric.ball (0 : VecSpace 1) ε)ᶜ, g_even v' := by
    intro ε hε
    have hodd_int : IntegrableOn g_odd (Metric.ball (0 : VecSpace 1) ε)ᶜ := by
      have hsub :
          (Metric.ball (0 : VecSpace 1) ε)ᶜ ⊆ (Metric.closedBall (0 : VecSpace 1) (ε / 2))ᶜ :=
        fun v' hv' ↦ by
          simp only [Set.mem_compl_iff, Metric.mem_ball, Metric.mem_closedBall, not_lt, not_le,
            dist_zero_right] at hv' ⊢
          linarith
      have hint3 : IntegrableOn (fun v' : VecSpace 1 ↦ ‖v'‖ ^ (-3 / 2 : ℝ))
          (Metric.closedBall (0 : VecSpace 1) (ε / 2))ᶜ :=
        (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (by positivity : 0 < ε / 2)).mpr
          (by simp only [finrank_euclideanSpace_fin]; norm_num)
      refine (hint3.mono_set hsub).mono' hmeas_odd.aestronglyMeasurable
        (Filter.Eventually.of_forall fun v' ↦ ?_)
      by_cases hv : v' = 0
      · subst hv; simp [g_odd]
      · have hpos : 0 < ‖v'‖ := norm_pos_iff.mpr hv
        have hle : |v' 0| ≤ ‖v'‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v' 0
        have hinv : (1 + ‖v'‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖v'‖])
        have hpow : ‖v'‖ / ‖v'‖ ^ (5 / 2 : ℝ) = ‖v'‖ ^ (-3 / 2 : ℝ) := by
          have h1 : ‖v'‖ ^ (-3 / 2 : ℝ) = ‖v'‖ ^ (1 : ℝ) / ‖v'‖ ^ (5 / 2 : ℝ) := by
            rw [← Real.rpow_sub hpos]; norm_num
          simpa [Real.rpow_one] using h1.symm
        rw [Real.norm_eq_abs]
        calc |g_odd v'|
          _ = ((1 / 2 : ℝ) * |v' 0| * (1 + ‖v'‖ ^ 2)⁻¹) / ‖v'‖ ^ (5 / 2 : ℝ) := by
              simp only [g_odd, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
                abs_of_nonneg (by positivity : 0 ≤ (1 + ‖v'‖ ^ 2)⁻¹),
                abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
          _ ≤ ((1 / 2 : ℝ) * ‖v'‖ * 1) / ‖v'‖ ^ (5 / 2 : ℝ) := by gcongr
          _ = (1 / 2 : ℝ) * ‖v'‖ ^ (-3 / 2 : ℝ) := by rw [mul_one, mul_div_assoc, hpow]
          _ ≤ 1 * ‖v'‖ ^ (-3 / 2 : ℝ) := by gcongr; norm_num
          _ = ‖v'‖ ^ (-3 / 2 : ℝ) := one_mul _
    have hodd_zero : (∫ v' in (Metric.ball (0 : VecSpace 1) ε)ᶜ, g_odd v') = 0 := by
      have hneg_ind :
          (fun v' : VecSpace 1 ↦ ((Metric.ball (0 : VecSpace 1) ε)ᶜ).indicator g_odd (-v')) =
          fun v' : VecSpace 1 ↦ -(((Metric.ball (0 : VecSpace 1) ε)ᶜ).indicator g_odd v') := by
        ext v'
        have hmem : -v' ∈ (Metric.ball (0 : VecSpace 1) ε)ᶜ ↔
            v' ∈ (Metric.ball (0 : VecSpace 1) ε)ᶜ := by simp [dist_zero_right]
        have hgo : g_odd (-v') = -g_odd v' := by simp [g_odd]; ring
        by_cases hv : v' ∈ (Metric.ball (0 : VecSpace 1) ε)ᶜ
        · rw [Set.indicator_of_mem (hmem.mpr hv), Set.indicator_of_mem hv, hgo]
        · rw [Set.indicator_of_notMem (mt hmem.mp hv), Set.indicator_of_notMem hv, neg_zero]
      have heq_neg :
          (∫ v' in (Metric.ball (0 : VecSpace 1) ε)ᶜ, g_odd v') =
            -(∫ v' in (Metric.ball (0 : VecSpace 1) ε)ᶜ, g_odd v') := by
        calc (∫ v' in (Metric.ball (0 : VecSpace 1) ε)ᶜ, g_odd v')
          _ = ∫ v', ((Metric.ball (0 : VecSpace 1) ε)ᶜ).indicator g_odd v' :=
            (integral_indicator measurableSet_ball.compl).symm
          _ = ∫ v', ((Metric.ball (0 : VecSpace 1) ε)ᶜ).indicator g_odd (-v') :=
            (MeasureTheory.integral_neg_eq_self _ volume).symm
          _ = ∫ v', -(((Metric.ball (0 : VecSpace 1) ε)ᶜ).indicator g_odd v') := by
            simp_rw [hneg_ind]
          _ = -(∫ v', ((Metric.ball (0 : VecSpace 1) ε)ᶜ).indicator g_odd v') := integral_neg _
          _ = -(∫ v' in (Metric.ball (0 : VecSpace 1) ε)ᶜ, g_odd v') := by
            rw [integral_indicator measurableSet_ball.compl]
      linarith
    rw [hz₀_v, hf_eq]
    change (∫ v' in (Metric.ball (0 : VecSpace 1) ε)ᶜ, g_even v' + g_odd v') = _
    rw [integral_add hg_even_int.integrableOn hodd_int, hodd_zero, add_zero]
  let c₀ : VecSpace 1 := (2 : ℝ) • coordBasis 0
  let S : Set (VecSpace 1) := Metric.ball c₀ (1 / 2)
  have hS_pos : 0 < (volume S).toReal := by
    have hne : (volume S) ≠ ⊤ := measure_ball_lt_top.ne
    have hnz : volume S ≠ 0 := (Metric.measure_ball_pos volume c₀ (by norm_num)).ne'
    exact ENNReal.toReal_pos hnz hne
  let m₀ : ℝ := (9 / 4 : ℝ) / ((1 + (25 / 4 : ℝ)) * (5 / 2 : ℝ) ^ (5 / 2 : ℝ))
  have hm₀ : 0 < m₀ := by positivity
  have hS_bound : ∀ v' ∈ S, g_even v' ≤ -m₀ := fun v' hv' ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hv'
    have hc₀ : ‖c₀‖ = 2 := by
      simp [c₀, norm_smul, coordBasis]
    have hlo : 3 / 2 ≤ ‖v'‖ := by
      have htri := norm_sub_norm_le c₀ v'
      rw [norm_sub_rev] at htri; linarith
    have hhi : ‖v'‖ ≤ 5 / 2 := by
      have htri := norm_add_le (v' - c₀) c₀
      rw [sub_add_cancel] at htri; linarith
    have hnum : (9 / 4 : ℝ) ≤ ‖v'‖ ^ 2 := by nlinarith
    have hden1 : 1 + ‖v'‖ ^ 2 ≤ 1 + (25 / 4 : ℝ) := by nlinarith
    have hden2 : ‖v'‖ ^ (5 / 2 : ℝ) ≤ (5 / 2 : ℝ) ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow (by linarith) hhi (by positivity)
    have hden : (1 + ‖v'‖ ^ 2) * ‖v'‖ ^ (5 / 2 : ℝ) ≤
        (1 + (25 / 4 : ℝ)) * (5 / 2 : ℝ) ^ (5 / 2 : ℝ) :=
      mul_le_mul hden1 hden2 (by positivity) (by positivity)
    have hfrac : m₀ ≤ ‖v'‖ ^ 2 / ((1 + ‖v'‖ ^ 2) * ‖v'‖ ^ (5 / 2 : ℝ)) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    simpa only [g_even] using neg_le_neg hfrac
  have htrunc_le : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (∫ v' in (Metric.ball z₀.v ε)ᶜ, f v') ≤ -(m₀ * (volume S).toReal) := fun ε hε ↦ by
    rw [hneg_even ε hε.1]
    have hS_sub : S ⊆ (Metric.ball (0 : VecSpace 1) ε)ᶜ := fun v' hv' ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hv'
      have hc₀ : ‖c₀‖ = 2 := by
        simp [c₀, norm_smul, coordBasis]
      have htri := norm_sub_norm_le c₀ v'; rw [norm_sub_rev] at htri
      simp only [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_zero_right]
      linarith [hε.2]
    have hneg_mono :
        (∫ v' in S, -g_even v') ≤ ∫ v' in (Metric.ball (0 : VecSpace 1) ε)ᶜ, -g_even v' :=
      setIntegral_mono_set hg_even_int.neg.integrableOn
        (Filter.Eventually.of_forall fun v' ↦ neg_nonneg.mpr (neg_nonpos.mpr (by positivity)))
        (by rw [MeasureTheory.ae_subset, Set.sdiff_eq_empty.mpr hS_sub, measure_empty])
    have hle_S : (∫ v' in (Metric.ball (0 : VecSpace 1) ε)ᶜ, g_even v') ≤
        ∫ v' in S, g_even v' := by
      have hneg := neg_le_neg hneg_mono
      simpa only [integral_neg, neg_neg] using hneg
    calc (∫ v' in (Metric.ball (0 : VecSpace 1) ε)ᶜ, g_even v')
      _ ≤ ∫ v' in S, g_even v' := hle_S
      _ ≤ ∫ _ in S, (-m₀) :=
          setIntegral_mono_on hg_even_int.integrableOn
            (integrableOn_const (hs := measure_ball_lt_top.ne))
            measurableSet_ball hS_bound
      _ = -(m₀ * (volume S).toReal) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def]; ring
  have hL_neg : L ≤ -(m₀ * (volume S).toReal) := by
    refine le_of_tendsto hL ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
    exact htrunc_le ε hε
  have hL_ne : L ≠ 0 := by linarith [mul_pos hm₀ hS_pos]
  have hL' : HasPVVelocityIntegral z₀.v
      (fun v' ↦ ((1 : ℝ) / ‖z₀.v - v'‖ ^ ((1 : ℝ) + 2 * (3 / 4))) * (u ⟨z₀.t, z₀.x, v'⟩ - u z₀))
      L := by
    simpa only [Nat.cast_one] using hL
  refine ⟨u, z₀, ?_, ⟨L, hL'⟩, ?_⟩
  · simpa only [f, Nat.cast_one] using hf_not_int
  · rw [fractionalKineticOp_apply, pvVelocityIntegral_eq_of_tendsto hL, hY0, add_zero]
    exact hL_ne

end Papers.arxiv_2309_16350

