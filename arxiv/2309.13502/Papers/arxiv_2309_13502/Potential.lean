module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshit Goyal, Jean-Philippe P. Richard,
   "Globally Solving a Class of Bilevel Programs with Spatial Price Equilibrium Constraints",
   arXiv:2309.13502, https://arxiv.org/abs/2309.13502. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial Poincaré Potential and Monotone Operator Preliminaries (`arXiv:2309.13502v3`)

Matrix-vector and extended-bound helpers together with symmetric-Jacobian and strict-monotonicity
operators and the repaired radial Poincaré line-integral potential for Section 2 of Goyal and
Richard (`arXiv:2309.13502v3`).

## Main declarations

* `Papers.«arxiv-2309.13502».matVec`: matrix-vector action on `EuclideanSpace ℝ ι`.
* `Papers.«arxiv-2309.13502».untopZero`: finite real extraction on `WithTop ℝ` defaulting to `0`
  at `⊤` (guarded by `IsFiniteBoundMultiplier` on dual multipliers).
* `Papers.«arxiv-2309.13502».HasSymmetricJacobian`: `C¹` operator with self-adjoint Fréchet
  derivative everywhere.
* `Papers.«arxiv-2309.13502».IsStrictlyMonotonePhi` and `phiInv`: global strict monotonicity and
  inverse map on the range of `Φ`.
* `Papers.«arxiv-2309.13502».radialPotentialPhi`: radial Poincaré potential
  `∫ t in 0..1, ⟪Φ (t • y), y⟫_ℝ`, with gradient theorem `hasGradientAt_radialPotentialPhi`,
  strict convexity `strictConvexOn_radialPotentialPhi`, separable specialization
  `radialPotentialPhi_eq_separable`, and affine specialization `radialPotentialPhi_affine`.

## Source correspondence

* `sn-article_normal.tex:472-474` (`assump:JacobSymm`) -> `HasSymmetricJacobian`
* `sn-article_normal.tex:476-480` (`assump:Unique`) -> `IsStrictlyMonotonePhi`
* `sn-article_normal.tex:482-487` (`eq:OPT-follower`) -> `radialPotentialPhi`,
  `hasGradientAt_radialPotentialPhi`, `radialPotentialPhi_eq_separable`
* `sn-article_normal.tex:493-496` (`remark:CvxFollower`) -> `strictConvexOn_radialPotentialPhi`
* `sn-article_normal.tex:729-731` (`sec:AffineCase`) -> `radialPotentialPhi_affine`
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace BigOperators Matrix

namespace Papers.arxiv_2309_13502

/-! ### 1. Matrix-Vector Action and Extended-Real Upper-Bound Helpers -/

section Helpers

variable {κ ι : Type*}

/-- Matrix-vector action on `EuclideanSpace ℝ ι`, wrapping `M *ᵥ v.ofLp` in
`EuclideanSpace ℝ κ`. -/
def matVec [Fintype ι] (M : Matrix κ ι ℝ) (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 (M *ᵥ v.ofLp)

theorem matVec_def [Fintype ι] (M : Matrix κ ι ℝ) (v : EuclideanSpace ℝ ι) :
    matVec M v = WithLp.toLp 2 (M *ᵥ v.ofLp) := by rfl

@[simp]
theorem matVec_apply [Fintype ι] (M : Matrix κ ι ℝ) (v : EuclideanSpace ℝ ι) (i : κ) :
    matVec M v i = (M *ᵥ v.ofLp) i := by rfl

@[simp]
theorem matVec_zero [Fintype ι] (M : Matrix κ ι ℝ) : matVec M 0 = 0 := by
  ext i; simp [matVec_def]

@[simp]
theorem matVec_add [Fintype ι] (M : Matrix κ ι ℝ) (u v : EuclideanSpace ℝ ι) :
    matVec M (u + v) = matVec M u + matVec M v := by
  ext i; simp [matVec_def, Matrix.mulVec_add]

@[simp]
theorem matVec_sub [Fintype ι] (M : Matrix κ ι ℝ) (u v : EuclideanSpace ℝ ι) :
    matVec M (u - v) = matVec M u - matVec M v := by
  ext i; simp [matVec_def, Matrix.mulVec_sub]

@[simp]
theorem matVec_neg [Fintype ι] (M : Matrix κ ι ℝ) (v : EuclideanSpace ℝ ι) :
    matVec M (-v) = -matVec M v := by
  ext i; simp [matVec_def, Matrix.mulVec_neg]

@[simp]
theorem matVec_smul [Fintype ι] (M : Matrix κ ι ℝ) (c : ℝ) (v : EuclideanSpace ℝ ι) :
    matVec M (c • v) = c • matVec M v := by
  ext i; simp [matVec_def, Matrix.mulVec_smul]

/-- Continuous linear map induced by `matVec M` between finite-dimensional Euclidean spaces. -/
def matVecCLM [Fintype κ] [Fintype ι] (M : Matrix κ ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  LinearMap.toContinuousLinearMap
    { toFun := matVec M
      map_add' := matVec_add M
      map_smul' := fun c v ↦ matVec_smul M c v }

@[simp]
theorem matVecCLM_apply [Fintype κ] [Fintype ι] (M : Matrix κ ι ℝ) (v : EuclideanSpace ℝ ι) :
    matVecCLM M v = matVec M v := by
  simp [matVecCLM]

/-- Continuity of `matVec M` between finite-dimensional Euclidean spaces. -/
theorem continuous_matVec [Finite κ] [Fintype ι] (M : Matrix κ ι ℝ) :
    Continuous (matVec M) := by
  let _ : Fintype κ := Fintype.ofFinite κ
  have heq : matVec M = ⇑(matVecCLM M) := funext fun v ↦ (matVecCLM_apply M v).symm
  rw [heq]
  exact (matVecCLM M).continuous

/-- Differentiability of `matVec M` between finite-dimensional Euclidean spaces. -/
theorem differentiable_matVec [Finite κ] [Fintype ι] (M : Matrix κ ι ℝ) :
    Differentiable ℝ (matVec M) := by
  let _ : Fintype κ := Fintype.ofFinite κ
  have heq : matVec M = ⇑(matVecCLM M) := funext fun v ↦ (matVecCLM_apply M v).symm
  rw [heq]
  exact (matVecCLM M).differentiable

/-- Fréchet derivative of `matVec M` at any vector `v`. -/
theorem hasFDerivAt_matVec [Fintype κ] [Fintype ι] (M : Matrix κ ι ℝ) (v : EuclideanSpace ℝ ι) :
    HasFDerivAt (matVec M) (matVecCLM M) v := by
  have heq : matVec M = ⇑(matVecCLM M) := funext fun w ↦ (matVecCLM_apply M w).symm
  rw [heq]
  exact (matVecCLM M).hasFDerivAt

/-- Adjoint identity `⟪u, matVec M v⟫ = ⟪matVec Mᵀ u, v⟫` for `matVec`. -/
theorem inner_matVec_right [Fintype κ] [Fintype ι] (M : Matrix κ ι ℝ)
    (u : EuclideanSpace ℝ κ) (v : EuclideanSpace ℝ ι) :
    ⟪u, matVec M v⟫_ℝ = ⟪matVec Mᵀ u, v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, matVec]
  change (M *ᵥ v.ofLp) ⬝ᵥ u.ofLp = v.ofLp ⬝ᵥ (Mᵀ *ᵥ u.ofLp)
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-- Adjoint identity `⟪matVec M v, u⟫ = ⟪v, matVec Mᵀ u⟫` for `matVec`. -/
theorem inner_matVec_left [Fintype κ] [Fintype ι] (M : Matrix κ ι ℝ)
    (u : EuclideanSpace ℝ κ) (v : EuclideanSpace ℝ ι) :
    ⟪matVec M v, u⟫_ℝ = ⟪v, matVec Mᵀ u⟫_ℝ := by
  rw [real_inner_comm, inner_matVec_right, real_inner_comm]

/-- Finite real value extracted from an extended real upper bound in `WithTop ℝ`, defaulting to
`0` at `⊤` (paired with multipliers that vanish whenever the bound is `⊤`). -/
def untopZero (u : WithTop ℝ) : ℝ := u.untopD 0

theorem untopZero_def (u : WithTop ℝ) : untopZero u = u.untopD 0 := by rfl

@[simp]
theorem untopZero_coe (r : ℝ) : untopZero (r : WithTop ℝ) = r := by
  rw [untopZero_def]; exact WithTop.untopD_coe 0 r

@[simp]
theorem untopZero_top : untopZero (⊤ : WithTop ℝ) = 0 := by
  rw [untopZero_def]; exact WithTop.untopD_top 0

/-- Coercion bound `(r : WithTop ℝ) ≤ u` implies `r ≤ untopZero u` whenever `u ≠ ⊤`. -/
theorem le_untopZero_of_le_ne_top {r : ℝ} {u : WithTop ℝ} (hu : u ≠ ⊤)
    (hle : (r : WithTop ℝ) ≤ u) : r ≤ untopZero u := by
  rcases WithTop.ne_top_iff_exists.mp hu with ⟨a, rfl⟩
  simpa using hle

/-- Equivalence between `(r : WithTop ℝ) ≤ u` and `r ≤ untopZero u` for finite `u ≠ ⊤`. -/
theorem le_withTop_iff_of_ne_top {r : ℝ} {u : WithTop ℝ} (hu : u ≠ ⊤) :
    (r : WithTop ℝ) ≤ u ↔ r ≤ untopZero u := by
  rcases WithTop.ne_top_iff_exists.mp hu with ⟨a, rfl⟩
  simp

/-- Nonnegativity of slack `untopZero u - r` for finite upper bounds `u ≠ ⊤`. -/
theorem sub_nonneg_of_le_withTop {r : ℝ} {u : WithTop ℝ} (hu : u ≠ ⊤)
    (hle : (r : WithTop ℝ) ≤ u) : 0 ≤ untopZero u - r :=
  sub_nonneg.mpr (le_untopZero_of_le_ne_top hu hle)

end Helpers

/-! ### 2. Symmetric-Jacobian Strictly Monotone Operators and Radial Poincaré Potential -/

section PhiInv

/-- Inverse map of an operator `Φ : E → E` on `Set.range Φ`, returning `0` outside the range. -/
def phiInv {E : Type*} [Zero E] (Φ : E → E) (u : E) : E := by
  classical
  exact if hu : u ∈ Set.range Φ then hu.choose else 0

/-- Right-inverse property `Φ (phiInv Φ u) = u` for every `u ∈ Set.range Φ`. -/
theorem apply_phiInv_of_mem_range {E : Type*} [Zero E] {Φ : E → E} {u : E}
    (hu : u ∈ Set.range Φ) : Φ (phiInv Φ u) = u := by
  classical
  simp only [phiInv, dite_eq_left_of_eq_true (eq_true hu)]
  exact hu.choose_spec

end PhiInv

section Potential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ιY : Type*}

/-- Continuous differentiability of `Φ : E → E` together with symmetry of its Fréchet derivative
with respect to the inner product at every point. -/
def HasSymmetricJacobian (Φ : E → E) : Prop :=
  ContDiff ℝ 1 Φ ∧ ∀ y u v : E, ⟪fderiv ℝ Φ y u, v⟫_ℝ = ⟪u, fderiv ℝ Φ y v⟫_ℝ

theorem hasSymmetricJacobian_def (Φ : E → E) :
    HasSymmetricJacobian Φ =
      (ContDiff ℝ 1 Φ ∧ ∀ y u v : E, ⟪fderiv ℝ Φ y u, v⟫_ℝ = ⟪u, fderiv ℝ Φ y v⟫_ℝ) := by rfl

@[simp]
theorem hasSymmetricJacobian_iff {Φ : E → E} :
    HasSymmetricJacobian Φ ↔
      ContDiff ℝ 1 Φ ∧ ∀ y u v : E, ⟪fderiv ℝ Φ y u, v⟫_ℝ = ⟪u, fderiv ℝ Φ y v⟫_ℝ := by
  exact Iff.rfl

/-- Strict monotonicity of `Φ : E → E` on the entire ambient space `Set.univ`. -/
def IsStrictlyMonotonePhi (Φ : E → E) : Prop :=
  GameTheory.IsStrictlyMonotoneOperatorOn Set.univ Φ

theorem isStrictlyMonotonePhi_def (Φ : E → E) :
    IsStrictlyMonotonePhi Φ = GameTheory.IsStrictlyMonotoneOperatorOn Set.univ Φ := by rfl

@[simp]
theorem isStrictlyMonotonePhi_iff {Φ : E → E} :
    IsStrictlyMonotonePhi Φ ↔ ∀ y₁ y₂ : E, y₁ ≠ y₂ → 0 < ⟪Φ y₁ - Φ y₂, y₁ - y₂⟫_ℝ := by
  simp [isStrictlyMonotonePhi_def]

/-- Every globally strictly monotone operator is injective. -/
theorem IsStrictlyMonotonePhi.injective {Φ : E → E} (h : IsStrictlyMonotonePhi Φ) :
    Function.Injective Φ := by
  intro y₁ y₂ heq
  by_contra hne
  have hpos := isStrictlyMonotonePhi_iff.mp h y₁ y₂ hne
  rw [heq, sub_self, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- Left-inverse property `phiInv Φ (Φ y) = y` whenever `Φ` is globally strictly monotone. -/
theorem IsStrictlyMonotonePhi.phiInv_apply {Φ : E → E} (h : IsStrictlyMonotonePhi Φ) (y : E) :
    phiInv Φ (Φ y) = y :=
  h.injective (apply_phiInv_of_mem_range ⟨y, rfl⟩)

/-- Radial Poincaré line-integral potential `ϕ_p(y) = ∫ t in 0..1, ⟪Φ (t • y), y⟫_ℝ`. -/
def radialPotentialPhi (Φ : E → E) (y : E) : ℝ :=
  ∫ t in (0 : ℝ)..1, ⟪Φ (t • y), y⟫_ℝ

theorem radialPotentialPhi_def (Φ : E → E) (y : E) :
    radialPotentialPhi Φ y = ∫ t in (0 : ℝ)..1, ⟪Φ (t • y), y⟫_ℝ := by rfl

@[simp]
theorem radialPotentialPhi_zero (Φ : E → E) : radialPotentialPhi Φ (0 : E) = 0 := by
  simp [radialPotentialPhi_def]

/-- Under `HasSymmetricJacobian Φ` on a complete real inner product space, the gradient of
`radialPotentialPhi Φ` at every `y₀` equals `Φ y₀`. -/
theorem hasGradientAt_radialPotentialPhi [CompleteSpace E] {Φ : E → E}
    (hsymm : HasSymmetricJacobian Φ) (y₀ : E) :
    HasGradientAt (radialPotentialPhi Φ) (Φ y₀) y₀ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let F : E → ℝ → ℝ := fun y t ↦ ⟪Φ (t • y), y⟫_ℝ
  have hF_cd : ContDiff ℝ 1 F.uncurry := by
    have hsmul : ContDiff ℝ 1 (fun p : E × ℝ ↦ p.2 • p.1) :=
      contDiff_snd.smul contDiff_fst
    exact ContDiff.inner ℝ (hsymm.1.comp hsmul) contDiff_fst
  have hF_deriv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (x₀ := y₀) (u := Set.univ) Filter.univ_mem (a := (0 : ℝ)) (b := 1) hF_cd.contDiffOn
  have hΦ_diff : Differentiable ℝ Φ := hsymm.1.differentiable one_ne_zero
  have hΦ_fderiv_cont : Continuous (fun y : E ↦ fderiv ℝ Φ y) :=
    hsymm.1.continuous_fderiv one_ne_zero
  have hF_fderiv : ∀ t : ℝ, HasFDerivAt (fun y : E ↦ F y t)
      (ContinuousLinearMap.comp (innerSL ℝ y₀)
          ((fderiv ℝ Φ (t • y₀)).comp (t • ContinuousLinearMap.id ℝ E)) +
        innerSL ℝ (Φ (t • y₀))) y₀ := fun t ↦ by
    have h1 : HasFDerivAt (fun y : E ↦ Φ (t • y))
        ((fderiv ℝ Φ (t • y₀)).comp (t • ContinuousLinearMap.id ℝ E)) y₀ :=
      (hΦ_diff (t • y₀)).hasFDerivAt.comp y₀ ((hasFDerivAt_id y₀).const_smul t)
    refine (h1.inner ℝ (hasFDerivAt_id y₀)).congr_fderiv ?_
    ext h
    simp [real_inner_comm, real_inner_smul_right]
    ring
  let L : E →L[ℝ] ℝ :=
    ∫ t in (0 : ℝ)..1, fderiv ℝ (fun y : E ↦ F y t) y₀
  have hL_int : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ (fun y : E ↦ F y t) y₀) volume 0 1 := by
    have heq : (fun t : ℝ ↦ fderiv ℝ (fun y : E ↦ F y t) y₀) =
        fun t : ℝ ↦ ContinuousLinearMap.comp (innerSL ℝ y₀)
          ((fderiv ℝ Φ (t • y₀)).comp (t • ContinuousLinearMap.id ℝ E)) +
          innerSL ℝ (Φ (t • y₀)) := funext fun t ↦ (hF_fderiv t).fderiv
    have hcont : Continuous (fun t : ℝ ↦ fderiv ℝ (fun y : E ↦ F y t) y₀) := by
      rw [heq]
      have hΦ_t : Continuous (fun t : ℝ ↦ t • y₀) := continuous_id.smul continuous_const
      have hterm1 : Continuous (fun t : ℝ ↦
          ContinuousLinearMap.comp (innerSL ℝ y₀)
            ((fderiv ℝ Φ (t • y₀)).comp (t • ContinuousLinearMap.id ℝ E))) :=
        (ContinuousLinearMap.isBoundedLinearMap_comp_left (innerSL ℝ y₀)).continuous.comp <|
          (ContinuousLinearMap.compL ℝ E E E).continuous₂.comp₂
            (hΦ_fderiv_cont.comp hΦ_t) (continuous_id.smul continuous_const)
      have hterm2 : Continuous (fun t : ℝ ↦ innerSL ℝ (Φ (t • y₀))) :=
        (innerSL ℝ : E →L[ℝ] StrongDual ℝ E).continuous.comp (hsymm.1.continuous.comp hΦ_t)
      exact hterm1.add hterm2
    exact hcont.intervalIntegrable 0 1
  have hL_eq : L = InnerProductSpace.toDual ℝ E (Φ y₀) := by
    ext h
    have hcomm := (ContinuousLinearMap.apply ℝ ℝ h).intervalIntegral_comp_comm hL_int
    change (ContinuousLinearMap.apply ℝ ℝ h) L = ⟪Φ y₀, h⟫_ℝ
    simp only [L]
    rw [← hcomm]
    have hint_ev : (fun t : ℝ ↦ ((ContinuousLinearMap.apply ℝ ℝ h)
          (fderiv ℝ (fun y ↦ F y t) y₀))) =
        fun t : ℝ ↦ ⟪Φ (t • y₀), h⟫_ℝ + t * ⟪(fderiv ℝ Φ (t • y₀)) y₀, h⟫_ℝ := by
      funext t
      simp only [ContinuousLinearMap.apply_apply, (hF_fderiv t).fderiv, add_apply,
        ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        innerSL_apply_apply]
      have hsymm_t : ⟪y₀, (fderiv ℝ Φ (t • y₀)) (t • h)⟫_ℝ =
          t * ⟪(fderiv ℝ Φ (t • y₀)) y₀, h⟫_ℝ := by
        rw [map_smul, real_inner_smul_right, real_inner_comm, hsymm.2 (t • y₀) h y₀,
          real_inner_comm]
      rw [hsymm_t, add_comm]
    rw [hint_ev]
    let g : ℝ → ℝ := fun t ↦ t * ⟪Φ (t • y₀), h⟫_ℝ
    have hg_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt g
        (⟪Φ (t • y₀), h⟫_ℝ + t * ⟪(fderiv ℝ Φ (t • y₀)) y₀, h⟫_ℝ) t := fun t _ ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ s • y₀) y₀ t := by
        simpa using (hasDerivAt_id t).smul_const y₀
      have hΦ_line : HasDerivAt (fun s : ℝ ↦ Φ (s • y₀)) ((fderiv ℝ Φ (t • y₀)) y₀) t :=
        (hΦ_diff (t • y₀)).hasFDerivAt.comp_hasDerivAt t hline
      have hinn : HasDerivAt (fun s : ℝ ↦ ⟪Φ (s • y₀), h⟫_ℝ)
          ⟪(fderiv ℝ Φ (t • y₀)) y₀, h⟫_ℝ t := by
        simpa [inner_zero_right] using hΦ_line.inner ℝ (hasDerivAt_const t h)
      simpa [g] using (hasDerivAt_id' t).fun_mul hinn
    have hg'_cont : Continuous (fun t : ℝ ↦
        ⟪Φ (t • y₀), h⟫_ℝ + t * ⟪(fderiv ℝ Φ (t • y₀)) y₀, h⟫_ℝ) := by
      have hΦ_t : Continuous (fun t : ℝ ↦ t • y₀) := continuous_id.smul continuous_const
      have hc1 : Continuous (fun t : ℝ ↦ ⟪Φ (t • y₀), h⟫_ℝ) :=
        (hsymm.1.continuous.comp hΦ_t).inner continuous_const
      have hc2 : Continuous (fun t : ℝ ↦ (fderiv ℝ Φ (t • y₀)) y₀) :=
        (ContinuousLinearMap.apply ℝ E y₀).continuous.comp (hΦ_fderiv_cont.comp hΦ_t)
      exact hc1.add (continuous_id.mul (hc2.inner continuous_const))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv
      (hg'_cont.intervalIntegrable 0 1)
    simpa [g] using hftc
  change HasFDerivAt (radialPotentialPhi Φ) (InnerProductSpace.toDual ℝ E (Φ y₀)) y₀
  rw [← hL_eq]
  exact hF_deriv

/-- Fréchet derivative form of `hasGradientAt_radialPotentialPhi`. -/
theorem hasFDerivAt_radialPotentialPhi [CompleteSpace E] {Φ : E → E}
    (hsymm : HasSymmetricJacobian Φ) (y₀ : E) :
    HasFDerivAt (radialPotentialPhi Φ) (InnerProductSpace.toDual ℝ E (Φ y₀)) y₀ :=
  hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_radialPotentialPhi hsymm y₀)

/-- Differentiability of `radialPotentialPhi Φ` under `HasSymmetricJacobian Φ`. -/
theorem differentiable_radialPotentialPhi [CompleteSpace E] {Φ : E → E}
    (hsymm : HasSymmetricJacobian Φ) : Differentiable ℝ (radialPotentialPhi Φ) :=
  fun y ↦ (hasGradientAt_radialPotentialPhi hsymm y).differentiableAt

/-- Continuity of `radialPotentialPhi Φ` under `HasSymmetricJacobian Φ`. -/
theorem continuous_radialPotentialPhi [CompleteSpace E] {Φ : E → E}
    (hsymm : HasSymmetricJacobian Φ) : Continuous (radialPotentialPhi Φ) :=
  (differentiable_radialPotentialPhi hsymm).continuous

/-- Global strict convexity of `radialPotentialPhi Φ` when `Φ` has symmetric Jacobian and is
globally strictly monotone. -/
theorem strictConvexOn_radialPotentialPhi [CompleteSpace E] {Φ : E → E}
    (hsymm : HasSymmetricJacobian Φ) (hstrict : IsStrictlyMonotonePhi Φ) :
    StrictConvexOn ℝ Set.univ (radialPotentialPhi Φ) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ hne a b ha hb hab ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ radialPotentialPhi Φ (y₁ + t • (y₂ - y₁))
  let g' : ℝ → ℝ := fun t ↦ ⟪Φ (y₁ + t • (y₂ - y₁)), y₂ - y₁⟫_ℝ
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ y₁ + s • (y₂ - y₁)) (y₂ - y₁) t := by
      simpa using ((hasDerivAt_id t).smul_const (y₂ - y₁)).const_add y₁
    have hg :=
      (hasGradientAt_radialPotentialPhi hsymm (y₁ + t • (y₂ - y₁))).hasFDerivAt.comp_hasDerivAt
        t hline
    change HasDerivAt g (InnerProductSpace.toDual ℝ E (Φ (y₁ + t • (y₂ - y₁))) (y₂ - y₁)) t at hg
    simpa [g', InnerProductSpace.toDual_apply_apply] using hg
  have hg'_strict : StrictMono g' := by
    intro t₁ t₂ ht
    have hdiff : y₁ + t₂ • (y₂ - y₁) - (y₁ + t₁ • (y₂ - y₁)) = (t₂ - t₁) • (y₂ - y₁) := by
      rw [sub_smul]; abel
    have hpt_ne : y₁ + t₂ • (y₂ - y₁) ≠ y₁ + t₁ • (y₂ - y₁) := by
      intro heq
      have h0 : (t₂ - t₁) • (y₂ - y₁) = 0 := by rw [← hdiff, heq, sub_self]
      rcases smul_eq_zero.mp h0 with h | h
      · linarith
      · exact hne.symm (sub_eq_zero.mp h)
    have hmono := isStrictlyMonotonePhi_iff.mp hstrict _ _ hpt_ne
    rw [hdiff, real_inner_smul_right] at hmono
    have hpos : 0 < ⟪Φ (y₁ + t₂ • (y₂ - y₁)) - Φ (y₁ + t₁ • (y₂ - y₁)), y₂ - y₁⟫_ℝ :=
      pos_of_mul_pos_right hmono (sub_nonneg.mpr ht.le)
    rw [inner_sub_left] at hpos
    exact sub_pos.mp hpos
  have hg_sc : StrictConvexOn ℝ Set.univ g :=
    StrictMonoOn.strictConvexOn_of_deriv convex_univ
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
      fun t _ s _ hts ↦ by rw [(hg_deriv t).deriv, (hg_deriv s).deriv]; exact hg'_strict hts
  have h01 := hg_sc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) zero_ne_one ha hb hab
  have hpt : a • (0 : ℝ) + b • (1 : ℝ) = b := by simp [smul_eq_mul]
  have hpt_y : y₁ + b • (y₂ - y₁) = a • y₁ + b • y₂ := by
    calc y₁ + b • (y₂ - y₁) = (a + b) • y₁ + b • (y₂ - y₁) := by rw [hab, one_smul]
      _ = a • y₁ + b • y₂ := by module
  have hg1 : g 1 = radialPotentialPhi Φ y₂ := by simp [g]
  have hg0 : g 0 = radialPotentialPhi Φ y₁ := by simp [g]
  rw [hpt] at h01
  change radialPotentialPhi Φ (y₁ + b • (y₂ - y₁)) < _ at h01
  rw [hpt_y, hg0, hg1] at h01
  simpa [smul_eq_mul] using h01

/-- Global convexity of `radialPotentialPhi Φ` when `Φ` has symmetric Jacobian and is globally
strictly monotone. -/
theorem convexOn_radialPotentialPhi [CompleteSpace E] {Φ : E → E}
    (hsymm : HasSymmetricJacobian Φ) (hstrict : IsStrictlyMonotonePhi Φ) :
    ConvexOn ℝ Set.univ (radialPotentialPhi Φ) :=
  (strictConvexOn_radialPotentialPhi hsymm hstrict).convexOn

/-- When `Φ` is coordinatewise separable (`(Φ y)_i = Φcoord i (y_i)`), `radialPotentialPhi` equals
the sum of one-dimensional integrals `∑ i, ∫ u in 0..(y i), Φcoord i u`. -/
theorem radialPotentialPhi_eq_separable [Fintype ιY]
    (Φcoord : ιY → ℝ → ℝ) (hcont : ∀ i, Continuous (Φcoord i)) (y : EuclideanSpace ℝ ιY) :
    radialPotentialPhi (fun v : EuclideanSpace ℝ ιY ↦ WithLp.toLp 2 (fun i ↦ Φcoord i (v i))) y =
      ∑ i : ιY, ∫ u in (0 : ℝ)..y i, Φcoord i u := by
  have hinner : ∀ t : ℝ,
      ⟪WithLp.toLp 2 (fun i ↦ Φcoord i ((t • y) i)), y⟫_ℝ =
        ∑ i : ιY, Φcoord i (t * y i) * y i := fun t ↦ by
    simp [PiLp.inner_apply, mul_comm]
  simp_rw [radialPotentialPhi_def, hinner]
  have hint : ∀ i ∈ (Finset.univ : Finset ιY),
      IntervalIntegrable (fun t : ℝ ↦ Φcoord i (t * y i) * y i) volume 0 1 := fun i _ ↦
    (((hcont i).comp (continuous_id.mul continuous_const)).mul continuous_const).intervalIntegrable
      0 1
  rw [intervalIntegral.integral_finsetSum hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_mul_const, mul_comm, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_right, zero_mul, one_mul]

/-- For any affine operator `Φ(y) = R y + r`, `radialPotentialPhi` equals the quadratic form
`(1 / 2) * ⟪y, matVec R y⟫_ℝ + ⟪r, y⟫_ℝ`. -/
theorem radialPotentialPhi_affine [Fintype ιY]
    (R : Matrix ιY ιY ℝ) (r y : EuclideanSpace ℝ ιY) :
    radialPotentialPhi (fun v ↦ matVec R v + r) y =
      (1 / 2 : ℝ) * ⟪y, matVec R y⟫_ℝ + ⟪r, y⟫_ℝ := by
  have hexpand : ∀ t : ℝ, ⟪matVec R (t • y) + r, y⟫_ℝ =
      t * ⟪matVec R y, y⟫_ℝ + ⟪r, y⟫_ℝ := fun t ↦ by
    rw [matVec_smul, inner_add_left, real_inner_smul_left]
  simp_rw [radialPotentialPhi_def, hexpand]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ t * ⟪matVec R y, y⟫_ℝ) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 1
  have hid : ∫ t in (0 : ℝ)..1, t = (1 / 2 : ℝ) := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := fun t _ ↦ by
      convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1
      ring
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (continuous_id.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_add hint1 intervalIntegrable_const,
    intervalIntegral.integral_mul_const, hid, intervalIntegral.integral_const]
  rw [real_inner_comm (matVec R y) y]
  norm_num

end Potential

end Papers.arxiv_2309_13502
