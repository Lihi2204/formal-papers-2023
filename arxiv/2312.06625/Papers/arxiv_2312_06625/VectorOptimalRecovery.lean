module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyan Guo, Chenchen Mou, Xianjin Yang,
   Chao Zhou, "Decoding Mean Field Games from Population and Environment Observations By
   Gaussian Processes", arXiv:2312.06625 (v1), https://arxiv.org/abs/2312.06625. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.MaternSobolev
public import Papers.arxiv_2312_06625.ScalarOptimalRecovery

/-!
# Vector-Valued and Diagonal Product RKHS Optimal Recovery

This module formalizes vector-valued reproducing kernel Hilbert space (RKHS) optimal recovery
and the diagonal product RKHS
`\boldsymbol{\mathcal{U}} = \mathcal{U}_1 \times \dots \times \mathcal{U}_m`
from `Notations*` and Section 2.2 of Guo, Mou, Yang, and Zhou, "Decoding Mean Field Games from
Population and Environment Observations By Gaussian Processes" (`arXiv:2312.06625v1`), under
standard Lean axioms.

## Main declarations

* `DiagProductRKHS`, `DiagProductRKHS.instRKHS`, `DiagProductRKHS.kernel_apply`:
  diagonal product vector-valued RKHS on `PiLp 2 U` with diagonal matrix reproducing kernel.
* `dualDotEval`, `blockDualEval`, `vecCols`, `unvecCols`:
  Hadamard componentwise pairing `\boldsymbol{\phi} \odot \boldsymbol{f}`, matrix pairing
  `[\Phi, \boldsymbol{f}]`, and column concatenation `\overset{\rightarrow}{\boldsymbol{Y}}`.
* `liftComponentFunctional`, `vecDualFamily`, `dualGram_vecDualFamily_apply`,
  `linearIndependent_vecDualFamily_iff`, `posDef_dualGram_vecDualFamily_iff`:
  block-diagonal Gram matrix reduction and linear independence equivalence.
* `dualInterpolant_vecDualFamily_eq_toLp`, `dualInterpolant_vecDualFamily_apply`,
  `norm_dualInterpolant_vecDualFamily_sq`, `existsUnique_optimalRecovery_blockDualEval`:
  vector-valued representer formula and optimal recovery theorem.
* `vecEvalDual`, `existsUnique_optimalRecovery_vecRKHS_pointwise`:
  pointwise optimal recovery in an arbitrary vector-valued `RKHS ℝ H X (EuclideanSpace ℝ (Fin m))`.
* `maternDiagProductRKHS_witness`: non-degenerate Matérn RKHS product instantiation.

## Source correspondence

* `Notations*` (`arXiv:2312.06625v1`): product spaces, `\odot`, `[\Phi, \boldsymbol{u}]`, and
  column vectorization `\overset{\rightarrow}{\boldsymbol{Y}}`.
* Subsection `\ref{sub:GPR:LM}`: general vector-valued RKHS optimal recovery and diagonal
  independent-output reduction (`\eqref{reprefmlve}`).

## Formalization Notes

* In `main.tex` Subsection `\ref{sub:GPR:LM}` (line 377), the squared norm sum over components is
  misprinted with upper limit `N` (`\sum_{i=1}^N \|f_i\|_{\mathcal{U}_i}^2`) instead of `m`
  (`\sum_{i=1}^m \|f_i\|_{\mathcal{U}_i}^2`); `DiagProductRKHS.norm_sq_eq` sums over `Fin m`.
-/

public section

noncomputable section

open InnerProductSpace
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2312_06625

/-! ### 1. Diagonal Product RKHS -/

section DiagProduct

/-- Product RKHS `\boldsymbol{\mathcal{U}} = \mathcal{U}_0 \times \dots \times \mathcal{U}_{m-1}`
modeled on `PiLp 2 U` with componentwise evaluation on `X`. -/
@[ext]
structure DiagProductRKHS (X : Type*) {m : ℕ} (U : Fin m → Type*) where
  /-- The underlying `L²` product element in `PiLp 2 U`. -/
  toPiLp : PiLp 2 U

namespace DiagProductRKHS

section Basic

variable {X : Type*} {m : ℕ} {U : Fin m → Type*}

theorem toPiLp_injective : Function.Injective (toPiLp (X := X) (U := U)) :=
  fun _ _ h ↦ DiagProductRKHS.ext h

end Basic

section Additive

variable {X : Type*} {m : ℕ} {U : Fin m → Type*} [∀ j, NormedAddCommGroup (U j)]

/-- Zero element of `DiagProductRKHS X U`. -/
instance instZero : Zero (DiagProductRKHS X U) where zero := ⟨0⟩
/-- Pointwise addition on `DiagProductRKHS X U`. -/
instance instAdd : Add (DiagProductRKHS X U) where add f g := ⟨f.toPiLp + g.toPiLp⟩
/-- Pointwise negation on `DiagProductRKHS X U`. -/
instance instNeg : Neg (DiagProductRKHS X U) where neg f := ⟨-f.toPiLp⟩
/-- Pointwise subtraction on `DiagProductRKHS X U`. -/
instance instSub : Sub (DiagProductRKHS X U) where sub f g := ⟨f.toPiLp - g.toPiLp⟩
/-- Natural-number scalar multiplication on `DiagProductRKHS X U`. -/
instance instSMulNat : SMul ℕ (DiagProductRKHS X U) where smul n f := ⟨n • f.toPiLp⟩
/-- Integer scalar multiplication on `DiagProductRKHS X U`. -/
instance instSMulInt : SMul ℤ (DiagProductRKHS X U) where smul n f := ⟨n • f.toPiLp⟩

@[simp] theorem toPiLp_zero : (0 : DiagProductRKHS X U).toPiLp = 0 := by rfl
@[simp] theorem toPiLp_add (f g : DiagProductRKHS X U) :
    (f + g).toPiLp = f.toPiLp + g.toPiLp := by rfl
@[simp] theorem toPiLp_neg (f : DiagProductRKHS X U) : (-f).toPiLp = -f.toPiLp := by rfl
@[simp] theorem toPiLp_sub (f g : DiagProductRKHS X U) :
    (f - g).toPiLp = f.toPiLp - g.toPiLp := by rfl

/-- Additive commutative group structure on `DiagProductRKHS X U`. -/
instance instAddCommGroup : AddCommGroup (DiagProductRKHS X U) :=
  fast_instance% toPiLp_injective.addCommGroup _ toPiLp_zero toPiLp_add toPiLp_neg
    toPiLp_sub (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end Additive

section Algebraic

variable {X : Type*} {m : ℕ} {U : Fin m → Type*}
  [∀ j, NormedAddCommGroup (U j)] [∀ j, InnerProductSpace ℝ (U j)]

/-- Real scalar multiplication on `DiagProductRKHS X U`. -/
instance instSMulReal : SMul ℝ (DiagProductRKHS X U) where smul c f := ⟨c • f.toPiLp⟩

@[simp] theorem toPiLp_smul (c : ℝ) (f : DiagProductRKHS X U) :
    (c • f).toPiLp = c • f.toPiLp := by rfl

/-- Real vector space structure on `DiagProductRKHS X U`. -/
instance instModuleReal : Module ℝ (DiagProductRKHS X U) :=
  fast_instance% toPiLp_injective.module ℝ
    { toFun := toPiLp, map_zero' := toPiLp_zero, map_add' := toPiLp_add } toPiLp_smul

/-- Inner product space core on `DiagProductRKHS X U` inherited from `PiLp 2 U`. -/
abbrev innerCore : InnerProductSpace.Core ℝ (DiagProductRKHS X U) where
  inner f g := ⟪f.toPiLp, g.toPiLp⟫_ℝ
  conj_inner_symm f g := by simp [real_inner_comm]
  re_inner_nonneg f := by simp only [RCLike.re_to_real]; exact real_inner_self_nonneg
  definite f hf := DiagProductRKHS.ext (inner_self_eq_zero.mp hf)
  add_left f g h := by simp only [toPiLp_add, inner_add_left]
  smul_left f g r := by simp only [toPiLp_smul, real_inner_smul_left, conj_trivial]

/-- Normed additive commutative group structure on `DiagProductRKHS X U`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (DiagProductRKHS X U) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)

/-- Real inner product space structure on `DiagProductRKHS X U`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (DiagProductRKHS X U) :=
  fast_instance% InnerProductSpace.ofCore innerCore.toCore

/-- Explicit inner product formula on `DiagProductRKHS X U`. -/
theorem inner_def (f g : DiagProductRKHS X U) :
    ⟪f, g⟫_ℝ = ∑ j : Fin m, ⟪f.toPiLp j, g.toPiLp j⟫_ℝ := by
  change ⟪f.toPiLp, g.toPiLp⟫_ℝ = _
  rw [PiLp.inner_apply]

/-- Squared-norm identity `‖f‖^2 = \sum_j ‖f_j‖^2` on `DiagProductRKHS X U`. -/
theorem norm_sq_eq (f : DiagProductRKHS X U) :
    ‖f‖ ^ 2 = ∑ j : Fin m, ‖f.toPiLp j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def]
  exact Finset.sum_congr rfl fun j _ ↦ real_inner_self_eq_norm_sq _

/-- Norm of `f : DiagProductRKHS X U` equals `‖f.toPiLp‖`. -/
theorem norm_eq_norm_toPiLp (f : DiagProductRKHS X U) : ‖f‖ = ‖f.toPiLp‖ := by
  have hsq : ‖f‖ ^ 2 = ‖f.toPiLp‖ ^ 2 := by rw [norm_sq_eq, PiLp.norm_sq_eq_of_L2]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Linear isometry equivalence `DiagProductRKHS X U ≃ₗᵢ[ℝ] PiLp 2 U`. -/
def toPiLpLIE : DiagProductRKHS X U ≃ₗᵢ[ℝ] PiLp 2 U where
  toFun := toPiLp
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := (norm_eq_norm_toPiLp f).symm

/-- Definitional equation for `DiagProductRKHS.toPiLpLIE`. -/
theorem toPiLpLIE_def :
    (toPiLpLIE : DiagProductRKHS X U ≃ₗᵢ[ℝ] PiLp 2 U) =
      { toFun := toPiLp, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        norm_map' := fun f ↦ (norm_eq_norm_toPiLp f).symm } := by rfl

@[simp] theorem toPiLpLIE_apply (f : DiagProductRKHS X U) : toPiLpLIE f = f.toPiLp := by rfl
@[simp] theorem toPiLpLIE_symm_apply (v : PiLp 2 U) :
    (toPiLpLIE (X := X) (U := U)).symm v = ⟨v⟩ := by rfl

/-- Completeness of `DiagProductRKHS X U` whenever every component space `U j` is complete. -/
instance instCompleteSpace [∀ j, CompleteSpace (U j)] : CompleteSpace (DiagProductRKHS X U) := by
  let e := (toPiLpLIE (X := X) (U := U))
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (e.isometry.uniformContinuous.comp_cauchySeq hu)
  refine ⟨e.symm v, ?_⟩
  exact ((e.symm.continuous.tendsto v).comp hv).congr fun n ↦ e.symm_apply_apply (u n)

end Algebraic

section VectorRKHS

variable {X : Type*} {m : ℕ} {U : Fin m → Type*}
  [∀ j, NormedAddCommGroup (U j)] [∀ j, InnerProductSpace ℝ (U j)] [∀ j, RKHS ℝ (U j) X ℝ]

/-- Pointwise evaluation continuous linear map from `DiagProductRKHS X U` to
`EuclideanSpace ℝ (Fin m)`. -/
def evalAtCLM (x : X) :
    DiagProductRKHS X U →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j ↦
      (RKHS.eval (U j) x).comp
        ((PiLp.proj 2 U j).comp
          (toPiLpLIE (X := X) (U := U)).toContinuousLinearEquiv.toContinuousLinearMap))

/-- Evaluation identity for `DiagProductRKHS.evalAtCLM`. -/
theorem evalAtCLM_apply (x : X) (f : DiagProductRKHS X U) :
    evalAtCLM x f = WithLp.toLp 2 fun j ↦ f.toPiLp j x := by
  ext j; simp [evalAtCLM]

/-- Vector-valued RKHS structure on `DiagProductRKHS X U` valued in
`EuclideanSpace ℝ (Fin m)`. -/
instance instRKHS : RKHS ℝ (DiagProductRKHS X U) X (EuclideanSpace ℝ (Fin m)) where
  coeCLM := ContinuousLinearMap.pi fun x ↦ evalAtCLM (X := X) (U := U) x
  coeCLM_injective := by
    intro f g hfg
    refine DiagProductRKHS.ext (PiLp.ext fun j ↦ RKHS.ext fun x ↦ ?_)
    have hx := congrArg (fun h : X → EuclideanSpace ℝ (Fin m) ↦ h x j) hfg
    simpa [evalAtCLM_apply, PiLp.toLp_apply] using hx

/-- Pointwise evaluation of `f : DiagProductRKHS X U` at `x : X`. -/
@[simp]
theorem coe_apply (f : DiagProductRKHS X U) (x : X) :
    f x = WithLp.toLp 2 fun j ↦ f.toPiLp j x := by
  change evalAtCLM x f = _
  exact evalAtCLM_apply x f

/-- Componentwise evaluation of `f : DiagProductRKHS X U` at `x : X` and `j : Fin m`. -/
theorem coe_apply_coord (f : DiagProductRKHS X U) (x : X) (j : Fin m) :
    f x j = f.toPiLp j x := by
  rw [coe_apply, PiLp.toLp_apply]

variable [∀ j, CompleteSpace (U j)]

/-- Reproducing kernel vector `RKHS.kerFun (DiagProductRKHS X U) y v`. -/
theorem kerFun_eq (y : X) (v : EuclideanSpace ℝ (Fin m)) :
    RKHS.kerFun (DiagProductRKHS X U) y v =
      ⟨WithLp.toLp 2 fun j ↦ v j • RKHS.scalarKer (U j) y⟩ := by
  refine ext_inner_right ℝ fun f ↦ ?_
  rw [RKHS.kerFun_inner, inner_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [PiLp.toLp_apply, real_inner_smul_left, RKHS.inner_scalarKer_left, mul_comm]

/-- Diagonal reproducing kernel identity:
`RKHS.kernel (DiagProductRKHS X U) x y v` multiplies each coordinate `v j` by
`RKHS.kernel (U j) x y 1`. -/
@[simp]
theorem kernel_apply (x y : X) (v : EuclideanSpace ℝ (Fin m)) :
    RKHS.kernel (DiagProductRKHS X U) x y v =
      WithLp.toLp 2 fun j ↦ RKHS.kernel (U j) x y 1 * v j := by
  rw [← RKHS.kerFun_apply, kerFun_eq, coe_apply]
  ext j
  simp [RKHS.scalarKer_apply, mul_comm]

end VectorRKHS

end DiagProductRKHS

end DiagProduct

/-! ### 2. Block Dual Evaluation and Vector-Valued Optimal Recovery -/

section VectorOptimalRecovery

variable {X ι : Type*} {m : ℕ} (U : Fin m → Type*)
  [∀ j, NormedAddCommGroup (U j)] [∀ j, InnerProductSpace ℝ (U j)]

/-- Componentwise dual pairing `\boldsymbol{\phi} \odot \boldsymbol{f}` of a componentwise
functional vector `\phi : (j : Fin m) → (U j →L[ℝ] ℝ)` and `f : DiagProductRKHS X U`. -/
def dualDotEval (φ : (j : Fin m) → (U j →L[ℝ] ℝ)) (f : DiagProductRKHS X U) : Fin m → ℝ :=
  fun j ↦ φ j (f.toPiLp j)

/-- Definitional equation for `dualDotEval`. -/
theorem dualDotEval_def (φ : (j : Fin m) → (U j →L[ℝ] ℝ)) (f : DiagProductRKHS X U) :
    dualDotEval U φ f = fun j ↦ φ j (f.toPiLp j) := by rfl

@[simp, grind =]
theorem dualDotEval_apply (φ : (j : Fin m) → (U j →L[ℝ] ℝ)) (f : DiagProductRKHS X U)
    (j : Fin m) : dualDotEval U φ f j = φ j (f.toPiLp j) := by rfl

/-- Block dual evaluation matrix `[\Phi, \boldsymbol{f}]` whose `i`-th column is
`\boldsymbol{\phi}_i \odot \boldsymbol{f}`. -/
def blockDualEval (Φ : (i : ι) → (j : Fin m) → (U j →L[ℝ] ℝ))
    (f : DiagProductRKHS X U) : Matrix (Fin m) ι ℝ :=
  Matrix.of fun j i ↦ dualDotEval U (Φ i) f j

/-- Definitional equation for `blockDualEval`. -/
theorem blockDualEval_def (Φ : (i : ι) → (j : Fin m) → (U j →L[ℝ] ℝ))
    (f : DiagProductRKHS X U) :
    blockDualEval U Φ f = Matrix.of fun j i ↦ dualDotEval U (Φ i) f j := by rfl

@[simp, grind =]
theorem blockDualEval_apply (Φ : (i : ι) → (j : Fin m) → (U j →L[ℝ] ℝ))
    (f : DiagProductRKHS X U) (j : Fin m) (i : ι) :
    blockDualEval U Φ f j i = Φ i j (f.toPiLp j) := by rfl

/-- Column concatenation `\overset{\rightarrow}{Y}` of an `m × \iota` matrix `Y`, indexed by
`(i, j) : \iota \times \mathrm{Fin}\,m`. -/
def vecCols (Y : Matrix (Fin m) ι ℝ) : ι × Fin m → ℝ := fun p ↦ Y p.2 p.1

/-- Definitional equation for `vecCols`. -/
theorem vecCols_def (Y : Matrix (Fin m) ι ℝ) : vecCols Y = fun p ↦ Y p.2 p.1 := by rfl

@[simp, grind =]
theorem vecCols_apply (Y : Matrix (Fin m) ι ℝ) (i : ι) (j : Fin m) :
    vecCols Y (i, j) = Y j i := by rfl

/-- Inverse of `vecCols`: reshapes a vector indexed by `\iota \times \mathrm{Fin}\,m` into an
`m × \iota` matrix. -/
def unvecCols (v : ι × Fin m → ℝ) : Matrix (Fin m) ι ℝ := Matrix.of fun j i ↦ v (i, j)

/-- Definitional equation for `unvecCols`. -/
theorem unvecCols_def (v : ι × Fin m → ℝ) : unvecCols v = Matrix.of fun j i ↦ v (i, j) := by rfl

@[simp, grind =]
theorem unvecCols_apply (v : ι × Fin m → ℝ) (j : Fin m) (i : ι) :
    unvecCols v j i = v (i, j) := by rfl

@[simp] theorem unvecCols_vecCols (Y : Matrix (Fin m) ι ℝ) : unvecCols (vecCols Y) = Y := by
  ext j i; simp

@[simp] theorem vecCols_unvecCols (v : ι × Fin m → ℝ) : vecCols (unvecCols v) = v := by
  ext ⟨i, j⟩; simp

theorem vecCols_injective : Function.Injective (vecCols (ι := ι) (m := m)) := by
  intro Y₁ Y₂ h; simpa using congrArg unvecCols h

/-- Lifts a component functional `\psi : U_j \to_L \mathbb{R}` to `DiagProductRKHS X U`. -/
def liftComponentFunctional (j : Fin m) (ψ : U j →L[ℝ] ℝ) :
    DiagProductRKHS X U →L[ℝ] ℝ :=
  ψ.comp ((PiLp.proj 2 U j).comp
    (DiagProductRKHS.toPiLpLIE (X := X) (U := U)).toContinuousLinearEquiv.toContinuousLinearMap)

/-- Definitional equation for `liftComponentFunctional`. -/
theorem liftComponentFunctional_def (j : Fin m) (ψ : U j →L[ℝ] ℝ) :
    liftComponentFunctional (X := X) U j ψ =
      ψ.comp ((PiLp.proj 2 U j).comp
        (ContinuousLinearEquiv.toContinuousLinearMap
          (DiagProductRKHS.toPiLpLIE (X := X) (U := U)).toContinuousLinearEquiv)) := by rfl

@[simp, grind =]
theorem liftComponentFunctional_apply (j : Fin m) (ψ : U j →L[ℝ] ℝ)
    (f : DiagProductRKHS X U) :
    liftComponentFunctional (X := X) U j ψ f = ψ (f.toPiLp j) := by
  simp [liftComponentFunctional_def]

/-- Column concatenation `\overset{\rightarrow}{\Phi}` of the block functional matrix `\Phi` as
a family of continuous linear functionals on `DiagProductRKHS X U`. -/
def vecDualFamily (Φ : (i : ι) → (j : Fin m) → (U j →L[ℝ] ℝ)) :
    ι × Fin m → (DiagProductRKHS X U →L[ℝ] ℝ) :=
  fun p ↦ liftComponentFunctional (X := X) U p.2 (Φ p.1 p.2)

/-- Definitional equation for `vecDualFamily`. -/
theorem vecDualFamily_def (Φ : (i : ι) → (j : Fin m) → (U j →L[ℝ] ℝ)) :
    vecDualFamily (X := X) U Φ =
      fun p ↦ liftComponentFunctional (X := X) U p.2 (Φ p.1 p.2) := by rfl

@[simp, grind =]
theorem vecDualFamily_apply (Φ : (i : ι) → (j : Fin m) → (U j →L[ℝ] ℝ))
    (p : ι × Fin m) (f : DiagProductRKHS X U) :
    vecDualFamily (X := X) U Φ p f = Φ p.1 p.2 (f.toPiLp p.2) := by
  simp [vecDualFamily_def]

@[simp]
theorem dualEval_vecDualFamily (Φ : (i : ι) → (j : Fin m) → (U j →L[ℝ] ℝ))
    (f : DiagProductRKHS X U) :
    dualEval (DiagProductRKHS X U) (vecDualFamily (X := X) U Φ) f =
      vecCols (blockDualEval U Φ f) := by
  ext ⟨i, j⟩; simp

/-- Linear independence of `vecDualFamily U Φ` is equivalent to componentwise linear independence
in each channel `j : Fin m`. -/
theorem linearIndependent_vecDualFamily_iff (Φ : (i : ι) → (j : Fin m) → (U j →L[ℝ] ℝ)) :
    LinearIndependent ℝ (vecDualFamily (X := X) U Φ) ↔
      ∀ j : Fin m, LinearIndependent ℝ (fun i ↦ Φ i j) := by
  rw [linearIndependent_iff]
  simp_rw [linearIndependent_iff]
  constructor
  · intro h j l hl
    have hinj : Function.Injective (fun i : ι ↦ (i, j)) :=
      fun _ _ hab ↦ (Prod.ext_iff.mp hab).1
    let L : ι × Fin m →₀ ℝ := l.mapDomain (fun i ↦ (i, j))
    have hL0 : (Finsupp.linearCombination ℝ (vecDualFamily (X := X) U Φ)) L = 0 := by
      ext f
      rw [Finsupp.linearCombination_apply]
      dsimp only [L]
      rw [Finsupp.sum_mapDomain_index (h := fun i a ↦ a • vecDualFamily (X := X) U Φ i)
        (fun _ ↦ zero_smul ℝ _) (fun _ _ _ ↦ add_smul _ _ _)]
      have hl_f := congrArg (fun ψ : U j →L[ℝ] ℝ ↦ ψ (f.toPiLp j)) hl
      rw [Finsupp.linearCombination_apply] at hl_f
      simpa [Finsupp.sum, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
        zero_apply] using hl_f
    ext i
    have hi := congrArg (fun s : ι × Fin m →₀ ℝ ↦ s (i, j)) (h L hL0)
    rw [Finsupp.zero_apply, Finsupp.mapDomain_apply, Finsupp.sum] at hi
    by_cases him : i ∈ l.support
    · rw [Finset.sum_eq_single_of_mem i him (f := fun a ↦ (Finsupp.single (a, j) (l a)) (i, j))
          fun a _ ha ↦ Finsupp.single_eq_of_ne (fun h ↦ ha (Prod.ext_iff.mp h).1.symm),
        Finsupp.single_eq_same] at hi
      exact hi
    · rw [Finsupp.notMem_support_iff.mp him]
      rfl
  · intro h L hL0
    ext ⟨i, j⟩
    have hinj : Function.Injective (fun a : ι ↦ (a, j)) :=
      fun _ _ hab ↦ (Prod.ext_iff.mp hab).1
    let l : ι →₀ ℝ := Finsupp.comapDomain (fun a ↦ (a, j)) L hinj.injOn
    have hl0 : (Finsupp.linearCombination ℝ (fun i ↦ Φ i j)) l = 0 := by
      ext u
      let f : DiagProductRKHS X U := ⟨PiLp.single 2 j u⟩
      have hf := congrArg (fun ψ : DiagProductRKHS X U →L[ℝ] ℝ ↦ ψ f) hL0
      rw [Finsupp.linearCombination_apply] at hf ⊢
      simp only [Finsupp.sum, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
        zero_apply] at hf ⊢
      have hl_eq : ∑ x ∈ l.support, l x * (Φ x j) u =
          ∑ p ∈ L.support, L p * (Φ p.1 p.2) (f.toPiLp p.2) := by
        rw [← Finset.sum_filter_add_sum_filter_not L.support (fun p : ι × Fin m ↦ p.2 = j)]
        have hzero : ∑ p ∈ L.support with ¬ p.2 = j, L p * (Φ p.1 p.2) (f.toPiLp p.2) = 0 := by
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hpne : p.2 ≠ j := (Finset.mem_filter.mp hp).2
          simp [f, PiLp.single_eq_of_ne 2 hpne]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun x _ ↦ (x, j)) ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter, Finsupp.mem_support_iff]
          exact ⟨by simpa [l] using hx, rfl⟩
        · intro x₁ _ x₂ _ h12; exact (Prod.ext_iff.mp h12).1
        · rintro ⟨a, k⟩ hak
          simp only [Finset.mem_filter, Finsupp.mem_support_iff] at hak
          rcases hak with ⟨ha, rfl⟩
          exact ⟨a, by simpa [l] using ha, rfl⟩
        · intro x _
          simp [f, l]
      rw [hl_eq]
      simpa [vecDualFamily_apply] using hf
    have hi := congrArg (fun s : ι →₀ ℝ ↦ s i) (h j l hl0)
    simpa [l] using hi

variable [∀ j, CompleteSpace (U j)]

/-- The Riesz representer of a lifted component functional sits in the `j`-th coordinate. -/
@[simp]
theorem dualRep_liftComponentFunctional (j : Fin m) (ψ : U j →L[ℝ] ℝ) :
    dualRep (DiagProductRKHS X U) (liftComponentFunctional (X := X) U j ψ) =
      ⟨PiLp.single 2 j (dualRep (U j) ψ)⟩ := by
  refine ext_inner_right ℝ fun f ↦ ?_
  rw [inner_dualRep_left, liftComponentFunctional_apply, DiagProductRKHS.inner_def,
    Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [PiLp.single_eq_of_ne 2 hk]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Componentwise Riesz evaluation of `dualRep (DiagProductRKHS X U) (vecDualFamily U Φ p)` in an
RKHS. -/
theorem dualRep_vecDualFamily_apply [∀ j, RKHS ℝ (U j) X ℝ]
    (Φ : (i : ι) → (j : Fin m) → (U j →L[ℝ] ℝ)) (i : ι) (j : Fin m) (x : X) :
    dualRep (DiagProductRKHS X U) (vecDualFamily (X := X) U Φ (i, j)) x =
      EuclideanSpace.single j (dualKerVec (U j) (fun k ↦ Φ k j) x i) := by
  rw [vecDualFamily_def]
  dsimp only
  rw [dualRep_liftComponentFunctional, DiagProductRKHS.coe_apply]
  ext k
  by_cases hkj : k = j
  · subst hkj
    rw [dualKerVec_apply_eq_dualRep]
    simp [EuclideanSpace.single]
  · simp [EuclideanSpace.single, hkj]

/-- The Gram matrix `dualGram (DiagProductRKHS X U) (vecDualFamily U Φ)` is block-diagonal across
the output channels `j : Fin m`. -/
theorem dualGram_vecDualFamily_apply (Φ : (i : ι) → (j : Fin m) → (U j →L[ℝ] ℝ))
    (i₁ i₂ : ι) (j₁ j₂ : Fin m) :
    dualGram (DiagProductRKHS X U) (vecDualFamily (X := X) U Φ) (i₁, j₁) (i₂, j₂) =
      if j₁ = j₂ then dualGram (U j₁) (fun i ↦ Φ i j₁) i₁ i₂ else 0 := by
  rw [dualGram_apply_eq_apply, vecDualFamily_apply, vecDualFamily_def]
  dsimp only
  rw [dualRep_liftComponentFunctional]
  by_cases h : j₁ = j₂
  · subst h
    simp [dualRep_symm]
  · simp [h]

/-- Positive definiteness of the vectorized Gram matrix is equivalent to channelwise positive
definiteness. -/
theorem posDef_dualGram_vecDualFamily_iff (Φ : (i : ι) → (j : Fin m) → (U j →L[ℝ] ℝ)) :
    (dualGram (DiagProductRKHS X U) (vecDualFamily (X := X) U Φ)).PosDef ↔
      ∀ j : Fin m, (dualGram (U j) (fun i ↦ Φ i j)).PosDef := by
  rw [posDef_dualGram_iff_linearIndependent, linearIndependent_vecDualFamily_iff]
  simp_rw [posDef_dualGram_iff_linearIndependent]

section BlockRepresenter

variable [Fintype ι] [DecidableEq ι]

/-- Under channelwise positive definiteness, the inverse vectorized Gram matrix acts
channelwise. -/
theorem dualGram_vecDualFamily_inv_mulVec
    {Φ : (i : ι) → (j : Fin m) → (U j →L[ℝ] ℝ)}
    (hGram : ∀ j : Fin m, (dualGram (U j) (fun i ↦ Φ i j)).PosDef)
    (Y : Matrix (Fin m) ι ℝ) (i : ι) (j : Fin m) :
    ((dualGram (DiagProductRKHS X U) (vecDualFamily (X := X) U Φ))⁻¹ *ᵥ vecCols Y) (i, j) =
      ((dualGram (U j) (fun k ↦ Φ k j))⁻¹ *ᵥ (fun k ↦ Y j k)) i := by
  let G := dualGram (DiagProductRKHS X U) (vecDualFamily (X := X) U Φ)
  have hG : G.PosDef := (posDef_dualGram_vecDualFamily_iff U Φ).mpr hGram
  let c : ι × Fin m → ℝ := fun p ↦ ((dualGram (U p.2) (fun k ↦ Φ k p.2))⁻¹ *ᵥ
    (fun k ↦ Y p.2 k)) p.1
  have hmul : G *ᵥ c = vecCols Y := by
    ext ⟨i₁, j₁⟩
    simp only [G, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, dualGram_vecDualFamily_apply]
    rw [Finset.sum_comm, Finset.sum_eq_single j₁]
    · simp only [↓reduceIte, vecCols_apply]
      have hc := congrFun (dualGram_mulVec_inv_mulVec (hGram j₁) (fun k ↦ Y j₁ k)) i₁
      simpa [c, Matrix.mulVec, dotProduct] using hc
    · intro j₂ _ hj₂; simp [hj₂.symm]
    · intro hj₁; exact (hj₁ (Finset.mem_univ j₁)).elim
  have hinv := congrArg (fun v ↦ G⁻¹ *ᵥ v) hmul
  rw [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit),
    Matrix.one_mulVec] at hinv
  exact congrFun hinv.symm (i, j)

/-- Exact componentwise decomposition of the vector-valued RKHS interpolant
`dualInterpolant (DiagProductRKHS X U) (vecDualFamily U Φ) (vecCols Y)`. -/
theorem dualInterpolant_vecDualFamily_eq_toLp
    {Φ : (i : ι) → (j : Fin m) → (U j →L[ℝ] ℝ)}
    (hGram : ∀ j : Fin m, (dualGram (U j) (fun i ↦ Φ i j)).PosDef)
    (Y : Matrix (Fin m) ι ℝ) :
    dualInterpolant (DiagProductRKHS X U) (vecDualFamily (X := X) U Φ) (vecCols Y) =
      ⟨WithLp.toLp 2 fun j ↦ dualInterpolant (U j) (fun i ↦ Φ i j) (fun i ↦ Y j i)⟩ := by
  refine DiagProductRKHS.ext (PiLp.ext fun j ↦ ?_)
  change ((PiLp.proj 2 U j : PiLp 2 U →L[ℝ] U j) (DiagProductRKHS.toPiLpLIE
    (dualInterpolant (DiagProductRKHS X U) (vecDualFamily (X := X) U Φ) (vecCols Y)))) =
    dualInterpolant (U j) (fun i ↦ Φ i j) (fun i ↦ Y j i)
  rw [dualInterpolant_def, dualInterpolant_def, map_sum, map_sum]
  simp only [map_smul, DiagProductRKHS.toPiLpLIE_apply, PiLp.proj_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dualGram_vecDualFamily_inv_mulVec U hGram Y i j]
    simp [vecDualFamily_def]
  · intro k _ hk
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [show vecDualFamily (X := X) U Φ (i, k) =
      liftComponentFunctional (X := X) U k (Φ i k) from rfl,
      dualRep_liftComponentFunctional]
    simp [Pi.single_eq_of_ne hk.symm]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Vector-valued representer evaluation formula matching
`K(x, \vec{\Phi}) K(\vec{\Phi}, \vec{\Phi})^{-1} \vec{Y}`. -/
theorem dualInterpolant_vecDualFamily_apply [∀ j, RKHS ℝ (U j) X ℝ]
    {Φ : (i : ι) → (j : Fin m) → (U j →L[ℝ] ℝ)}
    (hGram : ∀ j : Fin m, (dualGram (U j) (fun i ↦ Φ i j)).PosDef)
    (Y : Matrix (Fin m) ι ℝ) (x : X) :
    dualInterpolant (DiagProductRKHS X U) (vecDualFamily (X := X) U Φ) (vecCols Y) x =
      WithLp.toLp 2 ((Matrix.of fun j (p : ι × Fin m) ↦
        (dualRep (DiagProductRKHS X U) (vecDualFamily (X := X) U Φ p) x) j) *ᵥ
        ((dualGram (DiagProductRKHS X U) (vecDualFamily (X := X) U Φ))⁻¹ *ᵥ vecCols Y)) := by
  rw [dualInterpolant_vecDualFamily_eq_toLp U hGram Y, DiagProductRKHS.coe_apply]
  ext j
  change dualInterpolant (U j) (fun i ↦ Φ i j) (fun i ↦ Y j i) x =
    ∑ p : ι × Fin m, ((dualRep (DiagProductRKHS X U)
      (vecDualFamily (X := X) U Φ p) x) j) * ((dualGram (DiagProductRKHS X U)
      (vecDualFamily (X := X) U Φ))⁻¹ *ᵥ vecCols Y) p
  rw [dualInterpolant_apply, dotProduct, Fintype.sum_prod_type, Finset.sum_comm,
    Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dualRep_vecDualFamily_apply, EuclideanSpace.single, PiLp.single_eq_same,
      dualGram_vecDualFamily_inv_mulVec U hGram Y i j]
  · intro k _ hk
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [dualRep_vecDualFamily_apply, EuclideanSpace.single, PiLp.single_eq_of_ne 2 hk.symm,
      zero_mul]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Exact quadratic norm decomposition `‖f^\dagger‖^2 = \sum_j ‖f_j^\dagger‖^2` for
vector-valued optimal recovery. -/
theorem norm_dualInterpolant_vecDualFamily_sq
    {Φ : (i : ι) → (j : Fin m) → (U j →L[ℝ] ℝ)}
    (hGram : ∀ j : Fin m, (dualGram (U j) (fun i ↦ Φ i j)).PosDef)
    (Y : Matrix (Fin m) ι ℝ) :
    ‖dualInterpolant (DiagProductRKHS X U) (vecDualFamily (X := X) U Φ) (vecCols Y)‖ ^ 2 =
      ∑ j : Fin m, ‖dualInterpolant (U j) (fun i ↦ Φ i j) (fun i ↦ Y j i)‖ ^ 2 := by
  rw [dualInterpolant_vecDualFamily_eq_toLp U hGram Y, DiagProductRKHS.norm_sq_eq]

end BlockRepresenter

/-- Vector-valued optimal recovery theorem: minimizing `‖f‖^2` on `DiagProductRKHS X U`
subject to `[\Phi, f] = Y` admits a unique minimizer given componentwise by scalar optimal
recovery in each `U j`. -/
theorem existsUnique_optimalRecovery_blockDualEval [Finite ι]
    {Φ : (i : ι) → (j : Fin m) → (U j →L[ℝ] ℝ)}
    (hGram : ∀ j : Fin m, (dualGram (U j) (fun i ↦ Φ i j)).PosDef)
    (Y : Matrix (Fin m) ι ℝ) :
    ∃! f_star : DiagProductRKHS X U, blockDualEval U Φ f_star = Y ∧
      ∀ f : DiagProductRKHS X U, blockDualEval U Φ f = Y → ‖f_star‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hG : (dualGram (DiagProductRKHS X U) (vecDualFamily (X := X) U Φ)).PosDef :=
    (posDef_dualGram_vecDualFamily_iff U Φ).mpr hGram
  obtain ⟨f_star, ⟨hf_eq, hf_min⟩, hf_uniq⟩ := existsUnique_optimalRecovery hG (vecCols Y)
  have hiff : ∀ f : DiagProductRKHS X U,
      blockDualEval U Φ f = Y ↔
        dualEval (DiagProductRKHS X U) (vecDualFamily (X := X) U Φ) f = vecCols Y := fun f ↦ by
    rw [dualEval_vecDualFamily]
    exact ⟨fun h ↦ h ▸ rfl, fun h ↦ vecCols_injective h⟩
  exact ⟨f_star, ⟨(hiff f_star).mpr hf_eq, fun f hf ↦ hf_min f ((hiff f).mp hf)⟩,
    fun g ⟨hg, hmin⟩ ↦ hf_uniq g ⟨(hiff g).mp hg, fun f hf ↦ hmin f ((hiff f).mpr hf)⟩⟩

end VectorOptimalRecovery

section GeneralVectorRKHS

variable {X ι : Type*} {m : ℕ} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [RKHS ℝ H X (EuclideanSpace ℝ (Fin m))]

/-- Coordinate evaluation functional `f ↦ (f (x_nodes i)) j` in a general vector-valued RKHS. -/
def vecEvalDual (x_nodes : ι → X) : ι × Fin m → (H →L[ℝ] ℝ) :=
  fun p ↦ (EuclideanSpace.proj p.2).comp (RKHS.eval H (x_nodes p.1))

theorem vecEvalDual_def (x_nodes : ι → X) :
    vecEvalDual H x_nodes =
      fun p ↦ (EuclideanSpace.proj p.2).comp (RKHS.eval H (x_nodes p.1)) := by rfl

@[simp, grind =]
theorem vecEvalDual_apply (x_nodes : ι → X) (i : ι) (j : Fin m) (f : H) :
    vecEvalDual H x_nodes (i, j) f = f (x_nodes i) j := by
  simp [vecEvalDual_def]

variable [CompleteSpace H]

/-- The Riesz representer of `vecEvalDual H x_nodes (i, j)` is
`RKHS.kerFun H (x_nodes i) (EuclideanSpace.single j 1)`. -/
@[simp]
theorem dualRep_vecEvalDual (x_nodes : ι → X) (i : ι) (j : Fin m) :
    dualRep H (vecEvalDual H x_nodes (i, j)) =
      RKHS.kerFun H (x_nodes i) (EuclideanSpace.single j 1) := by
  refine ext_inner_right ℝ fun f ↦ ?_
  rw [inner_dualRep_left, vecEvalDual_apply, RKHS.kerFun_inner, EuclideanSpace.inner_single_left]
  simp

/-- The Gram matrix of `vecEvalDual H x_nodes` is the block matrix with entries
`(RKHS.kernel H (x_nodes i₂) (x_nodes i₁) (EuclideanSpace.single j₂ 1)) j₁`. -/
theorem dualGram_vecEvalDual_apply (x_nodes : ι → X) (i₁ i₂ : ι) (j₁ j₂ : Fin m) :
    dualGram H (vecEvalDual H x_nodes) (i₁, j₁) (i₂, j₂) =
      RKHS.kernel H (x_nodes i₁) (x_nodes i₂) (EuclideanSpace.single j₂ 1) j₁ := by
  rw [dualGram_apply_eq_apply, vecEvalDual_apply, dualRep_vecEvalDual, RKHS.kerFun_apply]

/-- General vector-valued RKHS pointwise optimal recovery theorem: when the block kernel
collocation matrix `dualGram H (vecEvalDual H x_nodes)` is positive definite, there is a unique
minimizer `f_star = dualInterpolant H (vecEvalDual H x_nodes) (vecCols Y)` of `‖f‖^2` subject to
`f (x_nodes i) = WithLp.toLp 2 (fun j ↦ Y j i)`. -/
theorem existsUnique_optimalRecovery_vecRKHS_pointwise [Finite ι] {x_nodes : ι → X}
    (hGram : (dualGram H (vecEvalDual H x_nodes)).PosDef) (Y : Matrix (Fin m) ι ℝ) :
    ∃! f_star : H, (∀ i : ι, f_star (x_nodes i) = WithLp.toLp 2 fun j ↦ Y j i) ∧
      ∀ f : H, (∀ i : ι, f (x_nodes i) = WithLp.toLp 2 fun j ↦ Y j i) →
        ‖f_star‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  obtain ⟨f_star, ⟨hfev, hfmin⟩, hfuniq⟩ := existsUnique_optimalRecovery hGram (vecCols Y)
  have hiff : ∀ f : H, (∀ i : ι, f (x_nodes i) = WithLp.toLp 2 fun j ↦ Y j i) ↔
      dualEval H (vecEvalDual H x_nodes) f = vecCols Y := fun f ↦ by
    constructor
    · intro h; ext ⟨i, j⟩; simp [h i]
    · intro h i; ext j
      have hij := congrFun h (i, j)
      simp only [dualEval_apply, vecEvalDual_apply, vecCols_apply] at hij
      exact hij
  exact ⟨f_star, ⟨(hiff f_star).mpr hfev, fun f hf ↦ hfmin f ((hiff f).mp hf)⟩,
    fun g ⟨hg, hmin⟩ ↦ hfuniq g ⟨(hiff g).mp hg, fun f hf ↦ hmin f ((hiff f).mpr hf)⟩⟩

end GeneralVectorRKHS

section MaternWitness

/-- Non-degenerate intended-domain witness for scalar and diagonal product Matérn RKHS optimal
recovery on `EuclideanSpace ℝ (Fin 1)` with smoothness `ν = 1 / 2` and scale `a = 1`. -/
theorem maternDiagProductRKHS_witness :
    let E := EuclideanSpace ℝ (Fin 1)
    let hν : (0 : ℝ) < 1 / 2 := by norm_num
    let ha : (0 : ℝ) < 1 := by norm_num
    let U₁ := Real.MaternRKHS E hν ha
    let U := fun _ : Fin 2 ↦ U₁
    let x_nodes : Fin 2 → E := ![0, WithLp.toLp 2 ![1]]
    let Φ : (i : Fin 2) → (j : Fin 2) → (U j →L[ℝ] ℝ) := fun i j ↦ RKHS.eval (U j) (x_nodes i)
    let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1]]
    let f_star :=
      dualInterpolant (DiagProductRKHS E U) (vecDualFamily (X := E) U Φ) (vecCols Y)
    Nontrivial (DiagProductRKHS E U) ∧
      (∀ j : Fin 2, (dualGram (U j) (fun i ↦ Φ i j)).PosDef) ∧
      blockDualEval U Φ f_star = Y ∧
      f_star ≠ 0 ∧
      0 < ‖f_star‖ ^ 2 ∧
      ‖f_star‖ ^ 2 =
        ‖dualInterpolant U₁ (fun i ↦ RKHS.eval U₁ (x_nodes i)) ![1, 0]‖ ^ 2 +
        ‖dualInterpolant U₁ (fun i ↦ RKHS.eval U₁ (x_nodes i)) ![0, 1]‖ ^ 2 ∧
      (∀ f : DiagProductRKHS E U, blockDualEval U Φ f = Y → ‖f_star‖ ^ 2 ≤ ‖f‖ ^ 2) := by
  intro E hν ha U₁ U x_nodes Φ Y f_star
  have hx_inj : Function.Injective x_nodes := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try rfl
    · exfalso; have h0 := congrArg (fun v : E ↦ v 0) hij; simp [x_nodes] at h0
    · exfalso; have h0 := congrArg (fun v : E ↦ v 0) hij; simp [x_nodes] at h0
  have hK_spd : Matrix.IsStrictlyPosDefKernel (fun a b : E ↦ RKHS.kernel U₁ a b 1) := by
    have hker_eq : (fun a b : E ↦ RKHS.kernel U₁ a b 1) = RadialBasis.maternC0Kernel 1 := by
      ext a b
      dsimp only [U₁]
      rw [Real.kernel_maternRKHS_one hν ha, Real.maternCorrelation_one_half ha]
      simp [RadialBasis.maternC0Kernel_def, RadialBasis.maternC0Profile_def]
    rw [hker_eq]
    exact RadialBasis.isStrictlyPosDefKernel_maternC0Kernel ha
  have hGram : ∀ j : Fin 2, (dualGram (U j) (fun i ↦ Φ i j)).PosDef := fun j ↦ by
    change (dualGram U₁ (fun i ↦ RKHS.eval U₁ (x_nodes i))).PosDef
    rw [dualGram_eval]
    exact RKHS.posDef_collocationMatrix_of_isStrictlyPosDefKernel U₁ hK_spd hx_inj
  have hG : (dualGram (DiagProductRKHS E U) (vecDualFamily (X := E) U Φ)).PosDef :=
    (posDef_dualGram_vecDualFamily_iff U Φ).mpr hGram
  have hfeas : blockDualEval U Φ f_star = Y := by
    have hev := dualEval_dualInterpolant hG (vecCols Y)
    rw [dualEval_vecDualFamily] at hev
    exact vecCols_injective hev
  have hf_ne : f_star ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hfeas
    rw [h0] at h00
    simp [Y] at h00
  have hnorm_pos : 0 < ‖f_star‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hf_ne)
  have hnorm_eq : ‖f_star‖ ^ 2 =
      ‖dualInterpolant U₁ (fun i ↦ RKHS.eval U₁ (x_nodes i)) ![1, 0]‖ ^ 2 +
      ‖dualInterpolant U₁ (fun i ↦ RKHS.eval U₁ (x_nodes i)) ![0, 1]‖ ^ 2 := by
    rw [norm_dualInterpolant_vecDualFamily_sq U hGram Y, Fin.sum_univ_two]
    have h0 : (fun i : Fin 2 ↦ Y 0 i) = ![1, 0] := by ext i; fin_cases i <;> simp [Y]
    have h1 : (fun i : Fin 2 ↦ Y 1 i) = ![0, 1] := by ext i; fin_cases i <;> simp [Y]
    simp [U, Φ, h0, h1]
  have hmin : ∀ f : DiagProductRKHS E U, blockDualEval U Φ f = Y → ‖f_star‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    intro f hf
    exact norm_dualInterpolant_sq_le hG (vecCols Y) (by rw [dualEval_vecDualFamily, hf])
  refine ⟨⟨⟨f_star, 0, hf_ne⟩⟩, hGram, hfeas, hf_ne, hnorm_pos, hnorm_eq, hmin⟩

end MaternWitness

end Papers.arxiv_2312_06625

end
