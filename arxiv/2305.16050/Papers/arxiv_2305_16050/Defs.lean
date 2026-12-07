module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian J. Eckhardt, Patrick Kappl, Anna
   Kauch, Karsten Held, "A functional-analysis derivation of the parquet equation",
   arXiv:2305.16050 (v2), https://arxiv.org/abs/2305.16050, DOI:
   https://doi.org/10.21468/SciPostPhys.15.5.203. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# Carriers and Partial-Derivative Calculus for Functional Derivatives

Foundational coordinate calculus on finite-dimensional field spaces `FieldSpace p`
(`EuclideanSpace ℝ (Fin p)`), real symmetric matrix spaces `SymMat p`
(`selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)`), and their product `ParamSpace p`,
providing directional partial derivatives (`dE`, `partial1`, `partial2`), chain rules,
product rules, Schwarz symmetry, symmetric matrix inversion derivatives, and first/second
derivatives of `halfLogDet`.

## Main declarations

* `Papers.arxiv_2305_16050.FieldSpace`, `Papers.arxiv_2305_16050.SymMat`,
  `Papers.arxiv_2305_16050.ParamSpace`: canonical field, symmetric-matrix, and product spaces.
* `Papers.arxiv_2305_16050.eVec`, `Papers.arxiv_2305_16050.symBasisMat`: basis directions
  corresponding to quantum-number indices `a : Fin p` and matrix entries `(a, b)`.
* `Papers.arxiv_2305_16050.dE`, `Papers.arxiv_2305_16050.partial1`,
  `Papers.arxiv_2305_16050.partial2`: directional partial derivatives, together with linearity,
  product, chain, `paramGrad`, and Schwarz commutativity lemmas.
* `Papers.arxiv_2305_16050.contDiffAt_symmetricInv`,
  `Papers.arxiv_2305_16050.partial1_symMatInv_entry`,
  `Papers.arxiv_2305_16050.partial2_symMatInv_entry`: smoothness and entrywise derivatives of
  symmetric matrix inversion.
* `Papers.arxiv_2305_16050.halfLogDet`, `Papers.arxiv_2305_16050.partial2_halfLogDet`,
  `Papers.arxiv_2305_16050.partial2_partial2_halfLogDet`: symmetric-matrix derivatives of
  `(1 / 2) * Real.log (det G₂)`.

## Source correspondence

Corresponds to the functional-derivative conventions, Einstein summation over quantum numbers,
Schwarz symmetry (`eq:Schwartz`), and symmetric-matrix derivatives of `ln G₂` in
`Paper.tex` (arXiv:2305.16050v2).

## Formalization Notes

See `README.md#formalization-notes`. None in this module.
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped RealInnerProductSpace ContDiff

namespace Papers.arxiv_2305_16050

/-! ### 1. Canonical Field and Symmetric-Matrix Carriers -/

/-- The finite-dimensional real Euclidean space of fields indexed by quantum numbers `Fin p`. -/
abbrev FieldSpace (p : ℕ) := EuclideanSpace ℝ (Fin p)

/-- The space of real `p × p` symmetric matrices equipped with the Frobenius inner product. -/
abbrev SymMat (p : ℕ) := selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)

/-- The joint parameter space `FieldSpace p × SymMat p` for `(V₁, V₂)` and `(G₁, G₂)`. -/
abbrev ParamSpace (p : ℕ) := FieldSpace p × SymMat p

/-- Standard basis vector in `FieldSpace p` for quantum number `a : Fin p`. -/
def eVec {p : ℕ} (a : Fin p) : FieldSpace p := EuclideanSpace.single a (1 : ℝ)

theorem eVec_def {p : ℕ} (a : Fin p) : eVec a = EuclideanSpace.single a (1 : ℝ) := by rfl

@[simp]
theorem eVec_apply {p : ℕ} (a b : Fin p) : (eVec a) b = if b = a then 1 else 0 := by
  simp [eVec_def, PiLp.single_apply]

@[simp]
theorem inner_eVec_left {p : ℕ} (a : Fin p) (v : FieldSpace p) : ⟪eVec a, v⟫ = v a := by
  simp [eVec_def, EuclideanSpace.inner_single_left]

@[simp]
theorem inner_eVec_right {p : ℕ} (v : FieldSpace p) (a : Fin p) : ⟪v, eVec a⟫ = v a := by
  simp [eVec_def, EuclideanSpace.inner_single_right]

theorem eq_sum_smul_eVec {p : ℕ} (v : FieldSpace p) : v = ∑ a : Fin p, v a • eVec a := by
  ext b
  simp

/-- Symmetric matrix basis direction `(E_{ab} + E_{ba}) / 2` in `SymMat p`. -/
def symBasisMat {p : ℕ} (a b : Fin p) : SymMat p := TauCeti.symmetricEntry a b

theorem symBasisMat_def {p : ℕ} (a b : Fin p) :
    symBasisMat a b = TauCeti.symmetricEntry a b := by rfl

theorem symBasisMat_symm {p : ℕ} (a b : Fin p) : symBasisMat a b = symBasisMat b a := by
  apply Subtype.ext
  simp only [symBasisMat_def, TauCeti.coe_symmetricEntry, add_comm]

theorem inner_symBasisMat_left {p : ℕ} (a b : Fin p) (M : SymMat p) :
    ⟪symBasisMat a b, M⟫ = (M : Matrix (Fin p) (Fin p) ℝ) a b := by
  rw [symBasisMat_def, real_inner_comm, selfAdjoint.inner_eq_trace_mul]
  exact TauCeti.trace_symmetricEntry_mul_coe a b M

theorem inner_symBasisMat_right {p : ℕ} (M : SymMat p) (a b : Fin p) :
    ⟪M, symBasisMat a b⟫ = (M : Matrix (Fin p) (Fin p) ℝ) a b := by
  rw [real_inner_comm, inner_symBasisMat_left]

theorem coe_symBasisMat_apply {p : ℕ} (a b c d : Fin p) :
    ((symBasisMat a b : SymMat p) : Matrix (Fin p) (Fin p) ℝ) c d =
      (1 / 2 : ℝ) * ((if c = a ∧ d = b then 1 else 0) + (if c = b ∧ d = a then 1 else 0)) := by
  simp only [symBasisMat_def, TauCeti.coe_symmetricEntry, Matrix.smul_apply, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  congr 1
  simp [eq_comm]

theorem eq_sum_smul_symBasisMat {p : ℕ} (M : SymMat p) :
    M = ∑ a : Fin p, ∑ b : Fin p, ((M : Matrix (Fin p) (Fin p) ℝ) a b) • symBasisMat a b := by
  apply Subtype.ext
  ext c d
  simp only [Submodule.coe_sum, SetLike.val_smul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, coe_symBasisMat_apply]
  have h1 : (∑ a : Fin p, ∑ b : Fin p,
      (M : Matrix (Fin p) (Fin p) ℝ) a b *
        ((1 / 2 : ℝ) * ((if c = a ∧ d = b then 1 else 0) +
          (if c = b ∧ d = a then 1 else 0)))) =
      (1 / 2 : ℝ) * ((M : Matrix (Fin p) (Fin p) ℝ) c d +
        (M : Matrix (Fin p) (Fin p) ℝ) d c) := by
    simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc]
    have hs1 : (∑ a : Fin p, ∑ b : Fin p,
        (M : Matrix (Fin p) (Fin p) ℝ) a b * (1 / 2 : ℝ) *
          (if c = a ∧ d = b then 1 else 0)) =
        (1 / 2 : ℝ) * (M : Matrix (Fin p) (Fin p) ℝ) c d := by
      rw [Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single d]
        · simp [mul_comm]
        · intro b _ hb; simp [hb.symm]
        · intro hd; exact absurd (Finset.mem_univ d) hd
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [ha.symm]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    have hs2 : (∑ a : Fin p, ∑ b : Fin p,
        (M : Matrix (Fin p) (Fin p) ℝ) a b * (1 / 2 : ℝ) *
          (if c = b ∧ d = a then 1 else 0)) =
        (1 / 2 : ℝ) * (M : Matrix (Fin p) (Fin p) ℝ) d c := by
      rw [Finset.sum_eq_single d]
      · rw [Finset.sum_eq_single c]
        · simp [mul_comm]
        · intro b _ hb; simp [hb.symm]
        · intro hc; exact absurd (Finset.mem_univ c) hc
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [ha.symm]
      · intro hd; exact absurd (Finset.mem_univ d) hd
    rw [hs1, hs2]
  rw [h1, selfAdjoint.coe_apply_comm M d c]
  ring

/-- Expansion of a continuous linear map on `FieldSpace p` along `eVec`. -/
theorem clm_fieldSpace_apply {p : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : FieldSpace p →L[ℝ] F) (v : FieldSpace p) :
    L v = ∑ a : Fin p, v a • L (eVec a) := by
  conv_lhs => rw [eq_sum_smul_eVec v]
  simp [map_sum]

/-- Expansion of a continuous linear map on `SymMat p` along `symBasisMat`. -/
theorem clm_symMat_apply {p : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : SymMat p →L[ℝ] F) (M : SymMat p) :
    L M = ∑ a : Fin p, ∑ b : Fin p, ((M : Matrix (Fin p) (Fin p) ℝ) a b) • L (symBasisMat a b) := by
  conv_lhs => rw [eq_sum_smul_symBasisMat M]
  simp [map_sum]

/-- Expansion of a continuous linear map on `ParamSpace p` along `eVec` and `symBasisMat`. -/
theorem clm_paramSpace_apply {p : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ParamSpace p →L[ℝ] F) (z : ParamSpace p) :
    L z = ∑ a : Fin p, z.1 a • L (eVec a, 0) +
      ∑ a : Fin p, ∑ b : Fin p,
        ((z.2 : Matrix (Fin p) (Fin p) ℝ) a b) • L (0, symBasisMat a b) := by
  have hz : z = (z.1, 0) + (0, z.2) := by ext <;> simp
  conv_lhs => rw [hz, L.map_add]
  congr 1
  · have hv : (z.1, (0 : SymMat p)) = ∑ a : Fin p, z.1 a • (eVec a, (0 : SymMat p)) := by
      apply Prod.ext
      · simp only [Prod.fst_sum, Prod.smul_fst]
        exact eq_sum_smul_eVec z.1
      · simp [Prod.snd_sum]
    conv_lhs => rw [hv]
    simp_rw [map_sum, map_smul]
  · have hm : ((0 : FieldSpace p), z.2) =
        ∑ a : Fin p, ∑ b : Fin p, ((z.2 : Matrix (Fin p) (Fin p) ℝ) a b) •
          ((0 : FieldSpace p), symBasisMat a b) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · simp only [Prod.snd_sum, Prod.smul_snd]
        exact eq_sum_smul_symBasisMat z.2
    conv_lhs => rw [hm]
    simp_rw [map_sum, map_smul]

/-! ### 2. Partial Derivative Operators and Calculus Rules -/

section FieldDeriv

variable {p : ℕ}

/-- Directional partial derivative on `FieldSpace p` along basis vector `eVec a`. -/
def dE (f : FieldSpace p → ℝ) (a : Fin p) (x : FieldSpace p) : ℝ :=
  fderiv ℝ f x (eVec a)

theorem dE_def (f : FieldSpace p → ℝ) (a : Fin p) (x : FieldSpace p) :
    dE f a x = fderiv ℝ f x (eVec a) := by rfl

theorem dE_eq_inner_gradient {f : FieldSpace p → ℝ} {x : FieldSpace p}
    (hf : DifferentiableAt ℝ f x) (a : Fin p) :
    dE f a x = gradient f x a := by
  rw [dE_def, hf.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply,
    inner_eVec_right]

theorem fderiv_fieldSpace_apply (f : FieldSpace p → ℝ) (x v : FieldSpace p) :
    fderiv ℝ f x v = ∑ a : Fin p, v a * dE f a x := by
  simpa [dE_def, smul_eq_mul] using clm_fieldSpace_apply (fderiv ℝ f x) v

theorem contDiffAt_dE {f : FieldSpace p → ℝ} {x : FieldSpace p} {m : ℕ}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f x) (a : Fin p) :
    ContDiffAt ℝ (m : ℕ) (dE f a) x := by
  have hfd : ContDiffAt ℝ (m : ℕ) (fderiv ℝ f) x := hf.fderiv_right (by norm_cast)
  exact hfd.clm_apply contDiffAt_const

theorem contDiffAt_dE_top {f : FieldSpace p → ℝ} {x : FieldSpace p}
    (hf : ContDiffAt ℝ ∞ f x) (a : Fin p) :
    ContDiffAt ℝ ∞ (dE f a) x := by
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  exact hfd.clm_apply contDiffAt_const

theorem contDiffOn_dE {f : FieldSpace p → ℝ} {s : Set (FieldSpace p)} (hs : IsOpen s) {m : ℕ}
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f s) (a : Fin p) :
    ContDiffOn ℝ (m : ℕ) (dE f a) s := fun _ hx ↦
  (contDiffAt_dE (hf.contDiffAt (hs.mem_nhds hx)) a).contDiffWithinAt

theorem dE_comm {f : FieldSpace p → ℝ} {x : FieldSpace p}
    (hf : ContDiffAt ℝ 2 f x) (a b : Fin p) :
    dE (dE f a) b x = dE (dE f b) a x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have ha : HasFDerivAt (fun y ↦ fderiv ℝ f y (eVec a))
      ((fderiv ℝ (fderiv ℝ f) x).flip (eVec a)) x := by
    have h := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const (eVec a) x)
    simpa using h
  have hb : HasFDerivAt (fun y ↦ fderiv ℝ f y (eVec b))
      ((fderiv ℝ (fderiv ℝ f) x).flip (eVec b)) x := by
    have h := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const (eVec b) x)
    simpa using h
  have ha' : fderiv ℝ (dE f a) x (eVec b) = ((fderiv ℝ (fderiv ℝ f) x) (eVec b)) (eVec a) := by
    change fderiv ℝ (fun y ↦ fderiv ℝ f y (eVec a)) x (eVec b) = _
    rw [ha.fderiv]
    rfl
  have hb' : fderiv ℝ (dE f b) x (eVec a) = ((fderiv ℝ (fderiv ℝ f) x) (eVec a)) (eVec b) := by
    change fderiv ℝ (fun y ↦ fderiv ℝ f y (eVec b)) x (eVec a) = _
    rw [hb.fderiv]
    rfl
  rw [dE_def, ha', dE_def, hb']
  exact hf.isSymmSndFDerivAt (by simp) (eVec b) (eVec a)

theorem dE_add {f g : FieldSpace p → ℝ} {x : FieldSpace p}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : Fin p) :
    dE (fun y ↦ f y + g y) a x = dE f a x + dE g a x := by
  rw [dE_def, fderiv_fun_add hf hg, add_apply, dE_def, dE_def]

theorem dE_sub {f g : FieldSpace p → ℝ} {x : FieldSpace p}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : Fin p) :
    dE (fun y ↦ f y - g y) a x = dE f a x - dE g a x := by
  rw [dE_def, fderiv_fun_sub hf hg, sub_apply, dE_def, dE_def]

theorem dE_neg (f : FieldSpace p → ℝ) (a : Fin p) (x : FieldSpace p) :
    dE (fun y ↦ -f y) a x = -dE f a x := by
  rw [dE_def, fderiv_fun_neg, neg_apply, dE_def]

theorem dE_const_mul (c : ℝ) (f : FieldSpace p → ℝ) (a : Fin p) (x : FieldSpace p) :
    dE (fun y ↦ c * f y) a x = c * dE f a x := by
  simp only [dE_def]
  change fderiv ℝ (c • f) x (eVec a) = c * fderiv ℝ f x (eVec a)
  rw [fderiv_const_smul_field]
  simp

theorem dE_mul {f g : FieldSpace p → ℝ} {x : FieldSpace p}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : Fin p) :
    dE (fun y ↦ f y * g y) a x = dE f a x * g x + f x * dE g a x := by
  rw [dE_def, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    dE_def, dE_def]
  ring

end FieldDeriv

section ParamDeriv

variable {p : ℕ}

/-- Partial derivative on `ParamSpace p` with respect to the `a`-th coordinate of `V₁`/`G₁`. -/
def partial1 (F : ParamSpace p → ℝ) (a : Fin p) (z : ParamSpace p) : ℝ :=
  fderiv ℝ F z (eVec a, 0)

/-- Partial derivative on `ParamSpace p` with respect to the `(a, b)` symmetric-matrix coordinate
of `V₂`/`G₂`, i.e. directional derivative along `(0, symBasisMat a b)`. -/
def partial2 (F : ParamSpace p → ℝ) (a b : Fin p) (z : ParamSpace p) : ℝ :=
  fderiv ℝ F z (0, symBasisMat a b)

theorem partial1_def (F : ParamSpace p → ℝ) (a : Fin p) (z : ParamSpace p) :
    partial1 F a z = fderiv ℝ F z (eVec a, 0) := by rfl

theorem partial2_def (F : ParamSpace p → ℝ) (a b : Fin p) (z : ParamSpace p) :
    partial2 F a b z = fderiv ℝ F z (0, symBasisMat a b) := by rfl

theorem partial2_symm (F : ParamSpace p → ℝ) (a b : Fin p) (z : ParamSpace p) :
    partial2 F a b z = partial2 F b a z := by
  simp only [partial2_def, symBasisMat_symm]

theorem partial1_congr_of_eventuallyEq {F G : ParamSpace p → ℝ} {z : ParamSpace p}
    (h : F =ᶠ[𝓝 z] G) (a : Fin p) : partial1 F a z = partial1 G a z := by
  simp only [partial1_def, h.fderiv_eq]

theorem partial2_congr_of_eventuallyEq {F G : ParamSpace p → ℝ} {z : ParamSpace p}
    (h : F =ᶠ[𝓝 z] G) (a b : Fin p) : partial2 F a b z = partial2 G a b z := by
  simp only [partial2_def, h.fderiv_eq]

theorem fderiv_paramSpace_apply (F : ParamSpace p → ℝ) (z h : ParamSpace p) :
    fderiv ℝ F z h =
      ∑ a : Fin p, h.1 a * partial1 F a z +
        ∑ a : Fin p, ∑ b : Fin p, ((h.2 : Matrix (Fin p) (Fin p) ℝ) a b) * partial2 F a b z := by
  simpa [partial1_def, partial2_def, smul_eq_mul] using clm_paramSpace_apply (fderiv ℝ F z) h

/-- The Riesz-represented gradient of `F : ParamSpace p → ℝ` in `FieldSpace p × SymMat p`. -/
def paramGrad (F : ParamSpace p → ℝ) (z : ParamSpace p) : ParamSpace p :=
  (∑ a : Fin p, partial1 F a z • eVec a,
   ∑ a : Fin p, ∑ b : Fin p, partial2 F a b z • symBasisMat a b)

theorem paramGrad_def (F : ParamSpace p → ℝ) (z : ParamSpace p) :
    paramGrad F z = (∑ a : Fin p, partial1 F a z • eVec a,
      ∑ a : Fin p, ∑ b : Fin p, partial2 F a b z • symBasisMat a b) := by rfl

@[simp]
theorem paramGrad_fst_apply (F : ParamSpace p → ℝ) (z : ParamSpace p) (a : Fin p) :
    (paramGrad F z).1 a = partial1 F a z := by
  rw [← inner_eVec_left a (paramGrad F z).1, paramGrad_def, inner_sum]
  simp only [inner_smul_right, inner_eVec_left, eVec_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro e _ he; simp [he.symm]
  · intro ha; exact absurd (Finset.mem_univ a) ha

@[simp]
theorem paramGrad_snd_apply (F : ParamSpace p → ℝ) (z : ParamSpace p) (a b : Fin p) :
    ((paramGrad F z).2 : Matrix (Fin p) (Fin p) ℝ) a b = partial2 F a b z := by
  rw [paramGrad_def, Submodule.coe_sum]
  simp only [Submodule.coe_sum, SetLike.val_smul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, coe_symBasisMat_apply]
  have hs : (∑ c : Fin p, ∑ d : Fin p, partial2 F c d z *
      ((1 / 2 : ℝ) * ((if a = c ∧ b = d then 1 else 0) +
        (if a = d ∧ b = c then 1 else 0)))) =
      (1 / 2 : ℝ) * (partial2 F a b z + partial2 F b a z) := by
    simp only [mul_add, Finset.sum_add_distrib]
    have ht1 : (∑ c : Fin p, ∑ d : Fin p,
        partial2 F c d z * ((1 / 2 : ℝ) * (if a = c ∧ b = d then 1 else 0))) =
        (1 / 2 : ℝ) * partial2 F a b z := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp [mul_comm]
        · intro d _ hd; simp [hd.symm]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro c _ hc; refine Finset.sum_eq_zero fun d _ ↦ ?_; simp [hc.symm]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have ht2 : (∑ c : Fin p, ∑ d : Fin p,
        partial2 F c d z * ((1 / 2 : ℝ) * (if a = d ∧ b = c then 1 else 0))) =
        (1 / 2 : ℝ) * partial2 F b a z := by
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp [mul_comm]
        · intro d _ hd; simp [hd.symm]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro c _ hc; refine Finset.sum_eq_zero fun d _ ↦ ?_; simp [hc.symm]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [ht1, ht2]
  rw [hs, partial2_symm F b a z]
  ring

theorem fderiv_eq_inner_paramGrad (F : ParamSpace p → ℝ) (z h : ParamSpace p) :
    fderiv ℝ F z h = ⟪(paramGrad F z).1, h.1⟫ + ⟪(paramGrad F z).2, h.2⟫ := by
  rw [fderiv_paramSpace_apply]
  have h1 : ⟪(paramGrad F z).1, h.1⟫ = ∑ a : Fin p, h.1 a * partial1 F a z := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [paramGrad_fst_apply]
  have h2 : ⟪(paramGrad F z).2, h.2⟫ =
      ∑ a : Fin p, ∑ b : Fin p, ((h.2 : Matrix (Fin p) (Fin p) ℝ) a b) * partial2 F a b z := by
    rw [selfAdjoint.inner_eq_trace_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, paramGrad_snd_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [selfAdjoint.coe_apply_comm h.2 b a]
  rw [h1, h2]

theorem contDiffAt_partial1 {F : ParamSpace p → ℝ} {z : ParamSpace p} {m : ℕ}
    (hF : ContDiffAt ℝ (m + 1 : ℕ) F z) (a : Fin p) :
    ContDiffAt ℝ (m : ℕ) (partial1 F a) z := by
  have hfd : ContDiffAt ℝ (m : ℕ) (fderiv ℝ F) z := hF.fderiv_right (by norm_cast)
  exact hfd.clm_apply contDiffAt_const

theorem contDiffAt_partial2 {F : ParamSpace p → ℝ} {z : ParamSpace p} {m : ℕ}
    (hF : ContDiffAt ℝ (m + 1 : ℕ) F z) (a b : Fin p) :
    ContDiffAt ℝ (m : ℕ) (partial2 F a b) z := by
  have hfd : ContDiffAt ℝ (m : ℕ) (fderiv ℝ F) z := hF.fderiv_right (by norm_cast)
  exact hfd.clm_apply contDiffAt_const

theorem contDiffAt_partial1_top {F : ParamSpace p → ℝ} {z : ParamSpace p}
    (hF : ContDiffAt ℝ ∞ F z) (a : Fin p) :
    ContDiffAt ℝ ∞ (partial1 F a) z := by
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ F) z := hF.fderiv_right (by simp)
  exact hfd.clm_apply contDiffAt_const

theorem contDiffAt_partial2_top {F : ParamSpace p → ℝ} {z : ParamSpace p}
    (hF : ContDiffAt ℝ ∞ F z) (a b : Fin p) :
    ContDiffAt ℝ ∞ (partial2 F a b) z := by
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ F) z := hF.fderiv_right (by simp)
  exact hfd.clm_apply contDiffAt_const

theorem contDiffAt_paramGrad {F : ParamSpace p → ℝ} {z : ParamSpace p} {m : ℕ}
    (hF : ContDiffAt ℝ (m + 1 : ℕ) F z) :
    ContDiffAt ℝ (m : ℕ) (paramGrad F) z := by
  have heq : paramGrad F = fun w ↦ (∑ a : Fin p, partial1 F a w • eVec a,
      ∑ a : Fin p, ∑ b : Fin p, partial2 F a b w • symBasisMat a b) := by
    ext w <;> simp [paramGrad_def]
  rw [heq]
  refine ContDiffAt.prodMk ?_ ?_
  · exact ContDiffAt.sum fun a _ ↦ (contDiffAt_partial1 hF a).smul contDiffAt_const
  · exact ContDiffAt.sum fun a _ ↦ ContDiffAt.sum fun b _ ↦
      (contDiffAt_partial2 hF a b).smul contDiffAt_const

theorem contDiffAt_paramGrad_top {F : ParamSpace p → ℝ} {z : ParamSpace p}
    (hF : ContDiffAt ℝ ∞ F z) :
    ContDiffAt ℝ ∞ (paramGrad F) z := by
  have heq : paramGrad F = fun w ↦ (∑ a : Fin p, partial1 F a w • eVec a,
      ∑ a : Fin p, ∑ b : Fin p, partial2 F a b w • symBasisMat a b) := by
    ext w <;> simp [paramGrad_def]
  rw [heq]
  refine ContDiffAt.prodMk ?_ ?_
  · exact ContDiffAt.sum fun a _ ↦ (contDiffAt_partial1_top hF a).smul contDiffAt_const
  · exact ContDiffAt.sum fun a _ ↦ ContDiffAt.sum fun b _ ↦
      (contDiffAt_partial2_top hF a b).smul contDiffAt_const

theorem contDiffOn_partial1 {F : ParamSpace p → ℝ} {s : Set (ParamSpace p)} (hs : IsOpen s)
    {m : ℕ} (hF : ContDiffOn ℝ (m + 1 : ℕ) F s) (a : Fin p) :
    ContDiffOn ℝ (m : ℕ) (partial1 F a) s := fun _ hz ↦
  (contDiffAt_partial1 (hF.contDiffAt (hs.mem_nhds hz)) a).contDiffWithinAt

theorem contDiffOn_partial2 {F : ParamSpace p → ℝ} {s : Set (ParamSpace p)} (hs : IsOpen s)
    {m : ℕ} (hF : ContDiffOn ℝ (m + 1 : ℕ) F s) (a b : Fin p) :
    ContDiffOn ℝ (m : ℕ) (partial2 F a b) s := fun _ hz ↦
  (contDiffAt_partial2 (hF.contDiffAt (hs.mem_nhds hz)) a b).contDiffWithinAt

theorem partial1_partial1_comm {F : ParamSpace p → ℝ} {z : ParamSpace p}
    (hF : ContDiffAt ℝ 2 F z) (a b : Fin p) :
    partial1 (partial1 F a) b z = partial1 (partial1 F b) a z := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have ha : HasFDerivAt (fun w ↦ fderiv ℝ F w (eVec a, 0))
      ((fderiv ℝ (fderiv ℝ F) z).flip ((eVec a, 0) : ParamSpace p)) z := by
    have h := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const ((eVec a, 0) : ParamSpace p) z)
    simpa using h
  have hb : HasFDerivAt (fun w ↦ fderiv ℝ F w (eVec b, 0))
      ((fderiv ℝ (fderiv ℝ F) z).flip ((eVec b, 0) : ParamSpace p)) z := by
    have h := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const ((eVec b, 0) : ParamSpace p) z)
    simpa using h
  have ha' : fderiv ℝ (partial1 F a) z (eVec b, 0) =
      ((fderiv ℝ (fderiv ℝ F) z) (eVec b, 0)) (eVec a, 0) := by
    change fderiv ℝ (fun w ↦ fderiv ℝ F w (eVec a, 0)) z (eVec b, 0) = _
    rw [ha.fderiv]
    rfl
  have hb' : fderiv ℝ (partial1 F b) z (eVec a, 0) =
      ((fderiv ℝ (fderiv ℝ F) z) (eVec a, 0)) (eVec b, 0) := by
    change fderiv ℝ (fun w ↦ fderiv ℝ F w (eVec b, 0)) z (eVec a, 0) = _
    rw [hb.fderiv]
    rfl
  rw [partial1_def, ha', partial1_def, hb']
  exact hF.isSymmSndFDerivAt (by simp) (eVec b, 0) (eVec a, 0)

theorem partial1_partial2_comm {F : ParamSpace p → ℝ} {z : ParamSpace p}
    (hF : ContDiffAt ℝ 2 F z) (a b c : Fin p) :
    partial1 (partial2 F b c) a z = partial2 (partial1 F a) b c z := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hbc : HasFDerivAt (fun w ↦ fderiv ℝ F w (0, symBasisMat b c))
      ((fderiv ℝ (fderiv ℝ F) z).flip ((0, symBasisMat b c) : ParamSpace p)) z := by
    have h := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const ((0, symBasisMat b c) : ParamSpace p) z)
    simpa using h
  have ha : HasFDerivAt (fun w ↦ fderiv ℝ F w (eVec a, 0))
      ((fderiv ℝ (fderiv ℝ F) z).flip ((eVec a, 0) : ParamSpace p)) z := by
    have h := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const ((eVec a, 0) : ParamSpace p) z)
    simpa using h
  have hbc' : fderiv ℝ (partial2 F b c) z (eVec a, 0) =
      ((fderiv ℝ (fderiv ℝ F) z) (eVec a, 0)) (0, symBasisMat b c) := by
    change fderiv ℝ (fun w ↦ fderiv ℝ F w (0, symBasisMat b c)) z (eVec a, 0) = _
    rw [hbc.fderiv]
    rfl
  have ha' : fderiv ℝ (partial1 F a) z (0, symBasisMat b c) =
      ((fderiv ℝ (fderiv ℝ F) z) (0, symBasisMat b c)) (eVec a, 0) := by
    change fderiv ℝ (fun w ↦ fderiv ℝ F w (eVec a, 0)) z (0, symBasisMat b c) = _
    rw [ha.fderiv]
    rfl
  rw [partial1_def, hbc', partial2_def, ha']
  exact hF.isSymmSndFDerivAt (by simp) (eVec a, 0) (0, symBasisMat b c)

theorem partial2_partial2_comm {F : ParamSpace p → ℝ} {z : ParamSpace p}
    (hF : ContDiffAt ℝ 2 F z) (a b c d : Fin p) :
    partial2 (partial2 F a b) c d z = partial2 (partial2 F c d) a b z := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hab : HasFDerivAt (fun w ↦ fderiv ℝ F w (0, symBasisMat a b))
      ((fderiv ℝ (fderiv ℝ F) z).flip ((0, symBasisMat a b) : ParamSpace p)) z := by
    have h := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const ((0, symBasisMat a b) : ParamSpace p) z)
    simpa using h
  have hcd : HasFDerivAt (fun w ↦ fderiv ℝ F w (0, symBasisMat c d))
      ((fderiv ℝ (fderiv ℝ F) z).flip ((0, symBasisMat c d) : ParamSpace p)) z := by
    have h := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const ((0, symBasisMat c d) : ParamSpace p) z)
    simpa using h
  have hab' : fderiv ℝ (partial2 F a b) z (0, symBasisMat c d) =
      ((fderiv ℝ (fderiv ℝ F) z) (0, symBasisMat c d)) (0, symBasisMat a b) := by
    change fderiv ℝ (fun w ↦ fderiv ℝ F w (0, symBasisMat a b)) z (0, symBasisMat c d) = _
    rw [hab.fderiv]
    rfl
  have hcd' : fderiv ℝ (partial2 F c d) z (0, symBasisMat a b) =
      ((fderiv ℝ (fderiv ℝ F) z) (0, symBasisMat a b)) (0, symBasisMat c d) := by
    change fderiv ℝ (fun w ↦ fderiv ℝ F w (0, symBasisMat c d)) z (0, symBasisMat a b) = _
    rw [hcd.fderiv]
    rfl
  rw [partial2_def, hab', partial2_def, hcd']
  exact hF.isSymmSndFDerivAt (by simp) (0, symBasisMat c d) (0, symBasisMat a b)

@[simp]
theorem partial1_const (c : ℝ) (a : Fin p) (z : ParamSpace p) :
    partial1 (fun _ ↦ c) a z = 0 := by simp [partial1_def]

@[simp]
theorem partial2_const (c : ℝ) (a b : Fin p) (z : ParamSpace p) :
    partial2 (fun _ ↦ c) a b z = 0 := by simp [partial2_def]

theorem partial1_add {F G : ParamSpace p → ℝ} {z : ParamSpace p}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) (a : Fin p) :
    partial1 (fun w ↦ F w + G w) a z = partial1 F a z + partial1 G a z := by
  rw [partial1_def, fderiv_fun_add hF hG, add_apply, partial1_def, partial1_def]

theorem partial1_sub {F G : ParamSpace p → ℝ} {z : ParamSpace p}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) (a : Fin p) :
    partial1 (fun w ↦ F w - G w) a z = partial1 F a z - partial1 G a z := by
  rw [partial1_def, fderiv_fun_sub hF hG, sub_apply, partial1_def, partial1_def]

theorem partial1_neg (F : ParamSpace p → ℝ) (a : Fin p) (z : ParamSpace p) :
    partial1 (fun w ↦ -F w) a z = -partial1 F a z := by
  rw [partial1_def, fderiv_fun_neg, neg_apply, partial1_def]

theorem partial1_const_mul (c : ℝ) (F : ParamSpace p → ℝ) (a : Fin p) (z : ParamSpace p) :
    partial1 (fun w ↦ c * F w) a z = c * partial1 F a z := by
  simp only [partial1_def]
  change fderiv ℝ (c • F) z (eVec a, 0) = c * fderiv ℝ F z (eVec a, 0)
  rw [fderiv_const_smul_field]
  simp

theorem partial1_mul {F G : ParamSpace p → ℝ} {z : ParamSpace p}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) (a : Fin p) :
    partial1 (fun w ↦ F w * G w) a z =
      partial1 F a z * G z + F z * partial1 G a z := by
  rw [partial1_def, fderiv_fun_mul hF hG, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, partial1_def, partial1_def]
  ring

theorem partial1_sum {ι : Type*} (s : Finset ι) (F : ι → ParamSpace p → ℝ) {z : ParamSpace p}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) z) (a : Fin p) :
    partial1 (fun w ↦ ∑ i ∈ s, F i w) a z = ∑ i ∈ s, partial1 (F i) a z := by
  simp only [partial1_def, fderiv_fun_sum hF, sum_apply]

theorem partial2_add {F G : ParamSpace p → ℝ} {z : ParamSpace p}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) (a b : Fin p) :
    partial2 (fun w ↦ F w + G w) a b z = partial2 F a b z + partial2 G a b z := by
  rw [partial2_def, fderiv_fun_add hF hG, add_apply, partial2_def, partial2_def]

theorem partial2_sub {F G : ParamSpace p → ℝ} {z : ParamSpace p}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) (a b : Fin p) :
    partial2 (fun w ↦ F w - G w) a b z = partial2 F a b z - partial2 G a b z := by
  rw [partial2_def, fderiv_fun_sub hF hG, sub_apply, partial2_def, partial2_def]

theorem partial2_neg (F : ParamSpace p → ℝ) (a b : Fin p) (z : ParamSpace p) :
    partial2 (fun w ↦ -F w) a b z = -partial2 F a b z := by
  rw [partial2_def, fderiv_fun_neg, neg_apply, partial2_def]

theorem partial2_const_mul (c : ℝ) (F : ParamSpace p → ℝ) (a b : Fin p) (z : ParamSpace p) :
    partial2 (fun w ↦ c * F w) a b z = c * partial2 F a b z := by
  simp only [partial2_def]
  change fderiv ℝ (c • F) z (0, symBasisMat a b) = c * fderiv ℝ F z (0, symBasisMat a b)
  rw [fderiv_const_smul_field]
  simp

theorem partial2_mul {F G : ParamSpace p → ℝ} {z : ParamSpace p}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) (a b : Fin p) :
    partial2 (fun w ↦ F w * G w) a b z =
      partial2 F a b z * G z + F z * partial2 G a b z := by
  rw [partial2_def, fderiv_fun_mul hF hG, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, partial2_def, partial2_def]
  ring

theorem partial2_sum {ι : Type*} (s : Finset ι) (F : ι → ParamSpace p → ℝ) {z : ParamSpace p}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) z) (a b : Fin p) :
    partial2 (fun w ↦ ∑ i ∈ s, F i w) a b z = ∑ i ∈ s, partial2 (F i) a b z := by
  simp only [partial2_def, fderiv_fun_sum hF, sum_apply]

private def coord1CLM (p : ℕ) (e : Fin p) : ParamSpace p →L[ℝ] ℝ :=
  (EuclideanSpace.proj e).comp (ContinuousLinearMap.fst ℝ (FieldSpace p) (SymMat p))

private def coord2CLM (p : ℕ) (e f : Fin p) : ParamSpace p →L[ℝ] ℝ :=
  { toFun := fun z ↦ (z.2 : Matrix (Fin p) (Fin p) ℝ) e f
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := (selfAdjoint.continuous_coe_apply e f).comp continuous_snd }

@[simp]
private lemma coord1CLM_apply (p : ℕ) (e : Fin p) (z : ParamSpace p) :
    coord1CLM p e z = z.1 e := rfl

@[simp]
private lemma coord2CLM_apply (p : ℕ) (e f : Fin p) (z : ParamSpace p) :
    coord2CLM p e f z = (z.2 : Matrix (Fin p) (Fin p) ℝ) e f := rfl

@[fun_prop]
theorem differentiable_coord1 (e : Fin p) :
    Differentiable ℝ (fun z : ParamSpace p ↦ z.1 e) :=
  (coord1CLM p e).differentiable

@[fun_prop]
theorem differentiable_coord2 (e f : Fin p) :
    Differentiable ℝ (fun z : ParamSpace p ↦ (z.2 : Matrix (Fin p) (Fin p) ℝ) e f) := by
  change Differentiable ℝ (coord2CLM p e f)
  exact (coord2CLM p e f).differentiable

@[simp]
theorem partial1_coord1 (e a : Fin p) (z : ParamSpace p) :
    partial1 (fun w : ParamSpace p ↦ w.1 e) a z = if e = a then 1 else 0 := by
  have h : fderiv ℝ (coord1CLM p e) z = coord1CLM p e := (coord1CLM p e).fderiv
  rw [partial1_def]
  change fderiv ℝ (coord1CLM p e) z (eVec a, 0) = _
  rw [h]
  simp [eVec_apply]

@[simp]
theorem partial2_coord1 (e a b : Fin p) (z : ParamSpace p) :
    partial2 (fun w : ParamSpace p ↦ w.1 e) a b z = 0 := by
  rw [partial2_def]
  change fderiv ℝ (coord1CLM p e) z (0, symBasisMat a b) = 0
  rw [(coord1CLM p e).fderiv]
  simp

@[simp]
theorem partial1_coord2 (e f a : Fin p) (z : ParamSpace p) :
    partial1 (fun w : ParamSpace p ↦ (w.2 : Matrix (Fin p) (Fin p) ℝ) e f) a z = 0 := by
  rw [partial1_def]
  change fderiv ℝ (coord2CLM p e f) z (eVec a, 0) = 0
  rw [(coord2CLM p e f).fderiv]
  simp

@[simp]
theorem partial2_coord2 (e f a b : Fin p) (z : ParamSpace p) :
    partial2 (fun w : ParamSpace p ↦ (w.2 : Matrix (Fin p) (Fin p) ℝ) e f) a b z =
      (1 / 2 : ℝ) * ((if e = a ∧ f = b then 1 else 0) + (if e = b ∧ f = a then 1 else 0)) := by
  rw [partial2_def]
  change fderiv ℝ (coord2CLM p e f) z (0, symBasisMat a b) = _
  rw [(coord2CLM p e f).fderiv]
  simp [coe_symBasisMat_apply]

theorem fderiv_comp_paramSpace {F : ParamSpace p → ℝ} {Φ : ParamSpace p → ParamSpace p}
    {z : ParamSpace p} (hF : DifferentiableAt ℝ F (Φ z)) (hΦ : DifferentiableAt ℝ Φ z)
    (h : ParamSpace p) :
    fderiv ℝ (fun w ↦ F (Φ w)) z h =
      ∑ e : Fin p, fderiv ℝ (fun w ↦ (Φ w).1 e) z h * partial1 F e (Φ z) +
        ∑ e : Fin p, ∑ f : Fin p,
          fderiv ℝ (fun w ↦ ((Φ w).2 : Matrix (Fin p) (Fin p) ℝ) e f) z h *
            partial2 F e f (Φ z) := by
  have hcomp : fderiv ℝ (fun w ↦ F (Φ w)) z h = fderiv ℝ F (Φ z) (fderiv ℝ Φ z h) := by
    change fderiv ℝ (F ∘ Φ) z h = _
    rw [fderiv_comp z hF hΦ, ContinuousLinearMap.comp_apply]
  rw [hcomp, fderiv_paramSpace_apply F (Φ z) (fderiv ℝ Φ z h)]
  have h1 : ∀ e : Fin p,
      (fderiv ℝ Φ z h).1 e = fderiv ℝ (fun w ↦ (Φ w).1 e) z h := fun e ↦ by
    have hp := (coord1CLM p e).hasFDerivAt.comp z hΦ.hasFDerivAt
    exact (DFunLike.congr_fun hp.fderiv h).symm
  have h2 : ∀ e f : Fin p,
      ((fderiv ℝ Φ z h).2 : Matrix (Fin p) (Fin p) ℝ) e f =
        fderiv ℝ (fun w ↦ ((Φ w).2 : Matrix (Fin p) (Fin p) ℝ) e f) z h := fun e f ↦ by
    have hp := (coord2CLM p e f).hasFDerivAt.comp z hΦ.hasFDerivAt
    exact (DFunLike.congr_fun hp.fderiv h).symm
  simp_rw [h1, h2]

theorem partial1_comp {F : ParamSpace p → ℝ} {Φ : ParamSpace p → ParamSpace p}
    {z : ParamSpace p} (hF : DifferentiableAt ℝ F (Φ z)) (hΦ : DifferentiableAt ℝ Φ z)
    (a : Fin p) :
    partial1 (fun w ↦ F (Φ w)) a z =
      ∑ e : Fin p, partial1 (fun w ↦ (Φ w).1 e) a z * partial1 F e (Φ z) +
        ∑ e : Fin p, ∑ f : Fin p,
          partial1 (fun w ↦ ((Φ w).2 : Matrix (Fin p) (Fin p) ℝ) e f) a z *
            partial2 F e f (Φ z) :=
  fderiv_comp_paramSpace hF hΦ (eVec a, 0)

theorem partial2_comp {F : ParamSpace p → ℝ} {Φ : ParamSpace p → ParamSpace p}
    {z : ParamSpace p} (hF : DifferentiableAt ℝ F (Φ z)) (hΦ : DifferentiableAt ℝ Φ z)
    (a b : Fin p) :
    partial2 (fun w ↦ F (Φ w)) a b z =
      ∑ e : Fin p, partial2 (fun w ↦ (Φ w).1 e) a b z * partial1 F e (Φ z) +
        ∑ e : Fin p, ∑ f : Fin p,
          partial2 (fun w ↦ ((Φ w).2 : Matrix (Fin p) (Fin p) ℝ) e f) a b z *
            partial2 F e f (Φ z) :=
  fderiv_comp_paramSpace hF hΦ (0, symBasisMat a b)

end ParamDeriv

/-! ### 3. Symmetric Matrix Inversion and `halfLogDet` Calculus -/

section HalfLogDet

variable {p : ℕ}

private noncomputable def symToPi (p : ℕ) : SymMat p →L[ℝ] (Fin p → Fin p → ℝ) :=
  { toFun := fun M i j ↦ (M : Matrix (Fin p) (Fin p) ℝ) i j
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := continuous_pi fun i ↦ continuous_pi fun j ↦ selfAdjoint.continuous_coe_apply i j }

@[simp]
private lemma symToPi_apply (M : SymMat p) (i j : Fin p) :
    symToPi p M i j = (M : Matrix (Fin p) (Fin p) ℝ) i j := rfl

private noncomputable def symEntryCLM (p : ℕ) (c d : Fin p) : SymMat p →L[ℝ] ℝ :=
  { toFun := fun M ↦ (M : Matrix (Fin p) (Fin p) ℝ) c d
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := selfAdjoint.continuous_coe_apply c d }

/-- The determinant of a symmetric matrix is `C^∞` on `SymMat p`. -/
theorem symMat_det_contDiff {r : ℕ∞ω} :
    ContDiff ℝ r (fun M : SymMat p ↦ (M : Matrix (Fin p) (Fin p) ℝ).det) := by
  have heq : (fun M : SymMat p ↦ (M : Matrix (Fin p) (Fin p) ℝ).det) =
      fun M ↦ ∑ σ : Equiv.Perm (Fin p),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin p, symToPi p M (σ i) i := by
    ext M
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rfl
  rw [heq]
  refine ContDiff.sum fun σ _ ↦ ContDiff.mul contDiff_const ?_
  refine contDiff_prod fun i _ ↦ ?_
  exact (symEntryCLM p (σ i) i).contDiff (𝕜 := ℝ)

private lemma contDiffAt_adjugate_entry {r : ℕ∞ω} (A : SymMat p) (i j : Fin p) :
    ContDiffAt ℝ r (fun M : SymMat p ↦ (M : Matrix (Fin p) (Fin p) ℝ).adjugate i j) A := by
  have heq : (fun M : SymMat p ↦ (M : Matrix (Fin p) (Fin p) ℝ).adjugate i j) =
      fun M ↦ ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ k : Fin p, if σ k = j then (if k = i then 1 else 0) else symToPi p M (σ k) k := by
    ext M
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    by_cases h : σ k = j
    · simp [Matrix.updateRow_apply, h, Pi.single_apply]
    · simp [Matrix.updateRow_apply, h, symToPi_apply]
  rw [heq]
  refine ContDiffAt.sum fun σ _ ↦ ContDiffAt.mul contDiffAt_const ?_
  refine contDiffAt_prod fun k _ ↦ ?_
  by_cases h : σ k = j
  · simp only [h, ↓reduceIte]
    exact contDiffAt_const
  · simp only [h, ↓reduceIte]
    exact ((symEntryCLM p (σ k) k).contDiff (𝕜 := ℝ)).contDiffAt

/-- Symmetric matrix inversion `TauCeti.symmetricInv` is `C^∞` on the invertible locus. -/
theorem contDiffAt_symmetricInv {r : ℕ∞ω} {A : SymMat p}
    (hA : (A : Matrix (Fin p) (Fin p) ℝ).det ≠ 0) :
    ContDiffAt ℝ r TauCeti.symmetricInv A := by
  have heq : (TauCeti.symmetricInv : SymMat p → SymMat p) =
      fun M : SymMat p ↦ ∑ i : Fin p, ∑ j : Fin p,
        (((M : Matrix (Fin p) (Fin p) ℝ).det)⁻¹ *
          (M : Matrix (Fin p) (Fin p) ℝ).adjugate i j) • symBasisMat i j := by
    ext M c d
    have hsum := eq_sum_smul_symBasisMat (TauCeti.symmetricInv M)
    have hM := congrArg (fun X : SymMat p ↦ (X : Matrix (Fin p) (Fin p) ℝ) c d) hsum
    rw [hM]
    simp only [Submodule.coe_sum, SetLike.val_smul, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, TauCeti.coe_symmetricInv, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  refine ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ?_
  exact ((symMat_det_contDiff.contDiffAt.inv hA).mul
    (contDiffAt_adjugate_entry A i j)).smul_const (symBasisMat i j)

/-- Derivative of `w ↦ (TauCeti.symmetricInv (M w) : Matrix (Fin p) (Fin p) ℝ) c d` along
`v₁`-direction `a`. -/
theorem partial1_symMatInv_entry {M : ParamSpace p → SymMat p} {z : ParamSpace p}
    (hM : DifferentiableAt ℝ M z) (hdet : (M z : Matrix (Fin p) (Fin p) ℝ).det ≠ 0)
    (a c d : Fin p) :
    partial1 (fun w ↦ ((TauCeti.symmetricInv (M w) : SymMat p) : Matrix (Fin p) (Fin p) ℝ) c d)
      a z =
      -∑ e : Fin p, ∑ f : Fin p,
        ((M z : Matrix (Fin p) (Fin p) ℝ)⁻¹ c e) *
          partial1 (fun w ↦ (M w : Matrix (Fin p) (Fin p) ℝ) e f) a z *
            ((M z : Matrix (Fin p) (Fin p) ℝ)⁻¹ f d) := by
  have hinv := TauCeti.hasFDerivAt_symmetricInv (A := M z) (isUnit_iff_ne_zero.mpr hdet)
  have hcomp : HasFDerivAt (fun w ↦ TauCeti.symmetricInv (M w))
      ((-(Matrix.symmetricCongruenceLinearMap
        ((M z : Matrix (Fin p) (Fin p) ℝ)⁻¹)).toContinuousLinearMap).comp
        (fderiv ℝ M z)) z :=
    hinv.comp z hM.hasFDerivAt
  have hcoord : HasFDerivAt
      (fun w ↦ ((TauCeti.symmetricInv (M w) : SymMat p) : Matrix (Fin p) (Fin p) ℝ) c d)
      ((symEntryCLM p c d).comp
        ((-(Matrix.symmetricCongruenceLinearMap
          ((M z : Matrix (Fin p) (Fin p) ℝ)⁻¹)).toContinuousLinearMap).comp
          (fderiv ℝ M z))) z :=
    (symEntryCLM p c d).hasFDerivAt.comp z hcomp
  have hval := DFunLike.congr_fun hcoord.fderiv (eVec a, 0)
  rw [partial1_def, hval]
  have hMeq : ∀ e f : Fin p,
      ((fderiv ℝ M z (eVec a, 0) : SymMat p) : Matrix (Fin p) (Fin p) ℝ) e f =
        partial1 (fun w ↦ (M w : Matrix (Fin p) (Fin p) ℝ) e f) a z := fun e f ↦ by
    have hp := (symEntryCLM p e f).hasFDerivAt.comp z hM.hasFDerivAt
    exact (DFunLike.congr_fun hp.fderiv (eVec a, 0)).symm
  have hsym : ((M z : Matrix (Fin p) (Fin p) ℝ)⁻¹)ᵀ = (M z : Matrix (Fin p) (Fin p) ℝ)⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (selfAdjoint.isHermitian_coe (M z)).inv
  have hsub : (symEntryCLM p c d)
      (-((Matrix.symmetricCongruenceLinearMap ((M z : Matrix (Fin p) (Fin p) ℝ)⁻¹))
        (fderiv ℝ M z (eVec a, 0)))) =
      -(((M z : Matrix (Fin p) (Fin p) ℝ)⁻¹ *
        ((fderiv ℝ M z (eVec a, 0) : SymMat p) : Matrix (Fin p) (Fin p) ℝ) *
        ((M z : Matrix (Fin p) (Fin p) ℝ)⁻¹)ᵀ) c d) := by
    change -(((Matrix.symmetricCongruenceLinearMap ((M z : Matrix (Fin p) (Fin p) ℝ)⁻¹)
      (fderiv ℝ M z (eVec a, 0)) : SymMat p) : Matrix (Fin p) (Fin p) ℝ) c d) = _
    rw [Matrix.coe_symmetricCongruenceLinearMap_apply]
  change (symEntryCLM p c d)
      (-((Matrix.symmetricCongruenceLinearMap ((M z : Matrix (Fin p) (Fin p) ℝ)⁻¹))
        (fderiv ℝ M z (eVec a, 0)))) = _
  rw [hsub, hsym, Matrix.mul_apply, neg_inj]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
  rw [hMeq e f]

/-- Derivative of `w ↦ (TauCeti.symmetricInv (M w) : Matrix (Fin p) (Fin p) ℝ) c d` along
`v₂`-direction `(a, b)`. -/
theorem partial2_symMatInv_entry {M : ParamSpace p → SymMat p} {z : ParamSpace p}
    (hM : DifferentiableAt ℝ M z) (hdet : (M z : Matrix (Fin p) (Fin p) ℝ).det ≠ 0)
    (a b c d : Fin p) :
    partial2 (fun w ↦ ((TauCeti.symmetricInv (M w) : SymMat p) : Matrix (Fin p) (Fin p) ℝ) c d)
      a b z =
      -∑ e : Fin p, ∑ f : Fin p,
        ((M z : Matrix (Fin p) (Fin p) ℝ)⁻¹ c e) *
          partial2 (fun w ↦ (M w : Matrix (Fin p) (Fin p) ℝ) e f) a b z *
            ((M z : Matrix (Fin p) (Fin p) ℝ)⁻¹ f d) := by
  have hinv := TauCeti.hasFDerivAt_symmetricInv (A := M z) (isUnit_iff_ne_zero.mpr hdet)
  have hcomp : HasFDerivAt (fun w ↦ TauCeti.symmetricInv (M w))
      ((-(Matrix.symmetricCongruenceLinearMap
        ((M z : Matrix (Fin p) (Fin p) ℝ)⁻¹)).toContinuousLinearMap).comp
        (fderiv ℝ M z)) z :=
    hinv.comp z hM.hasFDerivAt
  have hcoord : HasFDerivAt
      (fun w ↦ ((TauCeti.symmetricInv (M w) : SymMat p) : Matrix (Fin p) (Fin p) ℝ) c d)
      ((symEntryCLM p c d).comp
        ((-(Matrix.symmetricCongruenceLinearMap
          ((M z : Matrix (Fin p) (Fin p) ℝ)⁻¹)).toContinuousLinearMap).comp
          (fderiv ℝ M z))) z :=
    (symEntryCLM p c d).hasFDerivAt.comp z hcomp
  have hval := DFunLike.congr_fun hcoord.fderiv (0, symBasisMat a b)
  rw [partial2_def, hval]
  have hMeq : ∀ e f : Fin p,
      ((fderiv ℝ M z (0, symBasisMat a b) : SymMat p) : Matrix (Fin p) (Fin p) ℝ) e f =
        partial2 (fun w ↦ (M w : Matrix (Fin p) (Fin p) ℝ) e f) a b z := fun e f ↦ by
    have hp := (symEntryCLM p e f).hasFDerivAt.comp z hM.hasFDerivAt
    exact (DFunLike.congr_fun hp.fderiv (0, symBasisMat a b)).symm
  have hsym : ((M z : Matrix (Fin p) (Fin p) ℝ)⁻¹)ᵀ = (M z : Matrix (Fin p) (Fin p) ℝ)⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (selfAdjoint.isHermitian_coe (M z)).inv
  have hsub : (symEntryCLM p c d)
      (-((Matrix.symmetricCongruenceLinearMap ((M z : Matrix (Fin p) (Fin p) ℝ)⁻¹))
        (fderiv ℝ M z (0, symBasisMat a b)))) =
      -(((M z : Matrix (Fin p) (Fin p) ℝ)⁻¹ *
        ((fderiv ℝ M z (0, symBasisMat a b) : SymMat p) : Matrix (Fin p) (Fin p) ℝ) *
        ((M z : Matrix (Fin p) (Fin p) ℝ)⁻¹)ᵀ) c d) := by
    change -(((Matrix.symmetricCongruenceLinearMap ((M z : Matrix (Fin p) (Fin p) ℝ)⁻¹)
      (fderiv ℝ M z (0, symBasisMat a b)) : SymMat p) : Matrix (Fin p) (Fin p) ℝ) c d) = _
    rw [Matrix.coe_symmetricCongruenceLinearMap_apply]
  change (symEntryCLM p c d)
      (-((Matrix.symmetricCongruenceLinearMap ((M z : Matrix (Fin p) (Fin p) ℝ)⁻¹))
        (fderiv ℝ M z (0, symBasisMat a b)))) = _
  rw [hsub, hsym, Matrix.mul_apply, neg_inj]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
  rw [hMeq e f]

/-- The non-interacting logarithmic term `(1 / 2) * Real.log (det G₂)` in `Λ₂`. -/
def halfLogDet (z : ParamSpace p) : ℝ :=
  (1 / 2 : ℝ) * Real.log (z.2 : Matrix (Fin p) (Fin p) ℝ).det

theorem halfLogDet_def (z : ParamSpace p) :
    halfLogDet z = (1 / 2 : ℝ) * Real.log (z.2 : Matrix (Fin p) (Fin p) ℝ).det := by rfl

theorem contDiffAt_halfLogDet {r : ℕ∞ω} {z : ParamSpace p}
    (hz : (z.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    ContDiffAt ℝ r halfLogDet z := by
  have hdet : ContDiff ℝ r (fun w : ParamSpace p ↦ (w.2 : Matrix (Fin p) (Fin p) ℝ).det) :=
    symMat_det_contDiff.comp (ContinuousLinearMap.snd ℝ (FieldSpace p) (SymMat p)).contDiff
  exact (contDiffAt_const).mul ((hdet.contDiffAt).log hz.det_pos.ne')

theorem contDiffOn_halfLogDet {r : ℕ∞ω} :
    ContDiffOn ℝ r halfLogDet {z : ParamSpace p | (z.2 : Matrix (Fin p) (Fin p) ℝ).PosDef} :=
  fun _ hz ↦ (contDiffAt_halfLogDet hz).contDiffWithinAt

private noncomputable def traceInvPiLM (A : Matrix (Fin p) (Fin p) ℝ) :
    (Fin p → Fin p → ℝ) →ₗ[ℝ] ℝ where
  toFun H := (A⁻¹ * Matrix.of H).trace
  map_add' H₁ H₂ := by
    change (A⁻¹ * (Matrix.of H₁ + Matrix.of H₂)).trace = _
    rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' c H := by
    change (A⁻¹ * (c • Matrix.of H)).trace = _
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply]

private noncomputable def traceInvPiCLM (A : Matrix (Fin p) (Fin p) ℝ) :
    (Fin p → Fin p → ℝ) →L[ℝ] ℝ :=
  { toLinearMap := traceInvPiLM A
    cont := (traceInvPiLM A).continuous_of_finiteDimensional }

section OpNorm

open scoped Matrix.Norms.Operator

private noncomputable def piToOpMatrixCLM (p : ℕ) :
    (Fin p → Fin p → ℝ) →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
  { toLinearMap :=
      (Matrix.ofLinearEquiv ℝ : (Fin p → Fin p → ℝ) ≃ₗ[ℝ] Matrix (Fin p) (Fin p) ℝ).toLinearMap
    cont := LinearMap.continuous_of_finiteDimensional _ }

private lemma hasFDerivAt_log_det_pi {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) :
    HasFDerivAt (fun M : Fin p → Fin p → ℝ ↦ Real.log (Matrix.of M).det)
      (traceInvPiCLM A) (fun i j ↦ A i j) := by
  have hlog := Matrix.hasFDerivAt_log_det_of_posDef hA
  refine (hlog.comp (fun i j ↦ A i j) (piToOpMatrixCLM p).hasFDerivAt).congr_fderiv ?_
  ext H
  simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, traceInvPiCLM, traceInvPiLM,
    piToOpMatrixCLM]
  rfl

end OpNorm

private lemma hasFDerivAt_halfLogDet_aux {z : ParamSpace p}
    (hz : (z.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    HasFDerivAt halfLogDet
      (((1 / 2 : ℝ) • ((traceInvPiCLM (z.2 : Matrix (Fin p) (Fin p) ℝ)).comp (symToPi p))).comp
        (ContinuousLinearMap.snd ℝ (FieldSpace p) (SymMat p))) z := by
  have hpi := hasFDerivAt_log_det_pi hz
  have hcomp := (hpi.comp z ((symToPi p).comp
    (ContinuousLinearMap.snd ℝ (FieldSpace p) (SymMat p))).hasFDerivAt).const_mul (1 / 2 : ℝ)
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  simp [smul_eq_mul]

theorem partial1_halfLogDet {z : ParamSpace p}
    (hz : (z.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) (a : Fin p) :
    partial1 halfLogDet a z = 0 := by
  rw [partial1_def, (hasFDerivAt_halfLogDet_aux hz).fderiv]
  simp [traceInvPiCLM, traceInvPiLM]

theorem partial2_halfLogDet {z : ParamSpace p}
    (hz : (z.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) (a b : Fin p) :
    partial2 halfLogDet a b z = (1 / 2 : ℝ) * (z.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ a b := by
  rw [partial2_def, (hasFDerivAt_halfLogDet_aux hz).fderiv]
  have htr : ((z.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ *
      ((symBasisMat a b : SymMat p) : Matrix (Fin p) (Fin p) ℝ)).trace =
      (z.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ a b := by
    rw [Matrix.trace_mul_comm]
    have hinv := (selfAdjoint.isHermitian_coe z.2).inv
    simpa [symBasisMat_def] using TauCeti.trace_symmetricEntry_mul a b hinv
  change (1 / 2 : ℝ) * ((z.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ *
    ((symBasisMat a b : SymMat p) : Matrix (Fin p) (Fin p) ℝ)).trace = _
  rw [htr]

theorem partial2_partial2_halfLogDet {z : ParamSpace p}
    (hz : (z.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) (a b c d : Fin p) :
    partial2 (partial2 halfLogDet c d) a b z =
      -(1 / 4 : ℝ) *
        ((z.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ a c * (z.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ b d +
         (z.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ a d * (z.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ b c) := by
  have hev : partial2 halfLogDet c d =ᶠ[𝓝 z] fun w ↦
      (1 / 2 : ℝ) * ((TauCeti.symmetricInv w.2 : SymMat p) : Matrix (Fin p) (Fin p) ℝ) c d := by
    have hop : IsOpen {w : ParamSpace p | (w.2 : Matrix (Fin p) (Fin p) ℝ).PosDef} :=
      (TauCeti.isOpen_posDefMatrix p).preimage continuous_snd
    filter_upwards [hop.mem_nhds hz] with w hw
    rw [TauCeti.coe_symmetricInv]
    exact partial2_halfLogDet hw c d
  rw [partial2_congr_of_eventuallyEq hev, partial2_const_mul]
  have hsnd : DifferentiableAt ℝ (fun w : ParamSpace p ↦ w.2) z := differentiableAt_snd
  rw [partial2_symMatInv_entry hsnd hz.det_pos.ne' a b c d]
  simp only [partial2_coord2]
  have hsym : ((z.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹)ᵀ = (z.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (selfAdjoint.isHermitian_coe z.2).inv
  have hij (x y : Fin p) :
      (z.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ x y = (z.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ y x := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsym y) x
  have hsum : (∑ e : Fin p, ∑ f : Fin p,
      (z.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ c e *
        ((1 / 2 : ℝ) * ((if e = a ∧ f = b then 1 else 0) + (if e = b ∧ f = a then 1 else 0))) *
          (z.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ f d) =
      (1 / 2 : ℝ) * ((z.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ a c *
        (z.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ b d +
        (z.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ a d * (z.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ b c) := by
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    have ht1 : (∑ e : Fin p, ∑ f : Fin p,
        (z.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ c e *
          ((1 / 2 : ℝ) * (if e = a ∧ f = b then 1 else 0)) *
            (z.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ f d) =
        (1 / 2 : ℝ) * ((z.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ c a *
          (z.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ b d) := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp; ring
        · intro f _ hf; simp [hf]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro e _ he; refine Finset.sum_eq_zero fun f _ ↦ ?_; simp [he]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have ht2 : (∑ e : Fin p, ∑ f : Fin p,
        (z.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ c e *
          ((1 / 2 : ℝ) * (if e = b ∧ f = a then 1 else 0)) *
            (z.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ f d) =
        (1 / 2 : ℝ) * ((z.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ c b *
          (z.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ a d) := by
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp; ring
        · intro f _ hf; simp [hf]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro e _ he; refine Finset.sum_eq_zero fun f _ ↦ ?_; simp [he]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [ht1, ht2, hij c a, hij c b]
    ring
  rw [hsum]
  ring

end HalfLogDet

end Papers.arxiv_2305_16050
