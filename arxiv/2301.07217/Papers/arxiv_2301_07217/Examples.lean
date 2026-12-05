/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hatim Labrigui, Mohamed Rossafi, Abdeslam Touri, and Nadia Assila, "Integral Operator Frames on
Hilbert C*-modules", arXiv:2301.07217 (v1), https://arxiv.org/abs/2301.07217v1. Original paper
copyright (c) 2023 Hatim Labrigui, Mohamed Rossafi, Abdeslam Touri, and Nadia Assila, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by or affiliation with
the original authors or copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2301_07217.IntegralOperatorFrame

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Section 2 Examples: Diagonal `2×2` Matrix Hilbert `C*`-Module Frames over `[0, 1]`

This module formalizes Examples 2.2 and 2.6 of Labrigui, Rossafi, Touri, and Assila,
*Integral Operator Frames on Hilbert C*-modules* (`arXiv:2301.07217v1`,
`main.tex` lines 162–237 and 329–412), together with non-vacuity
witnesses for Theorem 2.3 Bochner reconstruction and Theorem 2.9 independent Parseval frames.

## Main declarations

* `Papers.arxiv_2301_07217.diagMat2Subalgebra`, `Papers.arxiv_2301_07217.DiagMat2`,
  `Papers.arxiv_2301_07217.diagMat2`, `Papers.arxiv_2301_07217.diagMat2Mul`: the `C*`-algebra of
  diagonal `2×2` complex matrices viewed as a Hilbert `C*`-module over itself.
* `Papers.arxiv_2301_07217.measureIcc01`, `Papers.arxiv_2301_07217.measureIcc01_real_univ`:
  Lebesgue measure restricted to `Set.Icc (0 : ℝ) 1`.
* `Papers.arxiv_2301_07217.example22Family`,
  `Papers.arxiv_2301_07217.example22_isIntegralOperatorFrame`,
  `Papers.arxiv_2301_07217.example22_frameOp_reconstruction`: Example 2.2 frame with bounds
  `1 / 4` and `1 / 3` and its Theorem 2.3 Bochner reconstruction identity.
* `Papers.arxiv_2301_07217.example26Family`,
  `Papers.arxiv_2301_07217.example26_isDual`,
  `Papers.arxiv_2301_07217.example26_dual_integral`: Example 2.6 dual integral operator frame
  with bounds `3` and `4` and strong Bochner-integral duality identity.
* `Papers.arxiv_2301_07217.independentFrame_l2_bool_witness`: non-vacuity witness for Parseval
  integral operator frames (Def 2.1), `IsIndependent` (Def 2.8), and Theorem 2.9 on
  `lp (fun _ : ℕ ↦ ℂ) 2` over `(Bool, Measure.count)`.

## Source correspondence

* Example 2.2 (`main.tex` L162–237): `DiagMat2`, `measureIcc01`, `example22Family`,
  `example22_isIntegralOperatorFrame`.
* Theorem 2.3 (, `main.tex` L259–286) non-vacuity witness:
  `example22_frameOp_reconstruction`.
* Example 2.6 (`main.tex` L329–412): `example26Family`, `example26_isDual`,
  `example26_dual_integral`.
* Definition 2.1, Definition 2.8, and Theorem 2.9 (,
  `main.tex` L435–492) non-vacuity witness: `independentFrame_l2_bool_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_07217

open scoped InnerProductSpace ComplexOrder CStarAlgebra
open CStarModule Filter MeasureTheory Topology

section MatrixExamples

/-- Closed `*-subalgebra` of diagonal `2×2` matrices in `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
def diagMat2Subalgebra : StarSubalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) where
  toSubalgebra :=
    { carrier := { M : CStarMatrix (Fin 2) (Fin 2) ℂ | M 0 1 = 0 ∧ M 1 0 = 0 }
      mul_mem' {M N} hM hN := by
        refine ⟨?_, ?_⟩
        · change ∑ k : Fin 2, M 0 k * N k 1 = 0
          rw [Fin.sum_univ_two, hM.1, hN.1, mul_zero, zero_mul, add_zero]
        · change ∑ k : Fin 2, M 1 k * N k 0 = 0
          rw [Fin.sum_univ_two, hM.2, hN.2, mul_zero, zero_mul, add_zero]
      one_mem' := ⟨CStarMatrix.one_apply_ne (by decide), CStarMatrix.one_apply_ne (by decide)⟩
      add_mem' {M N} hM hN :=
        ⟨by rw [CStarMatrix.add_apply, hM.1, hN.1, add_zero],
         by rw [CStarMatrix.add_apply, hM.2, hN.2, add_zero]⟩
      zero_mem' := ⟨rfl, rfl⟩
      algebraMap_mem' c := by
        refine ⟨?_, ?_⟩
        · rw [Algebra.algebraMap_eq_smul_one, CStarMatrix.smul_apply,
            CStarMatrix.one_apply_ne (by decide), smul_zero]
        · rw [Algebra.algebraMap_eq_smul_one, CStarMatrix.smul_apply,
            CStarMatrix.one_apply_ne (by decide), smul_zero] }
  star_mem' {M} hM :=
    ⟨by rw [CStarMatrix.star_apply, hM.2, star_zero],
     by rw [CStarMatrix.star_apply, hM.1, star_zero]⟩

@[simp, grind =] lemma mem_diagMat2Subalgebra_iff {M : CStarMatrix (Fin 2) (Fin 2) ℂ} :
    M ∈ diagMat2Subalgebra ↔ M 0 1 = 0 ∧ M 1 0 = 0 := Iff.rfl

/-- Closedness of `diagMat2Subalgebra` inside `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
lemma isClosed_diagMat2Subalgebra :
    IsClosed (diagMat2Subalgebra : Set (CStarMatrix (Fin 2) (Fin 2) ℂ)) := by
  change IsClosed { M : CStarMatrix (Fin 2) (Fin 2) ℂ | M 0 1 = 0 ∧ M 1 0 = 0 }
  have h01 : Continuous (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) :=
    (continuous_apply (1 : Fin 2)).comp (continuous_apply (0 : Fin 2))
  have h10 : Continuous (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) :=
    (continuous_apply (0 : Fin 2)).comp (continuous_apply (1 : Fin 2))
  exact (isClosed_eq h01 continuous_const).inter (isClosed_eq h10 continuous_const)

/-- Hilbert `C*`-module carrier of diagonal `2×2` complex matrices `{ diag(a, b) | a, b ∈ ℂ }`. -/
abbrev DiagMat2 : Type := diagMat2Subalgebra

/-- `C*`-algebra structure on `DiagMat2` inherited as a closed `*-subalgebra` of `2×2` matrices. -/
noncomputable instance instCStarAlgebraDiagMat2 : CStarAlgebra DiagMat2 :=
  StarSubalgebra.cstarAlgebra diagMat2Subalgebra (h_closed := isClosed_diagMat2Subalgebra)

/-- Construct the diagonal `2×2` matrix `diag(a, b)` in `DiagMat2`. -/
def diagMat2 (a b : ℂ) : DiagMat2 :=
  ⟨CStarMatrix.ofMatrix (Matrix.diagonal ![a, b]), by simp, by simp⟩

@[simp] lemma diagMat2_val_00 (a b : ℂ) : (diagMat2 a b).1 0 0 = a := by simp [diagMat2]
@[simp] lemma diagMat2_val_11 (a b : ℂ) : (diagMat2 a b).1 1 1 = b := by simp [diagMat2]

@[ext] lemma diagMat2_ext {X Y : DiagMat2} (h0 : X.1 0 0 = Y.1 0 0) (h1 : X.1 1 1 = Y.1 1 1) :
    X = Y := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact h0
  · exact X.2.1.trans Y.2.1.symm
  · exact X.2.2.trans Y.2.2.symm
  · exact h1

/-- Complex scalar multiplication on `diagMat2 a b`. -/
lemma diagMat2_smul (c a b : ℂ) : c • diagMat2 a b = diagMat2 (c * a) (c * b) := by
  ext <;> simp [smul_eq_mul]

/-- Multiplication formula for diagonal `2×2` matrices in `DiagMat2`. -/
lemma diagMat2_mul (a₁ b₁ a₂ b₂ : ℂ) :
    diagMat2 a₁ b₁ * diagMat2 a₂ b₂ = diagMat2 (a₁ * a₂) (b₁ * b₂) := by
  ext
  · change (∑ k : Fin 2, (diagMat2 a₁ b₁).1 0 k * (diagMat2 a₂ b₂).1 k 0) = a₁ * a₂
    rw [Fin.sum_univ_two]
    simp [(diagMat2 a₁ b₁).2.1, (diagMat2 a₂ b₂).2.2]
  · change (∑ k : Fin 2, (diagMat2 a₁ b₁).1 1 k * (diagMat2 a₂ b₂).1 k 1) = b₁ * b₂
    rw [Fin.sum_univ_two]
    simp [(diagMat2 a₁ b₁).2.2, (diagMat2 a₂ b₂).2.1]

/-- Left multiplication of an arbitrary `X : DiagMat2` by `diagMat2 a b`. -/
lemma diagMat2_mul_left (a b : ℂ) (X : DiagMat2) :
    diagMat2 a b * X = diagMat2 (a * X.1 0 0) (b * X.1 1 1) := by
  have hX : X = diagMat2 (X.1 0 0) (X.1 1 1) := by ext <;> simp
  nth_rw 1 [hX]
  exact diagMat2_mul a b (X.1 0 0) (X.1 1 1)

/-- Adjoint involution on `diagMat2 a b`. -/
lemma diagMat2_star (a b : ℂ) : star (diagMat2 a b) = diagMat2 (star a) (star b) := by
  ext <;> simp [CStarMatrix.star_apply]

/-- Commutativity of multiplication in `DiagMat2`. -/
lemma diagMat2_comm (X Y : DiagMat2) : X * Y = Y * X := by
  have hX : X = diagMat2 (X.1 0 0) (X.1 1 1) := by ext <;> simp
  have hY : Y = diagMat2 (Y.1 0 0) (Y.1 1 1) := by ext <;> simp
  rw [hX, hY, diagMat2_mul, diagMat2_mul, mul_comm (X.1 0 0), mul_comm (X.1 1 1)]

/-- `StarOrderedRing` structure on `DiagMat2` compatible with the inherited matrix order. -/
instance instStarOrderedRingDiagMat2 : StarOrderedRing DiagMat2 :=
  .of_nonneg_iff'
    (@fun a b (h : (a : CStarMatrix (Fin 2) (Fin 2) ℂ) ≤ b) c ↦
      add_le_add_right h (c : CStarMatrix (Fin 2) (Fin 2) ℂ))
    fun X ↦ by
      refine ⟨fun (hX : (0 : CStarMatrix (Fin 2) (Fin 2) ℂ) ≤ X.1) ↦ ?_,
        fun ⟨s, hs⟩ ↦ by
          change (0 : CStarMatrix (Fin 2) (Fin 2) ℂ) ≤ X.1
          simp [hs, star_mul_self_nonneg]⟩
      have hmem := StarOrderedRing.nonneg_iff.mp hX
      have hdiag_mem : ∀ M : CStarMatrix (Fin 2) (Fin 2) ℂ,
          M ∈ AddSubmonoid.closure (Set.range fun y : CStarMatrix (Fin 2) (Fin 2) ℂ ↦
            star y * y) → ∀ i : Fin 2, 0 ≤ M i i := by
        intro M hM i
        induction hM using AddSubmonoid.closure_induction with
        | mem y hy =>
          obtain ⟨S, rfl⟩ := hy
          dsimp only
          rw [CStarMatrix.mul_apply]
          refine Finset.sum_nonneg fun k _ ↦ ?_
          rw [CStarMatrix.star_apply]
          exact star_mul_self_nonneg (S k i)
        | zero => simp
        | add y z _ _ hy hz =>
          rw [CStarMatrix.add_apply]
          exact add_nonneg hy hz
      have hdiag : ∀ i : Fin 2, 0 ≤ X.1 i i := hdiag_mem _ hmem
      obtain ⟨ha0, haim⟩ := Complex.nonneg_iff.mp (hdiag 0)
      obtain ⟨hb0, hbim⟩ := Complex.nonneg_iff.mp (hdiag 1)
      let s : DiagMat2 := diagMat2 (√(X.1 0 0).re) (√(X.1 1 1).re)
      refine ⟨s, ?_⟩
      rw [diagMat2_star, diagMat2_mul, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt ha0, Real.mul_self_sqrt hb0]
      ext
      · simp [Complex.ext_iff, haim]
      · simp [Complex.ext_iff, hbim]

/-- Explicit `DiagMat2`-valued inner product `⟪X, Y⟫_DiagMat2 = Y * star X`. -/
lemma diagMat2_inner (X Y : DiagMat2) :
    ⟪X, Y⟫_DiagMat2 = diagMat2 (Y.1 0 0 * star (X.1 0 0)) (Y.1 1 1 * star (X.1 1 1)) := by
  have hX : X = diagMat2 (X.1 0 0) (X.1 1 1) := by ext <;> simp
  have hY : Y = diagMat2 (Y.1 0 0) (Y.1 1 1) := by ext <;> simp
  rw [WithCStarModule.inner_def]
  nth_rw 1 [hX, hY]
  rw [diagMat2_star, diagMat2_mul]

/-- Entrywise nonnegativity criterion for real diagonal matrices `diagMat2 r₁ r₂`. -/
lemma diagMat2_nonneg_of_nonneg {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    (0 : DiagMat2) ≤ diagMat2 r₁ r₂ := by
  let s : DiagMat2 := diagMat2 (√r₁) (√r₂)
  have hs : star s * s = diagMat2 r₁ r₂ := by
    rw [diagMat2_star, diagMat2_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hr₁, Real.mul_self_sqrt hr₂]
  rw [← hs]
  exact star_mul_self_nonneg s

/-- Continuity of `x ↦ diagMat2 (f x) (g x)` from continuity of its diagonal entries. -/
lemma continuous_diagMat2 {X : Type*} [TopologicalSpace X] {f g : X → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ diagMat2 (f x) (g x)) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · simpa [diagMat2] using hf
  · simpa [diagMat2] using (continuous_const : Continuous fun _ : X ↦ (0 : ℂ))
  · simpa [diagMat2] using (continuous_const : Continuous fun _ : X ↦ (0 : ℂ))
  · simpa [diagMat2] using hg

/-- Multiplication operator `X ↦ diag(a, b) * X` on `DiagMat2`, bundled as an adjointable
endomorphism. -/
noncomputable def diagMat2Mul (a b : ℂ) : AdjointableEnd DiagMat2 DiagMat2 where
  toContinuousLinearMap :=
    { toFun X := diagMat2 a b * X
      map_add' _ _ := mul_add _ _ _
      map_smul' c X := by simp
      cont := continuous_const.mul continuous_id }
  adjoint :=
    { toFun X := diagMat2 (star a) (star b) * X
      map_add' _ _ := mul_add _ _ _
      map_smul' c X := by simp
      cont := continuous_const.mul continuous_id }
  inner_map_left' X Y := by
    simp only [WithCStarModule.inner_def, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, star_mul, ← diagMat2_star]
    rw [← mul_assoc, diagMat2_comm (Y * star X) (star (diagMat2 a b)), mul_assoc]

@[simp, grind =] lemma diagMat2Mul_apply (a b : ℂ) (X : DiagMat2) :
    diagMat2Mul a b X = diagMat2 a b * X := rfl

@[simp, grind =] lemma diagMat2Mul_adjoint_apply (a b : ℂ) (X : DiagMat2) :
    (diagMat2Mul a b).adjoint X = diagMat2 (star a) (star b) * X := rfl

/-- Lebesgue measure restricted to the compact interval `Set.Icc (0 : ℝ) 1`. -/
noncomputable def measureIcc01 : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume

/-- Finiteness of Lebesgue measure restricted to `Set.Icc (0 : ℝ) 1`. -/
instance instIsFiniteMeasureMeasureIcc01 : IsFiniteMeasure measureIcc01 := by
  constructor
  rw [measureIcc01, Measure.comap_apply _ Subtype.val_injective
    (fun _ hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
    _ MeasurableSet.univ]
  have himg : (Subtype.val '' (Set.univ : Set (Set.Icc (0 : ℝ) 1))) = Set.Icc (0 : ℝ) 1 := by
    ext x; simp
  rw [himg, Real.volume_Icc]
  norm_num

@[simp] lemma measureIcc01_real_univ : measureIcc01.real Set.univ = 1 := by
  rw [Measure.real, measureIcc01, Measure.comap_apply _ Subtype.val_injective
    (fun _ hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
    _ MeasurableSet.univ]
  have himg : (Subtype.val '' (Set.univ : Set (Set.Icc (0 : ℝ) 1))) = Set.Icc (0 : ℝ) 1 := by
    ext x; simp
  rw [himg, Real.volume_Icc]
  norm_num

/-- Entrywise Bochner integration of continuous `DiagMat2`-valued functions over `measureIcc01`. -/
lemma integral_diagMat2_eq {f g : Set.Icc (0 : ℝ) 1 → ℂ} (hf : Continuous f) (hg : Continuous g) :
    ∫ w, diagMat2 (f w) (g w) ∂measureIcc01 =
      diagMat2 (∫ w, f w ∂measureIcc01) (∫ w, g w ∂measureIcc01) := by
  have hint_f : Integrable f measureIcc01 := hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hint_g : Integrable g measureIcc01 := hg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  let L₀ : ℂ →L[ℂ] DiagMat2 :=
    { toFun c := diagMat2 c 0
      map_add' c₁ c₂ := by ext <;> simp
      map_smul' r c := by ext <;> simp [smul_eq_mul]
      cont := continuous_diagMat2 continuous_id continuous_const }
  let L₁ : ℂ →L[ℂ] DiagMat2 :=
    { toFun c := diagMat2 0 c
      map_add' c₁ c₂ := by ext <;> simp
      map_smul' r c := by ext <;> simp [smul_eq_mul]
      cont := continuous_diagMat2 continuous_const continuous_id }
  have hsplit : (fun w ↦ diagMat2 (f w) (g w)) = fun w ↦ L₀ (f w) + L₁ (g w) := by
    funext w
    ext <;> simp [L₀, L₁]
  rw [hsplit, integral_add (L₀.integrable_comp hint_f) (L₁.integrable_comp hint_g),
    L₀.integral_comp_comm hint_f, L₁.integral_comp_comm hint_g]
  ext <;> simp [L₀, L₁]

/-- Exact integral `∫ w in [0, 1], (w ^ 2 : ℂ) = 1 / 3` over `measureIcc01`. -/
lemma integral_sq_measureIcc01 :
    ∫ w : Set.Icc (0 : ℝ) 1, ((w : ℝ) ^ 2 : ℂ) ∂measureIcc01 = (1 / 3 : ℂ) := by
  have hint : Integrable (fun w : Set.Icc (0 : ℝ) 1 ↦ (w : ℝ) ^ 2) measureIcc01 :=
    (continuous_subtype_val.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre : ∫ w : Set.Icc (0 : ℝ) 1, ((w : ℝ) ^ 2 : ℂ) ∂measureIcc01 =
      ((∫ w : Set.Icc (0 : ℝ) 1, (w : ℝ) ^ 2 ∂measureIcc01 : ℝ) : ℂ) := by
    simpa using (Complex.ofRealCLM.integral_comp_comm hint)
  rw [hre, measureIcc01, integral_subtype_comap measurableSet_Icc (fun x : ℝ ↦ x ^ 2),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow]
  norm_num

/-- Operator family `T_w(diag(a, b)) = diag(w * a, (√3 * w / 2) * b)` on `DiagMat2` over
`([0, 1], measureIcc01)`. -/
noncomputable def example22Family (w : Set.Icc (0 : ℝ) 1) : AdjointableEnd DiagMat2 DiagMat2 :=
  diagMat2Mul (w : ℝ) (√3 * (w : ℝ) / 2)

/-- `example22Family` is an integral operator frame on `DiagMat2` with frame bounds `1 / 4` and
`1 / 3`. -/
theorem example22_isIntegralOperatorFrame :
    IsIntegralOperatorFrameWithBounds measureIcc01 example22Family (1 / 4) (1 / 3) := by
  have hc1 : Continuous (fun w : Set.Icc (0 : ℝ) 1 ↦ ((w : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_subtype_val
  have hc2 : Continuous (fun w : Set.Icc (0 : ℝ) 1 ↦ (√3 : ℂ) * ((w : ℝ) : ℂ) / 2) :=
    (continuous_const.mul hc1).div_const 2
  have hTm : ∀ X : DiagMat2, AEStronglyMeasurable (fun w ↦ example22Family w X) measureIcc01 :=
    fun X ↦ by
      have heq : (fun w : Set.Icc (0 : ℝ) 1 ↦ example22Family w X) =
          fun w : Set.Icc (0 : ℝ) 1 ↦
            diagMat2 ((w : ℝ) : ℂ) ((√3 : ℂ) * ((w : ℝ) : ℂ) / 2) * X := by
        funext w
        rw [example22Family, diagMat2Mul_apply]
      rw [heq]
      exact ((continuous_diagMat2 hc1 hc2).mul continuous_const).aestronglyMeasurable
  have hTadj : ∀ Y : DiagMat2,
      AEStronglyMeasurable (fun w ↦ (example22Family w).adjoint Y) measureIcc01 := fun Y ↦ by
    have heq : (fun w : Set.Icc (0 : ℝ) 1 ↦ (example22Family w).adjoint Y) =
        fun w : Set.Icc (0 : ℝ) 1 ↦
          diagMat2 (star ((w : ℝ) : ℂ)) (star ((√3 : ℂ) * ((w : ℝ) : ℂ) / 2)) * Y := by
      funext w
      rw [example22Family, diagMat2Mul_adjoint_apply]
    rw [heq]
    exact ((continuous_diagMat2 (continuous_star.comp hc1)
      (continuous_star.comp hc2)).mul continuous_const).aestronglyMeasurable
  have hinner_eq : ∀ X : DiagMat2, (fun w : Set.Icc (0 : ℝ) 1 ↦
      ⟪example22Family w X, example22Family w X⟫_DiagMat2) =
      fun w : Set.Icc (0 : ℝ) 1 ↦ diagMat2 (((w : ℝ) : ℂ) ^ 2 * (X.1 0 0 * star (X.1 0 0)))
        ((3 / 4 : ℂ) * ((w : ℝ) : ℂ) ^ 2 * (X.1 1 1 * star (X.1 1 1))) := fun X ↦ by
    funext w
    rw [example22Family, diagMat2Mul_apply, diagMat2_mul_left, diagMat2_inner]
    have hconj2 : (starRingEnd ℂ) (2 : ℂ) = 2 := Complex.conj_ofReal 2
    have hconj3 : (starRingEnd ℂ) (√3 : ℂ) = √3 := Complex.conj_ofReal (√3)
    have hconjw : (starRingEnd ℂ) ((w : ℝ) : ℂ) = (w : ℝ) := Complex.conj_ofReal (w : ℝ)
    simp only [diagMat2_val_00, diagMat2_val_11, star_mul, Complex.star_def, map_div₀, map_mul,
      hconj2, hconj3, hconjw]
    ext
    · simp only [diagMat2_val_00]; ring
    · simp only [diagMat2_val_11]
      have h3 : ((√3 : ℝ) : ℂ) * ((√3 : ℝ) : ℂ) = 3 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
        norm_num
      calc _ = ((√3 : ℂ) * (√3 : ℂ)) / 4 * ((w : ℂ) ^ 2) *
              (X.1 1 1 * starRingEnd ℂ (X.1 1 1)) := by ring
        _ = (3 / 4 : ℂ) * ((w : ℝ) : ℂ) ^ 2 * (X.1 1 1 * star (X.1 1 1)) := by
              rw [h3]; rfl
  have hTint : ∀ X : DiagMat2,
      Integrable (fun w ↦ ⟪example22Family w X, example22Family w X⟫_DiagMat2) measureIcc01 :=
    fun X ↦ by
      rw [hinner_eq X]
      exact (continuous_diagMat2 ((hc1.pow 2).mul continuous_const)
        ((continuous_const.mul (hc1.pow 2)).mul continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_val : ∀ X : DiagMat2,
      ∫ w, ⟪example22Family w X, example22Family w X⟫_DiagMat2 ∂measureIcc01 =
        diagMat2 ((1 / 3 : ℂ) * (X.1 0 0 * star (X.1 0 0)))
          ((1 / 4 : ℂ) * (X.1 1 1 * star (X.1 1 1))) := fun X ↦ by
    have hf : Continuous (fun w : Set.Icc (0 : ℝ) 1 ↦
        ((w : ℝ) : ℂ) ^ 2 * (X.1 0 0 * star (X.1 0 0))) := (hc1.pow 2).mul continuous_const
    have hg : Continuous (fun w : Set.Icc (0 : ℝ) 1 ↦
        (3 / 4 : ℂ) * ((w : ℝ) : ℂ) ^ 2 * (X.1 1 1 * star (X.1 1 1))) :=
      (continuous_const.mul (hc1.pow 2)).mul continuous_const
    have hsq : ∫ w : Set.Icc (0 : ℝ) 1, ((w : ℝ) : ℂ) ^ 2 ∂measureIcc01 = (1 / 3 : ℂ) := by
      simpa using integral_sq_measureIcc01
    rw [hinner_eq X, integral_diagMat2_eq hf hg]
    ext
    · simp only [diagMat2_val_00]
      rw [integral_mul_const, hsq]
    · simp only [diagMat2_val_11]
      rw [integral_mul_const, integral_const_mul, hsq]
      ring
  refine ⟨by norm_num, by norm_num, hTm, hTadj, hTint, fun X ↦ ?_⟩
  rw [hint_val X, ← sub_nonneg, ← sub_nonneg (a := (1 / 3 : ℝ) • ⟪X, X⟫_DiagMat2)]
  have hXX : ⟪X, X⟫_DiagMat2 =
      diagMat2 (X.1 0 0 * star (X.1 0 0)) (X.1 1 1 * star (X.1 1 1)) := diagMat2_inner X X
  have ha_real : (X.1 0 0 * star (X.1 0 0)) = ((X.1 0 0 * star (X.1 0 0)).re : ℂ) := by
    simp [Complex.mul_conj]
  have hb_real : (X.1 1 1 * star (X.1 1 1)) = ((X.1 1 1 * star (X.1 1 1)).re : ℂ) := by
    simp [Complex.mul_conj]
  have ha_nn : 0 ≤ (X.1 0 0 * star (X.1 0 0)).re :=
    (Complex.nonneg_iff.mp (mul_star_self_nonneg _)).1
  have hb_nn : 0 ≤ (X.1 1 1 * star (X.1 1 1)).re :=
    (Complex.nonneg_iff.mp (mul_star_self_nonneg _)).1
  refine ⟨?_, ?_⟩
  · have hdiff : diagMat2 ((1 / 3 : ℂ) * (X.1 0 0 * star (X.1 0 0)))
          ((1 / 4 : ℂ) * (X.1 1 1 * star (X.1 1 1))) -
        (1 / 4 : ℝ) • ⟪X, X⟫_DiagMat2 =
        diagMat2 (((1 / 12 * (X.1 0 0 * star (X.1 0 0)).re : ℝ) : ℂ)) (0 : ℝ) := by
      rw [hXX, ← Complex.coe_smul, diagMat2_smul]
      ext
      · simp only [diagMat2_val_00, AddSubgroupClass.coe_sub, CStarMatrix.sub_apply]
        nth_rw 1 [ha_real]; nth_rw 2 [ha_real]
        push_cast; ring
      · simp only [diagMat2_val_11, AddSubgroupClass.coe_sub, CStarMatrix.sub_apply]
        push_cast; ring
    rw [hdiff]
    exact diagMat2_nonneg_of_nonneg (mul_nonneg (by norm_num) ha_nn) le_rfl
  · have hdiff : (1 / 3 : ℝ) • ⟪X, X⟫_DiagMat2 -
        diagMat2 ((1 / 3 : ℂ) * (X.1 0 0 * star (X.1 0 0)))
          ((1 / 4 : ℂ) * (X.1 1 1 * star (X.1 1 1))) =
        diagMat2 (0 : ℝ) (((1 / 12 * (X.1 1 1 * star (X.1 1 1)).re : ℝ) : ℂ)) := by
      rw [hXX, ← Complex.coe_smul, diagMat2_smul]
      ext
      · simp only [diagMat2_val_00, AddSubgroupClass.coe_sub, CStarMatrix.sub_apply]
        push_cast; ring
      · simp only [diagMat2_val_11, AddSubgroupClass.coe_sub, CStarMatrix.sub_apply]
        nth_rw 1 [hb_real]; nth_rw 2 [hb_real]
        push_cast; ring
    rw [hdiff]
    exact diagMat2_nonneg_of_nonneg le_rfl (mul_nonneg (by norm_num) hb_nn)

/-- Operator family `Lam_w(diag(a, b)) = diag(3 * w * a, 2 * √3 * w * b)` on `DiagMat2` over
`[0, 1]`. -/
noncomputable def example26Family (w : Set.Icc (0 : ℝ) 1) : AdjointableEnd DiagMat2 DiagMat2 :=
  diagMat2Mul (3 * (w : ℝ)) (2 * √3 * (w : ℝ))

/-- `example26Family` is an integral operator frame on `DiagMat2` with bounds `3` and `4`, and is
a dual integral operator frame for `example22Family`. -/
theorem example26_isDual :
    IsIntegralOperatorFrameWithBounds measureIcc01 example26Family 3 4 ∧
      IsDualIntegralOperatorFrame measureIcc01 example22Family example26Family := by
  have hc1 : Continuous (fun w : Set.Icc (0 : ℝ) 1 ↦ ((w : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_subtype_val
  have hca : Continuous (fun w : Set.Icc (0 : ℝ) 1 ↦ (3 : ℂ) * ((w : ℝ) : ℂ)) :=
    continuous_const.mul hc1
  have hcb : Continuous (fun w : Set.Icc (0 : ℝ) 1 ↦ (2 * (√3 : ℂ)) * ((w : ℝ) : ℂ)) :=
    continuous_const.mul hc1
  have hTm : ∀ X : DiagMat2, AEStronglyMeasurable (fun w ↦ example26Family w X) measureIcc01 :=
    fun X ↦ by
      have heq : (fun w : Set.Icc (0 : ℝ) 1 ↦ example26Family w X) =
          fun w : Set.Icc (0 : ℝ) 1 ↦
            diagMat2 ((3 : ℂ) * ((w : ℝ) : ℂ)) ((2 * (√3 : ℂ)) * ((w : ℝ) : ℂ)) * X := by
        funext w
        rw [example26Family, diagMat2Mul_apply]
      rw [heq]
      exact ((continuous_diagMat2 hca hcb).mul continuous_const).aestronglyMeasurable
  have hTadj : ∀ Y : DiagMat2,
      AEStronglyMeasurable (fun w ↦ (example26Family w).adjoint Y) measureIcc01 := fun Y ↦ by
    have heq : (fun w : Set.Icc (0 : ℝ) 1 ↦ (example26Family w).adjoint Y) =
        fun w : Set.Icc (0 : ℝ) 1 ↦ diagMat2 (star ((3 : ℂ) * ((w : ℝ) : ℂ)))
          (star ((2 * (√3 : ℂ)) * ((w : ℝ) : ℂ))) * Y := by
      funext w
      rw [example26Family, diagMat2Mul_adjoint_apply]
    rw [heq]
    exact ((continuous_diagMat2 (continuous_star.comp hca)
      (continuous_star.comp hcb)).mul continuous_const).aestronglyMeasurable
  have hinner_eq : ∀ X : DiagMat2, (fun w : Set.Icc (0 : ℝ) 1 ↦
      ⟪example26Family w X, example26Family w X⟫_DiagMat2) =
      fun w : Set.Icc (0 : ℝ) 1 ↦
        diagMat2 ((9 : ℂ) * ((w : ℝ) : ℂ) ^ 2 * (X.1 0 0 * star (X.1 0 0)))
          ((12 : ℂ) * ((w : ℝ) : ℂ) ^ 2 * (X.1 1 1 * star (X.1 1 1))) := fun X ↦ by
    funext w
    rw [example26Family, diagMat2Mul_apply, diagMat2_mul_left, diagMat2_inner]
    have hconj2 : (starRingEnd ℂ) (2 : ℂ) = 2 := Complex.conj_ofReal 2
    have hconj3 : (starRingEnd ℂ) (3 : ℂ) = 3 := Complex.conj_ofReal 3
    have hconjsr3 : (starRingEnd ℂ) (√3 : ℂ) = √3 := Complex.conj_ofReal (√3)
    have hconjw : (starRingEnd ℂ) ((w : ℝ) : ℂ) = (w : ℝ) := Complex.conj_ofReal (w : ℝ)
    simp only [diagMat2_val_00, diagMat2_val_11, star_mul, Complex.star_def,
      hconj2, hconj3, hconjsr3, hconjw]
    ext
    · simp only [diagMat2_val_00]; ring
    · simp only [diagMat2_val_11]
      have h3 : ((√3 : ℝ) : ℂ) * ((√3 : ℝ) : ℂ) = 3 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
        norm_num
      calc _ = 4 * ((√3 : ℂ) * (√3 : ℂ)) * ((w : ℂ) ^ 2) *
              (X.1 1 1 * starRingEnd ℂ (X.1 1 1)) := by ring
        _ = (12 : ℂ) * ((w : ℝ) : ℂ) ^ 2 * (X.1 1 1 * starRingEnd ℂ (X.1 1 1)) := by
              rw [h3]; ring
  have hTint : ∀ X : DiagMat2,
      Integrable (fun w ↦ ⟪example26Family w X, example26Family w X⟫_DiagMat2) measureIcc01 :=
    fun X ↦ by
      rw [hinner_eq X]
      exact (continuous_diagMat2 ((continuous_const.mul (hc1.pow 2)).mul continuous_const)
        ((continuous_const.mul (hc1.pow 2)).mul continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint_val : ∀ X : DiagMat2,
      ∫ w, ⟪example26Family w X, example26Family w X⟫_DiagMat2 ∂measureIcc01 =
        diagMat2 ((3 : ℂ) * (X.1 0 0 * star (X.1 0 0)))
          ((4 : ℂ) * (X.1 1 1 * star (X.1 1 1))) := fun X ↦ by
    have hf : Continuous (fun w : Set.Icc (0 : ℝ) 1 ↦
        (9 : ℂ) * ((w : ℝ) : ℂ) ^ 2 * (X.1 0 0 * star (X.1 0 0))) :=
      (continuous_const.mul (hc1.pow 2)).mul continuous_const
    have hg : Continuous (fun w : Set.Icc (0 : ℝ) 1 ↦
        (12 : ℂ) * ((w : ℝ) : ℂ) ^ 2 * (X.1 1 1 * star (X.1 1 1))) :=
      (continuous_const.mul (hc1.pow 2)).mul continuous_const
    rw [hinner_eq X, integral_diagMat2_eq hf hg]
    have hsq : ∫ w : Set.Icc (0 : ℝ) 1, ((w : ℝ) : ℂ) ^ 2 ∂measureIcc01 = (1 / 3 : ℂ) := by
      simpa using integral_sq_measureIcc01
    ext
    · simp only [diagMat2_val_00]
      rw [integral_mul_const, integral_const_mul, hsq]
      ring
    · simp only [diagMat2_val_11]
      rw [integral_mul_const, integral_const_mul, hsq]
      ring
  have hframe26 : IsIntegralOperatorFrameWithBounds measureIcc01 example26Family 3 4 := by
    refine ⟨by norm_num, by norm_num, hTm, hTadj, hTint, fun X ↦ ?_⟩
    rw [hint_val X, ← sub_nonneg, ← sub_nonneg (a := (4 : ℝ) • ⟪X, X⟫_DiagMat2)]
    have hXX : ⟪X, X⟫_DiagMat2 =
        diagMat2 (X.1 0 0 * star (X.1 0 0)) (X.1 1 1 * star (X.1 1 1)) := diagMat2_inner X X
    have ha_real : (X.1 0 0 * star (X.1 0 0)) = ((X.1 0 0 * star (X.1 0 0)).re : ℂ) := by
      simp [Complex.mul_conj]
    have hb_real : (X.1 1 1 * star (X.1 1 1)) = ((X.1 1 1 * star (X.1 1 1)).re : ℂ) := by
      simp [Complex.mul_conj]
    have ha_nn : 0 ≤ (X.1 0 0 * star (X.1 0 0)).re :=
      (Complex.nonneg_iff.mp (mul_star_self_nonneg _)).1
    have hb_nn : 0 ≤ (X.1 1 1 * star (X.1 1 1)).re :=
      (Complex.nonneg_iff.mp (mul_star_self_nonneg _)).1
    refine ⟨?_, ?_⟩
    · have hdiff : diagMat2 ((3 : ℂ) * (X.1 0 0 * star (X.1 0 0)))
            ((4 : ℂ) * (X.1 1 1 * star (X.1 1 1))) - (3 : ℝ) • ⟪X, X⟫_DiagMat2 =
          diagMat2 (0 : ℝ) (((1 * (X.1 1 1 * star (X.1 1 1)).re : ℝ) : ℂ)) := by
        rw [hXX, ← Complex.coe_smul, diagMat2_smul]
        ext
        · simp only [diagMat2_val_00, AddSubgroupClass.coe_sub, CStarMatrix.sub_apply]
          push_cast; ring
        · simp only [diagMat2_val_11, AddSubgroupClass.coe_sub, CStarMatrix.sub_apply]
          nth_rw 1 [hb_real]; nth_rw 2 [hb_real]
          push_cast; ring
      rw [hdiff]
      exact diagMat2_nonneg_of_nonneg le_rfl (mul_nonneg (by norm_num) hb_nn)
    · have hdiff : (4 : ℝ) • ⟪X, X⟫_DiagMat2 -
          diagMat2 ((3 : ℂ) * (X.1 0 0 * star (X.1 0 0)))
            ((4 : ℂ) * (X.1 1 1 * star (X.1 1 1))) =
          diagMat2 (((1 * (X.1 0 0 * star (X.1 0 0)).re : ℝ) : ℂ)) (0 : ℝ) := by
        rw [hXX, ← Complex.coe_smul, diagMat2_smul]
        ext
        · simp only [diagMat2_val_00, AddSubgroupClass.coe_sub, CStarMatrix.sub_apply]
          nth_rw 1 [ha_real]; nth_rw 2 [ha_real]
          push_cast; ring
        · simp only [diagMat2_val_11, AddSubgroupClass.coe_sub, CStarMatrix.sub_apply]
          push_cast; ring
      rw [hdiff]
      exact diagMat2_nonneg_of_nonneg (mul_nonneg (by norm_num) ha_nn) le_rfl
  refine ⟨hframe26, ⟨1 / 4, 1 / 3, example22_isIntegralOperatorFrame⟩,
    ⟨3, 4, hframe26⟩, fun X Y ↦ ?_⟩
  have hmix : (fun w : Set.Icc (0 : ℝ) 1 ↦ ⟪example22Family w Y, example26Family w X⟫_DiagMat2) =
      fun w : Set.Icc (0 : ℝ) 1 ↦
        diagMat2 ((3 : ℂ) * ((w : ℝ) : ℂ) ^ 2 * (X.1 0 0 * star (Y.1 0 0)))
          ((3 : ℂ) * ((w : ℝ) : ℂ) ^ 2 * (X.1 1 1 * star (Y.1 1 1))) := by
    funext w
    rw [example22Family, example26Family, diagMat2Mul_apply, diagMat2Mul_apply,
      diagMat2_mul_left, diagMat2_mul_left, diagMat2_inner]
    have hconj2 : (starRingEnd ℂ) (2 : ℂ) = 2 := Complex.conj_ofReal 2
    have hconj3 : (starRingEnd ℂ) (√3 : ℂ) = √3 := Complex.conj_ofReal (√3)
    have hconjw : (starRingEnd ℂ) ((w : ℝ) : ℂ) = (w : ℝ) := Complex.conj_ofReal (w : ℝ)
    simp only [diagMat2_val_00, diagMat2_val_11, star_mul, Complex.star_def, map_div₀, map_mul,
      hconj2, hconj3, hconjw]
    ext
    · simp only [diagMat2_val_00]; ring
    · simp only [diagMat2_val_11]
      have h3 : ((√3 : ℝ) : ℂ) * ((√3 : ℝ) : ℂ) = 3 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
        norm_num
      calc _ = ((√3 : ℂ) * (√3 : ℂ)) * ((w : ℂ) ^ 2) *
              (X.1 1 1 * starRingEnd ℂ (Y.1 1 1)) := by ring
        _ = (3 : ℂ) * ((w : ℝ) : ℂ) ^ 2 * (X.1 1 1 * starRingEnd ℂ (Y.1 1 1)) := by
              rw [h3]
  have hf : Continuous (fun w : Set.Icc (0 : ℝ) 1 ↦
      (3 : ℂ) * ((w : ℝ) : ℂ) ^ 2 * (X.1 0 0 * star (Y.1 0 0))) :=
    (continuous_const.mul (hc1.pow 2)).mul continuous_const
  have hg : Continuous (fun w : Set.Icc (0 : ℝ) 1 ↦
      (3 : ℂ) * ((w : ℝ) : ℂ) ^ 2 * (X.1 1 1 * star (Y.1 1 1))) :=
    (continuous_const.mul (hc1.pow 2)).mul continuous_const
  rw [hmix, integral_diagMat2_eq hf hg, diagMat2_inner]
  have hsq : ∫ w : Set.Icc (0 : ℝ) 1, ((w : ℝ) : ℂ) ^ 2 ∂measureIcc01 = (1 / 3 : ℂ) := by
    simpa using integral_sq_measureIcc01
  ext
  · simp only [diagMat2_val_00]
    rw [integral_mul_const, integral_const_mul, hsq]
    ring
  · simp only [diagMat2_val_11]
    rw [integral_mul_const, integral_const_mul, hsq]
    ring

/-- Strong Bochner-integral duality identity for Example 2.6 (`main.tex` L394–410):
`∫ w, (example22Family w).adjoint (example26Family w X) ∂measureIcc01 = X`. -/
theorem example26_dual_integral (X : DiagMat2) :
    ∫ w, (example22Family w).adjoint (example26Family w X) ∂measureIcc01 = X := by
  have hc1 : Continuous (fun w : Set.Icc (0 : ℝ) 1 ↦ ((w : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_subtype_val
  have hc2 : Continuous (fun w : Set.Icc (0 : ℝ) 1 ↦ (√3 : ℂ) * ((w : ℝ) : ℂ) / 2) :=
    (continuous_const.mul hc1).div_const 2
  have hca : Continuous (fun w : Set.Icc (0 : ℝ) 1 ↦ (3 : ℂ) * ((w : ℝ) : ℂ)) :=
    continuous_const.mul hc1
  have hcb : Continuous (fun w : Set.Icc (0 : ℝ) 1 ↦ (2 * (√3 : ℂ)) * ((w : ℝ) : ℂ)) :=
    continuous_const.mul hc1
  have heq : (fun w : Set.Icc (0 : ℝ) 1 ↦ (example22Family w).adjoint (example26Family w X)) =
      fun w : Set.Icc (0 : ℝ) 1 ↦
        diagMat2 (star ((w : ℝ) : ℂ)) (star ((√3 : ℂ) * ((w : ℝ) : ℂ) / 2)) *
          (diagMat2 ((3 : ℂ) * ((w : ℝ) : ℂ)) ((2 * (√3 : ℂ)) * ((w : ℝ) : ℂ)) * X) := by
    funext w
    rw [example22Family, example26Family, diagMat2Mul_apply, diagMat2Mul_adjoint_apply]
  have hcont :
      Continuous (fun w : Set.Icc (0 : ℝ) 1 ↦
        (example22Family w).adjoint (example26Family w X)) := by
    rw [heq]
    exact (continuous_diagMat2 (continuous_star.comp hc1) (continuous_star.comp hc2)).mul
      ((continuous_diagMat2 hca hcb).mul continuous_const)
  have hint :
      Integrable (fun w : Set.Icc (0 : ℝ) 1 ↦
        (example22Family w).adjoint (example26Family w X)) measureIcc01 :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact (example26_isDual.2.eq_integral_of_integrable hint).symm

/-- Non-vacuity witness for Theorem 2.3 (`frameOp_reconstruction`): on `DiagMat2` over `[0, 1]`,
the Bochner reconstruction formula holds for every `X : DiagMat2`. -/
theorem example22_frameOp_reconstruction (X : DiagMat2) :
    let hT := example22_isIntegralOperatorFrame
    let Sinv : AdjointableEnd DiagMat2 DiagMat2 := ↑(frameOp_isUnit hT).unit⁻¹
    X = ∫ w, Sinv ((example22Family w).adjoint (example22Family w X)) ∂measureIcc01 := by
  have hc1 : Continuous (fun w : Set.Icc (0 : ℝ) 1 ↦ ((w : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_subtype_val
  have hc2 : Continuous (fun w : Set.Icc (0 : ℝ) 1 ↦ (√3 : ℂ) * ((w : ℝ) : ℂ) / 2) :=
    (continuous_const.mul hc1).div_const 2
  have heq : (fun w : Set.Icc (0 : ℝ) 1 ↦ (example22Family w).adjoint (example22Family w X)) =
      fun w : Set.Icc (0 : ℝ) 1 ↦
        diagMat2 (star ((w : ℝ) : ℂ)) (star ((√3 : ℂ) * ((w : ℝ) : ℂ) / 2)) *
          (diagMat2 ((w : ℝ) : ℂ) ((√3 : ℂ) * ((w : ℝ) : ℂ) / 2) * X) := by
    funext w
    rw [example22Family, diagMat2Mul_apply, diagMat2Mul_adjoint_apply]
  have hcont :
      Continuous (fun w : Set.Icc (0 : ℝ) 1 ↦
        (example22Family w).adjoint (example22Family w X)) := by
    rw [heq]
    exact (continuous_diagMat2 (continuous_star.comp hc1) (continuous_star.comp hc2)).mul
      ((continuous_diagMat2 hc1 hc2).mul continuous_const)
  have hint :
      Integrable (fun w : Set.Icc (0 : ℝ) 1 ↦
        (example22Family w).adjoint (example22Family w X)) measureIcc01 :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact frameOp_reconstruction example22_isIntegralOperatorFrame hint

end MatrixExamples

section SequenceWitness

open scoped ENNReal

private abbrev l2Seqℂ : Type := lp (fun _ : ℕ ↦ ℂ) 2

private noncomputable def evenSplitFun (x : l2Seqℂ) : l2Seqℂ :=
  ⟨fun n ↦ x (2 * n), by
    refine memℓp_gen ?_
    have hx : Summable (fun k : ℕ ↦ ‖x k‖ ^ (2 : ℝ≥0∞).toReal) :=
      (lp.memℓp x).summable (by norm_num)
    exact hx.comp_injective fun m n (h : 2 * m = 2 * n) ↦ by omega⟩

private noncomputable def oddSplitFun (x : l2Seqℂ) : l2Seqℂ :=
  ⟨fun n ↦ x (2 * n + 1), by
    refine memℓp_gen ?_
    have hx : Summable (fun k : ℕ ↦ ‖x k‖ ^ (2 : ℝ≥0∞).toReal) :=
      (lp.memℓp x).summable (by norm_num)
    exact hx.comp_injective fun m n (h : 2 * m + 1 = 2 * n + 1) ↦ by omega⟩

private noncomputable def evenInsertFun (y : l2Seqℂ) : l2Seqℂ :=
  ⟨fun k ↦ if k % 2 = 0 then y (k / 2) else 0, by
    refine memℓp_gen ?_
    let f : ℕ → ℝ := fun k ↦ ‖if k % 2 = 0 then y (k / 2) else 0‖ ^ (2 : ℝ≥0∞).toReal
    have hf0 : ∀ k ∉ Set.range (fun n : ℕ ↦ 2 * n), f k = 0 := by
      intro k hk
      have hmod : k % 2 ≠ 0 := fun h ↦ hk ⟨k / 2, show 2 * (k / 2) = k by omega⟩
      simp [f, hmod]
    refine ((Function.Injective.summable_iff (g := fun n : ℕ ↦ 2 * n)
      (fun m n (h : 2 * m = 2 * n) ↦ by omega) hf0)).mp ?_
    have hy : Summable (fun n : ℕ ↦ ‖y n‖ ^ (2 : ℝ≥0∞).toReal) :=
      (lp.memℓp y).summable (by norm_num)
    refine hy.congr fun n ↦ ?_
    have hmod : (2 * n) % 2 = 0 := by omega
    have hdiv : (2 * n) / 2 = n := by omega
    simp [f, hmod, hdiv]⟩

private noncomputable def oddInsertFun (y : l2Seqℂ) : l2Seqℂ :=
  ⟨fun k ↦ if k % 2 = 1 then y (k / 2) else 0, by
    refine memℓp_gen ?_
    let f : ℕ → ℝ := fun k ↦ ‖if k % 2 = 1 then y (k / 2) else 0‖ ^ (2 : ℝ≥0∞).toReal
    have hf0 : ∀ k ∉ Set.range (fun n : ℕ ↦ 2 * n + 1), f k = 0 := by
      intro k hk
      have hmod : k % 2 ≠ 1 := fun h ↦ hk ⟨k / 2, show 2 * (k / 2) + 1 = k by omega⟩
      simp [f, hmod]
    refine ((Function.Injective.summable_iff (g := fun n : ℕ ↦ 2 * n + 1)
      (fun m n (h : 2 * m + 1 = 2 * n + 1) ↦ by omega) hf0)).mp ?_
    have hy : Summable (fun n : ℕ ↦ ‖y n‖ ^ (2 : ℝ≥0∞).toReal) :=
      (lp.memℓp y).summable (by norm_num)
    refine hy.congr fun n ↦ ?_
    have hmod : (2 * n + 1) % 2 = 1 := by omega
    have hdiv : (2 * n + 1) / 2 = n := by omega
    simp [f, hmod, hdiv]⟩

private lemma evenSplit_isAdjointPair : IsAdjointPair ℂ evenSplitFun evenInsertFun := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  let f : ℕ → ℂ := fun k ↦ ⟪x k, evenInsertFun y k⟫_ℂ
  have hsupp : Function.support f ⊆ Set.range (fun n : ℕ ↦ 2 * n) := by
    intro k hk
    rw [Function.mem_support] at hk
    by_contra hnot
    have hmod : k % 2 ≠ 0 := fun h ↦ hnot ⟨k / 2, show 2 * (k / 2) = k by omega⟩
    have hval : evenInsertFun y k = 0 := by simp [evenInsertFun, hmod]
    exact hk (by simp [f, hval])
  have htsum := Function.Injective.tsum_eq (g := fun n : ℕ ↦ 2 * n)
    (fun m n (h : 2 * m = 2 * n) ↦ by omega) hsupp
  refine Eq.trans (tsum_congr fun n ↦ ?_) htsum
  have hmod : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  have hval : evenInsertFun y (2 * n) = y n := by simp [evenInsertFun, hmod, hdiv]
  exact congrArg (fun z : ℂ ↦ ⟪x (2 * n), z⟫_ℂ) hval.symm

private lemma oddSplit_isAdjointPair : IsAdjointPair ℂ oddSplitFun oddInsertFun := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  let f : ℕ → ℂ := fun k ↦ ⟪x k, oddInsertFun y k⟫_ℂ
  have hsupp : Function.support f ⊆ Set.range (fun n : ℕ ↦ 2 * n + 1) := by
    intro k hk
    rw [Function.mem_support] at hk
    by_contra hnot
    have hmod : k % 2 ≠ 1 := fun h ↦ hnot ⟨k / 2, show 2 * (k / 2) + 1 = k by omega⟩
    have hval : oddInsertFun y k = 0 := by simp [oddInsertFun, hmod]
    exact hk (by simp [f, hval])
  have htsum := Function.Injective.tsum_eq (g := fun n : ℕ ↦ 2 * n + 1)
    (fun m n (h : 2 * m + 1 = 2 * n + 1) ↦ by omega) hsupp
  refine Eq.trans (tsum_congr fun n ↦ ?_) htsum
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  have hval : oddInsertFun y (2 * n + 1) = y n := by simp [oddInsertFun, hmod, hdiv]
  exact congrArg (fun z : ℂ ↦ ⟪x (2 * n + 1), z⟫_ℂ) hval.symm

private noncomputable def evenSplit : AdjointableEnd ℂ l2Seqℂ :=
  AdjointableMap.ofIsAdjointPair evenSplitFun evenInsertFun evenSplit_isAdjointPair

private noncomputable def oddSplit : AdjointableEnd ℂ l2Seqℂ :=
  AdjointableMap.ofIsAdjointPair oddSplitFun oddInsertFun oddSplit_isAdjointPair

private lemma evenSplit_apply (x : l2Seqℂ) (n : ℕ) : evenSplit x n = x (2 * n) := rfl

private lemma oddSplit_apply (x : l2Seqℂ) (n : ℕ) : oddSplit x n = x (2 * n + 1) := rfl

private lemma evenSplit_adjoint_apply (y : l2Seqℂ) (k : ℕ) :
    evenSplit.adjoint y k = if k % 2 = 0 then y (k / 2) else 0 := rfl

private lemma oddSplit_adjoint_apply (y : l2Seqℂ) (k : ℕ) :
    oddSplit.adjoint y k = if k % 2 = 1 then y (k / 2) else 0 := rfl

private lemma evenSplit_reconstruct (u v : l2Seqℂ) :
    evenSplit (evenSplit.adjoint u + oddSplit.adjoint v) = u := by
  ext n
  rw [evenSplit_apply, lp.coeFn_add, Pi.add_apply, evenSplit_adjoint_apply,
    oddSplit_adjoint_apply]
  have hmod : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  simp [hmod, hdiv]

private lemma oddSplit_reconstruct (u v : l2Seqℂ) :
    oddSplit (evenSplit.adjoint u + oddSplit.adjoint v) = v := by
  ext n
  rw [oddSplit_apply, lp.coeFn_add, Pi.add_apply, evenSplit_adjoint_apply,
    oddSplit_adjoint_apply]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [hmod, hdiv]

private lemma inner_evenSplit_add_oddSplit (x : l2Seqℂ) :
    ⟪evenSplit x, evenSplit x⟫_ℂ + ⟪oddSplit x, oddSplit x⟫_ℂ = ⟪x, x⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp_rw [evenSplit_apply, oddSplit_apply]
  have hsum : Summable (fun k : ℕ ↦ ⟪x k, x k⟫_ℂ) := lp.summable_inner x x
  exact tsum_even_add_odd (f := fun k : ℕ ↦ ⟪x k, x k⟫_ℂ)
    (hsum.comp_injective fun m n (h : 2 * m = 2 * n) ↦ by omega)
    (hsum.comp_injective fun m n (h : 2 * m + 1 = 2 * n + 1) ↦ by omega)

/-- Non-vacuity witness for Parseval integral operator frames (Def 2.1), `IsIndependent`
(Def 2.8, ), and Theorem 2.9: on the separable Hilbert space
`lp (fun _ : ℕ ↦ ℂ) 2` over `ℂ` and `(Bool, Measure.count)`, splitting into even and odd
coordinates yields an independent Parseval integral operator frame whose analysis operator
is bijective and admits a two-sided adjointable inverse. -/
theorem independentFrame_l2_bool_witness :
    ∃ (T : Bool → AdjointableEnd ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
      (hT : IsParsevalIntegralOperatorFrame Measure.count T),
      let hB := hT.isIntegralOperatorFrameWithBounds.isIntegralOperatorBesselWithBound
      IsIndependent hB ∧ Function.Bijective (analysisOp hB) ∧
        ∃ S : AdjointableMap ℂ (L2CStarModule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) Measure.count)
          (lp (fun _ : ℕ ↦ ℂ) 2),
          S.comp (analysisOp hB) = AdjointableMap.id ∧
            (analysisOp hB).comp S = AdjointableMap.id := by
  let T : Bool → AdjointableEnd ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    fun b ↦ if b then oddSplit else evenSplit
  have hint_eq : ∀ x : lp (fun _ : ℕ ↦ ℂ) 2,
      ∫ b : Bool, ⟪T b x, T b x⟫_ℂ ∂Measure.count = (1 : ℝ) • ⟪x, x⟫_ℂ := fun x ↦ by
    rw [integral_fintype (μ := Measure.count) Integrable.of_finite, Fintype.sum_bool]
    have hcount : ∀ b : Bool, (Measure.count : Measure Bool).real {b} = 1 := fun b ↦ by
      rw [Measure.real, Measure.count_singleton, ENNReal.toReal_one]
    simp only [hcount, one_smul, T, ↓reduceIte, Bool.false_eq_true]
    exact (add_comm _ _).trans (inner_evenSplit_add_oddSplit x)
  have hT : IsParsevalIntegralOperatorFrame Measure.count T :=
    ⟨one_pos,
      fun _ ↦ StronglyMeasurable.of_discrete.aestronglyMeasurable,
      fun _ ↦ StronglyMeasurable.of_discrete.aestronglyMeasurable,
      fun _ ↦ Integrable.of_finite,
      hint_eq⟩
  let hF : IsIntegralOperatorFrame Measure.count T :=
    ⟨1, 1, hT.isIntegralOperatorFrameWithBounds⟩
  let hB := hT.isIntegralOperatorFrameWithBounds.isIntegralOperatorBesselWithBound
  obtain ⟨c, hc, hbound⟩ := (isIntegralOperatorFrame_iff_boundedBelow hB).mp hF
  have hinj : Function.Injective (analysisOp hB) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hle := hbound x
    rw [hx, norm_zero] at hle
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hc) (norm_nonneg x))
  have hsurj : Function.Surjective (analysisOp hB) := by
    intro z
    let g := L2CStarModule.complexEquiv (lp (fun _ : ℕ ↦ ℂ) 2) Measure.count z
    let x : lp (fun _ : ℕ ↦ ℂ) 2 := (T false).adjoint (g false) + (T true).adjoint (g true)
    refine ⟨x, ?_⟩
    have hTx : ∀ b : Bool, T b x = g b := fun b ↦ by
      cases b
      · exact evenSplit_reconstruct (g false) (g true)
      · exact oddSplit_reconstruct (g false) (g true)
    rw [analysisOp_apply_coeFn]
    have hlp : (memLp_apply_of_bessel Measure.count T hB.2.1 hB.2.2.2.1 x).toLp
        (fun b ↦ T b x) = g := by
      refine Lp.ext ?_
      filter_upwards [(memLp_apply_of_bessel Measure.count T hB.2.1 hB.2.2.2.1 x).coeFn_toLp]
        with b hb
      exact hb.trans (hTx b)
    rw [hlp]
    exact (L2CStarModule.complexEquiv (lp (fun _ : ℕ ↦ ℂ) 2) Measure.count).symm_apply_apply z
  have hbij : Function.Bijective (analysisOp hB) := ⟨hinj, hsurj⟩
  have hind : IsIndependent hB :=
    ((isIntegralOperatorFrame_and_isIndependent_iff_bijective hB).mpr hbij).2
  obtain ⟨S, hSleft, hSright⟩ := exists_adjointable_inverse_of_bijective hB hbij
  exact ⟨T, hT, hind, hbij, S, hSleft, hSright⟩

end SequenceWitness

end Papers.arxiv_2301_07217
