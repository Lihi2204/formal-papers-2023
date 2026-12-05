module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sjors Heefer, Christian Pfeifer, Antonio
   Reggio, Andrea Fuster, "A Cosmological Unicorn Solution to Finsler Gravity", arXiv:2306.00722
   (v1), https://arxiv.org/abs/2306.00722v1, DOI: https://doi.org/10.1103/PhysRevD.108.064051.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.CurveBitension
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Papers.arxiv_2306_00722.UnicornMetrics

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Real
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Light Cone Structure and Boundary Limits of Modified Unicorn Metrics

Spacetime null quadratic forms, light cone classification across spatial signatures, and
directional boundary limits at the light cone for the modified unicorn Finsler spacetime metrics
of Heefer, Pfeifer, Reggio, and Fuster, *A Cosmological Unicorn Solution to Finsler Gravity*
(`arXiv:2306.00722v1`), Sec. 4.2.1--4.2.2.

## Main declarations

- **Spacetime null quadratic form**: `spacetimeSplitEquiv`, `unicornNullForm`,
  `isometryEquiv_unicornNullForm_prod`, `nondegenerate_unicornNullForm`,
  `sigPos_unicornNullForm`, `sigNeg_unicornNullForm`.
- **Null locus and light cone**: `unicornDenom_eq_zero_iff_abs_eq_sq_and_nonpos`,
  `unicornDenom_eq_zero_iff`, `modifiedUnicornMetric_eq_zero_iff`,
  `modifiedUnicornMetric_eq_zero_iff_isNullVec`, `unicornLightCone`,
  `unicornLightCone_eq_setOf_unicornNullForm_eq_zero`.
- **Signature classification of light cones**: `minkowskiFormMostlyPlus`,
  `minkowskiFormMostlyMinus`, `splitSignatureForm`,
  `posDef_iff_nondegenerate_and_sigPos_eq_three_and_sigNeg_eq_zero`,
  `negDef_iff_nondegenerate_and_sigPos_eq_zero_and_sigNeg_eq_three`,
  `unicornLightCone_of_sig_two_one`, `unicornLightCone_of_negDef`,
  `unicornLightCone_weightedSumSquares_neg_one`,
  `modifiedUnicornMetric_eq_zero_iff_eq_zero_of_posDef`,
  `unicornLightCone_eq_singleton_zero_of_posDef`, `unicornLightCone_of_sig_one_two`.
- **Directional limits and discontinuity at the light cone**:
  `tendsto_modifiedUnicornPreMetric_zero_of_denom_neg`,
  `continuousWithinAt_modifiedUnicornMetric_denom_nonpos`,
  `tendsto_modifiedUnicornPreMetric_atTop_of_denom_pos`,
  `mem_closure_unicornDenom_pos_of_eq_zero`,
  `not_continuousAt_modifiedUnicornMetric_of_denom_eq_zero`,
  `coord_zero_ne_zero_of_unicornDenom_eq_zero_of_negDef`,
  `not_continuousAt_modifiedUnicornMetric_of_negDef`.

## Source correspondence

- `Revision4__journal_proofs_corrections_.tex` (`arXiv:2306.00722v1`):
  - Sec. 4.2.1, Proposition 2 & Eq. (21) (lines 349--368): `unicornNullForm`,
    `unicornDenom_eq_zero_iff_abs_eq_sq_and_nonpos`, `unicornDenom_eq_zero_iff`,
    `modifiedUnicornMetric_eq_zero_iff`, `modifiedUnicornMetric_eq_zero_iff_isNullVec`,
    `unicornLightCone`.
  - Sec. 4.2.1, Proposition 3 (lines 372--380): `minkowskiFormMostlyPlus`,
    `minkowskiFormMostlyMinus`, `splitSignatureForm`, `unicornLightCone_of_sig_two_one`,
    `unicornLightCone_of_negDef`, `unicornLightCone_weightedSumSquares_neg_one`,
    `unicornLightCone_eq_singleton_zero_of_posDef`, `unicornLightCone_of_sig_one_two`.
  - Sec. 4.2.2, Eqs. (22)--(23) & discontinuity analysis (lines 404--415):
    `tendsto_modifiedUnicornPreMetric_zero_of_denom_neg`,
    `continuousWithinAt_modifiedUnicornMetric_denom_nonpos`,
    `tendsto_modifiedUnicornPreMetric_atTop_of_denom_pos`,
    `not_continuousAt_modifiedUnicornMetric_of_denom_eq_zero`,
    `not_continuousAt_modifiedUnicornMetric_of_negDef`.

## Formalization Notes

None.
-/

public section

open Filter Set QuadraticForm
open scoped Topology

namespace Papers.arxiv_2306_00722

/-! ### 1. Spacetime Null Quadratic Form -/

section NullForm

/-- Linear equivalence decomposing `v : Fin 4 → ℝ` into its `0`-th coordinate `(fun _ ↦ v 0)` and
spatial components `(fun i : Fin 3 ↦ v i.succ)`. -/
def spacetimeSplitEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℝ) × (Fin 3 → ℝ) where
  toFun v := (fun _ ↦ v 0, fun i ↦ v i.succ)
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  invFun p := Fin.cons (p.1 0) p.2
  left_inv v := by ext k; refine Fin.cases ?_ ?_ k <;> simp
  right_inv p := by
    ext k
    · fin_cases k; simp
    · simp

/-- Evaluation of the first factor of `spacetimeSplitEquiv`. -/
@[simp, grind =]
theorem spacetimeSplitEquiv_fst_apply (v : Fin 4 → ℝ) (i : Fin 1) :
    (spacetimeSplitEquiv v).1 i = v 0 := by rfl

/-- Evaluation of the spatial factor of `spacetimeSplitEquiv`. -/
@[simp, grind =]
theorem spacetimeSplitEquiv_snd_apply (v : Fin 4 → ℝ) (i : Fin 3) :
    (spacetimeSplitEquiv v).2 i = v i.succ := by rfl

/-- Inverse evaluation of `spacetimeSplitEquiv`. -/
@[simp, grind =]
theorem spacetimeSplitEquiv_symm_apply (p : (Fin 1 → ℝ) × (Fin 3 → ℝ)) :
    spacetimeSplitEquiv.symm p = Fin.cons (p.1 0) p.2 := by rfl

/-- Four-dimensional spacetime quadratic form `v ↦ (v 0)² + ϕ (fun i ↦ v i.succ)` governing the
null cone of the modified unicorn metric. -/
noncomputable def unicornNullForm (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    QuadraticForm ℝ (Fin 4 → ℝ) :=
  ((QuadraticMap.weightedSumSquares ℝ ![(1 : ℝ)]).prod ϕ).comp spacetimeSplitEquiv.toLinearMap

/-- Definitional formula for `unicornNullForm`. -/
theorem unicornNullForm_def (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    unicornNullForm ϕ =
      ((QuadraticMap.weightedSumSquares ℝ ![(1 : ℝ)]).prod ϕ).comp
        spacetimeSplitEquiv.toLinearMap := by rfl

/-- Pointwise formula `(unicornNullForm ϕ) v = (v 0)² + ϕ (fun i ↦ v i.succ)`. -/
@[simp, grind =]
theorem unicornNullForm_apply (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (v : Fin 4 → ℝ) :
    unicornNullForm ϕ v = v 0 ^ 2 + ϕ (fun i ↦ v i.succ) := by
  rw [unicornNullForm_def, QuadraticMap.comp_apply, LinearEquiv.coe_coe,
    QuadraticMap.prod_apply, QuadraticMap.weightedSumSquares_apply]
  have hsnd : (spacetimeSplitEquiv v).2 = fun i ↦ v i.succ := by ext i; simp
  rw [hsnd]
  simp [sq]

/-- Evaluation of `unicornNullForm ϕ` on `y.ofLp` for `y : EuclideanSpace ℝ (Fin 4)`. -/
theorem unicornNullForm_ofLp (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) :
    unicornNullForm ϕ y.ofLp = y 0 ^ 2 + ϕ (spatialVec y) := by
  rw [unicornNullForm_apply, spatialVec_def]

/-- Isometric equivalence between `unicornNullForm ϕ` and the orthogonal direct sum
`(weightedSumSquares ℝ ![1]).prod ϕ`. -/
noncomputable def isometryEquiv_unicornNullForm_prod (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    (unicornNullForm ϕ).IsometryEquiv
      ((QuadraticMap.weightedSumSquares ℝ ![(1 : ℝ)]).prod ϕ) :=
  (((QuadraticMap.weightedSumSquares ℝ ![(1 : ℝ)]).prod ϕ).isometryEquivOfCompLinearEquiv
    spacetimeSplitEquiv).symm

/-- Pointwise evaluation of `isometryEquiv_unicornNullForm_prod`. -/
@[simp, grind =]
theorem isometryEquiv_unicornNullForm_prod_apply (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (v : Fin 4 → ℝ) :
    isometryEquiv_unicornNullForm_prod ϕ v = spacetimeSplitEquiv v := by rfl

private lemma nondegenerate_weightedSumSquares_singleton_one :
    (QuadraticMap.weightedSumSquares ℝ ![(1 : ℝ)]).Nondegenerate := by
  refine QuadraticMap.nondegenerate_weightedSumSquares fun i ↦ ?_
  fin_cases i
  exact (one_ne_zero : (1 : ℝ) ≠ 0).isUnit.isRegular

private lemma sigPos_weightedSumSquares_singleton_one :
    sigPos (QuadraticMap.weightedSumSquares ℝ ![(1 : ℝ)]) = 1 := by
  have hset : {i : Fin 1 | 0 < (![(1 : ℝ)] : Fin 1 → ℝ) i} =
      (({0} : Finset (Fin 1)) : Set (Fin 1)) := by ext i; fin_cases i; norm_num
  rw [QuadraticForm.sigPos_weightedSumSquares, hset, Set.ncard_coe_finset]
  decide

private lemma sigNeg_weightedSumSquares_singleton_one :
    sigNeg (QuadraticMap.weightedSumSquares ℝ ![(1 : ℝ)]) = 0 := by
  have hset : {i : Fin 1 | (![(1 : ℝ)] : Fin 1 → ℝ) i < 0} =
      ((∅ : Finset (Fin 1)) : Set (Fin 1)) := by ext i; fin_cases i; norm_num
  rw [QuadraticForm.sigNeg_weightedSumSquares, hset, Set.ncard_coe_finset]
  decide

/-- `unicornNullForm ϕ` is nondegenerate if and only if `ϕ` is nondegenerate. -/
theorem nondegenerate_unicornNullForm (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    (unicornNullForm ϕ).Nondegenerate ↔ ϕ.Nondegenerate := by
  rw [(isometryEquiv_unicornNullForm_prod ϕ).nondegenerate_iff,
    QuadraticMap.nondegenerate_iff_radical_eq_bot,
    QuadraticMap.nondegenerate_iff_radical_eq_bot,
    QuadraticMap.radical_prod,
    nondegenerate_weightedSumSquares_singleton_one.radical_eq_bot]
  constructor
  · intro h
    ext v
    refine ⟨fun hv ↦ ?_, ?_⟩
    · have hmem : ((0 : Fin 1 → ℝ), v) ∈ (⊥ : Submodule ℝ (Fin 1 → ℝ)).prod ϕ.radical :=
        ⟨Submodule.zero_mem ⊥, hv⟩
      rw [h] at hmem
      exact (Prod.mk.inj hmem).2
    · rintro rfl
      exact Submodule.zero_mem _
  · intro h
    rw [h]
    ext ⟨a, b⟩
    simp [Prod.ext_iff]

/-- Positive signature index of `unicornNullForm ϕ`:
`sigPos (unicornNullForm ϕ) = sigPos ϕ + 1`. -/
theorem sigPos_unicornNullForm (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    sigPos (unicornNullForm ϕ) = sigPos ϕ + 1 := by
  have heq : (unicornNullForm ϕ).Equivalent
      ((QuadraticMap.weightedSumSquares ℝ ![(1 : ℝ)]).prod ϕ) :=
    ⟨isometryEquiv_unicornNullForm_prod ϕ⟩
  rw [heq.sigPos_eq, QuadraticForm.sigPos_prod, sigPos_weightedSumSquares_singleton_one,
    Nat.add_comm]

/-- Negative signature index of `unicornNullForm ϕ`: `sigNeg (unicornNullForm ϕ) = sigNeg ϕ`. -/
theorem sigNeg_unicornNullForm (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    sigNeg (unicornNullForm ϕ) = sigNeg ϕ := by
  have heq : (unicornNullForm ϕ).Equivalent
      ((QuadraticMap.weightedSumSquares ℝ ![(1 : ℝ)]).prod ϕ) :=
    ⟨isometryEquiv_unicornNullForm_prod ϕ⟩
  rw [heq.sigNeg_eq, QuadraticForm.sigNeg_prod, sigNeg_weightedSumSquares_singleton_one,
    Nat.zero_add]

end NullForm

/-! ### 2. Null Locus and Light Cone Equivalence -/

section LightConeCharacterization

/-- Intermediate algebraic characterization of `unicornDenom ϕ y = 0` via
`|ϕ(ŷ)| = (y^0)² ∧ ϕ(ŷ) ≤ 0`. -/
theorem unicornDenom_eq_zero_iff_abs_eq_sq_and_nonpos (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) :
    unicornDenom ϕ y = 0 ↔ |ϕ (spatialVec y)| = y 0 ^ 2 ∧ ϕ (spatialVec y) ≤ 0 := by
  rw [unicornDenom_def]
  constructor
  · intro h
    have heq : Real.sign (ϕ (spatialVec y)) * Real.sqrt |ϕ (spatialVec y)| = -|y 0| := by
      linarith
    have hu_le : ϕ (spatialVec y) ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hsgn : Real.sign (ϕ (spatialVec y)) = 1 := Real.sign_of_pos hpos
      have hsqrt : 0 < Real.sqrt |ϕ (spatialVec y)| := Real.sqrt_pos.mpr (abs_pos.mpr hpos.ne')
      have hlhs : 0 < Real.sign (ϕ (spatialVec y)) * Real.sqrt |ϕ (spatialVec y)| := by
        rw [hsgn, one_mul]; exact hsqrt
      linarith [abs_nonneg (y 0)]
    rcases eq_or_lt_of_le hu_le with hu0 | hneg
    · rw [hu0] at heq ⊢
      simp only [Real.sign_zero, abs_zero, Real.sqrt_zero, mul_zero] at heq
      have hy0 : y 0 = 0 := abs_eq_zero.mp (by linarith)
      simp [hy0]
    · rw [Real.sign_of_neg hneg, neg_one_mul] at heq
      have hsqrt_eq : Real.sqrt |ϕ (spatialVec y)| = |y 0| := by linarith
      have hsq : |ϕ (spatialVec y)| = y 0 ^ 2 := by
        calc |ϕ (spatialVec y)| = (Real.sqrt |ϕ (spatialVec y)|) ^ 2 :=
              (Real.sq_sqrt (abs_nonneg _)).symm
          _ = |y 0| ^ 2 := by rw [hsqrt_eq]
          _ = y 0 ^ 2 := sq_abs (y 0)
      exact ⟨hsq, hu_le⟩
  · rintro ⟨habsu, hu_le⟩
    rcases eq_or_lt_of_le hu_le with hu0 | hneg
    · rw [hu0, abs_zero] at habsu
      have hy0 : y 0 = 0 := sq_eq_zero_iff.mp habsu.symm
      simp [hu0, hy0]
    · rw [Real.sign_of_neg hneg, habsu, Real.sqrt_sq_eq_abs]
      ring

/-- Characterization of `unicornDenom ϕ y = 0` by `(y^0)² + ϕ(ŷ) = 0`. -/
theorem unicornDenom_eq_zero_iff (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) :
    unicornDenom ϕ y = 0 ↔ y 0 ^ 2 + ϕ (spatialVec y) = 0 := by
  rw [unicornDenom_eq_zero_iff_abs_eq_sq_and_nonpos]
  constructor
  · rintro ⟨habsu, hu_le⟩
    rw [abs_of_nonpos hu_le] at habsu
    linarith
  · intro h
    have hu_eq : ϕ (spatialVec y) = -(y 0 ^ 2) := by linarith
    refine ⟨?_, by linarith [sq_nonneg (y 0)]⟩
    rw [hu_eq, abs_neg, abs_of_nonneg (sq_nonneg (y 0))]

/-- When `f (x 0) ≠ 0`, `modifiedUnicornMetric f ϕ x y` vanishes if and only if
`unicornDenom ϕ y = 0`. -/
theorem modifiedUnicornMetric_eq_zero_iff_unicornDenom_eq_zero {f : ℝ → ℝ}
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) {x : EuclideanSpace ℝ (Fin 4)}
    (y : EuclideanSpace ℝ (Fin 4)) (hf : f (x 0) ≠ 0) :
    modifiedUnicornMetric f ϕ x y = 0 ↔ unicornDenom ϕ y = 0 := by
  rw [modifiedUnicornMetric_def]
  split_ifs with h
  · simp [h]
  · simp [modifiedUnicornPreMetric_def, hf, h, Real.exp_ne_zero]

/-- For `f (x 0) ≠ 0`, `modifiedUnicornMetric f ϕ x y = 0` holds if and only if
`(y^0)² + ϕ(ŷ) = 0`. -/
theorem modifiedUnicornMetric_eq_zero_iff {f : ℝ → ℝ}
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) {x : EuclideanSpace ℝ (Fin 4)}
    (y : EuclideanSpace ℝ (Fin 4)) (hf : f (x 0) ≠ 0) :
    modifiedUnicornMetric f ϕ x y = 0 ↔ y 0 ^ 2 + ϕ (spatialVec y) = 0 :=
  (modifiedUnicornMetric_eq_zero_iff_unicornDenom_eq_zero ϕ y hf).trans
    (unicornDenom_eq_zero_iff ϕ y)

/-- A vector `v : Fin 4 → ℝ` is null for `(unicornNullForm ϕ).polarBilin` if and only if
`unicornNullForm ϕ v = 0`. -/
theorem isNullVec_polarBilin_unicornNullForm_iff (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (v : Fin 4 → ℝ) :
    TauCeti.Manifold.IsNullVec (unicornNullForm ϕ).polarBilin v ↔ unicornNullForm ϕ v = 0 := by
  rw [TauCeti.Manifold.isNullVec_iff, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polar_self, two_nsmul]
  constructor <;> (intro h; linarith)

/-- Bridge between the Finsler zero locus `modifiedUnicornMetric f ϕ x y = 0` and the canonical
pseudo-Riemannian null-vector predicate `TauCeti.Manifold.IsNullVec` of `unicornNullForm ϕ`. -/
theorem modifiedUnicornMetric_eq_zero_iff_isNullVec {f : ℝ → ℝ}
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) {x : EuclideanSpace ℝ (Fin 4)}
    (y : EuclideanSpace ℝ (Fin 4)) (hf : f (x 0) ≠ 0) :
    modifiedUnicornMetric f ϕ x y = 0 ↔
      TauCeti.Manifold.IsNullVec (unicornNullForm ϕ).polarBilin y.ofLp := by
  rw [modifiedUnicornMetric_eq_zero_iff ϕ y hf, isNullVec_polarBilin_unicornNullForm_iff,
    unicornNullForm_ofLp]

/-- The light cone `{y | modifiedUnicornMetric f ϕ x y = 0}` of the modified unicorn metric at
spacetime point `x`. -/
def unicornLightCone (f : ℝ → ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x : EuclideanSpace ℝ (Fin 4)) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {y | modifiedUnicornMetric f ϕ x y = 0}

/-- Definitional formula for `unicornLightCone`. -/
theorem unicornLightCone_def (f : ℝ → ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x : EuclideanSpace ℝ (Fin 4)) :
    unicornLightCone f ϕ x = {y | modifiedUnicornMetric f ϕ x y = 0} := by rfl

/-- Membership characterization of `unicornLightCone`. -/
@[simp, grind =]
theorem mem_unicornLightCone_iff {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} :
    y ∈ unicornLightCone f ϕ x ↔ modifiedUnicornMetric f ϕ x y = 0 := by rfl

/-- For `f (x 0) ≠ 0`, `unicornLightCone f ϕ x` equals the zero locus of `unicornNullForm ϕ`. -/
theorem unicornLightCone_eq_setOf_unicornNullForm_eq_zero {f : ℝ → ℝ}
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) {x : EuclideanSpace ℝ (Fin 4)} (hf : f (x 0) ≠ 0) :
    unicornLightCone f ϕ x = {y | unicornNullForm ϕ y.ofLp = 0} := by
  ext y
  change modifiedUnicornMetric f ϕ x y = 0 ↔ unicornNullForm ϕ y.ofLp = 0
  rw [modifiedUnicornMetric_eq_zero_iff ϕ y hf, unicornNullForm_ofLp]

/-- For `f (x 0) ≠ 0`, `unicornLightCone f ϕ x` equals `{y | (y^0)² + ϕ(ŷ) = 0}`. -/
theorem unicornLightCone_eq_setOf_sq_add_eq_zero {f : ℝ → ℝ}
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) {x : EuclideanSpace ℝ (Fin 4)} (hf : f (x 0) ≠ 0) :
    unicornLightCone f ϕ x = {y | y 0 ^ 2 + ϕ (spatialVec y) = 0} := by
  ext y
  exact modifiedUnicornMetric_eq_zero_iff ϕ y hf

end LightConeCharacterization

/-! ### 3. Signature Classification of Modified Unicorn Light Cones -/

section SignatureClassification

/-- Standard mostly-plus Minkowski quadratic form `v ↦ v₀² + v₁² + v₂² - v₃²` of signature
`(+,+,+,-)` on `Fin 4 → ℝ`. -/
noncomputable def minkowskiFormMostlyPlus : QuadraticForm ℝ (Fin 4 → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ ![(1 : ℝ), 1, 1, -1]

/-- Definitional formula for `minkowskiFormMostlyPlus`. -/
theorem minkowskiFormMostlyPlus_def :
    minkowskiFormMostlyPlus = QuadraticMap.weightedSumSquares ℝ ![(1 : ℝ), 1, 1, -1] := by rfl

/-- Coordinate evaluation of `minkowskiFormMostlyPlus`. -/
@[simp, grind =]
theorem minkowskiFormMostlyPlus_apply (v : Fin 4 → ℝ) :
    minkowskiFormMostlyPlus v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - v 3 ^ 2 := by
  simp [minkowskiFormMostlyPlus_def, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four]
  ring

/-- `minkowskiFormMostlyPlus` is nondegenerate. -/
theorem nondegenerate_minkowskiFormMostlyPlus : minkowskiFormMostlyPlus.Nondegenerate := by
  rw [minkowskiFormMostlyPlus_def]
  refine QuadraticMap.nondegenerate_weightedSumSquares fun i ↦ ?_
  fin_cases i <;> exact (by norm_num : _ ≠ (0 : ℝ)).isUnit.isRegular

/-- `sigPos minkowskiFormMostlyPlus = 3`. -/
theorem sigPos_minkowskiFormMostlyPlus : sigPos minkowskiFormMostlyPlus = 3 := by
  have hset : {i : Fin 4 | 0 < (![(1 : ℝ), 1, 1, -1] : Fin 4 → ℝ) i} =
      (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by ext i; fin_cases i <;> norm_num
  rw [minkowskiFormMostlyPlus_def, QuadraticForm.sigPos_weightedSumSquares, hset,
    Set.ncard_coe_finset]
  decide

/-- `sigNeg minkowskiFormMostlyPlus = 1`. -/
theorem sigNeg_minkowskiFormMostlyPlus : sigNeg minkowskiFormMostlyPlus = 1 := by
  have hset : {i : Fin 4 | (![(1 : ℝ), 1, 1, -1] : Fin 4 → ℝ) i < 0} =
      (({3} : Finset (Fin 4)) : Set (Fin 4)) := by ext i; fin_cases i <;> norm_num
  rw [minkowskiFormMostlyPlus_def, QuadraticForm.sigNeg_weightedSumSquares, hset,
    Set.ncard_coe_finset]
  decide

/-- Standard mostly-minus Minkowski quadratic form `v ↦ v₀² - v₁² - v₂² - v₃²` of signature
`(+,-,-,-)` on `Fin 4 → ℝ`. -/
noncomputable def minkowskiFormMostlyMinus : QuadraticForm ℝ (Fin 4 → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ ![(1 : ℝ), -1, -1, -1]

/-- Definitional formula for `minkowskiFormMostlyMinus`. -/
theorem minkowskiFormMostlyMinus_def :
    minkowskiFormMostlyMinus = QuadraticMap.weightedSumSquares ℝ ![(1 : ℝ), -1, -1, -1] := by rfl

/-- Coordinate evaluation of `minkowskiFormMostlyMinus`. -/
@[simp, grind =]
theorem minkowskiFormMostlyMinus_apply (v : Fin 4 → ℝ) :
    minkowskiFormMostlyMinus v = v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2 := by
  simp [minkowskiFormMostlyMinus_def, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four]
  ring

/-- `minkowskiFormMostlyMinus` is nondegenerate. -/
theorem nondegenerate_minkowskiFormMostlyMinus : minkowskiFormMostlyMinus.Nondegenerate := by
  rw [minkowskiFormMostlyMinus_def]
  refine QuadraticMap.nondegenerate_weightedSumSquares fun i ↦ ?_
  fin_cases i <;> exact (by norm_num : _ ≠ (0 : ℝ)).isUnit.isRegular

/-- `sigPos minkowskiFormMostlyMinus = 1`. -/
theorem sigPos_minkowskiFormMostlyMinus : sigPos minkowskiFormMostlyMinus = 1 := by
  have hset : {i : Fin 4 | 0 < (![(1 : ℝ), -1, -1, -1] : Fin 4 → ℝ) i} =
      (({0} : Finset (Fin 4)) : Set (Fin 4)) := by ext i; fin_cases i <;> norm_num
  rw [minkowskiFormMostlyMinus_def, QuadraticForm.sigPos_weightedSumSquares, hset,
    Set.ncard_coe_finset]
  decide

/-- `sigNeg minkowskiFormMostlyMinus = 3`. -/
theorem sigNeg_minkowskiFormMostlyMinus : sigNeg minkowskiFormMostlyMinus = 3 := by
  have hset : {i : Fin 4 | (![(1 : ℝ), -1, -1, -1] : Fin 4 → ℝ) i < 0} =
      (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by ext i; fin_cases i <;> norm_num
  rw [minkowskiFormMostlyMinus_def, QuadraticForm.sigNeg_weightedSumSquares, hset,
    Set.ncard_coe_finset]
  decide

/-- Standard split-signature quadratic form `v ↦ v₀² - v₁² - v₂² + v₃²` of signature `(+,-,-,+)`
on `Fin 4 → ℝ`. -/
noncomputable def splitSignatureForm : QuadraticForm ℝ (Fin 4 → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ ![(1 : ℝ), -1, -1, 1]

/-- Definitional formula for `splitSignatureForm`. -/
theorem splitSignatureForm_def :
    splitSignatureForm = QuadraticMap.weightedSumSquares ℝ ![(1 : ℝ), -1, -1, 1] := by rfl

/-- Coordinate evaluation of `splitSignatureForm`. -/
@[simp, grind =]
theorem splitSignatureForm_apply (v : Fin 4 → ℝ) :
    splitSignatureForm v = v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 + v 3 ^ 2 := by
  simp [splitSignatureForm_def, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four]
  ring

/-- `splitSignatureForm` is nondegenerate. -/
theorem nondegenerate_splitSignatureForm : splitSignatureForm.Nondegenerate := by
  rw [splitSignatureForm_def]
  refine QuadraticMap.nondegenerate_weightedSumSquares fun i ↦ ?_
  fin_cases i <;> exact (by norm_num : _ ≠ (0 : ℝ)).isUnit.isRegular

/-- `sigPos splitSignatureForm = 2`. -/
theorem sigPos_splitSignatureForm : sigPos splitSignatureForm = 2 := by
  have hset : {i : Fin 4 | 0 < (![(1 : ℝ), -1, -1, 1] : Fin 4 → ℝ) i} =
      (({0, 3} : Finset (Fin 4)) : Set (Fin 4)) := by ext i; fin_cases i <;> norm_num
  rw [splitSignatureForm_def, QuadraticForm.sigPos_weightedSumSquares, hset,
    Set.ncard_coe_finset]
  decide

/-- `sigNeg splitSignatureForm = 2`. -/
theorem sigNeg_splitSignatureForm : sigNeg splitSignatureForm = 2 := by
  have hset : {i : Fin 4 | (![(1 : ℝ), -1, -1, 1] : Fin 4 → ℝ) i < 0} =
      (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by ext i; fin_cases i <;> norm_num
  rw [splitSignatureForm_def, QuadraticForm.sigNeg_weightedSumSquares, hset,
    Set.ncard_coe_finset]
  decide

private lemma exists_cle_image_unicornLightCone_of_equivalent
    {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x : EuclideanSpace ℝ (Fin 4)}
    {Q : QuadraticForm ℝ (Fin 4 → ℝ)} (hf : f (x 0) ≠ 0)
    (heq : (unicornNullForm ϕ).Equivalent Q) :
    ∃ L : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4),
      L '' unicornLightCone f ϕ x = {y | Q y.ofLp = 0} := by
  obtain ⟨e⟩ := heq
  let eCLE : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ) := e.toLinearEquiv.toContinuousLinearEquiv
  let L : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).trans (eCLE.trans (EuclideanSpace.equiv (Fin 4) ℝ).symm)
  refine ⟨L, ?_⟩
  ext z
  rw [unicornLightCone_eq_setOf_unicornNullForm_eq_zero ϕ hf]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : unicornNullForm ϕ y.ofLp = 0 := hy
    have hL : (L y).ofLp = e y.ofLp := by rfl
    change Q (L y).ofLp = 0
    rw [hL, e.map_app, hy']
  · intro hz
    have hz' : Q z.ofLp = 0 := hz
    refine ⟨L.symm z, ?_, L.apply_symm_apply z⟩
    have hLsymm : (L.symm z).ofLp = e.symm z.ofLp := by rfl
    change unicornNullForm ϕ (L.symm z).ofLp = 0
    rw [hLsymm, ← e.map_app, e.apply_symm_apply, hz']

private lemma eq_zero_of_coord_zero_and_spatialVec_eq_zero
    {y : EuclideanSpace ℝ (Fin 4)} (hy0 : y 0 = 0) (hsp : spatialVec y = 0) : y = 0 := by
  have hsp_i : ∀ i : Fin 3, y i.succ = 0 := fun i ↦ by
    simpa [spatialVec_apply] using congr_fun hsp i
  ext μ
  refine Fin.cases ?_ ?_ μ
  · simp [hy0]
  · intro i; simp [hsp_i i]

/-- On `Fin 3 → ℝ`, positive definiteness `(+,+,+)` of `ϕ` is equivalent to nondegeneracy with
`sigPos ϕ = 3` and `sigNeg ϕ = 0`. -/
theorem posDef_iff_nondegenerate_and_sigPos_eq_three_and_sigNeg_eq_zero
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    ϕ.PosDef ↔ ϕ.Nondegenerate ∧ sigPos ϕ = 3 ∧ sigNeg ϕ = 0 := by
  rw [QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot,
    QuadraticMap.nondegenerate_iff_radical_eq_bot]
  constructor
  · rintro ⟨hneg, hrad⟩
    have hnd : ϕ.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr hrad
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate ϕ hnd
    rw [Module.finrank_fin_fun] at hsum
    exact ⟨hrad, by omega, hneg⟩
  · rintro ⟨hrad, _, hneg⟩
    exact ⟨hneg, hrad⟩

/-- On `Fin 3 → ℝ`, negative definiteness `(-,-,-)` of `ϕ` (i.e. `(-ϕ).PosDef`) is equivalent to
nondegeneracy with `sigPos ϕ = 0` and `sigNeg ϕ = 3`. -/
theorem negDef_iff_nondegenerate_and_sigPos_eq_zero_and_sigNeg_eq_three
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    (-ϕ).PosDef ↔ ϕ.Nondegenerate ∧ sigPos ϕ = 0 ∧ sigNeg ϕ = 3 := by
  rw [posDef_iff_nondegenerate_and_sigPos_eq_three_and_sigNeg_eq_zero (-ϕ),
    QuadraticMap.nondegenerate_neg, sigPos_neg, sigNeg_neg]
  tauto

/-- Spatial signature `(+,+,-)` (`sigPos ϕ = 2` and `sigNeg ϕ = 1`) yields spacetime signature
`(+,+,+,-)`, isometric equivalence of `unicornNullForm ϕ` to `minkowskiFormMostlyPlus`, and linear
equivalence of `unicornLightCone f ϕ x` to `{y | y₀² + y₁² + y₂² - y₃² = 0}`. -/
theorem unicornLightCone_of_sig_two_one {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x : EuclideanSpace ℝ (Fin 4)} (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hsig : sigPos ϕ = 2 ∧ sigNeg ϕ = 1) :
    (sigPos (unicornNullForm ϕ) = 3 ∧ sigNeg (unicornNullForm ϕ) = 1) ∧
      (unicornNullForm ϕ).Equivalent minkowskiFormMostlyPlus ∧
      ∃ L : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4),
        L '' unicornLightCone f ϕ x =
          {y | y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 - y 3 ^ 2 = 0} := by
  have hpos : sigPos (unicornNullForm ϕ) = 3 := by rw [sigPos_unicornNullForm, hsig.1]
  have hneg : sigNeg (unicornNullForm ϕ) = 1 := by rw [sigNeg_unicornNullForm, hsig.2]
  have heq : (unicornNullForm ϕ).Equivalent minkowskiFormMostlyPlus := by
    rw [QuadraticForm.equivalent_iff_sigPos_eq_and_sigNeg_eq
      ((nondegenerate_unicornNullForm ϕ).mpr hϕ) nondegenerate_minkowskiFormMostlyPlus]
    exact ⟨hpos.trans sigPos_minkowskiFormMostlyPlus.symm,
      hneg.trans sigNeg_minkowskiFormMostlyPlus.symm⟩
  obtain ⟨L, hL⟩ := exists_cle_image_unicornLightCone_of_equivalent hf heq
  refine ⟨⟨hpos, hneg⟩, heq, L, ?_⟩
  rw [hL]; ext y; simp

/-- Negative-definite spatial form `(-,-,-)` (`(-ϕ).PosDef`) yields spacetime signature
`(+,-,-,-)`, isometric equivalence of `unicornNullForm ϕ` to `minkowskiFormMostlyMinus`, and
linear equivalence of `unicornLightCone f ϕ x` to `{y | y₀² - y₁² - y₂² - y₃² = 0}`. -/
theorem unicornLightCone_of_negDef {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x : EuclideanSpace ℝ (Fin 4)} (hf : f (x 0) ≠ 0) (hneg : (-ϕ).PosDef) :
    (sigPos (unicornNullForm ϕ) = 1 ∧ sigNeg (unicornNullForm ϕ) = 3) ∧
      (unicornNullForm ϕ).Equivalent minkowskiFormMostlyMinus ∧
      ∃ L : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4),
        L '' unicornLightCone f ϕ x =
          {y | y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2 = 0} := by
  obtain ⟨hϕ, hspos, hsneg⟩ :=
    (negDef_iff_nondegenerate_and_sigPos_eq_zero_and_sigNeg_eq_three ϕ).mp hneg
  have hpos4 : sigPos (unicornNullForm ϕ) = 1 := by rw [sigPos_unicornNullForm, hspos]
  have hneg4 : sigNeg (unicornNullForm ϕ) = 3 := by rw [sigNeg_unicornNullForm, hsneg]
  have heq : (unicornNullForm ϕ).Equivalent minkowskiFormMostlyMinus := by
    rw [QuadraticForm.equivalent_iff_sigPos_eq_and_sigNeg_eq
      ((nondegenerate_unicornNullForm ϕ).mpr hϕ) nondegenerate_minkowskiFormMostlyMinus]
    exact ⟨hpos4.trans sigPos_minkowskiFormMostlyMinus.symm,
      hneg4.trans sigNeg_minkowskiFormMostlyMinus.symm⟩
  obtain ⟨L, hL⟩ := exists_cle_image_unicornLightCone_of_equivalent hf heq
  refine ⟨⟨hpos4, hneg4⟩, heq, L, ?_⟩
  rw [hL]; ext y; simp

/-- For the standard negative-definite spatial form
`ϕ = weightedSumSquares ℝ ![(-1 : ℝ), -1, -1]`, `unicornLightCone f ϕ x` equals
`{y | y₀² - y₁² - y₂² - y₃² = 0}` on the nose. -/
theorem unicornLightCone_weightedSumSquares_neg_one {f : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hf : f (x 0) ≠ 0) :
    unicornLightCone f (QuadraticMap.weightedSumSquares ℝ ![(-1 : ℝ), -1, -1]) x =
      {y | y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2 = 0} := by
  have hval (y : EuclideanSpace ℝ (Fin 4)) :
      y 0 ^ 2 + QuadraticMap.weightedSumSquares ℝ ![(-1 : ℝ), -1, -1] (spatialVec y) =
        y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2 := by
    have h3 : (2 : Fin 3).succ = (3 : Fin 4) := by rfl
    simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three, h3]
    ring
  rw [unicornLightCone_eq_setOf_sq_add_eq_zero _ hf]
  ext y
  change y 0 ^ 2 + QuadraticMap.weightedSumSquares ℝ ![(-1 : ℝ), -1, -1] (spatialVec y) = 0 ↔
    y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2 = 0
  rw [hval y]

/-- When `ϕ` is positive definite `(+,+,+)` and `f (x 0) ≠ 0`, `modifiedUnicornMetric f ϕ x y`
vanishes if and only if `y = 0`. -/
theorem modifiedUnicornMetric_eq_zero_iff_eq_zero_of_posDef {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x : EuclideanSpace ℝ (Fin 4)}
    (y : EuclideanSpace ℝ (Fin 4)) (hf : f (x 0) ≠ 0) (hpos : ϕ.PosDef) :
    modifiedUnicornMetric f ϕ x y = 0 ↔ y = 0 := by
  rw [modifiedUnicornMetric_eq_zero_iff ϕ y hf]
  constructor
  · intro hsum
    have hϕ_nonneg : 0 ≤ ϕ (spatialVec y) := hpos.nonneg (spatialVec y)
    have hy0_sq : y 0 ^ 2 = 0 := by linarith [sq_nonneg (y 0)]
    have hy0 : y 0 = 0 := sq_eq_zero_iff.mp hy0_sq
    have hϕ_zero : ϕ (spatialVec y) = 0 := by linarith
    have hsp : spatialVec y = 0 := by
      by_contra hne
      exact (hpos (spatialVec y) hne).ne' hϕ_zero
    exact eq_zero_of_coord_zero_and_spatialVec_eq_zero hy0 hsp
  · rintro rfl
    simp

/-- When `ϕ` is positive definite `(+,+,+)` and `f (x 0) ≠ 0`, the light cone collapses to
`{0}`. -/
theorem unicornLightCone_eq_singleton_zero_of_posDef {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x : EuclideanSpace ℝ (Fin 4)}
    (hf : f (x 0) ≠ 0) (hpos : ϕ.PosDef) :
    unicornLightCone f ϕ x = {0} := by
  ext y
  exact modifiedUnicornMetric_eq_zero_iff_eq_zero_of_posDef y hf hpos

/-- Spatial signature `(-,-,+)` (`sigPos ϕ = 1` and `sigNeg ϕ = 2`) yields split spacetime
signature `(+,-,-,+)`, isometric equivalence of `unicornNullForm ϕ` to `splitSignatureForm`, and
linear equivalence of `unicornLightCone f ϕ x` to `{y | y₀² - y₁² - y₂² + y₃² = 0}`. -/
theorem unicornLightCone_of_sig_one_two {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x : EuclideanSpace ℝ (Fin 4)} (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hsig : sigPos ϕ = 1 ∧ sigNeg ϕ = 2) :
    (sigPos (unicornNullForm ϕ) = 2 ∧ sigNeg (unicornNullForm ϕ) = 2) ∧
      (unicornNullForm ϕ).Equivalent splitSignatureForm ∧
      ∃ L : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4),
        L '' unicornLightCone f ϕ x =
          {y | y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2 + y 3 ^ 2 = 0} := by
  have hpos : sigPos (unicornNullForm ϕ) = 2 := by rw [sigPos_unicornNullForm, hsig.1]
  have hneg : sigNeg (unicornNullForm ϕ) = 2 := by rw [sigNeg_unicornNullForm, hsig.2]
  have heq : (unicornNullForm ϕ).Equivalent splitSignatureForm := by
    rw [QuadraticForm.equivalent_iff_sigPos_eq_and_sigNeg_eq
      ((nondegenerate_unicornNullForm ϕ).mpr hϕ) nondegenerate_splitSignatureForm]
    exact ⟨hpos.trans sigPos_splitSignatureForm.symm,
      hneg.trans sigNeg_splitSignatureForm.symm⟩
  obtain ⟨L, hL⟩ := exists_cle_image_unicornLightCone_of_equivalent hf heq
  refine ⟨⟨hpos, hneg⟩, heq, L, ?_⟩
  rw [hL]; ext y; simp

end SignatureClassification

/-! ### 4. Boundary Limits and Discontinuity at the Light Cone -/

section BoundaryLimits

private lemma norm_modifiedUnicornMetric_le_of_denom_nonpos (f : ℝ → ℝ)
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (x : EuclideanSpace ℝ (Fin 4))
    {y : EuclideanSpace ℝ (Fin 4)} (hD : unicornDenom ϕ y ≤ 0) :
    |modifiedUnicornMetric f ϕ x y| ≤ |f (x 0)| * |unicornDenom ϕ y| := by
  rcases eq_or_lt_of_le hD with h0 | hneg
  · simp [h0]
  · rw [modifiedUnicornMetric_of_denom_ne_zero _ _ _ _ hneg.ne, modifiedUnicornPreMetric_def,
      abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hquot : |y 0| / unicornDenom ϕ y ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (abs_nonneg (y 0)) hneg.le
    have hexp : Real.exp (|y 0| / unicornDenom ϕ y) ≤ 1 := Real.exp_le_one_iff.mpr hquot
    calc |f (x 0)| * |unicornDenom ϕ y| * Real.exp (|y 0| / unicornDenom ϕ y)
        ≤ |f (x 0)| * |unicornDenom ϕ y| * 1 :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = |f (x 0)| * |unicornDenom ϕ y| := mul_one _

/-- Approaching any null vector `y₀` (`unicornDenom ϕ y₀ = 0`) from the region
`{y | unicornDenom ϕ y < 0}`, the regular branch `modifiedUnicornPreMetric f ϕ x` tends to `0`. -/
theorem tendsto_modifiedUnicornPreMetric_zero_of_denom_neg (f : ℝ → ℝ)
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (x : EuclideanSpace ℝ (Fin 4))
    {y₀ : EuclideanSpace ℝ (Fin 4)} (hy₀ : unicornDenom ϕ y₀ = 0) :
    Tendsto (modifiedUnicornPreMetric f ϕ x)
      (𝓝[{y | unicornDenom ϕ y < 0}] y₀) (𝓝 0) := by
  have hbound : Tendsto (fun y ↦ |f (x 0)| * |unicornDenom ϕ y|)
      (𝓝[{y | unicornDenom ϕ y < 0}] y₀) (𝓝 0) := by
    have hc : Continuous (fun y ↦ |f (x 0)| * |unicornDenom ϕ y|) :=
      continuous_const.mul (continuous_abs.comp (continuous_unicornDenom ϕ))
    have hval : |f (x 0)| * |unicornDenom ϕ y₀| = 0 := by simp [hy₀]
    exact hval ▸ tendsto_nhdsWithin_of_tendsto_nhds hc.continuousAt
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [self_mem_nhdsWithin] with y (hy : unicornDenom ϕ y < 0)
  rw [Real.norm_eq_abs, ← modifiedUnicornMetric_of_denom_ne_zero f ϕ x y hy.ne]
  exact norm_modifiedUnicornMetric_le_of_denom_nonpos f ϕ x hy.le

/-- `modifiedUnicornMetric f ϕ x` is continuous within `{y | unicornDenom ϕ y ≤ 0}` at every null
vector `y₀` (`unicornDenom ϕ y₀ = 0`). -/
theorem continuousWithinAt_modifiedUnicornMetric_denom_nonpos (f : ℝ → ℝ)
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (x : EuclideanSpace ℝ (Fin 4))
    {y₀ : EuclideanSpace ℝ (Fin 4)} (hy₀ : unicornDenom ϕ y₀ = 0) :
    ContinuousWithinAt (modifiedUnicornMetric f ϕ x)
      {y | unicornDenom ϕ y ≤ 0} y₀ := by
  rw [ContinuousWithinAt, modifiedUnicornMetric_of_denom_eq_zero _ _ _ _ hy₀]
  have hbound : Tendsto (fun y ↦ |f (x 0)| * |unicornDenom ϕ y|)
      (𝓝[{y | unicornDenom ϕ y ≤ 0}] y₀) (𝓝 0) := by
    have hc : Continuous (fun y ↦ |f (x 0)| * |unicornDenom ϕ y|) :=
      continuous_const.mul (continuous_abs.comp (continuous_unicornDenom ϕ))
    have hval : |f (x 0)| * |unicornDenom ϕ y₀| = 0 := by simp [hy₀]
    exact hval ▸ tendsto_nhdsWithin_of_tendsto_nhds hc.continuousAt
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [self_mem_nhdsWithin] with y (hy : unicornDenom ϕ y ≤ 0)
  rw [Real.norm_eq_abs]
  exact norm_modifiedUnicornMetric_le_of_denom_nonpos f ϕ x hy

/-- Approaching any null vector `y₀` (`unicornDenom ϕ y₀ = 0`) with `y₀ 0 ≠ 0` and `0 < f (x 0)`
from `{y | 0 < unicornDenom ϕ y}`, `modifiedUnicornPreMetric f ϕ x` diverges to `+∞`. -/
theorem tendsto_modifiedUnicornPreMetric_atTop_of_denom_pos (f : ℝ → ℝ)
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (x : EuclideanSpace ℝ (Fin 4))
    {y₀ : EuclideanSpace ℝ (Fin 4)} (hy₀ : unicornDenom ϕ y₀ = 0) (hy₀0 : y₀ 0 ≠ 0)
    (hf : 0 < f (x 0)) :
    Tendsto (modifiedUnicornPreMetric f ϕ x)
      (𝓝[{y | 0 < unicornDenom ϕ y}] y₀) atTop := by
  set S : Set (EuclideanSpace ℝ (Fin 4)) := {y | 0 < unicornDenom ϕ y}
  have hy₀_abs : 0 < |y₀ 0| := abs_pos.mpr hy₀0
  have hhalf : 0 < |y₀ 0| / 2 := half_pos hy₀_abs
  have hc_abs : Continuous (fun y : EuclideanSpace ℝ (Fin 4) ↦ |y 0|) :=
    continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  have hev_abs : ∀ᶠ y in 𝓝[S] y₀, |y₀ 0| / 2 < |y 0| :=
    (tendsto_nhdsWithin_of_tendsto_nhds hc_abs.continuousAt).eventually
      (lt_mem_nhds (half_lt_self hy₀_abs))
  have hquot : Tendsto (fun y : EuclideanSpace ℝ (Fin 4) ↦ |y 0| / unicornDenom ϕ y)
      (𝓝[S] y₀) atTop := by
    rw [tendsto_atTop]
    intro B
    let M : ℝ := max B 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    have hδ_pos : 0 < (|y₀ 0| / 2) / M := div_pos hhalf hM_pos
    have hev_D : ∀ᶠ y in 𝓝[S] y₀, unicornDenom ϕ y < (|y₀ 0| / 2) / M := by
      have h0 : unicornDenom ϕ y₀ < (|y₀ 0| / 2) / M := by rw [hy₀]; exact hδ_pos
      exact (tendsto_nhdsWithin_of_tendsto_nhds
        (continuous_unicornDenom ϕ).continuousAt).eventually (gt_mem_nhds h0)
    filter_upwards [self_mem_nhdsWithin, hev_abs, hev_D] with y (hyD : 0 < unicornDenom ϕ y)
      hyA hyD_lt
    have hmul : M * unicornDenom ϕ y < |y 0| := by
      have h1 : M * unicornDenom ϕ y < |y₀ 0| / 2 := by
        calc M * unicornDenom ϕ y < M * ((|y₀ 0| / 2) / M) :=
              mul_lt_mul_of_pos_left hyD_lt hM_pos
          _ = |y₀ 0| / 2 := mul_div_cancel₀ _ hM_pos.ne'
      exact h1.trans hyA
    exact (le_max_left B 1).trans ((le_div_iff₀ hyD).mpr hmul.le)
  have hexp1 : Tendsto (fun t : ℝ ↦ Real.exp t / t) atTop atTop := by
    simpa using Real.tendsto_exp_div_pow_atTop 1
  have hcomp : Tendsto
      (fun y : EuclideanSpace ℝ (Fin 4) ↦
        Real.exp (|y 0| / unicornDenom ϕ y) / (|y 0| / unicornDenom ϕ y))
      (𝓝[S] y₀) atTop :=
    hexp1.comp hquot
  rw [tendsto_atTop] at hcomp ⊢
  intro B
  let c : ℝ := f (x 0) * (|y₀ 0| / 2)
  have hc_pos : 0 < c := mul_pos hf hhalf
  filter_upwards [self_mem_nhdsWithin, hev_abs, hcomp (max B 0 / c)] with y
    (hyD : 0 < unicornDenom ϕ y) hyA hyE
  have hy0_pos : 0 < |y 0| := hhalf.trans hyA
  have hrewrite : modifiedUnicornPreMetric f ϕ x y =
      f (x 0) * |y 0| *
        (Real.exp (|y 0| / unicornDenom ϕ y) / (|y 0| / unicornDenom ϕ y)) := by
    rw [modifiedUnicornPreMetric_def]
    have hD_ne : unicornDenom ϕ y ≠ 0 := hyD.ne'
    have hA_ne : |y 0| ≠ 0 := hy0_pos.ne'
    field_simp [hD_ne, hA_ne]
  rw [hrewrite]
  have hE_nonneg : 0 ≤ max B 0 / c := div_nonneg (le_max_right B 0) hc_pos.le
  calc B ≤ max B 0 := le_max_left B 0
    _ = c * (max B 0 / c) := (mul_div_cancel₀ _ hc_pos.ne').symm
    _ ≤ (f (x 0) * |y 0|) *
          (Real.exp (|y 0| / unicornDenom ϕ y) / (|y 0| / unicornDenom ϕ y)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hyA.le hf.le) hyE hE_nonneg
          (mul_nonneg hf.le hy0_pos.le)

/-- Every null vector `y₀` (`unicornDenom ϕ y₀ = 0`) lies in the closure of
`{y | 0 < unicornDenom ϕ y}`. -/
theorem mem_closure_unicornDenom_pos_of_eq_zero (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    {y₀ : EuclideanSpace ℝ (Fin 4)} (hy₀ : unicornDenom ϕ y₀ = 0) :
    y₀ ∈ closure {y | 0 < unicornDenom ϕ y} := by
  let s : ℝ := if 0 ≤ y₀ 0 then 1 else -1
  let γ : ℝ → EuclideanSpace ℝ (Fin 4) :=
    fun t ↦ y₀ + (t * s) • EuclideanSpace.single 0 1
  have hγ_cont : Continuous γ := by fun_prop
  have hγ0 : γ 0 = y₀ := by simp [γ]
  have hγ_mem : ∀ t : ℝ, 0 < t → γ t ∈ {y | 0 < unicornDenom ϕ y} := by
    intro t ht
    have hsp : spatialVec (γ t) = spatialVec y₀ := by ext i; simp [γ]
    have habs : |(γ t) 0| = |y₀ 0| + t := by
      have hcoord : (γ t) 0 = y₀ 0 + t * s := by simp [γ]
      rw [hcoord]
      dsimp only [s]
      split_ifs with h0
      · rw [mul_one, abs_of_nonneg h0, abs_of_nonneg (by linarith)]
      · push Not at h0
        rw [mul_neg_one, abs_of_neg h0, abs_of_neg (by linarith)]
        ring
    change 0 < unicornDenom ϕ (γ t)
    rw [unicornDenom_def, habs, hsp]
    have hsum : |y₀ 0| + Real.sign (ϕ (spatialVec y₀)) * Real.sqrt |ϕ (spatialVec y₀)| = 0 := by
      rwa [← unicornDenom_def]
    linarith
  refine mem_closure_of_tendsto (f := γ) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
  · rw [← hγ0]
    exact tendsto_nhdsWithin_of_tendsto_nhds hγ_cont.continuousAt
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hγ_mem t ht

/-- Discontinuity of `modifiedUnicornMetric f ϕ x` at every null vector `y₀`
(`unicornDenom ϕ y₀ = 0`) with `y₀ 0 ≠ 0` and `0 < f (x 0)`. -/
theorem not_continuousAt_modifiedUnicornMetric_of_denom_eq_zero {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y₀ : EuclideanSpace ℝ (Fin 4)}
    (hy₀ : unicornDenom ϕ y₀ = 0) (hy₀0 : y₀ 0 ≠ 0) (hf : 0 < f (x 0)) :
    ¬ContinuousAt (modifiedUnicornMetric f ϕ x) y₀ := by
  intro hcont
  set S : Set (EuclideanSpace ℝ (Fin 4)) := {y | 0 < unicornDenom ϕ y}
  have hneBot : (𝓝[S] y₀).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_unicornDenom_pos_of_eq_zero ϕ hy₀)
  have htend_zero : Tendsto (modifiedUnicornPreMetric f ϕ x) (𝓝[S] y₀) (𝓝 0) := by
    have h1 : Tendsto (modifiedUnicornMetric f ϕ x) (𝓝[S] y₀)
        (𝓝 (modifiedUnicornMetric f ϕ x y₀)) := hcont.continuousWithinAt
    rw [modifiedUnicornMetric_of_denom_eq_zero _ _ _ _ hy₀] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < unicornDenom ϕ y)
    exact modifiedUnicornMetric_of_denom_ne_zero f ϕ x y hy.ne'
  have htend_top : Tendsto (modifiedUnicornPreMetric f ϕ x) (𝓝[S] y₀) atTop :=
    tendsto_modifiedUnicornPreMetric_atTop_of_denom_pos f ϕ x hy₀ hy₀0 hf
  have hev_lt : ∀ᶠ y in 𝓝[S] y₀, modifiedUnicornPreMetric f ϕ x y < 1 :=
    htend_zero.eventually (gt_mem_nhds zero_lt_one)
  have hev_ge : ∀ᶠ y in 𝓝[S] y₀, 1 ≤ modifiedUnicornPreMetric f ϕ x y :=
    (tendsto_atTop.mp htend_top) 1
  obtain ⟨y, hy_lt, hy_ge⟩ := (hev_lt.and hev_ge).exists
  linarith

/-- When `ϕ` is negative definite (`(-ϕ).PosDef`), every nonzero null vector `y₀ ≠ 0`
(`unicornDenom ϕ y₀ = 0`) has `y₀ 0 ≠ 0`. -/
theorem coord_zero_ne_zero_of_unicornDenom_eq_zero_of_negDef
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {y₀ : EuclideanSpace ℝ (Fin 4)}
    (hneg : (-ϕ).PosDef) (hy₀ : unicornDenom ϕ y₀ = 0) (hne : y₀ ≠ 0) :
    y₀ 0 ≠ 0 := by
  intro hy0
  have hnull := (unicornDenom_eq_zero_iff ϕ y₀).mp hy₀
  rw [hy0, zero_pow two_ne_zero, zero_add] at hnull
  have hneg_zero : (-ϕ) (spatialVec y₀) = 0 := by simp [hnull]
  have hsp : spatialVec y₀ = 0 := by
    by_contra hsp_ne
    exact (hneg (spatialVec y₀) hsp_ne).ne' hneg_zero
  exact hne (eq_zero_of_coord_zero_and_spatialVec_eq_zero hy0 hsp)

/-- When `ϕ` is negative definite (`(-ϕ).PosDef`) and `0 < f (x 0)`, `modifiedUnicornMetric f ϕ x`
is discontinuous at every nonzero lightlike vector `y₀ ≠ 0` (`unicornDenom ϕ y₀ = 0`). -/
theorem not_continuousAt_modifiedUnicornMetric_of_negDef {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y₀ : EuclideanSpace ℝ (Fin 4)}
    (hneg : (-ϕ).PosDef) (hy₀ : unicornDenom ϕ y₀ = 0) (hne : y₀ ≠ 0)
    (hf : 0 < f (x 0)) :
    ¬ContinuousAt (modifiedUnicornMetric f ϕ x) y₀ :=
  not_continuousAt_modifiedUnicornMetric_of_denom_eq_zero hy₀
    (coord_zero_ne_zero_of_unicornDenom_eq_zero_of_negDef hneg hy₀ hne) hf

end BoundaryLimits

end Papers.arxiv_2306_00722
