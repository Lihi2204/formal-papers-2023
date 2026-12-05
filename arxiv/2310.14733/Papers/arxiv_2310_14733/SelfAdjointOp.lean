module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvann Gaudillot--Estrada, Walter D van
   Suijlekom, "Convergence of Spectral Truncations for Compact Metric Groups", arXiv:2310.14733,
   https://arxiv.org/abs/2310.14733, DOI: https://doi.org/10.1093/imrn/rnaf197. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_2310_14733.MetricGroup
public import Papers.arxiv_2310_14733.OrderUnit

import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Bounded Self-Adjoint Operators, Compressions, and Action Lip-Seminorms

This module formalizes the Hilbert-space operator-system and general action-Lip-seminorm
foundations under standard Lean axioms for Gaudillot–Estrada and van Suijlekom
(`arXiv:2310.14733`, Section 3 and Section 3.1, together with vector-state and compression
infrastructure used in Sections 3.1 and 4).

For any complex Hilbert space `H`, we construct the real Banach space `BoundedSelfAdjoint H` of
bounded self-adjoint linear operators on `H`, equip it with the Loewner partial order and the
identity operator as distinguished order unit, and prove via the Rayleigh quotient characterization
of the operator norm that `BoundedSelfAdjoint H` is an `OrderUnitSpace`. We also construct vector
states associated to unit vectors and unital positive compressions `compressHom K` onto closed
subspaces `K ≤ H`, establishing compatibility with `K.starProjection` and functoriality for nested
closed subspaces. We further construct unitary conjugation order-unit automorphisms
`conjOrderUnitHom` and the general extended Lipschitz seminorm `actionLipENorm` on metric-space and
bi-invariant metric-group actions.

## Main declarations

* `Papers.arxiv_2310_14733.BoundedSelfAdjoint`,
  `Papers.arxiv_2310_14733.BoundedSelfAdjoint.instOrderUnitSpaceBoundedSelfAdjoint`: bounded
  self-adjoint operators on a complex Hilbert space as a complete real `OrderUnitSpace`.
* `Papers.arxiv_2310_14733.vectorState`, `Papers.arxiv_2310_14733.compressHom`,
  `Papers.arxiv_2310_14733.compressNestedHom`: unit-vector states and subspace compressions of
  order-unit spaces of self-adjoint operators.
* `Papers.arxiv_2310_14733.conjOrderUnitHom`, `Papers.arxiv_2310_14733.actionLipENorm`:
  isometric order-unit automorphisms induced by unitary group actions and the associated extended
  Lipschitz seminorm in `ℝ≥0∞`.

## Source correspondence

* Section 3, `𝓑(H)_{sa}` as an order-unit space and action seminorm framework (`main.tex`,
  lines 212–237): `BoundedSelfAdjoint`, `conjOrderUnitHom`, `actionLipENorm`.
* Section 3.1, abstract subspace compression `K.starProjection ∘ A ∘ K.starProjection` (`main.tex`,
  lines 247–250): `compressHom`, `subtypeL_comp_compressHom_comp_adjoint`.
* Section 4, vector states and nested subspace compressions (`main.tex`, lines 288–290, 323–325,
  342): `vectorState`, `pullbackState_compressHom_vectorState`, `compressNestedHom`,
  `compressNestedHom_comp_compressHom`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2310_14733

/-! ### Bounded self-adjoint operators as an order-unit space -/

/-- A bounded self-adjoint linear operator on a complex Hilbert space `H`, forming the real
order-unit space `𝓑(H)_{sa}` equipped with the operator norm and Loewner partial order. -/
@[ext]
structure BoundedSelfAdjoint (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The underlying bounded complex-linear operator on `H`. -/
  toContinuousLinearMap : H →L[ℂ] H
  /-- Self-adjointness of `toContinuousLinearMap` with respect to the Hilbert-space adjoint. -/
  isSelfAdjoint' : IsSelfAdjoint toContinuousLinearMap

namespace BoundedSelfAdjoint

section HilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Injectivity of the forgetful map from `BoundedSelfAdjoint H` to `H →L[ℂ] H`. -/
theorem toContinuousLinearMap_injective :
    Function.Injective (toContinuousLinearMap (H := H)) :=
  fun _ _ ↦ BoundedSelfAdjoint.ext

/-- Two bounded self-adjoint operators are equal if they agree on every vector in `H`. -/
theorem ext_apply {S T : BoundedSelfAdjoint H}
    (h : ∀ ψ : H, S.toContinuousLinearMap ψ = T.toContinuousLinearMap ψ) : S = T :=
  BoundedSelfAdjoint.ext (ContinuousLinearMap.ext h)

/-- The underlying continuous linear operator of `T : BoundedSelfAdjoint H` is self-adjoint. -/
theorem isSelfAdjoint (T : BoundedSelfAdjoint H) : IsSelfAdjoint T.toContinuousLinearMap :=
  T.isSelfAdjoint'

/-- The Hilbert-space adjoint of `T.toContinuousLinearMap` equals `T.toContinuousLinearMap`. -/
@[simp]
theorem adjoint_toContinuousLinearMap (T : BoundedSelfAdjoint H) :
    ContinuousLinearMap.adjoint T.toContinuousLinearMap = T.toContinuousLinearMap :=
  T.isSelfAdjoint'

/-- The underlying linear map of `T : BoundedSelfAdjoint H` is symmetric with respect to the
inner product on `H`. -/
theorem isSymmetric_toContinuousLinearMap (T : BoundedSelfAdjoint H) :
    (T.toContinuousLinearMap : H →ₗ[ℂ] H).IsSymmetric :=
  T.isSelfAdjoint.isSymmetric

/-- Symmetry of the inner product `⟪T ψ, φ⟫_ℂ = ⟪ψ, T φ⟫_ℂ` for `T : BoundedSelfAdjoint H`. -/
theorem inner_toContinuousLinearMap_left (T : BoundedSelfAdjoint H) (ψ φ : H) :
    ⟪T.toContinuousLinearMap ψ, φ⟫_ℂ = ⟪ψ, T.toContinuousLinearMap φ⟫_ℂ :=
  T.isSymmetric_toContinuousLinearMap ψ φ

/-- For `T : BoundedSelfAdjoint H`, the expectation value `⟪ψ, T ψ⟫_ℂ` has zero imaginary part. -/
@[simp]
theorem im_inner_toContinuousLinearMap_self (T : BoundedSelfAdjoint H) (ψ : H) :
    (⟪ψ, T.toContinuousLinearMap ψ⟫_ℂ).im = 0 :=
  T.isSymmetric_toContinuousLinearMap.im_inner_self_apply ψ

/-- For `T : BoundedSelfAdjoint H`, `⟪ψ, T ψ⟫_ℂ` coincides with its real part coerced to `ℂ`. -/
theorem coe_re_inner_toContinuousLinearMap_self (T : BoundedSelfAdjoint H) (ψ : H) :
    ((⟪ψ, T.toContinuousLinearMap ψ⟫_ℂ).re : ℂ) = ⟪ψ, T.toContinuousLinearMap ψ⟫_ℂ :=
  T.isSymmetric_toContinuousLinearMap.coe_re_inner_self_apply ψ

/-- Agreement of `reApplyInnerSelf` with `(⟪ψ, T ψ⟫_ℂ).re` for `T : BoundedSelfAdjoint H`. -/
theorem reApplyInnerSelf_toContinuousLinearMap (T : BoundedSelfAdjoint H) (ψ : H) :
    T.toContinuousLinearMap.reApplyInnerSelf ψ = (⟪ψ, T.toContinuousLinearMap ψ⟫_ℂ).re := by
  change RCLike.re ⟪T.toContinuousLinearMap ψ, ψ⟫_ℂ = (⟪ψ, T.toContinuousLinearMap ψ⟫_ℂ).re
  rw [T.inner_toContinuousLinearMap_left]
  rfl

/-- Zero bounded self-adjoint operator on `H`. -/
instance instZeroBoundedSelfAdjoint : Zero (BoundedSelfAdjoint H) where
  zero := ⟨0, IsSelfAdjoint.zero _⟩

/-- Identity operator `1` as a bounded self-adjoint operator on `H`. -/
instance instOneBoundedSelfAdjoint : One (BoundedSelfAdjoint H) where
  one := ⟨ContinuousLinearMap.id ℂ H, IsSelfAdjoint.one _⟩

/-- Sum of two bounded self-adjoint operators on `H`. -/
instance instAddBoundedSelfAdjoint : Add (BoundedSelfAdjoint H) where
  add S T := ⟨S.toContinuousLinearMap + T.toContinuousLinearMap,
    S.isSelfAdjoint.add T.isSelfAdjoint⟩

/-- Negation of a bounded self-adjoint operator on `H`. -/
instance instNegBoundedSelfAdjoint : Neg (BoundedSelfAdjoint H) where
  neg T := ⟨-T.toContinuousLinearMap, T.isSelfAdjoint.neg⟩

/-- Difference of two bounded self-adjoint operators on `H`. -/
instance instSubBoundedSelfAdjoint : Sub (BoundedSelfAdjoint H) where
  sub S T := ⟨S.toContinuousLinearMap - T.toContinuousLinearMap,
    S.isSelfAdjoint.sub T.isSelfAdjoint⟩

/-- Real scalar multiplication on `BoundedSelfAdjoint H`. -/
noncomputable instance instSMulRealBoundedSelfAdjoint : SMul ℝ (BoundedSelfAdjoint H) where
  smul r T := ⟨(r : ℂ) • T.toContinuousLinearMap, by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', map_smulₛₗ, Complex.conj_ofReal,
      T.adjoint_toContinuousLinearMap]⟩

@[simp, grind =]
theorem toContinuousLinearMap_zero :
    (0 : BoundedSelfAdjoint H).toContinuousLinearMap = 0 :=
  rfl

@[simp, grind =]
theorem toContinuousLinearMap_one :
    (1 : BoundedSelfAdjoint H).toContinuousLinearMap = ContinuousLinearMap.id ℂ H :=
  rfl

@[simp, grind =]
theorem toContinuousLinearMap_add (S T : BoundedSelfAdjoint H) :
    (S + T).toContinuousLinearMap = S.toContinuousLinearMap + T.toContinuousLinearMap :=
  rfl

@[simp, grind =]
theorem toContinuousLinearMap_neg (T : BoundedSelfAdjoint H) :
    (-T).toContinuousLinearMap = -T.toContinuousLinearMap :=
  rfl

@[simp, grind =]
theorem toContinuousLinearMap_sub (S T : BoundedSelfAdjoint H) :
    (S - T).toContinuousLinearMap = S.toContinuousLinearMap - T.toContinuousLinearMap :=
  rfl

@[simp, grind =]
theorem toContinuousLinearMap_smul (r : ℝ) (T : BoundedSelfAdjoint H) :
    (r • T).toContinuousLinearMap = (r : ℂ) • T.toContinuousLinearMap :=
  rfl

/-- Operator norm on `BoundedSelfAdjoint H`, inherited from `H →L[ℂ] H`. -/
noncomputable instance instNormBoundedSelfAdjoint : Norm (BoundedSelfAdjoint H) where
  norm T := ‖T.toContinuousLinearMap‖

/-- Definitional characterization of the norm on `BoundedSelfAdjoint H`. -/
theorem norm_def (T : BoundedSelfAdjoint H) : ‖T‖ = ‖T.toContinuousLinearMap‖ :=
  rfl

@[simp]
theorem norm_toContinuousLinearMap (T : BoundedSelfAdjoint H) :
    ‖T.toContinuousLinearMap‖ = ‖T‖ :=
  rfl

/-- Normed additive commutative group structure on `BoundedSelfAdjoint H`, unified with the
operator norm and additive operations. -/
noncomputable instance instNormedAddCommGroupBoundedSelfAdjoint :
    NormedAddCommGroup (BoundedSelfAdjoint H) where
  add_assoc _ _ _ := BoundedSelfAdjoint.ext (add_assoc _ _ _)
  zero_add _ := BoundedSelfAdjoint.ext (zero_add _)
  add_zero _ := BoundedSelfAdjoint.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := BoundedSelfAdjoint.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := BoundedSelfAdjoint.ext (sub_eq_add_neg _ _)
  add_comm _ _ := BoundedSelfAdjoint.ext (add_comm _ _)
  dist S T := ‖S - T‖
  dist_self S := by
    change ‖(S - S).toContinuousLinearMap‖ = 0
    simp
  dist_comm S T := by
    change ‖(S - T).toContinuousLinearMap‖ = ‖(T - S).toContinuousLinearMap‖
    rw [toContinuousLinearMap_sub, toContinuousLinearMap_sub, norm_sub_rev]
  dist_triangle R S T := by
    change ‖(R - T).toContinuousLinearMap‖ ≤
      ‖(R - S).toContinuousLinearMap‖ + ‖(S - T).toContinuousLinearMap‖
    simp only [toContinuousLinearMap_sub]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  eq_of_dist_eq_zero {S T} h := by
    change ‖(S - T).toContinuousLinearMap‖ = 0 at h
    rw [toContinuousLinearMap_sub, norm_eq_zero, sub_eq_zero] at h
    exact BoundedSelfAdjoint.ext h
  dist_eq S T := by
    change ‖(S - T).toContinuousLinearMap‖ = ‖(-S + T).toContinuousLinearMap‖
    simp only [toContinuousLinearMap_sub, toContinuousLinearMap_add, toContinuousLinearMap_neg]
    rw [neg_add_eq_sub, norm_sub_rev]

/-- Real normed space structure on `BoundedSelfAdjoint H`. -/
noncomputable instance instNormedSpaceRealBoundedSelfAdjoint :
    NormedSpace ℝ (BoundedSelfAdjoint H) where
  one_smul T := BoundedSelfAdjoint.ext (by simp)
  mul_smul r s T := BoundedSelfAdjoint.ext (by simp [Complex.ofReal_mul, mul_smul])
  smul_zero r := BoundedSelfAdjoint.ext (by simp)
  smul_add r S T := BoundedSelfAdjoint.ext (by simp [smul_add])
  add_smul r s T := BoundedSelfAdjoint.ext (by simp [Complex.ofReal_add, add_smul])
  zero_smul T := BoundedSelfAdjoint.ext (by simp)
  norm_smul_le c T := by
    change ‖((c : ℂ) • T.toContinuousLinearMap)‖ ≤ ‖c‖ * ‖T.toContinuousLinearMap‖
    rw [norm_smul, Complex.norm_real]

/-- The forgetful inclusion `BoundedSelfAdjoint H → H →L[ℂ] H` is an isometry. -/
theorem isometry_toContinuousLinearMap :
    Isometry (toContinuousLinearMap (H := H)) :=
  Isometry.of_dist_eq fun S T ↦ by
    rw [dist_eq_norm, dist_eq_norm, norm_def, toContinuousLinearMap_sub]

/-- `BoundedSelfAdjoint H` is complete, being isometric to the closed real subspace of self-adjoint
operators in `H →L[ℂ] H`. -/
instance instCompleteSpaceBoundedSelfAdjoint : CompleteSpace (BoundedSelfAdjoint H) := by
  rw [completeSpace_iff_isComplete_range isometry_toContinuousLinearMap.isUniformInducing]
  have hrange : Set.range (toContinuousLinearMap (H := H)) =
      {A : H →L[ℂ] H | ContinuousLinearMap.adjoint A = A} := by
    ext A
    exact ⟨fun ⟨T, hT⟩ ↦ hT ▸ T.adjoint_toContinuousLinearMap,
      fun hA ↦ ⟨⟨A, hA⟩, rfl⟩⟩
  rw [hrange]
  exact (isClosed_eq ContinuousLinearMap.adjoint.continuous continuous_id).isComplete

/-- Whenever `H` is a nontrivial Hilbert space, `BoundedSelfAdjoint H` is nontrivial. -/
instance instNontrivialBoundedSelfAdjoint [Nontrivial H] : Nontrivial (BoundedSelfAdjoint H) := by
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hx0 : (1 : BoundedSelfAdjoint H).toContinuousLinearMap x =
      (0 : BoundedSelfAdjoint H).toContinuousLinearMap x :=
    congrArg (fun T : BoundedSelfAdjoint H ↦ T.toContinuousLinearMap x) h
  exact hx (by simpa using hx0)

/-- When `H` is finite-dimensional over `ℂ`, `BoundedSelfAdjoint H` is finite-dimensional over `ℝ`.
-/
instance instFiniteDimensionalBoundedSelfAdjoint [FiniteDimensional ℂ H] :
    FiniteDimensional ℝ (BoundedSelfAdjoint H) := by
  let emb : BoundedSelfAdjoint H →ₗ[ℝ] (H →ₗ[ℂ] H) :=
    { toFun T := T.toContinuousLinearMap.toLinearMap
      map_add' _ _ := rfl
      map_smul' r T := by
        ext x
        change ((r : ℂ) • T.toContinuousLinearMap) x = r • (T.toContinuousLinearMap x)
        rw [smul_apply, Complex.coe_smul] }
  have hemb : Function.Injective emb := fun S T h ↦
    BoundedSelfAdjoint.ext (ContinuousLinearMap.coe_inj.mp h)
  have : Module.Finite ℝ (H →ₗ[ℂ] H) := Module.Finite.trans ℂ (H →ₗ[ℂ] H)
  exact FiniteDimensional.of_injective emb hemb

/-- Loewner order `S ≤ T` on `BoundedSelfAdjoint H`, defined by nonnegativity of the real quadratic
form `ψ ↦ (⟪ψ, (T - S) ψ⟫_ℂ).re` on `H`. -/
instance instLEBoundedSelfAdjoint : LE (BoundedSelfAdjoint H) where
  le S T := ∀ ψ : H, 0 ≤ (⟪ψ, (T.toContinuousLinearMap - S.toContinuousLinearMap) ψ⟫_ℂ).re

/-- Definitional unfolding of the Loewner relation on `BoundedSelfAdjoint H`. -/
theorem le_def {S T : BoundedSelfAdjoint H} :
    S ≤ T ↔ ∀ ψ : H, 0 ≤ (⟪ψ, (T.toContinuousLinearMap - S.toContinuousLinearMap) ψ⟫_ℂ).re :=
  Iff.rfl

/-- Characterization of the Loewner order on `BoundedSelfAdjoint H`. -/
@[grind =]
theorem le_iff {S T : BoundedSelfAdjoint H} :
    S ≤ T ↔ ∀ ψ : H, (⟪ψ, S.toContinuousLinearMap ψ⟫_ℂ).re ≤
      (⟪ψ, T.toContinuousLinearMap ψ⟫_ℂ).re := by
  rw [le_def]
  refine forall_congr' fun ψ ↦ ?_
  rw [sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg]

/-- Characterization of positive semidefinite operators `0 ≤ T` in `BoundedSelfAdjoint H`. -/
theorem nonneg_iff {T : BoundedSelfAdjoint H} :
    0 ≤ T ↔ ∀ ψ : H, 0 ≤ (⟪ψ, T.toContinuousLinearMap ψ⟫_ℂ).re := by
  simp [le_iff]

/-- Loewner partial order on `BoundedSelfAdjoint H`; antisymmetry uses self-adjointness and
complex polarization. -/
instance instPartialOrderBoundedSelfAdjoint : PartialOrder (BoundedSelfAdjoint H) where
  le_refl T ψ := by simp
  le_trans R S T hRS hST ψ := by
    rw [le_iff] at hRS hST
    have h := (hRS ψ).trans (hST ψ)
    rwa [← sub_nonneg, ← Complex.sub_re, ← inner_sub_right, ← sub_apply] at h
  le_antisymm S T hST hTS := by
    let D : BoundedSelfAdjoint H := T - S
    have hD_re (ψ : H) : (⟪ψ, D.toContinuousLinearMap ψ⟫_ℂ).re = 0 := by
      have h1 : 0 ≤ (⟪ψ, D.toContinuousLinearMap ψ⟫_ℂ).re := hST ψ
      have h2 : (⟪ψ, D.toContinuousLinearMap ψ⟫_ℂ).re ≤ 0 := by
        have := hTS ψ
        rw [sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg] at this
        simpa [D, inner_sub_right, Complex.sub_re] using this
      exact le_antisymm h2 h1
    have hD_inner (ψ : H) : ⟪D.toContinuousLinearMap ψ, ψ⟫_ℂ = 0 := by
      rw [D.inner_toContinuousLinearMap_left, ← D.coe_re_inner_toContinuousLinearMap_self, hD_re,
        Complex.ofReal_zero]
    have hD_zero : (D.toContinuousLinearMap : H →ₗ[ℂ] H) = 0 :=
      D.isSymmetric_toContinuousLinearMap.inner_map_self_eq_zero.mp hD_inner
    have hsub : T.toContinuousLinearMap - S.toContinuousLinearMap = 0 :=
      ContinuousLinearMap.coe_inj.mp hD_zero
    exact (BoundedSelfAdjoint.ext (sub_eq_zero.mp hsub)).symm

/-- Translation invariance of the Loewner partial order on `BoundedSelfAdjoint H`. -/
instance instIsOrderedAddMonoidBoundedSelfAdjoint :
    IsOrderedAddMonoid (BoundedSelfAdjoint H) where
  add_le_add_left S T hST U ψ := by
    have h := hST ψ
    simpa [toContinuousLinearMap_add, add_sub_add_left_eq_sub] using h

/-- Monotonicity of nonnegative real scalar multiplication on `BoundedSelfAdjoint H`. -/
instance instPosSMulMonoRealBoundedSelfAdjoint :
    PosSMulMono ℝ (BoundedSelfAdjoint H) where
  smul_le_smul_of_nonneg_left {r} hr {S T} hST ψ := by
    have hsub : (r • T).toContinuousLinearMap - (r • S).toContinuousLinearMap =
        (r : ℂ) • (T.toContinuousLinearMap - S.toContinuousLinearMap) := by
      simp [smul_sub]
    rw [hsub, smul_apply, inner_smul_right, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg hr (hST ψ)

private theorem re_inner_smul_one_self (t : ℝ) (ψ : H) :
    (⟪ψ, (t • (1 : BoundedSelfAdjoint H)).toContinuousLinearMap ψ⟫_ℂ).re = t * ‖ψ‖ ^ 2 := by
  have hnorm : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) ψ
  rw [toContinuousLinearMap_smul, toContinuousLinearMap_one, smul_apply,
    ContinuousLinearMap.id_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, hnorm]

/-- Rayleigh characterization of closed operator-norm balls in `BoundedSelfAdjoint H`: for `0 ≤ t`,
`‖T‖ ≤ t` holds if and only if `|(⟪ψ, T ψ⟫_ℂ).re| ≤ t * ‖ψ‖ ^ 2` for all `ψ : H`. -/
theorem norm_le_iff_forall_abs_re_inner_le {T : BoundedSelfAdjoint H} {t : ℝ} (ht : 0 ≤ t) :
    ‖T‖ ≤ t ↔ ∀ ψ : H, |(⟪ψ, T.toContinuousLinearMap ψ⟫_ℂ).re| ≤ t * ‖ψ‖ ^ 2 := by
  rw [norm_def,
    T.toContinuousLinearMap.norm_eq_iSup_rayleighQuotient T.isSymmetric_toContinuousLinearMap]
  constructor
  · intro hle ψ
    by_cases hψ : ψ = 0
    · simp [hψ]
    · have hpos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ)
      have hray : |T.toContinuousLinearMap.rayleighQuotient ψ| ≤ t :=
        (le_ciSup T.toContinuousLinearMap.bddAbove_rayleighQuotient ψ).trans hle
      rw [ContinuousLinearMap.rayleighQuotient, T.reApplyInnerSelf_toContinuousLinearMap,
        abs_div, abs_sq, div_le_iff₀ hpos] at hray
      exact hray
  · intro hbound
    refine ciSup_le fun ψ ↦ ?_
    by_cases hψ : ψ = 0
    · simpa [hψ] using ht
    · have hpos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ)
      rw [ContinuousLinearMap.rayleighQuotient, T.reApplyInnerSelf_toContinuousLinearMap,
        abs_div, abs_sq, div_le_iff₀ hpos]
      exact hbound ψ

/-- Order-interval characterization of operator-norm bounds on `BoundedSelfAdjoint H`: for `0 ≤ t`,
`‖T‖ ≤ t` holds if and only if `-t • 1 ≤ T` and `T ≤ t • 1`. -/
theorem norm_le_iff_neg_smul_one_le_and_le_smul_one {T : BoundedSelfAdjoint H} {t : ℝ}
    (ht : 0 ≤ t) :
    ‖T‖ ≤ t ↔ -t • (1 : BoundedSelfAdjoint H) ≤ T ∧ T ≤ t • (1 : BoundedSelfAdjoint H) := by
  rw [norm_le_iff_forall_abs_re_inner_le ht]
  simp only [le_iff, re_inner_smul_one_self, neg_mul]
  exact ⟨fun h ↦ ⟨fun ψ ↦ (abs_le.mp (h ψ)).1, fun ψ ↦ (abs_le.mp (h ψ)).2⟩,
    fun ⟨hlo, hhi⟩ ψ ↦ abs_le.mpr ⟨hlo ψ, hhi ψ⟩⟩

/-- Order-unit space structure on `BoundedSelfAdjoint H` with distinguished unit `1`. -/
noncomputable instance instOrderUnitSpaceBoundedSelfAdjoint :
    OrderUnitSpace (BoundedSelfAdjoint H) where
  orderUnit := 1
  orderUnit_nonneg := by
    rw [nonneg_iff]
    intro ψ
    change 0 ≤ RCLike.re ⟪ψ, (1 : BoundedSelfAdjoint H).toContinuousLinearMap ψ⟫_ℂ
    rw [toContinuousLinearMap_one, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq]
    exact sq_nonneg ‖ψ‖
  exists_le_smul T :=
    ⟨‖T‖, ((norm_le_iff_neg_smul_one_le_and_le_smul_one (norm_nonneg T)).mp le_rfl).2⟩
  archimedean T hT := by
    rw [le_iff]
    intro ψ
    simp only [toContinuousLinearMap_zero, zero_apply, inner_zero_right, Complex.zero_re]
    by_cases hψ : ψ = 0
    · simp [hψ]
    · have hpos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have hr : 0 < ε / ‖ψ‖ ^ 2 := div_pos hε hpos
      have hle := (le_iff.mp (hT (ε / ‖ψ‖ ^ 2) hr)) ψ
      rwa [re_inner_smul_one_self, div_mul_cancel₀ _ hpos.ne'] at hle
  norm_eq_sInf T := by
    have hset : {t : ℝ | 0 < t ∧ -t • (1 : BoundedSelfAdjoint H) ≤ T ∧ T ≤ t • 1} =
        {t : ℝ | 0 < t ∧ ‖T‖ ≤ t} := by
      ext t
      exact ⟨fun ⟨ht, hb⟩ ↦ ⟨ht,
        (norm_le_iff_neg_smul_one_le_and_le_smul_one ht.le).mpr hb⟩,
        fun ⟨ht, hnorm⟩ ↦ ⟨ht,
          (norm_le_iff_neg_smul_one_le_and_le_smul_one ht.le).mp hnorm⟩⟩
    rw [hset]
    have hne : {t : ℝ | 0 < t ∧ ‖T‖ ≤ t}.Nonempty :=
      ⟨‖T‖ + 1, by linarith [norm_nonneg T], by linarith⟩
    have hglb : IsGLB {t : ℝ | 0 < t ∧ ‖T‖ ≤ t} ‖T‖ := by
      refine ⟨fun t ht ↦ ht.2, fun b hb ↦ ?_⟩
      exact le_of_forall_pos_le_add fun ε hε ↦ hb ⟨by linarith [norm_nonneg T], by linarith⟩
    exact (hglb.csInf_eq hne).symm

/-- The distinguished order unit of `BoundedSelfAdjoint H` is `1`. -/
@[simp]
theorem orderUnit_boundedSelfAdjoint :
    (OrderUnitSpace.orderUnit : BoundedSelfAdjoint H) = 1 :=
  rfl

/-- Action of `scalarOrderUnitHom (BoundedSelfAdjoint H)` on `r : ℝ` as an operator on `H`. -/
@[simp]
theorem toContinuousLinearMap_scalarOrderUnitHom (r : ℝ) :
    (scalarOrderUnitHom (BoundedSelfAdjoint H) r).toContinuousLinearMap =
      (r : ℂ) • ContinuousLinearMap.id ℂ H :=
  rfl

end HilbertSpace

end BoundedSelfAdjoint

/-! ### Vector states and compressions along closed subspaces -/

section VectorStatesAndCompressions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private noncomputable def nestedInclusionL {K₁ K₂ : Submodule ℂ H} (h : K₁ ≤ K₂) :
    K₁ →L[ℂ] K₂ :=
  LinearMap.mkContinuous (Submodule.inclusion h) 1 (fun x ↦ by simp)

@[simp]
private theorem coe_nestedInclusionL_apply {K₁ K₂ : Submodule ℂ H} (h : K₁ ≤ K₂) (x : K₁) :
    ((nestedInclusionL h x : K₂) : H) = (x : H) :=
  rfl

private theorem subtypeL_comp_nestedInclusionL {K₁ K₂ : Submodule ℂ H} (h : K₁ ≤ K₂) :
    K₂.subtypeL ∘L nestedInclusionL h = K₁.subtypeL := by
  ext x
  rfl

private theorem adjoint_nestedInclusionL_comp_nestedInclusionL {K₁ K₂ : Submodule ℂ H}
    [CompleteSpace K₁] [CompleteSpace K₂] (h : K₁ ≤ K₂) :
    ContinuousLinearMap.adjoint (nestedInclusionL h) ∘L nestedInclusionL h =
      ContinuousLinearMap.id ℂ K₁ := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  refine ext_inner_right ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.id_apply]
  rfl

variable [CompleteSpace H]

/-- Vector state `T ↦ (⟪ψ, T ψ⟫_ℂ).re` on `BoundedSelfAdjoint H` associated to a unit vector
`ψ : H`. -/
noncomputable def vectorState (ψ : H) (hψ : ‖ψ‖ = 1) : State (BoundedSelfAdjoint H) :=
  State.ofLinearMap
    { toFun T := (⟪ψ, T.toContinuousLinearMap ψ⟫_ℂ).re
      map_add' S T := by
        simp [inner_add_right]
      map_smul' r T := by
        rw [BoundedSelfAdjoint.toContinuousLinearMap_smul, smul_apply, inner_smul_right,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul,
          RingHom.id_apply] }
    (fun T hT ↦ (BoundedSelfAdjoint.nonneg_iff.mp hT) ψ)
    (by
      change RCLike.re ⟪ψ, ψ⟫_ℂ = 1
      rw [inner_self_eq_norm_sq, hψ, one_pow])

/-- Definitional characterization of `vectorState` on `BoundedSelfAdjoint H`. -/
theorem vectorState_def (ψ : H) (hψ : ‖ψ‖ = 1) (T : BoundedSelfAdjoint H) :
    vectorState ψ hψ T = (⟪ψ, T.toContinuousLinearMap ψ⟫_ℂ).re := by
  rfl

/-- Evaluation of `vectorState ψ hψ` at a bounded self-adjoint operator `T`. -/
@[simp, grind =]
theorem vectorState_apply (ψ : H) (hψ : ‖ψ‖ = 1) (T : BoundedSelfAdjoint H) :
    vectorState ψ hψ T = (⟪ψ, T.toContinuousLinearMap ψ⟫_ℂ).re := by
  rfl

private theorem adjoint_subtypeL_comp_subtypeL (K : Submodule ℂ H) [CompleteSpace K] :
    ContinuousLinearMap.adjoint K.subtypeL ∘L K.subtypeL = ContinuousLinearMap.id ℂ K := by
  ext ψ
  rw [ContinuousLinearMap.comp_apply, Submodule.adjoint_subtypeL, Submodule.subtypeL_apply,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, ContinuousLinearMap.id_apply]

private theorem subtypeL_comp_adjoint_subtypeL (K : Submodule ℂ H) [CompleteSpace K] :
    K.subtypeL ∘L ContinuousLinearMap.adjoint K.subtypeL = K.starProjection := by
  rw [Submodule.adjoint_subtypeL]
  rfl

/-- Order-unit compression morphism `BoundedSelfAdjoint H → BoundedSelfAdjoint K` onto a closed
subspace `K ≤ H`, sending `T` to `K.subtypeL.adjoint ∘L T ∘L K.subtypeL`. -/
noncomputable def compressHom (K : Submodule ℂ H) [CompleteSpace K] :
    OrderUnitHom (BoundedSelfAdjoint H) (BoundedSelfAdjoint K) :=
  OrderUnitHom.ofMapNonneg
    { toFun T := ⟨ContinuousLinearMap.adjoint K.subtypeL ∘L T.toContinuousLinearMap ∘L K.subtypeL,
        T.isSelfAdjoint.adjoint_conj K.subtypeL⟩
      map_add' S T := BoundedSelfAdjoint.ext (by
        simp [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add])
      map_smul' r T := BoundedSelfAdjoint.ext (by
        simp [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, Complex.coe_smul]) }
    (BoundedSelfAdjoint.ext (by
      change ContinuousLinearMap.adjoint K.subtypeL ∘L ContinuousLinearMap.id ℂ H ∘L K.subtypeL =
        ContinuousLinearMap.id ℂ K
      rw [ContinuousLinearMap.id_comp, adjoint_subtypeL_comp_subtypeL]))
    (fun T hT ↦ BoundedSelfAdjoint.nonneg_iff.mpr fun ψ ↦ by
      change 0 ≤ (⟪ψ, (ContinuousLinearMap.adjoint K.subtypeL ∘L T.toContinuousLinearMap ∘L
        K.subtypeL) ψ⟫_ℂ).re
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        Submodule.subtypeL_apply]
      exact (BoundedSelfAdjoint.nonneg_iff.mp hT) (ψ : H))

/-- Definitional formula for the operator underlying `compressHom K T`. -/
theorem compressHom_def (K : Submodule ℂ H) [CompleteSpace K] (T : BoundedSelfAdjoint H) :
    (compressHom K T).toContinuousLinearMap =
      ContinuousLinearMap.adjoint K.subtypeL ∘L T.toContinuousLinearMap ∘L K.subtypeL := by
  rfl

@[simp, grind =]
theorem toContinuousLinearMap_compressHom (K : Submodule ℂ H) [CompleteSpace K]
    (T : BoundedSelfAdjoint H) :
    (compressHom K T).toContinuousLinearMap =
      ContinuousLinearMap.adjoint K.subtypeL ∘L T.toContinuousLinearMap ∘L K.subtypeL := by
  rfl

/-- Matrix elements of `compressHom K T` on `K` coincide with those of `T` on `H`. -/
theorem inner_compressHom_apply (K : Submodule ℂ H) [CompleteSpace K]
    (T : BoundedSelfAdjoint H) (φ ψ : K) :
    ⟪φ, (compressHom K T).toContinuousLinearMap ψ⟫_ℂ =
      ⟪(φ : H), T.toContinuousLinearMap (ψ : H)⟫_ℂ := by
  rw [toContinuousLinearMap_compressHom, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    Submodule.subtypeL_apply, Submodule.subtypeL_apply]

/-- Embedding `compressHom K T` back into `H →L[ℂ] H` via `K.subtypeL` yields the orthogonal
projection sandwich `P_K T P_K`. -/
theorem subtypeL_comp_compressHom_comp_adjoint (K : Submodule ℂ H) [CompleteSpace K]
    (T : BoundedSelfAdjoint H) :
    K.subtypeL ∘L (compressHom K T).toContinuousLinearMap ∘L
        ContinuousLinearMap.adjoint K.subtypeL =
      K.starProjection ∘L T.toContinuousLinearMap ∘L K.starProjection := by
  rw [toContinuousLinearMap_compressHom]
  calc
    K.subtypeL ∘L (ContinuousLinearMap.adjoint K.subtypeL ∘L T.toContinuousLinearMap ∘L
        K.subtypeL) ∘L ContinuousLinearMap.adjoint K.subtypeL
      = (K.subtypeL ∘L ContinuousLinearMap.adjoint K.subtypeL) ∘L T.toContinuousLinearMap ∘L
          (K.subtypeL ∘L ContinuousLinearMap.adjoint K.subtypeL) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = K.starProjection ∘L T.toContinuousLinearMap ∘L K.starProjection := by
          rw [subtypeL_comp_adjoint_subtypeL]

/-- The operator norm of `compressHom K T` on `K` equals the operator norm of `P_K T P_K` on `H`. -/
theorem norm_compressHom_eq_norm_starProjection_conj (K : Submodule ℂ H) [CompleteSpace K]
    (T : BoundedSelfAdjoint H) :
    ‖compressHom K T‖ = ‖K.starProjection ∘L T.toContinuousLinearMap ∘L K.starProjection‖ := by
  rw [BoundedSelfAdjoint.norm_def, ← subtypeL_comp_compressHom_comp_adjoint]
  set A : K →L[ℂ] K := (compressHom K T).toContinuousLinearMap
  refine le_antisymm ?_ ?_
  · refine A.opNorm_le_bound (norm_nonneg _) fun u ↦ ?_
    have hu : (K.subtypeL ∘L A ∘L ContinuousLinearMap.adjoint K.subtypeL) (u : H) = (A u : H) := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        Submodule.adjoint_subtypeL, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
        Submodule.subtypeL_apply]
    calc
      ‖A u‖ = ‖(A u : H)‖ := (Submodule.norm_coe _).symm
      _ = ‖(K.subtypeL ∘L A ∘L ContinuousLinearMap.adjoint K.subtypeL) (u : H)‖ := by rw [hu]
      _ ≤ ‖K.subtypeL ∘L A ∘L ContinuousLinearMap.adjoint K.subtypeL‖ * ‖(u : H)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖K.subtypeL ∘L A ∘L ContinuousLinearMap.adjoint K.subtypeL‖ * ‖u‖ := by
          rw [Submodule.norm_coe]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      Submodule.norm_coe, Submodule.adjoint_subtypeL]
    calc
      ‖A (K.orthogonalProjectionOnto v)‖ ≤ ‖A‖ * ‖K.orthogonalProjectionOnto v‖ :=
        A.le_opNorm _
      _ ≤ ‖A‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_left (K.norm_orthogonalProjectionOnto_apply_le v) (norm_nonneg A)

/-- Pulling back a unit-vector state on `BoundedSelfAdjoint K` along `compressHom K` produces the
corresponding unit-vector state on `BoundedSelfAdjoint H`. -/
theorem pullbackState_compressHom_vectorState (K : Submodule ℂ H) [CompleteSpace K]
    (ψ : K) (hψ : ‖ψ‖ = 1) :
    (compressHom K).pullbackState (vectorState ψ hψ) =
      vectorState (ψ : H) (by simpa using hψ) := by
  ext T
  have hψ' : ‖(ψ : H)‖ = 1 := by simpa using hψ
  rw [OrderUnitHom.pullbackState_apply, vectorState_apply, inner_compressHom_apply,
    vectorState_apply (ψ : H) hψ']

/-- Compression morphism `BoundedSelfAdjoint K₂ → BoundedSelfAdjoint K₁` for nested closed
subspaces `K₁ ≤ K₂` of `H`. -/
noncomputable def compressNestedHom {K₁ K₂ : Submodule ℂ H} [CompleteSpace K₁] [CompleteSpace K₂]
    (h : K₁ ≤ K₂) : OrderUnitHom (BoundedSelfAdjoint K₂) (BoundedSelfAdjoint K₁) :=
  OrderUnitHom.ofMapNonneg
    { toFun S := ⟨ContinuousLinearMap.adjoint
            (LinearMap.mkContinuous (Submodule.inclusion h) 1 (fun x ↦ by simp)) ∘L
          S.toContinuousLinearMap ∘L
          LinearMap.mkContinuous (Submodule.inclusion h) 1 (fun x ↦ by simp),
        S.isSelfAdjoint.adjoint_conj _⟩
      map_add' S₁ S₂ := BoundedSelfAdjoint.ext (by
        simp [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add])
      map_smul' r S := BoundedSelfAdjoint.ext (by
        simp [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, Complex.coe_smul]) }
    (BoundedSelfAdjoint.ext (by
      change ContinuousLinearMap.adjoint (nestedInclusionL h) ∘L ContinuousLinearMap.id ℂ K₂ ∘L
        nestedInclusionL h = ContinuousLinearMap.id ℂ K₁
      rw [ContinuousLinearMap.id_comp]
      exact adjoint_nestedInclusionL_comp_nestedInclusionL h))
    (fun S hS ↦ BoundedSelfAdjoint.nonneg_iff.mpr fun ψ ↦ by
      change 0 ≤ (⟪ψ, (ContinuousLinearMap.adjoint (nestedInclusionL h) ∘L
        S.toContinuousLinearMap ∘L nestedInclusionL h) ψ⟫_ℂ).re
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right]
      exact (BoundedSelfAdjoint.nonneg_iff.mp hS) (nestedInclusionL h ψ))

omit [CompleteSpace H] in
/-- Matrix elements of `compressNestedHom h S` agree with those of `S` along `Submodule.inclusion`.
-/
theorem inner_compressNestedHom_apply {K₁ K₂ : Submodule ℂ H} [CompleteSpace K₁] [CompleteSpace K₂]
    (h : K₁ ≤ K₂) (S : BoundedSelfAdjoint K₂) (φ ψ : K₁) :
    ⟪φ, (compressNestedHom h S).toContinuousLinearMap ψ⟫_ℂ =
      ⟪Submodule.inclusion h φ, S.toContinuousLinearMap (Submodule.inclusion h ψ)⟫_ℂ := by
  change ⟪φ, (ContinuousLinearMap.adjoint (nestedInclusionL h) ∘L S.toContinuousLinearMap ∘L
    nestedInclusionL h) ψ⟫_ℂ = _
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  rfl

omit [CompleteSpace H] in
/-- Reflexivity `compressNestedHom (le_refl K) = id`. -/
@[simp]
theorem compressNestedHom_refl (K : Submodule ℂ H) [CompleteSpace K] :
    compressNestedHom (le_refl K) = OrderUnitHom.id (BoundedSelfAdjoint K) := by
  refine OrderUnitHom.ext fun S ↦ BoundedSelfAdjoint.ext ?_
  have hincl : nestedInclusionL (le_refl K) = ContinuousLinearMap.id ℂ K := by
    ext x
    rfl
  change ContinuousLinearMap.adjoint (nestedInclusionL (le_refl K)) ∘L S.toContinuousLinearMap ∘L
    nestedInclusionL (le_refl K) = S.toContinuousLinearMap
  rw [hincl, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id]

omit [CompleteSpace H] in
/-- Transitivity of `compressNestedHom` along `K₁ ≤ K₂ ≤ K₃`. -/
theorem compressNestedHom_trans {K₁ K₂ K₃ : Submodule ℂ H} [CompleteSpace K₁] [CompleteSpace K₂]
    [CompleteSpace K₃] (h₁₂ : K₁ ≤ K₂) (h₂₃ : K₂ ≤ K₃) :
    (compressNestedHom h₁₂).comp (compressNestedHom h₂₃) = compressNestedHom (h₁₂.trans h₂₃) := by
  refine OrderUnitHom.ext fun S ↦ BoundedSelfAdjoint.ext ?_
  have hincl : nestedInclusionL h₂₃ ∘L nestedInclusionL h₁₂ = nestedInclusionL (h₁₂.trans h₂₃) := by
    ext x
    rfl
  have hadj : ContinuousLinearMap.adjoint (nestedInclusionL h₁₂) ∘L
      ContinuousLinearMap.adjoint (nestedInclusionL h₂₃) =
      ContinuousLinearMap.adjoint (nestedInclusionL (h₁₂.trans h₂₃)) := by
    rw [← ContinuousLinearMap.adjoint_comp, hincl]
  change ContinuousLinearMap.adjoint (nestedInclusionL h₁₂) ∘L
      (ContinuousLinearMap.adjoint (nestedInclusionL h₂₃) ∘L S.toContinuousLinearMap ∘L
        nestedInclusionL h₂₃) ∘L nestedInclusionL h₁₂ =
    ContinuousLinearMap.adjoint (nestedInclusionL (h₁₂.trans h₂₃)) ∘L S.toContinuousLinearMap ∘L
      nestedInclusionL (h₁₂.trans h₂₃)
  calc
    ContinuousLinearMap.adjoint (nestedInclusionL h₁₂) ∘L
        (ContinuousLinearMap.adjoint (nestedInclusionL h₂₃) ∘L S.toContinuousLinearMap ∘L
          nestedInclusionL h₂₃) ∘L nestedInclusionL h₁₂
      = (ContinuousLinearMap.adjoint (nestedInclusionL h₁₂) ∘L
          ContinuousLinearMap.adjoint (nestedInclusionL h₂₃)) ∘L S.toContinuousLinearMap ∘L
          (nestedInclusionL h₂₃ ∘L nestedInclusionL h₁₂) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = ContinuousLinearMap.adjoint (nestedInclusionL (h₁₂.trans h₂₃)) ∘L
          S.toContinuousLinearMap ∘L nestedInclusionL (h₁₂.trans h₂₃) := by
          rw [hadj, hincl]

/-- Functoriality of subspace compression: compressing from `H` to `K₂` and then from `K₂` to `K₁`
agrees with compressing directly from `H` to `K₁`. -/
theorem compressNestedHom_comp_compressHom {K₁ K₂ : Submodule ℂ H} [CompleteSpace K₁]
    [CompleteSpace K₂] (h : K₁ ≤ K₂) :
    (compressNestedHom h).comp (compressHom K₂) = compressHom K₁ := by
  refine OrderUnitHom.ext fun T ↦ BoundedSelfAdjoint.ext ?_
  have hadj : ContinuousLinearMap.adjoint (nestedInclusionL h) ∘L
      ContinuousLinearMap.adjoint K₂.subtypeL = ContinuousLinearMap.adjoint K₁.subtypeL := by
    rw [← ContinuousLinearMap.adjoint_comp, subtypeL_comp_nestedInclusionL]
  change ContinuousLinearMap.adjoint (nestedInclusionL h) ∘L
      (ContinuousLinearMap.adjoint K₂.subtypeL ∘L T.toContinuousLinearMap ∘L K₂.subtypeL) ∘L
        nestedInclusionL h =
    ContinuousLinearMap.adjoint K₁.subtypeL ∘L T.toContinuousLinearMap ∘L K₁.subtypeL
  calc
    ContinuousLinearMap.adjoint (nestedInclusionL h) ∘L
        (ContinuousLinearMap.adjoint K₂.subtypeL ∘L T.toContinuousLinearMap ∘L K₂.subtypeL) ∘L
          nestedInclusionL h
      = (ContinuousLinearMap.adjoint (nestedInclusionL h) ∘L
          ContinuousLinearMap.adjoint K₂.subtypeL) ∘L T.toContinuousLinearMap ∘L
          (K₂.subtypeL ∘L nestedInclusionL h) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = ContinuousLinearMap.adjoint K₁.subtypeL ∘L T.toContinuousLinearMap ∘L K₁.subtypeL := by
          rw [hadj, subtypeL_comp_nestedInclusionL]

end VectorStatesAndCompressions

/-! ### Unitary conjugation actions and general extended Lipschitz seminorms -/

section UnitaryConjugation

variable {G H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Order-unit endomorphism `T ↦ U g ∘L T ∘L (U g).adjoint` of `BoundedSelfAdjoint H` associated to
a family of coisometric operators `U : G → H →L[ℂ] H`. -/
noncomputable def conjOrderUnitHom (U : G → H →L[ℂ] H)
    (hU : ∀ g : G, U g ∘L ContinuousLinearMap.adjoint (U g) = ContinuousLinearMap.id ℂ H)
    (g : G) : OrderUnitHom (BoundedSelfAdjoint H) (BoundedSelfAdjoint H) :=
  OrderUnitHom.ofMapNonneg
    { toFun T := ⟨U g ∘L T.toContinuousLinearMap ∘L ContinuousLinearMap.adjoint (U g),
        T.isSelfAdjoint.conj_adjoint (U g)⟩
      map_add' S T := BoundedSelfAdjoint.ext (by
        simp [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add])
      map_smul' r T := BoundedSelfAdjoint.ext (by
        simp [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, Complex.coe_smul]) }
    (BoundedSelfAdjoint.ext (by
      change U g ∘L ContinuousLinearMap.id ℂ H ∘L ContinuousLinearMap.adjoint (U g) =
        ContinuousLinearMap.id ℂ H
      rw [ContinuousLinearMap.id_comp, hU g]))
    (fun T hT ↦ BoundedSelfAdjoint.nonneg_iff.mpr fun ψ ↦ by
      change 0 ≤ (⟪ψ, (U g ∘L T.toContinuousLinearMap ∘L
        ContinuousLinearMap.adjoint (U g)) ψ⟫_ℂ).re
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_left]
      exact (BoundedSelfAdjoint.nonneg_iff.mp hT) (ContinuousLinearMap.adjoint (U g) ψ))

/-- Definitional formula for `conjOrderUnitHom U hU g T`. -/
theorem conjOrderUnitHom_def (U : G → H →L[ℂ] H)
    (hU : ∀ g : G, U g ∘L ContinuousLinearMap.adjoint (U g) = ContinuousLinearMap.id ℂ H)
    (g : G) (T : BoundedSelfAdjoint H) :
    (conjOrderUnitHom U hU g T).toContinuousLinearMap =
      U g ∘L T.toContinuousLinearMap ∘L ContinuousLinearMap.adjoint (U g) := by
  rfl

@[simp, grind =]
theorem toContinuousLinearMap_conjOrderUnitHom (U : G → H →L[ℂ] H)
    (hU : ∀ g : G, U g ∘L ContinuousLinearMap.adjoint (U g) = ContinuousLinearMap.id ℂ H)
    (g : G) (T : BoundedSelfAdjoint H) :
    (conjOrderUnitHom U hU g T).toContinuousLinearMap =
      U g ∘L T.toContinuousLinearMap ∘L ContinuousLinearMap.adjoint (U g) := by
  rfl

/-- Identity action law `conjOrderUnitHom U hU 1 = id` when `U 1 = id`. -/
theorem conjOrderUnitHom_one [One G] (U : G → H →L[ℂ] H)
    (hU : ∀ g : G, U g ∘L ContinuousLinearMap.adjoint (U g) = ContinuousLinearMap.id ℂ H)
    (h1 : U 1 = ContinuousLinearMap.id ℂ H) :
    conjOrderUnitHom U hU 1 = OrderUnitHom.id (BoundedSelfAdjoint H) := by
  refine OrderUnitHom.ext fun T ↦ BoundedSelfAdjoint.ext ?_
  simp [h1, ContinuousLinearMap.adjoint_id]

/-- Multiplicativity `conjOrderUnitHom U hU (g * h) = (conjOrderUnitHom U hU g).comp ...` when
`U (g * h) = U g ∘L U h`. -/
theorem conjOrderUnitHom_mul [Mul G] (U : G → H →L[ℂ] H)
    (hU : ∀ g : G, U g ∘L ContinuousLinearMap.adjoint (U g) = ContinuousLinearMap.id ℂ H)
    (hmul : ∀ g h : G, U (g * h) = U g ∘L U h) (g h : G) :
    conjOrderUnitHom U hU (g * h) =
      (conjOrderUnitHom U hU g).comp (conjOrderUnitHom U hU h) := by
  refine OrderUnitHom.ext fun T ↦ BoundedSelfAdjoint.ext ?_
  simp [hmul g h, ContinuousLinearMap.comp_assoc]

/-- Unitary conjugation preserves the operator norm on `BoundedSelfAdjoint H`. -/
theorem norm_conjOrderUnitHom (U : G → H →L[ℂ] H)
    (hU : ∀ g : G, U g ∘L ContinuousLinearMap.adjoint (U g) = ContinuousLinearMap.id ℂ H)
    (hU' : ∀ g : G, ContinuousLinearMap.adjoint (U g) ∘L U g = ContinuousLinearMap.id ℂ H)
    (g : G) (T : BoundedSelfAdjoint H) :
    ‖conjOrderUnitHom U hU g T‖ = ‖T‖ := by
  refine le_antisymm ((conjOrderUnitHom U hU g).norm_map_le T) ?_
  let Uinv : G → H →L[ℂ] H := fun x ↦ ContinuousLinearMap.adjoint (U x)
  have hUinv : ∀ x : G, Uinv x ∘L ContinuousLinearMap.adjoint (Uinv x) =
      ContinuousLinearMap.id ℂ H := by
    intro x
    simpa [Uinv] using hU' x
  have hleft : conjOrderUnitHom Uinv hUinv g (conjOrderUnitHom U hU g T) = T := by
    refine BoundedSelfAdjoint.ext ?_
    calc
      Uinv g ∘L (U g ∘L T.toContinuousLinearMap ∘L ContinuousLinearMap.adjoint (U g)) ∘L
          ContinuousLinearMap.adjoint (Uinv g)
        = (ContinuousLinearMap.adjoint (U g) ∘L U g) ∘L T.toContinuousLinearMap ∘L
            (ContinuousLinearMap.adjoint (U g) ∘L U g) := by
            simp only [Uinv, ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]
      _ = T.toContinuousLinearMap := by
            rw [hU' g, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  simpa [hleft] using (conjOrderUnitHom Uinv hUinv g).norm_map_le (conjOrderUnitHom U hU g T)

end UnitaryConjugation

section ActionLipENorm

variable {G E F : Type*} [MetricSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Extended Lipschitz seminorm in `ℝ≥0∞` associated to an action `α : G → E →L[ℝ] E` on a real
normed space `E`, defined as `⨆ x, ⨆ y, ⨆ (_ : x ≠ y), ENNReal.ofReal (‖α x T - α y T‖ / dist x y)`.
-/
noncomputable def actionLipENorm (α : G → E →L[ℝ] E) (T : E) : ℝ≥0∞ :=
  ⨆ (x : G) (y : G) (_ : x ≠ y), ENNReal.ofReal (‖α x T - α y T‖ / dist x y)

/-- Definitional unfolding of `actionLipENorm`. -/
theorem actionLipENorm_def (α : G → E →L[ℝ] E) (T : E) :
    actionLipENorm α T =
      ⨆ (x : G) (y : G) (_ : x ≠ y), ENNReal.ofReal (‖α x T - α y T‖ / dist x y) := by
  rfl

/-- `actionLipENorm` vanishes at `0`. -/
@[simp]
theorem actionLipENorm_zero (α : G → E →L[ℝ] E) : actionLipENorm α 0 = 0 := by
  simp [actionLipENorm_def]

/-- Symmetry of `actionLipENorm` under negation. -/
@[simp]
theorem actionLipENorm_neg (α : G → E →L[ℝ] E) (T : E) :
    actionLipENorm α (-T) = actionLipENorm α T := by
  simp only [actionLipENorm_def, map_neg, neg_sub_neg, norm_sub_rev]

/-- Subadditivity of `actionLipENorm`. -/
theorem actionLipENorm_add_le (α : G → E →L[ℝ] E) (S T : E) :
    actionLipENorm α (S + T) ≤ actionLipENorm α S + actionLipENorm α T := by
  rw [actionLipENorm_def]
  refine iSup₂_le fun x y ↦ iSup_le fun hxy ↦ ?_
  have hd : 0 ≤ dist x y := dist_nonneg
  have hsub : α x (S + T) - α y (S + T) = (α x S - α y S) + (α x T - α y T) := by
    simp [add_sub_add_comm]
  have hle : ‖α x (S + T) - α y (S + T)‖ / dist x y ≤
      ‖α x S - α y S‖ / dist x y + ‖α x T - α y T‖ / dist x y := by
    rw [hsub, ← add_div]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) hd
  have h1 : ENNReal.ofReal (‖α x S - α y S‖ / dist x y) ≤ actionLipENorm α S :=
    le_iSup₂_of_le x y (le_iSup_of_le hxy le_rfl)
  have h2 : ENNReal.ofReal (‖α x T - α y T‖ / dist x y) ≤ actionLipENorm α T :=
    le_iSup₂_of_le x y (le_iSup_of_le hxy le_rfl)
  calc
    ENNReal.ofReal (‖α x (S + T) - α y (S + T)‖ / dist x y)
      ≤ ENNReal.ofReal (‖α x S - α y S‖ / dist x y + ‖α x T - α y T‖ / dist x y) :=
        ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal (‖α x S - α y S‖ / dist x y) +
          ENNReal.ofReal (‖α x T - α y T‖ / dist x y) :=
        ENNReal.ofReal_add (div_nonneg (norm_nonneg _) hd) (div_nonneg (norm_nonneg _) hd)
    _ ≤ actionLipENorm α S + actionLipENorm α T := add_le_add h1 h2

/-- Absolute real homogeneity of `actionLipENorm`. -/
theorem actionLipENorm_smul (α : G → E →L[ℝ] E) (r : ℝ) (T : E) :
    actionLipENorm α (r • T) = ENNReal.ofReal |r| * actionLipENorm α T := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [actionLipENorm_def, actionLipENorm_def]
    simp_rw [ENNReal.mul_iSup]
    refine iSup_congr fun x ↦ iSup_congr fun y ↦ iSup_congr fun _ ↦ ?_
    rw [map_smul, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_div_assoc,
      ENNReal.ofReal_mul (abs_nonneg r)]

/-- Pointwise Lipschitz difference bound when `actionLipENorm α T < ⊤`. -/
theorem norm_action_sub_le_of_actionLipENorm_lt_top {α : G → E →L[ℝ] E} {T : E}
    (hT : actionLipENorm α T < ⊤) (x y : G) :
    ‖α x T - α y T‖ ≤ (actionLipENorm α T).toReal * dist x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hd : 0 < dist x y := dist_pos.mpr hxy
    have hle : ENNReal.ofReal (‖α x T - α y T‖ / dist x y) ≤ actionLipENorm α T :=
      le_iSup₂_of_le x y (le_iSup_of_le hxy le_rfl)
    have hreal : ‖α x T - α y T‖ / dist x y ≤ (actionLipENorm α T).toReal := by
      rw [← ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) hd.le)]
      exact ENNReal.toReal_mono hT.ne hle
    exact (div_le_iff₀ hd).mp hreal

/-- Vanishing of `actionLipENorm α T` is equivalent to constancy of the orbit `x ↦ α x T`. -/
theorem actionLipENorm_eq_zero_iff_forall_eq (α : G → E →L[ℝ] E) (T : E) :
    actionLipENorm α T = 0 ↔ ∀ x y : G, α x T = α y T := by
  rw [actionLipENorm_def]
  simp only [ENNReal.iSup_eq_zero, ENNReal.ofReal_eq_zero]
  constructor
  · intro h x y
    rcases eq_or_ne x y with rfl | hxy
    · rfl
    · have hle := h x y hxy
      have h0 : ‖α x T - α y T‖ ≤ 0 :=
        ((div_nonpos_iff.mp hle).resolve_left
          (not_and_of_not_right _ (dist_pos.mpr hxy).not_ge)).1
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  · intro h x y _
    rw [h x y, sub_self, norm_zero, zero_div]

/-- Contractivity of `actionLipENorm` under an equivariant contractive linear map. -/
theorem actionLipENorm_map_le {α : G → E →L[ℝ] E} {β : G → F →L[ℝ] F} (φ : E →L[ℝ] F)
    (heq : ∀ g : G, ∀ S : E, β g (φ S) = φ (α g S)) (hnorm : ∀ S : E, ‖φ S‖ ≤ ‖S‖) (T : E) :
    actionLipENorm β (φ T) ≤ actionLipENorm α T := by
  rw [actionLipENorm_def]
  refine iSup₂_le fun x y ↦ iSup_le fun hxy ↦ ?_
  have hle : ‖β x (φ T) - β y (φ T)‖ / dist x y ≤ ‖α x T - α y T‖ / dist x y := by
    rw [heq x T, heq y T, ← map_sub]
    exact div_le_div_of_nonneg_right (hnorm _) dist_nonneg
  exact (ENNReal.ofReal_le_ofReal hle).trans (le_iSup₂_of_le x y (le_iSup_of_le hxy le_rfl))

/-- Invariance of `actionLipENorm α` under any isometric linear map commuting with `α`. -/
theorem actionLipENorm_comm_isometry_eq {α : G → E →L[ℝ] E} (γ : E →L[ℝ] E)
    (hcomm : ∀ g : G, ∀ S : E, α g (γ S) = γ (α g S)) (hiso : ∀ S : E, ‖γ S‖ = ‖S‖) (T : E) :
    actionLipENorm α (γ T) = actionLipENorm α T := by
  rw [actionLipENorm_def, actionLipENorm_def]
  refine iSup_congr fun x ↦ iSup_congr fun y ↦ iSup_congr fun _ ↦ ?_
  rw [hcomm x T, hcomm y T, ← map_sub, hiso]

end ActionLipENorm

section BiInvariantGroupActionLipENorm

variable {G E : Type*} [Group G] [MetricSpace G] [IsBiInvariantMetric G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [IsBiInvariantMetric G] in
/-- When `α 1 = id`, `actionLipENorm α T = 0` holds if and only if `T` is fixed by every `x ∈ G`. -/
theorem actionLipENorm_eq_zero_iff {α : G → E →L[ℝ] E} (h1 : α 1 = ContinuousLinearMap.id ℝ E)
    (T : E) :
    actionLipENorm α T = 0 ↔ ∀ x : G, α x T = T := by
  rw [actionLipENorm_eq_zero_iff_forall_eq]
  refine ⟨fun h x ↦ ?_, fun h x y ↦ by rw [h x, h y]⟩
  simpa [h1] using h x 1

omit [IsBiInvariantMetric G] in
/-- Bound `‖α x T - T‖ ≤ (actionLipENorm α T).toReal * dist 1 x` when `α 1 = id` and
`actionLipENorm α T < ⊤`. -/
theorem norm_action_sub_self_le_of_actionLipENorm_lt_top {α : G → E →L[ℝ] E}
    (h1 : α 1 = ContinuousLinearMap.id ℝ E) {T : E} (hT : actionLipENorm α T < ⊤) (x : G) :
    ‖α x T - T‖ ≤ (actionLipENorm α T).toReal * dist 1 x := by
  have h := norm_action_sub_le_of_actionLipENorm_lt_top hT x 1
  simpa [h1, dist_comm] using h

/-- Bound `‖α x⁻¹ T - T‖ ≤ (actionLipENorm α T).toReal * dist 1 x` on a bi-invariant metric group
when `α 1 = id` and `actionLipENorm α T < ⊤`. -/
theorem norm_action_inv_sub_self_le_of_actionLipENorm_lt_top {α : G → E →L[ℝ] E}
    (h1 : α 1 = ContinuousLinearMap.id ℝ E) {T : E} (hT : actionLipENorm α T < ⊤) (x : G) :
    ‖α x⁻¹ T - T‖ ≤ (actionLipENorm α T).toReal * dist 1 x := by
  simpa [dist_one_inv] using norm_action_sub_self_le_of_actionLipENorm_lt_top h1 hT x⁻¹

/-- Single-variable reduction of `actionLipENorm` for an isometric group action on a bi-invariant
metric group: `actionLipENorm α T = ⨆ (x : G) (_ : x ≠ 1), ENNReal.ofReal (‖α x T - T‖ / dist 1 x)`.
-/
theorem actionLipENorm_eq_biSup_ne_one {α : G → E →L[ℝ] E}
    (h1 : α 1 = ContinuousLinearMap.id ℝ E)
    (hmul : ∀ g h : G, α (g * h) = α g ∘L α h)
    (hiso : ∀ g : G, ∀ S : E, ‖α g S‖ = ‖S‖) (T : E) :
    actionLipENorm α T = ⨆ (x : G) (_ : x ≠ 1), ENNReal.ofReal (‖α x T - T‖ / dist 1 x) := by
  rw [actionLipENorm_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun x y ↦ iSup_le fun hxy ↦ ?_
    have hz : y⁻¹ * x ≠ 1 := fun heq ↦ hxy (inv_mul_eq_one.mp heq).symm
    have hdiff : α x T - α y T = α y (α (y⁻¹ * x) T - T) := by
      have hx : x = y * (y⁻¹ * x) := (mul_inv_cancel_left y x).symm
      conv_lhs => rw [hx, hmul y (y⁻¹ * x), ContinuousLinearMap.comp_apply]
      rw [map_sub]
    have hdist : dist x y = dist 1 (y⁻¹ * x) := by
      calc
        dist x y = dist y x := dist_comm x y
        _ = dist (y * 1) (y * (y⁻¹ * x)) := by rw [mul_one, mul_inv_cancel_left]
        _ = dist 1 (y⁻¹ * x) := IsBiInvariantMetric.dist_mul_left y 1 (y⁻¹ * x)
    rw [hdiff, hiso y, hdist]
    exact le_iSup₂_of_le (y⁻¹ * x) hz le_rfl
  · refine iSup₂_le fun x hx1 ↦ ?_
    have hterm : ENNReal.ofReal (‖α x T - T‖ / dist 1 x) =
        ENNReal.ofReal (‖α x T - α 1 T‖ / dist x 1) := by
      simp [h1, dist_comm]
    rw [hterm]
    exact le_iSup₂_of_le x 1 (le_iSup_of_le hx1 le_rfl)

/-- Translation invariance `actionLipENorm α (α g T) = actionLipENorm α T` on a bi-invariant
metric group whenever `α 1 = id` and `α (x * g) = α x ∘L α g`. -/
theorem actionLipENorm_action_eq {α : G → E →L[ℝ] E}
    (h1 : α 1 = ContinuousLinearMap.id ℝ E)
    (hmul : ∀ x g : G, α (x * g) = α x ∘L α g) (g : G) (T : E) :
    actionLipENorm α (α g T) = actionLipENorm α T := by
  have hle : ∀ h : G, ∀ S : E, actionLipENorm α (α h S) ≤ actionLipENorm α S := by
    intro h S
    rw [actionLipENorm_def]
    refine iSup₂_le fun x y ↦ iSup_le fun hxy ↦ ?_
    have hxy' : x * h ≠ y * h := fun heq ↦ hxy (mul_right_cancel heq)
    have hnum : α x (α h S) - α y (α h S) = α (x * h) S - α (y * h) S := by
      rw [hmul x h, hmul y h]
      rfl
    have hden : dist x y = dist (x * h) (y * h) :=
      (IsBiInvariantMetric.dist_mul_right h x y).symm
    rw [hnum, hden]
    exact le_iSup₂_of_le (x * h) (y * h) (le_iSup_of_le hxy' le_rfl)
  refine le_antisymm (hle g T) ?_
  have hinv : α g⁻¹ (α g T) = T := by
    rw [← ContinuousLinearMap.comp_apply, ← hmul g⁻¹ g, inv_mul_cancel, h1,
      ContinuousLinearMap.id_apply]
  simpa [hinv] using hle g⁻¹ (α g T)

end BiInvariantGroupActionLipENorm


end Papers.arxiv_2310_14733
