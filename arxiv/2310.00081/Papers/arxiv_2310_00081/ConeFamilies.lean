module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Welington de Oliveira, Valentina Sessa,
   David Sossa, "Computing critical angles between two convex cones", arXiv:2310.00081,
   https://arxiv.org/abs/2310.00081v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Conic.SymmetricKronecker
public import Papers.arxiv_2310_00081.JordanSpin
public import Papers.arxiv_2310_00081.JordanSymm
public import Papers.arxiv_2310_00081.LiscCones
public import Papers.arxiv_2310_00081.PolyhedralCones
public import Papers.arxiv_2310_00081.Stationarity

import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Ellipsoidal, Loewnerian, Nonnegative Symmetric, and Copositive Cones

This module formalizes the remaining LISC cone families and experimental cone constructions from
Sections 3 and 6 of Welington de Oliveira, Valentina Sessa, and David Sossa, *"Computing critical
angles between two convex cones"* (`arXiv:2310.00081v1`), in Lean with standard Lean axioms:

1. **Ellipsoidal cones (`ellipsoidalCone A hA`)**: `{(ξ, t) | √(ξᵀ A ξ) ≤ t}` for `A.PosDef`,
   LISC representation `(A^{-1/2} ξ, t)` on `JordanSpin m`, and nontriviality (Examples 2(b) and
   Section 6.2).
2. **Loewnerian cones (`loewnerianCone G`, `IsLoewnerianCone`)**: linear automorphic images
   `G(𝒫_n)`, LISC representation on `JordanSymm (Fin n)`, and nontriviality (Example 2(c)).
3. **Nonnegative symmetric matrices (`nonnegSymmCone`) and copositive bound (Section 6.3)**:
   column-major bijection `symmTriIdxEquiv`, exact 1-based index formula
   `symmTriIdxEquiv_one_based`, LISC map `nonnegSymmMap` and Hilbert adjoint
   `nonnegSymmMapAdjoint`, explicit `n = 3` matrix/adjoint formulas, `copositiveCone`,
   lower bound `Θ(𝒫_n, 𝒩_n) ≤ Θ(𝒞_n, 𝒞_n)`, exact `n = 2` maximal angle `3 * π / 4`, and
   intended-domain nontriviality/LISC witness on `(nonnegOrthant (Fin 5), schurCone 5)`.

## Main declarations

- `Papers.arxiv_2310_00081.ellipsoidalLift`,
  `Papers.arxiv_2310_00081.ellipsoidalCone`,
  `Papers.arxiv_2310_00081.ellipsoidalMap`,
  `Papers.arxiv_2310_00081.isLiscRep_ellipsoidalCone`.
- `Papers.arxiv_2310_00081.loewnerianCone`,
  `Papers.arxiv_2310_00081.IsLoewnerianCone`,
  `Papers.arxiv_2310_00081.isLiscRep_loewnerianCone`.
- `Papers.arxiv_2310_00081.nonnegSymmCone`,
  `Papers.arxiv_2310_00081.symmTriIdxEquiv`,
  `Papers.arxiv_2310_00081.symmTriIdxEquiv_one_based`,
  `Papers.arxiv_2310_00081.nonnegSymmMap`,
  `Papers.arxiv_2310_00081.isLiscRep_nonnegSymmCone`,
  `Papers.arxiv_2310_00081.nonnegSymmMapAdjoint`,
  `Papers.arxiv_2310_00081.nonnegSymmMap_and_adjoint_three`,
  `Papers.arxiv_2310_00081.copositiveCone`,
  `Papers.arxiv_2310_00081.maxAngle_psd_nonnegSymm_le_copositive`,
  `Papers.arxiv_2310_00081.maxAngle_psdCone_nonnegSymmCone_fin_two`,
  `Papers.arxiv_2310_00081.nonnegOrthant_schurCone_fin_five_witness`.

## Source correspondence

`main.tex`:
- Section 3, Examples 2(b) and 2(c) (lines 477–485) and Section 6.2 (lines 1173–1185):
  `ellipsoidalCone`, `ellipsoidalMap`, `isLiscRep_ellipsoidalCone`, `loewnerianCone`,
  `IsLoewnerianCone`, `isLiscRep_loewnerianCone`.
- Section 6.3 (`Critical angles between the SDP cone and the cone of nonnegative matrices`, lines
  1253–1290): `nonnegSymmCone`, `symmTriIdxEquiv`, `symmTriIdxEquiv_one_based`, `nonnegSymmMap`,
  `isLiscRep_nonnegSymmCone`, `nonnegSymmMapAdjoint`, `nonnegSymmMap_and_adjoint_three`,
  `copositiveCone`, `maxAngle_psd_nonnegSymm_le_copositive`.

## Formalization Notes

- In Section 6.3 (`arXiv:2310.00081v1`, line 1272), the 1-based row index formula is printed as
  `i_k := 2k - ℓ_k(ℓ_k - 1)/2`; at `n = 3, k = 1`, `ℓ_1 = 1` gives `2 > 1`, whereas the intended
  index `i_k = k - j_k(j_k - 1)/2` (`symmTriIdxEquiv_one_based`) yields `1 ≤ i_k ≤ j_k ≤ n` and
  matches the explicit `n = 3` matrix formula on line 1283.
-/

public section

open scoped InnerProductSpace BigOperators Matrix MatrixOrder

namespace Papers.arxiv_2310_00081

/-! ### 1. Ellipsoidal Cones (`Example 2(b)` & Section 6.2) -/

section EllipsoidalCones

/-- Linear map `(ξ, t) ↦ (R *ᵥ ξ, t)` on `WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)`. -/
noncomputable def ellipsoidalLift {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 (WithLp.toLp 2 (R *ᵥ z.fst.ofLp), z.snd)
      map_add' := fun z w ↦ (WithLp.equiv 2 _).injective (Prod.ext
        ((WithLp.equiv 2 _).injective (Matrix.mulVec_add R z.fst.ofLp w.fst.ofLp)) rfl)
      map_smul' := fun r z ↦ (WithLp.equiv 2 _).injective (Prod.ext
        ((WithLp.equiv 2 _).injective (Matrix.mulVec_smul R r z.fst.ofLp)) rfl) }

/-- Evaluation formula for `ellipsoidalLift`. -/
@[simp]
theorem ellipsoidalLift_apply {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) :
    ellipsoidalLift R z = WithLp.toLp 2 (WithLp.toLp 2 (R *ᵥ z.fst.ofLp), z.snd) := by rfl

/-- Ellipsoidal cone `{(ξ, t) | √(ξᵀ A ξ) ≤ t}` for a symmetric positive definite matrix `A`. -/
noncomputable def ellipsoidalCone {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (_hA : A.PosDef) :
    ProperCone ℝ (WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) :=
  (lorentzCone m).comap (ellipsoidalLift (CFC.sqrt A))

/-- Definitional unfolding of `ellipsoidalCone`. -/
theorem ellipsoidalCone_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef) :
    ellipsoidalCone A hA = (lorentzCone m).comap (ellipsoidalLift (CFC.sqrt A)) := by rfl

/-- Membership characterization `z ∈ ellipsoidalCone A hA ↔ √(z.1ᵀ A z.1) ≤ z.2`. -/
@[simp, grind =]
theorem mem_ellipsoidalCone_iff {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {hA : A.PosDef}
    {z : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)} :
    z ∈ ellipsoidalCone A hA ↔ Real.sqrt (z.fst.ofLp ⬝ᵥ (A *ᵥ z.fst.ofLp)) ≤ z.snd := by
  rw [ellipsoidalCone_def, ProperCone.mem_comap, mem_lorentzCone_iff]
  let R := CFC.sqrt A
  have hR : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian.eq]
  have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hnorm_sq : ‖WithLp.toLp 2 (R *ᵥ z.fst.ofLp)‖ ^ 2 = z.fst.ofLp ⬝ᵥ (A *ᵥ z.fst.ofLp) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hdot : ∑ i, (R *ᵥ z.fst.ofLp) i ^ 2 = (R *ᵥ z.fst.ofLp) ⬝ᵥ (R *ᵥ z.fst.ofLp) := by
      simp [dotProduct, sq]
    change ∑ i, (R *ᵥ z.fst.ofLp) i ^ 2 = _
    rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hR, Matrix.mulVec_mulVec, hRR,
      dotProduct_comm]
  have hnorm : ‖WithLp.toLp 2 (R *ᵥ z.fst.ofLp)‖ = Real.sqrt (z.fst.ofLp ⬝ᵥ (A *ᵥ z.fst.ofLp)) := by
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  change ‖WithLp.toLp 2 (R *ᵥ z.fst.ofLp)‖ ≤ z.snd ↔ _
  rw [hnorm]

/-- Linear map `G(ξ, t) = (A^{-1/2} ξ, t)` from `JordanSpin m` representing `ellipsoidalCone A hA`.
-/
noncomputable def ellipsoidalMap {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    JordanSpin m →ₗ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) where
  toFun x := WithLp.toLp 2 (WithLp.toLp 2 ((CFC.sqrt A)⁻¹ *ᵥ x.vec.ofLp), x.scalar)
  map_add' x y := (WithLp.equiv 2 _).injective (Prod.ext
    ((WithLp.equiv 2 _).injective (Matrix.mulVec_add (CFC.sqrt A)⁻¹ x.vec.ofLp y.vec.ofLp)) rfl)
  map_smul' r x := (WithLp.equiv 2 _).injective (Prod.ext
    ((WithLp.equiv 2 _).injective (Matrix.mulVec_smul (CFC.sqrt A)⁻¹ r x.vec.ofLp)) rfl)

/-- Evaluation formula for `ellipsoidalMap`. -/
@[simp]
theorem ellipsoidalMap_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (x : JordanSpin m) :
    ellipsoidalMap A x = WithLp.toLp 2 (WithLp.toLp 2 ((CFC.sqrt A)⁻¹ *ᵥ x.vec.ofLp), x.scalar) :=
  by rfl

private lemma cfcSqrt_det_ne_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A).det ≠ 0 := by
  intro h0; have hpos := hA.det_pos
  rw [← CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, Matrix.det_mul, h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- `ellipsoidalMap A` is bijective whenever `A` is positive definite. -/
theorem ellipsoidalMap_bijective {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    Function.Bijective (ellipsoidalMap A) := by
  let R := CFC.sqrt A
  have hunit : IsUnit R.det := isUnit_iff_ne_zero.mpr (cfcSqrt_det_ne_zero hA)
  have hL : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hunit
  have hR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hunit
  refine ⟨fun x y hxy ↦ ?_, fun z ↦ ⟨JordanSpin.mkVecScalar (WithLp.toLp 2 (R *ᵥ z.fst.ofLp))
      z.snd, ?_⟩⟩
  · refine JordanSpin.ext_vec_scalar ((WithLp.equiv 2 _).injective ?_)
      (by simpa [ellipsoidalMap_apply] using congrArg Prod.snd (congrArg WithLp.ofLp hxy))
    have hf := congrArg (fun w : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) ↦ R *ᵥ w.fst.ofLp) hxy
    change R *ᵥ ((R⁻¹ *ᵥ x.vec.ofLp)) = R *ᵥ ((R⁻¹ *ᵥ y.vec.ofLp)) at hf
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hL, Matrix.one_mulVec, Matrix.one_mulVec] at hf
  · refine (WithLp.equiv 2 _).injective (Prod.ext ((WithLp.equiv 2 _).injective ?_) rfl)
    change R⁻¹ *ᵥ (R *ᵥ z.fst.ofLp) = z.fst.ofLp
    rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]

/-- The image of `symmetricCone (JordanSpin m)` under `ellipsoidalMap A` is
`ellipsoidalCone A hA`. -/
theorem ellipsoidalMap_image_symmetricCone {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    ellipsoidalMap A '' (symmetricCone (JordanSpin m) : Set (JordanSpin m)) =
      (ellipsoidalCone A hA : Set (WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ))) := by
  let R := CFC.sqrt A
  have hunit : IsUnit R.det := isUnit_iff_ne_zero.mpr (cfcSqrt_det_ne_zero hA)
  have hL : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hunit
  have hR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hunit
  ext z; simp only [Set.mem_image, SetLike.mem_coe, mem_symmetricCone_jordanSpin_iff]
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rw [ellipsoidalCone_def, ProperCone.mem_comap, mem_lorentzCone_iff]
    change ‖WithLp.toLp 2 (R *ᵥ (R⁻¹ *ᵥ x.vec.ofLp))‖ ≤ x.scalar
    rwa [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec, WithLp.toLp_ofLp]
  · refine ⟨JordanSpin.mkVecScalar (WithLp.toLp 2 (R *ᵥ z.fst.ofLp)) z.snd, ?_, ?_⟩
    · rw [ellipsoidalCone_def, ProperCone.mem_comap, mem_lorentzCone_iff] at hz; exact hz
    · refine (WithLp.equiv 2 _).injective (Prod.ext ((WithLp.equiv 2 _).injective ?_) rfl)
      change R⁻¹ *ᵥ (R *ᵥ z.fst.ofLp) = z.fst.ofLp
      rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]

/-- Canonical LISC representation of `ellipsoidalCone A hA` on `JordanSpin m`. -/
theorem isLiscRep_ellipsoidalCone {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    IsLiscRep (ellipsoidalMap A) (ellipsoidalCone A hA) :=
  ⟨ellipsoidalMap_image_symmetricCone hA,
    fun _ hc h0 ↦ hc.ne_zero ((ellipsoidalMap_bijective hA).1 (h0.trans (map_zero _).symm)),
    (isSalient_lorentzCone m).comap_of_injective fun z w hzw ↦ by
      let R := CFC.sqrt A
      have hunit : IsUnit R.det := isUnit_iff_ne_zero.mpr (cfcSqrt_det_ne_zero hA)
      have hinv := congrArg (fun q : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) ↦
        R⁻¹ *ᵥ q.fst.ofLp) hzw
      change R⁻¹ *ᵥ (R *ᵥ z.fst.ofLp) = R⁻¹ *ᵥ (R *ᵥ w.fst.ofLp) at hinv
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R hunit,
        Matrix.one_mulVec, Matrix.one_mulVec] at hinv
      exact (WithLp.equiv 2 _).injective (Prod.ext ((WithLp.equiv 2 _).injective hinv)
        (by simpa [ellipsoidalLift_apply] using congrArg Prod.snd (congrArg WithLp.ofLp hzw)))⟩

/-- `ellipsoidalCone A hA` is a LISC cone whenever `A` is positive definite. -/
theorem isLiscCone_ellipsoidalCone {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    IsLiscCone (ellipsoidalCone A hA) := (isLiscRep_ellipsoidalCone hA).isLiscCone

/-- `ellipsoidalCone A hA` is a nontrivial closed convex cone for every `m : ℕ`. -/
theorem isNontrivialCone_ellipsoidalCone {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    IsNontrivialCone (ellipsoidalCone A hA) := by
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have hmem : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin m)), (1 : ℝ)) ∈
        ellipsoidalCone A hA := by simp
    rw [hbot, ClosedSubmodule.mem_bot] at hmem
    have h0 := congrArg (fun z : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) ↦ z.snd) hmem; simp at h0
  · have hmem : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin m)), (-1 : ℝ)) ∈
        (⊤ : ProperCone ℝ _) := trivial
    rw [← htop, mem_ellipsoidalCone_iff] at hmem; simp at hmem; linarith

end EllipsoidalCones

/-! ### 2. Loewnerian Cones (`Example 2(c)`) -/

section LoewnerianCones

/-- Loewnerian cone `G(𝒫_n)` associated to `G : SymmFrobenius (Fin n) ≃ₗ[ℝ] SymmFrobenius (Fin n)`.
-/
noncomputable def loewnerianCone {n : ℕ}
    (G : Matrix.SymmFrobenius (Fin n) ≃ₗ[ℝ] Matrix.SymmFrobenius (Fin n)) :
    ProperCone ℝ (Matrix.SymmFrobenius (Fin n)) :=
  (ProperCone.psdCone (Fin n)).comap G.symm.toLinearMap.toContinuousLinearMap

/-- Definitional unfolding of `loewnerianCone`. -/
theorem loewnerianCone_def {n : ℕ}
    (G : Matrix.SymmFrobenius (Fin n) ≃ₗ[ℝ] Matrix.SymmFrobenius (Fin n)) :
    loewnerianCone G =
      (ProperCone.psdCone (Fin n)).comap G.symm.toLinearMap.toContinuousLinearMap := by rfl

/-- Membership characterization for `loewnerianCone G`. -/
@[simp, grind =]
theorem mem_loewnerianCone_iff {n : ℕ}
    {G : Matrix.SymmFrobenius (Fin n) ≃ₗ[ℝ] Matrix.SymmFrobenius (Fin n)}
    {Y : Matrix.SymmFrobenius (Fin n)} :
    Y ∈ loewnerianCone G ↔ G.symm Y ∈ ProperCone.psdCone (Fin n) := by rfl

/-- Carrier image identity `(loewnerianCone G : Set _) = G '' (ProperCone.psdCone (Fin n) : Set _)`.
-/
theorem coe_loewnerianCone {n : ℕ}
    (G : Matrix.SymmFrobenius (Fin n) ≃ₗ[ℝ] Matrix.SymmFrobenius (Fin n)) :
    (loewnerianCone G : Set (Matrix.SymmFrobenius (Fin n))) =
      G '' (ProperCone.psdCone (Fin n) : Set (Matrix.SymmFrobenius (Fin n))) := by
  ext Y; simp only [SetLike.mem_coe, mem_loewnerianCone_iff, Set.mem_image]
  exact ⟨fun h ↦ ⟨G.symm Y, h, G.apply_symm_apply Y⟩,
    fun ⟨X, hX, hXY⟩ ↦ hXY ▸ by simpa using hX⟩

/-- A proper cone `P` in `SymmFrobenius (Fin n)` is **Loewnerian** if `P = G(𝒫_n)`. -/
def IsLoewnerianCone {n : ℕ} (P : ProperCone ℝ (Matrix.SymmFrobenius (Fin n))) : Prop :=
  ∃ G : Matrix.SymmFrobenius (Fin n) ≃ₗ[ℝ] Matrix.SymmFrobenius (Fin n),
    (P : Set _) = G '' (ProperCone.psdCone (Fin n) : Set _)

/-- Definitional unfolding of `IsLoewnerianCone`. -/
theorem isLoewnerianCone_def {n : ℕ} (P : ProperCone ℝ (Matrix.SymmFrobenius (Fin n))) :
    IsLoewnerianCone P = ∃ G : Matrix.SymmFrobenius (Fin n) ≃ₗ[ℝ] Matrix.SymmFrobenius (Fin n),
      (P : Set _) = G '' (ProperCone.psdCone (Fin n) : Set _) := by rfl

/-- Characterization of `IsLoewnerianCone`. -/
@[simp, grind =]
theorem isLoewnerianCone_iff {n : ℕ} {P : ProperCone ℝ (Matrix.SymmFrobenius (Fin n))} :
    IsLoewnerianCone P ↔ ∃ G : Matrix.SymmFrobenius (Fin n) ≃ₗ[ℝ] Matrix.SymmFrobenius (Fin n),
      (P : Set _) = G '' (ProperCone.psdCone (Fin n) : Set _) := by rfl

/-- Canonical LISC representation of `loewnerianCone G` on `JordanSymm (Fin n)`. -/
theorem isLiscRep_loewnerianCone {n : ℕ}
    (G : Matrix.SymmFrobenius (Fin n) ≃ₗ[ℝ] Matrix.SymmFrobenius (Fin n)) :
    IsLiscRep (G.toLinearMap.comp (JordanSymm.toSymmFrobeniusEquiv (Fin n)).toLinearMap)
      (loewnerianCone G) := by
  refine ⟨?_, fun _ hc h0 ↦ hc.ne_zero ?_,
    (ProperCone.isSalient_psdCone (Fin n)).comap_of_injective G.symm.injective⟩
  · rw [LinearMap.coe_comp, Set.image_comp, (JordanSymm.isLiscRep_psdCone (Fin n)).image_eq]
    exact (coe_loewnerianCone G).symm
  · exact (JordanSymm.toSymmFrobeniusEquiv (Fin n)).injective
      (G.injective (h0.trans (map_zero G).symm))

/-- Every Loewnerian cone is a LISC cone. -/
theorem isLiscCone_of_isLoewnerianCone {n : ℕ}
    {P : ProperCone ℝ (Matrix.SymmFrobenius (Fin n))} (hP : IsLoewnerianCone P) :
    IsLiscCone P := by
  obtain ⟨G, hG⟩ := hP
  have heq : P = loewnerianCone G :=
    ProperCone.ext (Set.ext_iff.mp (hG.trans (coe_loewnerianCone G).symm))
  exact heq ▸ (isLiscRep_loewnerianCone G).isLiscCone

/-- For `n > 0`, `loewnerianCone G` is a nontrivial closed convex cone. -/
theorem isNontrivialCone_loewnerianCone {n : ℕ} (hn : 0 < n)
    (G : Matrix.SymmFrobenius (Fin n) ≃ₗ[ℝ] Matrix.SymmFrobenius (Fin n)) :
    IsNontrivialCone (loewnerianCone G) := by
  have hnt := isNontrivialCone_psdCone hn
  refine ⟨fun hbot ↦ hnt.ne_bot (ProperCone.ext fun X ↦ ?_),
    fun htop ↦ hnt.ne_top (ProperCone.ext fun X ↦ ?_)⟩
  · have h := congrArg (fun C : ProperCone ℝ (Matrix.SymmFrobenius (Fin n)) ↦ G X ∈ C) hbot
    simpa [ClosedSubmodule.mem_bot] using h
  · have h := congrArg (fun C : ProperCone ℝ (Matrix.SymmFrobenius (Fin n)) ↦ G X ∈ C) htop
    simpa using h

end LoewnerianCones

/-! ### 3. Nonnegative Symmetric Matrices, Copositive Cones, and Section 6.3 Bounds -/

section NonnegSymmAndCopositive

/-- Nonnegative symmetric matrix cone `𝒩_n = {B ∈ 𝒮^n | ∀ i j, 0 ≤ B_{ij}}`. -/
noncomputable def nonnegSymmCone (n : Type*) [Fintype n] :
    ProperCone ℝ (Matrix.SymmFrobenius n) where
  carrier := {B | ∀ i j, 0 ≤ B.toMatrix i j}
  add_mem' {A B} hA hB i j := by
    change 0 ≤ (A + B).toMatrix i j
    rw [map_add, Matrix.add_apply]; exact add_nonneg (hA i j) (hB i j)
  zero_mem' _ _ := le_rfl
  smul_mem' c {A} hA i j := by
    change 0 ≤ (c.1 • A).toMatrix i j
    rw [map_smul, Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg c.2 (hA i j)
  isClosed' := by
    rw [show {B : Matrix.SymmFrobenius n | ∀ i j, 0 ≤ B.toMatrix i j} =
      ⋂ p : n × n, {B | 0 ≤ B.toMatrix p.1 p.2} by ext; simp]
    exact isClosed_iInter fun p ↦ isClosed_le continuous_const
      (((continuous_apply p.2).comp (continuous_apply p.1)).comp
        Matrix.SymmFrobenius.continuous_toMatrix)

/-- Definitional carrier equality for `nonnegSymmCone n`. -/
theorem nonnegSymmCone_def (n : Type*) [Fintype n] :
    (nonnegSymmCone n : Set (Matrix.SymmFrobenius n)) = {B | ∀ i j, 0 ≤ B.toMatrix i j} := by rfl

/-- Membership characterization for `nonnegSymmCone n`. -/
@[simp, grind =]
theorem mem_nonnegSymmCone_iff {n : Type*} [Fintype n] {B : Matrix.SymmFrobenius n} :
    B ∈ nonnegSymmCone n ↔ ∀ i j, 0 ≤ B.toMatrix i j := by rfl

private def upperTriToFin (n : ℕ) (u : Matrix.UpperTriIdx n) : Fin (n * (n + 1) / 2) :=
  ⟨u.1.2.1 * (u.1.2.1 + 1) / 2 + u.1.1.1, by
    have hij := u.2; have hj := u.1.2.2
    have hstep : u.1.2.1 * (u.1.2.1 + 1) / 2 + (u.1.2.1 + 1) =
        (u.1.2.1 + 1) * (u.1.2.1 + 2) / 2 := by
      rw [← Nat.add_mul_div_left _ _ zero_lt_two]; congr 1; ring
    have h1 : u.1.2.1 + 1 ≤ n := by omega
    have h2 : u.1.2.1 + 2 ≤ n + 1 := by omega
    exact lt_of_lt_of_le (by omega) (Nat.div_le_div_right (Nat.mul_le_mul h1 h2))⟩

/-- Column-major bijection `Fin (n * (n + 1) / 2) ≃ Matrix.UpperTriIdx n`. -/
noncomputable def symmTriIdxEquiv (n : ℕ) : Fin (n * (n + 1) / 2) ≃ Matrix.UpperTriIdx n := by
  refine (Equiv.ofBijective (upperTriToFin n) ?_).symm
  refine (Fintype.bijective_iff_injective_and_card (upperTriToFin n)).mpr ⟨fun u v huv ↦ ?_, by
    rw [Matrix.card_upperTriIdx, Fintype.card_fin]⟩
  have heq : u.1.2.1 * (u.1.2.1 + 1) / 2 + u.1.1.1 = v.1.2.1 * (v.1.2.1 + 1) / 2 + v.1.1.1 :=
    congrArg Fin.val huv
  have hcol : ∀ a b : Matrix.UpperTriIdx n,
      a.1.2.1 * (a.1.2.1 + 1) / 2 + a.1.1.1 = b.1.2.1 * (b.1.2.1 + 1) / 2 + b.1.1.1 →
      a.1.2.1 ≤ b.1.2.1 → a.1.2.1 = b.1.2.1 := fun a b hab hle ↦ by
    by_contra hne
    have hstep : a.1.2.1 * (a.1.2.1 + 1) / 2 + (a.1.2.1 + 1) =
        (a.1.2.1 + 1) * (a.1.2.1 + 2) / 2 := by
      rw [← Nat.add_mul_div_left _ _ zero_lt_two]; congr 1; ring
    have h1 : a.1.2.1 + 1 ≤ b.1.2.1 := by omega
    have h2 : a.1.2.1 + 2 ≤ b.1.2.1 + 1 := by omega
    have hdiv := Nat.div_le_div_right (c := 2) (Nat.mul_le_mul h1 h2)
    have ha := a.2; omega
  have hj : u.1.2.1 = v.1.2.1 := by
    rcases le_total u.1.2.1 v.1.2.1 with h | h
    · exact hcol u v heq h
    · exact (hcol v u heq.symm h).symm
  have hi : u.1.1.1 = v.1.1.1 := by rw [hj] at heq; omega
  exact Subtype.ext (Prod.ext (Fin.ext hi) (Fin.ext hj))

private lemma symmTriIdxEquiv_symm_apply (n : ℕ) (u : Matrix.UpperTriIdx n) :
    (symmTriIdxEquiv n).symm u = upperTriToFin n u := rfl

/-- Corrected 1-based index formula `i₁ = k₁ - j₁ * (j₁ - 1) / 2` for `symmTriIdxEquiv`
(fixing `2k` to `k` in Section 6.3, line 1272). -/
theorem symmTriIdxEquiv_one_based {n : ℕ} (k : Fin (n * (n + 1) / 2)) :
    let u := symmTriIdxEquiv n k
    let k₁ := k.1 + 1; let i₁ := u.1.1.1 + 1; let j₁ := u.1.2.1 + 1
    i₁ = k₁ - j₁ * (j₁ - 1) / 2 ∧ j₁ * (j₁ - 1) / 2 < k₁ ∧ k₁ ≤ j₁ * (j₁ + 1) / 2 := by
  have hk := congrArg Fin.val (symmTriIdxEquiv_symm_apply n (symmTriIdxEquiv n k) ▸
    (symmTriIdxEquiv n).symm_apply_apply k)
  change (symmTriIdxEquiv n k).1.2.1 * ((symmTriIdxEquiv n k).1.2.1 + 1) / 2 +
    (symmTriIdxEquiv n k).1.1.1 = k.1 at hk
  have hle := (symmTriIdxEquiv n k).2
  have hstep : (symmTriIdxEquiv n k).1.2.1 * ((symmTriIdxEquiv n k).1.2.1 + 1) / 2 +
      ((symmTriIdxEquiv n k).1.2.1 + 1) =
      ((symmTriIdxEquiv n k).1.2.1 + 1) * ((symmTriIdxEquiv n k).1.2.1 + 2) / 2 := by
    rw [← Nat.add_mul_div_left _ _ zero_lt_two]; congr 1; ring
  have hcomm : ((symmTriIdxEquiv n k).1.2.1 + 1) * ((symmTriIdxEquiv n k).1.2.1 + 1 - 1) =
      (symmTriIdxEquiv n k).1.2.1 * ((symmTriIdxEquiv n k).1.2.1 + 1) := by
    rw [Nat.add_sub_cancel]; ring
  have hcomm2 : ((symmTriIdxEquiv n k).1.2.1 + 1) * ((symmTriIdxEquiv n k).1.2.1 + 1 + 1) =
      ((symmTriIdxEquiv n k).1.2.1 + 1) * ((symmTriIdxEquiv n k).1.2.1 + 2) := rfl
  dsimp only; rw [hcomm, hcomm2]; exact ⟨by omega, by omega, by omega⟩

/-- Linear map `H : DiagJordan (n * (n + 1) / 2) →ₗ[ℝ] SymmFrobenius (Fin n)` representing
`nonnegSymmCone (Fin n)`. -/
noncomputable def nonnegSymmMap (n : ℕ) :
    CommJordan.DiagJordan (n * (n + 1) / 2) →ₗ[ℝ] Matrix.SymmFrobenius (Fin n) :=
  polyhedralMap fun k ↦
    Matrix.SymmFrobenius.symmSingle (symmTriIdxEquiv n k).1.1 (symmTriIdxEquiv n k).1.2

/-- Definitional unfolding of `nonnegSymmMap`. -/
theorem nonnegSymmMap_def (n : ℕ) :
    nonnegSymmMap n = polyhedralMap fun k ↦
      Matrix.SymmFrobenius.symmSingle (symmTriIdxEquiv n k).1.1 (symmTriIdxEquiv n k).1.2 := by rfl

/-- Entry formula `(nonnegSymmMap n y).toMatrix a b = y_{symm (min a b, max a b)}`. -/
theorem nonnegSymmMap_toMatrix_apply (n : ℕ) (y : CommJordan.DiagJordan (n * (n + 1) / 2))
    (a b : Fin n) :
    (nonnegSymmMap n y).toMatrix a b =
      y.toLp ((symmTriIdxEquiv n).symm ⟨(min a b, max a b), min_le_max⟩) := by
  let u : Matrix.UpperTriIdx n := ⟨(min a b, max a b), min_le_max⟩
  let k₀ := (symmTriIdxEquiv n).symm u
  simp only [nonnegSymmMap, polyhedralMap_apply, map_sum, map_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k₀]
  · rw [(symmTriIdxEquiv n).apply_symm_apply u, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    split_ifs with h
    · simp [k₀, u]
    · exfalso; apply h
      rcases le_total a b with hab | hab
      · exact Or.inl ⟨(min_eq_left hab).symm, (max_eq_right hab).symm⟩
      · exact Or.inr ⟨(max_eq_left hab).symm, (min_eq_right hab).symm⟩
  · intro k _ hk
    have hu : symmTriIdxEquiv n k ≠ u :=
      fun h ↦ hk (h ▸ (symmTriIdxEquiv n).symm_apply_apply k).symm
    have hle := (symmTriIdxEquiv n k).2
    rw [Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    split_ifs with h
    · exfalso; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hu (Subtype.ext (Prod.ext (min_eq_left hle).symm (max_eq_right hle).symm))
      · exact hu (Subtype.ext (Prod.ext (min_eq_right hle).symm (max_eq_left hle).symm))
    · exact mul_zero _
  · intro hk; exact (hk (Finset.mem_univ k₀)).elim

/-- `nonnegSymmMap n` is bijective for every `n : ℕ`. -/
theorem nonnegSymmMap_bijective (n : ℕ) : Function.Bijective (nonnegSymmMap n) := by
  refine ⟨fun x y hxy ↦ CommJordan.DiagJordan.ext (by
      ext k; let u := symmTriIdxEquiv n k
      have h := congrArg (fun M : Matrix.SymmFrobenius (Fin n) ↦ M.toMatrix u.1.1 u.1.2) hxy
      rw [nonnegSymmMap_toMatrix_apply, nonnegSymmMap_toMatrix_apply] at h
      have hu : (symmTriIdxEquiv n).symm ⟨(min u.1.1 u.1.2, max u.1.1 u.1.2), min_le_max⟩ = k := by
        rw [Equiv.symm_apply_eq]; exact Subtype.ext (Prod.ext (min_eq_left u.2) (max_eq_right u.2))
      simpa only [hu] using h),
    fun X ↦ ⟨⟨WithLp.toLp 2 fun k ↦
      X.toMatrix (symmTriIdxEquiv n k).1.1 (symmTriIdxEquiv n k).1.2⟩,
      Matrix.SymmFrobenius.toMatrix_injective <| Matrix.ext fun a b ↦ by
        rw [nonnegSymmMap_toMatrix_apply]
        let u : Matrix.UpperTriIdx n := ⟨(min a b, max a b), min_le_max⟩
        change X.toMatrix (symmTriIdxEquiv n ((symmTriIdxEquiv n).symm u)).1.1
          (symmTriIdxEquiv n ((symmTriIdxEquiv n).symm u)).1.2 = X.toMatrix a b
        rw [(symmTriIdxEquiv n).apply_symm_apply u]
        rcases le_total a b with hab | hab
        · simp [u, min_eq_left hab, max_eq_right hab]
        · simp [u, min_eq_right hab, max_eq_left hab, X.isSymm_toMatrix.apply a b]⟩⟩

/-- Canonical LISC representation of `nonnegSymmCone (Fin n)` via `nonnegSymmMap n`. -/
theorem isLiscRep_nonnegSymmCone (n : ℕ) :
    IsLiscRep (nonnegSymmMap n) (nonnegSymmCone (Fin n)) := by
  refine ⟨?_, fun _ hc h0 ↦ hc.ne_zero ((nonnegSymmMap_bijective n).1 (h0.trans (map_zero _).symm)),
    ?_⟩
  · ext X; simp only [Set.mem_image, SetLike.mem_coe, mem_symmetricCone_diagJordan_iff,
      mem_nonnegSymmCone_iff]
    refine ⟨fun ⟨y, hy, hXy⟩ a b ↦ by rw [← hXy, nonnegSymmMap_toMatrix_apply]; exact hy _,
      fun hX ↦ ?_⟩
    obtain ⟨y, hyX⟩ := (nonnegSymmMap_bijective n).2 X
    refine ⟨y, fun k ↦ ?_, hyX⟩
    have h := hX (symmTriIdxEquiv n k).1.1 (symmTriIdxEquiv n k).1.2
    rw [← hyX, nonnegSymmMap_toMatrix_apply] at h
    have hu : (symmTriIdxEquiv n).symm ⟨(min (symmTriIdxEquiv n k).1.1 (symmTriIdxEquiv n k).1.2,
        max (symmTriIdxEquiv n k).1.1 (symmTriIdxEquiv n k).1.2), min_le_max⟩ = k := by
      rw [Equiv.symm_apply_eq]; exact Subtype.ext (Prod.ext (min_eq_left (symmTriIdxEquiv n k).2)
        (max_eq_right (symmTriIdxEquiv n k).2))
    rwa [hu] at h
  · rw [ProperCone.isSalient_iff]; intro X hX hnX
    refine Matrix.SymmFrobenius.toMatrix_injective <| Matrix.ext fun i j ↦ ?_
    rw [map_zero, Matrix.zero_apply]
    have h1 := hX i j
    have h2 := hnX i j
    rw [map_neg, Matrix.neg_apply] at h2
    linarith

/-- `nonnegSymmCone (Fin n)` is a LISC cone for every `n : ℕ`. -/
theorem isLiscCone_nonnegSymmCone (n : ℕ) : IsLiscCone (nonnegSymmCone (Fin n)) :=
  (isLiscRep_nonnegSymmCone n).isLiscCone

/-- For `n > 0`, `nonnegSymmCone (Fin n)` is a nontrivial closed convex cone. -/
theorem isNontrivialCone_nonnegSymmCone {n : ℕ} (hn : 0 < n) :
    IsNontrivialCone (nonnegSymmCone (Fin n)) := by
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have hmem : Matrix.SymmFrobenius.symmSingle i₀ i₀ ∈ nonnegSymmCone (Fin n) := fun a b ↦ by
      rw [Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
      split_ifs <;> norm_num
    rw [hbot, ClosedSubmodule.mem_bot] at hmem
    exact Matrix.SymmFrobenius.symmSingle_ne_zero i₀ i₀ hmem
  · have hmem : (-Matrix.SymmFrobenius.symmSingle i₀ i₀) ∈
        (⊤ : ProperCone ℝ (Matrix.SymmFrobenius (Fin n))) := trivial
    rw [← htop, mem_nonnegSymmCone_iff] at hmem
    have h0 := hmem i₀ i₀
    simp only [map_neg, Matrix.neg_apply,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply_left] at h0
    norm_num at h0

/-- Hilbert adjoint `Hᵀ : SymmFrobenius (Fin n) →ₗ[ℝ] DiagJordan (n * (n + 1) / 2)`. -/
noncomputable def nonnegSymmMapAdjoint (n : ℕ) :
    Matrix.SymmFrobenius (Fin n) →ₗ[ℝ] CommJordan.DiagJordan (n * (n + 1) / 2) where
  toFun X := ⟨WithLp.toLp 2 fun k ↦ inner ℝ X
    (Matrix.SymmFrobenius.symmSingle (symmTriIdxEquiv n k).1.1 (symmTriIdxEquiv n k).1.2)⟩
  map_add' _ _ := CommJordan.DiagJordan.ext (by ext k; simp [inner_add_left])
  map_smul' _ _ := CommJordan.DiagJordan.ext (by ext k; simp [real_inner_smul_left])

/-- Evaluation formula for `nonnegSymmMapAdjoint`. -/
@[simp]
theorem nonnegSymmMapAdjoint_apply (n : ℕ) (X : Matrix.SymmFrobenius (Fin n))
    (k : Fin (n * (n + 1) / 2)) :
    (nonnegSymmMapAdjoint n X).toLp k = inner ℝ X
      (Matrix.SymmFrobenius.symmSingle (symmTriIdxEquiv n k).1.1 (symmTriIdxEquiv n k).1.2) :=
  by rfl

/-- Adjoint identity `⟪nonnegSymmMap n y, X⟫_ℝ = ⟪y, nonnegSymmMapAdjoint n X⟫_ℝ`. -/
theorem inner_nonnegSymmMap_eq (n : ℕ) (y : CommJordan.DiagJordan (n * (n + 1) / 2))
    (X : Matrix.SymmFrobenius (Fin n)) :
    ⟪nonnegSymmMap n y, X⟫_ℝ = ⟪y, nonnegSymmMapAdjoint n X⟫_ℝ := by
  simp only [nonnegSymmMap, polyhedralMap_apply, sum_inner, real_inner_smul_left]
  change ∑ k, y.toLp k * ⟪Matrix.SymmFrobenius.symmSingle (symmTriIdxEquiv n k).1.1
    (symmTriIdxEquiv n k).1.2, X⟫_ℝ = ⟪y.toLp, (nonnegSymmMapAdjoint n X).toLp⟫_ℝ
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, nonnegSymmMapAdjoint_apply,
    real_inner_comm X]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Explicit `n = 3` formulas for `nonnegSymmMap 3` and `nonnegSymmMapAdjoint 3` (Section 6.3). -/
theorem nonnegSymmMap_and_adjoint_three (y : CommJordan.DiagJordan 6)
    (X : Matrix.SymmFrobenius (Fin 3)) :
    (nonnegSymmMap 3 y).toMatrix =
      Matrix.of ![
        ![y.toLp 0, y.toLp 1, y.toLp 3],
        ![y.toLp 1, y.toLp 2, y.toLp 4],
        ![y.toLp 3, y.toLp 4, y.toLp 5]] ∧
    (nonnegSymmMapAdjoint 3 X).toLp.ofLp =
      ![X.toMatrix 0 0, 2 * X.toMatrix 0 1, X.toMatrix 1 1,
        2 * X.toMatrix 0 2, 2 * X.toMatrix 1 2, X.toMatrix 2 2] := by
  have heq : ∀ k : Fin 6, symmTriIdxEquiv 3 k =
      ![⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(1, 1), by decide⟩,
        ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(2, 2), by decide⟩] k := fun k ↦ by
    apply (symmTriIdxEquiv 3).symm.injective
    rw [(symmTriIdxEquiv 3).symm_apply_apply k, symmTriIdxEquiv_symm_apply]
    fin_cases k <;> rfl
  refine ⟨Matrix.ext fun i j ↦ ?_, funext fun k ↦ ?_⟩
  · rw [nonnegSymmMap_toMatrix_apply, symmTriIdxEquiv_symm_apply]
    fin_cases i <;> fin_cases j <;> rfl
  · change inner ℝ X
      (Matrix.SymmFrobenius.symmSingle (symmTriIdxEquiv 3 k).1.1 (symmTriIdxEquiv 3 k).1.2) = _
    fin_cases k <;> simp [heq, Matrix.SymmFrobenius.inner_symmSingle_right_of_ne,
      Matrix.SymmFrobenius.inner_symmSingle_self_right]

private noncomputable def copositiveEvalLM {n : Type*} [Fintype n] (x : EuclideanSpace ℝ n) :
    Matrix.SymmFrobenius n →ₗ[ℝ] ℝ where
  toFun A := x.ofLp ⬝ᵥ (A.toMatrix *ᵥ x.ofLp)
  map_add' A B := by simp only [map_add, Matrix.add_mulVec, dotProduct_add]
  map_smul' r A := by simp only [map_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    RingHom.id_apply]

/-- The copositive cone `𝒞_n = {A ∈ 𝒮^n | ∀ x ≥ 0, xᵀ A x ≥ 0}`. -/
noncomputable def copositiveCone (n : Type*) [Fintype n] :
    ProperCone ℝ (Matrix.SymmFrobenius n) where
  carrier := {A | ∀ x : EuclideanSpace ℝ n, x ∈ ProperCone.nonnegOrthant n →
    0 ≤ x.ofLp ⬝ᵥ (A.toMatrix *ᵥ x.ofLp)}
  add_mem' {A B} hA hB x hx := by
    change 0 ≤ copositiveEvalLM x (A + B); rw [map_add]; exact add_nonneg (hA x hx) (hB x hx)
  zero_mem' x _ := by simp [dotProduct]
  smul_mem' c {A} hA x hx := by
    change 0 ≤ copositiveEvalLM x (c.1 • A); rw [map_smul, smul_eq_mul]
    exact mul_nonneg c.2 (hA x hx)
  isClosed' := by
    change IsClosed {A : Matrix.SymmFrobenius n | ∀ x ∈ ProperCone.nonnegOrthant n,
      0 ≤ copositiveEvalLM x A}
    rw [show {A : Matrix.SymmFrobenius n | ∀ x ∈ ProperCone.nonnegOrthant n,
        0 ≤ copositiveEvalLM x A} =
      ⋂ (x : {x : EuclideanSpace ℝ n // x ∈ ProperCone.nonnegOrthant n}),
        {A | 0 ≤ copositiveEvalLM x.1 A} by ext; simp]
    exact isClosed_iInter fun x ↦
      isClosed_le continuous_const (copositiveEvalLM x.1).continuous_of_finiteDimensional

/-- Definitional carrier equality for `copositiveCone n`. -/
theorem copositiveCone_def (n : Type*) [Fintype n] :
    (copositiveCone n : Set (Matrix.SymmFrobenius n)) =
      {A | ∀ x : EuclideanSpace ℝ n, x ∈ ProperCone.nonnegOrthant n →
        0 ≤ x.ofLp ⬝ᵥ (A.toMatrix *ᵥ x.ofLp)} := by rfl

/-- Membership characterization for `copositiveCone n`. -/
@[simp, grind =]
theorem mem_copositiveCone_iff {n : Type*} [Fintype n] {A : Matrix.SymmFrobenius n} :
    A ∈ copositiveCone n ↔ ∀ x : EuclideanSpace ℝ n, x ∈ ProperCone.nonnegOrthant n →
      0 ≤ x.ofLp ⬝ᵥ (A.toMatrix *ᵥ x.ofLp) := by rfl

/-- Every positive semidefinite matrix is copositive: `𝒫_n ≤ 𝒞_n`. -/
theorem psdCone_le_copositiveCone (n : Type*) [Fintype n] :
    ProperCone.psdCone n ≤ copositiveCone n := by
  intro A hA x _
  simpa only [star_trivial] using (ProperCone.mem_psdCone_iff.mp hA).dotProduct_mulVec_nonneg x.ofLp

/-- Every entrywise nonnegative symmetric matrix is copositive: `𝒩_n ≤ 𝒞_n`. -/
theorem nonnegSymmCone_le_copositiveCone (n : Type*) [Fintype n] :
    nonnegSymmCone n ≤ copositiveCone n := by
  intro B hB x hx
  simp only [dotProduct, Matrix.mulVec]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i) <|
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB i j) (hx j)

/-- For `n > 0`, `copositiveCone (Fin n)` is a nontrivial closed convex cone. -/
theorem isNontrivialCone_copositiveCone {n : ℕ} (hn : 0 < n) :
    IsNontrivialCone (copositiveCone (Fin n)) := by
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have hmem : Matrix.SymmFrobenius.symmSingle i₀ i₀ ∈ copositiveCone (Fin n) :=
      psdCone_le_copositiveCone (Fin n) (ProperCone.symmSingle_self_mem_psdCone i₀)
    rw [hbot, ClosedSubmodule.mem_bot] at hmem
    exact Matrix.SymmFrobenius.symmSingle_ne_zero i₀ i₀ hmem
  · have hmem : (-Matrix.SymmFrobenius.symmSingle i₀ i₀) ∈
        (⊤ : ProperCone ℝ (Matrix.SymmFrobenius (Fin n))) := trivial
    rw [← htop, mem_copositiveCone_iff] at hmem
    let e₀ := EuclideanSpace.single i₀ (1 : ℝ)
    have h0 := hmem e₀ (fun j ↦ by by_cases hj : j = i₀ <;> simp [e₀, hj])
    simp [e₀, dotProduct, Matrix.mulVec_single] at h0
    linarith

/-- **Copositive maximal-angle lower bound (Section 6.3)**: `Θ(𝒫_n, 𝒩_n) ≤ Θ(𝒞_n, 𝒞_n)`. -/
theorem maxAngle_psd_nonnegSymm_le_copositive {n : ℕ} (hn : 0 < n) :
    maxAngle (ProperCone.psdCone (Fin n)) (nonnegSymmCone (Fin n)) ≤
      maxAngle (copositiveCone (Fin n)) (copositiveCone (Fin n)) :=
  maxAngle_mono (isNontrivialCone_psdCone hn).ne_bot (isNontrivialCone_nonnegSymmCone hn).ne_bot
    (psdCone_le_copositiveCone (Fin n)) (nonnegSymmCone_le_copositiveCone (Fin n))

/-- Exact `n = 2` maximal angle (Section 6.3):
`maxAngle (psdCone (Fin 2)) (nonnegSymmCone (Fin 2)) = 3 * π / 4`. -/
theorem maxAngle_psdCone_nonnegSymmCone_fin_two :
    maxAngle (ProperCone.psdCone (Fin 2)) (nonnegSymmCone (Fin 2)) = 3 * Real.pi / 4 := by
  let A₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of ![![(1 / 2 : ℝ), -(1 / 2)], ![-(1 / 2), (1 / 2)]])
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  let B₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of ![![(0 : ℝ), (1 / Real.sqrt 2)], ![(1 / Real.sqrt 2), 0]])
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  have hA₀_psd : A₀ ∈ ProperCone.psdCone (Fin 2) := by
    have hA₀_mat : A₀.toMatrix =
        Matrix.of ![![(1 / 2 : ℝ), -(1 / 2)], ![-(1 / 2), (1 / 2)]] :=
      Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _
    rw [ProperCone.mem_psdCone_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg A₀.isHermitian_toMatrix fun x ↦ ?_
    rw [hA₀_mat]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0 - x 1)]
  have hB₀_nn : B₀ ∈ nonnegSymmCone (Fin 2) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [B₀]
  have hA₀_norm : ‖A₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, Matrix.SymmFrobenius.norm_sq_eq_trace_sq]
    simp [Matrix.trace, Fin.sum_univ_two, A₀]; norm_num
  have hB₀_norm : ‖B₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, Matrix.SymmFrobenius.norm_sq_eq_trace_sq]
    suffices (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 by
      simpa [Matrix.trace, Fin.sum_univ_two, B₀]
    rw [← mul_inv, Real.mul_self_sqrt zero_le_two]; norm_num
  have hinner0 : ⟪A₀, B₀⟫_ℝ = -(1 / Real.sqrt 2) := by
    rw [Matrix.SymmFrobenius.inner_eq_trace_mul]
    simp [Matrix.trace, Fin.sum_univ_two, A₀, B₀]; ring
  have hanti : IsAntipodalPair (ProperCone.psdCone (Fin 2)) (nonnegSymmCone (Fin 2)) A₀ B₀ := by
    refine ⟨⟨mem_unitSlice_iff.mpr ⟨hA₀_psd, hA₀_norm⟩,
        mem_unitSlice_iff.mpr ⟨hB₀_nn, hB₀_norm⟩⟩, fun p hp ↦ ?_⟩
    rcases mem_unitSlice_iff.mp hp.1 with ⟨hAp, hAn⟩
    rcases mem_unitSlice_iff.mp hp.2 with ⟨hBp, hBn⟩
    have hAn2 : ‖p.1‖ ^ 2 = 1 := by rw [hAn, one_pow]
    have hBn2 : ‖p.2‖ ^ 2 = 1 := by rw [hBn, one_pow]
    rw [Matrix.SymmFrobenius.norm_sq_eq_trace_sq] at hAn2 hBn2
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two] at hAn2 hBn2
    have hAs := p.1.isSymm_toMatrix.apply 1 0; have hBs := p.2.isSymm_toMatrix.apply 1 0
    rw [← hAs] at hAn2; rw [← hBs] at hBn2
    have hAa : 0 ≤ p.1.toMatrix 0 0 := (ProperCone.mem_psdCone_iff.mp hAp).diag_nonneg
    have hAd : 0 ≤ p.1.toMatrix 1 1 := (ProperCone.mem_psdCone_iff.mp hAp).diag_nonneg
    have hAdet : p.1.toMatrix 0 1 ^ 2 ≤ p.1.toMatrix 0 0 * p.1.toMatrix 1 1 := by
      rcases eq_or_lt_of_le hAd with h0 | hpos
      · have h0' := (ProperCone.mem_psdCone_iff.mp hAp).dotProduct_mulVec_nonneg
          ![p.1.toMatrix 0 1, -(p.1.toMatrix 0 0 + 1)]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, star_trivial, ← hAs, ← h0] at h0'
        have hb0 : p.1.toMatrix 0 1 ^ 2 * (p.1.toMatrix 0 0 + 2) ≤ 0 := by nlinarith
        have hsq0 : p.1.toMatrix 0 1 ^ 2 ≤ 0 := by nlinarith
        nlinarith
      · have hq := (ProperCone.mem_psdCone_iff.mp hAp).dotProduct_mulVec_nonneg
          ![p.1.toMatrix 1 1, -p.1.toMatrix 0 1]
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, star_trivial, ← hAs] at hq
        nlinarith
    have ha12_sq : 4 * p.1.toMatrix 0 1 ^ 2 ≤ 1 := by
      have h2 : 2 * (p.1.toMatrix 0 0 * p.1.toMatrix 1 1) ≤
          p.1.toMatrix 0 0 ^ 2 + p.1.toMatrix 1 1 ^ 2 := by
        nlinarith [sq_nonneg (p.1.toMatrix 0 0 - p.1.toMatrix 1 1)]
      nlinarith
    have hb12_sq : 2 * p.2.toMatrix 0 1 ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (p.2.toMatrix 0 0), sq_nonneg (p.2.toMatrix 1 1)]
    have hprod_sq : (2 * p.1.toMatrix 0 1 * p.2.toMatrix 0 1) ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
      nlinarith [sq_nonneg (p.1.toMatrix 0 1)]
    have hprod_ge : -(1 / Real.sqrt 2) ≤ 2 * p.1.toMatrix 0 1 * p.2.toMatrix 0 1 :=
      (abs_le_of_sq_le_sq' hprod_sq (by positivity)).1
    change ⟪A₀, B₀⟫_ℝ ≤ ⟪p.1, p.2⟫_ℝ
    rw [hinner0, Matrix.SymmFrobenius.inner_eq_trace_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, ← hAs, ← hBs]
    nlinarith [mul_nonneg hAa (hBp 0 0), mul_nonneg hAd (hBp 1 1)]
  rw [← hanti.arccos_inner_eq_maxAngle, hinner0]
  have hcos : -(1 / Real.sqrt 2) = Real.cos (3 * Real.pi / 4) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
    field_simp; rw [Real.sq_sqrt zero_le_two]
  rw [hcos]; exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

/-- Intended-domain witness: `(ProperCone.nonnegOrthant (Fin 5), schurCone 5)` satisfies
nontriviality and LISC cone hypotheses jointly (Section 6.1). -/
theorem nonnegOrthant_schurCone_fin_five_witness :
    IsNontrivialCone (ProperCone.nonnegOrthant (Fin 5)) ∧ IsNontrivialCone (schurCone 5) ∧
      IsLiscCone (ProperCone.nonnegOrthant (Fin 5)) ∧ IsLiscCone (schurCone 5) :=
  ⟨isNontrivialCone_nonnegOrthant (by norm_num), isNontrivialCone_schurCone (by norm_num),
    isLiscCone_nonnegOrthant 5, isLiscCone_schurCone 5⟩

end NonnegSymmAndCopositive

end Papers.arxiv_2310_00081
