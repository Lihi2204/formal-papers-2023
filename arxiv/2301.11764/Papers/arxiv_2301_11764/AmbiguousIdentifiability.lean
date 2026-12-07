module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cifuentes, Jan Draisma, Oskar
   Henriksson, Annachiara Korchmaros, Kaie Kubjas, "3D genome reconstruction from partially
   phased Hi-C data", arXiv:2301.11764 (v2), https://arxiv.org/abs/2301.11764v2, DOI:
   https://doi.org/10.1007/s11538-024-01263-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.ModuleZariski
public import Papers.arxiv_2301_11764.AmbiguousSliceJacobian

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import TauCeti.RingTheory.MvPolynomial.OrderAt
import TauCeti.RingTheory.MvPowerSeries.Order

/-!
# Finite Identifiability in the Ambiguous Setting

This module formalizes the finite-identifiability theory for diploid 3D genome reconstruction from
purely unphased (ambiguous) Hi-C contact counts on `12` homologous bead pairs at conversion
exponent `α = -2`, together with the failure of finite identifiability at `α = 2`, proved under
standard Lean axioms.

Expanding the `66` inverse-square slice contact functions as multivariate formal power series
around the explicit non-coplanar integer witness `witnessSliceCoords`, we use the certified
nonsingularity of the `66 × 66` cleared-denominator Jacobian (`det_clearedWitnessJacMatInt_ne_zero`)
to prove algebraic independence of the `66` rational contact functions inside the rational function
field `FractionRing (MvPolynomial (Fin 66) ℝ)` of transcendence degree at most `66`. Consequently,
every slice coordinate is algebraic over the rational contact subalgebra, yielding nonzero
univariate annihilating polynomials whose leading-coefficient product cuts out nonempty Zariski-open
dense and Euclidean-open dense parameter sets on which every contact fiber breaks into finitely many
orbits modulo both full Euclidean rigid transformations (`rigidSetoid12`) and proper rigid motions
(`properRigidSetoid12`, `SO(3, ℝ) ⋉ ℝ³`). Finally, we formalize the contrasting `α = 2` regime via
the parallelogram midpoint identity and show that continuous orthogonal rotations of a single
homolog pair around its midpoint preserve all `66` unphased `α = 2` counts while generating
infinitely many pairwise non-rigid-equivalent non-coincident configurations.

## Main declarations

* `Papers.arxiv_2301_11764.noisyGenericSet12`,
  `Papers.arxiv_2301_11764.ambiguous_noisy_finite_identifiability`: Zariski-open dense and
  Euclidean-open dense subset of `UpperPair12 → ℝ` (`ℝ⁶⁶`) on which the noisy `α = -2` ambiguous
  contact system has finitely many solutions up to `RigidEquiv12` and `ProperRigidEquiv12`.
* `Papers.arxiv_2301_11764.noiselessGenericSet12`,
  `Papers.arxiv_2301_11764.ambiguous_noiseless_finite_identifiability`,
  `Papers.arxiv_2301_11764.ambiguous_identifiability_nonvacuous`: Zariski-open dense and
  Euclidean-open dense subset of non-coincident, non-coplanar configurations in `Config12`
  (`(ℝ³)²⁴`) whose exact `α = -2` ambiguous contact fiber is nonempty and finite modulo both
  `RigidEquiv12` and `ProperRigidEquiv12`.
* `Papers.arxiv_2301_11764.ambiguousPosTwoMap12`, `Papers.arxiv_2301_11764.locusMidpoint`,
  `Papers.arxiv_2301_11764.ambiguousPosTwoMap12_eq_midpoint_decomp`,
  `Papers.arxiv_2301_11764.rotateLocusZero`,
  `Papers.arxiv_2301_11764.ambiguousPosTwo_infinite_orbits`,
  `Papers.arxiv_2301_11764.witnessConfig12_ambiguousPosTwo_infinite_orbits`: midpoint
  parallelogram decomposition and failure of finite identifiability at `α = 2`.

## Source correspondence

* , ,
  ,
  :
  `noisyGenericSet12`, `noiselessGenericSet12`, `ambiguous_noisy_finite_identifiability`,
  `ambiguous_noiseless_finite_identifiability`, `ambiguous_identifiability_nonvacuous`.
*  (`α = 2` non-identifiability remark):
  `ambiguousPosTwoMap12`, `ambiguousPosTwoMap12_eq_midpoint_decomp`, `rotateLocusZero`,
  `ambiguousPosTwo_infinite_orbits`, `witnessConfig12_ambiguousPosTwo_infinite_orbits`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11764

open Set MvPolynomial AlgebraicGeometry
open scoped Matrix Cardinal

/-! ### Power-Series Expansion Around `witnessSliceCoords` and Algebraic Independence -/

private noncomputable def slicePairQuadric (p : UpperPair12) (m : Fin 4) :
    MvPolynomial (Fin 66) ℝ :=
  sliceDistSqPoly ℝ (pairFourBeads p m).1 (pairFourBeads p m).2

private noncomputable def taylorQuadricSeries (p : UpperPair12) (m : Fin 4) :
    MvPowerSeries (Fin 66) ℝ :=
  (MvPolynomial.taylor witnessSliceCoords (slicePairQuadric p m) : MvPowerSeries (Fin 66) ℝ)

private lemma constantCoeff_taylorQuadricSeries (p : UpperPair12) (m : Fin 4) :
    MvPowerSeries.constantCoeff (taylorQuadricSeries p m) =
      eval witnessSliceCoords (slicePairQuadric p m) := by
  rw [taylorQuadricSeries, MvPolynomial.constantCoeff_coe, MvPolynomial.constantCoeff_taylor]

private lemma coeff_single_one_taylorQuadricSeries (p : UpperPair12) (m : Fin 4) (col : Fin 66) :
    MvPowerSeries.coeff (Finsupp.single col 1) (taylorQuadricSeries p m) =
      eval witnessSliceCoords (pderiv col (slicePairQuadric p m)) := by
  rw [taylorQuadricSeries, MvPolynomial.coeff_coe, MvPolynomial.coeff_single_one_taylor]

private lemma isUnit_taylorQuadricSeries (p : UpperPair12) (m : Fin 4) :
    IsUnit (taylorQuadricSeries p m) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_taylorQuadricSeries]
  exact Ne.isUnit (witness_distSq_ne_zero p m)

private noncomputable def invTaylorQuadricSeries (p : UpperPair12) (m : Fin 4) :
    MvPowerSeries (Fin 66) ℝ :=
  ↑(isUnit_taylorQuadricSeries p m).unit⁻¹

private lemma mul_invTaylorQuadricSeries (p : UpperPair12) (m : Fin 4) :
    taylorQuadricSeries p m * invTaylorQuadricSeries p m = 1 :=
  (isUnit_taylorQuadricSeries p m).mul_val_inv

private lemma constantCoeff_invTaylorQuadricSeries (p : UpperPair12) (m : Fin 4) :
    MvPowerSeries.constantCoeff (invTaylorQuadricSeries p m) =
      (eval witnessSliceCoords (slicePairQuadric p m))⁻¹ := by
  have hmul := congrArg (MvPowerSeries.constantCoeff (σ := Fin 66) (R := ℝ))
    (mul_invTaylorQuadricSeries p m)
  rw [map_mul, map_one, constantCoeff_taylorQuadricSeries] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

private lemma coeff_single_one_invTaylorQuadricSeries (p : UpperPair12) (m : Fin 4)
    (col : Fin 66) :
    MvPowerSeries.coeff (Finsupp.single col 1) (invTaylorQuadricSeries p m) =
      -((eval witnessSliceCoords (slicePairQuadric p m)) ^ 2)⁻¹ *
        eval witnessSliceCoords (pderiv col (slicePairQuadric p m)) := by
  let q0 : ℝ := eval witnessSliceCoords (slicePairQuadric p m)
  have hq0 : q0 ≠ 0 := witness_distSq_ne_zero p m
  have hmul := congrArg (MvPowerSeries.coeff (R := ℝ) (Finsupp.single col 1))
    (mul_invTaylorQuadricSeries p m)
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_one,
    ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero), Finsupp.antidiagonal_single] at hmul
  have hant1 : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  rw [hant1, Finset.map_insert, Finset.map_singleton, Finset.sum_insert (by
    intro h; rw [Finset.mem_singleton] at h
    have hc := congrArg (fun x : (Fin 66 →₀ ℕ) × (Fin 66 →₀ ℕ) ↦ x.1 col) h
    dsimp only [Function.Embedding.prodMap, Prod.map, Function.Embedding.coeFn_mk] at hc
    simp at hc), Finset.sum_singleton] at hmul
  dsimp only [Function.Embedding.prodMap, Prod.map, Function.Embedding.coeFn_mk] at hmul
  simp only [Finsupp.single_zero, MvPowerSeries.coeff_zero_eq_constantCoeff,
    constantCoeff_taylorQuadricSeries, constantCoeff_invTaylorQuadricSeries,
    coeff_single_one_taylorQuadricSeries] at hmul
  change q0 * MvPowerSeries.coeff (Finsupp.single col 1) (invTaylorQuadricSeries p m) +
      eval witnessSliceCoords (pderiv col (slicePairQuadric p m)) * q0⁻¹ = 0 at hmul
  refine mul_left_cancel₀ hq0 ((eq_neg_of_add_eq_zero_left hmul).trans ?_)
  change _ = q0 * (-(q0 ^ 2)⁻¹ * eval witnessSliceCoords (pderiv col (slicePairQuadric p m)))
  field_simp

private noncomputable def contactSeries (p : UpperPair12) : MvPowerSeries (Fin 66) ℝ :=
  ∑ m : Fin 4, invTaylorQuadricSeries p m

private noncomputable def centeredContactSeries (p : UpperPair12) : MvPowerSeries (Fin 66) ℝ :=
  contactSeries p - MvPowerSeries.C (MvPowerSeries.constantCoeff (contactSeries p))

private lemma constantCoeff_centeredContactSeries (p : UpperPair12) :
    MvPowerSeries.constantCoeff (centeredContactSeries p) = 0 := by
  simp [centeredContactSeries]

private lemma coeff_single_one_centeredContactSeries (p : UpperPair12) (col : Fin 66) :
    MvPowerSeries.coeff (Finsupp.single col 1) (centeredContactSeries p) =
      ∑ m : Fin 4,
        -((eval witnessSliceCoords (slicePairQuadric p m)) ^ 2)⁻¹ *
          eval witnessSliceCoords (pderiv col (slicePairQuadric p m)) := by
  rw [centeredContactSeries, map_sub, MvPowerSeries.coeff_C,
    ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero), sub_zero, contactSeries, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ coeff_single_one_invTaylorQuadricSeries p m col

private noncomputable def linContactJacMat : Matrix (Fin 66) (Fin 66) ℝ :=
  Matrix.of fun row col ↦
    MvPowerSeries.coeff (Finsupp.single col 1)
      (centeredContactSeries (upperPairLexEquiv.symm row))

private lemma isUnit_linContactJacMat : IsUnit linContactJacMat := by
  let scaleVec : Fin 66 → ℝ := fun row ↦
    (∏ m : Fin 4, eval witnessSliceCoords
      (slicePairQuadric (upperPairLexEquiv.symm row) m)) ^ 2
  have hmat_eq :
      Matrix.diagonal scaleVec * linContactJacMat =
        (Int.castRingHom ℝ).mapMatrix clearedWitnessJacMatInt := by
    apply Matrix.ext
    intro row col
    rw [Matrix.diagonal_mul, RingHom.mapMatrix_apply, Matrix.map_apply,
      clearedWitnessJacMatInt_apply]
    change scaleVec row * linContactJacMat row col =
      (clearedWitnessJacInt (upperPairLexEquiv.symm row) col : ℝ)
    rw [clearedWitnessJacInt_cast_real_eq (upperPairLexEquiv.symm row) col]
    simp only [scaleVec, slicePairQuadric, linContactJacMat, Matrix.of_apply,
      coeff_single_one_centeredContactSeries]
  have hdet_prod := congrArg Matrix.det hmat_eq
  rw [Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det] at hdet_prod
  have hdet_rhs_ne : (Int.castRingHom ℝ) clearedWitnessJacMatInt.det ≠ 0 := by
    change (clearedWitnessJacMatInt.det : ℝ) ≠ 0
    exact Int.cast_ne_zero.mpr det_clearedWitnessJacMatInt_ne_zero
  have hdet_lin_ne : linContactJacMat.det ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hdet_prod
    exact hdet_rhs_ne hdet_prod.symm
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet_lin_ne)

private lemma aeval_contactSeries_injective :
    Function.Injective
      (aeval contactSeries : MvPolynomial UpperPair12 ℝ →ₐ[ℝ] MvPowerSeries (Fin 66) ℝ) := by
  rw [RingHom.injective_iff_ker_eq_bot, Submodule.eq_bot_iff]
  intro f hf
  rw [RingHom.mem_ker] at hf
  by_contra hf0
  let c0 : UpperPair12 → ℝ := fun p ↦ MvPowerSeries.constantCoeff (contactSeries p)
  let P : MvPolynomial UpperPair12 ℝ := MvPolynomial.taylor c0 f
  have hP0 : P ≠ 0 := fun h0 ↦ hf0 ((MvPolynomial.taylor_eq_zero (a := c0)).mp h0)
  have hf_eq : f = aeval (fun p ↦ X p - C (c0 p)) P := by
    rw [← MvPolynomial.taylor_neg_taylor c0 f, MvPolynomial.taylor_apply]
    congr 1; ext p; simp [sub_eq_add_neg]
  have hsubst_zero :
      MvPowerSeries.subst centeredContactSeries (P : MvPowerSeries UpperPair12 ℝ) = 0 := by
    rw [MvPowerSeries.subst_coe]
    have haeval : aeval centeredContactSeries P = aeval contactSeries f := by
      rw [hf_eq, ← AlgHom.comp_apply]
      have hhom :
          (aeval centeredContactSeries :
            MvPolynomial UpperPair12 ℝ →ₐ[ℝ] MvPowerSeries (Fin 66) ℝ) =
          (aeval contactSeries).comp (aeval fun p ↦ X p - C (c0 p)) :=
        MvPolynomial.algHom_ext fun p ↦ by simp [centeredContactSeries, c0]; rfl
      exact AlgHom.congr_fun hhom P
    rw [haeval]; exact hf
  obtain ⟨ord, hord⟩ := ENat.ne_top_iff_exists.mp
    (by simp [MvPowerSeries.order_eq_top_iff, hP0] :
      (P : MvPowerSeries UpperPair12 ℝ).order ≠ ⊤)
  have hord_symm : (P : MvPowerSeries UpperPair12 ℝ).order = ord := hord.symm
  have ha0 : ∀ p, MvPowerSeries.constantCoeff (centeredContactSeries p) = 0 :=
    constantCoeff_centeredContactSeries
  have ha : MvPowerSeries.HasSubst centeredContactSeries :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero ha0
  rcases Nat.eq_zero_or_pos ord with rfl | _
  · have hc_ne : MvPowerSeries.constantCoeff (P : MvPowerSeries UpperPair12 ℝ) ≠ 0 := fun hc ↦ by
      have := MvPowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mpr hc
      simp [hord_symm] at this
    have hc_subst : MvPowerSeries.constantCoeff
        (MvPowerSeries.subst centeredContactSeries (P : MvPowerSeries UpperPair12 ℝ)) =
        MvPowerSeries.constantCoeff (P : MvPowerSeries UpperPair12 ℝ) := by
      rw [MvPowerSeries.constantCoeff_subst ha, finsum_eq_single _ 0]
      · simp [MvPolynomial.constantCoeff_eq]
      · intro d hd
        obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr hd
        rw [Finsupp.prod, map_prod, Finset.prod_eq_zero hp (by
          rw [map_pow, ha0 p, zero_pow (Finsupp.mem_support_iff.mp hp)]), smul_zero]
    rw [hsubst_zero, map_zero] at hc_subst
    exact hc_ne hc_subst.symm
  · have hcomp_ne : MvPolynomial.homogeneousComponent ord P ≠ 0 := by
      obtain ⟨d, hd_ne, hd_deg⟩ := (MvPowerSeries.order_eq_nat.mp hord_symm).1
      intro hcomp0
      have := congrArg (fun q : MvPolynomial UpperPair12 ℝ ↦ q.coeff d) hcomp0
      simp only [MvPolynomial.coeff_homogeneousComponent, hd_deg, ↓reduceIte,
        AddMonoidAlgebra.coeff_zero] at this
      rw [MvPolynomial.coeff_coe] at hd_ne
      exact hd_ne this
    let linForm : UpperPair12 → MvPolynomial (Fin 66) ℝ := fun p ↦
      MvPowerSeries.homogeneousComponentPolynomial 1 (centeredContactSeries p)
    have hlin_coe : ∀ p, MvPowerSeries.homogeneousComponent 1 (centeredContactSeries p) =
        (linForm p : MvPowerSeries (Fin 66) ℝ) := fun p ↦
      (MvPowerSeries.coe_homogeneousComponentPolynomial 1 _).symm
    have hhom_subst := MvPowerSeries.homogeneousComponent_subst_eq_coe_aeval
      (le_of_eq hord) ha ha0 hlin_coe
    have hpolP :
        MvPowerSeries.homogeneousComponentPolynomial ord (P : MvPowerSeries UpperPair12 ℝ) =
          MvPolynomial.homogeneousComponent ord P := by
      apply MvPolynomial.coe_injective
      rw [MvPowerSeries.coe_homogeneousComponentPolynomial, ← MvPolynomial.coe_homogeneousComponent]
    rw [hsubst_zero, map_zero, hpolP] at hhom_subst
    have haeval_zero : aeval linForm (MvPolynomial.homogeneousComponent ord P) = 0 :=
      MvPolynomial.coe_eq_zero_iff.mp hhom_subst.symm
    have hlin_hom (p : UpperPair12) :
        linForm p = ∑ col : Fin 66, C (linContactJacMat (upperPairLexEquiv p) col) * X col := by
      have hhom1 : (linForm p).IsHomogeneous 1 :=
        MvPowerSeries.isHomogeneous_homogeneousComponentPolynomial 1 _
      conv_lhs => rw [← MvPolynomial.homogeneousComponent_eq_self hhom1,
        MvPolynomial.homogeneousComponent_one_eq_sum]
      refine Finset.sum_congr rfl fun col _ ↦ ?_
      have hcoeff : (linForm p).coeff (Finsupp.single col 1) =
          linContactJacMat (upperPairLexEquiv p) col := by
        rw [← MvPolynomial.coeff_coe, MvPowerSeries.coe_homogeneousComponentPolynomial,
          MvPowerSeries.coeff_homogeneousComponent, ite_eq_left (by simp)]
        simp [linContactJacMat]
      rw [hcoeff, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    have hdet_unit : IsUnit linContactJacMat.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp isUnit_linContactJacMat
    let invForm : Fin 66 → MvPolynomial UpperPair12 ℝ := fun col ↦
      ∑ row : Fin 66, C (linContactJacMat⁻¹ col row) * X (upperPairLexEquiv.symm row)
    have hright_inv : (aeval invForm).comp (aeval linForm) = AlgHom.id ℝ _ := by
      refine MvPolynomial.algHom_ext fun p ↦ ?_
      simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, hlin_hom, map_sum, map_mul,
        aeval_C, MvPolynomial.algebraMap_eq, invForm]
      calc ∑ col : Fin 66, C (linContactJacMat (upperPairLexEquiv p) col) *
              ∑ row : Fin 66, C (linContactJacMat⁻¹ col row) * X (upperPairLexEquiv.symm row)
          = ∑ row : Fin 66,
              C (∑ col : Fin 66,
                  linContactJacMat (upperPairLexEquiv p) col * linContactJacMat⁻¹ col row) *
                X (upperPairLexEquiv.symm row) := by
            simp_rw [Finset.mul_sum, ← mul_assoc, ← C_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun row _ ↦ ?_
            rw [← Finset.sum_mul, map_sum]
        _ = ∑ row : Fin 66,
              C ((linContactJacMat * linContactJacMat⁻¹) (upperPairLexEquiv p) row) *
                X (upperPairLexEquiv.symm row) := rfl
        _ = X p := by
            rw [Matrix.mul_nonsing_inv _ hdet_unit,
              Finset.sum_eq_single (upperPairLexEquiv p)
                (fun row _ hne ↦ by simp [Matrix.one_apply_ne' hne]) (by simp)]
            simp
    exact hcomp_ne <| by
      calc MvPolynomial.homogeneousComponent ord P
          = aeval invForm (aeval linForm (MvPolynomial.homogeneousComponent ord P)) := by
            simpa using (AlgHom.congr_fun hright_inv (MvPolynomial.homogeneousComponent ord P)).symm
        _ = 0 := by rw [haeval_zero, map_zero]

/-! ### Rational Contact Field Extension, Transcendence Basis, and Annihilating Polynomials -/

private abbrev SliceRatField : Type := FractionRing (MvPolynomial (Fin 66) ℝ)

private noncomputable def ratContact (p : UpperPair12) : SliceRatField :=
  ∑ m : Fin 4, (algebraMap (MvPolynomial (Fin 66) ℝ) SliceRatField (slicePairQuadric p m))⁻¹

private lemma algebraicIndependent_ratContact : AlgebraicIndependent ℝ ratContact := by
  rw [algebraicIndependent_iff_injective_aeval]
  let L := FractionRing (MvPowerSeries (Fin 66) ℝ)
  let taylorToPS : MvPolynomial (Fin 66) ℝ →+* MvPowerSeries (Fin 66) ℝ :=
    (MvPolynomial.coeToMvPowerSeries.ringHom (R := ℝ)).comp
      (MvPolynomial.taylor witnessSliceCoords).toRingHom
  have htaylor_inj : Function.Injective taylorToPS := fun x y hxy ↦
    MvPolynomial.taylor_injective witnessSliceCoords (MvPolynomial.coe_injective (Fin 66) ℝ hxy)
  let g : MvPolynomial (Fin 66) ℝ →+* L :=
    (algebraMap (MvPowerSeries (Fin 66) ℝ) L).comp taylorToPS
  have hg_inj : Function.Injective g := fun x y hxy ↦
    htaylor_inj (IsFractionRing.injective (MvPowerSeries (Fin 66) ℝ) L hxy)
  let liftHom : SliceRatField →+* L := IsFractionRing.lift hg_inj
  have hlift_rat (p : UpperPair12) :
      liftHom (ratContact p) = algebraMap (MvPowerSeries (Fin 66) ℝ) L (contactSeries p) := by
    simp only [ratContact, contactSeries, map_sum, map_inv₀]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [IsFractionRing.lift_algebraMap hg_inj (slicePairQuadric p m)]
    refine inv_eq_of_mul_eq_one_right ?_
    change algebraMap (MvPowerSeries (Fin 66) ℝ) L (taylorQuadricSeries p m) * _ = 1
    rw [← map_mul, mul_invTaylorQuadricSeries, map_one]
  have hcomp_eq (f : MvPolynomial UpperPair12 ℝ) :
      liftHom (aeval ratContact f) =
        algebraMap (MvPowerSeries (Fin 66) ℝ) L (aeval contactSeries f) := by
    induction f using MvPolynomial.induction_on with
    | C r =>
      simp only [aeval_C]
      have h1 : liftHom (algebraMap ℝ SliceRatField r) =
          liftHom (algebraMap (MvPolynomial (Fin 66) ℝ) SliceRatField (C r)) := by
        rw [IsScalarTower.algebraMap_apply ℝ (MvPolynomial (Fin 66) ℝ) SliceRatField,
          MvPolynomial.algebraMap_eq]
      rw [h1, IsFractionRing.lift_algebraMap hg_inj (C r)]
      exact congrArg (algebraMap (MvPowerSeries (Fin 66) ℝ) L) (by simp; rfl)
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p idx hp => simp [map_mul, hp, hlift_rat]
  intro f₁ f₂ hf
  have hsub : aeval ratContact (f₁ - f₂) = 0 := by rw [map_sub, hf, sub_self]
  have hps0 : algebraMap (MvPowerSeries (Fin 66) ℝ) L (aeval contactSeries (f₁ - f₂)) = 0 := by
    rw [← hcomp_eq, hsub, map_zero]
  have hcs0 : aeval contactSeries (f₁ - f₂) = 0 :=
    IsFractionRing.injective (MvPowerSeries (Fin 66) ℝ) L (by rwa [map_zero])
  exact sub_eq_zero.mp (aeval_contactSeries_injective (by rwa [map_zero]))

private lemma trdeg_sliceRatField_le_66 : Algebra.trdeg ℝ SliceRatField ≤ #(Fin 66) := by
  let xVar : Fin 66 → SliceRatField :=
    fun idx ↦ algebraMap (MvPolynomial (Fin 66) ℝ) SliceRatField (X idx)
  have hrange : Algebra.adjoin ℝ (Set.range xVar) =
      (IsScalarTower.toAlgHom ℝ (MvPolynomial (Fin 66) ℝ) SliceRatField).range := by
    have haeval : (aeval xVar : MvPolynomial (Fin 66) ℝ →ₐ[ℝ] SliceRatField) =
        IsScalarTower.toAlgHom ℝ (MvPolynomial (Fin 66) ℝ) SliceRatField :=
      MvPolynomial.algHom_ext fun idx ↦ by simp [xVar]
    rw [← MvPolynomial.aeval_range, haeval]
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℝ (Set.range xVar)) SliceRatField := by
    constructor; intro z
    obtain ⟨⟨a, b⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin 66) ℝ)) z
    let bS : Algebra.adjoin ℝ (Set.range xVar) :=
      ⟨algebraMap (MvPolynomial (Fin 66) ℝ) SliceRatField b, by rw [hrange]; exact ⟨b, rfl⟩⟩
    let aS : Algebra.adjoin ℝ (Set.range xVar) :=
      ⟨algebraMap (MvPolynomial (Fin 66) ℝ) SliceRatField a, by rw [hrange]; exact ⟨a, rfl⟩⟩
    refine ⟨Polynomial.C bS * Polynomial.X - Polynomial.C aS, ?_, ?_⟩
    · intro hzero
      have hcoeff1 := congrArg (fun q ↦ q.coeff 1) hzero
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero] at hcoeff1
      have hb_zero : algebraMap (MvPolynomial (Fin 66) ℝ) SliceRatField b = 0 :=
        congrArg Subtype.val hcoeff1
      have hb0 : (b : MvPolynomial (Fin 66) ℝ) = 0 :=
        IsFractionRing.injective (MvPolynomial (Fin 66) ℝ) SliceRatField
          (by rw [map_zero]; exact hb_zero)
      exact nonZeroDivisors.ne_zero b.2 hb0
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change algebraMap (MvPolynomial (Fin 66) ℝ) SliceRatField b *
          IsLocalization.mk' SliceRatField a b -
          algebraMap (MvPolynomial (Fin 66) ℝ) SliceRatField a = 0
      rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left, sub_self]
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk (R := ℝ) (A := SliceRatField)
    (s := Set.range xVar)).trans Cardinal.mk_range_le

private lemma isAlgebraic_ratContact :
    Algebra.IsAlgebraic (Algebra.adjoin ℝ (Set.range ratContact)) SliceRatField := by
  have hcard : (#UpperPair12 : Cardinal.{0}) = #(Fin 66) := by
    rw [Cardinal.mk_fintype, Cardinal.mk_fintype, card_upperPair12, Fintype.card_fin]
  exact (algebraicIndependent_ratContact.isTranscendenceBasis_of_trdeg_le_of_finite
    (hcard ▸ trdeg_sliceRatField_le_66)).isAlgebraic

/-! ### Universal Denominator Clearing for Contact Pullbacks -/

private noncomputable def clearContactDenom {σ : Type*}
    (num den : UpperPair12 → MvPolynomial σ ℝ) (d : ℕ)
    (g : MvPolynomial UpperPair12 ℝ) : MvPolynomial σ ℝ :=
  ∑ e ∈ g.support, C (g.coeff e) * ∏ p : UpperPair12, num p ^ (e p) * den p ^ (d - e p)

private lemma aeval_clearContactDenom_eq {σ S : Type*} [Field S] [Algebra ℝ S]
    (φ : MvPolynomial σ ℝ →ₐ[ℝ] S) (num den : UpperPair12 → MvPolynomial σ ℝ)
    (hden : ∀ p : UpperPair12, φ (den p) ≠ 0)
    {d : ℕ} {g : MvPolynomial UpperPair12 ℝ} (hd : g.totalDegree ≤ d) :
    φ (clearContactDenom num den d g) =
      (∏ p : UpperPair12, φ (den p) ^ d) * aeval (fun p ↦ φ (num p) * (φ (den p))⁻¹) g := by
  conv_rhs => rw [g.as_sum]
  rw [clearContactDenom, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [map_mul, MvPolynomial.monomial_eq, map_mul, aeval_C]
  have hC : φ (C (g.coeff e)) = algebraMap ℝ S (g.coeff e) := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  rw [hC, mul_left_comm]
  congr 1
  have hrhs : (aeval (R := ℝ) fun p ↦ φ (num p) * (φ (den p))⁻¹) (e.prod fun n k ↦ X n ^ k) =
      ∏ p : UpperPair12, (φ (num p) * (φ (den p))⁻¹) ^ e p := by
    rw [Finsupp.prod, map_prod]; simp only [map_pow, aeval_X]
    exact Finset.prod_subset (Finset.subset_univ e.support) fun p _ hp ↦ by
      rw [Finsupp.notMem_support_iff.mp hp, pow_zero]
  rw [hrhs, ← Finset.prod_mul_distrib, map_prod]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hep : e p ≤ d := by
    by_cases hp : p ∈ e.support
    · exact (Finset.single_le_sum (f := fun j ↦ e j) (fun _ _ ↦ Nat.zero_le _) hp).trans
        ((MvPolynomial.le_totalDegree he).trans hd)
    · rw [Finsupp.notMem_support_iff.mp hp]; exact Nat.zero_le d
  have hsplit : d = (d - e p) + e p := (Nat.sub_add_cancel hep).symm
  have hdp := hden p
  rw [map_mul, map_pow, map_pow, mul_pow, inv_pow]
  conv_rhs => rw [hsplit, pow_add]
  field_simp

private noncomputable def slicePairDenPoly (p : UpperPair12) : MvPolynomial (Fin 66) ℝ :=
  ∏ m : Fin 4, slicePairQuadric p m

private noncomputable def slicePairNumPoly (p : UpperPair12) : MvPolynomial (Fin 66) ℝ :=
  ∑ m : Fin 4, ∏ m' ∈ Finset.univ.erase m, slicePairQuadric p m'

private lemma slicePairNum_div_den_field {F : Type*} [Field F] [Algebra ℝ F]
    (φ : MvPolynomial (Fin 66) ℝ →ₐ[ℝ] F) (p : UpperPair12)
    (hne : ∀ m : Fin 4, φ (slicePairQuadric p m) ≠ 0) :
    φ (slicePairDenPoly p) ≠ 0 ∧
      φ (slicePairNumPoly p) * (φ (slicePairDenPoly p))⁻¹ =
        ∑ m : Fin 4, (φ (slicePairQuadric p m))⁻¹ := by
  have hden : φ (slicePairDenPoly p) = ∏ m : Fin 4, φ (slicePairQuadric p m) := by
    simp [slicePairDenPoly]
  have hden_ne : φ (slicePairDenPoly p) ≠ 0 := by
    rw [hden]; exact Finset.prod_ne_zero_iff.mpr fun m _ ↦ hne m
  refine ⟨hden_ne, ?_⟩
  rw [slicePairNumPoly, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_prod, hden, ← Finset.mul_prod_erase Finset.univ (fun m' ↦ φ (slicePairQuadric p m'))
    (Finset.mem_univ m)]
  have hm := hne m
  have herase : ∏ x ∈ Finset.univ.erase m, φ (slicePairQuadric p x) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x _ ↦ hne x
  field_simp

private lemma exists_slice_coord_annihilator (idx : Fin 66) :
    ∃ P : Polynomial (MvPolynomial UpperPair12 ℝ), P ≠ 0 ∧
      ∀ u : Fin 66 → ℝ, IsNonCoincident12 (sliceEmbed u) →
        Polynomial.eval (u idx) (P.map (eval (ambiguousContactMap12 (sliceEmbed u)))) = 0 := by
  have halgS : Algebra.IsAlgebraic (aeval (R := ℝ) ratContact).range SliceRatField :=
    (MvPolynomial.aeval_range (R := ℝ) (f := ratContact)).symm ▸ isAlgebraic_ratContact
  obtain ⟨qS, hqS_ne, hqS_root⟩ :=
    halgS.1 (algebraMap (MvPolynomial (Fin 66) ℝ) SliceRatField (X idx))
  have hsurj : Function.Surjective (aeval (R := ℝ) ratContact).rangeRestrict :=
    fun y ↦ let ⟨g, hg⟩ := y.2; ⟨g, Subtype.ext hg⟩
  obtain ⟨P, hP_map⟩ :=
    Polynomial.map_surjective (aeval (R := ℝ) ratContact).rangeRestrict.toRingHom hsurj qS
  have hP_ne : P ≠ 0 := fun h0 ↦ hqS_ne (by rw [← hP_map, h0, Polynomial.map_zero])
  have hrat_root :
      Polynomial.eval (algebraMap (MvPolynomial (Fin 66) ℝ) SliceRatField (X idx))
        (P.map (aeval (R := ℝ) ratContact).toRingHom) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hqS_root
    have hmap_comp : P.map (aeval (R := ℝ) ratContact).toRingHom =
        qS.map (algebraMap (aeval (R := ℝ) ratContact).range SliceRatField) := by
      rw [← hP_map, Polynomial.map_map]; rfl
    rwa [hmap_comp]
  let dMax : ℕ := P.support.sup fun n ↦ (P.coeff n).totalDegree
  let φK : MvPolynomial (Fin 66) ℝ →ₐ[ℝ] SliceRatField :=
    IsScalarTower.toAlgHom ℝ (MvPolynomial (Fin 66) ℝ) SliceRatField
  have hquadK_ne (p : UpperPair12) (m : Fin 4) : φK (slicePairQuadric p m) ≠ 0 := fun h0 ↦ by
    have hpol0 : slicePairQuadric p m = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin 66) ℝ) SliceRatField (by simpa [φK] using h0)
    dsimp only [slicePairQuadric] at hpol0
    exact witness_distSq_ne_zero p m (by rw [hpol0, map_zero])
  have hdenK (p : UpperPair12) := slicePairNum_div_den_field φK p (hquadK_ne p)
  have hdivK : (fun p ↦ φK (slicePairNumPoly p) * (φK (slicePairDenPoly p))⁻¹) = ratContact :=
    funext fun p ↦ (hdenK p).2
  let clearedPoly : MvPolynomial (Fin 66) ℝ :=
    ∑ n ∈ P.support,
      clearContactDenom slicePairNumPoly slicePairDenPoly dMax (P.coeff n) * X idx ^ n
  have hcleared_eq_zero : clearedPoly = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin 66) ℝ) SliceRatField
    rw [map_zero]; change φK clearedPoly = 0
    simp only [clearedPoly, map_sum, map_mul, map_pow]
    have hterm (n : ℕ) (hn : n ∈ P.support) :
        φK (clearContactDenom slicePairNumPoly slicePairDenPoly dMax (P.coeff n)) =
          (∏ p : UpperPair12, φK (slicePairDenPoly p) ^ dMax) *
            aeval ratContact (P.coeff n) := by
      rw [aeval_clearContactDenom_eq φK slicePairNumPoly slicePairDenPoly (fun p ↦ (hdenK p).1)
        (Finset.le_sup (f := fun k ↦ (P.coeff k).totalDegree) hn), hdivK]
    calc ∑ n ∈ P.support,
            φK (clearContactDenom slicePairNumPoly slicePairDenPoly dMax (P.coeff n)) *
              φK (X idx) ^ n
        = (∏ p : UpperPair12, φK (slicePairDenPoly p) ^ dMax) *
            ∑ n ∈ P.support, aeval ratContact (P.coeff n) * φK (X idx) ^ n := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [hterm n hn, mul_assoc]
      _ = (∏ p : UpperPair12, φK (slicePairDenPoly p) ^ dMax) *
            Polynomial.eval (φK (X idx)) (P.map (aeval (R := ℝ) ratContact).toRingHom) := by
          congr 1; rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]; rfl
      _ = 0 := mul_eq_zero_of_right _ hrat_root
  refine ⟨P, hP_ne, fun u hu ↦ ?_⟩
  let φu : MvPolynomial (Fin 66) ℝ →ₐ[ℝ] ℝ := aeval u
  have hquad_u_ne : ∀ (p : UpperPair12) (m : Fin 4), φu (slicePairQuadric p m) ≠ 0 := by
    simpa [φu, slicePairQuadric] using (isNonCoincident12_sliceEmbed_iff u).mp hu
  have hden_u (p : UpperPair12) := slicePairNum_div_den_field φu p (hquad_u_ne p)
  have hdiv_u : (fun p ↦ φu (slicePairNumPoly p) * (φu (slicePairDenPoly p))⁻¹) =
      ambiguousContactMap12 (sliceEmbed u) := by
    ext p; rw [(hden_u p).2, ambiguousContactMap12_sliceEmbed_apply]; rfl
  have heval_zero : φu clearedPoly = 0 := by rw [hcleared_eq_zero, map_zero]
  have hprod_u_ne : (∏ p : UpperPair12, φu (slicePairDenPoly p) ^ dMax) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ ↦ pow_ne_zero dMax (hden_u p).1
  have hfactor : φu clearedPoly = (∏ p : UpperPair12, φu (slicePairDenPoly p) ^ dMax) *
      Polynomial.eval (u idx) (P.map (eval (ambiguousContactMap12 (sliceEmbed u)))) := by
    simp only [clearedPoly, map_sum, map_mul, map_pow]
    have hX : φu (X idx) = u idx := by simp [φu]
    calc ∑ n ∈ P.support,
            φu (clearContactDenom slicePairNumPoly slicePairDenPoly dMax (P.coeff n)) *
              φu (X idx) ^ n
        = ∑ n ∈ P.support,
            ((∏ p : UpperPair12, φu (slicePairDenPoly p) ^ dMax) *
              eval (ambiguousContactMap12 (sliceEmbed u)) (P.coeff n)) * (u idx) ^ n := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [aeval_clearContactDenom_eq φu slicePairNumPoly slicePairDenPoly (fun p ↦ (hden_u p).1)
            (Finset.le_sup (f := fun k ↦ (P.coeff k).totalDegree) hn), hdiv_u, hX]
          rfl
      _ = (∏ p : UpperPair12, φu (slicePairDenPoly p) ^ dMax) *
            Polynomial.eval (u idx) (P.map (eval (ambiguousContactMap12 (sliceEmbed u)))) := by
          rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ ↦ mul_assoc _ _ _
  rw [hfactor, mul_eq_zero] at heval_zero
  exact heval_zero.resolve_left hprod_u_ne

/-! ### Principal Basic-Open Helpers (Zariski and Euclidean Topologies) -/

private lemma continuous_mvPoly_eval {σ : Type*} (p : MvPolynomial σ ℝ) :
    Continuous (fun x : σ → ℝ ↦ eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa using continuous_const
  | add q₁ q₂ h₁ h₂ =>
    simp only [map_add]
    exact h₁.add h₂
  | mul_X q i hq =>
    simp only [map_mul, eval_X]
    exact hq.mul (continuous_apply i)

private lemma isOpen_and_dense_principal_pi {σ : Type*} [Finite σ]
    {p : MvPolynomial σ ℝ} (hp : p ≠ 0) :
    @IsOpen (σ → ℝ) (Module.zariskiTopology ℝ (σ → ℝ)) {x : σ → ℝ | eval x p ≠ 0} ∧
    @Dense (σ → ℝ) (Module.zariskiTopology ℝ (σ → ℝ)) {x : σ → ℝ | eval x p ≠ 0} ∧
    IsOpen {x : σ → ℝ | eval x p ≠ 0} ∧
    Dense {x : σ → ℝ | eval x p ≠ 0} ∧
    {x : σ → ℝ | eval x p ≠ 0}.Nonempty := by
  let b : Module.Basis σ ℝ (σ → ℝ) := Module.Basis.ofEquivFun (LinearEquiv.refl ℝ (σ → ℝ))
  have hb : ∀ x : σ → ℝ, b.equivFun x = x := fun x ↦ by
    rw [Module.Basis.equivFun_ofEquivFun]; rfl
  have hzar_open :
      @IsOpen (σ → ℝ) (Module.zariskiTopology ℝ (σ → ℝ)) {x : σ → ℝ | eval x p ≠ 0} := by
    simpa only [hb] using Module.isOpen_zariski_principal b p
  have hne : {x : σ → ℝ | eval x p ≠ 0}.Nonempty := by
    simpa only [hb] using Module.nonempty_principal_of_ne_zero b hp
  have hzar_dense :
      @Dense (σ → ℝ) (Module.zariskiTopology ℝ (σ → ℝ)) {x : σ → ℝ | eval x p ≠ 0} :=
    Module.dense_of_isOpen_zariski hzar_open hne
  have heuc_open : IsOpen {x : σ → ℝ | eval x p ≠ 0} :=
    isOpen_compl_singleton.preimage (continuous_mvPoly_eval p)
  have heuc_dense : Dense {x : σ → ℝ | eval x p ≠ 0} := by
    rw [dense_iff_inter_open]
    intro W hW hWne
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    refine hp (MvPolynomial.eval_eq_zero_of_eq_zero_on_nonempty_interior
      (by rwa [hW.interior_eq]) fun x hxW ↦ ?_)
    by_contra hpx
    exact Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨hxW, hpx⟩
  exact ⟨hzar_open, hzar_dense, heuc_open, heuc_dense, hne⟩

/-! ### Noisy Finite Identifiability -/

private noncomputable def sliceCoordAnnihilator (idx : Fin 66) :
    Polynomial (MvPolynomial UpperPair12 ℝ) :=
  (exists_slice_coord_annihilator idx).choose

private lemma sliceCoordAnnihilator_ne_zero (idx : Fin 66) :
    sliceCoordAnnihilator idx ≠ 0 :=
  (exists_slice_coord_annihilator idx).choose_spec.1

private lemma sliceCoordAnnihilator_eval_eq_zero (idx : Fin 66) (u : Fin 66 → ℝ)
    (hu : IsNonCoincident12 (sliceEmbed u)) :
    Polynomial.eval (u idx)
      ((sliceCoordAnnihilator idx).map (eval (ambiguousContactMap12 (sliceEmbed u)))) = 0 :=
  (exists_slice_coord_annihilator idx).choose_spec.2 u hu

private noncomputable def noisyLeadProdPoly : MvPolynomial UpperPair12 ℝ :=
  ∏ idx : Fin 66, (sliceCoordAnnihilator idx).leadingCoeff

private lemma noisyLeadProdPoly_ne_zero : noisyLeadProdPoly ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun idx _ ↦
    Polynomial.leadingCoeff_ne_zero.mpr (sliceCoordAnnihilator_ne_zero idx)

/-- Explicit Zariski-open dense and Euclidean-open dense parameter set `V ⊆ UpperPair12 → ℝ` of
`66`-tuples of noisy contact observations for which the `α = -2` ambiguous contact system has
finitely many solutions up to rigid transformations. -/
noncomputable def noisyGenericSet12 : Set (UpperPair12 → ℝ) :=
  {c : UpperPair12 → ℝ | eval c noisyLeadProdPoly ≠ 0}

private lemma mem_noisyGenericSet12_iff (c : UpperPair12 → ℝ) :
    c ∈ noisyGenericSet12 ↔ eval c noisyLeadProdPoly ≠ 0 := by
  rfl

/-- Every vector `c ∈ noisyGenericSet12` has finitely many `α = -2` ambiguous solutions modulo
both full Euclidean rigid motions (`rigidSetoid12`) and proper rigid motions
(`properRigidSetoid12`). -/
theorem finite_orbits_of_mem_noisyGenericSet12 {c : UpperPair12 → ℝ}
    (hc : c ∈ noisyGenericSet12) :
    (Quotient.mk rigidSetoid12 '' ambiguousSolSet12 c).Finite ∧
      (Quotient.mk properRigidSetoid12 '' ambiguousSolSet12 c).Finite := by
  classical
  have hprod_ne : ∏ idx : Fin 66, eval c (sliceCoordAnnihilator idx).leadingCoeff ≠ 0 := by
    rw [mem_noisyGenericSet12_iff, noisyLeadProdPoly, map_prod] at hc
    exact hc
  have hmap_ne (idx : Fin 66) : (sliceCoordAnnihilator idx).map (eval c) ≠ 0 := by
    have hlead_ne : eval c (sliceCoordAnnihilator idx).leadingCoeff ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp hprod_ne) idx (Finset.mem_univ idx)
    intro h0
    have hc_deg := congrArg (fun q : Polynomial ℝ ↦ q.coeff (sliceCoordAnnihilator idx).natDegree)
      h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at hc_deg
    exact hlead_ne hc_deg
  let rootBox : Set (Fin 66 → ℝ) :=
    Set.univ.pi fun idx ↦ (((sliceCoordAnnihilator idx).map (eval c)).roots.toFinset : Set ℝ)
  have hbox_fin : rootBox.Finite := Set.Finite.pi fun _ ↦ Finset.finite_toSet _
  have hslice_sub : {u : Fin 66 → ℝ | sliceEmbed u ∈ ambiguousSolSet12 c} ⊆ rootBox := by
    intro u hu idx _
    obtain ⟨hu_nc, hu_map⟩ := mem_ambiguousSolSet12_iff.mp hu
    have hroot : Polynomial.IsRoot ((sliceCoordAnnihilator idx).map (eval c)) (u idx) := by
      rw [Polynomial.IsRoot.def, ← hu_map]
      exact sliceCoordAnnihilator_eval_eq_zero idx u hu_nc
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hmap_ne idx)).mpr hroot)
  have hslice_fin : {u : Fin 66 → ℝ | sliceEmbed u ∈ ambiguousSolSet12 c}.Finite :=
    hbox_fin.subset hslice_sub
  have hfull_fin : (Quotient.mk rigidSetoid12 '' ambiguousSolSet12 c).Finite := by
    refine (hslice_fin.image fun u ↦ Quotient.mk rigidSetoid12 (sliceEmbed u)).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨u, hrel⟩ := exists_rigidEquiv12_sliceEmbed q
    have hu_mem : sliceEmbed u ∈ ambiguousSolSet12 c :=
      (hrel.mem_ambiguousSolSet12_iff_of_equiv).mp hq
    exact ⟨u, hu_mem, Quotient.sound ((rigidSetoid12_rel _ _).mpr hrel.symm)⟩
  exact ⟨hfull_fin, (finite_quotient_rigidSetoid12_iff_properRigidSetoid12 _).mp hfull_fin⟩

/-! ### Noiseless Pullback to `(ℝ³)²⁴` and Non-Vacuity -/

/-- Index type `Fin 12 × Bool × Fin 3` for the `72` real coordinates of `Config12`. -/
abbrev ConfigIdx72 : Type := Fin 12 × Bool × Fin 3

private def configToCoord72 (q : Config12) (idx : ConfigIdx72) : ℝ :=
  if idx.2.1 then ((q idx.1).2).ofLp idx.2.2 else ((q idx.1).1).ofLp idx.2.2

private def coord72ToConfig (x : ConfigIdx72 → ℝ) : Config12 :=
  fun i ↦
    (WithLp.toLp 2 (fun c : Fin 3 ↦ x (i, false, c)),
     WithLp.toLp 2 (fun c : Fin 3 ↦ x (i, true, c)))

private noncomputable def configLinearEquiv72 : Config12 ≃ₗ[ℝ] (ConfigIdx72 → ℝ) where
  toFun := configToCoord72
  invFun := coord72ToConfig
  left_inv q := by
    ext i : 1
    exact Prod.ext (WithLp.ofLp_injective 2 (funext fun _ ↦ rfl))
      (WithLp.ofLp_injective 2 (funext fun _ ↦ rfl))
  right_inv x := by ext ⟨_, b, _⟩; cases b <;> rfl
  map_add' _ _ := by ext ⟨_, b, _⟩; cases b <;> rfl
  map_smul' _ _ := by ext ⟨_, b, _⟩; cases b <;> rfl

private noncomputable def configHomeomorph72 : Config12 ≃ₜ (ConfigIdx72 → ℝ) where
  toEquiv := configLinearEquiv72.toEquiv
  continuous_toFun := by
    refine continuous_pi fun ⟨i, b, c⟩ ↦ ?_
    cases b
    · exact (continuous_apply c).comp
        ((PiLp.continuous_ofLp 2 _).comp (Continuous.fst (continuous_apply i)))
    · exact (continuous_apply c).comp
        ((PiLp.continuous_ofLp 2 _).comp (Continuous.snd (continuous_apply i)))
  continuous_invFun := by
    refine continuous_pi fun i ↦ Continuous.prodMk ?_ ?_
    · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c ↦ continuous_apply (i, false, c))
    · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c ↦ continuous_apply (i, true, c))

private noncomputable def beadCoordPoly72 (k : Fin 24) (c : Fin 3) :
    MvPolynomial ConfigIdx72 ℝ :=
  X (⟨k.1 / 2, by omega⟩, decide (k.1 % 2 = 1), c)

private noncomputable def slicePullback72 :
    MvPolynomial ConfigIdx72 ℝ →ₐ[ℝ] MvPolynomial (Fin 66) ℝ :=
  aeval fun ⟨i, b, c⟩ ↦
    if b then sliceCoordPoly ℝ ⟨2 * i.1 + 1, by omega⟩ c
    else sliceCoordPoly ℝ ⟨2 * i.1, by omega⟩ c

private lemma slicePullback72_beadCoordPoly72 (k : Fin 24) (c : Fin 3) :
    slicePullback72 (beadCoordPoly72 k c) = sliceCoordPoly ℝ k c := by
  simp only [beadCoordPoly72, slicePullback72, aeval_X]
  by_cases hodd : k.1 % 2 = 1
  · simp only [hodd, decide_true, ↓reduceIte]
    congr 1; exact Fin.ext (by dsimp; omega)
  · simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte]
    congr 1; exact Fin.ext (by dsimp; omega)

private noncomputable def configPairQuadric72 (p : UpperPair12) (m : Fin 4) :
    MvPolynomial ConfigIdx72 ℝ :=
  ∑ c : Fin 3,
    (beadCoordPoly72 (pairFourBeads p m).1 c - beadCoordPoly72 (pairFourBeads p m).2 c) ^ 2

private lemma slicePullback72_configPairQuadric72 (p : UpperPair12) (m : Fin 4) :
    slicePullback72 (configPairQuadric72 p m) = slicePairQuadric p m := by
  simp [configPairQuadric72, slicePairQuadric, sliceDistSqPoly_def,
    slicePullback72_beadCoordPoly72]

private lemma eval_configPairQuadric72_eq_norm_sq (q : Config12) (p : UpperPair12) :
    eval (configToCoord72 q) (configPairQuadric72 p 0) = ‖(q p.1.1).1 - (q p.1.2).1‖ ^ 2 ∧
    eval (configToCoord72 q) (configPairQuadric72 p 1) = ‖(q p.1.1).1 - (q p.1.2).2‖ ^ 2 ∧
    eval (configToCoord72 q) (configPairQuadric72 p 2) = ‖(q p.1.1).2 - (q p.1.2).1‖ ^ 2 ∧
    eval (configToCoord72 q) (configPairQuadric72 p 3) = ‖(q p.1.1).2 - (q p.1.2).2‖ ^ 2 := by
  have hnorm (x y : EuclideanSpace ℝ (Fin 3)) :
      ‖x - y‖ ^ 2 = ∑ c : Fin 3, (x.ofLp c - y.ofLp c) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [sq]
  have hfst (i : Fin 12) (c : Fin 3) :
      eval (configToCoord72 q) (beadCoordPoly72 ⟨2 * i.1, by omega⟩ c) = ((q i).1).ofLp c := by
    have hmod : ¬ (2 * i.1) % 2 = 1 := by omega
    have hi : (⟨2 * i.1 / 2, by omega⟩ : Fin 12) = i := Fin.ext (by dsimp; omega)
    rw [beadCoordPoly72, eval_X, configToCoord72]
    simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte, hi]
  have hsnd (i : Fin 12) (c : Fin 3) :
      eval (configToCoord72 q) (beadCoordPoly72 ⟨2 * i.1 + 1, by omega⟩ c) = ((q i).2).ofLp c := by
    have hmod : (2 * i.1 + 1) % 2 = 1 := by omega
    have hi : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin 12) = i := Fin.ext (by dsimp; omega)
    rw [beadCoordPoly72, eval_X, configToCoord72]
    simp only [hmod, decide_true, ↓reduceIte, hi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [configPairQuadric72]; simp only [pairFourBeads_zero, map_sum, map_pow, map_sub, hnorm,
      hfst]
  · rw [configPairQuadric72]; simp only [pairFourBeads_one, map_sum, map_pow, map_sub, hnorm,
      hfst, hsnd]
  · rw [configPairQuadric72]; simp only [pairFourBeads_two, map_sum, map_pow, map_sub, hnorm,
      hfst, hsnd]
  · rw [configPairQuadric72]; simp only [pairFourBeads_three, map_sum, map_pow, map_sub, hnorm,
      hsnd]

private noncomputable def configPairDenPoly72 (p : UpperPair12) :
    MvPolynomial ConfigIdx72 ℝ :=
  ∏ m : Fin 4, configPairQuadric72 p m

private noncomputable def configPairNumPoly72 (p : UpperPair12) :
    MvPolynomial ConfigIdx72 ℝ :=
  ∑ m : Fin 4, ∏ m' ∈ Finset.univ.erase m, configPairQuadric72 p m'

private noncomputable def noiselessNumPoly72 : MvPolynomial ConfigIdx72 ℝ :=
  clearContactDenom configPairNumPoly72 configPairDenPoly72
    noisyLeadProdPoly.totalDegree noisyLeadProdPoly

private lemma noiselessNumPoly72_ne_zero : noiselessNumPoly72 ≠ 0 := by
  intro h0
  let φK : MvPolynomial (Fin 66) ℝ →ₐ[ℝ] SliceRatField :=
    IsScalarTower.toAlgHom ℝ (MvPolynomial (Fin 66) ℝ) SliceRatField
  let ψ72 : MvPolynomial ConfigIdx72 ℝ →ₐ[ℝ] SliceRatField := φK.comp slicePullback72
  have hden72 (p : UpperPair12) : ψ72 (configPairDenPoly72 p) = φK (slicePairDenPoly p) := by
    simp [ψ72, configPairDenPoly72, slicePairDenPoly, slicePullback72_configPairQuadric72]
  have hnum72 (p : UpperPair12) : ψ72 (configPairNumPoly72 p) = φK (slicePairNumPoly p) := by
    simp [ψ72, configPairNumPoly72, slicePairNumPoly, slicePullback72_configPairQuadric72]
  have hquadK_ne (p : UpperPair12) (m : Fin 4) : φK (slicePairQuadric p m) ≠ 0 := by
    intro hz
    have hpol0 : slicePairQuadric p m = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin 66) ℝ) SliceRatField (by simpa [φK] using hz)
    dsimp only [slicePairQuadric] at hpol0
    exact witness_distSq_ne_zero p m (by rw [hpol0, map_zero])
  have hdenK (p : UpperPair12) := slicePairNum_div_den_field φK p (hquadK_ne p)
  have hψ_eval := aeval_clearContactDenom_eq ψ72 configPairNumPoly72 configPairDenPoly72
    (fun p ↦ by rw [hden72]; exact (hdenK p).1) (le_refl noisyLeadProdPoly.totalDegree)
  change ψ72 noiselessNumPoly72 = _ at hψ_eval
  rw [h0, map_zero] at hψ_eval
  have hdiv : (fun p ↦ ψ72 (configPairNumPoly72 p) * (ψ72 (configPairDenPoly72 p))⁻¹) =
      ratContact := funext fun p ↦ by rw [hnum72, hden72]; exact (hdenK p).2
  rw [hdiv] at hψ_eval
  have hprod_ne : (∏ p : UpperPair12, ψ72 (configPairDenPoly72 p) ^
      noisyLeadProdPoly.totalDegree) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ ↦
      pow_ne_zero _ (by rw [hden72]; exact (hdenK p).1)
  have haeval_ne : aeval ratContact noisyLeadProdPoly ≠ 0 := fun hz ↦
    noisyLeadProdPoly_ne_zero
      (algebraicIndependent_iff_injective_aeval.mp algebraicIndependent_ratContact
        (by rwa [map_zero]))
  exact mul_ne_zero hprod_ne haeval_ne hψ_eval.symm

private noncomputable def configCollisionPoly72 : MvPolynomial ConfigIdx72 ℝ :=
  ∏ p : UpperPair12, configPairDenPoly72 p

private noncomputable def tetraDetPoly72 : MvPolynomial ConfigIdx72 ℝ :=
  (Matrix.of ![
    fun c : Fin 3 ↦ X (0, true, c) - X (0, false, c),
    fun c : Fin 3 ↦ X (1, false, c) - X (0, false, c),
    fun c : Fin 3 ↦ X (1, true, c) - X (0, false, c)]).det

private lemma eval_tetraDetPoly72 (q : Config12) :
    eval (configToCoord72 q) tetraDetPoly72 = initialTetraDet q := by
  rw [tetraDetPoly72, initialTetraDet_def, Matrix.det_fin_three, Matrix.det_fin_three]
  simp [configToCoord72]

private noncomputable def noiselessMasterPoly72 : MvPolynomial ConfigIdx72 ℝ :=
  noiselessNumPoly72 * configCollisionPoly72 * tetraDetPoly72

private lemma noiselessMasterPoly72_ne_zero : noiselessMasterPoly72 ≠ 0 := by
  have hcol_ne : configCollisionPoly72 ≠ 0 := by
    intro h0
    have hev := congrArg (eval (configToCoord72 witnessConfig12)) h0
    simp only [map_zero, configCollisionPoly72, configPairDenPoly72, map_prod] at hev
    obtain ⟨p, -, hp⟩ := Finset.prod_eq_zero_iff.mp hev
    obtain ⟨m, -, hm⟩ := Finset.prod_eq_zero_iff.mp hp
    obtain ⟨h0w, h1w, h2w, h3w⟩ := eval_configPairQuadric72_eq_norm_sq witnessConfig12 p
    obtain ⟨n0, n1, n2, n3⟩ := (isNonCoincident12_def _).mp isNonCoincident12_witnessConfig12 p
    fin_cases m
    · exact n0 (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h0w ▸ hm))))
    · exact n1 (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h1w ▸ hm))))
    · exact n2 (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h2w ▸ hm))))
    · exact n3 (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h3w ▸ hm))))
  have htet_ne : tetraDetPoly72 ≠ 0 := by
    intro h0
    have hev := congrArg (eval (configToCoord72 witnessConfig12)) h0
    rw [eval_tetraDetPoly72, initialTetraDet_witnessConfig12, map_zero] at hev
    exact one_ne_zero hev
  exact mul_ne_zero (mul_ne_zero noiselessNumPoly72_ne_zero hcol_ne) htet_ne

/-- Explicit Zariski-open dense and Euclidean-open dense subset `U ⊆ Config12` of non-coincident,
non-coplanar `12`-locus diploid configurations whose exact `α = -2` ambiguous contact fiber has
finitely many solutions up to rigid transformations. -/
noncomputable def noiselessGenericSet12 : Set Config12 :=
  {q : Config12 | eval (configToCoord72 q) noiselessMasterPoly72 ≠ 0}

private lemma mem_noiselessGenericSet12_iff (q : Config12) :
    q ∈ noiselessGenericSet12 ↔ eval (configToCoord72 q) noiselessMasterPoly72 ≠ 0 := by
  rfl

/-- Every configuration `qStar ∈ noiselessGenericSet12` is non-coincident, non-coplanar, affinely
spans `ℝ³`, belongs to its own exact `α = -2` contact fiber, maps into `noisyGenericSet12`, and has
finitely many ambiguous contact solutions modulo both `rigidSetoid12` and
`properRigidSetoid12`. -/
theorem properties_of_mem_noiselessGenericSet12 {qStar : Config12}
    (hq : qStar ∈ noiselessGenericSet12) :
    IsNonCoincident12 qStar ∧
    ¬ Coplanar ℝ (allBeads12 qStar) ∧
    affineSpan ℝ (allBeads12 qStar) = ⊤ ∧
    qStar ∈ ambiguousSolSet12 (ambiguousContactMap12 qStar) ∧
    ambiguousContactMap12 qStar ∈ noisyGenericSet12 ∧
    (Quotient.mk rigidSetoid12 '' ambiguousSolSet12 (ambiguousContactMap12 qStar)).Finite ∧
    (Quotient.mk properRigidSetoid12 '' ambiguousSolSet12 (ambiguousContactMap12 qStar)).Finite :=
  by
  have hmul :
      eval (configToCoord72 qStar) noiselessNumPoly72 *
        eval (configToCoord72 qStar) configCollisionPoly72 *
        eval (configToCoord72 qStar) tetraDetPoly72 ≠ 0 := by
    rw [mem_noiselessGenericSet12_iff, noiselessMasterPoly72, map_mul, map_mul] at hq
    exact hq
  have hnum_ne : eval (configToCoord72 qStar) noiselessNumPoly72 ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul hmul)
  have hcol_ne : eval (configToCoord72 qStar) configCollisionPoly72 ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hmul)
  have htet_ne : initialTetraDet qStar ≠ 0 := by
    rw [← eval_tetraDetPoly72]
    exact right_ne_zero_of_mul hmul
  have hquad_ne (p : UpperPair12) (m : Fin 4) :
      eval (configToCoord72 qStar) (configPairQuadric72 p m) ≠ 0 := by
    simp only [configCollisionPoly72, configPairDenPoly72, map_prod] at hcol_ne
    have hp := (Finset.prod_ne_zero_iff.mp hcol_ne) p (Finset.mem_univ p)
    exact (Finset.prod_ne_zero_iff.mp hp) m (Finset.mem_univ m)
  have hnc : IsNonCoincident12 qStar := by
    rw [isNonCoincident12_def]
    intro p
    obtain ⟨e0, e1, e2, e3⟩ := eval_configPairQuadric72_eq_norm_sq qStar p
    have hne_of_sq {x y : EuclideanSpace ℝ (Fin 3)} (h : ‖x - y‖ ^ 2 ≠ 0) : x ≠ y :=
      fun heq ↦ h (by simp [heq])
    exact ⟨hne_of_sq (e0 ▸ hquad_ne p 0),
      hne_of_sq (e1 ▸ hquad_ne p 1),
      hne_of_sq (e2 ▸ hquad_ne p 2),
      hne_of_sq (e3 ▸ hquad_ne p 3)⟩
  have hmem_V : ambiguousContactMap12 qStar ∈ noisyGenericSet12 := by
    let φq : MvPolynomial ConfigIdx72 ℝ →ₐ[ℝ] ℝ := aeval (configToCoord72 qStar)
    have hden_q (p : UpperPair12) :
        φq (configPairDenPoly72 p) ≠ 0 ∧
          φq (configPairNumPoly72 p) * (φq (configPairDenPoly72 p))⁻¹ =
            ambiguousContactMap12 qStar p := by
      have hden_eq : φq (configPairDenPoly72 p) =
          ∏ m : Fin 4, φq (configPairQuadric72 p m) := by
        simp [configPairDenPoly72]
      have hden_nz : φq (configPairDenPoly72 p) ≠ 0 := by
        rw [hden_eq]
        exact Finset.prod_ne_zero_iff.mpr fun m _ ↦ hquad_ne p m
      refine ⟨hden_nz, ?_⟩
      have hsum : φq (configPairNumPoly72 p) * (φq (configPairDenPoly72 p))⁻¹ =
          ∑ m : Fin 4, (φq (configPairQuadric72 p m))⁻¹ := by
        rw [configPairNumPoly72, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [map_prod, hden_eq, ← Finset.mul_prod_erase Finset.univ
          (fun m' ↦ φq (configPairQuadric72 p m')) (Finset.mem_univ m)]
        have hm : φq (configPairQuadric72 p m) ≠ 0 := hquad_ne p m
        have her : ∏ x ∈ Finset.univ.erase m, φq (configPairQuadric72 p x) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun x _ ↦ hquad_ne p x
        field_simp
      obtain ⟨e0, e1, e2, e3⟩ := eval_configPairQuadric72_eq_norm_sq qStar p
      rw [hsum, Fin.sum_univ_four, ambiguousContactMap12_eq_inv_sq]
      simp only [φq, MvPolynomial.aeval_eq_eval]
      rw [e0, e1, e2, e3]
    have hclear := aeval_clearContactDenom_eq φq configPairNumPoly72 configPairDenPoly72
      (fun p ↦ (hden_q p).1) (le_refl noisyLeadProdPoly.totalDegree)
    have hdiv_eq :
        (fun p ↦ φq (configPairNumPoly72 p) * (φq (configPairDenPoly72 p))⁻¹) =
          ambiguousContactMap12 qStar :=
      funext fun p ↦ (hden_q p).2
    rw [hdiv_eq] at hclear
    change eval (configToCoord72 qStar) noiselessNumPoly72 =
      (∏ p : UpperPair12, φq (configPairDenPoly72 p) ^ noisyLeadProdPoly.totalDegree) *
        eval (ambiguousContactMap12 qStar) noisyLeadProdPoly at hclear
    rw [mem_noisyGenericSet12_iff]
    exact right_ne_zero_of_mul (hclear ▸ hnum_ne)
  obtain ⟨hfin_full, hfin_prop⟩ := finite_orbits_of_mem_noisyGenericSet12 hmem_V
  exact ⟨hnc, not_coplanar_allBeads12_of_initialTetraDet_ne_zero htet_ne,
    affineSpan_allBeads12_eq_top_of_initialTetraDet_ne_zero htet_ne,
    mem_ambiguousSolSet12_iff.mpr ⟨hnc, rfl⟩, hmem_V, hfin_full, hfin_prop⟩

/-- `noisyGenericSet12` is open and dense in both the Zariski and Euclidean topologies on
`UpperPair12 → ℝ` (`ℝ⁶⁶`), and every `c ∈ noisyGenericSet12` has finitely many `α = -2` ambiguous
contact solutions modulo both full Euclidean rigid transformations and proper rigid motions. -/
theorem ambiguous_noisy_finite_identifiability :
    ∃ V : Set (UpperPair12 → ℝ),
      @IsOpen (UpperPair12 → ℝ) (Module.zariskiTopology ℝ (UpperPair12 → ℝ)) V ∧
      @Dense (UpperPair12 → ℝ) (Module.zariskiTopology ℝ (UpperPair12 → ℝ)) V ∧
      IsOpen V ∧
      Dense V ∧
      V.Nonempty ∧
      ∀ c ∈ V,
        (Quotient.mk rigidSetoid12 '' ambiguousSolSet12 c).Finite ∧
        (Quotient.mk properRigidSetoid12 '' ambiguousSolSet12 c).Finite := by
  obtain ⟨hzo, hzd, heo, hed, hne⟩ := isOpen_and_dense_principal_pi noisyLeadProdPoly_ne_zero
  exact ⟨noisyGenericSet12, hzo, hzd, heo, hed, hne,
    fun _ hc ↦ finite_orbits_of_mem_noisyGenericSet12 hc⟩

/-- `noiselessGenericSet12` is open and dense in both the Zariski and Euclidean topologies on
`Config12` (`(ℝ³)²⁴`), and for every `qStar ∈ noiselessGenericSet12`, `qStar` is non-coincident
and non-coplanar and the exact `α = -2` ambiguous contact system has finitely many solutions modulo
both full Euclidean rigid transformations and proper rigid motions. -/
theorem ambiguous_noiseless_finite_identifiability :
    ∃ U : Set Config12,
      @IsOpen Config12 (Module.zariskiTopology ℝ Config12) U ∧
      @Dense Config12 (Module.zariskiTopology ℝ Config12) U ∧
      IsOpen U ∧
      Dense U ∧
      U.Nonempty ∧
      ∀ qStar ∈ U,
        IsNonCoincident12 qStar ∧
        ¬ Coplanar ℝ (allBeads12 qStar) ∧
        affineSpan ℝ (allBeads12 qStar) = ⊤ ∧
        qStar ∈ ambiguousSolSet12 (ambiguousContactMap12 qStar) ∧
        (Quotient.mk rigidSetoid12 '' ambiguousSolSet12 (ambiguousContactMap12 qStar)).Finite ∧
        (Quotient.mk properRigidSetoid12 '' ambiguousSolSet12
          (ambiguousContactMap12 qStar)).Finite := by
  let b72 : Module.Basis ConfigIdx72 ℝ Config12 := Module.Basis.ofEquivFun configLinearEquiv72
  have hb72 : ∀ q : Config12, b72.equivFun q = configToCoord72 q := fun q ↦ by
    rw [Module.Basis.equivFun_ofEquivFun]; rfl
  have hzo : @IsOpen Config12 (Module.zariskiTopology ℝ Config12) noiselessGenericSet12 := by
    simpa only [noiselessGenericSet12, hb72] using
      Module.isOpen_zariski_principal b72 noiselessMasterPoly72
  have hne : noiselessGenericSet12.Nonempty := by
    simpa only [noiselessGenericSet12, hb72] using
      Module.nonempty_principal_of_ne_zero b72 noiselessMasterPoly72_ne_zero
  have hzd : @Dense Config12 (Module.zariskiTopology ℝ Config12) noiselessGenericSet12 :=
    Module.dense_of_isOpen_zariski hzo hne
  obtain ⟨-, -, heo_pi, hed_pi, -⟩ := isOpen_and_dense_principal_pi noiselessMasterPoly72_ne_zero
  have hpre :
      noiselessGenericSet12 =
        configHomeomorph72 ⁻¹' {x : ConfigIdx72 → ℝ | eval x noiselessMasterPoly72 ≠ 0} := rfl
  have heo : IsOpen noiselessGenericSet12 := by
    rw [hpre]
    exact heo_pi.preimage configHomeomorph72.continuous
  have hed : Dense noiselessGenericSet12 := by
    rw [dense_iff_inter_open]
    rintro W hW ⟨q₀, hq₀⟩
    have hW_pi : IsOpen (configHomeomorph72.symm ⁻¹' W) :=
      hW.preimage configHomeomorph72.symm.continuous
    have hne_pi : (configHomeomorph72.symm ⁻¹' W).Nonempty :=
      ⟨configHomeomorph72 q₀, by simpa using hq₀⟩
    obtain ⟨x, hxW, hxP⟩ := dense_iff_inter_open.mp hed_pi _ hW_pi hne_pi
    exact ⟨configHomeomorph72.symm x, hxW, by
      change eval (configHomeomorph72 (configHomeomorph72.symm x)) noiselessMasterPoly72 ≠ 0
      simpa using hxP⟩
  refine ⟨noiselessGenericSet12, hzo, hzd, heo, hed, hne, fun qStar hq ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, -, h6, h7⟩ := properties_of_mem_noiselessGenericSet12 hq
  exact ⟨h1, h2, h3, h4, h6, h7⟩

/-- Intended-domain non-vacuity witness: there exists a non-coincident, non-coplanar `12`-locus
diploid configuration `qStar ∈ noiselessGenericSet12` whose ambiguous contact vector
`c = ambiguousContactMap12 qStar` belongs to `noisyGenericSet12` and whose solution orbit set is
both nonempty and finite modulo `rigidSetoid12` and `properRigidSetoid12`. -/
theorem ambiguous_identifiability_nonvacuous :
    ∃ qStar ∈ noiselessGenericSet12,
      IsNonCoincident12 qStar ∧
      ¬ Coplanar ℝ (allBeads12 qStar) ∧
      ambiguousContactMap12 qStar ∈ noisyGenericSet12 ∧
      (Quotient.mk rigidSetoid12 '' ambiguousSolSet12 (ambiguousContactMap12 qStar)).Nonempty ∧
      (Quotient.mk rigidSetoid12 '' ambiguousSolSet12 (ambiguousContactMap12 qStar)).Finite ∧
      (Quotient.mk properRigidSetoid12 '' ambiguousSolSet12
        (ambiguousContactMap12 qStar)).Finite := by
  let b72 : Module.Basis ConfigIdx72 ℝ Config12 := Module.Basis.ofEquivFun configLinearEquiv72
  have hb72 : ∀ q : Config12, b72.equivFun q = configToCoord72 q := fun q ↦ by
    rw [Module.Basis.equivFun_ofEquivFun]; rfl
  obtain ⟨qStar, hq⟩ : noiselessGenericSet12.Nonempty := by
    simpa only [noiselessGenericSet12, hb72] using
      Module.nonempty_principal_of_ne_zero b72 noiselessMasterPoly72_ne_zero
  obtain ⟨hnc, hncop, -, hmem, hV, hfin1, hfin2⟩ := properties_of_mem_noiselessGenericSet12 hq
  exact ⟨qStar, hq, hnc, hncop, hV, ⟨Quotient.mk rigidSetoid12 qStar, qStar, hmem, rfl⟩,
    hfin1, hfin2⟩

/-! ### Failure of Finite Identifiability at Conversion Exponent `α = 2` -/

/-- The unphased (ambiguous) power-law contact map at positive exponent `α = 2`, assigning to each
strict upper-triangular locus pair `i < j` the sum of the four squared Euclidean distances between
`{x_i, y_i}` and `{x_j, y_j}`. -/
noncomputable def ambiguousPosTwoMap12 (q : Config12) (p : UpperPair12) : ℝ :=
  ‖(q p.1.1).1 - (q p.1.2).1‖ ^ 2 +
  ‖(q p.1.1).1 - (q p.1.2).2‖ ^ 2 +
  ‖(q p.1.1).2 - (q p.1.2).1‖ ^ 2 +
  ‖(q p.1.1).2 - (q p.1.2).2‖ ^ 2

/-- Definitional unfolding of `ambiguousPosTwoMap12`. -/
theorem ambiguousPosTwoMap12_def (q : Config12) (p : UpperPair12) :
    ambiguousPosTwoMap12 q p =
      ‖(q p.1.1).1 - (q p.1.2).1‖ ^ 2 +
      ‖(q p.1.1).1 - (q p.1.2).2‖ ^ 2 +
      ‖(q p.1.1).2 - (q p.1.2).1‖ ^ 2 +
      ‖(q p.1.1).2 - (q p.1.2).2‖ ^ 2 := by
  rfl

/-- Midpoint `(x_i + y_i) / 2 ∈ ℝ³` of the homologous bead pair at diploid locus `i`. -/
noncomputable def locusMidpoint (q : Config12) (i : Fin 12) : EuclideanSpace ℝ (Fin 3) :=
  (2 : ℝ)⁻¹ • ((q i).1 + (q i).2)

/-- Definitional unfolding of `locusMidpoint`. -/
theorem locusMidpoint_def (q : Config12) (i : Fin 12) :
    locusMidpoint q i = (2 : ℝ)⁻¹ • ((q i).1 + (q i).2) := by
  rfl

/-- Parallelogram decomposition of the `α = 2` ambiguous contact map: `ambiguousPosTwoMap12 q p`
depends only on the inter-locus midpoint distance `‖m_i - m_j‖` and the intra-locus homolog
separations `‖x_i - y_i‖` and `‖x_j - y_j‖`, completely losing the directional orientation of each
homolog displacement `(x_i - y_i) / 2`. -/
theorem ambiguousPosTwoMap12_eq_midpoint_decomp (q : Config12) (p : UpperPair12) :
    ambiguousPosTwoMap12 q p =
      4 * ‖locusMidpoint q p.1.1 - locusMidpoint q p.1.2‖ ^ 2 +
      ‖(q p.1.1).1 - (q p.1.1).2‖ ^ 2 +
      ‖(q p.1.2).1 - (q p.1.2).2‖ ^ 2 := by
  have hnorm (v : EuclideanSpace ℝ (Fin 3)) : ‖v‖ ^ 2 = ∑ c : Fin 3, (v.ofLp c) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [sq]
  simp only [ambiguousPosTwoMap12, hnorm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [locusMidpoint, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

/-- Independent orthogonal rotation of locus `0` around its midpoint `locusMidpoint q 0` by
`R ∈ Matrix.orthogonalGroup (Fin 3) ℝ`, keeping loci `1 .. 11` unchanged. -/
noncomputable def rotateLocusZero (q : Config12) (R : Matrix.orthogonalGroup (Fin 3) ℝ) :
    Config12 :=
  fun i ↦
    if i = 0 then
      let m := locusMidpoint q 0
      let h := (2 : ℝ)⁻¹ • ((q 0).1 - (q 0).2)
      (m + Matrix.toEuclideanLin R.1 h, m - Matrix.toEuclideanLin R.1 h)
    else q i

/-- Rotating locus `0` around `locusMidpoint q 0` by any orthogonal matrix preserves all `66`
entries of the `α = 2` ambiguous contact map `ambiguousPosTwoMap12`. -/
theorem ambiguousPosTwoMap12_rotateLocusZero (q : Config12)
    (R : Matrix.orthogonalGroup (Fin 3) ℝ) :
    ambiguousPosTwoMap12 (rotateLocusZero q R) = ambiguousPosTwoMap12 q := by
  have hmid (i : Fin 12) : locusMidpoint (rotateLocusZero q R) i = locusMidpoint q i := by
    by_cases hi : i = 0
    · subst hi
      apply WithLp.ofLp_injective 2
      ext c
      simp only [locusMidpoint, rotateLocusZero, ↓reduceIte, PiLp.smul_apply, PiLp.add_apply,
        PiLp.sub_apply, smul_eq_mul]
      ring
    · rw [locusMidpoint, rotateLocusZero, ite_eq_right hi]
      rfl
  have hsep (i : Fin 12) :
      ‖(rotateLocusZero q R i).1 - (rotateLocusZero q R i).2‖ = ‖(q i).1 - (q i).2‖ := by
    by_cases hi : i = 0
    · subst hi
      have hsub :
          (rotateLocusZero q R 0).1 - (rotateLocusZero q R 0).2 =
            Matrix.toEuclideanLin R.1 ((q 0).1 - (q 0).2) := by
        simp only [rotateLocusZero, ↓reduceIte]
        rw [add_sub_sub_cancel, ← two_smul ℝ, ← map_smul, smul_smul]
        norm_num
      rw [hsub, norm_toEuclideanLin_orthogonal R.1 R.2]
    · simp [rotateLocusZero, hi]
  ext p
  rw [ambiguousPosTwoMap12_eq_midpoint_decomp, ambiguousPosTwoMap12_eq_midpoint_decomp,
    hmid, hmid, hsep, hsep]

private def givens01 (c s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![c, -s, 0], ![s, c, 0], ![0, 0, 1]]

private def givens02 (c s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![c, 0, -s], ![0, 1, 0], ![s, 0, c]]

private lemma givens01_mem_orthogonalGroup {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    givens01 c s ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  apply Matrix.ext; intro i j
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
  dsimp only [givens01, Matrix.transpose]
  fin_cases i <;> fin_cases j <;> simp <;> linarith [hcs, mul_comm c s]

private lemma givens02_mem_orthogonalGroup {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    givens02 c s ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  apply Matrix.ext; intro i j
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
  dsimp only [givens02, Matrix.transpose]
  fin_cases i <;> fin_cases j <;> simp <;> linarith [hcs, mul_comm c s]

private noncomputable def basisMatrix3
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r k ↦ (b k).ofLp r

private lemma basisMatrix3_mem_orthogonalGroup
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    basisMatrix3 b ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
      (basisMatrix3 b)ᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  have hBTB : (basisMatrix3 b)ᵀ * basisMatrix3 b = 1 := by
    apply Matrix.ext; intro i j
    have hinner : inner ℝ (b i) (b j) = if i = j then 1 else 0 := by
      by_cases heq : i = j
      · subst heq; simp [b.orthonormal.1]
      · simp [b.orthonormal.2 heq, heq]
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [basisMatrix3, PiLp.inner_apply, mul_comm] using hinner
  exact ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr hBTB,
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr (by simpa using hBTB)⟩

private lemma toEuclideanLin_basisMatrix3_conj
    (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.toEuclideanLin (basisMatrix3 b * G * (basisMatrix3 b)ᵀ) (b 0) =
      G 0 0 • b 0 + G 1 0 • b 1 + G 2 0 • b 2 := by
  have hBT_b0 : (basisMatrix3 b)ᵀ *ᵥ (b 0).ofLp = ![1, 0, 0] := by
    ext i
    have hinner : inner ℝ (b i) (b 0) = if i = 0 then 1 else 0 := by
      by_cases heq : i = 0
      · subst heq; simp [b.orthonormal.1]
      · simp [b.orthonormal.2 heq, heq]
    have hmul : ((basisMatrix3 b)ᵀ *ᵥ (b 0).ofLp) i = inner ℝ (b i) (b 0) := by
      simp [basisMatrix3, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]
    rw [hmul, hinner]; fin_cases i <;> rfl
  apply WithLp.ofLp_injective 2; ext r
  change ((basisMatrix3 b * G * (basisMatrix3 b)ᵀ) *ᵥ (b 0).ofLp) r = _
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hBT_b0]
  simp [basisMatrix3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

private lemma exists_unit_orthogonal_fin3' (u₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ z : EuclideanSpace ℝ (Fin 3), ‖z‖ = 1 ∧ inner ℝ u₀ z = 0 := by
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-(u₀.ofLp 1), u₀.ofLp 0, 0]
  by_cases hw : w = 0
  · have h0 : u₀.ofLp 0 = 0 := by simpa [w] using congrArg (fun x ↦ x.ofLp 1) hw
    refine ⟨EuclideanSpace.single 0 1, by simp, ?_⟩
    rw [EuclideanSpace.inner_single_right]; simp [h0]
  · refine ⟨‖w‖⁻¹ • w,
      by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)], ?_⟩
    rw [inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecTail, Matrix.vecHead, Function.comp_apply, Fin.succ_zero_eq_one,
      RCLike.inner_apply, conj_trivial]
    ring

/-- For every non-coincident `12`-locus diploid configuration `q` satisfying `(q 0).1 ≠ (q 0).2`
and `locusMidpoint q 0 ≠ (q 1).1`, the set of non-coincident configurations realizing the same
`α = 2` ambiguous contact counts `ambiguousPosTwoMap12 q` decomposes into infinitely many orbits
modulo both full Euclidean rigid transformations (`rigidSetoid12`) and proper rigid motions
(`properRigidSetoid12`). -/
theorem ambiguousPosTwo_infinite_orbits {q : Config12} (hq_nc : IsNonCoincident12 q)
    (h0_sep : (q 0).1 ≠ (q 0).2) (hmid_ne : locusMidpoint q 0 ≠ (q 1).1) :
    (Quotient.mk rigidSetoid12 ''
        {q' : Config12 | IsNonCoincident12 q' ∧
          ambiguousPosTwoMap12 q' = ambiguousPosTwoMap12 q}).Infinite ∧
      (Quotient.mk properRigidSetoid12 ''
        {q' : Config12 | IsNonCoincident12 q' ∧
          ambiguousPosTwoMap12 q' = ambiguousPosTwoMap12 q}).Infinite := by
  classical
  suffices hfull :
      (Quotient.mk rigidSetoid12 ''
        {q' : Config12 | IsNonCoincident12 q' ∧
          ambiguousPosTwoMap12 q' = ambiguousPosTwoMap12 q}).Infinite by
    exact ⟨hfull, fun hfin ↦ hfull ((finite_quotient_rigidSetoid12_iff_properRigidSetoid12 _).mpr
      hfin)⟩
  let m₀ : EuclideanSpace ℝ (Fin 3) := locusMidpoint q 0
  let h₀ : EuclideanSpace ℝ (Fin 3) := (2 : ℝ)⁻¹ • ((q 0).1 - (q 0).2)
  let v : EuclideanSpace ℝ (Fin 3) := m₀ - (q 1).1
  have hh₀_ne : h₀ ≠ 0 := smul_ne_zero (by norm_num) (sub_ne_zero.mpr h0_sep)
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hmid_ne
  let u₀ : EuclideanSpace ℝ (Fin 3) := ‖h₀‖⁻¹ • h₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh₀_ne)]
  have hh₀_eq : h₀ = ‖h₀‖ • u₀ := by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hh₀_ne), one_smul]
  let w : EuclideanSpace ℝ (Fin 3) := v - inner ℝ u₀ v • u₀
  have hw_orth : inner ℝ u₀ w = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu₀_norm, one_pow,
      mul_one, sub_self]
  have hu₁_ex : ∃ u₁ : EuclideanSpace ℝ (Fin 3),
      ‖u₁‖ = 1 ∧ inner ℝ u₀ u₁ = 0 ∧ v = inner ℝ u₀ v • u₀ + ‖w‖ • u₁ := by
    by_cases hw0 : w = 0
    · obtain ⟨u₁, hu₁_n, hu₁_o⟩ := exists_unit_orthogonal_fin3' u₀
      refine ⟨u₁, hu₁_n, hu₁_o, ?_⟩
      rw [hw0, norm_zero, zero_smul, add_zero]; exact sub_eq_zero.mp hw0
    · refine ⟨‖w‖⁻¹ • w,
        by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)],
        by rw [inner_smul_right, hw_orth, mul_zero], ?_⟩
      have hw1 : ‖w‖ • (‖w‖⁻¹ • w) = w := by
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0), one_smul]
      rw [hw1]; simp [w]
  obtain ⟨u₁, hu₁_norm, hu₀₁_orth, hv_decomp⟩ := hu₁_ex
  let sSet : Set (Fin 3) := {0, 1}
  let vFam : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![u₀, u₁, 0]
  have hv_on : Orthonormal ℝ (sSet.domRestrict vFam) := by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp [vFam, hu₀_norm]
    · have hne : (⟨0, by decide⟩ : sSet) ≠ ⟨1, by decide⟩ := by decide
      simp [vFam, hu₀₁_orth, hne]
    · have hne : (⟨1, by decide⟩ : sSet) ≠ ⟨0, by decide⟩ := by decide
      have ho' : inner ℝ u₁ u₀ = 0 := by rwa [real_inner_comm]
      simp [vFam, ho', hne]
    · simp [vFam, hu₁_norm]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Fintype.card (Fin 3) := by
    simp [finrank_euclideanSpace]
  obtain ⟨b, hb⟩ := hv_on.exists_orthonormalBasis_extension_of_card_eq hcard
  have hb0 : b 0 = u₀ := hb 0 (by simp [sSet])
  have hb1 : b 1 = u₁ := hb 1 (by simp [sSet])
  obtain ⟨hB_orth, hBT_orth⟩ := basisMatrix3_mem_orthogonalGroup b
  let cFun (t : ℝ) : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
  let sFun (t : ℝ) : ℝ := (2 * t) / (1 + t ^ 2)
  have hcs (t : ℝ) : cFun t ^ 2 + sFun t ^ 2 = 1 := by
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    dsimp only [cFun, sFun]; field_simp; ring
  have hc_inj : Set.InjOn cFun (Set.Ioo (0 : ℝ) 1) := by
    intro t₁ ht₁ t₂ ht₂ heq; dsimp only [cFun] at heq
    rw [div_eq_div_iff (by positivity) (by positivity)] at heq
    nlinarith [ht₁.1, ht₂.1]
  have hs_inj : Set.InjOn sFun (Set.Ioo (0 : ℝ) 1) := by
    intro t₁ ht₁ t₂ ht₂ heq; dsimp only [sFun] at heq
    rw [div_eq_div_iff (by positivity) (by positivity)] at heq
    have hfac : (t₁ - t₂) * (1 - t₁ * t₂) = 0 := by linear_combination heq / 2
    have hlt1 : t₁ * t₂ < 1 := by nlinarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
    rcases mul_eq_zero.mp hfac with h1 | h2 <;> linarith
  let rotFam : ℝ → Matrix.orthogonalGroup (Fin 3) ℝ := fun t ↦
    if inner ℝ u₀ v ≠ 0 then
      ⟨basisMatrix3 b * givens02 (cFun t) (sFun t) * (basisMatrix3 b)ᵀ,
        Submonoid.mul_mem _ (Submonoid.mul_mem _ hB_orth (givens02_mem_orthogonalGroup (hcs t)))
          hBT_orth⟩
    else
      ⟨basisMatrix3 b * givens01 (cFun t) (sFun t) * (basisMatrix3 b)ᵀ,
        Submonoid.mul_mem _ (Submonoid.mul_mem _ hB_orth (givens01_mem_orthogonalGroup (hcs t)))
          hBT_orth⟩
  have hrot_pos (ha : inner ℝ u₀ v ≠ 0) (t : ℝ) :
      Matrix.toEuclideanLin (rotFam t).1 h₀ =
        (‖h₀‖ * cFun t) • b 0 + (‖h₀‖ * sFun t) • b 2 := by
    have hr : (rotFam t).1 = basisMatrix3 b * givens02 (cFun t) (sFun t) * (basisMatrix3 b)ᵀ := by
      dsimp only [rotFam]; rw [ite_eq_left ha]
    conv_lhs => rw [hr, hh₀_eq, ← hb0, map_smul, toEuclideanLin_basisMatrix3_conj]
    simp [givens02, smul_add, smul_smul]
  have hrot_neg (ha : ¬ inner ℝ u₀ v ≠ 0) (t : ℝ) :
      Matrix.toEuclideanLin (rotFam t).1 h₀ =
        (‖h₀‖ * cFun t) • b 0 + (‖h₀‖ * sFun t) • b 1 := by
    have hr : (rotFam t).1 = basisMatrix3 b * givens01 (cFun t) (sFun t) * (basisMatrix3 b)ᵀ := by
      dsimp only [rotFam]; rw [ite_eq_right ha]
    conv_lhs => rw [hr, hh₀_eq, ← hb0, map_smul, toEuclideanLin_basisMatrix3_conj]
    simp [givens01, smul_add, smul_smul]
  have hb00 : inner ℝ (b 0) (b 0) = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow]
  have hb11 : inner ℝ (b 1) (b 1) = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 1, one_pow]
  have hb01 : inner ℝ (b 0) (b 1) = 0 := b.orthonormal.2 (by decide)
  have hb10 : inner ℝ (b 1) (b 0) = 0 := b.orthonormal.2 (by decide)
  have hb02 : inner ℝ (b 0) (b 2) = 0 := b.orthonormal.2 (by decide)
  have hb12 : inner ℝ (b 1) (b 2) = 0 := b.orthonormal.2 (by decide)
  have hrot_h₀_inj : Set.InjOn (fun t : ℝ ↦ Matrix.toEuclideanLin (rotFam t).1 h₀)
      (Set.Ioo (0 : ℝ) 1) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hin : inner ℝ (b 0) (Matrix.toEuclideanLin (rotFam t₁).1 h₀) =
        inner ℝ (b 0) (Matrix.toEuclideanLin (rotFam t₂).1 h₀) := congrArg (inner ℝ (b 0)) heq
    have hc_eq : cFun t₁ = cFun t₂ := by
      by_cases ha : inner ℝ u₀ v ≠ 0
      · rw [hrot_pos ha t₁, hrot_pos ha t₂] at hin
        simp only [inner_add_right, inner_smul_right, hb00, hb02, mul_one, mul_zero,
          add_zero] at hin
        exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hh₀_ne) hin
      · rw [hrot_neg ha t₁, hrot_neg ha t₂] at hin
        simp only [inner_add_right, inner_smul_right, hb00, hb01, mul_one, mul_zero,
          add_zero] at hin
        exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hh₀_ne) hin
    exact hc_inj ht₁ ht₂ hc_eq
  have hinner_v_inj :
      Set.InjOn (fun t : ℝ ↦ inner ℝ v (Matrix.toEuclideanLin (rotFam t).1 h₀))
        (Set.Ioo (0 : ℝ) 1) := by
    have hv_b : v = inner ℝ u₀ v • b 0 + ‖w‖ • b 1 := by rw [hb0, hb1]; exact hv_decomp
    intro t₁ ht₁ t₂ ht₂ heq; dsimp only at heq
    by_cases ha : inner ℝ u₀ v ≠ 0
    · rw [hrot_pos ha t₁, hrot_pos ha t₂, hv_b] at heq
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
        hb00, hb10, hb02, hb12, mul_one, mul_zero, add_zero] at heq
      have hnz : inner ℝ u₀ v * ‖h₀‖ ≠ 0 := mul_ne_zero ha (norm_ne_zero_iff.mpr hh₀_ne)
      exact hc_inj ht₁ ht₂ (mul_left_cancel₀ hnz (by linear_combination heq))
    · have ha0 : inner ℝ u₀ v = 0 := not_not.mp ha
      have hw_ne : ‖w‖ ≠ 0 := fun hw0 ↦ by
        rw [ha0, zero_smul, hw0, zero_smul, zero_add] at hv_decomp; exact hv_ne hv_decomp
      rw [hrot_neg ha t₁, hrot_neg ha t₂, hv_b, ha0, zero_smul, zero_add] at heq
      simp only [inner_add_right, inner_smul_left, inner_smul_right, conj_trivial, hb10, hb11,
        mul_zero, mul_one, zero_add] at heq
      have hnz : ‖w‖ * ‖h₀‖ ≠ 0 := mul_ne_zero hw_ne (norm_ne_zero_iff.mpr hh₀_ne)
      exact hs_inj ht₁ ht₂ (mul_left_cancel₀ hnz (by linear_combination heq))
  let badTargets : Set (EuclideanSpace ℝ (Fin 3)) :=
    ⋃ j : {j : Fin 12 // j ≠ 0},
      {(q j.1).1 - m₀, m₀ - (q j.1).1, (q j.1).2 - m₀, m₀ - (q j.1).2}
  have hbad_fin : badTargets.Finite :=
    Set.finite_iUnion fun _ ↦ ((Set.finite_singleton _).insert _).insert _ |>.insert _
  let T_bad : Set ℝ :=
    {t ∈ Set.Ioo (0 : ℝ) 1 | Matrix.toEuclideanLin (rotFam t).1 h₀ ∈ badTargets}
  have hT_bad_fin : T_bad.Finite :=
    Set.Finite.of_finite_image (hbad_fin.subset (by rintro _ ⟨t, ht, rfl⟩; exact ht.2))
      (hrot_h₀_inj.mono fun t ht ↦ ht.1)
  let T_good : Set ℝ := Set.Ioo (0 : ℝ) 1 \ T_bad
  have hT_good_inf : T_good.Infinite := (Set.Ioo_infinite zero_lt_one).sdiff hT_bad_fin
  have hgood_nc {t : ℝ} (ht : t ∈ T_good) : IsNonCoincident12 (rotateLocusZero q (rotFam t)) := by
    rw [isNonCoincident12_def]; intro p
    by_cases hi0 : p.1.1 = 0
    · have hj0 : p.1.2 ≠ 0 := fun hj ↦ lt_irrefl 0 (by simpa [hi0, hj] using p.2)
      have hnot_bad : Matrix.toEuclideanLin (rotFam t).1 h₀ ∉ badTargets :=
        fun hb ↦ ht.2 ⟨ht.1, hb⟩
      have hj_not (z : EuclideanSpace ℝ (Fin 3)) (hz : z = (q p.1.2).1 ∨ z = (q p.1.2).2) :
          m₀ + Matrix.toEuclideanLin (rotFam t).1 h₀ ≠ z ∧
            m₀ - Matrix.toEuclideanLin (rotFam t).1 h₀ ≠ z := by
        refine ⟨fun heq ↦ hnot_bad ?_, fun heq ↦ hnot_bad ?_⟩
        · refine Set.mem_iUnion.mpr ⟨⟨p.1.2, hj0⟩, ?_⟩
          have hr : Matrix.toEuclideanLin (rotFam t).1 h₀ = z - m₀ := eq_sub_of_add_eq' heq
          rcases hz with rfl | rfl <;> simp [hr]
        · refine Set.mem_iUnion.mpr ⟨⟨p.1.2, hj0⟩, ?_⟩
          have hr : Matrix.toEuclideanLin (rotFam t).1 h₀ = m₀ - z :=
            eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (sub_eq_iff_eq_add.mp heq).symm)
          rcases hz with rfl | rfl <;> simp [hr]
      simp only [rotateLocusZero, hi0, hj0, ↓reduceIte]
      exact ⟨(hj_not _ (Or.inl rfl)).1, (hj_not _ (Or.inr rfl)).1,
        (hj_not _ (Or.inl rfl)).2, (hj_not _ (Or.inr rfl)).2⟩
    · have hj0 : p.1.2 ≠ 0 := by have := p.2; intro hj; omega
      simpa only [rotateLocusZero, hi0, hj0, ↓reduceIte] using (isNonCoincident12_def _).mp hq_nc p
  let orbMap : ℝ → Quotient rigidSetoid12 :=
    fun t ↦ Quotient.mk rigidSetoid12 (rotateLocusZero q (rotFam t))
  have horb_inj : Set.InjOn orbMap T_good := by
    intro t₁ ht₁ t₂ ht₂ horb
    have hrel : RigidEquiv12 (rotateLocusZero q (rotFam t₁)) (rotateLocusZero q (rotFam t₂)) :=
      (rigidSetoid12_rel _ _).mp (Quotient.exact horb)
    rw [rigidEquiv12_def] at hrel; obtain ⟨g, hg⟩ := hrel
    have hg0 : (rotateLocusZero q (rotFam t₂) 0).1 = g (rotateLocusZero q (rotFam t₁) 0).1 :=
      congrArg Prod.fst (hg 0)
    have hg1 : (q 1).1 = g (q 1).1 := by simpa [rotateLocusZero] using congrArg Prod.fst (hg 1)
    have hdist_eq : ‖(rotateLocusZero q (rotFam t₂) 0).1 - (q 1).1‖ ^ 2 =
        ‖(rotateLocusZero q (rotFam t₁) 0).1 - (q 1).1‖ ^ 2 := by
      conv_lhs => rw [hg0, hg1]
      have hd := g.dist_eq (rotateLocusZero q (rotFam t₁) 0).1 (q 1).1
      rw [dist_eq_norm, dist_eq_norm] at hd
      rw [hd]
    have hexpand (t : ℝ) : ‖(rotateLocusZero q (rotFam t) 0).1 - (q 1).1‖ ^ 2 =
        ‖v‖ ^ 2 + ‖h₀‖ ^ 2 + 2 * inner ℝ v (Matrix.toEuclideanLin (rotFam t).1 h₀) := by
      have hdiff : (rotateLocusZero q (rotFam t) 0).1 - (q 1).1 =
          v + Matrix.toEuclideanLin (rotFam t).1 h₀ := by
        simp only [rotateLocusZero, ↓reduceIte, v, m₀, h₀]; abel
      rw [hdiff, norm_add_sq_real, norm_toEuclideanLin_orthogonal (rotFam t).1 (rotFam t).2]; ring
    rw [hexpand t₂, hexpand t₁] at hdist_eq
    exact hinner_v_inj ht₁.1 ht₂.1 (by linarith)
  refine (hT_good_inf.image horb_inj).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨rotateLocusZero q (rotFam t),
    ⟨hgood_nc ht, ambiguousPosTwoMap12_rotateLocusZero q (rotFam t)⟩, rfl⟩

private lemma sep_and_midpoint_of_initialTetraDet_ne_zero {q : Config12}
    (hdet : initialTetraDet q ≠ 0) :
    (q 0).1 ≠ (q 0).2 ∧ locusMidpoint q 0 ≠ (q 1).1 := by
  refine ⟨fun heq ↦ hdet ?_, fun heq ↦ hdet ?_⟩
  · rw [initialTetraDet_def, Matrix.det_fin_three]
    simp [heq]
  · have hrow (c : Fin 3) :
        ((q 1).1 - (q 0).1).ofLp c = (2 : ℝ)⁻¹ * ((q 0).2 - (q 0).1).ofLp c := by
      have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp c) heq
      simp only [locusMidpoint_def, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hc
      simp only [PiLp.sub_apply]
      linarith
    rw [initialTetraDet_def, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecTail, Matrix.vecHead, Function.comp_apply, Fin.succ_zero_eq_one, hrow]
    ring

/-- Explicit unconditional witness of the failure of finite identifiability at `α = 2`: the
non-coincident, non-coplanar integer configuration `witnessConfig12` shares its `66` unphased
`α = 2` contact counts with infinitely many pairwise non-rigid-equivalent non-coincident
configurations modulo both `rigidSetoid12` and `properRigidSetoid12`. -/
theorem witnessConfig12_ambiguousPosTwo_infinite_orbits :
    (Quotient.mk rigidSetoid12 ''
        {q' : Config12 | IsNonCoincident12 q' ∧
          ambiguousPosTwoMap12 q' = ambiguousPosTwoMap12 witnessConfig12}).Infinite ∧
      (Quotient.mk properRigidSetoid12 ''
        {q' : Config12 | IsNonCoincident12 q' ∧
          ambiguousPosTwoMap12 q' = ambiguousPosTwoMap12 witnessConfig12}).Infinite := by
  obtain ⟨hsep, hmid⟩ := sep_and_midpoint_of_initialTetraDet_ne_zero
    (by rw [initialTetraDet_witnessConfig12]; exact one_ne_zero)
  exact ambiguousPosTwo_infinite_orbits isNonCoincident12_witnessConfig12 hsep hmid

end Papers.arxiv_2301_11764
