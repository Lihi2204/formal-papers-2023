module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Makonzi, "Deformations and
   Simultaneous Resolution of Determinantal Surfaces", arXiv:2309.02982,
   https://arxiv.org/abs/2309.02982, DOI: https://doi.org/10.1093/qmath/haaf044. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Papers.arxiv_2309_02982.DeterminantalQuotient
public import Papers.arxiv_2309_02982.UniversalDeformedCharts
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange

import Mathlib.Algebra.Algebra.Tower
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Repaired Conjecture 5.2, Base Change of Fibers, and Simultaneous Resolution

Completes the formalization of Brian Makonzi, *"Deformations and Simultaneous Resolution of
Determinantal Surfaces"* (`arXiv:2309.02982`) under standard Lean axioms:

1. **Proposition 5.1 & Repaired Conjecture 5.2 (`§4–§5`)**: Proves surjectivity of
   `phiToMathscrR` onto `mathscrRWeightZero` / `mathscrRG`, and proves that `phiBarToMathscrR`
   restricts to a `k`-algebra isomorphism `phiBar_algEquiv_mathscrRWeightZero : detQuotientRing
   k p ≃ₐ[k] mathscrRWeightZero k p hp` (and `detQuotientRing_algEquiv_mathscrRG` onto `mathscrRG
   k p` over infinite fields), intertwining `deltaToDetQuot` with `piComorphism`.
2. **Simultaneous Resolution Family (`§4`, Remark 4.4, Theorem 4.5 / Theorem 1.1)**:
   - Defines the flat deformation morphism `piSpec : Spec (detQuotientRing k p) ⟶
     Spec (DeltaCoordRing k p)` (`thm_simRes_flat_pi`) whose fiber over `0 ∈ Δ` is isomorphic to
     `Spec (detSurfaceRing k p)` (`detSurfaceSpecIsoFiberAtZero`,
     `isPullback_piSpec_zero_detSurface`).
   - Defines the projective GIT resolution `projToDetQuot : moduliRecon k p hp ⟶
     Spec (detQuotientRing k p)` and composite morphism
     `phiReconToDelta := projToDetQuot ≫ piSpec : moduliRecon k p hp ⟶ Spec (DeltaCoordRing k p)`.
   - Proves Remark 4.4 (`isPullback_piSpec_fiber`, `isPullback_piSpec_fiber_mathscrRG`,
     `moduliRecon_fiber_isPullback`): for every `γ ∈ deltaSubspace k p`, the affine quotient
     `Spec (deformedRepWeightZero k p hp γ)` (and `Spec (deformedRepG k p γ)` over infinite
     fields) is the scheme-theoretic fiber of `piSpec`, and the deformed GIT moduli scheme
     `moduliDeformed k p hp γ` is the scheme-theoretic fiber of `phiReconToDelta` above
     `γ ∈ Spec (DeltaCoordRing k p)`.
   - Proves Theorem 4.5 / Theorem 1.1 (`thm_simRes_smoothOfRelativeDimension`,
     `thm_simRes_smooth`): `phiReconToDelta` is smooth of relative dimension `2` over
     `Spec (DeltaCoordRing k p)`, so `projToDetQuot` and `piSpec` form a simultaneous resolution
     of `Spec (detSurfaceRing k p)`.

## Main declarations

* `prop_phiToMathscrR_range_eq_weightZero`, `prop_phiToMathscrR_range_eq_mathscrRG`,
  `phiBarToWeightZero`, `phiBar_algEquiv_mathscrRWeightZero`, `detQuotientRing_algEquiv_mathscrRG`,
  `phiBarToWeightZero_comp_deltaToDetQuot`: Proposition 5.1 surjectivity, repaired Conjecture 5.2
  isomorphism, and `Δ`-linearity.
* `piSpec`, `projToDetQuot`, `phiReconToDelta`, `thm_simRes_flat_pi`: simultaneous resolution
  morphisms and flatness of `piSpec`.
* `isPullback_piSpec_fiber`, `isPullback_piSpec_fiber_mathscrRG`, `detSurfaceSpecIsoFiberAtZero`,
  `isPullback_piSpec_zero_detSurface`, `isBaseChange_reconToDeformedSemiInv`,
  `moduliRecon_fiber_isPullback`: Remark 4.4 fiber base change and central fiber identification.
* `thm_simRes_smoothOfRelativeDimension`, `thm_simRes_smooth`,
  `thm_simRes_witness_two_two_two`: Theorem 4.5 / Theorem 1.1 and intended-domain non-vacuity.

## Source correspondence

Compiled `DEFORMATIONS_AND_SIMULTANEOUS_RESOLUTION_OF_DETERMINANTAL_SURFACES.tex`
(`arXiv:2309.02982v2`):
* Section 5.1, Proposition 5.1 (matrix (5.A)):
  `prop_phiToMathscrR_range_eq_weightZero`, `prop_phiToMathscrR_range_eq_mathscrRG`.
* Section 5.1, Conjecture 5.2 ($\ker(\varphi) = I_2(M)$):
  `phiBarToMathscrR_injective`, `phiBar_algEquiv_mathscrRWeightZero`,
  `detQuotientRing_algEquiv_mathscrRG` (with `StarArrow p` indexing `0 ≤ j < p_i` as in (5.A)).
* Remark 4.4: `isPullback_piSpec_fiber`, `isPullback_piSpec_fiber_mathscrRG`,
  `detSurfaceSpecIsoFiberAtZero`, `isPullback_piSpec_zero_detSurface`,
  `isBaseChange_reconToDeformedSemiInv`, `moduliRecon_fiber_isPullback`.
* Theorem 4.5 / Theorem 1.1:
  `thm_simRes_smoothOfRelativeDimension`, `thm_simRes_smooth`, `thm_simRes_flat_pi`.
-/

namespace Papers.arxiv_2309_02982

open CategoryTheory Limits AlgebraicGeometry HomogeneousLocalization
open scoped TensorProduct

universe u

/-! ### Proposition 5.1 Surjectivity and Repaired Quotient Isomorphism -/

public section RepairedConjecture

/-- Every image element `phiBarToMathscrR k p x` lies in `mathscrRWeightZero k p hp`. -/
theorem phiBarToMathscrR_mem_weightZero (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (x : detQuotientRing k p) :
    phiBarToMathscrR k p x ∈ mathscrRWeightZero k p hp := by
  let _ := gradedAlgebraMathscrR k p hp
  have hmem_poly : ∀ f : MvPolynomial (DetPolyVar p) k,
      phiToMathscrR k p f ∈ mathscrRWeightZero k p hp := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C r =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      exact (mathscrRWeightZero k p hp).algebraMap_mem r
    | add f g ihf ihg =>
      rw [map_add (phiToMathscrR k p)]
      exact (mathscrRWeightZero k p hp).add_mem ihf ihg
    | mul_X f v ihf =>
      rw [map_mul (phiToMathscrR k p)]
      refine (mathscrRWeightZero k p hp).mul_mem ihf ?_
      rcases v with i | ⟨s, j⟩
      · fin_cases i
        · change phiToMathscrR k p (wVar k p 0) ∈ mathscrRWeightZero k p hp
          rw [phiToMathscrR_w0, mem_mathscrRWeightZero_iff]
          exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
            ((MvPolynomial.mem_weightedHomogeneousSubmodule k (arrowWeight p) 0 _).mpr (by
              simpa [sub_add_sub_cancel, sub_self] using
                (downPoly_isWeightedHomogeneous k (hp 0)).mul
                  (upPoly_isWeightedHomogeneous k (hp 1))))
        · change phiToMathscrR k p (wVar k p 1) ∈ mathscrRWeightZero k p hp
          rw [phiToMathscrR_w1, mem_mathscrRWeightZero_iff]
          exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
            ((MvPolynomial.mem_weightedHomogeneousSubmodule k (arrowWeight p) 0 _).mpr (by
              simpa [sub_add_sub_cancel, sub_self] using
                (downPoly_isWeightedHomogeneous k (hp 1)).mul
                  (upPoly_isWeightedHomogeneous k (hp 0))))
        · change phiToMathscrR k p (wVar k p 2) ∈ mathscrRWeightZero k p hp
          rw [phiToMathscrR_w2, mem_mathscrRWeightZero_iff, map_neg]
          refine Submodule.neg_mem _ (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
            ((MvPolynomial.mem_weightedHomogeneousSubmodule k (arrowWeight p) 0 _).mpr (by
              simpa [sub_add_sub_cancel, sub_self] using
                (downPoly_isWeightedHomogeneous k (hp 1)).mul
                  (upPoly_isWeightedHomogeneous k (hp 2)))))
      · rw [← show vVar k p s j = MvPolynomial.X (.inr ⟨s, j⟩) from rfl, phiToMathscrR_vVar,
          mem_mathscrRWeightZero_iff]
        exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
          ((MvPolynomial.mem_weightedHomogeneousSubmodule k (arrowWeight p) 0 _).mpr
            (twoCycle_isWeightedHomogeneous k s j))
  refine Quotient.inductionOn x fun f ↦ hmem_poly f

/-- Corestriction `φ̄ : detQuotientRing k p →ₐ[k] mathscrRWeightZero k p hp`. -/
@[expose] noncomputable def phiBarToWeightZero (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) : detQuotientRing k p →ₐ[k] mathscrRWeightZero k p hp :=
  (phiBarToMathscrR k p).codRestrict (mathscrRWeightZero k p hp)
    (phiBarToMathscrR_mem_weightZero k p hp)

/-- Underlying value of `phiBarToWeightZero` in `mathscrR k p`. -/
@[simp] theorem phiBarToWeightZero_val (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (x : detQuotientRing k p) :
    (phiBarToWeightZero k p hp x : mathscrR k p) = phiBarToMathscrR k p x := rfl

/-- `phiBarToWeightZero` is bijective whenever all arm lengths are positive. -/
theorem phiBarToWeightZero_bijective (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) : Function.Bijective (phiBarToWeightZero k p hp) := by
  refine ⟨fun x y hxy ↦ phiBarToMathscrR_injective k p hp (congrArg Subtype.val hxy), ?_⟩
  rintro ⟨y, hy⟩
  have hrange : mathscrRWeightZero k p hp ≤ (phiBarToMathscrR k p).range := by
    rw [mathscrRWeightZero_eq_adjoin_S3 k p hp, Algebra.adjoin_le_iff]
    rintro z (⟨⟨s, j⟩, rfl⟩ | hz)
    · exact ⟨detQuotientMk k p (vVar k p s j), by simp⟩
    · rcases hz with rfl | rfl | rfl
      · exact ⟨detQuotientMk k p (wVar k p 0), by simp⟩
      · exact ⟨detQuotientMk k p (wVar k p 1), by simp⟩
      · refine ⟨-detQuotientMk k p (wVar k p 2), ?_⟩
        change phiBarToMathscrR k p (-detQuotientMk k p (wVar k p 2)) = _
        rw [map_neg (phiBarToMathscrR k p), phiBarToMathscrR_mk, phiToMathscrR_w2,
          map_neg, neg_neg]
  obtain ⟨x, hx⟩ := hrange hy
  exact ⟨x, Subtype.ext hx⟩

/-- Over any commutative ring `k` with positive arm lengths, the range of `phiToMathscrR k p`
is exactly `mathscrRWeightZero k p hp`. -/
theorem prop_phiToMathscrR_range_eq_weightZero (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) :
    (phiToMathscrR k p).range = mathscrRWeightZero k p hp := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    change phiToMathscrR k p f ∈ mathscrRWeightZero k p hp
    rw [← phiBarToMathscrR_mk k p f]
    exact phiBarToMathscrR_mem_weightZero k p hp _
  · intro y hy
    obtain ⟨x, hx⟩ := (phiBarToWeightZero_bijective k p hp).2 ⟨y, hy⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨f, (phiBarToMathscrR_mk k p f).symm.trans (congrArg Subtype.val hx)⟩

/-- Over an infinite field, `phiToMathscrR k p` maps surjectively onto the invariant ring
`mathscrRG k p`. -/
theorem prop_phiToMathscrR_range_eq_mathscrRG (k : Type u) [Field k] [Infinite k] (p : Fin 3 → ℕ)
    [Fact (∀ i, 0 < p i)] :
    (phiToMathscrR k p).range = mathscrRG k p := by
  rw [prop_phiToMathscrR_range_eq_weightZero k p Fact.out, mathscrRG_eq_mathscrRWeightZero]

/-- Over any commutative ring `k`, the determinantal quotient ring `detQuotientRing k p` is
`k`-algebra isomorphic to the weight-zero subalgebra `mathscrRWeightZero k p hp`. -/
noncomputable def phiBar_algEquiv_mathscrRWeightZero (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) : detQuotientRing k p ≃ₐ[k] mathscrRWeightZero k p hp :=
  AlgEquiv.ofBijective (phiBarToWeightZero k p hp) (phiBarToWeightZero_bijective k p hp)

/-- Over an infinite field, `detQuotientRing k p` is `k`-algebra isomorphic to the `G`-invariant
ring `mathscrRG k p`. -/
noncomputable def detQuotientRing_algEquiv_mathscrRG (k : Type u) [Field k] [Infinite k]
    (p : Fin 3 → ℕ) [Fact (∀ i, 0 < p i)] : detQuotientRing k p ≃ₐ[k] mathscrRG k p :=
  (phiBar_algEquiv_mathscrRWeightZero k p Fact.out).trans
    (Subalgebra.equivOfEq _ _ (mathscrRG_eq_mathscrRWeightZero k p).symm)

/-- `phiBarToWeightZero` intertwines `deltaToDetQuot` with `piComorphism`. -/
theorem phiBarToWeightZero_comp_deltaToDetQuot (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) :
    (phiBarToWeightZero k p hp).comp (deltaToDetQuot k p hp) = piComorphism k p hp := by
  apply MvPolynomial.algHom_ext
  intro v
  apply Subtype.ext
  change phiBarToMathscrR k p (deltaToDetQuot k p hp (MvPolynomial.X v)) =
    piToMathscrR k p hp (MvPolynomial.X v)
  cases v with
  | arm s i =>
    rw [deltaToDetQuot_X_arm, map_sub (phiBarToMathscrR k p), phiBarToMathscrR_mk,
      phiBarToMathscrR_mk, phiToMathscrR_vVar, phiToMathscrR_vVar, piToMathscrR_X_arm, map_sub]
  | a =>
    rw [deltaToDetQuot_X_a, map_sub (phiBarToMathscrR k p), phiBarToMathscrR_mk,
      phiBarToMathscrR_mk, phiToMathscrR_vVar, phiToMathscrR_vVar, piToMathscrR_X_a, map_sub]
  | b =>
    rw [deltaToDetQuot_X_b, map_sub (phiBarToMathscrR k p), phiBarToMathscrR_mk,
      phiBarToMathscrR_mk, phiToMathscrR_vVar, phiToMathscrR_vVar, piToMathscrR_X_b, map_sub]

end RepairedConjecture

/-! ### Simultaneous Resolution Morphisms and General Base-Change Helpers -/

public section SimultaneousResolution

/-- Flat deformation family projection `π : Spec (detQuotientRing k p) ⟶ Spec (DeltaCoordRing k p)`
induced by `deltaToDetQuot`. -/
@[expose] noncomputable def piSpec (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) :
    Spec (.of (detQuotientRing k p)) ⟶ Spec (.of (DeltaCoordRing k p)) :=
  Spec.map (CommRingCat.ofHom (deltaToDetQuot k p hp).toRingHom)

/-- Canonical `k`-algebra homomorphism `detQuotientRing k p →ₐ[k] ↥(reconSemiInvGrading k p hp 0)`
inducing the projective resolution morphism on `Spec`. -/
@[expose] noncomputable def detQuotToReconZero (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) :
    detQuotientRing k p →ₐ[k] ↥(reconSemiInvGrading k p hp 0) :=
  let _ := gradedAlgebraMathscrR k p hp
  (reconSemiInvGradingZeroEquiv k p hp).symm.toAlgHom.comp (phiBarToWeightZero k p hp)

/-- Projective GIT resolution morphism `moduliRecon k p hp ⟶ Spec (detQuotientRing k p)` induced
by `Proj.toSpecZero` and `detQuotToReconZero`. -/
@[expose] noncomputable def projToDetQuot (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) :
    moduliRecon k p hp ⟶ Spec (.of (detQuotientRing k p)) :=
  let _ := gradedAlgebraMathscrR k p hp
  Proj.toSpecZero (reconSemiInvGrading k p hp) ≫
    Spec.map (CommRingCat.ofHom (detQuotToReconZero k p hp).toRingHom)

/-- Composite family morphism `φ : moduliRecon k p hp ⟶ Spec (DeltaCoordRing k p)`. -/
@[expose] noncomputable def phiReconToDelta (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) :
    moduliRecon k p hp ⟶ Spec (.of (DeltaCoordRing k p)) :=
  projToDetQuot k p hp ≫ piSpec k p hp

/-- The deformation morphism `piSpec k p hp` is flat. -/
theorem thm_simRes_flat_pi (k : Type u) [CommRing k] (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) :
    Flat (piSpec k p hp) :=
  Flat.SpecMap_iff.mpr (ringHomFlat_deltaToDetQuot k p hp)

/-- Scheme isomorphism identifying `Spec (detSurfaceRing k p)` with the scheme-theoretic fiber of
`piSpec k p hp` over `0 ∈ Δ`. -/
noncomputable def detSurfaceSpecIsoFiberAtZero (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) :
    Spec (.of (detSurfaceRing k p)) ≅
      Spec (.of (detQuotientRing k p ⧸
        Ideal.map (deltaToDetQuot k p hp).toRingHom
          (RingHom.ker (deltaEvalHom k (0 : DeformParams k p)).toRingHom))) :=
  Scheme.Spec.mapIso
    (detQuotientRing_fiberAtZero_equiv_detSurfaceRing k p hp).toRingEquiv.toCommRingCatIso.op

/-- Canonical `k`-algebra map `DeltaCoordRing k p →ₐ[k] reconSemiInvRing k p hp` induced by
`piComorphism : DeltaCoordRing k p →ₐ[k] mathscrRWeightZero k p hp`. -/
@[expose] noncomputable def deltaToReconSemiInv (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) : DeltaCoordRing k p →ₐ[k] reconSemiInvRing k p hp :=
  let _ := gradedAlgebraMathscrR k p hp
  (piToMathscrR k p hp).codRestrict (reconSemiInvRing k p hp) fun g ↦
    mem_semiInvSubalgebra_of_mem (mathscrRGrading k p) (n := 0)
      (by rw [zero_smul]; exact (piComorphism k p hp g).2)

/-- `DeltaCoordRing k p`-algebra structure on `reconSemiInvRing k p hp` via `deltaToReconSemiInv`.
-/
@[instance_reducible, expose]
noncomputable def reconSemiInvDeltaAlgebra (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) : Algebra (DeltaCoordRing k p) (reconSemiInvRing k p hp) :=
  (deltaToReconSemiInv k p hp).toRingHom.toAlgebra

/-- `DeltaCoordRing k p`-submodule grading on `reconSemiInvRing k p hp`. -/
noncomputable def reconSemiInvDeltaGrading (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) :
    let _ := reconSemiInvDeltaAlgebra k p hp
    ℕ → Submodule (DeltaCoordRing k p) (reconSemiInvRing k p hp) :=
  let _ := reconSemiInvDeltaAlgebra k p hp
  fun n ↦
    { carrier := reconSemiInvGrading k p hp n
      add_mem' := Submodule.add_mem _
      zero_mem' := Submodule.zero_mem _
      smul_mem' := fun g x hx ↦ by
        let _ := gradedAlgebraMathscrR k p hp
        have hg0 : deltaToReconSemiInv k p hp g ∈ reconSemiInvGrading k p hp 0 := by
          rw [mem_reconSemiInvGrading_iff, zero_smul]
          exact (piComorphism k p hp g).2
        change deltaToReconSemiInv k p hp g * x ∈ reconSemiInvGrading k p hp n
        simpa only [zero_add] using SetLike.GradedMul.mul_mem hg0 hx }

/-- `GradedAlgebra` structure on `reconSemiInvDeltaGrading k p hp`. -/
@[instance_reducible]
noncomputable def gradedAlgebraReconSemiInvDelta (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) :
    let _ := reconSemiInvDeltaAlgebra k p hp
    GradedAlgebra (reconSemiInvDeltaGrading k p hp) := by
  let _ := reconSemiInvDeltaAlgebra k p hp
  let _ := gradedAlgebraMathscrR k p hp
  have h1 : (1 : reconSemiInvRing k p hp) ∈ reconSemiInvDeltaGrading k p hp 0 :=
    SetLike.GradedOne.one_mem (A := reconSemiInvGrading k p hp)
  have hmul : ∀ i j (gi : reconSemiInvRing k p hp) (gj : reconSemiInvRing k p hp),
      gi ∈ reconSemiInvDeltaGrading k p hp i → gj ∈ reconSemiInvDeltaGrading k p hp j →
      gi * gj ∈ reconSemiInvDeltaGrading k p hp (i + j) :=
    fun _ _ _ _ hi hj ↦ SetLike.GradedMul.mul_mem (A := reconSemiInvGrading k p hp) hi hj
  let _ : SetLike.GradedMonoid (reconSemiInvDeltaGrading k p hp) :=
    { one_mem := h1, mul_mem := hmul }
  let toOrig : DirectSum ℕ (fun n ↦ ↥(reconSemiInvDeltaGrading k p hp n)) →+
      DirectSum ℕ (fun n ↦ ↥(semiInvGrading (mathscrRGrading k p) n)) :=
    DirectSum.toAddMonoid fun n ↦
      (DirectSum.of (fun m ↦ ↥(semiInvGrading (mathscrRGrading k p) m)) n).comp
        { toFun := fun a ↦ ⟨a.1, a.2⟩
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
  let fromOrig : DirectSum ℕ (fun n ↦ ↥(semiInvGrading (mathscrRGrading k p) n)) →+
      DirectSum ℕ (fun n ↦ ↥(reconSemiInvDeltaGrading k p hp n)) :=
    DirectSum.toAddMonoid fun n ↦
      (DirectSum.of (fun m ↦ ↥(reconSemiInvDeltaGrading k p hp m)) n).comp
        { toFun := fun b ↦ ⟨b.1, b.2⟩
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
  refine DirectSum.IsInternal.gradedAlgebra ⟨?_, ?_⟩
  · have hleft : fromOrig.comp toOrig = AddMonoidHom.id _ :=
      DirectSum.addHom_ext fun n a ↦ by
        simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.id_apply, toOrig,
          fromOrig, DirectSum.toAddMonoid_of]
        rfl
    have hcoe_eq :
        (DirectSum.coeAddMonoidHom (semiInvGrading (mathscrRGrading k p))).comp toOrig =
          DirectSum.coeAddMonoidHom (reconSemiInvDeltaGrading k p hp) :=
      DirectSum.addHom_ext fun n a ↦ by
        simp only [AddMonoidHom.coe_comp, Function.comp_apply, toOrig, DirectSum.toAddMonoid_of,
          DirectSum.coeAddMonoidHom_of]
        exact (DirectSum.coeAddMonoidHom_of (reconSemiInvDeltaGrading k p hp) n a).symm
    have hto_inj : Function.Injective toOrig := fun x y hxy ↦ by
      have h := congrArg fromOrig hxy
      exact (DFunLike.congr_fun hleft x).symm.trans (h.trans (DFunLike.congr_fun hleft y))
    intro x y hxy
    have hxy' :
        DirectSum.coeAddMonoidHom (semiInvGrading (mathscrRGrading k p)) (toOrig x) =
          DirectSum.coeAddMonoidHom (semiInvGrading (mathscrRGrading k p)) (toOrig y) := by
      have hx := DFunLike.congr_fun hcoe_eq x
      have hy := DFunLike.congr_fun hcoe_eq y
      exact hx.trans (hxy.trans hy.symm)
    exact hto_inj ((isInternal_semiInvGrading (mathscrRGrading k p)).1 hxy')
  · intro a
    have hfrom_coe :
        (DirectSum.coeAddMonoidHom (reconSemiInvDeltaGrading k p hp)).comp fromOrig =
          DirectSum.coeAddMonoidHom (semiInvGrading (mathscrRGrading k p)) :=
      DirectSum.addHom_ext fun n b ↦ by
        simp only [AddMonoidHom.coe_comp, Function.comp_apply, fromOrig, DirectSum.toAddMonoid_of,
          DirectSum.coeAddMonoidHom_of]
        exact (DirectSum.coeAddMonoidHom_of (semiInvGrading (mathscrRGrading k p)) n b).symm
    obtain ⟨z, hz⟩ := (isInternal_semiInvGrading (mathscrRGrading k p)).2 a
    refine ⟨fromOrig z, ?_⟩
    exact (DFunLike.congr_fun hfrom_coe z).trans hz

private theorem kernel_reconToDeformedSemiInvHom_eq_smul (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p)
    (x : reconSemiInvRing k p hp) :
    let _ := reconSemiInvDeltaAlgebra k p hp
    reconToDeformedSemiInvHom k p hp γ x = 0 ↔
      x ∈ Ideal.map (algebraMap (DeltaCoordRing k p) (reconSemiInvRing k p hp))
        (RingHom.ker (deltaEvalHom k γ).toRingHom) := by
  classical
  let _ := reconSemiInvDeltaAlgebra k p hp
  let _ := mathscrRDeltaAlgebra k p hp
  let _ := gradedAlgebraMathscrR k p hp
  let K := RingHom.ker (deltaEvalHom k γ).toRingHom
  let J := Ideal.map (algebraMap (DeltaCoordRing k p) (reconSemiInvRing k p hp)) K
  constructor
  · intro hx0
    have hx_mem : (x : mathscrR k p) ∈ deformedRepIdeal k p hp γ := by
      have hv := congrArg Subtype.val hx0
      exact (Ideal.Quotient.eq_zero_iff_mem).mp hv
    obtain ⟨d, hd⟩ := (isInternal_semiInvGrading (mathscrRGrading k p)).2 x
    have hdecomp_gen : ∀ (n : ℕ)
        (e : DirectSum ℕ (fun i ↦ ↥(semiInvGrading (mathscrRGrading k p) i))),
        (DirectSum.decompose (mathscrRGrading k p)
          ((DirectSum.coeAddMonoidHom (semiInvGrading (mathscrRGrading k p)) e :
            reconSemiInvRing k p hp) : mathscrR k p) (n • kingWeight p) : mathscrR k p) =
          ((e n).1 : mathscrR k p) := by
      intro n e
      induction e using DirectSum.induction_on with
      | zero => simp
      | of m b =>
        have hb : ((b.1 : reconSemiInvRing k p hp) : mathscrR k p) ∈
            mathscrRGrading k p (m • kingWeight p) := b.2
        rw [DirectSum.coeAddMonoidHom_of]
        by_cases hmn : m = n
        · subst hmn
          rw [DirectSum.decompose_of_mem_same _ hb, DirectSum.of_eq_same]
        · rw [DirectSum.decompose_of_mem_ne _ hb (fun h ↦ hmn (kingWeight_nsmul_injective p h)),
            DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmn)]
          rfl
      | add e₁ e₂ ih₁ ih₂ =>
        rw [map_add, Subalgebra.coe_add, DirectSum.decompose_add, DirectSum.add_apply,
          Submodule.coe_add, ih₁, ih₂, DirectSum.add_apply, Submodule.coe_add, Subalgebra.coe_add]
    have hd_piece : ∀ n : ℕ, (d n).1 ∈ J := fun n ↦ by
      have hdecomp :
          (DirectSum.decompose (mathscrRGrading k p) (x : mathscrR k p) (n • kingWeight p) :
            mathscrR k p) = ((d n).1 : mathscrR k p) := by
        have h := hdecomp_gen n d
        rwa [hd] at h
      have hmem_def : ((d n).1 : mathscrR k p) ∈ deformedRepIdeal k p hp γ := by
        rw [← hdecomp]
        exact (deformedRepIdeal_isHomogeneous k p hp γ).mem_iff.mp hx_mem (n • kingWeight p)
      have hsmul := (mem_mathscrRGrading_and_deformedRepIdeal_iff k p hp hγ (n • kingWeight p)
        ((d n).1 : mathscrR k p)).mp ⟨(d n).2, hmem_def⟩
      have hin : ∀ z ∈ K • mathscrRGradingDeltaSubmodule k p hp (n • kingWeight p),
          ∃ u : reconSemiInvRing k p hp, u ∈ J ∧ (u : mathscrR k p) = z := fun z hz ↦
        Submodule.smul_induction_on hz
          (fun r hr y hy ↦ by
            have hy' : y ∈ mathscrRGrading k p (n • kingWeight p) := hy
            let u_y : reconSemiInvRing k p hp :=
              ⟨y, mem_semiInvSubalgebra_of_mem (mathscrRGrading k p) hy'⟩
            exact ⟨algebraMap (DeltaCoordRing k p) (reconSemiInvRing k p hp) r * u_y,
              J.mul_mem_right u_y (Ideal.mem_map_of_mem _ hr), rfl⟩)
          (by rintro _ _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩; exact ⟨u₁ + u₂, J.add_mem hu₁ hu₂, rfl⟩)
      obtain ⟨u, hu, hval⟩ := hin _ hsmul
      exact (Subtype.ext hval : u = (d n).1) ▸ hu
    rw [← hd, ← DirectSum.sum_support_of d, map_sum]
    refine Submodule.sum_mem J fun n _ ↦ ?_
    rw [DirectSum.coeAddMonoidHom_of]
    exact hd_piece n
  · intro hxJ
    rw [Ideal.map] at hxJ
    refine Submodule.span_induction
      (by rintro _ ⟨r, hr, rfl⟩
          apply Subtype.ext
          change Ideal.Quotient.mk (deformedRepIdeal k p hp γ) (piToMathscrR k p hp r) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, ← map_ker_deltaEvalHom_eq_deformedRepIdeal k p hp hγ]
          exact Ideal.mem_map_of_mem _ hr)
      (map_zero _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
      (fun a _ _ hb ↦ by rw [smul_eq_mul, map_mul, hb, mul_zero]) hxJ

/-- General quotient tensor product base-change lemma: if `R → S` is surjective with kernel `K`
and `f : A → B` is surjective with `ker f = Ideal.map (algebraMap R A) K`, then `f` exhibits `B`
as the base change `S ⊗[R] A`. -/
theorem isBaseChange_of_surjective_ker_eq_map {R S A B : Type u} [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B]
    [IsScalarTower R S B] (hS : Function.Surjective (algebraMap R S))
    (f : A →ₐ[R] B) (hf_surj : Function.Surjective f)
    (hker : RingHom.ker f.toRingHom = Ideal.map (algebraMap R A) (RingHom.ker (algebraMap R S))) :
    IsBaseChange S f.toLinearMap := by
  let fwd : S ⊗[R] A →ₗ[S] B :=
    { toFun := TensorProduct.lift
        { toFun := fun s ↦
            { toFun := fun a ↦ s • f a
              map_add' := fun x y ↦ by rw [map_add, smul_add]
              map_smul' := fun r x ↦ by
                rw [map_smul f r x, RingHom.id_apply, smul_comm] }
          map_add' := fun s₁ s₂ ↦ LinearMap.ext fun a ↦ add_smul s₁ s₂ (f a)
          map_smul' := fun r s ↦ LinearMap.ext fun a ↦ by
            rw [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
              LinearMap.coe_mk, AddHom.coe_mk]
            exact smul_assoc r s (f a) }
      map_add' := map_add _
      map_smul' := fun s t ↦ by
        refine TensorProduct.inductionOn t (fun s' a ↦ ?_)
          (fun x y ihx ihy ↦ by rw [smul_add, map_add, map_add, smul_add, ihx, ihy])
        simp [TensorProduct.smul_tmul', mul_smul] }
  let eQuot : (A ⧸ RingHom.ker f) ≃ₐ[R] B :=
    Ideal.quotientKerAlgEquivOfSurjective hf_surj
  let toTensor : A →ₐ[R] S ⊗[R] A := Algebra.TensorProduct.includeRight
  have hker_le : RingHom.ker f ≤ RingHom.ker toTensor.toRingHom := by
    change RingHom.ker f.toRingHom ≤ RingHom.ker toTensor.toRingHom
    rw [hker, Ideal.map_le_iff_le_comap]
    intro r hr
    change (1 : S) ⊗ₜ[R] algebraMap R A r = 0
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
      ← Algebra.algebraMap_eq_smul_one]
    change algebraMap R S r ⊗ₜ[R] (1 : A) = 0
    rw [show algebraMap R S r = 0 from hr, TensorProduct.zero_tmul]
  let liftTensor : (A ⧸ RingHom.ker f) →ₐ[R] S ⊗[R] A :=
    Ideal.Quotient.liftₐ (RingHom.ker f) toTensor fun _ hx ↦ hker_le hx
  let bwdAlg : B →ₐ[R] S ⊗[R] A := liftTensor.comp eQuot.symm.toAlgHom
  have hbwd_f : ∀ a : A, bwdAlg (f a) = (1 : S) ⊗ₜ[R] a := fun a ↦ by
    change liftTensor ((Ideal.quotientKerAlgEquivOfSurjective hf_surj).symm (f a)) = _
    rw [Ideal.quotientKerAlgEquivOfSurjective_symm_apply]
    rfl
  let bwd : B →ₗ[S] S ⊗[R] A :=
    { toFun := bwdAlg
      map_add' := map_add bwdAlg
      map_smul' := fun s b ↦ by
        obtain ⟨r, rfl⟩ := hS s
        rw [RingHom.id_apply, IsScalarTower.algebraMap_smul S r b, map_smul bwdAlg r b]
        refine TensorProduct.inductionOn (bwdAlg b)
          (fun s' a ↦ by simp [Algebra.smul_def])
          (fun x y hx hy ↦ by rw [smul_add, smul_add, hx, hy]) }
  have hfwd_tmul : ∀ (s : S) (a : A), fwd (s ⊗ₜ[R] a) = s • f a := fun _ _ ↦ rfl
  let e : S ⊗[R] A ≃ₗ[S] B :=
    LinearEquiv.ofLinearMap fwd bwd
      (LinearMap.ext fun b ↦ by
        obtain ⟨a, rfl⟩ := hf_surj b
        change fwd (bwdAlg (f a)) = f a
        rw [hbwd_f, hfwd_tmul, one_smul])
      (LinearMap.ext fun t ↦ TensorProduct.inductionOn t
        (fun s a ↦ by
          change bwd (fwd (s ⊗ₜ[R] a)) = s ⊗ₜ[R] a
          rw [hfwd_tmul, map_smul bwd s (f a)]
          change s • bwdAlg (f a) = s ⊗ₜ[R] a
          rw [hbwd_f, TensorProduct.smul_tmul', smul_eq_mul, mul_one])
        (fun x y hx hy ↦ by
          change bwd (fwd (x + y)) = x + y
          rw [map_add fwd, map_add bwd]
          exact congrArg₂ (· + ·) hx hy))
  exact IsBaseChange.of_equiv e fun a ↦ by
    change fwd ((1 : S) ⊗ₜ[R] a) = f a
    rw [hfwd_tmul, one_smul]

/-- Scheme-theoretic pullback square on `Spec` deduced from an algebra base-change witness. -/
theorem isPullback_Spec_of_isBaseChange {R S A B : Type u} [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B]
    [IsScalarTower R S B] (f : A →ₐ[R] B) (hf : IsBaseChange S f.toLinearMap) :
    IsPullback (Spec.map (CommRingCat.ofHom f.toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap S B)))
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  let _ : Algebra A B := f.toRingHom.toAlgebra
  let _ : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
  have : Algebra.IsPushout R S A B := ⟨hf⟩
  let e : S ⊗[R] A ≃ₐ[S] B := Algebra.IsPushout.equiv R S A B
  let iso : Spec (.of B) ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op ≪≫
      (pullbackSpecIso R S A).symm ≪≫ pullbackSymmetry _ _
  refine IsPullback.of_iso_pullback ⟨?_⟩ iso ?_ ?_
  · rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
    exact (f.commutes r).trans (IsScalarTower.algebraMap_apply R S B r)
  · simp only [iso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      pullbackSymmetry_hom_comp_fst, pullbackSpecIso_inv_snd]
    change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ _ = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
    change e (1 ⊗ₜ[R] a) = f a
    rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]; rfl
  · simp only [iso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      pullbackSymmetry_hom_comp_snd, pullbackSpecIso_inv_fst']
    change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ _ = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro s
    exact e.commutes s

/-! ### Remark 4.4: Affine and Projective Fibers Over `γ ∈ Δ` -/

private theorem eval_delta_arm (k : Type u) [CommRing k] {p : Fin 3 → ℕ} (γ : DeformParams k p)
    (s : Fin 3) (i : Fin (p s - 1)) :
    deltaEvalHom k γ (MvPolynomial.X (.arm s i)) = γ.arm s i :=
  MvPolynomial.aeval_X _ _

private theorem eval_delta_a (k : Type u) [CommRing k] {p : Fin 3 → ℕ} (γ : DeformParams k p) :
    deltaEvalHom k γ (MvPolynomial.X .a) = γ.a :=
  MvPolynomial.aeval_X _ _

private theorem eval_delta_b (k : Type u) [CommRing k] {p : Fin 3 → ℕ} (γ : DeformParams k p) :
    deltaEvalHom k γ (MvPolynomial.X .b) = γ.b :=
  MvPolynomial.aeval_X _ _

private theorem deformedRepMk_piToMathscrR (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (r : DeltaCoordRing k p) :
    deformedRepMk k p hp γ (piToMathscrR k p hp r) =
      algebraMap k (deformedRepCoordRing k p hp γ) (deltaEvalHom k γ r) := by
  have hC : ∀ c : k, algebraMap k (deformedRepCoordRing k p hp γ) c =
      deformedRepMk k p hp γ (mathscrRMk k p (MvPolynomial.C c)) := fun c ↦ by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
  have hhom :
      (deformedRepMk k p hp γ).comp (piToMathscrR k p hp) =
        (Algebra.ofId k (deformedRepCoordRing k p hp γ)).comp (deltaEvalHom k γ) := by
    apply MvPolynomial.algHom_ext
    intro v
    cases v with
    | arm s i =>
      simp only [AlgHom.comp_apply, piToMathscrR_X_arm, Algebra.ofId_apply,
        eval_delta_arm, hC]
      change Ideal.Quotient.mk (deformedRepIdeal k p hp γ) _ =
        Ideal.Quotient.mk (deformedRepIdeal k p hp γ) _
      rw [Ideal.Quotient.eq, ← map_sub]
      exact Ideal.subset_span ⟨deformedArmPoly k γ s i, .inl ⟨⟨s, i⟩, rfl⟩, rfl⟩
    | a =>
      simp only [AlgHom.comp_apply, piToMathscrR_X_a, Algebra.ofId_apply,
        eval_delta_a, hC]
      change Ideal.Quotient.mk (deformedRepIdeal k p hp γ) _ =
        Ideal.Quotient.mk (deformedRepIdeal k p hp γ) _
      rw [Ideal.Quotient.eq, ← map_sub]
      exact Ideal.subset_span ⟨_, .inr (.inl rfl), rfl⟩
    | b =>
      simp only [AlgHom.comp_apply, piToMathscrR_X_b, Algebra.ofId_apply,
        eval_delta_b, hC]
      change Ideal.Quotient.mk (deformedRepIdeal k p hp γ) _ =
        Ideal.Quotient.mk (deformedRepIdeal k p hp γ) _
      rw [Ideal.Quotient.eq, ← map_sub]
      exact Ideal.subset_span ⟨_, .inr (.inr (.inl rfl)), rfl⟩
  exact DFunLike.congr_fun hhom r

/-- Canonical `k`-algebra surjection `detQuotientRing k p →ₐ[k] deformedRepWeightZero k p hp γ`. -/
@[expose] noncomputable def detQuotientToDeformedWeightZero (k : Type u) [CommRing k]
    (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (γ : DeformParams k p) :
    detQuotientRing k p →ₐ[k] deformedRepWeightZero k p hp γ :=
  ((deformedRepMk k p hp γ).comp (phiBarToMathscrR k p)).codRestrict
    (deformedRepWeightZero k p hp γ) fun x ↦
      TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (phiBarToMathscrR_mem_weightZero k p hp x)

/-- Underlying value of `detQuotientToDeformedWeightZero`. -/
@[simp] theorem detQuotientToDeformedWeightZero_val (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (x : detQuotientRing k p) :
    (detQuotientToDeformedWeightZero k p hp γ x : deformedRepCoordRing k p hp γ) =
      deformedRepMk k p hp γ (phiBarToWeightZero k p hp x).1 := rfl

/-- `detQuotientToDeformedWeightZero` is surjective for any `γ`. -/
theorem detQuotientToDeformedWeightZero_surjective (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) :
    Function.Surjective (detQuotientToDeformedWeightZero k p hp γ) := by
  rintro ⟨z, hz⟩
  obtain ⟨y, hy, rfl⟩ := (mem_deformedRepGrading_iff k).mp
    ((mem_deformedRepWeightZero_iff k p hp γ z).mp hz)
  obtain ⟨x, hx⟩ := (phiBarToWeightZero_bijective k p hp).2 ⟨y, hy⟩
  refine ⟨x, Subtype.ext ?_⟩
  rw [detQuotientToDeformedWeightZero_val, hx]

/-- Intertwining between `detQuotientToDeformedWeightZero`, `deltaToDetQuot`, and `deltaEvalHom`. -/
theorem detQuotientToDeformedWeightZero_comp_deltaToDetQuot (k : Type u) [CommRing k]
    (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (r : DeltaCoordRing k p) :
    detQuotientToDeformedWeightZero k p hp γ (deltaToDetQuot k p hp r) =
      algebraMap k (deformedRepWeightZero k p hp γ) (deltaEvalHom k γ r) := by
  apply Subtype.ext
  rw [detQuotientToDeformedWeightZero_val,
    show (phiBarToWeightZero k p hp (deltaToDetQuot k p hp r) : mathscrR k p) =
      piToMathscrR k p hp r from
        congrArg Subtype.val
          (AlgHom.congr_fun (phiBarToWeightZero_comp_deltaToDetQuot k p hp) r)]
  exact deformedRepMk_piToMathscrR k p hp γ r

/-- Kernel of `detQuotientToDeformedWeightZero` equals the fiber ideal generated by
`ker (deltaEvalHom k γ)` whenever `γ ∈ deltaSubspace k p`. -/
theorem ker_detQuotientToDeformedWeightZero (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) :
    RingHom.ker (detQuotientToDeformedWeightZero k p hp γ).toRingHom =
      Ideal.map (deltaToDetQuot k p hp).toRingHom
        (RingHom.ker (deltaEvalHom k γ).toRingHom) := by
  let K := RingHom.ker (deltaEvalHom k γ).toRingHom
  let I := Ideal.map (deltaToDetQuot k p hp).toRingHom K
  let I₀ := Ideal.map (piComorphism k p hp).toRingHom K
  have hI₀ : Ideal.map (phiBarToWeightZero k p hp).toRingHom I = I₀ := by
    rw [Ideal.map_map]
    change Ideal.map ((phiBarToWeightZero k p hp).comp (deltaToDetQuot k p hp)).toRingHom K = I₀
    rw [phiBarToWeightZero_comp_deltaToDetQuot]
  ext x
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subtype.ext_iff,
    detQuotientToDeformedWeightZero_val, Subalgebra.coe_zero]
  change Ideal.Quotient.mk (deformedRepIdeal k p hp γ) (phiBarToWeightZero k p hp x).1 = 0 ↔
    x ∈ I
  rw [Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro hmem
    let _ := mathscrRDeltaAlgebra k p hp
    have hsmul := (mem_mathscrRGrading_and_deformedRepIdeal_iff k p hp hγ 0
      (phiBarToWeightZero k p hp x).1).mp ⟨(phiBarToWeightZero k p hp x).2, hmem⟩
    have hin : ∀ z ∈ K • mathscrRGradingDeltaSubmodule k p hp 0,
        ∃ u ∈ I₀, u.1 = z := fun z hz ↦
      Submodule.smul_induction_on hz
        (fun r hr y hy ↦
          let hy' : y ∈ mathscrRWeightZero k p hp :=
            (mem_mathscrRGradingDeltaSubmodule_iff k p hp 0 y).mp hy
          ⟨piComorphism k p hp r * ⟨y, hy'⟩,
            I₀.mul_mem_right ⟨y, hy'⟩ (Ideal.mem_map_of_mem _ hr), rfl⟩)
        (by rintro _ _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩; exact ⟨u₁ + u₂, I₀.add_mem hu₁ hu₂, rfl⟩)
    obtain ⟨u, hu, huval⟩ := hin _ hsmul
    have hux : u = phiBarToWeightZero k p hp x := Subtype.ext huval
    rw [hux, ← hI₀, Ideal.map] at hu
    have hpull : ∀ w ∈ Ideal.span ((phiBarToWeightZero k p hp).toRingHom '' I),
        ∃ v ∈ I, phiBarToWeightZero k p hp v = w := fun w hw ↦
      Submodule.span_induction (by rintro _ ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩)
        ⟨0, I.zero_mem, map_zero _⟩
        (by rintro _ _ _ _ ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, rfl⟩
            exact ⟨v₁ + v₂, I.add_mem hv₁ hv₂, map_add _ _ _⟩)
        (fun a _ _ ⟨v, hv, hv_eq⟩ ↦ by
          obtain ⟨q, hq⟩ := (phiBarToWeightZero_bijective k p hp).2 a
          exact ⟨q * v, I.mul_mem_left q hv, by
            rw [smul_eq_mul, map_mul (phiBarToWeightZero k p hp), hq, hv_eq]⟩) hw
    obtain ⟨v, hv, hvx⟩ := hpull _ hu
    exact ((phiBarToWeightZero_bijective k p hp).1 hvx) ▸ hv
  · intro hx
    have hmem₀ : phiBarToWeightZero k p hp x ∈ I₀ := by
      rw [← hI₀]; exact Ideal.mem_map_of_mem _ hx
    have hmap : Ideal.map (mathscrRWeightZero k p hp).val.toRingHom I₀ =
        deformedRepIdeal k p hp γ := by
      rw [Ideal.map_map]; exact map_ker_deltaEvalHom_eq_deformedRepIdeal k p hp hγ
    exact hmap ▸ Ideal.mem_map_of_mem _ hmem₀

/-- Remark 4.4 (affine fiber of `π` above `γ ∈ Δ`): `Spec (deformedRepWeightZero k p hp γ)`
is the scheme-theoretic fiber of `piSpec k p hp` above `γ : Spec k ⟶ Spec (DeltaCoordRing k p)`. -/
theorem isPullback_piSpec_fiber (k : Type u) [CommRing k] (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
    {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) :
    IsPullback (Spec.map (CommRingCat.ofHom (detQuotientToDeformedWeightZero k p hp γ).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap k (deformedRepWeightZero k p hp γ))))
      (piSpec k p hp)
      (Spec.map (CommRingCat.ofHom (deltaEvalHom k γ).toRingHom)) := by
  let algS : Algebra (DeltaCoordRing k p) k := (deltaEvalHom k γ).toRingHom.toAlgebra
  let algA : Algebra (DeltaCoordRing k p) (detQuotientRing k p) :=
    (deltaToDetQuot k p hp).toRingHom.toAlgebra
  let algB : Algebra (DeltaCoordRing k p) (deformedRepWeightZero k p hp γ) :=
    ((algebraMap k (deformedRepWeightZero k p hp γ)).comp (deltaEvalHom k γ).toRingHom).toAlgebra
  let algSB : Algebra k (deformedRepWeightZero k p hp γ) := inferInstance
  let tower : @IsScalarTower (DeltaCoordRing k p) k (deformedRepWeightZero k p hp γ)
      algS.toSMul algSB.toSMul algB.toSMul :=
    @IsScalarTower.of_algebraMap_eq (DeltaCoordRing k p) k (deformedRepWeightZero k p hp γ)
      _ _ _ algS algSB algB fun _ ↦ rfl
  let fDelta : @AlgHom (DeltaCoordRing k p) (detQuotientRing k p)
      (deformedRepWeightZero k p hp γ) _ _ _ algA algB :=
    { (detQuotientToDeformedWeightZero k p hp γ).toRingHom with
      commutes' := detQuotientToDeformedWeightZero_comp_deltaToDetQuot k p hp γ }
  have hS : Function.Surjective (@algebraMap (DeltaCoordRing k p) k _ _ algS) := fun r ↦
    ⟨MvPolynomial.C r, by
      change deltaEvalHom k γ (MvPolynomial.C r) = r
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl⟩
  have hbc := @isBaseChange_of_surjective_ker_eq_map (DeltaCoordRing k p) k (detQuotientRing k p)
    (deformedRepWeightZero k p hp γ) _ _ _ _ algS algA algB algSB tower hS fDelta
    (detQuotientToDeformedWeightZero_surjective k p hp γ)
    (ker_detQuotientToDeformedWeightZero k p hp hγ)
  exact @isPullback_Spec_of_isBaseChange (DeltaCoordRing k p) k (detQuotientRing k p)
    (deformedRepWeightZero k p hp γ) _ _ _ _ algS algA algB algSB tower fDelta hbc

/-- Remark 4.4 over an infinite field: `Spec (deformedRepG k p γ)` is the scheme-theoretic fiber
of `piSpec k p Fact.out` above `γ ∈ deltaSubspace k p`. -/
theorem isPullback_piSpec_fiber_mathscrRG (k : Type u) [Field k] [Infinite k] (p : Fin 3 → ℕ)
    [Fact (∀ i, 0 < p i)] {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) :
    let e := Subalgebra.equivOfEq _ _ (deformedRepG_eq_deformedRepWeightZero k p Fact.out γ)
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (e.symm.toAlgHom.comp (detQuotientToDeformedWeightZero k p Fact.out γ)).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap k (deformedRepG k p γ))))
      (piSpec k p Fact.out)
      (Spec.map (CommRingCat.ofHom (deltaEvalHom k γ).toRingHom)) := by
  dsimp only
  let e := Subalgebra.equivOfEq _ _ (deformedRepG_eq_deformedRepWeightZero k p Fact.out γ)
  let iso : Spec (.of (deformedRepWeightZero k p Fact.out γ)) ≅ Spec (.of (deformedRepG k p γ)) :=
    Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  refine (isPullback_piSpec_fiber k p Fact.out hγ).of_iso iso (.refl _) (.refl _) (.refl _) ?_ ?_
    ?_ ?_
  · simp only [iso, Functor.mapIso_hom, Iso.op_hom, Iso.refl_hom, Category.comp_id]
    change _ = Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫ _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
  · simp only [iso, Functor.mapIso_hom, Iso.op_hom, Iso.refl_hom, Category.comp_id]
    change _ = Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫ _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
  · simp
  · simp

/-- Canonical `k`-algebra surjection `detQuotientRing k p →ₐ[k] detSurfaceRing k p`. -/
@[expose] noncomputable def detQuotientToDetSurface (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) : detQuotientRing k p →ₐ[k] detSurfaceRing k p :=
  (detQuotientRing_fiberAtZero_equiv_detSurfaceRing k p hp).toAlgHom.comp
    (Ideal.Quotient.mkₐ k _)

/-- Remark 4.4 at `0 ∈ Δ`: `Spec (detSurfaceRing k p)` is the scheme-theoretic fiber of
`piSpec k p hp` above `0 : DeformParams k p`. -/
theorem isPullback_piSpec_zero_detSurface (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) :
    IsPullback (Spec.map (CommRingCat.ofHom (detQuotientToDetSurface k p hp).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap k (detSurfaceRing k p))))
      (piSpec k p hp)
      (Spec.map (CommRingCat.ofHom (deltaEvalHom k (0 : DeformParams k p)).toRingHom)) := by
  let γ₀ : DeformParams k p := 0
  let algS : Algebra (DeltaCoordRing k p) k := (deltaEvalHom k γ₀).toRingHom.toAlgebra
  let algA : Algebra (DeltaCoordRing k p) (detQuotientRing k p) :=
    (deltaToDetQuot k p hp).toRingHom.toAlgebra
  let algB : Algebra (DeltaCoordRing k p) (detSurfaceRing k p) :=
    ((algebraMap k (detSurfaceRing k p)).comp (deltaEvalHom k γ₀).toRingHom).toAlgebra
  let algSB : Algebra k (detSurfaceRing k p) := inferInstance
  let tower : @IsScalarTower (DeltaCoordRing k p) k (detSurfaceRing k p)
      algS.toSMul algSB.toSMul algB.toSMul :=
    @IsScalarTower.of_algebraMap_eq (DeltaCoordRing k p) k (detSurfaceRing k p)
      _ _ _ algS algSB algB fun _ ↦ rfl
  let J₀ := Ideal.map (deltaToDetQuot k p hp).toRingHom
    (RingHom.ker (deltaEvalHom k γ₀).toRingHom)
  let eqv := detQuotientRing_fiberAtZero_equiv_detSurfaceRing k p hp
  have hcomm : ∀ r : DeltaCoordRing k p,
      detQuotientToDetSurface k p hp (deltaToDetQuot k p hp r) =
        algebraMap k (detSurfaceRing k p) (deltaEvalHom k γ₀ r) := fun r ↦ by
    have hmem : deltaToDetQuot k p hp r -
        algebraMap k (detQuotientRing k p) (deltaEvalHom k γ₀ r) ∈ J₀ := by
      have hkr : r - MvPolynomial.C (deltaEvalHom k γ₀ r) ∈
          RingHom.ker (deltaEvalHom k γ₀).toRingHom := by
        change deltaEvalHom k γ₀ (r - MvPolynomial.C (deltaEvalHom k γ₀ r)) = 0
        rw [map_sub, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]; exact sub_self _
      have hm : (deltaToDetQuot k p hp) (r - MvPolynomial.C (deltaEvalHom k γ₀ r)) ∈ J₀ :=
        Ideal.mem_map_of_mem (deltaToDetQuot k p hp).toRingHom hkr
      rwa [map_sub (deltaToDetQuot k p hp), ← MvPolynomial.algebraMap_eq,
        AlgHom.commutes (deltaToDetQuot k p hp)] at hm
    have hq : Ideal.Quotient.mkₐ k J₀ (deltaToDetQuot k p hp r) =
        algebraMap k (detQuotientRing k p ⧸ J₀) (deltaEvalHom k γ₀ r) := by
      rw [← AlgHom.commutes (Ideal.Quotient.mkₐ k J₀), Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq]
      exact hmem
    change eqv (Ideal.Quotient.mkₐ k J₀ (deltaToDetQuot k p hp r)) = _
    rw [hq, eqv.commutes]
  let fDelta : @AlgHom (DeltaCoordRing k p) (detQuotientRing k p)
      (detSurfaceRing k p) _ _ _ algA algB :=
    { (detQuotientToDetSurface k p hp).toRingHom with commutes' := hcomm }
  have hS : Function.Surjective (@algebraMap (DeltaCoordRing k p) k _ _ algS) := fun r ↦
    ⟨MvPolynomial.C r, by
      change deltaEvalHom k γ₀ (MvPolynomial.C r) = r
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl⟩
  have hsurj : Function.Surjective fDelta :=
    eqv.surjective.comp Ideal.Quotient.mk_surjective
  have hker : RingHom.ker fDelta.toRingHom = J₀ := by
    ext x
    change eqv (Ideal.Quotient.mk J₀ x) = 0 ↔ x ∈ J₀
    rw [map_eq_zero_iff eqv eqv.injective, Ideal.Quotient.eq_zero_iff_mem]
  have hbc := @isBaseChange_of_surjective_ker_eq_map (DeltaCoordRing k p) k (detQuotientRing k p)
    (detSurfaceRing k p) _ _ _ _ algS algA algB algSB tower hS fDelta hsurj hker
  exact @isPullback_Spec_of_isBaseChange (DeltaCoordRing k p) k (detQuotientRing k p)
    (detSurfaceRing k p) _ _ _ _ algS algA algB algSB tower fDelta hbc

/-- The graded quotient map `reconToDeformedSemiInvHom k p hp γ` is surjective. -/
theorem reconToDeformedSemiInvHom_surjective (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) :
    Function.Surjective (reconToDeformedSemiInvHom k p hp γ) := by
  classical
  let _ := gradedAlgebraDeformedRep k p hp γ
  intro g
  let g' : ↥(semiInvSubalgebra (deformedRepGrading k p hp γ)) := g
  obtain ⟨d, hd⟩ := (isInternal_semiInvGrading (deformedRepGrading k p hp γ)).2 g'
  have hpiece : ∀ n : ℕ, ∃ f : reconSemiInvRing k p hp,
      reconToDeformedSemiInvHom k p hp γ f = (d n).1 := fun n ↦
    let ⟨f, _, hf⟩ := exists_reconToDeformedSemiInvHom_eq k (d n).2
    ⟨f, hf⟩
  choose fn hfn using hpiece
  refine ⟨∑ n ∈ d.support, fn n, ?_⟩
  rw [map_sum]
  have hsum :
      (∑ n ∈ d.support,
        (reconToDeformedSemiInvHom k p hp γ (fn n) :
          ↥(semiInvSubalgebra (deformedRepGrading k p hp γ)))) =
      DirectSum.coeAddMonoidHom (semiInvGrading (deformedRepGrading k p hp γ)) d := by
    conv_rhs => rw [← DirectSum.sum_support_of d, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [DirectSum.coeAddMonoidHom_of]
    exact hfn n
  exact hsum.trans hd

/-- Graded morphism `moduliDeformed k p hp γ ⟶ moduliRecon k p hp` induced by the closed
immersion `Rep(Λ_γ, δ) ↪ Rep(ℂQ/I, δ)`. -/
@[expose] noncomputable def moduliDeformedToRecon (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) :
    moduliDeformed k p hp γ ⟶ moduliRecon k p hp :=
  Proj.map (reconToDeformedGradedHom k p hp γ)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (reconToDeformedSemiInvHom_surjective k p hp γ))

private noncomputable def moduliReconToDeltaIso (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) :
    let _ := reconSemiInvDeltaAlgebra k p hp
    let _ := gradedAlgebraReconSemiInvDelta k p hp
    moduliRecon k p hp ≅ Proj (reconSemiInvDeltaGrading k p hp) :=
  let _ := reconSemiInvDeltaAlgebra k p hp
  let _ := gradedAlgebraReconSemiInvDelta k p hp
  let f : reconSemiInvDeltaGrading k p hp →+*ᵍ reconSemiInvGrading k p hp :=
    { toRingHom := RingHom.id _
      map_mem := fun hx ↦ hx }
  let g : reconSemiInvGrading k p hp →+*ᵍ reconSemiInvDeltaGrading k p hp :=
    { toRingHom := RingHom.id _
      map_mem := fun hx ↦ hx }
  Proj.mapIso f g (fun _ ↦ rfl) (fun _ ↦ rfl)

private theorem moduliReconToDeltaIso_hom_toSpecCoeff (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) :
    let _ := reconSemiInvDeltaAlgebra k p hp
    let _ := gradedAlgebraReconSemiInvDelta k p hp
    (moduliReconToDeltaIso k p hp).hom ≫ Proj.toSpecCoeff (reconSemiInvDeltaGrading k p hp) =
      phiReconToDelta k p hp := by
  let _ := reconSemiInvDeltaAlgebra k p hp
  let _ := gradedAlgebraReconSemiInvDelta k p hp
  let _ := gradedAlgebraMathscrR k p hp
  let f : reconSemiInvDeltaGrading k p hp →+*ᵍ reconSemiInvGrading k p hp :=
    { toRingHom := RingHom.id _
      map_mem := fun hx ↦ hx }
  let g : reconSemiInvGrading k p hp →+*ᵍ reconSemiInvDeltaGrading k p hp :=
    { toRingHom := RingHom.id _
      map_mem := fun hx ↦ hx }
  change (Proj.mapIso f g (fun _ ↦ rfl) (fun _ ↦ rfl)).hom ≫
    Proj.toSpecCoeff (reconSemiInvDeltaGrading k p hp) = _
  rw [Proj.mapIso_hom, Proj.toSpecCoeff_def, Proj.map_toSpecZero_assoc,
    phiReconToDelta, projToDetQuot, piSpec, Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 3
  apply RingHom.ext
  intro r
  have hcomp := congrArg (fun u : ↥(mathscrRWeightZero k p hp) ↦ (u : mathscrR k p))
    (AlgHom.congr_fun (phiBarToWeightZero_comp_deltaToDetQuot k p hp) r)
  apply Subtype.ext
  apply Subtype.ext
  exact hcomp.symm

/-- Algebra base-change theorem for the projective coordinate rings of `moduliRecon` and
`moduliDeformed` above `γ ∈ deltaSubspace k p`. -/
theorem isBaseChange_reconToDeformedSemiInv (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) :
    let _ : Algebra (DeltaCoordRing k p) k := (deltaEvalHom k γ).toRingHom.toAlgebra
    let _ := reconSemiInvDeltaAlgebra k p hp
    let _ : Algebra (DeltaCoordRing k p) (deformedSemiInvRing k p hp γ) :=
      ((algebraMap k (deformedSemiInvRing k p hp γ)).comp
        (deltaEvalHom k γ).toRingHom).toAlgebra
    let _ : IsScalarTower (DeltaCoordRing k p) k (deformedSemiInvRing k p hp γ) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let fDelta : reconSemiInvRing k p hp →ₐ[DeltaCoordRing k p] deformedSemiInvRing k p hp γ :=
      { (reconToDeformedSemiInvHom k p hp γ).toRingHom with
        commutes' := fun r ↦ by
          apply Subtype.ext
          exact deformedRepMk_piToMathscrR k p hp γ r }
    IsBaseChange k fDelta.toLinearMap := by
  let _ : Algebra (DeltaCoordRing k p) k := (deltaEvalHom k γ).toRingHom.toAlgebra
  let _ := reconSemiInvDeltaAlgebra k p hp
  let _ : Algebra (DeltaCoordRing k p) (deformedSemiInvRing k p hp γ) :=
    ((algebraMap k (deformedSemiInvRing k p hp γ)).comp
      (deltaEvalHom k γ).toRingHom).toAlgebra
  let _ : IsScalarTower (DeltaCoordRing k p) k (deformedSemiInvRing k p hp γ) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let fDelta : reconSemiInvRing k p hp →ₐ[DeltaCoordRing k p] deformedSemiInvRing k p hp γ :=
    { (reconToDeformedSemiInvHom k p hp γ).toRingHom with
      commutes' := fun r ↦ by
        apply Subtype.ext
        exact deformedRepMk_piToMathscrR k p hp γ r }
  have hS : Function.Surjective (algebraMap (DeltaCoordRing k p) k) := fun r ↦
    ⟨MvPolynomial.C r, by
      change deltaEvalHom k γ (MvPolynomial.C r) = r
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl⟩
  have hker : RingHom.ker fDelta.toRingHom =
      Ideal.map (algebraMap (DeltaCoordRing k p) (reconSemiInvRing k p hp))
        (RingHom.ker (algebraMap (DeltaCoordRing k p) k)) := by
    ext x
    exact kernel_reconToDeformedSemiInvHom_eq_smul k p hp hγ x
  exact isBaseChange_of_surjective_ker_eq_map hS fDelta
    (reconToDeformedSemiInvHom_surjective k p hp γ) hker

/-- Remark 4.4 (projective fiber of `φ` above `γ ∈ Δ`): for every `γ ∈ deltaSubspace k p`,
`moduliDeformed k p hp γ` sits in a Cartesian square as the scheme-theoretic fiber of
`phiReconToDelta k p hp` above `γ : Spec k ⟶ Spec (DeltaCoordRing k p)`. -/
theorem moduliRecon_fiber_isPullback (k : Type u) [CommRing k] (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
    {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) :
    IsPullback (moduliDeformedToRecon k p hp γ)
      (Proj.toSpecCoeff (deformedSemiInvGrading k p hp γ))
      (phiReconToDelta k p hp)
      (Spec.map (CommRingCat.ofHom (deltaEvalHom k γ).toRingHom)) := by
  let _ : Algebra (DeltaCoordRing k p) k := (deltaEvalHom k γ).toRingHom.toAlgebra
  let _ := reconSemiInvDeltaAlgebra k p hp
  let _ := gradedAlgebraReconSemiInvDelta k p hp
  let _ : Algebra (DeltaCoordRing k p) (deformedSemiInvRing k p hp γ) :=
    ((algebraMap k (deformedSemiInvRing k p hp γ)).comp
      (deltaEvalHom k γ).toRingHom).toAlgebra
  let _ : IsScalarTower (DeltaCoordRing k p) k (deformedSemiInvRing k p hp γ) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let fGr : reconSemiInvDeltaGrading k p hp →+*ᵍ deformedSemiInvGrading k p hp γ :=
    { toRingHom := (reconToDeformedSemiInvHom k p hp γ).toRingHom
      map_mem := fun hx ↦ reconToDeformedSemiInvHom_mem_grading k hx }
  have hfR : ∀ r : DeltaCoordRing k p,
      fGr (algebraMap (DeltaCoordRing k p) (reconSemiInvRing k p hp) r) =
        algebraMap (DeltaCoordRing k p) (deformedSemiInvRing k p hp γ) r := fun r ↦ by
    apply Subtype.ext
    exact deformedRepMk_piToMathscrR k p hp γ r
  have hbc : IsBaseChange k (AlgHom.mk fGr.toRingHom hfR).toLinearMap :=
    isBaseChange_reconToDeformedSemiInv k p hp hγ
  have hpb := Proj.isPullback_map_of_isBaseChange (reconSemiInvDeltaGrading k p hp) fGr hfR hbc
  let iso := (moduliReconToDeltaIso k p hp).symm
  have hfst : moduliDeformedToRecon k p hp γ =
      Proj.map fGr (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange _ fGr hfR hbc) ≫
        iso.hom := by
    rw [← Iso.comp_inv_eq]
    change moduliDeformedToRecon k p hp γ ≫ (moduliReconToDeltaIso k p hp).hom = _
    rw [moduliDeformedToRecon, moduliReconToDeltaIso, Proj.mapIso_hom, ← Proj.map_comp]
    exact Proj.map_congr (GradedRingHom.ext fun _ ↦ rfl) _ _
  have hbase : iso.hom ≫ phiReconToDelta k p hp =
      Proj.toSpecCoeff (reconSemiInvDeltaGrading k p hp) := by
    change (moduliReconToDeltaIso k p hp).inv ≫ phiReconToDelta k p hp = _
    rw [Iso.inv_comp_eq, moduliReconToDeltaIso_hom_toSpecCoeff]
  refine hpb.of_iso (.refl _) iso (.refl _) (.refl _) ?_ (by simp) ?_ ?_
  · simp [hfst]
  · simpa using hbase.symm
  · rfl

/-! ### Theorem 4.5 / Theorem 1.1: Smoothness of `φ` and Complex Witness -/

/-- Theorem 4.5 / Theorem 1.1: the family morphism
`phiReconToDelta k p hp : moduliRecon k p hp ⟶ Spec (DeltaCoordRing k p)` is smooth of relative
dimension `2` over any commutative ring `k`. -/
theorem thm_simRes_smoothOfRelativeDimension (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) :
    SmoothOfRelativeDimension 2 (phiReconToDelta k p hp) := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 2) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top
    (P := @SmoothOfRelativeDimension.{u} 2)
    (fun c ↦ chartOpenRecon k p hp c) (lemma_cover_moduliRecon k p hp) fun c ↦ ?_
  rw [chartOpenRecon_def]
  have hι : (Proj.basicOpen (reconSemiInvGrading k p hp) (chartSectionRecon k p hp c)).ι =
      (Proj.basicOpenIsoSpec (reconSemiInvGrading k p hp) (chartSectionRecon k p hp c)
          (chartSectionRecon_mem_one k p hp c) one_pos).hom ≫
        Proj.awayι (reconSemiInvGrading k p hp) (chartSectionRecon k p hp c)
          (chartSectionRecon_mem_one k p hp c) one_pos := by
    rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]
  have haway :
      Proj.awayι (reconSemiInvGrading k p hp) (chartSectionRecon k p hp c)
          (chartSectionRecon_mem_one k p hp c) one_pos ≫
        phiReconToDelta k p hp =
      Spec.map (CommRingCat.ofHom (deltaToReconChartAway k p hp c).toRingHom) := by
    let _ := gradedAlgebraMathscrR k p hp
    rw [phiReconToDelta, projToDetQuot, piSpec, ← Category.assoc, Proj.awayι_toSpecZero_assoc,
      ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    apply RingHom.ext
    intro r
    have hcomp := congrArg Subtype.val
      (AlgHom.congr_fun (phiBarToWeightZero_comp_deltaToDetQuot k p hp) r)
    have hsub : (⟨(phiBarToWeightZero k p hp (deltaToDetQuot k p hp r)).1,
        (phiBarToWeightZero k p hp (deltaToDetQuot k p hp r)).2⟩ :
          ↥(mathscrRGrading k p 0)) =
        ⟨(piComorphism k p hp r).1, (piComorphism k p hp r).2⟩ := Subtype.ext hcomp
    change HomogeneousLocalization.fromZeroRingHom (reconSemiInvGrading k p hp)
        (Submonoid.powers (chartSectionRecon k p hp c))
        ((reconSemiInvGradingZeroEquiv k p hp).symm
          ⟨(phiBarToWeightZero k p hp (deltaToDetQuot k p hp r)).1,
            (phiBarToWeightZero k p hp (deltaToDetQuot k p hp r)).2⟩) = _
    rw [hsub]
    rfl
  rw [hι, Category.assoc, haway]
  exact HasRingHomProperty.comp_of_isOpenImmersion
    (@SmoothOfRelativeDimension.{u} 2) _ _
    (smoothOfRelativeDimension_deltaToReconChartAway k p hp c)

/-- Theorem 4.5 / Theorem 1.1: `phiReconToDelta k p hp` is a smooth morphism of schemes. -/
theorem thm_simRes_smooth (k : Type u) [CommRing k] (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) :
    Smooth (phiReconToDelta k p hp) :=
  have := thm_simRes_smoothOfRelativeDimension k p hp
  SmoothOfRelativeDimension.smooth 2 _

/-- Intended-domain witness on `k = ℂ` and `p = ![2, 2, 2]`: the simultaneous resolution diagram
is valid (`phiReconToDelta` is smooth of relative dimension `2`, `piSpec` is flat, `Spec R` is the
central fiber of `piSpec` above `0 ∈ Δ`, and `deformedWitnessParams ∈ deltaSubspace ℂ ![2, 2, 2]`
yields a smooth 2-dimensional deformed GIT fiber). -/
theorem thm_simRes_witness_two_two_two :
    let hp : ∀ i : Fin 3, 0 < (![2, 2, 2] : Fin 3 → ℕ) i := by intro i; fin_cases i <;> decide
    SmoothOfRelativeDimension 2 (phiReconToDelta ℂ ![2, 2, 2] hp) ∧
      Flat (piSpec ℂ ![2, 2, 2] hp) ∧
      Nonempty (Spec (.of (detSurfaceRing ℂ ![2, 2, 2])) ≅
        Spec (.of (detQuotientRing ℂ ![2, 2, 2] ⧸
          Ideal.map (deltaToDetQuot ℂ ![2, 2, 2] hp).toRingHom
            (RingHom.ker (deltaEvalHom ℂ (0 : DeformParams ℂ ![2, 2, 2])).toRingHom)))) ∧
      SmoothOfRelativeDimension 2
        (Proj.toSpecCoeff (deformedSemiInvGrading ℂ ![2, 2, 2] hp deformedWitnessParams)) := by
  intro hp
  exact ⟨thm_simRes_smoothOfRelativeDimension ℂ ![2, 2, 2] hp,
    thm_simRes_flat_pi ℂ ![2, 2, 2] hp,
    ⟨detSurfaceSpecIsoFiberAtZero ℂ ![2, 2, 2] hp⟩,
    cor_moduliDeformed_smoothOfRelativeDimension ℂ ![2, 2, 2] hp
      deformedWitnessParams_mem_deltaSubspace⟩

end SimultaneousResolution

end Papers.arxiv_2309_02982
