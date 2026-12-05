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

public import Mathlib.Topology.KrullDimension
public import Papers.arxiv_2309_02982.DeformedChartModels
public import Papers.arxiv_2309_02982.UndeformedCharts
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange

import Mathlib.AlgebraicGeometry.Morphisms.Basic
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Topology.KrullDimension.Basic

/-!
# Deformed Affine Charts, Smoothness, Krull Dimension 2, and Nonemptiness

Formalizes Proposition 3.8 (`prop_deformedChart_algEquiv`) identifying each standard affine chart
`deformedChartAway k p hp γ c` of `moduliDeformed k p hp γ` with the 4-variable 2-relator surface
ring `deformedChartModelRing k p γ c`, and proves Corollary 3.11
(`cor_moduliDeformed_smoothOfRelativeDimension`, `cor_moduliDeformed_smooth`,
`cor_moduliDeformed_topologicalKrullDim_eq_two`, `cor_moduliDeformed_nonempty`) of
`arXiv:2309.02982` under standard Lean axioms.

## Main declarations

* `reconToDeformedGradedHom`, `reconToDeformedChartHom`, `reconToDeformedChartHom_surjective`,
  `deformedChartNormGen`, `prop_deformedChart_algEquiv`:
  explicit 4-variable 2-relator presentations of all standard charts on `moduliDeformed`.
* `smoothOfRelativeDimension_deformedChartAway`, `cor_moduliDeformed_smoothOfRelativeDimension`,
  `cor_moduliDeformed_smooth`, `cor_moduliDeformed_topologicalKrullDim_eq_two`,
  `cor_moduliDeformed_nonempty`: smoothness of relative dimension 2, Krull dimension 2 over
  fields, and nonemptiness over nontrivial commutative rings.

## Source correspondence

Compiled `DEFORMATIONS_AND_SIMULTANEOUS_RESOLUTION_OF_DETERMINANTAL_SURFACES.tex`
(`arXiv:2309.02982v2`):
* `\label{modulicoverDeformed}` (Proposition 3.8): `prop_deformedChart_algEquiv`.
* `\label{ModuliDeformedReconSmooth}` (Corollary 3.11):
  `cor_moduliDeformed_smoothOfRelativeDimension`, `cor_moduliDeformed_smooth`,
  `cor_moduliDeformed_topologicalKrullDim_eq_two`, `cor_moduliDeformed_nonempty`.
-/

namespace Papers.arxiv_2309_02982

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

universe u

public section DeformedChartEquiv

/-- Graded ring homomorphism `reconSemiInvGrading k p hp →+*ᵍ deformedSemiInvGrading k p hp γ`. -/
@[expose] noncomputable def reconToDeformedGradedHom (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) :
    reconSemiInvGrading k p hp →+*ᵍ deformedSemiInvGrading k p hp γ where
  toRingHom := (reconToDeformedSemiInvHom k p hp γ).toRingHom
  map_mem hx := reconToDeformedSemiInvHom_mem_grading k hx

/-- Pointwise evaluation of `reconToDeformedGradedHom`. -/
@[simp] theorem reconToDeformedGradedHom_apply (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (x : reconSemiInvRing k p hp) :
    reconToDeformedGradedHom k p hp γ x = reconToDeformedSemiInvHom k p hp γ x := rfl

private theorem reconToDeformedAwayMap_fromZero (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p)
    (a : ↥(reconSemiInvGrading k p hp 0)) :
    (HomogeneousLocalization.Away.map (reconToDeformedGradedHom k p hp γ)
        (chartSectionRecon k p hp c)
        (HomogeneousLocalization.fromZeroRingHom (reconSemiInvGrading k p hp)
          (Submonoid.powers (chartSectionRecon k p hp c)) a) :
        deformedChartAway k p hp γ c) =
      HomogeneousLocalization.fromZeroRingHom (deformedSemiInvGrading k p hp γ)
        (Submonoid.powers (chartSectionDeformed k p hp γ c))
        ⟨reconToDeformedSemiInvHom k p hp γ a.1,
          reconToDeformedSemiInvHom_mem_grading k a.2⟩ := by
  have hmk :
      HomogeneousLocalization.fromZeroRingHom (reconSemiInvGrading k p hp)
          (Submonoid.powers (chartSectionRecon k p hp c)) a =
        HomogeneousLocalization.Away.mk (reconSemiInvGrading k p hp)
          (chartSectionRecon_mem_one k p hp c) 0 a.1 (by rw [zero_smul]; exact a.2) := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_fromZeroRingHom, HomogeneousLocalization.Away.val_mk]
    exact (Localization.mk_one_eq_algebraMap a.1).symm
  rw [hmk]
  apply HomogeneousLocalization.val_injective
  refine (congrArg HomogeneousLocalization.val
    (HomogeneousLocalization.Away.map_mk (reconToDeformedGradedHom k p hp γ)
      (chartSectionRecon k p hp c) (chartSectionRecon_mem_one k p hp c) 0 a.1 _)).trans ?_
  have hval := HomogeneousLocalization.Away.val_mk (deformedSemiInvGrading k p hp γ) (d := 1)
    (f := chartSectionDeformed k p hp γ c) 0 (chartSectionDeformed_mem_one k p hp γ c)
    (reconToDeformedSemiInvHom k p hp γ a.1)
    (reconToDeformedSemiInvHom_mem_grading k (by rw [zero_smul]; exact a.2))
  refine hval.trans ?_
  exact (Localization.mk_one_eq_algebraMap _).trans
    (HomogeneousLocalization.val_fromZeroRingHom (deformedSemiInvGrading k p hp γ)
      (Submonoid.powers (chartSectionDeformed k p hp γ c))
      ⟨reconToDeformedSemiInvHom k p hp γ a.1,
        reconToDeformedSemiInvHom_mem_grading k a.2⟩).symm

/-- Canonical `k`-algebra map `reconChartAway k p hp c →ₐ[k] deformedChartAway k p hp γ c`. -/
noncomputable def reconToDeformedChartHom (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) :
    reconChartAway k p hp c →ₐ[k] deformedChartAway k p hp γ c :=
  { HomogeneousLocalization.Away.map (reconToDeformedGradedHom k p hp γ)
      (chartSectionRecon k p hp c) with
    commutes' r := by
      change (HomogeneousLocalization.Away.map (reconToDeformedGradedHom k p hp γ)
          (chartSectionRecon k p hp c)
          (HomogeneousLocalization.fromZeroRingHom (reconSemiInvGrading k p hp)
            (Submonoid.powers (chartSectionRecon k p hp c))
            (algebraMap k ↥(reconSemiInvGrading k p hp 0) r)) :
          deformedChartAway k p hp γ c) =
        algebraMap k (deformedChartAway k p hp γ c) r
      rw [reconToDeformedAwayMap_fromZero]
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.val_fromZeroRingHom, HomogeneousLocalization.val_algebraMap,
        IsScalarTower.algebraMap_apply k (deformedSemiInvRing k p hp γ)
          (Localization (Submonoid.powers (chartSectionDeformed k p hp γ c)))]
      exact congrArg (algebraMap (deformedSemiInvRing k p hp γ) _)
        ((reconToDeformedSemiInvHom k p hp γ).commutes r) }

/-- `reconToDeformedChartHom` is surjective on every standard chart. -/
theorem reconToDeformedChartHom_surjective (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) :
    Function.Surjective (reconToDeformedChartHom k p hp γ c) := by
  change Function.Surjective
    (HomogeneousLocalization.Away.map (reconToDeformedGradedHom k p hp γ)
      (chartSectionRecon k p hp c))
  refine HomogeneousLocalization.Away.map_surjective_of_grade_subset_range
    (fun i _ x hx ↦ ?_) (chartSectionRecon_mem_one k p hp c) one_pos
  obtain ⟨f, _, hf⟩ := exists_reconToDeformedSemiInvHom_eq k hx
  exact ⟨f, hf⟩

private theorem reconToDeformedChartHom_zero (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) :
    reconToDeformedChartHom k p hp γ c 0 = 0 :=
  (reconToDeformedChartHom k p hp γ c).toRingHom.map_zero

private theorem reconToDeformedChartHom_one (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) :
    reconToDeformedChartHom k p hp γ c 1 = 1 :=
  (reconToDeformedChartHom k p hp γ c).toRingHom.map_one

private theorem reconToDeformedChartHom_add (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p)
    (x y : reconChartAway k p hp c) :
    reconToDeformedChartHom k p hp γ c (x + y) =
      reconToDeformedChartHom k p hp γ c x + reconToDeformedChartHom k p hp γ c y :=
  (reconToDeformedChartHom k p hp γ c).toRingHom.map_add x y

private theorem reconToDeformedChartHom_sub (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p)
    (x y : reconChartAway k p hp c) :
    reconToDeformedChartHom k p hp γ c (x - y) =
      reconToDeformedChartHom k p hp γ c x - reconToDeformedChartHom k p hp γ c y :=
  (reconToDeformedChartHom k p hp γ c).toRingHom.map_sub x y

private theorem reconToDeformedChartHom_mul (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p)
    (x y : reconChartAway k p hp c) :
    reconToDeformedChartHom k p hp γ c (x * y) =
      reconToDeformedChartHom k p hp γ c x * reconToDeformedChartHom k p hp γ c y :=
  (reconToDeformedChartHom k p hp γ c).toRingHom.map_mul x y

private theorem reconToDeformedChartHom_algebraMap (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) (r : k) :
    reconToDeformedChartHom k p hp γ c (algebraMap k (reconChartAway k p hp c) r) =
      algebraMap k (deformedChartAway k p hp γ c) r :=
  (reconToDeformedChartHom k p hp γ c).commutes r

private theorem reconToDeformedChartHom_prod (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) {ι : Type} (s : Finset ι)
    (g : ι → reconChartAway k p hp c) :
    reconToDeformedChartHom k p hp γ c (∏ i ∈ s, g i) =
      ∏ i ∈ s, reconToDeformedChartHom k p hp γ c (g i) :=
  map_prod (reconToDeformedChartHom k p hp γ c).toRingHom g s

private theorem deformedArmPoly_eq_local (k : Type u) [CommRing k] {p : Fin 3 → ℕ}
    (γ : DeformParams k p) (s : Fin 3) (i : Fin (p s - 1)) :
    deformedArmPoly k γ s i =
      twoCycle k s ⟨i.1, by omega⟩ - twoCycle k s ⟨i.1 + 1, by omega⟩ -
        MvPolynomial.C (γ.arm s i) := rfl

private theorem deformedChartEvalRep_mem_twoCyclePolys (k : Type u) [CommRing k]
    {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i) {γ : DeformParams k p}
    (hγ : γ ∈ deltaSubspace k p) (c : ChartIndex p) {f : repCoordRing k p}
    (hf : f ∈ deformedTwoCyclePolys k p hp γ) :
    deformedChartEvalRep k k γ c f = 0 := by
  rcases hf with ⟨⟨s, i⟩, rfl⟩ | rfl | rfl | rfl | rfl
  · dsimp only
    rw [deformedArmPoly_eq_local, map_sub, map_sub, deformedChartEvalRep_twoCycle,
      deformedChartEvalRep_twoCycle, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      deformedChartTwoCycleVal_sub_succ k γ c s i, sub_self]
  · rw [map_sub, map_sub, deformedChartEvalRep_twoCycle, deformedChartEvalRep_twoCycle,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Fin.val_mk,
      deformedChartTwoCycleVal_zero, deformedChartTwoCycleVal_zero]
    exact sub_eq_zero.mpr (deformedChartTwoCycleZeroVal_a k γ c)
  · rw [map_sub, map_sub, deformedChartEvalRep_twoCycle, deformedChartEvalRep_twoCycle,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Fin.val_mk,
      deformedChartTwoCycleVal_zero, deformedChartTwoCycleVal_zero]
    exact sub_eq_zero.mpr (deformedChartTwoCycleZeroVal_b k γ c)
  · rw [map_sub, map_sub, deformedChartEvalRep_twoCycle, deformedChartEvalRep_twoCycle,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact sub_eq_zero.mpr (deformedChartTwoCycleVal_A k hγ c)
  · rw [map_sub, map_sub, deformedChartEvalRep_twoCycle, deformedChartEvalRep_twoCycle,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact sub_eq_zero.mpr (deformedChartTwoCycleVal_B k hγ c)

private noncomputable def deformedChartFwdSemiInv (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) (c : ChartIndex p) :
    deformedSemiInvRing k p hp γ →ₐ[k] deformedChartModelRing k p γ c :=
  let evDef : deformedRepCoordRing k p hp γ →ₐ[k] deformedChartModelRing k p γ c :=
    Ideal.Quotient.liftₐ (deformedRepIdeal k p hp γ) (deformedChartEvalMathscrR k k γ c)
      fun x hx ↦ by
        change x ∈ RingHom.ker (deformedChartEvalMathscrR k k γ c).toRingHom
        refine (Ideal.span_le.mpr ?_) hx
        rintro _ ⟨f, hf, rfl⟩
        exact deformedChartEvalRep_mem_twoCyclePolys k hp hγ c hf
  evDef.comp (deformedSemiInvRing k p hp γ).val

private theorem deformedChartFwdSemiInv_chartSection (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) (c : ChartIndex p) :
    deformedChartFwdSemiInv k p hp hγ c (chartSectionDeformed k p hp γ c) = 1 :=
  deformedChartEvalRep_chartSectionPoly k k hp γ c

private theorem unit_pow_inv_val_eq_one_local {R : Type*} [CommRing R] {x : R} (hx : x = 1)
    {h : IsUnit x} (n : ℕ) : (((h.unit ^ n)⁻¹ : Rˣ) : R) = 1 := by
  rw [Units.val_eq_one, inv_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one,
    h.unit_spec, hx, one_pow]

private noncomputable def deformedChartFwdHom (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) (c : ChartIndex p) :
    deformedChartAway k p hp γ c →ₐ[k] deformedChartModelRing k p γ c :=
  let ev := deformedChartFwdSemiInv k p hp hγ c
  have hev : IsUnit (ev (chartSectionDeformed k p hp γ c)) := by
    rw [deformedChartFwdSemiInv_chartSection]
    exact isUnit_one
  { HomogeneousLocalization.Away.lift (deformedSemiInvGrading k p hp γ) ev.toRingHom hev with
    commutes' r := by
      change HomogeneousLocalization.Away.lift (deformedSemiInvGrading k p hp γ) ev.toRingHom hev
          (algebraMap ↥(deformedSemiInvGrading k p hp γ 0) (deformedChartAway k p hp γ c)
            (algebraMap k ↥(deformedSemiInvGrading k p hp γ 0) r)) =
        algebraMap k (deformedChartModelRing k p γ c) r
      rw [HomogeneousLocalization.Away.lift_algebraMap]
      exact ev.commutes r }

private theorem deformedChartFwdHom_add (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) (c : ChartIndex p)
    (x y : deformedChartAway k p hp γ c) :
    deformedChartFwdHom k p hp hγ c (x + y) =
      deformedChartFwdHom k p hp hγ c x + deformedChartFwdHom k p hp hγ c y :=
  (deformedChartFwdHom k p hp hγ c).toRingHom.map_add x y

private theorem deformedChartFwdHom_mul (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) (c : ChartIndex p)
    (x y : deformedChartAway k p hp γ c) :
    deformedChartFwdHom k p hp hγ c (x * y) =
      deformedChartFwdHom k p hp hγ c x * deformedChartFwdHom k p hp hγ c y :=
  (deformedChartFwdHom k p hp hγ c).toRingHom.map_mul x y

private theorem deformedChartFwdHom_algebraMap (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) (c : ChartIndex p)
    (r : k) :
    deformedChartFwdHom k p hp hγ c (algebraMap k (deformedChartAway k p hp γ c) r) =
      algebraMap k (deformedChartModelRing k p γ c) r :=
  (deformedChartFwdHom k p hp hγ c).commutes r

private theorem deformedChartFwdHom_comp_reconNormArrow (k : Type u) [CommRing k]
    (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p)
    (c : ChartIndex p) (e : DoubledArrow p) :
    deformedChartFwdHom k p hp hγ c
        (reconToDeformedChartHom k p hp γ c (reconNormArrow k p hp c e)) =
      deformedChartArrowVal k γ c e := by
  have hev :
      IsUnit ((deformedChartFwdSemiInv k p hp hγ c).toRingHom
        ((reconToDeformedGradedHom k p hp γ) (chartSectionRecon k p hp c))) := by
    change IsUnit (deformedChartFwdSemiInv k p hp hγ c (chartSectionDeformed k p hp γ c))
    rw [deformedChartFwdSemiInv_chartSection]
    exact isUnit_one
  have hcomp :=
    HomogeneousLocalization.Away.lift_comp_map (deformedChartFwdSemiInv k p hp hγ c).toRingHom
      (reconToDeformedGradedHom k p hp γ) (s := chartSectionRecon k p hp c) hev
  have hpt := RingHom.congr_fun hcomp (reconNormArrow k p hp c e)
  change HomogeneousLocalization.Away.lift (deformedSemiInvGrading k p hp γ)
      (deformedChartFwdSemiInv k p hp hγ c).toRingHom hev
      (HomogeneousLocalization.Away.map (reconToDeformedGradedHom k p hp γ)
        (chartSectionRecon k p hp c) (reconNormArrow k p hp c e)) = _
  rw [show HomogeneousLocalization.Away.lift (deformedSemiInvGrading k p hp γ)
        (deformedChartFwdSemiInv k p hp hγ c).toRingHom hev
        (HomogeneousLocalization.Away.map (reconToDeformedGradedHom k p hp γ)
          (chartSectionRecon k p hp c) (reconNormArrow k p hp c e)) =
      ((HomogeneousLocalization.Away.lift (deformedSemiInvGrading k p hp γ)
        (deformedChartFwdSemiInv k p hp hγ c).toRingHom hev).comp
        (HomogeneousLocalization.Away.map (reconToDeformedGradedHom k p hp γ)
          (chartSectionRecon k p hp c))) (reconNormArrow k p hp c e) from rfl,
    hpt, reconNormArrow_def, HomogeneousLocalization.Away.lift_mk]
  have hev_sec :
      ((deformedChartFwdSemiInv k p hp hγ c).toRingHom.comp
        (reconToDeformedGradedHom k p hp γ).toRingHom) (chartSectionRecon k p hp c) = 1 :=
    deformedChartEvalRep_chartSectionPoly k k hp γ c
  have hcof :
      deformedChartEvalRep k k γ c
        (undeformedChartCofactor k p hp c (doubledArrowHead p e)) = 1 := by
    rw [undeformedChartCofactor_def, map_prod (deformedChartEvalRep k k γ c)]
    exact Finset.prod_eq_one fun w _ ↦ deformedChartEvalRep_chartTreeVertexPoly k k hp γ c w
  change deformedChartEvalRep k k γ c
      (chartTreeVertexPoly k p hp c (doubledArrowTail p e) * MvPolynomial.X e *
        undeformedChartCofactor k p hp c (doubledArrowHead p e)) * _ = _
  rw [unit_pow_inv_val_eq_one_local hev_sec 1, mul_one,
    map_mul (deformedChartEvalRep k k γ c), map_mul (deformedChartEvalRep k k γ c),
    deformedChartEvalRep_chartTreeVertexPoly, hcof, one_mul, mul_one,
    deformedChartEvalRep_X]

/-- Normalized arrow coordinate `Y_i` in `deformedChartAway k p hp γ c` for `i : Fin 4`. -/
noncomputable def deformedChartNormGen (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) (i : Fin 4) :
    deformedChartAway k p hp γ c :=
  reconToDeformedChartHom k p hp γ c (reconNormArrow k p hp c (deformedChartGenArrow c i))

private noncomputable def deformedChartTwoCycleElem (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) (s : Fin 3) (j : Fin (p s)) :
    deformedChartAway k p hp γ c :=
  reconToDeformedChartHom k p hp γ c
    (HomogeneousLocalization.fromZeroRingHom (reconSemiInvGrading k p hp)
      (Submonoid.powers (chartSectionRecon k p hp c))
      ⟨reconSemiInvMk k hp (n := 0) (f := twoCycle k s j)
          (by simpa only [zero_smul] using twoCycle_isWeightedHomogeneous k s j),
        reconSemiInvMk_mem k hp _⟩)

private theorem deformedChartNormArrow_twoCycle (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) (s : Fin 3) (j : Fin (p s)) :
    reconToDeformedChartHom k p hp γ c (reconNormArrow k p hp c (.inl ⟨s, j⟩)) *
        reconToDeformedChartHom k p hp γ c (reconNormArrow k p hp c (.inr ⟨s, j⟩)) =
      deformedChartTwoCycleElem k p hp γ c s j := by
  rw [← reconToDeformedChartHom_mul, reconNormArrow_twoCycle, deformedChartTwoCycleElem]

private theorem reconZeroToChart_mk_eq_zero_of_mem (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p)
    {f : repCoordRing k p} (hf0 : f.IsWeightedHomogeneous (arrowWeight p) (0 • kingWeight p))
    (hmem : f ∈ Ideal.span (deformedTwoCyclePolys k p hp γ)) :
    reconToDeformedChartHom k p hp γ c
        (HomogeneousLocalization.fromZeroRingHom (reconSemiInvGrading k p hp)
          (Submonoid.powers (chartSectionRecon k p hp c))
          ⟨reconSemiInvMk k hp hf0, reconSemiInvMk_mem k hp hf0⟩) = 0 := by
  have hzero : reconToDeformedSemiInvHom k p hp γ (reconSemiInvMk k hp hf0) = 0 := by
    apply Subtype.ext
    rw [reconToDeformedSemiInvHom_val, reconSemiInvMk_val, Subalgebra.coe_zero]
    change Ideal.Quotient.mk (deformedRepIdeal k p hp γ) (mathscrRMk k p f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hm := Ideal.mem_map_of_mem (mathscrRMk k p).toRingHom hmem
    rwa [Ideal.map_span] at hm
  change (HomogeneousLocalization.Away.map (reconToDeformedGradedHom k p hp γ)
      (chartSectionRecon k p hp c)
      (HomogeneousLocalization.fromZeroRingHom (reconSemiInvGrading k p hp)
        (Submonoid.powers (chartSectionRecon k p hp c))
        ⟨reconSemiInvMk k hp hf0, reconSemiInvMk_mem k hp hf0⟩) :
      deformedChartAway k p hp γ c) = 0
  rw [reconToDeformedAwayMap_fromZero]
  have harg : (⟨reconToDeformedSemiInvHom k p hp γ (reconSemiInvMk k hp hf0),
      reconToDeformedSemiInvHom_mem_grading k (reconSemiInvMk_mem k hp hf0)⟩ :
        ↥(deformedSemiInvGrading k p hp γ 0)) = 0 := Subtype.ext hzero
  rw [harg]
  exact (HomogeneousLocalization.fromZeroRingHom (deformedSemiInvGrading k p hp γ)
    (Submonoid.powers (chartSectionDeformed k p hp γ c))).map_zero

private theorem deformedChartTwoCycleElem_sub_eq (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p)
    (s₁ : Fin 3) (j₁ : Fin (p s₁)) (s₂ : Fin 3) (j₂ : Fin (p s₂)) (r : k)
    (hmem : twoCycle k s₁ j₁ - twoCycle k s₂ j₂ - MvPolynomial.C r ∈
      Ideal.span (deformedTwoCyclePolys k p hp γ)) :
    deformedChartTwoCycleElem k p hp γ c s₁ j₁ -
        deformedChartTwoCycleElem k p hp γ c s₂ j₂ =
      algebraMap k (deformedChartAway k p hp γ c) r := by
  have hf0 : (twoCycle k s₁ j₁ - twoCycle k s₂ j₂ - MvPolynomial.C r).IsWeightedHomogeneous
      (arrowWeight p) (0 • kingWeight p) := by
    rw [zero_smul]
    exact ((twoCycle_isWeightedHomogeneous k s₁ j₁).sub
      (twoCycle_isWeightedHomogeneous k s₂ j₂)).sub (MvPolynomial.isWeightedHomogeneous_C _ r)
  have h0 := reconZeroToChart_mk_eq_zero_of_mem k p hp γ c hf0 hmem
  let z0 := HomogeneousLocalization.fromZeroRingHom (reconSemiInvGrading k p hp)
    (Submonoid.powers (chartSectionRecon k p hp c))
  let x1 : ↥(reconSemiInvGrading k p hp 0) :=
    ⟨reconSemiInvMk k hp (n := 0) (f := twoCycle k s₁ j₁)
        (by simpa only [zero_smul] using twoCycle_isWeightedHomogeneous k s₁ j₁),
      reconSemiInvMk_mem k hp _⟩
  let x2 : ↥(reconSemiInvGrading k p hp 0) :=
    ⟨reconSemiInvMk k hp (n := 0) (f := twoCycle k s₂ j₂)
        (by simpa only [zero_smul] using twoCycle_isWeightedHomogeneous k s₂ j₂),
      reconSemiInvMk_mem k hp _⟩
  let xr : ↥(reconSemiInvGrading k p hp 0) :=
    algebraMap k ↥(reconSemiInvGrading k p hp 0) r
  have hsplit :
      (⟨reconSemiInvMk k hp hf0, reconSemiInvMk_mem k hp hf0⟩ : ↥(reconSemiInvGrading k p hp 0)) =
        x1 - x2 - xr := by
    apply Subtype.ext; apply Subtype.ext
    change mathscrRMk k p (twoCycle k s₁ j₁ - twoCycle k s₂ j₂ - MvPolynomial.C r) =
      mathscrRMk k p (twoCycle k s₁ j₁) - mathscrRMk k p (twoCycle k s₂ j₂) -
        algebraMap k (mathscrR k p) r
    rw [map_sub, map_sub, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  let f := reconToDeformedChartHom k p hp γ c
  have heq : f (z0 ⟨reconSemiInvMk k hp hf0, reconSemiInvMk_mem k hp hf0⟩) =
      f (z0 x1) - f (z0 x2) - algebraMap k (deformedChartAway k p hp γ c) r := by
    calc f (z0 ⟨reconSemiInvMk k hp hf0, reconSemiInvMk_mem k hp hf0⟩)
        = f (z0 (x1 - x2 - xr)) := congrArg (fun u ↦ f (z0 u)) hsplit
      _ = f (z0 (x1 - x2) - z0 xr) := congrArg f (z0.map_sub (x1 - x2) xr)
      _ = f (z0 (x1 - x2)) - f (z0 xr) := reconToDeformedChartHom_sub k p hp γ c _ _
      _ = (f (z0 x1) - f (z0 x2)) - f (z0 xr) := by
          refine congrArg (· - f (z0 xr)) ?_
          exact (congrArg f (z0.map_sub x1 x2)).trans (reconToDeformedChartHom_sub k p hp γ c _ _)
      _ = f (z0 x1) - f (z0 x2) - algebraMap k (deformedChartAway k p hp γ c) r :=
          congrArg (f (z0 x1) - f (z0 x2) - ·) (f.commutes r)
  exact sub_eq_zero.mp (heq.symm.trans h0)

private theorem deformedChartTwoCycleElem_eq_zero_sub_prefix (k : Type u) [CommRing k]
    (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p)
    (s : Fin 3) (j : Fin (p s)) :
    deformedChartTwoCycleElem k p hp γ c s j =
      deformedChartTwoCycleElem k p hp γ c s ⟨0, hp s⟩ -
        algebraMap k (deformedChartAway k p hp γ c) (deformedArmPrefixSum k γ s j.1) := by
  let alg : k →+* deformedChartAway k p hp γ c := algebraMap k (deformedChartAway k p hp γ c)
  rcases j with ⟨n, hn⟩
  induction n with
  | zero =>
    change deformedChartTwoCycleElem k p hp γ c s ⟨0, hn⟩ =
      deformedChartTwoCycleElem k p hp γ c s ⟨0, hp s⟩ - alg (deformedArmPrefixSum k γ s 0)
    rw [deformedArmPrefixSum_zero, alg.map_zero, sub_zero]
  | succ n ih =>
    have ih' := ih (Nat.lt_of_succ_lt hn)
    have hstep :
        deformedChartTwoCycleElem k p hp γ c s ⟨n, Nat.lt_of_succ_lt hn⟩ -
            deformedChartTwoCycleElem k p hp γ c s ⟨n + 1, hn⟩ =
          alg (γ.arm s ⟨n, by omega⟩) :=
      deformedChartTwoCycleElem_sub_eq k p hp γ c s ⟨n, Nat.lt_of_succ_lt hn⟩ s ⟨n + 1, hn⟩
        (γ.arm s ⟨n, by omega⟩)
        (Ideal.subset_span (.inl ⟨⟨s, ⟨n, by omega⟩⟩, rfl⟩))
    have hpref :
        alg (deformedArmPrefixSum k γ s (n + 1)) =
          alg (deformedArmPrefixSum k γ s n) + alg (γ.arm s ⟨n, by omega⟩) := by
      rw [deformedArmPrefixSum_succ_of_lt k γ s (by omega), alg.map_add]
    change deformedChartTwoCycleElem k p hp γ c s ⟨n + 1, hn⟩ =
      deformedChartTwoCycleElem k p hp γ c s ⟨0, hp s⟩ - alg (deformedArmPrefixSum k γ s (n + 1))
    rw [hpref, ← hstep]
    have hsub : ∀ {R : Type u} [CommRing R] (a b d e : R), b = a - d → a - (d + (b - e)) = e :=
      fun a b d e h ↦ by subst h; ring
    exact (hsub _ _ _ _ ih').symm

private theorem deformedChartTwoCycleElem_cut1 (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) :
    deformedChartTwoCycleElem k p hp γ c (deformedChartArm1 c) (deformedChartCut1 c) =
      deformedChartNormGen k p hp γ c 0 * deformedChartNormGen k p hp γ c 1 :=
  (deformedChartNormArrow_twoCycle k p hp γ c (deformedChartArm1 c) (deformedChartCut1 c)).symm

private theorem deformedChartTwoCycleElem_cut2 (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) :
    deformedChartTwoCycleElem k p hp γ c (deformedChartArm2 c) (deformedChartCut2 c) =
      deformedChartNormGen k p hp γ c 2 * deformedChartNormGen k p hp γ c 3 :=
  (deformedChartNormArrow_twoCycle k p hp γ c (deformedChartArm2 c) (deformedChartCut2 c)).symm

private theorem deformedChartNormGen_rel1 (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) :
    deformedChartNormGen k p hp γ c 0 * deformedChartNormGen k p hp γ c 1 -
      deformedChartNormGen k p hp γ c 2 * deformedChartNormGen k p hp γ c 3 +
      algebraMap k (deformedChartAway k p hp γ c) (deformedChartAlpha0 γ c) = 0 := by
  let alg : k →+* deformedChartAway k p hp γ c := algebraMap k (deformedChartAway k p hp γ c)
  have ha :
      deformedChartTwoCycleElem k p hp γ c 1 ⟨0, hp 1⟩ -
          deformedChartTwoCycleElem k p hp γ c 0 ⟨0, hp 0⟩ = alg γ.a :=
    deformedChartTwoCycleElem_sub_eq k p hp γ c 1 ⟨0, hp 1⟩ 0 ⟨0, hp 0⟩ γ.a
      (Ideal.subset_span (.inr (.inl rfl)))
  have hb :
      deformedChartTwoCycleElem k p hp γ c 1 ⟨0, hp 1⟩ -
          deformedChartTwoCycleElem k p hp γ c 2 ⟨0, hp 2⟩ = alg γ.b :=
    deformedChartTwoCycleElem_sub_eq k p hp γ c 1 ⟨0, hp 1⟩ 2 ⟨0, hp 2⟩ γ.b
      (Ideal.subset_span (.inr (.inr (.inl rfl))))
  have hc1 := (deformedChartTwoCycleElem_cut1 k p hp γ c).symm.trans
    (deformedChartTwoCycleElem_eq_zero_sub_prefix k p hp γ c (deformedChartArm1 c)
      (deformedChartCut1 c))
  have hc2 := (deformedChartTwoCycleElem_cut2 k p hp γ c).symm.trans
    (deformedChartTwoCycleElem_eq_zero_sub_prefix k p hp γ c (deformedChartArm2 c)
      (deformedChartCut2 c))
  have hrel : ∀ {R : Type u} [CommRing R] (u₁ u₂ p₁ p₂ δ : R),
      u₁ - u₂ = δ → (u₁ - p₁) - (u₂ - p₂) + (p₁ - p₂ - δ) = 0 :=
    fun u₁ u₂ p₁ p₂ δ h ↦ by subst h; ring
  have hsub_diff : ∀ {R : Type u} [CommRing R] (x y z a b : R),
      y - x = a → y - z = b → x - z = b - a :=
    fun x y z a b h1 h2 ↦ by subst h1; subst h2; ring
  change deformedChartNormGen k p hp γ c 0 * deformedChartNormGen k p hp γ c 1 -
      deformedChartNormGen k p hp γ c 2 * deformedChartNormGen k p hp γ c 3 +
      alg (deformedChartAlpha0 γ c) = 0
  rw [hc1, hc2, deformedChartAlpha0_def, alg.map_sub, alg.map_sub]
  cases c with
  | chart1 i j => exact hrel _ _ _ _ _ hb
  | chart2 i j =>
    rw [alg.map_sub]
    exact hrel _ _ _ _ _ (hsub_diff _ _ _ _ _ ha hb)
  | chart3 i j => exact hrel _ _ _ _ _ ha

private theorem deformedChartNormArrow_downProd_arm1 (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) :
    ∏ r : Fin (p (deformedChartArm1 c)),
        reconToDeformedChartHom k p hp γ c
          (reconNormArrow k p hp c (.inl ⟨deformedChartArm1 c, r⟩)) =
      deformedChartNormGen k p hp γ c 0 *
        ∏ t : Fin (deformedChartDegN p c),
          (deformedChartNormGen k p hp γ c 0 * deformedChartNormGen k p hp γ c 1 -
            algebraMap k (deformedChartAway k p hp γ c) (deformedChartAlpha γ c t)) := by
  let alg : k →+* deformedChartAway k p hp γ c := algebraMap k (deformedChartAway k p hp γ c)
  have hsplit := prod_fin_split_cut (deformedChartCut1 c)
    (fun r ↦ reconToDeformedChartHom k p hp γ c
      (reconNormArrow k p hp c (.inl ⟨deformedChartArm1 c, r⟩))) fun r hr ↦ by
      rw [reconNormArrow_of_mem_chartTreeArrows k p hp c
          (by rw [mem_chartTreeArrows_inl, deformedChartCut1_val]; exact hr),
        reconToDeformedChartHom_one]
  refine hsplit.trans (congrArg (deformedChartNormGen k p hp γ c 0 * ·)
    (Finset.prod_congr rfl fun t _ ↦ ?_))
  have ht : t.1 < p (deformedChartArm1 c) - 1 - (deformedChartCut1 c).1 := t.isLt
  let r : Fin (p (deformedChartArm1 c)) := ⟨(deformedChartCut1 c).1 + t.1 + 1, by omega⟩
  have hup :
      reconToDeformedChartHom k p hp γ c
          (reconNormArrow k p hp c (.inr ⟨deformedChartArm1 c, r⟩)) = 1 := by
    rw [reconNormArrow_of_mem_chartTreeArrows k p hp c
        (by rw [mem_chartTreeArrows_inr, deformedChartCut1_val]; dsimp only [r]; omega),
      reconToDeformedChartHom_one]
  have hmul :
      reconToDeformedChartHom k p hp γ c
          (reconNormArrow k p hp c (.inl ⟨deformedChartArm1 c, r⟩)) =
        deformedChartTwoCycleElem k p hp γ c (deformedChartArm1 c) r := by
    have h1 := deformedChartNormArrow_twoCycle k p hp γ c (deformedChartArm1 c) r
    exact ((mul_one _).symm.trans ((congrArg (_ * ·) hup.symm).trans h1))
  have hc1 := (deformedChartTwoCycleElem_cut1 k p hp γ c).symm.trans
    (deformedChartTwoCycleElem_eq_zero_sub_prefix k p hp γ c (deformedChartArm1 c)
      (deformedChartCut1 c))
  have hpref :
      alg (deformedArmPrefixSum k γ (deformedChartArm1 c) r.1) =
        alg (deformedArmPrefixSum k γ (deformedChartArm1 c) (deformedChartCut1 c).1) +
          alg (deformedChartAlpha γ c t) := by
    have hsum : deformedArmPrefixSum k γ (deformedChartArm1 c) r.1 =
        deformedArmPrefixSum k γ (deformedChartArm1 c) (deformedChartCut1 c).1 +
          deformedChartAlpha γ c t :=
      deformedArmPrefixSum_add_cut1_succ k γ c t
    exact (congrArg alg hsum).trans (alg.map_add _ _)
  have hr_eq := deformedChartTwoCycleElem_eq_zero_sub_prefix k p hp γ c (deformedChartArm1 c) r
  have hstep : ∀ {R : Type u} [CommRing R] (u p₁ p₂ a x : R),
      x = u - p₁ → p₂ = p₁ + a → u - p₂ = x - a := by
    intro R _ u p₁ p₂ a x hx hp2; rw [hx, hp2, sub_add_eq_sub_sub]
  exact hmul.trans (hr_eq.trans (hstep _ _ _ _ _ hc1 hpref))

private theorem deformedChartNormArrow_downProd_arm2 (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) :
    ∏ r : Fin (p (deformedChartArm2 c)),
        reconToDeformedChartHom k p hp γ c
          (reconNormArrow k p hp c (.inl ⟨deformedChartArm2 c, r⟩)) =
      deformedChartNormGen k p hp γ c 2 *
        ∏ t : Fin (deformedChartDegM p c),
          (deformedChartNormGen k p hp γ c 2 * deformedChartNormGen k p hp γ c 3 -
            algebraMap k (deformedChartAway k p hp γ c) (deformedChartBeta γ c t)) := by
  let alg : k →+* deformedChartAway k p hp γ c := algebraMap k (deformedChartAway k p hp γ c)
  have hsplit := prod_fin_split_cut (deformedChartCut2 c)
    (fun r ↦ reconToDeformedChartHom k p hp γ c
      (reconNormArrow k p hp c (.inl ⟨deformedChartArm2 c, r⟩))) fun r hr ↦ by
      rw [reconNormArrow_of_mem_chartTreeArrows k p hp c
          (by rw [mem_chartTreeArrows_inl, deformedChartCut2_val]; exact hr),
        reconToDeformedChartHom_one]
  refine hsplit.trans (congrArg (deformedChartNormGen k p hp γ c 2 * ·)
    (Finset.prod_congr rfl fun t _ ↦ ?_))
  have ht : t.1 < p (deformedChartArm2 c) - 1 - (deformedChartCut2 c).1 := t.isLt
  let r : Fin (p (deformedChartArm2 c)) := ⟨(deformedChartCut2 c).1 + t.1 + 1, by omega⟩
  have hup :
      reconToDeformedChartHom k p hp γ c
          (reconNormArrow k p hp c (.inr ⟨deformedChartArm2 c, r⟩)) = 1 := by
    rw [reconNormArrow_of_mem_chartTreeArrows k p hp c
        (by rw [mem_chartTreeArrows_inr, deformedChartCut2_val]; dsimp only [r]; omega),
      reconToDeformedChartHom_one]
  have hmul :
      reconToDeformedChartHom k p hp γ c
          (reconNormArrow k p hp c (.inl ⟨deformedChartArm2 c, r⟩)) =
        deformedChartTwoCycleElem k p hp γ c (deformedChartArm2 c) r := by
    have h1 := deformedChartNormArrow_twoCycle k p hp γ c (deformedChartArm2 c) r
    exact ((mul_one _).symm.trans ((congrArg (_ * ·) hup.symm).trans h1))
  have hc2 := (deformedChartTwoCycleElem_cut2 k p hp γ c).symm.trans
    (deformedChartTwoCycleElem_eq_zero_sub_prefix k p hp γ c (deformedChartArm2 c)
      (deformedChartCut2 c))
  have hpref :
      alg (deformedArmPrefixSum k γ (deformedChartArm2 c) r.1) =
        alg (deformedArmPrefixSum k γ (deformedChartArm2 c) (deformedChartCut2 c).1) +
          alg (deformedChartBeta γ c t) := by
    have hsum : deformedArmPrefixSum k γ (deformedChartArm2 c) r.1 =
        deformedArmPrefixSum k γ (deformedChartArm2 c) (deformedChartCut2 c).1 +
          deformedChartBeta γ c t :=
      deformedArmPrefixSum_add_cut2_succ k γ c t
    exact (congrArg alg hsum).trans (alg.map_add _ _)
  have hr_eq := deformedChartTwoCycleElem_eq_zero_sub_prefix k p hp γ c (deformedChartArm2 c) r
  have hstep : ∀ {R : Type u} [CommRing R] (u p₁ p₂ a x : R),
      x = u - p₁ → p₂ = p₁ + a → u - p₂ = x - a := by
    intro R _ u p₁ p₂ a x hx hp2; rw [hx, hp2, sub_add_eq_sub_sub]
  exact hmul.trans (hr_eq.trans (hstep _ _ _ _ _ hc2 hpref))

private theorem deformedChartNormGen_rel2_aux {k R : Type u} [CommRing k] [CommRing R]
    {p : Fin 3 → ℕ} (c : ChartIndex p) (alg : k →+* R) (q₀ q₁ q₂ a₁ a₂ : R)
    (hq : q₀ - q₁ + q₂ = 0)
    (hm : match c with | .chart1 _ _ => q₀ = 1 | .chart2 _ _ => q₁ = 1 | .chart3 _ _ => q₂ = 1)
    (ha1 : match c with | .chart1 _ _ => q₁ = a₁ | .chart2 _ _ => q₀ = a₁ | .chart3 _ _ => q₁ = a₁)
    (ha2 : match c with
      | .chart1 _ _ => q₂ = a₂ | .chart2 _ _ => q₂ = a₂ | .chart3 _ _ => q₀ = a₂) :
    alg (deformedChartC0 k c) + alg (deformedChartC1 k c) * a₁ + alg (deformedChartC2 k c) * a₂ =
      0 := by
  cases c with
  | chart1 i j =>
    subst hm; subst ha1; subst ha2
    simp only [deformedChartC0_chart1, deformedChartC1_chart1, deformedChartC2_eq_one,
      alg.map_one, alg.map_neg]
    linear_combination hq
  | chart2 i j =>
    subst hm; subst ha1; subst ha2
    simp only [deformedChartC0_chart2, deformedChartC1_chart2, deformedChartC2_eq_one,
      alg.map_one, alg.map_neg]
    linear_combination hq
  | chart3 i j =>
    subst hm; subst ha1; subst ha2
    simp only [deformedChartC0_chart3, deformedChartC1_chart3, deformedChartC2_eq_one,
      alg.map_one, alg.map_neg]
    linear_combination hq

private theorem deformedChartNormGen_rel2 (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) :
    algebraMap k (deformedChartAway k p hp γ c) (deformedChartC0 k c) +
      algebraMap k (deformedChartAway k p hp γ c) (deformedChartC1 k c) *
        (deformedChartNormGen k p hp γ c 0 *
          ∏ t : Fin (deformedChartDegN p c),
            (deformedChartNormGen k p hp γ c 0 * deformedChartNormGen k p hp γ c 1 -
              algebraMap k _ (deformedChartAlpha γ c t))) +
      algebraMap k (deformedChartAway k p hp γ c) (deformedChartC2 k c) *
        (deformedChartNormGen k p hp γ c 2 *
          ∏ t : Fin (deformedChartDegM p c),
            (deformedChartNormGen k p hp γ c 2 * deformedChartNormGen k p hp γ c 3 -
              algebraMap k _ (deformedChartBeta γ c t))) = 0 := by
  let f := reconToDeformedChartHom k p hp γ c
  let P : Fin 3 → reconChartAway k p hp c :=
    fun s ↦ ∏ j : Fin (p s), reconNormArrow k p hp c (.inl ⟨s, j⟩)
  let Q : Fin 3 → deformedChartAway k p hp γ c :=
    fun s ↦ ∏ j : Fin (p s), f (reconNormArrow k p hp c (.inl ⟨s, j⟩))
  have hPQ : ∀ s : Fin 3, f (P s) = Q s := fun s ↦
    reconToDeformedChartHom_prod k p hp γ c Finset.univ _
  have hcan0 : f (P 0 - P 1 + P 2) = 0 :=
    (congrArg f (reconNormArrow_canonicalRel k p hp c)).trans
      (reconToDeformedChartHom_zero k p hp γ c)
  have hcan : Q 0 - Q 1 + Q 2 = 0 := by
    have h1 := reconToDeformedChartHom_add k p hp γ c (P 0 - P 1) (P 2)
    have h2 := reconToDeformedChartHom_sub k p hp γ c (P 0) (P 1)
    have h3 : f (P 0 - P 1 + P 2) = Q 0 - Q 1 + Q 2 := by
      calc f (P 0 - P 1 + P 2)
          = f (P 0 - P 1) + f (P 2) := h1
        _ = (f (P 0) - f (P 1)) + f (P 2) := congrArg (· + f (P 2)) h2
        _ = Q 0 - Q 1 + Q 2 := by rw [hPQ 0, hPQ 1, hPQ 2]
    exact h3.symm.trans hcan0
  have hm : Q c.mainArm = 1 :=
    (hPQ c.mainArm).symm.trans
      ((congrArg f (reconNormArrow_downProd_mainArm k p hp c)).trans
        (reconToDeformedChartHom_one k p hp γ c))
  have ha1 := deformedChartNormArrow_downProd_arm1 k p hp γ c
  have ha2 := deformedChartNormArrow_downProd_arm2 k p hp γ c
  refine deformedChartNormGen_rel2_aux c (algebraMap k (deformedChartAway k p hp γ c))
    (Q 0) (Q 1) (Q 2) _ _ hcan ?_ ?_ ?_
  · cases c <;> exact hm
  · cases c <;> exact ha1
  · cases c <;> exact ha2

private noncomputable def deformedChartBwdPolyHom (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) :
    MvPolynomial (Fin 4) k →ₐ[k] deformedChartAway k p hp γ c :=
  MvPolynomial.aeval (deformedChartNormGen k p hp γ c)

private theorem deformedChartBwdPolyHom_X (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) (i : Fin 4) :
    (deformedChartBwdPolyHom k p hp γ c).toRingHom (MvPolynomial.X i) =
      deformedChartNormGen k p hp γ c i :=
  MvPolynomial.aeval_X (deformedChartNormGen k p hp γ c) i

private theorem deformedChartBwdPolyHom_C (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) (r : k) :
    (deformedChartBwdPolyHom k p hp γ c).toRingHom (MvPolynomial.C r) =
      algebraMap k (deformedChartAway k p hp γ c) r :=
  MvPolynomial.aeval_C (deformedChartNormGen k p hp γ c) r

private theorem deformedChartBwdPolyHom_rel1 (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) :
    (deformedChartBwdPolyHom k p hp γ c).toRingHom
        (deformedRel1 k (deformedChartAlpha0 γ c)) = 0 := by
  let bwd := (deformedChartBwdPolyHom k p hp γ c).toRingHom
  change bwd (deformedRel1 k (deformedChartAlpha0 γ c)) = 0
  rw [deformedRel1_def, bwd.map_add, bwd.map_sub, bwd.map_mul, bwd.map_mul,
    deformedChartBwdPolyHom_X, deformedChartBwdPolyHom_X, deformedChartBwdPolyHom_X,
    deformedChartBwdPolyHom_X, deformedChartBwdPolyHom_C]
  exact deformedChartNormGen_rel1 k p hp γ c

private theorem deformedChartBwdPolyHom_rel2 (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) :
    (deformedChartBwdPolyHom k p hp γ c).toRingHom
        (deformedChartRel2 k (deformedChartC0 k c) (deformedChartC1 k c) (deformedChartC2 k c)
          (deformedChartDegN p c) (deformedChartDegM p c)
          (deformedChartAlpha γ c) (deformedChartBeta γ c)) = 0 := by
  let bwd := (deformedChartBwdPolyHom k p hp γ c).toRingHom
  have hprod1 :
      bwd (∏ i : Fin (deformedChartDegN p c),
            (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C (deformedChartAlpha γ c i))) =
        ∏ i : Fin (deformedChartDegN p c),
          (deformedChartNormGen k p hp γ c 0 * deformedChartNormGen k p hp γ c 1 -
            algebraMap k (deformedChartAway k p hp γ c) (deformedChartAlpha γ c i)) :=
    (map_prod bwd _ _).trans (Finset.prod_congr rfl fun i _ ↦ by
      rw [bwd.map_sub, bwd.map_mul, deformedChartBwdPolyHom_X, deformedChartBwdPolyHom_X,
        deformedChartBwdPolyHom_C])
  have hprod2 :
      bwd (∏ j : Fin (deformedChartDegM p c),
            (MvPolynomial.X 2 * MvPolynomial.X 3 - MvPolynomial.C (deformedChartBeta γ c j))) =
        ∏ j : Fin (deformedChartDegM p c),
          (deformedChartNormGen k p hp γ c 2 * deformedChartNormGen k p hp γ c 3 -
            algebraMap k (deformedChartAway k p hp γ c) (deformedChartBeta γ c j)) :=
    (map_prod bwd _ _).trans (Finset.prod_congr rfl fun j _ ↦ by
      rw [bwd.map_sub, bwd.map_mul, deformedChartBwdPolyHom_X, deformedChartBwdPolyHom_X,
        deformedChartBwdPolyHom_C])
  change bwd (deformedChartRel2 k _ _ _ _ _ _ _) = 0
  rw [deformedChartRel2_def, bwd.map_add, bwd.map_add, bwd.map_mul, bwd.map_mul,
    bwd.map_mul, bwd.map_mul, hprod1, hprod2,
    deformedChartBwdPolyHom_C, deformedChartBwdPolyHom_C, deformedChartBwdPolyHom_C,
    deformedChartBwdPolyHom_X, deformedChartBwdPolyHom_X]
  exact deformedChartNormGen_rel2 k p hp γ c

private noncomputable def deformedChartBwdHom (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) :
    deformedChartModelRing k p γ c →ₐ[k] deformedChartAway k p hp γ c :=
  Ideal.Quotient.liftₐ (deformedChartIdeal k p γ c) (deformedChartBwdPolyHom k p hp γ c)
    fun f hf ↦ by
      change f ∈ RingHom.ker (deformedChartBwdPolyHom k p hp γ c).toRingHom
      refine (Ideal.span_le.mpr ?_) hf
      rintro g (rfl | rfl)
      · exact deformedChartBwdPolyHom_rel1 k p hp γ c
      · exact deformedChartBwdPolyHom_rel2 k p hp γ c

private theorem deformedChartBwdHom_X (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) (i : Fin 4) :
    deformedChartBwdHom k p hp γ c (deformedChartX k γ c i) =
      deformedChartNormGen k p hp γ c i :=
  MvPolynomial.aeval_X (deformedChartNormGen k p hp γ c) i

private theorem deformedChartBwdHom_add (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p)
    (x y : deformedChartModelRing k p γ c) :
    deformedChartBwdHom k p hp γ c (x + y) =
      deformedChartBwdHom k p hp γ c x + deformedChartBwdHom k p hp γ c y :=
  (deformedChartBwdHom k p hp γ c).toRingHom.map_add x y

private theorem deformedChartBwdHom_mul (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p)
    (x y : deformedChartModelRing k p γ c) :
    deformedChartBwdHom k p hp γ c (x * y) =
      deformedChartBwdHom k p hp γ c x * deformedChartBwdHom k p hp γ c y :=
  (deformedChartBwdHom k p hp γ c).toRingHom.map_mul x y

private theorem deformedChartBwdHom_algebraMap (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) (r : k) :
    deformedChartBwdHom k p hp γ c (algebraMap k (deformedChartModelRing k p γ c) r) =
      algebraMap k (deformedChartAway k p hp γ c) r :=
  (deformedChartBwdHom k p hp γ c).commutes r

private theorem deformedChart_rightInv (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) (c : ChartIndex p) :
    (deformedChartFwdHom k p hp hγ c).comp (deformedChartBwdHom k p hp γ c) =
      AlgHom.id k (deformedChartModelRing k p γ c) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  dsimp only [AlgHom.comp_apply, AlgHom.id_apply]
  change deformedChartFwdHom k p hp hγ c
      (deformedChartBwdHom k p hp γ c (deformedChartX k γ c i)) = _
  rw [deformedChartBwdHom_X, deformedChartNormGen, deformedChartFwdHom_comp_reconNormArrow,
    deformedChartArrowVal_genArrow]
  rfl

private theorem deformedChartBwd_twoCycleZero (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) (s : Fin 3) :
    deformedChartBwdHom k p hp γ c (deformedChartTwoCycleZeroVal k γ c s) =
      deformedChartTwoCycleElem k p hp γ c s ⟨0, hp s⟩ := by
  let bwd := (deformedChartBwdHom k p hp γ c).toRingHom
  let alg := algebraMap k (deformedChartAway k p hp γ c)
  have hbx : ∀ i : Fin 4,
      bwd (deformedChartX k γ c i) = deformedChartNormGen k p hp γ c i :=
    deformedChartBwdHom_X k p hp γ c
  have hbalg : ∀ r : k, bwd (algebraMap k (deformedChartModelRing k p γ c) r) = alg r :=
    (deformedChartBwdHom k p hp γ c).commutes'
  have hc1 := (deformedChartTwoCycleElem_cut1 k p hp γ c).symm.trans
    (deformedChartTwoCycleElem_eq_zero_sub_prefix k p hp γ c (deformedChartArm1 c)
      (deformedChartCut1 c))
  have hc2 := (deformedChartTwoCycleElem_cut2 k p hp γ c).symm.trans
    (deformedChartTwoCycleElem_eq_zero_sub_prefix k p hp γ c (deformedChartArm2 c)
      (deformedChartCut2 c))
  have ha : deformedChartTwoCycleElem k p hp γ c 1 ⟨0, hp 1⟩ -
      deformedChartTwoCycleElem k p hp γ c 0 ⟨0, hp 0⟩ = alg γ.a :=
    deformedChartTwoCycleElem_sub_eq k p hp γ c 1 ⟨0, hp 1⟩ 0 ⟨0, hp 0⟩ γ.a
      (Ideal.subset_span (.inr (.inl rfl)))
  have hb : deformedChartTwoCycleElem k p hp γ c 1 ⟨0, hp 1⟩ -
      deformedChartTwoCycleElem k p hp γ c 2 ⟨0, hp 2⟩ = alg γ.b :=
    deformedChartTwoCycleElem_sub_eq k p hp γ c 1 ⟨0, hp 1⟩ 2 ⟨0, hp 2⟩ γ.b
      (Ideal.subset_span (.inr (.inr (.inl rfl))))
  have hadd_sub : ∀ {R : Type u} [CommRing R] (u p₀ x : R), x = u - p₀ → x + p₀ = u :=
    fun u p₀ x hx ↦ by rw [hx, sub_add_cancel]
  have hshift_neg : ∀ {R : Type u} [CommRing R] (u v p₀ d x : R),
      x = u - p₀ → u - v = d → x + (p₀ + -d) = v :=
    fun u v p₀ d x hx hd ↦ by rw [hx, ← hd]; ring
  have hshift_pos : ∀ {R : Type u} [CommRing R] (u v p₀ d x : R),
      x = u - p₀ → v - u = d → x + (p₀ + d) = v :=
    fun u v p₀ d x hx hd ↦ by rw [hx, ← hd]; ring
  change bwd (deformedChartTwoCycleZeroVal k γ c s) = _
  rcases deformedChartArm_trichotomy c s with rfl | rfl | rfl
  · refine (congrArg bwd (deformedChartTwoCycleZeroVal_mainArm k γ c)).trans ?_
    cases c with
    | chart1 i j =>
      dsimp only
      rw [bwd.map_add, bwd.map_mul, hbx 0, hbx 1, hbalg, alg.map_add, alg.map_neg]
      exact hshift_neg _ _ _ _ _ hc1 ha
    | chart2 i j =>
      dsimp only
      rw [bwd.map_add, bwd.map_mul, hbx 0, hbx 1, hbalg, alg.map_add]
      exact hshift_pos _ _ _ _ _ hc1 ha
    | chart3 i j =>
      dsimp only
      rw [bwd.map_add, bwd.map_mul, hbx 0, hbx 1, hbalg, alg.map_add, alg.map_neg]
      exact hshift_neg _ _ _ _ _ hc1 hb
  · refine (congrArg bwd (deformedChartTwoCycleZeroVal_arm1 k γ c)).trans ?_
    rw [bwd.map_add, bwd.map_mul, hbx 0, hbx 1, hbalg]
    exact hadd_sub _ _ _ hc1
  · refine (congrArg bwd (deformedChartTwoCycleZeroVal_arm2 k γ c)).trans ?_
    rw [bwd.map_add, bwd.map_mul, hbx 2, hbx 3, hbalg]
    exact hadd_sub _ _ _ hc2

private theorem deformedChartBwd_twoCycle (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) (s : Fin 3) (r : Fin (p s)) :
    deformedChartBwdHom k p hp γ c (deformedChartTwoCycleVal k γ c s r.1) =
      deformedChartTwoCycleElem k p hp γ c s r := by
  let bwd := (deformedChartBwdHom k p hp γ c).toRingHom
  change bwd (deformedChartTwoCycleZeroVal k γ c s -
    algebraMap k (deformedChartModelRing k p γ c) (deformedArmPrefixSum k γ s r.1)) = _
  have hz : bwd (deformedChartTwoCycleZeroVal k γ c s) =
      deformedChartTwoCycleElem k p hp γ c s ⟨0, hp s⟩ :=
    deformedChartBwd_twoCycleZero k p hp γ c s
  have ha : bwd (algebraMap k (deformedChartModelRing k p γ c) (deformedArmPrefixSum k γ s r.1)) =
      algebraMap k (deformedChartAway k p hp γ c) (deformedArmPrefixSum k γ s r.1) :=
    (deformedChartBwdHom k p hp γ c).commutes' _
  exact (bwd.map_sub _ _).trans ((congrArg₂ (· - ·) hz ha).trans
    (deformedChartTwoCycleElem_eq_zero_sub_prefix k p hp γ c s r).symm)

private theorem deformedChartBwd_arrowVal_inl (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) (s : Fin 3) (r : Fin (p s)) :
    deformedChartBwdHom k p hp γ c (deformedChartArrowVal k γ c (.inl ⟨s, r⟩)) =
      reconToDeformedChartHom k p hp γ c (reconNormArrow k p hp c (.inl ⟨s, r⟩)) := by
  let bwd := (deformedChartBwdHom k p hp γ c).toRingHom
  rcases lt_trichotomy r.1 (c.cutIdx s) with hlt | heq | hgt
  · have htr : (.inl ⟨s, r⟩ : DoubledArrow p) ∈ chartTreeArrows p c := by
      rw [mem_chartTreeArrows_inl]; exact hlt
    have hrhs :
        reconToDeformedChartHom k p hp γ c (reconNormArrow k p hp c (.inl ⟨s, r⟩)) = 1 :=
      (congrArg (reconToDeformedChartHom k p hp γ c)
        (reconNormArrow_of_mem_chartTreeArrows k p hp c htr)).trans
        (reconToDeformedChartHom_one k p hp γ c)
    exact ((congrArg bwd (deformedChartArrowVal_tree k γ c htr)).trans bwd.map_one).trans
      hrhs.symm
  · have hsne : s ≠ c.mainArm := by
      rintro rfl; rw [ChartIndex.cutIdx_mainArm] at heq; exact absurd heq (Nat.ne_of_lt r.isLt)
    rcases deformedChartArm_trichotomy c s with rfl | rfl | rfl
    · exact (hsne rfl).elim
    · have hr : r = deformedChartCut1 c := Fin.ext (heq.trans (deformedChartCut1_val c))
      subst hr
      exact (congrArg bwd (deformedChartArrowVal_genArrow k γ c 0)).trans
        (deformedChartBwdHom_X k p hp γ c 0)
    · have hr : r = deformedChartCut2 c := Fin.ext (heq.trans (deformedChartCut2_val c))
      subst hr
      exact (congrArg bwd (deformedChartArrowVal_genArrow k γ c 2)).trans
        (deformedChartBwdHom_X k p hp γ c 2)
  · have htr : (.inr ⟨s, r⟩ : DoubledArrow p) ∈ chartTreeArrows p c := by
      rw [mem_chartTreeArrows_inr]; exact hgt
    have hup :
        reconToDeformedChartHom k p hp γ c (reconNormArrow k p hp c (.inr ⟨s, r⟩)) = 1 :=
      (congrArg (reconToDeformedChartHom k p hp γ c)
        (reconNormArrow_of_mem_chartTreeArrows k p hp c htr)).trans
        (reconToDeformedChartHom_one k p hp γ c)
    have htc :
        reconToDeformedChartHom k p hp γ c (reconNormArrow k p hp c (.inl ⟨s, r⟩)) =
          deformedChartTwoCycleElem k p hp γ c s r :=
      (mul_one _).symm.trans ((congrArg (_ * ·) hup.symm).trans
        (deformedChartNormArrow_twoCycle k p hp γ c s r))
    exact (congrArg bwd (deformedChartArrowVal_inl_of_gt k γ c s r hgt)).trans
      ((deformedChartBwd_twoCycle k p hp γ c s r).trans htc.symm)

private theorem deformedChartBwd_arrowVal_inr (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (γ : DeformParams k p) (c : ChartIndex p) (s : Fin 3) (r : Fin (p s)) :
    deformedChartBwdHom k p hp γ c (deformedChartArrowVal k γ c (.inr ⟨s, r⟩)) =
      reconToDeformedChartHom k p hp γ c (reconNormArrow k p hp c (.inr ⟨s, r⟩)) := by
  let bwd := (deformedChartBwdHom k p hp γ c).toRingHom
  rcases lt_trichotomy r.1 (c.cutIdx s) with hlt | heq | hgt
  · have htr : (.inl ⟨s, r⟩ : DoubledArrow p) ∈ chartTreeArrows p c := by
      rw [mem_chartTreeArrows_inl]; exact hlt
    have hdn :
        reconToDeformedChartHom k p hp γ c (reconNormArrow k p hp c (.inl ⟨s, r⟩)) = 1 :=
      (congrArg (reconToDeformedChartHom k p hp γ c)
        (reconNormArrow_of_mem_chartTreeArrows k p hp c htr)).trans
        (reconToDeformedChartHom_one k p hp γ c)
    have htc :
        reconToDeformedChartHom k p hp γ c (reconNormArrow k p hp c (.inr ⟨s, r⟩)) =
          deformedChartTwoCycleElem k p hp γ c s r :=
      (one_mul _).symm.trans ((congrArg (· * _) hdn.symm).trans
        (deformedChartNormArrow_twoCycle k p hp γ c s r))
    exact (congrArg bwd (deformedChartArrowVal_inr_of_lt k γ c s r hlt)).trans
      ((deformedChartBwd_twoCycle k p hp γ c s r).trans htc.symm)
  · have hsne : s ≠ c.mainArm := by
      rintro rfl; rw [ChartIndex.cutIdx_mainArm] at heq; exact absurd heq (Nat.ne_of_lt r.isLt)
    rcases deformedChartArm_trichotomy c s with rfl | rfl | rfl
    · exact (hsne rfl).elim
    · have hr : r = deformedChartCut1 c := Fin.ext (heq.trans (deformedChartCut1_val c))
      subst hr
      exact (congrArg bwd (deformedChartArrowVal_genArrow k γ c 1)).trans
        (deformedChartBwdHom_X k p hp γ c 1)
    · have hr : r = deformedChartCut2 c := Fin.ext (heq.trans (deformedChartCut2_val c))
      subst hr
      exact (congrArg bwd (deformedChartArrowVal_genArrow k γ c 3)).trans
        (deformedChartBwdHom_X k p hp γ c 3)
  · have htr : (.inr ⟨s, r⟩ : DoubledArrow p) ∈ chartTreeArrows p c := by
      rw [mem_chartTreeArrows_inr]; exact hgt
    have hrhs :
        reconToDeformedChartHom k p hp γ c (reconNormArrow k p hp c (.inr ⟨s, r⟩)) = 1 :=
      (congrArg (reconToDeformedChartHom k p hp γ c)
        (reconNormArrow_of_mem_chartTreeArrows k p hp c htr)).trans
        (reconToDeformedChartHom_one k p hp γ c)
    exact ((congrArg bwd (deformedChartArrowVal_tree k γ c htr)).trans bwd.map_one).trans
      hrhs.symm

private theorem deformedChartBwd_fwd_reconNormArrow (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) (c : ChartIndex p)
    (e : DoubledArrow p) :
    deformedChartBwdHom k p hp γ c
        (deformedChartFwdHom k p hp hγ c
          (reconToDeformedChartHom k p hp γ c (reconNormArrow k p hp c e))) =
      reconToDeformedChartHom k p hp γ c (reconNormArrow k p hp c e) := by
  refine (congrArg (deformedChartBwdHom k p hp γ c).toRingHom
    (deformedChartFwdHom_comp_reconNormArrow k p hp hγ c e)).trans ?_
  rcases e with ⟨s, r⟩ | ⟨s, r⟩
  · exact deformedChartBwd_arrowVal_inl k p hp γ c s r
  · exact deformedChartBwd_arrowVal_inr k p hp γ c s r

private theorem deformedChart_bwd_fwd_zero (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) (c : ChartIndex p) :
    deformedChartBwdHom k p hp γ c (deformedChartFwdHom k p hp hγ c 0) = 0 :=
  (congrArg (deformedChartBwdHom k p hp γ c)
    (deformedChartFwdHom k p hp hγ c).toRingHom.map_zero).trans
    (deformedChartBwdHom k p hp γ c).toRingHom.map_zero

private theorem deformedChart_bwd_fwd_one (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) (c : ChartIndex p) :
    deformedChartBwdHom k p hp γ c (deformedChartFwdHom k p hp hγ c 1) = 1 :=
  (congrArg (deformedChartBwdHom k p hp γ c)
    (deformedChartFwdHom k p hp hγ c).toRingHom.map_one).trans
    (deformedChartBwdHom k p hp γ c).toRingHom.map_one

private theorem deformedChart_bwd_fwd_recon_add (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) (c : ChartIndex p)
    {x₁ x₂ : reconChartAway k p hp c}
    (h₁ : deformedChartBwdHom k p hp γ c
        (deformedChartFwdHom k p hp hγ c (reconToDeformedChartHom k p hp γ c x₁)) =
      reconToDeformedChartHom k p hp γ c x₁)
    (h₂ : deformedChartBwdHom k p hp γ c
        (deformedChartFwdHom k p hp hγ c (reconToDeformedChartHom k p hp γ c x₂)) =
      reconToDeformedChartHom k p hp γ c x₂) :
    deformedChartBwdHom k p hp γ c
        (deformedChartFwdHom k p hp hγ c (reconToDeformedChartHom k p hp γ c (x₁ + x₂))) =
      reconToDeformedChartHom k p hp γ c (x₁ + x₂) := by
  have ht := reconToDeformedChartHom_add k p hp γ c x₁ x₂
  refine (congrArg (fun u ↦
      deformedChartBwdHom k p hp γ c (deformedChartFwdHom k p hp hγ c u)) ht).trans ?_
  refine (congrArg (deformedChartBwdHom k p hp γ c)
    (deformedChartFwdHom_add k p hp hγ c _ _)).trans ?_
  exact (deformedChartBwdHom_add k p hp γ c _ _).trans ((congrArg₂ (· + ·) h₁ h₂).trans ht.symm)

private theorem deformedChart_bwd_fwd_recon_mul (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) (c : ChartIndex p)
    {x₁ x₂ : reconChartAway k p hp c}
    (h₁ : deformedChartBwdHom k p hp γ c
        (deformedChartFwdHom k p hp hγ c (reconToDeformedChartHom k p hp γ c x₁)) =
      reconToDeformedChartHom k p hp γ c x₁)
    (h₂ : deformedChartBwdHom k p hp γ c
        (deformedChartFwdHom k p hp hγ c (reconToDeformedChartHom k p hp γ c x₂)) =
      reconToDeformedChartHom k p hp γ c x₂) :
    deformedChartBwdHom k p hp γ c
        (deformedChartFwdHom k p hp hγ c (reconToDeformedChartHom k p hp γ c (x₁ * x₂))) =
      reconToDeformedChartHom k p hp γ c (x₁ * x₂) := by
  have ht := reconToDeformedChartHom_mul k p hp γ c x₁ x₂
  refine (congrArg (fun u ↦
      deformedChartBwdHom k p hp γ c (deformedChartFwdHom k p hp hγ c u)) ht).trans ?_
  refine (congrArg (deformedChartBwdHom k p hp γ c)
    (deformedChartFwdHom_mul k p hp hγ c _ _)).trans ?_
  exact (deformedChartBwdHom_mul k p hp γ c _ _).trans ((congrArg₂ (· * ·) h₁ h₂).trans ht.symm)

private theorem deformedChart_bwd_fwd_recon_pow (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) (c : ChartIndex p)
    (x : reconChartAway k p hp c)
    (hx : deformedChartBwdHom k p hp γ c
        (deformedChartFwdHom k p hp hγ c (reconToDeformedChartHom k p hp γ c x)) =
      reconToDeformedChartHom k p hp γ c x)
    (m : ℕ) :
    deformedChartBwdHom k p hp γ c
        (deformedChartFwdHom k p hp hγ c (reconToDeformedChartHom k p hp γ c (x ^ m))) =
      reconToDeformedChartHom k p hp γ c (x ^ m) := by
  have ht := (reconToDeformedChartHom k p hp γ c).toRingHom.map_pow x m
  have hf := (deformedChartFwdHom k p hp hγ c).toRingHom.map_pow
    (reconToDeformedChartHom k p hp γ c x) m
  have hb := (deformedChartBwdHom k p hp γ c).toRingHom.map_pow
    (deformedChartFwdHom k p hp hγ c (reconToDeformedChartHom k p hp γ c x)) m
  refine (congrArg (fun u ↦
      deformedChartBwdHom k p hp γ c (deformedChartFwdHom k p hp hγ c u)) ht).trans ?_
  refine (congrArg (deformedChartBwdHom k p hp γ c) hf).trans ?_
  exact hb.trans ((congrArg (· ^ m) hx).trans ht.symm)

private theorem deformedChart_bwd_fwd_recon_prod (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) (c : ChartIndex p)
    {ι : Type} (s : Finset ι) (g : ι → reconChartAway k p hp c)
    (hg : ∀ i ∈ s, deformedChartBwdHom k p hp γ c
        (deformedChartFwdHom k p hp hγ c (reconToDeformedChartHom k p hp γ c (g i))) =
      reconToDeformedChartHom k p hp γ c (g i)) :
    deformedChartBwdHom k p hp γ c
        (deformedChartFwdHom k p hp hγ c
          (reconToDeformedChartHom k p hp γ c (∏ i ∈ s, g i))) =
      reconToDeformedChartHom k p hp γ c (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h1 : (∏ i ∈ ∅, g i) = 1 := Finset.prod_empty
    refine (congrArg (fun u ↦ deformedChartBwdHom k p hp γ c
      (deformedChartFwdHom k p hp hγ c (reconToDeformedChartHom k p hp γ c u))) h1).trans ?_
    exact ((congrArg (fun u ↦ deformedChartBwdHom k p hp γ c
        (deformedChartFwdHom k p hp hγ c u)) (reconToDeformedChartHom_one k p hp γ c)).trans
      ((deformedChart_bwd_fwd_one k p hp hγ c).trans
        (reconToDeformedChartHom_one k p hp γ c).symm)).trans
      (congrArg (reconToDeformedChartHom k p hp γ c) h1.symm)
  | insert a s ha ih =>
    have hins : (∏ i ∈ insert a s, g i) = g a * ∏ i ∈ s, g i := Finset.prod_insert ha
    have ha_mem := hg a (Finset.mem_insert_self a s)
    have hs_mem := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    refine (congrArg (fun u ↦ deformedChartBwdHom k p hp γ c
      (deformedChartFwdHom k p hp hγ c (reconToDeformedChartHom k p hp γ c u))) hins).trans ?_
    exact (deformedChart_bwd_fwd_recon_mul k p hp hγ c ha_mem hs_mem).trans
      (congrArg (reconToDeformedChartHom k p hp γ c) hins.symm)

private noncomputable def reconAwayMkDeformed (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (n : ℕ) (P : repCoordRing k p)
    (hP : P.IsWeightedHomogeneous (arrowWeight p) (n • kingWeight p)) :
    reconChartAway k p hp c :=
  HomogeneousLocalization.Away.mk (reconSemiInvGrading k p hp)
    (chartSectionRecon_mem_one k p hp c) n (reconSemiInvMk k hp hP)
    (by rw [smul_eq_mul, mul_one]; exact reconSemiInvMk_mem k hp hP)

private theorem reconAway_smul_mk_monomial (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (n : ℕ) (d : DoubledArrow p →₀ ℕ) (r : k)
    (hmon1 : (MvPolynomial.monomial d (1 : k) : repCoordRing k p).IsWeightedHomogeneous
      (arrowWeight p) (n • kingWeight p))
    (hmonR : (MvPolynomial.monomial d r : repCoordRing k p).IsWeightedHomogeneous
      (arrowWeight p) (n • kingWeight p)) :
    algebraMap k (reconChartAway k p hp c) r *
        HomogeneousLocalization.Away.mk (reconSemiInvGrading k p hp)
          (chartSectionRecon_mem_one k p hp c) n
          (reconSemiInvMk k hp hmon1)
          (by rw [smul_eq_mul, mul_one]; exact reconSemiInvMk_mem k hp hmon1) =
      reconAwayMkDeformed k p hp c n (MvPolynomial.monomial d r : repCoordRing k p) hmonR := by
  apply HomogeneousLocalization.val_injective
  rw [reconAwayMkDeformed]
  refine (HomogeneousLocalization.val_mul _ _).trans ?_
  refine (congrArg₂ (· * ·) (HomogeneousLocalization.val_algebraMap _ _ r)
    (HomogeneousLocalization.Away.val_mk _ _ _ _ _)).trans ?_
  refine ((HomogeneousLocalization.Away.val_mk _ _ _ _ _).trans ?_).symm
  rw [IsScalarTower.algebraMap_apply k (reconSemiInvRing k p hp)
      (Localization (Submonoid.powers (chartSectionRecon k p hp c))),
    ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul]
  congr 1; apply Subtype.ext
  rw [Subalgebra.coe_mul, reconSemiInvMk_val, reconSemiInvMk_val,
    show (algebraMap k (reconSemiInvRing k p hp) r : mathscrR k p) =
      mathscrRMk k p (MvPolynomial.C r) from ((mathscrRMk k p).commutes r).symm,
    ← map_mul (mathscrRMk k p), MvPolynomial.C_mul_monomial, mul_one]

private theorem deformedChart_leftInv_mk (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) (c : ChartIndex p)
    (n : ℕ) (P : repCoordRing k p)
    (hP : P.IsWeightedHomogeneous (arrowWeight p) (n • kingWeight p)) :
    deformedChartBwdHom k p hp γ c
        (deformedChartFwdHom k p hp hγ c
          (reconToDeformedChartHom k p hp γ c (reconAwayMkDeformed k p hp c n P hP))) =
      reconToDeformedChartHom k p hp γ c (reconAwayMkDeformed k p hp c n P hP) := by
  induction hP using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero =>
    have hzero :
        reconAwayMkDeformed k p hp c n 0
          (MvPolynomial.isWeightedHomogeneous_zero k (arrowWeight p)
            (n • kingWeight p)) = 0 := by
      apply HomogeneousLocalization.val_injective
      rw [reconAwayMkDeformed, HomogeneousLocalization.Away.val_mk,
        HomogeneousLocalization.val_zero]
      have h0 :
          reconSemiInvMk k hp (MvPolynomial.isWeightedHomogeneous_zero k (arrowWeight p)
            (n • kingWeight p)) = 0 := by apply Subtype.ext; simp
      rw [h0, Localization.mk_zero]
    refine (congrArg (fun u ↦ deformedChartBwdHom k p hp γ c
      (deformedChartFwdHom k p hp hγ c (reconToDeformedChartHom k p hp γ c u))) hzero).trans ?_
    exact ((congrArg (fun u ↦ deformedChartBwdHom k p hp γ c
        (deformedChartFwdHom k p hp hγ c u)) (reconToDeformedChartHom_zero k p hp γ c)).trans
      ((deformedChart_bwd_fwd_zero k p hp hγ c).trans
        (reconToDeformedChartHom_zero k p hp γ c).symm)).trans
      (congrArg (reconToDeformedChartHom k p hp γ c) hzero.symm)
  | add f g hf hg ihf ihg =>
    have hadd :
        reconAwayMkDeformed k p hp c n (f + g) (hf.add hg) =
          reconAwayMkDeformed k p hp c n f hf + reconAwayMkDeformed k p hp c n g hg := by
      have hnum :
          reconSemiInvMk k hp (hf.add hg) = reconSemiInvMk k hp hf + reconSemiInvMk k hp hg := by
        apply Subtype.ext
        simp only [Subalgebra.coe_add, reconSemiInvMk_val, map_add (mathscrRMk k p)]
      apply HomogeneousLocalization.val_injective
      rw [reconAwayMkDeformed, reconAwayMkDeformed, reconAwayMkDeformed,
        HomogeneousLocalization.val_add, HomogeneousLocalization.Away.val_mk,
        HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
        Localization.add_mk_self, hnum]
    refine (congrArg (fun u ↦ deformedChartBwdHom k p hp γ c
      (deformedChartFwdHom k p hp hγ c (reconToDeformedChartHom k p hp γ c u))) hadd).trans ?_
    exact (deformedChart_bwd_fwd_recon_add k p hp hγ c ihf ihg).trans
      (congrArg (reconToDeformedChartHom k p hp γ c) hadd.symm)
  | monomial d r hd =>
    have halg :
        deformedChartBwdHom k p hp γ c
            (deformedChartFwdHom k p hp hγ c
              (reconToDeformedChartHom k p hp γ c (algebraMap k (reconChartAway k p hp c) r))) =
          reconToDeformedChartHom k p hp γ c (algebraMap k (reconChartAway k p hp c) r) :=
      (congrArg (fun u ↦ deformedChartBwdHom k p hp γ c (deformedChartFwdHom k p hp hγ c u))
        (reconToDeformedChartHom_algebraMap k p hp γ c r)).trans
        ((congrArg (deformedChartBwdHom k p hp γ c)
          (deformedChartFwdHom_algebraMap k p hp hγ c r)).trans
          ((deformedChartBwdHom_algebraMap k p hp γ c r).trans
            (reconToDeformedChartHom_algebraMap k p hp γ c r).symm))
    have hprod :
        deformedChartBwdHom k p hp γ c
            (deformedChartFwdHom k p hp hγ c
              (reconToDeformedChartHom k p hp γ c
                (d.prod fun e m ↦ reconNormArrow k p hp c e ^ m))) =
          reconToDeformedChartHom k p hp γ c
            (d.prod fun e m ↦ reconNormArrow k p hp c e ^ m) :=
      deformedChart_bwd_fwd_recon_prod k p hp hγ c d.support
        (fun e ↦ reconNormArrow k p hp c e ^ d e) fun e _ ↦
        deformedChart_bwd_fwd_recon_pow k p hp hγ c (reconNormArrow k p hp c e)
          (deformedChartBwd_fwd_reconNormArrow k p hp hγ c e) (d e)
    have hmon1 := MvPolynomial.isWeightedHomogeneous_monomial (arrowWeight p) d (1 : k)
      (by simpa only [smul_eq_mul, mul_one] using hd)
    have hmonR := MvPolynomial.isWeightedHomogeneous_monomial (arrowWeight p) d r hd
    have hprod_eq := reconNormArrow_prod_monomial k p hp c d n hd
    have hmon_eq :
        reconAwayMkDeformed k p hp c n (MvPolynomial.monomial d r : repCoordRing k p) hmonR =
          algebraMap k (reconChartAway k p hp c) r *
            (d.prod fun e m ↦ reconNormArrow k p hp c e ^ m) :=
      (reconAway_smul_mk_monomial k p hp c n d r hmon1 hmonR).symm.trans
        (congrArg (algebraMap k (reconChartAway k p hp c) r * ·) hprod_eq.symm)
    refine (congrArg (fun u ↦ deformedChartBwdHom k p hp γ c
      (deformedChartFwdHom k p hp hγ c (reconToDeformedChartHom k p hp γ c u))) hmon_eq).trans ?_
    exact (deformedChart_bwd_fwd_recon_mul k p hp hγ c halg hprod).trans
      (congrArg (reconToDeformedChartHom k p hp γ c) hmon_eq.symm)

private theorem reconAwayMkDeformed_eq_awayMk (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (n : ℕ) (P : repCoordRing k p)
    (hP : P.IsWeightedHomogeneous (arrowWeight p) (n • kingWeight p))
    (a : reconSemiInvRing k p hp) (ha : a ∈ reconSemiInvGrading k p hp (n • 1))
    (hPeq : mathscrRMk k p P = (a : mathscrR k p)) :
    reconAwayMkDeformed k p hp c n P hP =
      HomogeneousLocalization.Away.mk (reconSemiInvGrading k p hp)
        (chartSectionRecon_mem_one k p hp c) n a ha := by
  apply HomogeneousLocalization.val_injective
  rw [reconAwayMkDeformed, HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.Away.val_mk]
  congr 1
  exact Subtype.ext hPeq

private theorem deformedChart_leftInv_of_eq (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) (c : ChartIndex p)
    {x x' : reconChartAway k p hp c} (hx : x' = x)
    (hx' : deformedChartBwdHom k p hp γ c
        (deformedChartFwdHom k p hp hγ c (reconToDeformedChartHom k p hp γ c x')) =
      reconToDeformedChartHom k p hp γ c x') :
    deformedChartBwdHom k p hp γ c
        (deformedChartFwdHom k p hp hγ c (reconToDeformedChartHom k p hp γ c x)) =
      reconToDeformedChartHom k p hp γ c x := by
  subst hx
  exact hx'

private theorem exists_reconAwayMkDeformed (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) (c : ChartIndex p) (x : reconChartAway k p hp c) :
    ∃ (n : ℕ) (P : repCoordRing k p)
      (hP : P.IsWeightedHomogeneous (arrowWeight p) (n • kingWeight p)),
      reconAwayMkDeformed k p hp c n P hP = x := by
  obtain ⟨n, a, ha, hx⟩ :=
    HomogeneousLocalization.Away.mk_surjective (reconSemiInvGrading k p hp)
      (chartSectionRecon_mem_one k p hp c) x
  have ha' : (a : mathscrR k p) ∈ mathscrRGrading k p (n • kingWeight p) :=
    (mem_reconSemiInvGrading_iff k).mp (by rwa [smul_eq_mul, mul_one] at ha)
  obtain ⟨P, hP, hPeq⟩ := (mem_mathscrRGrading_iff k).mp ha'
  exact ⟨n, P, hP, (reconAwayMkDeformed_eq_awayMk k p hp c n P hP a ha hPeq).trans hx⟩

private theorem deformedChart_leftInv_pt (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) (c : ChartIndex p)
    (y : deformedChartAway k p hp γ c) :
    deformedChartBwdHom k p hp γ c (deformedChartFwdHom k p hp hγ c y) = y := by
  obtain ⟨x, rfl⟩ := reconToDeformedChartHom_surjective k p hp γ c y
  obtain ⟨n, P, hP, hmk⟩ := exists_reconAwayMkDeformed k p hp c x
  exact deformedChart_leftInv_of_eq k p hp hγ c hmk (deformedChart_leftInv_mk k p hp hγ c n P hP)

private theorem deformedChart_leftInv (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) (c : ChartIndex p) :
    (deformedChartBwdHom k p hp γ c).comp (deformedChartFwdHom k p hp hγ c) =
      AlgHom.id k (deformedChartAway k p hp γ c) :=
  AlgHom.ext (deformedChart_leftInv_pt k p hp hγ c)

/-- For `γ ∈ deltaSubspace k p`, each standard basic open chart coordinate ring
`deformedChartAway k p hp γ c` on `moduliDeformed k p hp γ` is isomorphic as a `k`-algebra to the
explicit 4-variable 2-relator surface ring `deformedChartModelRing k p γ c`. -/
noncomputable def prop_deformedChart_algEquiv (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) (c : ChartIndex p) :
    deformedChartAway k p hp γ c ≃ₐ[k] deformedChartModelRing k p γ c :=
  AlgEquiv.ofAlgHom (deformedChartFwdHom k p hp hγ c) (deformedChartBwdHom k p hp γ c)
    (deformedChart_rightInv k p hp hγ c) (deformedChart_leftInv k p hp hγ c)

/-- Each standard affine chart `Spec (deformedChartAway k p hp γ c) ⟶ Spec k` is smooth of
relative dimension `2` whenever `γ ∈ deltaSubspace k p`. -/
theorem smoothOfRelativeDimension_deformedChartAway (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) (c : ChartIndex p) :
    SmoothOfRelativeDimension 2
      (Spec.map (CommRingCat.ofHom (algebraMap k (deformedChartAway k p hp γ c)))) := by
  have hsmooth := deformedChart_smoothOfRelativeDimension k
    (deformedChartC0 k c) (deformedChartC1 k c) (deformedChartC2 k c)
    (deformedChartC0_isUnit k c) (deformedChartDegN p c) (deformedChartDegM p c)
    (deformedChartAlpha0 γ c) (deformedChartAlpha γ c) (deformedChartBeta γ c)
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension.{u} 2)] at hsmooth ⊢
  let e := (prop_deformedChart_algEquiv k p hp hγ c).symm
  rw [← show e.toRingHom.comp (algebraMap k (deformedChartModelRing k p γ c)) =
    algebraMap k (deformedChartAway k p hp γ c) from RingHom.ext fun r ↦ e.commutes r]
  exact (HasRingHomProperty.isLocal_ringHomProperty
    (@SmoothOfRelativeDimension.{u} 2)).respectsIso.1 _ e.toRingEquiv hsmooth

/-- For `γ ∈ deltaSubspace k p`, the deformed GIT moduli scheme `moduliDeformed k p hp γ` is
smooth over `Spec k` of relative dimension `2`. -/
theorem cor_moduliDeformed_smoothOfRelativeDimension (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) :
    SmoothOfRelativeDimension 2
      (Proj.toSpecCoeff (deformedSemiInvGrading k p hp γ)) := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 2) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top
    (P := @SmoothOfRelativeDimension.{u} 2)
    (fun c ↦ chartOpenDeformed k p hp γ c) (lemma_cover_moduliDeformed k p hp γ) fun c ↦ ?_
  rw [chartOpenDeformed_def]
  have hι : (Proj.basicOpen (deformedSemiInvGrading k p hp γ)
        (chartSectionDeformed k p hp γ c)).ι =
      (Proj.basicOpenIsoSpec (deformedSemiInvGrading k p hp γ) (chartSectionDeformed k p hp γ c)
          (chartSectionDeformed_mem_one k p hp γ c) one_pos).hom ≫
        Proj.awayι (deformedSemiInvGrading k p hp γ) (chartSectionDeformed k p hp γ c)
          (chartSectionDeformed_mem_one k p hp γ c) one_pos := by
    rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]
  rw [hι, Category.assoc, Proj.awayι_toSpecCoeff]
  exact HasRingHomProperty.comp_of_isOpenImmersion
    (@SmoothOfRelativeDimension.{u} 2) _ _
    (smoothOfRelativeDimension_deformedChartAway k p hp hγ c)

/-- For `γ ∈ deltaSubspace k p`, the deformed GIT moduli scheme `moduliDeformed k p hp γ` is
smooth over `Spec k`. -/
theorem cor_moduliDeformed_smooth (k : Type u) [CommRing k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) :
    Smooth (Proj.toSpecCoeff (deformedSemiInvGrading k p hp γ)) :=
  have := cor_moduliDeformed_smoothOfRelativeDimension k p hp hγ
  SmoothOfRelativeDimension.smooth 2 _

/-- Over any field `k` and for any `γ ∈ deltaSubspace k p`, `moduliDeformed k p hp γ` has
topological Krull dimension `2`. -/
theorem cor_moduliDeformed_topologicalKrullDim_eq_two (k : Type u) [Field k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) :
    topologicalKrullDim (moduliDeformed k p hp γ) = 2 := by
  have hcover : ∀ x : moduliDeformed k p hp γ,
      ∃ c : ChartIndex p, x ∈ Set.range (chartOpenDeformed k p hp γ c).ι.base := by
    intro x
    have hx : x ∈ (⨆ c : ChartIndex p, chartOpenDeformed k p hp γ c :
        (moduliDeformed k p hp γ).Opens) := by
      rw [lemma_cover_moduliDeformed]; trivial
    obtain ⟨c, hc⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨c, (Scheme.Opens.range_ι (chartOpenDeformed k p hp γ c)).symm ▸ hc⟩
  rw [TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding
    (fun c : ChartIndex p ↦ (chartOpenDeformed k p hp γ c).ι.base)
    (fun c ↦ (chartOpenDeformed k p hp γ c).ι.isOpenEmbedding) hcover]
  have hnonempty : Nonempty (ChartIndex p) :=
    ⟨.chart1 ⟨0, hp 1⟩ ⟨0, hp 2⟩⟩
  have hchart : ∀ c : ChartIndex p,
      topologicalKrullDim (chartOpenDeformed k p hp γ c).toScheme = 2 := fun c ↦ by
    let iso := Proj.basicOpenIsoSpec (deformedSemiInvGrading k p hp γ)
      (chartSectionDeformed k p hp γ c) (chartSectionDeformed_mem_one k p hp γ c) one_pos
    have hhomeo :
        topologicalKrullDim (chartOpenDeformed k p hp γ c).toScheme =
          topologicalKrullDim (Spec (CommRingCat.of (deformedChartAway k p hp γ c))) :=
      (Scheme.Hom.homeomorph iso.hom).isHomeomorph.topologicalKrullDim_eq
    rw [hhomeo]
    change topologicalKrullDim (PrimeSpectrum (deformedChartAway k p hp γ c)) = 2
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      ringKrullDim_eq_of_ringEquiv (prop_deformedChart_algEquiv k p hp hγ c).toRingEquiv]
    have hc2 : deformedChartC2 k c ≠ 0 := by rw [deformedChartC2_eq_one]; exact one_ne_zero
    exact deformedChart_ringKrullDim_eq_two k
      (deformedChartC0 k c) (deformedChartC1 k c) (deformedChartC2 k c) hc2
      (deformedChartDegN p c) (deformedChartDegM p c)
      (deformedChartAlpha0 γ c) (deformedChartAlpha γ c) (deformedChartBeta γ c)
  simp [hchart]

/-- Over any nontrivial commutative ring `k` and for any `γ ∈ deltaSubspace k p`,
`moduliDeformed k p hp γ` is nonempty. -/
theorem cor_moduliDeformed_nonempty (k : Type u) [CommRing k] [Nontrivial k] (p : Fin 3 → ℕ)
    (hp : ∀ i, 0 < p i) {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) :
    Nonempty (moduliDeformed k p hp γ) := by
  let c : ChartIndex p := .chart1 ⟨0, hp 1⟩ ⟨0, hp 2⟩
  have hnt_model : Nontrivial (deformedChartModelRing k p γ c) :=
    deformedChart_quotient_nontrivial k
      (deformedChartC0 k c) (deformedChartC1 k c) (deformedChartC2 k c)
      (deformedChartC2_isUnit k c) (deformedChartDegN p c) (deformedChartDegM p c)
      (deformedChartAlpha0 γ c) (deformedChartAlpha γ c) (deformedChartBeta γ c)
  have hnt_away : Nontrivial (deformedChartAway k p hp γ c) :=
    (prop_deformedChart_algEquiv k p hp hγ c).toEquiv.nontrivial
  obtain ⟨pt⟩ := PrimeSpectrum.nonempty_iff_nontrivial.mpr hnt_away
  let iso := Proj.basicOpenIsoSpec (deformedSemiInvGrading k p hp γ)
    (chartSectionDeformed k p hp γ c) (chartSectionDeformed_mem_one k p hp γ c) one_pos
  exact ⟨(chartOpenDeformed k p hp γ c).ι.base (iso.inv.base pt)⟩

end DeformedChartEquiv

end Papers.arxiv_2309_02982
