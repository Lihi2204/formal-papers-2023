module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Belavin, Doron Gepner,
   "Relationship between two Calabi--Yau orbifolds arising as hyper--surfaces in a quotient of
   the same weighted projective space", arXiv:2306.06667 (v2), https://arxiv.org/abs/2306.06667v2,
   DOI: https://doi.org/10.1016/j.nuclphysb.2023.116313. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Singularity.InvertiblePolynomial
public import PaperLib.RingTheory.Invariant.Reynolds
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2306_06667.Defs
public import Papers.arxiv_2306_06667.MultipleMirrorBirationality
public import Papers.arxiv_2306_06667.Orbifold
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
public import TauCeti.RingTheory.Invariant.Basic

import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Group.Irreducible.Lemmas
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.Prime.Defs
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Topology.Irreducible
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.GroupAction.InvariantOpen
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic

/-!
# Torus-Chart Invariant Rings, Density, and Birationality of Multiple Mirrors

Completion of Section 3 of Belavin and Gepner (`arXiv:2306.06667v2`, `main.tex:353-401`) and
concrete specialization on Section 5's Chain--Loop Calabi--Yau pair:

1. **Torus-chart coordinate rings and $\tilde{G}$-actions**: identification of the sections
   $\Gamma(X_W, U)$ over the principal torus chart $U = D_+(\overline{\prod_j X_j})$ with the
   quotient of `AddMonoidAlgebra K (degZeroLattice w)` by the Laurent hypersurface equation
   `mirrorHypersurfaceLaurent`, together with equivariant transport of the diagonal group action
   `Scheme.sectionsMulSemiringAction`.
2. **Invariant rings and Reynolds averaging**: isomorphism between the $\tilde{G}$-fixed Laurent
   subalgebra and `AddMonoidAlgebra K (mirrorInvariantLattice M G)`, Reynolds commutation across
   invariant principal ideals via `FixedPoints.reynoldsSubring`, ring equivalence between the
   $\tilde{G}_1$- and $\tilde{G}_2$-invariant torus-chart coordinate rings, and preservation of
   the Calabi--Yau coordinate product monomial $\prod_j X_j$.
3. **Torus-chart density and unconditional birationality**: proof that `Irreducible` invertible
   polynomials in $n \ge 2$ variables do not divide any coordinate variable $X_j$, giving an
   integral hypersurface scheme with dense torus chart and a `Scheme.Birational` equivalence
   $X_{\tilde{W}_1^0} / \tilde{G}_1 \dashrightarrow X_{\tilde{W}_2^0} / \tilde{G}_2$.
4. **Complex witness**: faithful rational circle character `complexCircleAddChar` and concrete
   instantiation `ex1_mirror_torusInvariantRingEquiv` on `(chainMatrix1, loopMatrix1)` over `ℂ`.

## Source correspondence

- `main.tex` (`arXiv:2306.06667v2`):
  - Lines 353--401: dual hypersurfaces $\tilde{W}_{1,2}^0$, torus coordinate change, coordinate
    product preservation $\prod_j x_j = \prod_j y_j$, and birationality of Calabi--Yau orbifolds.
  - Lines 459--467: Section 5 Chain--Loop pair `(chainMatrix1, loopMatrix1)`.

## Formalization Notes

None in this module (see `Papers/arxiv_2306_06667/MultipleMirrorBirationality.lean` for the
Section 3 errata on the untransposed matrix $M_1 M_2^{-1}$ and unscaled dual integer weights).
-/

public section

namespace Papers.arxiv_2306_06667

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry MvPolynomial
open scoped Matrix

universe u

section TorusChartAction

attribute [local instance] MvPolynomial.weightedGradedAlgebra

private noncomputable def quotientGradedProj (K : Type u) [Field K] {n d : ℕ} (w : Fin n → ℕ)
    (W : MvPolynomial (Fin n) K) (hW : W.IsWeightedHomogeneous w d) :
    weightedGradingSubmodule K w →+*ᵍ (weightedHypersurfaceIdeal K w W hW).quotientGrading where
  toRingHom := Ideal.Quotient.mk (weightedHypersurfaceIdeal K w W hW).toIdeal
  map_mem hx := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hx

/-- Diagonal action `krawitzDualDiagHom M G ε` preserves `invertiblePoly K Mᵀ`. -/
lemma krawitzDualDiagHom_mem_W {K : Type*} [CommSemiring K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℕ} (hMT : Mᵀ.HasPositiveRationalWeights)
    {G : AddSubgroup (Fin n → AddCircle (1 : ℚ))} (hG : IsAdmissiblePhaseGroup M G)
    (ε : AddChar (AddCircle (1 : ℚ)) Kˣ) (g : Multiplicative (krawitzDualGroup M G)) :
    diagPolyAlgEquiv (krawitzDualDiagHom M G ε g) (invertiblePoly K Mᵀ) =
      invertiblePoly K Mᵀ := by
  have hadm := isAdmissibleOrbifoldGroup_krawitzDualGroup K hMT G hG ε
  exact ((isSpecialDiagSymmetry_iff _ _).mp
    (((isAdmissibleOrbifoldGroup_iff _ _ _ _).mp hadm).1 g)).1

/-- Diagonal action `krawitzDualDiagHom M G ε` has determinant `1`. -/
lemma diagDet_krawitzDualDiagHom_eq_one {K : Type*} [CommSemiring K] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℕ} (hMT : Mᵀ.HasPositiveRationalWeights)
    {G : AddSubgroup (Fin n → AddCircle (1 : ℚ))} (hG : IsAdmissiblePhaseGroup M G)
    (ε : AddChar (AddCircle (1 : ℚ)) Kˣ) (g : Multiplicative (krawitzDualGroup M G)) :
    diagDet (krawitzDualDiagHom M G ε g) = 1 := by
  have hadm := isAdmissibleOrbifoldGroup_krawitzDualGroup K hMT G hG ε
  exact ((isSpecialDiagSymmetry_iff _ _).mp
    (((isAdmissibleOrbifoldGroup_iff _ _ _ _).mp hadm).1 g)).2

/-- Shifted transpose rows `(Mᵀ)_i - 1` belong to `degZeroLattice (Mᵀ).clearedWeight`. -/
lemma row_sub_one_mem_degZeroLattice {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : M.IsStrictCalabiYauExponent) (hMT : Mᵀ.HasPositiveRationalWeights) (i : Fin n) :
    (fun j : Fin n ↦ (Mᵀ i j : ℤ) - 1) ∈ degZeroLattice (Mᵀ).clearedWeight := by
  have hcy := (isCalabiYauWeights_clearedWeight_iff Mᵀ hMT).mpr
    ((Matrix.isStrictCalabiYauExponent_transpose_iff M).mpr hM)
  have hdeg := hMT.sum_mul_clearedWeight i
  have hsum := ((isCalabiYauWeights_iff (Mᵀ).clearedWeight (Mᵀ).clearedWeightDegree).mp hcy).2
  have h1 : (∑ j : Fin n, (Mᵀ i j : ℤ) * ((Mᵀ).clearedWeight j : ℤ)) =
      ((Mᵀ).clearedWeightDegree : ℤ) := by exact_mod_cast hdeg
  have h2 : (∑ j : Fin n, ((Mᵀ).clearedWeight j : ℤ)) =
      ((Mᵀ).clearedWeightDegree : ℤ) := by exact_mod_cast hsum
  rw [mem_degZeroLattice_iff]
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, h1, h2, sub_self]

/-- Mirror Laurent hypersurface element
$\tilde{W}^0 / \prod_j X_j = \sum_{i=0}^{n-1} y^{(M^{\mathsf{T}})_i - \mathbf{1}}$ in the
degree-zero Laurent algebra $K[\Lambda_{(M^{\mathsf{T}})_{\mathrm{cw}}}^0]$ (`main.tex:357-385`).
-/
noncomputable def mirrorHypersurfaceLaurent (K : Type u) [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℕ) (hM : M.IsStrictCalabiYauExponent)
    (hMT : Mᵀ.HasPositiveRationalWeights) :
    AddMonoidAlgebra K (degZeroLattice (Mᵀ).clearedWeight) :=
  ∑ i : Fin n, AddMonoidAlgebra.single
    ⟨fun j ↦ (Mᵀ i j : ℤ) - 1, row_sub_one_mem_degZeroLattice hM hMT i⟩ (1 : K)

/-- Definitional formula for `mirrorHypersurfaceLaurent`. -/
theorem mirrorHypersurfaceLaurent_def (K : Type u) [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℕ) (hM : M.IsStrictCalabiYauExponent)
    (hMT : Mᵀ.HasPositiveRationalWeights) :
    mirrorHypersurfaceLaurent K M hM hMT =
      ∑ i : Fin n, AddMonoidAlgebra.single
        ⟨fun j ↦ (Mᵀ i j : ℤ) - 1, row_sub_one_mem_degZeroLattice hM hMT i⟩ (1 : K) := by
  rfl

private def awayRingEquivOfEq {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {s t : A} (h : s = t) :
    HomogeneousLocalization.Away 𝒜 s ≃+* HomogeneousLocalization.Away 𝒜 t := by
  subst h
  exact RingEquiv.refl _

private lemma awayRingEquivOfEq_mk {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] {s t : A} (h : s = t) {d : ℕ} (hs : s ∈ 𝒜 d) (m : ℕ) (a : A)
    (ha : a ∈ 𝒜 (m • d)) :
    awayRingEquivOfEq h (HomogeneousLocalization.Away.mk 𝒜 hs m a ha) =
      HomogeneousLocalization.Away.mk 𝒜 (h ▸ hs) m a ha := by
  subst h
  rfl

private lemma awayToSection_map_eqToHom {A σ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜] {s t : A} (hst : s = t) :
    CommRingCat.ofHom (awayRingEquivOfEq (𝒜 := 𝒜) hst).toRingHom ≫ Proj.awayToSection 𝒜 t =
      Proj.awayToSection 𝒜 s ≫
        (Proj 𝒜).presheaf.map (eqToHom (congrArg (Proj.basicOpen 𝒜) hst.symm)).op := by
  subst hst
  simp [awayRingEquivOfEq]

private lemma away_quotient_ker_eq_span (K : Type u) [Field K] {n d : ℕ} [NeZero n]
    {w : Fin n → ℕ} (hw : ∀ i : Fin n, 1 ≤ w i) (hd : d = ∑ i : Fin n, w i)
    (W : MvPolynomial (Fin n) K) (hW : W.IsWeightedHomogeneous w d) :
    let prodX := uliftPolyAlgEquiv K n (monomialOfTuple K fun _ : Fin n ↦ 1)
    let hP := coordProd_ulift_mem_grade K w
    let hW_piece : uliftPolyAlgEquiv K n W ∈
        weightedGradingSubmodule K w (1 • ∑ i : Fin n, w i) :=
      (by
        subst hd
        rw [one_smul, mem_weightedHomogeneousSubmodule,
          isWeightedHomogeneous_uliftPolyAlgEquiv_iff]
        exact hW)
    let tildeW := HomogeneousLocalization.Away.mk (weightedGradingSubmodule K w)
      hP 1 (uliftPolyAlgEquiv K n W) hW_piece
    RingHom.ker (HomogeneousLocalization.Away.map (quotientGradedProj K w W hW) prodX) =
      Ideal.span {tildeW} := by
  subst hd
  intro prodX hP hW_piece tildeW
  let π := quotientGradedProj K w W hW
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [RingHom.mem_ker] at hx
    obtain ⟨m, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
      (weightedGradingSubmodule K w) hP x
    rw [HomogeneousLocalization.Away.map_mk] at hx
    have hval0 : (HomogeneousLocalization.Away.mk
        (weightedHypersurfaceIdeal K w W hW).quotientGrading
        (Graded.map_mem π hP) m (π a)
        (Graded.map_mem π ha)).val = 0 := by
      simpa [π] using congrArg HomogeneousLocalization.val hx
    rw [HomogeneousLocalization.Away.val_mk, ← Localization.mk_zero 1,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval0
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := hval0
    simp only [mul_zero, OneMemClass.coe_one] at hk
    have hmem : π (prodX ^ k * a) = 0 := by
      change π prodX ^ k * (1 * π a) = 0 at hk
      rw [one_mul, ← map_pow, ← map_mul] at hk
      exact hk
    change Ideal.Quotient.mk (weightedHypersurfaceIdeal K w W hW).toIdeal (prodX ^ k * a) = 0
      at hmem
    rw [Ideal.Quotient.eq_zero_iff_mem, weightedHypersurfaceIdeal_toIdeal,
      Ideal.mem_span_singleton'] at hmem
    obtain ⟨Q, hQ⟩ := hmem
    have hQ' : prodX ^ (k + 1) * a = uliftPolyAlgEquiv K n W * (Q * prodX) := by
      rw [pow_succ', mul_assoc, ← hQ]
      ring
    let d : ℕ := ∑ i : Fin n, w i
    let w' : ULift.{u} (Fin n) → ℕ := fun i ↦ w i.down
    let r : ℕ := m + k
    let Q₁ := weightedHomogeneousComponent w' (r * d) (Q * prodX)
    have hQ₁_mem : Q₁ ∈ weightedGradingSubmodule K w (r • d) := by
      rw [smul_eq_mul]
      exact weightedHomogeneousComponent_mem w' (Q * prodX) (r * d)
    have hW'_hom : (uliftPolyAlgEquiv K n W).IsWeightedHomogeneous w' d :=
      (isWeightedHomogeneous_uliftPolyAlgEquiv_iff K).mpr hW
    have hLHS_hom : (prodX ^ (k + 1) * a).IsWeightedHomogeneous w' ((r + 1) * d) := by
      have hp : (prodX ^ (k + 1)).IsWeightedHomogeneous w' ((k + 1) * d) := by
        simpa [smul_eq_mul] using
          ((mem_weightedHomogeneousSubmodule K _ d prodX).mp hP).pow (k + 1)
      have ha' : a.IsWeightedHomogeneous w' (m * d) := by
        simpa [smul_eq_mul] using (mem_weightedHomogeneousSubmodule K _ (m • d) a).mp ha
      have hsum : (k + 1) * d + m * d = (r + 1) * d := by dsimp [r]; ring
      rw [← hsum]
      exact hp.mul ha'
    have hdecomp : prodX ^ (k + 1) * a = uliftPolyAlgEquiv K n W * Q₁ := by
      have hcomp := congrArg (weightedHomogeneousComponent w' ((r + 1) * d)) hQ'
      rw [hLHS_hom.weightedHomogeneousComponent_same] at hcomp
      rw [hcomp]
      have hfin := weightedHomogeneousComponent_finsupp (w := w') (φ := Q * prodX)
      let S := hfin.toFinset
      have hsum_QP : Q * prodX = ∑ l ∈ S, weightedHomogeneousComponent w' l (Q * prodX) := by
        rw [← finsum_eq_sum _ hfin]
        exact (sum_weightedHomogeneousComponent (w := w') (φ := Q * prodX)).symm
      rw [hsum_QP, Finset.mul_sum (a := uliftPolyAlgEquiv K n W), map_sum]
      have hterm : ∀ l ∈ S, weightedHomogeneousComponent w' ((r + 1) * d)
          (uliftPolyAlgEquiv K n W * weightedHomogeneousComponent w' l (Q * prodX)) =
          if l = r * d then uliftPolyAlgEquiv K n W * Q₁ else 0 := fun l _ ↦ by
        have hmul_hom : (uliftPolyAlgEquiv K n W *
            weightedHomogeneousComponent w' l (Q * prodX)).IsWeightedHomogeneous w' (d + l) :=
          hW'_hom.mul (weightedHomogeneousComponent_isWeightedHomogeneous l (Q * prodX))
        by_cases hl : l = r * d
        · subst hl
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          have hdl : d + r * d = (r + 1) * d := by ring
          exact (hdl ▸ hmul_hom).weightedHomogeneousComponent_same
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl]
          refine hmul_hom.weightedHomogeneousComponent_ne ((r + 1) * d) ?_
          intro heq
          apply hl
          have hd_pos : 0 < d := Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
          have hmul_eq : r * d = l := by
            have : (r + 1) * d = d + r * d := by ring
            omega
          exact hmul_eq.symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs with hr
      · rfl
      · have hQ₁0 : Q₁ = 0 := by
          by_contra hne
          exact hr (hfin.mem_toFinset.mpr (Function.mem_support.mpr hne))
        rw [hQ₁0, mul_zero]
    rw [Ideal.mem_span_singleton']
    refine ⟨HomogeneousLocalization.Away.mk (weightedGradingSubmodule K w) hP r Q₁ hQ₁_mem, ?_⟩
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.Away.val_mk,
      HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨⟨prodX ^ (k + 1), k + 1, rfl⟩, ?_⟩
    dsimp only
    calc
      prodX ^ (k + 1) * (prodX ^ m * (Q₁ * uliftPolyAlgEquiv K n W))
          = (uliftPolyAlgEquiv K n W * Q₁) * (prodX ^ (k + 1) * prodX ^ m) := by ring
      _ = (prodX ^ (k + 1) * a) * (prodX ^ (k + 1) * prodX ^ m) := by rw [← hdecomp]
      _ = prodX ^ (k + 1) * (prodX ^ (m + k + 1) * a) := by ring
      _ = prodX ^ (k + 1) * (prodX ^ r * prodX ^ 1 * a) := by
            rw [← pow_add, show r = m + k from rfl]
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    change HomogeneousLocalization.Away.map π prodX tildeW = 0
    rw [HomogeneousLocalization.Away.map_mk]
    refine HomogeneousLocalization.mk_eq_zero_of_num _ ?_
    ext1
    change π (uliftPolyAlgEquiv K n W) = 0
    change Ideal.Quotient.mk (weightedHypersurfaceIdeal K w W hW).toIdeal
      (uliftPolyAlgEquiv K n W) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, weightedHypersurfaceIdeal_toIdeal]
    exact Ideal.mem_span_singleton_self _

private noncomputable def torusChartAwayHom (K : Type u) [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℕ) (_hMT : Mᵀ.HasPositiveRationalWeights)
    (hW : (invertiblePoly K Mᵀ).IsWeightedHomogeneous
      (Mᵀ).clearedWeight (Mᵀ).clearedWeightDegree) :
    AddMonoidAlgebra K (degZeroLattice (Mᵀ).clearedWeight) →+*
      HomogeneousLocalization.Away
        (weightedHypersurfaceIdeal K (Mᵀ).clearedWeight (invertiblePoly K Mᵀ) hW).quotientGrading
        (coordProdQuotient K (Mᵀ).clearedWeight (invertiblePoly K Mᵀ) hW) :=
  let w := (Mᵀ).clearedWeight
  let prodX := uliftPolyAlgEquiv K n (monomialOfTuple K fun _ : Fin n ↦ 1)
  let π := quotientGradedProj K w (invertiblePoly K Mᵀ) hW
  let hq_eq : π prodX = coordProdQuotient K w (invertiblePoly K Mᵀ) hW :=
    (coordProdQuotient_def K w (invertiblePoly K Mᵀ) hW).symm
  (awayRingEquivOfEq hq_eq).toRingHom.comp
    ((HomogeneousLocalization.Away.map π prodX).comp (awayLaurentRingEquiv K w).toRingHom)

private noncomputable def torusChartAwayEquiv (K : Type u) [Field K] {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) ℕ) (hM : M.IsStrictCalabiYauExponent)
    (hMT : Mᵀ.HasPositiveRationalWeights)
    (hW : (invertiblePoly K Mᵀ).IsWeightedHomogeneous
      (Mᵀ).clearedWeight (Mᵀ).clearedWeightDegree) :
    (AddMonoidAlgebra K (degZeroLattice (Mᵀ).clearedWeight) ⧸
        Ideal.span {mirrorHypersurfaceLaurent K M hM hMT}) ≃+*
      HomogeneousLocalization.Away
        (weightedHypersurfaceIdeal K (Mᵀ).clearedWeight (invertiblePoly K Mᵀ) hW).quotientGrading
        (coordProdQuotient K (Mᵀ).clearedWeight (invertiblePoly K Mᵀ) hW) := by
  let w := (Mᵀ).clearedWeight
  have hw : ∀ i : Fin n, 1 ≤ w i := fun i ↦ hMT.clearedWeight_pos i
  have hcy := (isCalabiYauWeights_clearedWeight_iff Mᵀ hMT).mpr
    ((Matrix.isStrictCalabiYauExponent_transpose_iff M).mpr hM)
  have hd_eq : (Mᵀ).clearedWeightDegree = ∑ i : Fin n, w i :=
    ((isCalabiYauWeights_iff w (Mᵀ).clearedWeightDegree).mp hcy).2.symm
  let prodX := uliftPolyAlgEquiv K n (monomialOfTuple K fun _ : Fin n ↦ 1)
  let eL := awayLaurentRingEquiv K w
  let π := quotientGradedProj K w (invertiblePoly K Mᵀ) hW
  let q := coordProdQuotient K w (invertiblePoly K Mᵀ) hW
  have hq_eq : π prodX = q := (coordProdQuotient_def K w (invertiblePoly K Mᵀ) hW).symm
  let φ := torusChartAwayHom K M hMT hW
  have hφ_surj : Function.Surjective φ := by
    refine (awayRingEquivOfEq hq_eq).surjective.comp ?_
    exact (HomogeneousLocalization.Away.map_surjective
      (show Function.Surjective π from Ideal.Quotient.mk_surjective)
      (coordProd_ulift_mem_grade K w)).comp eL.surjective
  have hW_piece : uliftPolyAlgEquiv K n (invertiblePoly K Mᵀ) ∈
      weightedGradingSubmodule K w (1 • ∑ i : Fin n, w i) := by
    rw [one_smul, mem_weightedHomogeneousSubmodule, isWeightedHomogeneous_uliftPolyAlgEquiv_iff]
    exact hd_eq ▸ hW
  have hsub_cancel : ∀ i j : Fin n, (Mᵀ i j : ℤ) - 1 + (1 : ℕ) = (Mᵀ i j : ℤ) :=
    fun i j ↦ Int.sub_add_cancel (Mᵀ i j : ℤ) 1
  have heL_tilde : eL (mirrorHypersurfaceLaurent K M hM hMT) =
      HomogeneousLocalization.Away.mk (weightedGradingSubmodule K w)
        (coordProd_ulift_mem_grade K w) 1 (uliftPolyAlgEquiv K n (invertiblePoly K Mᵀ))
        hW_piece := by
    rw [mirrorHypersurfaceLaurent_def, map_sum]
    have hsum_terms : (∑ i : Fin n, eL (AddMonoidAlgebra.single
        ⟨fun j ↦ (Mᵀ i j : ℤ) - 1, row_sub_one_mem_degZeroLattice hM hMT i⟩ (1 : K))) =
        ∑ i : Fin n, HomogeneousLocalization.Away.mk (weightedGradingSubmodule K w)
          (coordProd_ulift_mem_grade K w) 1
          (uliftPolyAlgEquiv K n (monomialOfTuple K (Mᵀ i)))
          (monomialOfTuple_mem_grade_of_cast K w
            (row_sub_one_mem_degZeroLattice hM hMT i) 1 (Mᵀ i)
            fun j ↦ (hsub_cancel i j).symm) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [awayLaurentRingEquiv_single_of_cast K w _ (1 : K) 1 (Mᵀ i)
        (fun j ↦ (hsub_cancel i j).symm), one_smul]
    rw [hsum_terms]
    let hlin := HomogeneousLocalization.Away.mkLinearMap
      (𝒜 := weightedGradingSubmodule K w) (R := K) (coordProd_ulift_mem_grade K w) 1
    have hW_eq : uliftPolyAlgEquiv K n (invertiblePoly K Mᵀ) =
        ∑ i : Fin n, uliftPolyAlgEquiv K n (monomialOfTuple K (Mᵀ i)) := by
      rw [invertiblePoly_def, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [monomialOfTuple_eq_prod]
    have hsub : (⟨uliftPolyAlgEquiv K n (invertiblePoly K Mᵀ), hW_piece⟩ :
        weightedGradingSubmodule K w (1 • ∑ i : Fin n, w i)) =
        ∑ i : Fin n, ⟨uliftPolyAlgEquiv K n (monomialOfTuple K (Mᵀ i)),
          monomialOfTuple_mem_grade_of_cast K w
            (row_sub_one_mem_degZeroLattice hM hMT i) 1 (Mᵀ i)
            fun j ↦ (hsub_cancel i j).symm⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact hW_eq
    have hmap := congrArg hlin hsub
    rw [map_sum] at hmap
    simpa [hlin, HomogeneousLocalization.Away.mkLinearMap_apply] using hmap.symm
  have hker : RingHom.ker φ = Ideal.span {mirrorHypersurfaceLaurent K M hM hMT} := by
    have hker_away := away_quotient_ker_eq_span K hw hd_eq (invertiblePoly K Mᵀ) hW
    dsimp only at hker_away
    rw [← heL_tilde] at hker_away
    ext x
    change (awayRingEquivOfEq hq_eq) (HomogeneousLocalization.Away.map π prodX (eL x)) = 0 ↔ _
    rw [(awayRingEquivOfEq (𝒜 := (weightedHypersurfaceIdeal K w (invertiblePoly K Mᵀ)
        hW).quotientGrading) hq_eq).map_eq_zero_iff]
    change eL x ∈ RingHom.ker (HomogeneousLocalization.Away.map π prodX) ↔ _
    rw [hker_away, Ideal.mem_span_singleton', Ideal.mem_span_singleton']
    refine ⟨fun ⟨r, hr⟩ ↦ ⟨eL.symm r, eL.injective (by simp [hr])⟩,
      fun ⟨r, hr⟩ ↦ ⟨eL r, by rw [← map_mul, hr]⟩⟩
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ_surj)

private lemma torusChartAwayEquiv_mk (K : Type u) [Field K] {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) ℕ) (hM : M.IsStrictCalabiYauExponent)
    (hMT : Mᵀ.HasPositiveRationalWeights)
    (hW : (invertiblePoly K Mᵀ).IsWeightedHomogeneous
      (Mᵀ).clearedWeight (Mᵀ).clearedWeightDegree)
    (r : AddMonoidAlgebra K (degZeroLattice (Mᵀ).clearedWeight)) :
    torusChartAwayEquiv K M hM hMT hW (Ideal.Quotient.mk _ r) =
      torusChartAwayHom K M hMT hW r := by
  rfl

/-- Ring isomorphism identifying the torus-chart coordinate ring $\Gamma(X_W, U)$ of
`weightedHypersurface` with the quotient of `AddMonoidAlgebra K (degZeroLattice w)` by the
Laurent hypersurface equation `mirrorHypersurfaceLaurent` (`main.tex:357-385`). -/
noncomputable def torusChartQuotientEquiv (K : Type u) [Field K] {G : Type*} [Group G] {n : ℕ}
    [NeZero n] (M : Matrix (Fin n) (Fin n) ℕ) (hM : M.IsStrictCalabiYauExponent)
    (hMT : Mᵀ.HasPositiveRationalWeights)
    (hW : (invertiblePoly K Mᵀ).IsWeightedHomogeneous (Mᵀ).clearedWeight (Mᵀ).clearedWeightDegree)
    (χ : G →* (Fin n → Kˣ)) (hχ : ∀ g : G, diagPolyAlgEquiv (χ g) (invertiblePoly K Mᵀ) =
      invertiblePoly K Mᵀ) :
    let hw := fun i : Fin n ↦ hMT.clearedWeight_pos i
    let U := torusChartOpen K hw (invertiblePoly K Mᵀ) hW χ hχ
    (AddMonoidAlgebra K (degZeroLattice (Mᵀ).clearedWeight) ⧸
        Ideal.span {mirrorHypersurfaceLaurent K M hM hMT}) ≃+*
      Γ(weightedHypersurface K (Mᵀ).clearedWeight (invertiblePoly K Mᵀ) hW, U.1) := by
  intro hw U
  let w := (Mᵀ).clearedWeight
  have hsum_pos : 0 < ∑ i : Fin n, w i :=
    Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
  have hiso_away : ↧(HomogeneousLocalization.Away
        (weightedHypersurfaceIdeal K w (invertiblePoly K Mᵀ) hW).quotientGrading
        (coordProdQuotient K w (invertiblePoly K Mᵀ) hW)) ≅
      Γ(weightedHypersurface K w (invertiblePoly K Mᵀ) hW, U.1) :=
    (Proj.basicOpenIsoAway _ (coordProdQuotient K w (invertiblePoly K Mᵀ) hW)
      (coordProdQuotient_mem_piece K w (invertiblePoly K Mᵀ) hW) hsum_pos).trans
      ((weightedHypersurface K w (invertiblePoly K Mᵀ) hW).presheaf.mapIso
        (eqToIso (torusChartOpen_fst K hw (invertiblePoly K Mᵀ) hW χ hχ)).op)
  exact (torusChartAwayEquiv K M hM hMT hW).trans hiso_away.commRingCatIsoToRingEquiv

/-- Explicit character-twist `MulSemiringAction` of `Multiplicative (krawitzDualGroup M G)` on
`AddMonoidAlgebra K (degZeroLattice (Mᵀ).clearedWeight)` matching the diagonal torus action
`Scheme.sectionsMulSemiringAction` (`main.tex:380-401`). -/
@[instance_reducible] noncomputable def laurentDualMulSemiringAction (K : Type u) [CommRing K]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) (G : AddSubgroup (Fin n → AddCircle (1 : ℚ)))
    (ε : AddChar (AddCircle (1 : ℚ)) Kˣ) :
    MulSemiringAction (Multiplicative (krawitzDualGroup M G))
      (AddMonoidAlgebra K (degZeroLattice (Mᵀ).clearedWeight)) where
  smul γ := AddMonoidAlgebra.lift K
    (AddMonoidAlgebra K (degZeroLattice (Mᵀ).clearedWeight))
    (degZeroLattice (Mᵀ).clearedWeight)
    { toFun u := AddMonoidAlgebra.single u.toAdd
        (ε (Matrix.krawitzPairing M (Matrix.expSymmetryMk M u.toAdd.1) γ.toAdd.1) : K)
      map_one' := by
        simp [AddMonoidAlgebra.one_def]
      map_mul' u₁ u₂ := by
        simp only [toAdd_mul, AddSubgroup.coe_add, map_add, AddMonoidHom.add_apply,
          AddChar.map_add_eq_mul, Units.val_mul, AddMonoidAlgebra.single_mul_single] }
  one_smul x := by
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => exact map_zero _
    | add x y hx hy =>
      change AddMonoidAlgebra.lift K _ _ _ (x + y) = x + y
      rw [map_add]
      exact congrArg₂ (· + ·) hx hy
    | single u c =>
      have hc : AddMonoidAlgebra.single u c = c • AddMonoidAlgebra.single u (1 : K) := by
        simp [AddMonoidAlgebra.smul_single]
      change AddMonoidAlgebra.lift K _ _ _ (AddMonoidAlgebra.single u c) = _
      rw [hc, map_smul, AddMonoidAlgebra.lift_single]
      simp [AddMonoidAlgebra.smul_single]
  mul_smul γ₁ γ₂ x := by
    induction x using AddMonoidAlgebra.induction_linear with
    | zero =>
      change AddMonoidAlgebra.lift K _ _ _ 0 =
        AddMonoidAlgebra.lift K _ _ _ (AddMonoidAlgebra.lift K _ _ _ 0)
      simp only [map_zero]
    | add x y hx hy =>
      change AddMonoidAlgebra.lift K _ _ _ (x + y) =
        AddMonoidAlgebra.lift K _ _ _ (AddMonoidAlgebra.lift K _ _ _ (x + y))
      rw [map_add, map_add, map_add]
      exact congrArg₂ (· + ·) hx hy
    | single u c =>
      have hc : AddMonoidAlgebra.single u c = c • AddMonoidAlgebra.single u (1 : K) := by
        simp [AddMonoidAlgebra.smul_single]
      change AddMonoidAlgebra.lift K _ _ _ (AddMonoidAlgebra.single u c) =
        AddMonoidAlgebra.lift K _ _ _
          (AddMonoidAlgebra.lift K _ _ _ (AddMonoidAlgebra.single u c))
      simp only [hc, AddMonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk,
        toAdd_ofAdd, AddMonoidAlgebra.smul_single, smul_eq_mul, toAdd_mul, AddSubgroup.coe_add,
        map_add, AddChar.map_add_eq_mul, Units.val_mul]
      ring_nf
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  smul_one _ := map_one _
  smul_mul _ := map_mul _

/-- Action of `laurentDualMulSemiringAction` on a single Laurent monomial $c \cdot y^u$. -/
theorem laurentDualMulSemiringAction_single (K : Type u) [CommRing K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℕ) (G : AddSubgroup (Fin n → AddCircle (1 : ℚ)))
    (ε : AddChar (AddCircle (1 : ℚ)) Kˣ) (γ : Multiplicative (krawitzDualGroup M G))
    (u : degZeroLattice (Mᵀ).clearedWeight) (c : K) :
    let := laurentDualMulSemiringAction K M G ε
    γ • AddMonoidAlgebra.single u c = AddMonoidAlgebra.single u
      ((ε (Matrix.krawitzPairing M (Matrix.expSymmetryMk M u.1) γ.toAdd.1) : K) * c) := by
  have hc : AddMonoidAlgebra.single u c = c • AddMonoidAlgebra.single u (1 : K) := by
    simp [AddMonoidAlgebra.smul_single]
  change AddMonoidAlgebra.lift K _ _ _ (AddMonoidAlgebra.single u c) = _
  rw [hc, map_smul, AddMonoidAlgebra.lift_single]
  simp [AddMonoidAlgebra.smul_single, mul_comm]

/-- Coefficient formula for `laurentDualMulSemiringAction`. -/
theorem coeff_laurentDualMulSemiringAction (K : Type u) [CommRing K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℕ) (G : AddSubgroup (Fin n → AddCircle (1 : ℚ)))
    (ε : AddChar (AddCircle (1 : ℚ)) Kˣ) (γ : Multiplicative (krawitzDualGroup M G))
    (x : AddMonoidAlgebra K (degZeroLattice (Mᵀ).clearedWeight))
    (u : degZeroLattice (Mᵀ).clearedWeight) :
    let := laurentDualMulSemiringAction K M G ε
    (γ • x).coeff u =
      (ε (Matrix.krawitzPairing M (Matrix.expSymmetryMk M u.1) γ.toAdd.1) : K) * x.coeff u := by
  intro _
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [smul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
  | single v c =>
    rw [laurentDualMulSemiringAction_single]
    by_cases huv : v = u
    · subst huv; simp
    · simp [AddMonoidAlgebra.coeff_single, huv]

/-- Invariance of `mirrorHypersurfaceLaurent` under `laurentDualMulSemiringAction`. -/
theorem smul_mirrorHypersurfaceLaurent (K : Type u) [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℕ) (hM : M.IsStrictCalabiYauExponent)
    (hMT : Mᵀ.HasPositiveRationalWeights) (G : AddSubgroup (Fin n → AddCircle (1 : ℚ)))
    (hG : IsAdmissiblePhaseGroup M G) (ε : AddChar (AddCircle (1 : ℚ)) Kˣ)
    (γ : Multiplicative (krawitzDualGroup M G)) :
    let := laurentDualMulSemiringAction K M G ε
    γ • mirrorHypersurfaceLaurent K M hM hMT = mirrorHypersurfaceLaurent K M hM hMT := by
  intro _
  rw [mirrorHypersurfaceLaurent_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [laurentDualMulSemiringAction_single K M G ε]
  have hmem : (fun j : Fin n ↦ (Mᵀ i j : ℤ) - 1) ∈ mirrorInvariantLattice M G :=
    row_sub_one_mem_mirrorInvariantLattice hM hMT hG i
  have hmem_k : γ.toAdd.1 ∈ krawitzDualGroup M G := γ.toAdd.2
  have hpair : Matrix.krawitzPairing M (Matrix.expSymmetryMk M (fun j ↦ (Mᵀ i j : ℤ) - 1))
      γ.toAdd.1 = 0 :=
    ((mem_krawitzDualGroup_iff M G γ.toAdd.1).mp hmem_k) _
      ((mem_mirrorInvariantLattice_iff M G _).mp hmem).2
  rw [hpair, AddChar.map_zero_eq_one, Units.val_one, one_mul]

/-- Induced `MulSemiringAction` on the Laurent quotient ring modulo `mirrorHypersurfaceLaurent`.
-/
@[instance_reducible] noncomputable def laurentQuotientMulSemiringAction (K : Type u) [Field K]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) (hM : M.IsStrictCalabiYauExponent)
    (hMT : Mᵀ.HasPositiveRationalWeights) (G : AddSubgroup (Fin n → AddCircle (1 : ℚ)))
    (hG : IsAdmissiblePhaseGroup M G) (ε : AddChar (AddCircle (1 : ℚ)) Kˣ) :
    MulSemiringAction (Multiplicative (krawitzDualGroup M G))
      (AddMonoidAlgebra K (degZeroLattice (Mᵀ).clearedWeight) ⧸
        Ideal.span {mirrorHypersurfaceLaurent K M hM hMT}) :=
  let _ := laurentDualMulSemiringAction K M G ε
  { smul γ := Ideal.quotientMap (Ideal.span {mirrorHypersurfaceLaurent K M hM hMT})
      (MulSemiringAction.toRingHom (Multiplicative (krawitzDualGroup M G)) _ γ)
      (by
        rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
        change γ • mirrorHypersurfaceLaurent K M hM hMT ∈
          Ideal.span {mirrorHypersurfaceLaurent K M hM hMT}
        rw [smul_mirrorHypersurfaceLaurent K M hM hMT G hG ε γ]
        exact Ideal.mem_span_singleton_self _)
    one_smul x := by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.quotientMap _ _ _ (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ r
      rw [Ideal.quotientMap_mk]
      simp
    mul_smul γ₁ γ₂ x := by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.quotientMap _ _ _ (Ideal.Quotient.mk _ r) =
        Ideal.quotientMap _ _ _ (Ideal.quotientMap _ _ _ (Ideal.Quotient.mk _ r))
      simp [Ideal.quotientMap_mk, mul_smul]
    smul_zero _ := map_zero _
    smul_add _ := map_add _
    smul_one _ := map_one _
    smul_mul _ := map_mul _ }

private lemma diagQuotientGradedHom_coordProdQuotient (K : Type u) [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℕ) (hMT : Mᵀ.HasPositiveRationalWeights)
    (hW : (invertiblePoly K Mᵀ).IsWeightedHomogeneous (Mᵀ).clearedWeight (Mᵀ).clearedWeightDegree)
    (G : AddSubgroup (Fin n → AddCircle (1 : ℚ))) (hG : IsAdmissiblePhaseGroup M G)
    (ε : AddChar (AddCircle (1 : ℚ)) Kˣ) (γ : Multiplicative (krawitzDualGroup M G)) :
    diagQuotientGradedHom K (Mᵀ).clearedWeight (invertiblePoly K Mᵀ) hW
        (krawitzDualDiagHom M G ε γ) (krawitzDualDiagHom_mem_W hMT hG ε γ)
        (coordProdQuotient K (Mᵀ).clearedWeight (invertiblePoly K Mᵀ) hW) =
      coordProdQuotient K (Mᵀ).clearedWeight (invertiblePoly K Mᵀ) hW := by
  rw [coordProdQuotient_def, diagQuotientGradedHom_mk, AlgEquiv.symm_apply_apply,
    diagPolyAlgEquiv_monomialOfTuple]
  have hdet : diagDet (krawitzDualDiagHom M G ε γ) = 1 :=
    diagDet_krawitzDualDiagHom_eq_one hMT hG ε γ
  have hprod1 : (∏ j : Fin n, ((krawitzDualDiagHom M G ε γ j : Kˣ) : K) ^ 1) = 1 := by
    have hval := congrArg (Units.val : Kˣ → K) hdet
    simpa [diagDet_apply, Units.coe_prod] using hval
  rw [hprod1, map_one, one_mul]

private lemma torusChartAwayHom_single (K : Type u) [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℕ) (hMT : Mᵀ.HasPositiveRationalWeights)
    (hW : (invertiblePoly K Mᵀ).IsWeightedHomogeneous (Mᵀ).clearedWeight (Mᵀ).clearedWeightDegree)
    (u : degZeroLattice (Mᵀ).clearedWeight) (c : K) (m : ℕ) (e : Fin n → ℕ)
    (he : ∀ j : Fin n, (e j : ℤ) = u.1 j + m) :
    let w := (Mᵀ).clearedWeight
    let A_W := (weightedHypersurfaceIdeal K w (invertiblePoly K Mᵀ) hW).quotientGrading
    torusChartAwayHom K M hMT hW (AddMonoidAlgebra.single u c) =
      HomogeneousLocalization.Away.mk A_W
        (coordProdQuotient_mem_piece K w (invertiblePoly K Mᵀ) hW) m
        (Ideal.Quotient.mk _ (C c * uliftPolyAlgEquiv K n (monomialOfTuple K e)))
        (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (by
          have hm := (mem_weightedHomogeneousSubmodule K _ (m • ∑ i : Fin n, w i) _).mp
            (monomialOfTuple_mem_grade_of_cast K w u.2 m e he)
          rw [mem_weightedHomogeneousSubmodule, ← zero_add (m • ∑ i : Fin n, w i)]
          exact (isWeightedHomogeneous_C _ c).mul hm)) := by
  intro w A_W
  let q := coordProdQuotient K w (invertiblePoly K Mᵀ) hW
  let prodX := uliftPolyAlgEquiv K n (monomialOfTuple K fun _ : Fin n ↦ 1)
  let π := quotientGradedProj K w (invertiblePoly K Mᵀ) hW
  have hq_eq : π prodX = q := (coordProdQuotient_def K w (invertiblePoly K Mᵀ) hW).symm
  have hm_e := monomialOfTuple_mem_grade_of_cast K w u.2 m e he
  have hm_ce : C c * uliftPolyAlgEquiv K n (monomialOfTuple K e) ∈
      weightedGradingSubmodule K w (m • ∑ i : Fin n, w i) := by
    rw [mem_weightedHomogeneousSubmodule, ← zero_add (m • ∑ i : Fin n, w i)]
    exact (isWeightedHomogeneous_C _ c).mul ((mem_weightedHomogeneousSubmodule K _ _ _).mp hm_e)
  have hsc : c • HomogeneousLocalization.Away.mk (weightedGradingSubmodule K w)
        (coordProd_ulift_mem_grade K w) m (uliftPolyAlgEquiv K n (monomialOfTuple K e)) hm_e =
      HomogeneousLocalization.Away.mk (weightedGradingSubmodule K w)
        (coordProd_ulift_mem_grade K w) m
        (C c * uliftPolyAlgEquiv K n (monomialOfTuple K e)) hm_ce := by
    rw [Algebra.smul_def, HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply]
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.Away.val_mk,
      HomogeneousLocalization.val_fromZeroRingHom, HomogeneousLocalization.Away.val_mk,
      ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul]
    have hgrade0 : ((algebraMap K (weightedGradingSubmodule K w 0) c :
        weightedGradingSubmodule K w 0) : MvPolynomial (ULift.{u} (Fin n)) K) = C c := by
      change algebraMap K (MvPolynomial (ULift.{u} (Fin n)) K) c = C c
      rw [MvPolynomial.algebraMap_eq]
    rw [hgrade0]
  change awayRingEquivOfEq hq_eq (HomogeneousLocalization.Away.map π prodX
      (awayLaurentRingEquiv K w (AddMonoidAlgebra.single u c))) = _
  rw [awayLaurentRingEquiv_single_of_cast K w u c m e he, hsc,
    HomogeneousLocalization.Away.map_mk, awayRingEquivOfEq_mk]
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk]
  rfl

private lemma diagQuotientGradedHom_away_eval (K : Type u) [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℕ) (hMT : Mᵀ.HasPositiveRationalWeights)
    (hW : (invertiblePoly K Mᵀ).IsWeightedHomogeneous (Mᵀ).clearedWeight (Mᵀ).clearedWeightDegree)
    (G : AddSubgroup (Fin n → AddCircle (1 : ℚ))) (hG : IsAdmissiblePhaseGroup M G)
    (ε : AddChar (AddCircle (1 : ℚ)) Kˣ) (γ : Multiplicative (krawitzDualGroup M G))
    (r : AddMonoidAlgebra K (degZeroLattice (Mᵀ).clearedWeight)) :
    let χ := krawitzDualDiagHom M G ε
    let hχ := krawitzDualDiagHom_mem_W hMT hG ε
    let ψ := diagQuotientGradedHom K (Mᵀ).clearedWeight (invertiblePoly K Mᵀ) hW (χ γ) (hχ γ)
    let q := coordProdQuotient K (Mᵀ).clearedWeight (invertiblePoly K Mᵀ) hW
    let _ := laurentDualMulSemiringAction K M G ε
    awayRingEquivOfEq (diagQuotientGradedHom_coordProdQuotient K M hMT hW G hG ε γ)
        (HomogeneousLocalization.Away.map ψ q (torusChartAwayHom K M hMT hW r)) =
      torusChartAwayHom K M hMT hW (γ • r) := by
  intro χ hχ ψ q _
  let w := (Mᵀ).clearedWeight
  let A_W := (weightedHypersurfaceIdeal K w (invertiblePoly K Mᵀ) hW).quotientGrading
  let hψ_q := diagQuotientGradedHom_coordProdQuotient K M hMT hW G hG ε γ
  let lhsHom : AddMonoidAlgebra K (degZeroLattice w) →+* HomogeneousLocalization.Away A_W q :=
    (awayRingEquivOfEq hψ_q).toRingHom.comp
      ((HomogeneousLocalization.Away.map ψ q).comp (torusChartAwayHom K M hMT hW))
  let rhsHom : AddMonoidAlgebra K (degZeroLattice w) →+* HomogeneousLocalization.Away A_W q :=
    (torusChartAwayHom K M hMT hW).comp
      (MulSemiringAction.toRingHom (Multiplicative (krawitzDualGroup M G)) _ γ)
  have hext : lhsHom = rhsHom := by
    apply AddMonoidAlgebra.ringHom_ext
    · intro c
      change awayRingEquivOfEq hψ_q (HomogeneousLocalization.Away.map ψ q
          (torusChartAwayHom K M hMT hW (AddMonoidAlgebra.single 0 c))) =
        torusChartAwayHom K M hMT hW (γ • AddMonoidAlgebra.single 0 c)
      rw [laurentDualMulSemiringAction_single K M G ε]
      simp only [ZeroMemClass.coe_zero, map_zero, AddMonoidHom.zero_apply,
        AddChar.map_zero_eq_one, Units.val_one, one_mul]
      have hz0 : ∀ j : Fin n, ((0 : Fin n → ℕ) j : ℤ) = (0 : degZeroLattice w).1 j + (0 : ℕ) :=
        fun _ ↦ rfl
      rw [torusChartAwayHom_single K M hMT hW 0 c 0 0 hz0,
        HomogeneousLocalization.Away.map_mk, awayRingEquivOfEq_mk]
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk]
      rw [diagQuotientGradedHom_mk, monomialOfTuple_zero, map_one, mul_one,
        ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes,
        MvPolynomial.algebraMap_eq]
    · intro u
      change awayRingEquivOfEq hψ_q (HomogeneousLocalization.Away.map ψ q
          (torusChartAwayHom K M hMT hW (AddMonoidAlgebra.single u (1 : K)))) =
        torusChartAwayHom K M hMT hW (γ • AddMonoidAlgebra.single u (1 : K))
      rw [laurentDualMulSemiringAction_single K M G ε, mul_one]
      have hpos : ∃ (m : ℕ) (e : Fin n → ℕ), ∀ j : Fin n, (e j : ℤ) = u.1 j + m := by
        let m := Finset.univ.sup fun j : Fin n ↦ (-u.1 j).toNat
        refine ⟨m, fun j ↦ (u.1 j + m).toNat, fun j ↦ Int.toNat_of_nonneg ?_⟩
        have hle := Finset.le_sup (f := fun k : Fin n ↦ (-u.1 k).toNat) (Finset.mem_univ j)
        linarith [le_trans (Int.self_le_toNat (-u.1 j)) (Int.ofNat_le.mpr hle)]
      obtain ⟨m, e, he⟩ := hpos
      let c_γ : K := ε (Matrix.krawitzPairing M (Matrix.expSymmetryMk M u.1) γ.toAdd.1)
      rw [torusChartAwayHom_single K M hMT hW u (1 : K) m e he,
        torusChartAwayHom_single K M hMT hW u c_γ m e he,
        HomogeneousLocalization.Away.map_mk, awayRingEquivOfEq_mk]
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk]
      have hcoeff : (∏ j : Fin n, ((χ γ j : Kˣ) : K) ^ e j) = c_γ := by
        have hdet : (∏ j : Fin n, χ γ j) = 1 := by
          simpa only [diagDet_apply] using diagDet_krawitzDualDiagHom_eq_one hMT hG ε γ
        have hu_prod : (∏ j : Fin n, χ γ j ^ e j) =
            ε (Matrix.krawitzPairing M (Matrix.expSymmetryMk M u.1) γ.toAdd.1) := by
          have hz : (∏ j : Fin n, (χ γ j : Kˣ) ^ (e j : ℤ)) =
              ∏ j : Fin n, χ γ j ^ u.1 j * χ γ j ^ (m : ℤ) :=
            Finset.prod_congr rfl fun j _ ↦ by rw [← zpow_add, he j]
          have hpow_nat : (∏ j : Fin n, χ γ j ^ e j) = ∏ j : Fin n, χ γ j ^ (e j : ℤ) :=
            Finset.prod_congr rfl fun j _ ↦ (zpow_natCast _ _).symm
          rw [hpow_nat, hz, Finset.prod_mul_distrib, Finset.prod_zpow, hdet, one_zpow, mul_one]
          have hchar : (∏ j : Fin n, χ γ j ^ u.1 j) =
              ε (∑ j : Fin n, u.1 j • Matrix.expPhaseChar Mᵀ j γ.toAdd.1) := by
            have hterm : ∀ j : Fin n, χ γ j ^ u.1 j =
                ε.toMonoidHom
                  (Multiplicative.ofAdd (u.1 j • Matrix.expPhaseChar Mᵀ j γ.toAdd.1)) :=
              fun j ↦ by
                rw [AddChar.toMonoidHom_apply, toAdd_ofAdd, AddChar.map_zsmul_eq_zpow]
                exact congrArg (· ^ u.1 j) (krawitzDualDiagHom_apply M G ε γ j)
            simp_rw [hterm, ← map_prod ε.toMonoidHom, AddChar.toMonoidHom_apply]
            congr 1
          rw [hchar, sum_zsmul_expPhaseChar_transpose M u.1 γ.toAdd.1]
        simpa [Units.coe_prod, c_γ] using congrArg (Units.val : Kˣ → K) hu_prod
      rw [diagQuotientGradedHom_mk, map_one, one_mul, AlgEquiv.symm_apply_apply,
        diagPolyAlgEquiv_monomialOfTuple, hcoeff, map_mul, ← MvPolynomial.algebraMap_eq,
        AlgEquiv.commutes, MvPolynomial.algebraMap_eq]
  exact RingHom.congr_fun hext r

/-- Equivariance of `torusChartQuotientEquiv` between `laurentQuotientMulSemiringAction` and
`Scheme.sectionsMulSemiringAction` (`main.tex:380-401`). -/
theorem torusChartQuotientEquiv_smul (K : Type u) [Field K] {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) ℕ) (hM : M.IsStrictCalabiYauExponent)
    (hMT : Mᵀ.HasPositiveRationalWeights)
    (hW : (invertiblePoly K Mᵀ).IsWeightedHomogeneous (Mᵀ).clearedWeight (Mᵀ).clearedWeightDegree)
    (G : AddSubgroup (Fin n → AddCircle (1 : ℚ))) (hG : IsAdmissiblePhaseGroup M G)
    (ε : AddChar (AddCircle (1 : ℚ)) Kˣ)
    (γ : Multiplicative (krawitzDualGroup M G))
    (x : AddMonoidAlgebra K (degZeroLattice (Mᵀ).clearedWeight) ⧸
      Ideal.span {mirrorHypersurfaceLaurent K M hM hMT}) :
    let hw := fun i : Fin n ↦ hMT.clearedWeight_pos i
    let χ := krawitzDualDiagHom M G ε
    let hχ : ∀ g, diagPolyAlgEquiv (χ g) (invertiblePoly K Mᵀ) = invertiblePoly K Mᵀ :=
      krawitzDualDiagHom_mem_W hMT hG ε
    let U := torusChartOpen K hw (invertiblePoly K Mᵀ) hW χ hχ
    let := laurentQuotientMulSemiringAction K M hM hMT G hG ε
    let := Scheme.sectionsMulSemiringAction (diagHypersurfaceAction K _ _ hW χ hχ) U.2.2
    torusChartQuotientEquiv K M hM hMT hW χ hχ (γ • x) =
      γ • torusChartQuotientEquiv K M hM hMT hW χ hχ x := by
  intro hw χ hχ U _ _
  let w := (Mᵀ).clearedWeight
  let q := coordProdQuotient K w (invertiblePoly K Mᵀ) hW
  let A_W := (weightedHypersurfaceIdeal K w (invertiblePoly K Mᵀ) hW).quotientGrading
  let ψ := diagQuotientGradedHom K w (invertiblePoly K Mᵀ) hW (χ γ) (hχ γ)
  have hψ_irr := irrelevant_le_map_diagQuotientGradedHom K w (invertiblePoly K Mᵀ) hW
    (χ γ) (hχ γ) (by simpa [map_inv] using hχ γ⁻¹)
  have hψ_q : ψ q = q := diagQuotientGradedHom_coordProdQuotient K M hMT hW G hG ε γ
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  let _ := laurentDualMulSemiringAction K M G ε
  have hmk : γ • Ideal.Quotient.mk (Ideal.span {mirrorHypersurfaceLaurent K M hM hMT}) r =
      Ideal.Quotient.mk _ (γ • r) := by
    change Ideal.quotientMap _ _ _ (Ideal.Quotient.mk _ r) = _
    rw [Ideal.quotientMap_mk]; rfl
  rw [hmk]
  let X_W := weightedHypersurface K w (invertiblePoly K Mᵀ) hW
  let U_proj : (Proj A_W).Opens := U.1
  let hU_eq : U_proj = Proj.basicOpen A_W q :=
    torusChartOpen_fst K hw (invertiblePoly K Mᵀ) hW χ hχ
  have heval := diagQuotientGradedHom_away_eval K M hMT hW G hG ε γ r
  have hσ_eq : (diagHypersurfaceAction K w (invertiblePoly K Mᵀ) hW χ hχ γ⁻¹).asIso.hom =
      Proj.map ψ hψ_irr := by
    have hact_eq := diagHypersurfaceAction_asIso_hom K w (invertiblePoly K Mᵀ) hW χ hχ γ⁻¹
      (by simpa [inv_inv] using hψ_irr)
    simpa [inv_inv, ψ] using hact_eq
  have hpre_eq : Proj.map ψ hψ_irr ⁻¹ᵁ Proj.basicOpen A_W q = Proj.basicOpen A_W q := by
    rw [Proj.map_preimage_basicOpen, hψ_q]
  have hU_eq' : Proj.basicOpen A_W q = Proj.basicOpen A_W (ψ q) :=
    congrArg (Proj.basicOpen A_W) hψ_q.symm
  have hcomm_proj :
      CommRingCat.ofHom (HomogeneousLocalization.Away.map ψ q) ≫
        CommRingCat.ofHom (awayRingEquivOfEq (𝒜 := A_W) hψ_q).toRingHom ≫
        Proj.awayToSection A_W q =
      Proj.awayToSection A_W q ≫
        (Proj.map ψ hψ_irr).appLE (Proj.basicOpen A_W q) (Proj.basicOpen A_W q) hpre_eq.ge := by
    have h1 := Proj.awayToSection_comp_appLE (f := ψ) (hf := hψ_irr)
      (coordProdQuotient_mem_piece K w (invertiblePoly K Mᵀ) hW)
    have h2 := Scheme.Hom.appLE_map' (Proj.map ψ hψ_irr) hpre_eq.ge hU_eq'
    have h3 := awayToSection_map_eqToHom (𝒜 := A_W) hψ_q
    rw [h3, ← Category.assoc, ← h1, Category.assoc, h2]
  have happ_eq :
      (Proj A_W).presheaf.map (eqToHom hU_eq).op ≫
        ((diagHypersurfaceAction K w (invertiblePoly K Mᵀ) hW χ hχ γ⁻¹).asIso.hom.appLE
          U.1 U.1 (U.2.2.preimage_eq γ⁻¹).ge) =
      (Proj.map ψ hψ_irr).appLE (Proj.basicOpen A_W q) (Proj.basicOpen A_W q) hpre_eq.ge ≫
        (Proj A_W).presheaf.map (eqToHom hU_eq).op := by
    have hU_le' : U_proj ≤ Proj.map ψ hψ_irr ⁻¹ᵁ Proj.basicOpen A_W q := by
      rw [hU_eq, hpre_eq]
    have hc : (diagHypersurfaceAction K w (invertiblePoly K Mᵀ) hW χ hχ γ⁻¹).asIso.hom.appLE
          U.1 U.1 (U.2.2.preimage_eq γ⁻¹).ge =
        (Proj.map ψ hψ_irr).appLE U_proj U_proj (hU_eq ▸ hU_le') :=
      Scheme.Hom.congr_appLE
        ((diagHypersurfaceAction K w (invertiblePoly K Mᵀ) hW χ hχ γ⁻¹).asIso.hom)
        hσ_eq U_proj U_proj _ _
    have hmap := Scheme.Hom.map_appLE' (Proj.map ψ hψ_irr) hU_le' hU_eq
    have happ := Scheme.Hom.appLE_map' (Proj.map ψ hψ_irr) hU_le' hU_eq
    exact (congrArg ((Proj A_W).presheaf.map (eqToHom hU_eq).op ≫ ·) hc).trans
      (hmap.trans happ.symm)
  have hcomm :
      CommRingCat.ofHom (HomogeneousLocalization.Away.map ψ q) ≫
        CommRingCat.ofHom (awayRingEquivOfEq (𝒜 := A_W) hψ_q).toRingHom ≫
        Proj.awayToSection A_W q ≫ (Proj A_W).presheaf.map (eqToHom hU_eq).op =
      Proj.awayToSection A_W q ≫ (Proj A_W).presheaf.map (eqToHom hU_eq).op ≫
        (diagHypersurfaceAction K w (invertiblePoly K Mᵀ) hW χ hχ γ⁻¹).asIso.hom.appLE
          U.1 U.1 (U.2.2.preimage_eq γ⁻¹).ge :=
    (congrArg (CommRingCat.ofHom (HomogeneousLocalization.Away.map ψ q) ≫ ·)
        (Category.assoc _ _ _).symm).trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ (Proj A_W).presheaf.map (eqToHom hU_eq).op) hcomm_proj).trans <|
      (Category.assoc _ _ _).trans <|
      congrArg (Proj.awayToSection A_W q ≫ ·) happ_eq.symm
  have happ := congrArg (fun φ : ↧(HomogeneousLocalization.Away A_W q) ⟶ Γ(X_W, U.1) ↦
      φ.hom (torusChartAwayHom K M hMT hW r)) hcomm
  have hL : torusChartQuotientEquiv K M hM hMT hW χ hχ (Ideal.Quotient.mk _ (γ • r)) =
      (Proj.awayToSection A_W q ≫ (Proj A_W).presheaf.map (eqToHom hU_eq).op).hom
        (awayRingEquivOfEq hψ_q
          (HomogeneousLocalization.Away.map ψ q (torusChartAwayHom K M hMT hW r))) := by
    rw [heval]; rfl
  have hR : γ • torusChartQuotientEquiv K M hM hMT hW χ hχ (Ideal.Quotient.mk _ r) =
      ((Proj.awayToSection A_W q ≫ (Proj A_W).presheaf.map (eqToHom hU_eq).op) ≫
        (diagHypersurfaceAction K w (invertiblePoly K Mᵀ) hW χ hχ γ⁻¹).asIso.hom.appLE
          U.1 U.1 (U.2.2.preimage_eq γ⁻¹).ge).hom (torusChartAwayHom K M hMT hW r) := by
    rw [Scheme.sectionsMulSemiringAction_smul_def]; rfl
  exact hL.trans (happ.trans hR.symm)

end TorusChartAction

section InvariantRingsAndReynolds

private noncomputable def fixedPointsAddMonoidAlgebraHom (K : Type u) [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℕ) (G : AddSubgroup (Fin n → AddCircle (1 : ℚ)))
    (ε : AddChar (AddCircle (1 : ℚ)) Kˣ) :
    let := laurentDualMulSemiringAction K M G ε
    AddMonoidAlgebra K (mirrorInvariantLattice M G) →+*
      FixedPoints.subring (AddMonoidAlgebra K (degZeroLattice (Mᵀ).clearedWeight))
        (Multiplicative (krawitzDualGroup M G)) :=
  let _ := laurentDualMulSemiringAction K M G ε
  let incl : mirrorInvariantLattice M G →+ degZeroLattice (Mᵀ).clearedWeight :=
    { toFun u := ⟨u.1, ((mem_mirrorInvariantLattice_iff M G _).mp u.2).1⟩
      map_zero' := rfl
      map_add' _ _ := rfl }
  { toFun x := ⟨AddMonoidAlgebra.mapDomainRingHom K incl x, fun γ ↦ by
      ext u
      rw [coeff_laurentDualMulSemiringAction K M G ε γ]
      by_cases hu : u ∈ Set.range incl
      · obtain ⟨v, rfl⟩ := hu
        have hv := ((mem_mirrorInvariantLattice_iff M G _).mp v.2).2
        have hpair : Matrix.krawitzPairing M (Matrix.expSymmetryMk M (incl v).1) γ.toAdd.1 = 0 :=
          ((mem_krawitzDualGroup_iff M G γ.toAdd.1).mp γ.toAdd.2) _ hv
        rw [hpair, AddChar.map_zero_eq_one, Units.val_one, one_mul]
      · have hcoeff0 : (AddMonoidAlgebra.mapDomainRingHom K incl x).coeff u = 0 := by
          change (AddMonoidAlgebra.mapDomain incl x).coeff u = 0
          induction x using AddMonoidAlgebra.induction_linear with
          | zero => simp
          | add a b ha hb =>
            rw [AddMonoidAlgebra.mapDomain_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
              ha, hb, add_zero]
          | single v c =>
            rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.coeff_single,
              Finsupp.single_apply]
            exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨v, h⟩ hu
        rw [hcoeff0, mul_zero]⟩
    map_one' := Subtype.ext (map_one _)
    map_mul' a b := Subtype.ext (map_mul _ a b)
    map_zero' := Subtype.ext (map_zero _)
    map_add' a b := Subtype.ext (map_add _ a b) }

/-- Fixed-point subring isomorphism $(K[\Lambda_{(M^{\mathsf{T}})_{\mathrm{cw}}}^0])^{\tilde{G}}
\simeq K[\Lambda_M^G]$ for a faithful circle character $\varepsilon$ (`main.tex:380-401`). -/
noncomputable def fixedPointsAddMonoidAlgebraEquiv (K : Type u) [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℕ) (hM : M.IsNonsingularExponent)
    (G : AddSubgroup (Fin n → AddCircle (1 : ℚ)))
    (ε : AddChar (AddCircle (1 : ℚ)) Kˣ) (hε : Function.Injective ε) :
    let := laurentDualMulSemiringAction K M G ε
    FixedPoints.subring (AddMonoidAlgebra K (degZeroLattice (Mᵀ).clearedWeight))
      (Multiplicative (krawitzDualGroup M G)) ≃+*
      AddMonoidAlgebra K (mirrorInvariantLattice M G) := by
  let _ := laurentDualMulSemiringAction K M G ε
  let incl : mirrorInvariantLattice M G →+ degZeroLattice (Mᵀ).clearedWeight :=
    { toFun u := ⟨u.1, ((mem_mirrorInvariantLattice_iff M G _).mp u.2).1⟩
      map_zero' := rfl
      map_add' _ _ := rfl }
  have hincl_inj : Function.Injective incl := fun a b h ↦
    Subtype.ext (congrArg (fun z : degZeroLattice (Mᵀ).clearedWeight ↦ z.1) h)
  have hbij : Function.Bijective (fixedPointsAddMonoidAlgebraHom K M G ε) := by
    refine ⟨fun a b hab ↦
        AddMonoidAlgebra.mapDomain_injective hincl_inj (congrArg Subtype.val hab),
      fun ⟨x, hx⟩ ↦ ?_⟩
    have hsupp : ↑x.coeff.support ⊆ Set.range incl := by
      intro u hu
      have hnz : x.coeff u ≠ 0 := Finsupp.mem_support_iff.mp hu
      have hpair : ∀ γ ∈ krawitzDualGroup M G,
          Matrix.krawitzPairing M (Matrix.expSymmetryMk M u.1) γ = 0 := fun γ hγ ↦ by
        have hfix := congrArg (fun z ↦ z.coeff u) (hx (Multiplicative.ofAdd ⟨γ, hγ⟩))
        rw [coeff_laurentDualMulSemiringAction K M G ε, toAdd_ofAdd] at hfix
        exact (AddChar.injective_iff.mp hε)
          (Units.ext (mul_right_cancel₀ hnz (by simpa using hfix)))
      have hmem_G := (forall_krawitzPairing_eq_zero_iff_mem hM G
        (Matrix.expSymmetryMk M u.1)).mp hpair
      exact ⟨⟨u.1, (mem_mirrorInvariantLattice_iff M G _).mpr ⟨u.2, hmem_G⟩⟩, Subtype.ext rfl⟩
    exact ⟨AddMonoidAlgebra.comapDomain incl hincl_inj x,
      Subtype.ext (AddMonoidAlgebra.mapDomain_comapDomain hsupp hincl_inj)⟩
  exact (RingEquiv.ofBijective (fixedPointsAddMonoidAlgebraHom K M G ε) hbij).symm

private lemma fixedPointsAddMonoidAlgebraEquiv_symm_single (K : Type u) [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℕ) (hM : M.IsNonsingularExponent)
    (G : AddSubgroup (Fin n → AddCircle (1 : ℚ)))
    (ε : AddChar (AddCircle (1 : ℚ)) Kˣ) (hε : Function.Injective ε)
    (u : mirrorInvariantLattice M G) (c : K) :
    let := laurentDualMulSemiringAction K M G ε
    ((fixedPointsAddMonoidAlgebraEquiv K M hM G ε hε).symm
        (AddMonoidAlgebra.single u c) :
        AddMonoidAlgebra K (degZeroLattice (Mᵀ).clearedWeight)) =
      AddMonoidAlgebra.single ⟨u.1, ((mem_mirrorInvariantLattice_iff M G _).mp u.2).1⟩ c := by
  intro _
  change (fixedPointsAddMonoidAlgebraHom K M G ε (AddMonoidAlgebra.single u c)).1 = _
  simp [fixedPointsAddMonoidAlgebraHom, AddMonoidAlgebra.mapDomainRingHom,
    AddMonoidAlgebra.mapDomain_single]

/-- Commutation of finite-group invariants with quotienting by an invariant principal ideal via
`FixedPoints.reynoldsSubring` (`PaperLib.RingTheory.Invariant.Reynolds`). -/
noncomputable def fixedPointsQuotientRingEquiv {R : Type*} [CommRing R] (H : Type*) [Group H]
    [Finite H] [MulSemiringAction H R] (hH : IsUnit (Nat.card H : R))
    (f : R) (hf : ∀ h : H, h • f = f)
    [MulSemiringAction H (R ⧸ Ideal.span {f})]
    (hmk : ∀ (h : H) (x : R), h • Ideal.Quotient.mk (Ideal.span {f}) x =
      Ideal.Quotient.mk (Ideal.span {f}) (h • x)) :
    FixedPoints.subring (R ⧸ Ideal.span {f}) H ≃+*
      FixedPoints.subring R H ⧸ Ideal.span ({(⟨f, hf⟩ : FixedPoints.subring R H)} :
        Set (FixedPoints.subring R H)) := by
  let f_inv : FixedPoints.subring R H := ⟨f, hf⟩
  let φ : FixedPoints.subring R H →+* FixedPoints.subring (R ⧸ Ideal.span {f}) H :=
    { toFun x := ⟨Ideal.Quotient.mk (Ideal.span {f}) x.1, fun h ↦ by rw [hmk h x.1, x.2 h]⟩
      map_one' := Subtype.ext rfl
      map_mul' _ _ := Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' _ _ := Subtype.ext rfl }
  have hsurj : Function.Surjective φ := by
    intro ⟨q, hq⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    let y : FixedPoints.subring R H := FixedPoints.reynoldsSubring H hH x
    refine ⟨y, Subtype.ext ?_⟩
    let _ : Fintype H := Fintype.ofFinite H
    have hcard_unit : IsUnit (Nat.card H : R ⧸ Ideal.span {f}) := by
      simpa only [map_natCast] using hH.map (Ideal.Quotient.mk (Ideal.span {f}))
    apply hcard_unit.mul_left_cancel
    have hy_coe : (y : R) = ((hH.unit⁻¹ : Rˣ) : R) * ∑ h : H, h • x :=
      FixedPoints.coe_reynoldsSubring_of_fintype H hH x
    have hsum_q : (∑ h : H, Ideal.Quotient.mk (Ideal.span {f}) (h • x)) =
        (Nat.card H : R ⧸ Ideal.span {f}) * Ideal.Quotient.mk (Ideal.span {f}) x := by
      have h1 : ∀ h : H, Ideal.Quotient.mk (Ideal.span {f}) (h • x) =
          Ideal.Quotient.mk (Ideal.span {f}) x := fun h ↦ by rw [← hmk h x, hq h]
      rw [Finset.sum_congr rfl fun h _ ↦ h1 h, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, nsmul_eq_mul]
    have hcard_q : (Nat.card H : R ⧸ Ideal.span {f}) *
        Ideal.Quotient.mk (Ideal.span {f}) (y : R) =
        ∑ h : H, Ideal.Quotient.mk (Ideal.span {f}) (h • x) := by
      rw [hy_coe, map_mul, map_sum, ← mul_assoc]
      have hcard_eq : (Nat.card H : R ⧸ Ideal.span {f}) *
          Ideal.Quotient.mk (Ideal.span {f}) ((hH.unit⁻¹ : Rˣ) : R) = 1 := by
        have h1 : (Nat.card H : R) * ((hH.unit⁻¹ : Rˣ) : R) = 1 := by
          simpa only [IsUnit.unit_spec] using Units.mul_inv hH.unit
        simpa only [map_mul, map_natCast, map_one] using
          congrArg (Ideal.Quotient.mk (Ideal.span {f})) h1
      rw [hcard_eq, one_mul]
    exact hcard_q.trans hsum_q
  have hker : RingHom.ker φ = Ideal.span ({f_inv} : Set (FixedPoints.subring R H)) := by
    ext x
    rw [RingHom.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero]
    change Ideal.Quotient.mk (Ideal.span {f}) x.1 = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton', Ideal.mem_span_singleton']
    refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ⟨r.1, congrArg Subtype.val hr⟩⟩
    have hrey : FixedPoints.reynoldsSubring H hH (x : R) =
        FixedPoints.reynoldsSubring H hH (r * f) := congrArg _ hr.symm
    rw [FixedPoints.reynoldsSubring_coe] at hrey
    have hmul_smul : r * f = f_inv • r := by change r * f = (f_inv : R) * r; ring
    rw [hmul_smul, map_smul] at hrey
    exact ⟨FixedPoints.reynoldsSubring H hH r, by rw [hrey, smul_eq_mul, mul_comm]⟩
  exact ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)).symm

private noncomputable def fixedPointsRingEquivOfEquivariant {R S H : Type*} [CommRing R]
    [CommRing S] [Group H] [MulSemiringAction H R] [MulSemiringAction H S]
    (e : R ≃+* S) (he : ∀ (h : H) (r : R), e (h • r) = h • e r) :
    FixedPoints.subring R H ≃+* FixedPoints.subring S H :=
  { toFun x := ⟨e x.1, fun h ↦ by rw [← he h x.1, x.2 h]⟩
    invFun y := ⟨e.symm y.1, fun h ↦ e.injective (by rw [he, e.apply_symm_apply, y.2 h])⟩
    left_inv x := Subtype.ext (e.symm_apply_apply x.1)
    right_inv y := Subtype.ext (e.apply_symm_apply y.1)
    map_mul' _ _ := Subtype.ext (map_mul e _ _)
    map_add' _ _ := Subtype.ext (map_add e _ _) }

private noncomputable def mirrorInvariantQuotientEquiv (K : Type u) [Field K] {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) ℕ) (hM : M.IsStrictCalabiYauExponent)
    (hMT : Mᵀ.HasPositiveRationalWeights)
    (hW : (invertiblePoly K Mᵀ).IsWeightedHomogeneous (Mᵀ).clearedWeight (Mᵀ).clearedWeightDegree)
    (G : AddSubgroup (Fin n → AddCircle (1 : ℚ))) (hG : IsAdmissiblePhaseGroup M G)
    (ε : AddChar (AddCircle (1 : ℚ)) Kˣ) (hε : Function.Injective ε)
    (hcard : IsUnit (Nat.card (krawitzDualGroup M G) : K)) :
    let hw := fun i : Fin n ↦ hMT.clearedWeight_pos i
    let χ := krawitzDualDiagHom M G ε
    let hχ : ∀ g, diagPolyAlgEquiv (χ g) (invertiblePoly K Mᵀ) = invertiblePoly K Mᵀ :=
      krawitzDualDiagHom_mem_W hMT hG ε
    let U := torusChartOpen K hw (invertiblePoly K Mᵀ) hW χ hχ
    let := Scheme.sectionsMulSemiringAction (diagHypersurfaceAction K _ _ hW χ hχ) U.2.2
    let W_lat : AddMonoidAlgebra K (mirrorInvariantLattice M G) :=
      ∑ i : Fin n, AddMonoidAlgebra.single
        ⟨fun j ↦ (Mᵀ i j : ℤ) - 1, row_sub_one_mem_mirrorInvariantLattice hM hMT hG i⟩ (1 : K)
    FixedPoints.subring Γ(weightedHypersurface K (Mᵀ).clearedWeight (invertiblePoly K Mᵀ) hW,
      U.1) (Multiplicative (krawitzDualGroup M G)) ≃+*
      (AddMonoidAlgebra K (mirrorInvariantLattice M G) ⧸ Ideal.span {W_lat}) := by
  intro hw χ hχ U _ W_lat
  have hns : M.IsNonsingularExponent := ((Matrix.isStrictCalabiYauExponent_iff M).mp hM).1
  have : Finite (Multiplicative (krawitzDualGroup M G)) := finite_krawitzDualGroup hns G
  let _ := laurentDualMulSemiringAction K M G ε
  let _ := laurentQuotientMulSemiringAction K M hM hMT G hG ε
  let e₁ := fixedPointsRingEquivOfEquivariant
    (torusChartQuotientEquiv K M hM hMT hW χ hχ).symm
    (fun γ s ↦ (torusChartQuotientEquiv K M hM hMT hW χ hχ).injective (by
      rw [(torusChartQuotientEquiv K M hM hMT hW χ hχ).apply_symm_apply,
        torusChartQuotientEquiv_smul,
        (torusChartQuotientEquiv K M hM hMT hW χ hχ).apply_symm_apply]))
  have hcard_alg : IsUnit (Nat.card (Multiplicative (krawitzDualGroup M G)) :
      AddMonoidAlgebra K (degZeroLattice (Mᵀ).clearedWeight)) := by
    rw [Nat.card_congr Multiplicative.toAdd]
    exact hcard.map (algebraMap K (AddMonoidAlgebra K (degZeroLattice (Mᵀ).clearedWeight)))
  have hinv_W : mirrorHypersurfaceLaurent K M hM hMT ∈
      FixedPoints.subring (AddMonoidAlgebra K (degZeroLattice (Mᵀ).clearedWeight))
        (Multiplicative (krawitzDualGroup M G)) :=
    smul_mirrorHypersurfaceLaurent K M hM hMT G hG ε
  let e₂ := fixedPointsQuotientRingEquiv (Multiplicative (krawitzDualGroup M G)) hcard_alg
    (mirrorHypersurfaceLaurent K M hM hMT) hinv_W (fun _ _ ↦ rfl)
  let eFixed := fixedPointsAddMonoidAlgebraEquiv K M hns G ε hε
  have heFixed_W : eFixed ⟨mirrorHypersurfaceLaurent K M hM hMT, hinv_W⟩ = W_lat := by
    apply eFixed.symm.injective
    rw [eFixed.symm_apply_apply]
    ext1
    change mirrorHypersurfaceLaurent K M hM hMT =
      (FixedPoints.subring (AddMonoidAlgebra K (degZeroLattice (Mᵀ).clearedWeight))
        (Multiplicative (krawitzDualGroup M G))).subtype (eFixed.symm W_lat)
    dsimp only [W_lat]
    rw [mirrorHypersurfaceLaurent_def, map_sum, map_sum]
    simp only [Subring.subtype_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (fixedPointsAddMonoidAlgebraEquiv_symm_single K M hns G ε hε
      ⟨fun j ↦ (Mᵀ i j : ℤ) - 1, row_sub_one_mem_mirrorInvariantLattice hM hMT hG i⟩
      (1 : K)).symm
  let e₃ := Ideal.quotientEquiv (Ideal.span {⟨mirrorHypersurfaceLaurent K M hM hMT, hinv_W⟩})
    (Ideal.span {W_lat}) eFixed (by
      rw [Ideal.map_span, Set.image_singleton]
      exact (congrArg (fun z ↦ Ideal.span {z}) heFixed_W).symm)
  exact e₁.trans (e₂.trans e₃)

/-- Torus-chart invariant ring isomorphism between two BHK multiple mirrors $X_{\tilde{W}_1^0} /
\tilde{G}_1$ and $X_{\tilde{W}_2^0} / \tilde{G}_2$ (`main.tex:380-401`). -/
noncomputable def mirrorTorusInvariantRingEquiv (K : Type u) [Field K] {n : ℕ} [NeZero n]
    (M₁ M₂ : Matrix (Fin n) (Fin n) ℕ)
    (hM₁ : M₁.IsStrictCalabiYauExponent) (hM₂ : M₂.IsStrictCalabiYauExponent)
    (hM₁T : M₁ᵀ.HasPositiveRationalWeights) (hM₂T : M₂ᵀ.HasPositiveRationalWeights)
    (hq : M₁.rationalWeight = M₂.rationalWeight)
    (hW₁ : (invertiblePoly K M₁ᵀ).IsWeightedHomogeneous
      (M₁ᵀ).clearedWeight (M₁ᵀ).clearedWeightDegree)
    (hW₂ : (invertiblePoly K M₂ᵀ).IsWeightedHomogeneous
      (M₂ᵀ).clearedWeight (M₂ᵀ).clearedWeightDegree)
    (G : AddSubgroup (Fin n → AddCircle (1 : ℚ)))
    (hG₁ : IsAdmissiblePhaseGroup M₁ G) (hG₂ : IsAdmissiblePhaseGroup M₂ G)
    (ε : AddChar (AddCircle (1 : ℚ)) Kˣ) (hε : Function.Injective ε)
    (hcard₁ : IsUnit (Nat.card (krawitzDualGroup M₁ G) : K))
    (hcard₂ : IsUnit (Nat.card (krawitzDualGroup M₂ G) : K)) :
    let hw₁ := fun i : Fin n ↦ hM₁T.clearedWeight_pos i
    let hw₂ := fun i : Fin n ↦ hM₂T.clearedWeight_pos i
    let χ₁ := krawitzDualDiagHom M₁ G ε
    let χ₂ := krawitzDualDiagHom M₂ G ε
    let hχ₁ : ∀ g, diagPolyAlgEquiv (χ₁ g) (invertiblePoly K M₁ᵀ) = invertiblePoly K M₁ᵀ :=
      krawitzDualDiagHom_mem_W hM₁T hG₁ ε
    let hχ₂ : ∀ g, diagPolyAlgEquiv (χ₂ g) (invertiblePoly K M₂ᵀ) = invertiblePoly K M₂ᵀ :=
      krawitzDualDiagHom_mem_W hM₂T hG₂ ε
    let U₁ := torusChartOpen K hw₁ (invertiblePoly K M₁ᵀ) hW₁ χ₁ hχ₁
    let U₂ := torusChartOpen K hw₂ (invertiblePoly K M₂ᵀ) hW₂ χ₂ hχ₂
    let := Scheme.sectionsMulSemiringAction (diagHypersurfaceAction K _ _ hW₁ χ₁ hχ₁) U₁.2.2
    let := Scheme.sectionsMulSemiringAction (diagHypersurfaceAction K _ _ hW₂ χ₂ hχ₂) U₂.2.2
    FixedPoints.subring
        Γ(weightedHypersurface K (M₁ᵀ).clearedWeight (invertiblePoly K M₁ᵀ) hW₁, U₁.1)
        (Multiplicative (krawitzDualGroup M₁ G)) ≃+*
      FixedPoints.subring
        Γ(weightedHypersurface K (M₂ᵀ).clearedWeight (invertiblePoly K M₂ᵀ) hW₂, U₂.1)
        (Multiplicative (krawitzDualGroup M₂ G)) := by
  intro hw₁ hw₂ χ₁ χ₂ hχ₁ hχ₂ U₁ U₂
  have hns₁ := ((Matrix.isStrictCalabiYauExponent_iff M₁).mp hM₁).1
  have hns₂ := ((Matrix.isStrictCalabiYauExponent_iff M₂).mp hM₂).1
  let e₁ := mirrorInvariantQuotientEquiv K M₁ hM₁ hM₁T hW₁ G hG₁ ε hε hcard₁
  let e₂ := mirrorInvariantQuotientEquiv K M₂ hM₂ hM₂T hW₂ G hG₂ ε hε hcard₂
  let φ_lat := (mirrorLatticeEquiv hns₁ hns₂ hM₁T hM₂T hG₁ hG₂).symm
  let e_alg : AddMonoidAlgebra K (mirrorInvariantLattice M₁ G) ≃+*
      AddMonoidAlgebra K (mirrorInvariantLattice M₂ G) :=
    AddMonoidAlgebra.mapDomainRingEquiv K φ_lat
  let W₁_lat : AddMonoidAlgebra K (mirrorInvariantLattice M₁ G) :=
    ∑ i : Fin n, AddMonoidAlgebra.single
      ⟨fun j ↦ (M₁ᵀ i j : ℤ) - 1, row_sub_one_mem_mirrorInvariantLattice hM₁ hM₁T hG₁ i⟩ (1 : K)
  let W₂_lat : AddMonoidAlgebra K (mirrorInvariantLattice M₂ G) :=
    ∑ i : Fin n, AddMonoidAlgebra.single
      ⟨fun j ↦ (M₂ᵀ i j : ℤ) - 1, row_sub_one_mem_mirrorInvariantLattice hM₂ hM₂T hG₂ i⟩ (1 : K)
  have he_W : e_alg W₁_lat = W₂_lat := by
    dsimp only [W₁_lat, W₂_lat]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change AddMonoidAlgebra.mapDomainRingEquiv K φ_lat (AddMonoidAlgebra.single _ (1 : K)) = _
    rw [AddMonoidAlgebra.mapDomainRingEquiv_single]
    congr 1
    apply (mirrorLatticeEquiv hns₁ hns₂ hM₁T hM₂T hG₁ hG₂).injective
    dsimp [φ_lat]
    rw [AddEquiv.apply_symm_apply]
    ext j
    exact (mirrorLatticeEquiv_row_sub_one hM₁ hM₂ hM₁T hM₂T hq hG₁ hG₂ i).symm ▸ rfl
  let e_mid := Ideal.quotientEquiv (Ideal.span {W₁_lat}) (Ideal.span {W₂_lat}) e_alg (by
    rw [Ideal.map_span, Set.image_singleton]
    exact (congrArg (fun z ↦ Ideal.span {z}) he_W).symm)
  exact e₁.trans (e_mid.trans e₂.symm)

/-- Preservation of both the Calabi--Yau coordinate product monomial $\prod_j X_j = \prod_j Y_j$
and the dual hypersurface polynomial terms under the rational mirror change of variables
(`main.tex:383-400`). -/
theorem coordProd_and_mirrorHypersurface_preserved (K : Type u) [Field K] {n : ℕ}
    {M₁ M₂ : Matrix (Fin n) (Fin n) ℕ}
    (hM₁ : M₁.IsStrictCalabiYauExponent) (hM₂ : M₂.IsStrictCalabiYauExponent)
    (hM₁T : M₁ᵀ.HasPositiveRationalWeights) (hM₂T : M₂ᵀ.HasPositiveRationalWeights)
    (hq : M₁.rationalWeight = M₂.rationalWeight)
    {G : AddSubgroup (Fin n → AddCircle (1 : ℚ))}
    (hG₁ : IsAdmissiblePhaseGroup M₁ G) (hG₂ : IsAdmissiblePhaseGroup M₂ G) :
    let hns₁ := ((Matrix.isStrictCalabiYauExponent_iff M₁).mp hM₁).1
    let hns₂ := ((Matrix.isStrictCalabiYauExponent_iff M₂).mp hM₂).1
    (∀ j : Fin n, ∑ i : Fin n, mirrorMonomialMatrix M₁ M₂ i j = 1) ∧
      (∀ z : Fin n → Kˣ,
        let D : ℤ := ((M₂ᵀ).map (Nat.cast : ℕ → ℤ)).det
        let E : Matrix (Fin n) (Fin n) ℤ :=
          ((M₂ᵀ).map (Nat.cast : ℕ → ℤ)).adjugate * ((M₁ᵀ).map (Nat.cast : ℕ → ℤ))
        eval (fun j ↦ ((z j ^ D : Kˣ) : K)) (invertiblePoly K M₁ᵀ) =
            eval (fun r ↦ ((∏ k : Fin n, z k ^ E r k : Kˣ) : K)) (invertiblePoly K M₂ᵀ) ∧
          ∏ r : Fin n, ∏ k : Fin n, z k ^ E r k = ∏ j : Fin n, z j ^ D) ∧
      (∀ i : Fin n,
        (mirrorLatticeEquiv hns₁ hns₂ hM₁T hM₂T hG₁ hG₂
          ⟨fun j ↦ (M₂ᵀ i j : ℤ) - 1,
            row_sub_one_mem_mirrorInvariantLattice hM₂ hM₂T hG₂ i⟩).1 =
          fun j ↦ (M₁ᵀ i j : ℤ) - 1) := by
  have hns₁ := ((Matrix.isStrictCalabiYauExponent_iff M₁).mp hM₁).1
  have hns₂ := ((Matrix.isStrictCalabiYauExponent_iff M₂).mp hM₂).1
  exact ⟨sum_mirrorMonomialMatrix_eq_one hns₁ hns₂ hq,
    eval_invertiblePoly_and_prod_clearedMirror hns₁ hns₂ hq,
    mirrorLatticeEquiv_row_sub_one hM₁ hM₂ hM₁T hM₂T hq hG₁ hG₂⟩

end InvariantRingsAndReynolds

section TorusChartDensityAndBirationality

attribute [local instance] MvPolynomial.weightedGradedAlgebra

private lemma prime_dvd_finset_prod_iff {α ι : Type*} [CommMonoidWithZero α] {p : α}
    (hp : Prime p) (s : Finset ι) (f : ι → α) :
    p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    exact hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    refine ⟨?_, ?_⟩
    · rintro (h | ⟨i, hi, hid⟩)
      · exact ⟨a, Finset.mem_insert_self a s, h⟩
      · exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩
    · rintro ⟨i, hi, hid⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact Or.inl hid
      · exact Or.inr ⟨i, hi', hid⟩

private lemma not_X_dvd_invertiblePoly {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℕ} (hM : M.IsNonsingularExponent)
    (hirr : Irreducible (invertiblePoly K Mᵀ)) (j : Fin n) :
    ¬ (X j : MvPolynomial (Fin n) K) ∣ invertiblePoly K Mᵀ := by
  intro hdvd
  rcases hdvd with ⟨Q, hQ⟩
  rcases hirr.isUnit_or_isUnit hQ with hX | hQ_unit
  · exact MvPolynomial.prime_X.not_isUnit hX
  · obtain ⟨c, _, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced (P := Q)).mp hQ_unit
    have hinj : Function.Injective fun i : Fin n ↦ Finsupp.equivFunOnFinite.symm (Mᵀ i) := by
      intro i₁ i₂ heq
      by_contra hne
      have hrow : (Mᵀ).map (Nat.cast : ℕ → ℤ) i₁ = (Mᵀ).map (Nat.cast : ℕ → ℤ) i₂ := by
        ext k
        simpa using congrArg (fun f : Fin n →₀ ℕ ↦ (f k : ℤ)) heq
      have hdet0 : ((Mᵀ).map (Nat.cast : ℕ → ℤ)).det = 0 := Matrix.det_zero_of_row_eq hne hrow
      exact (Matrix.isNonsingularExponent_iff Mᵀ).mp
        ((Matrix.isNonsingularExponent_transpose_iff M).mpr hM) hdet0
    have hsupp_eq : (invertiblePoly K Mᵀ).support =
        Finset.univ.image (fun i : Fin n ↦ Finsupp.equivFunOnFinite.symm (Mᵀ i)) := by
      ext s
      rw [MvPolynomial.mem_support_iff, Finset.mem_image]
      have hinv : invertiblePoly K Mᵀ =
          ∑ i : Fin n, monomial (Finsupp.equivFunOnFinite.symm (Mᵀ i)) (1 : K) := by
        rw [invertiblePoly_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← monomialOfTuple_eq_prod, monomialOfTuple_def]
      rw [hinv, coeff_sum]
      simp_rw [coeff_monomial]
      constructor
      · intro hsum
        by_contra hnone
        exact hsum (Finset.sum_eq_zero fun i _ ↦
          ite_eq_right_iff.mpr fun hi ↦ False.elim (hnone ⟨i, Finset.mem_univ i, hi⟩))
      · rintro ⟨i₀, _, rfl⟩
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hne
          exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hne (hinj heq))
        · intro hi₀; exact False.elim (hi₀ (Finset.mem_univ i₀))
    have hcard_ge : 2 ≤ (invertiblePoly K Mᵀ).support.card := by
      rw [hsupp_eq, Finset.card_image_of_injective _ hinj, Finset.card_fin]
      exact hn
    have hcard_le : (invertiblePoly K Mᵀ).support.card ≤ 1 := by
      rw [hQ, mul_comm, ← smul_eq_C_mul, ← pow_one (X j : MvPolynomial (Fin n) K),
        X_pow_eq_monomial, smul_monomial, smul_eq_mul, mul_one]
      exact Finset.card_le_card MvPolynomial.support_monomial_subset |>.trans_eq
        (Finset.card_singleton _)
    omega

/-- Density of the principal torus chart `torusChartOpen` in `weightedHypersurface` when `2 ≤ n`,
`M` is nonsingular, and `invertiblePoly K Mᵀ` is irreducible (`main.tex:380-402`). -/
theorem dense_torusChartOpen_of_irreducible (K : Type u) [Field K] {G : Type*} [Group G] {n : ℕ}
    [NeZero n] (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℕ) (hM : M.IsNonsingularExponent)
    (hMT : Mᵀ.HasPositiveRationalWeights)
    (hW : (invertiblePoly K Mᵀ).IsWeightedHomogeneous (Mᵀ).clearedWeight (Mᵀ).clearedWeightDegree)
    (hirr : Irreducible (invertiblePoly K Mᵀ)) (χ : G →* (Fin n → Kˣ))
    (hχ : ∀ g : G, diagPolyAlgEquiv (χ g) (invertiblePoly K Mᵀ) = invertiblePoly K Mᵀ) :
    let hw := fun i : Fin n ↦ hMT.clearedWeight_pos i
    Dense ((torusChartOpen K hw (invertiblePoly K Mᵀ) hW χ hχ).1 :
      Set (weightedHypersurface K (Mᵀ).clearedWeight (invertiblePoly K Mᵀ) hW)) := by
  intro hw
  let w := (Mᵀ).clearedWeight
  let A_W := (weightedHypersurfaceIdeal K w (invertiblePoly K Mᵀ) hW).quotientGrading
  let W' := uliftPolyAlgEquiv K n (invertiblePoly K Mᵀ)
  have hirr' : Irreducible W' :=
    (MulEquiv.irreducible_iff (uliftPolyAlgEquiv K n).toRingEquiv.toMulEquiv).mpr hirr
  have hprime' : Prime W' := hirr'.prime
  have hndvd_X : ∀ j : Fin n, ¬ W' ∣ (X (ULift.up j) : MvPolynomial (ULift.{u} (Fin n)) K) := by
    intro j hdvd
    rcases hdvd with ⟨Q, hQ⟩
    have hirrX : Irreducible (X (ULift.up j) : MvPolynomial (ULift.{u} (Fin n)) K) :=
      (MvPolynomial.prime_X (σ := ULift.{u} (Fin n)) (R := K) (i := ULift.up j)).irreducible
    rcases hirrX.isUnit_or_isUnit hQ with hW_u | hQ_u
    · exact hirr'.not_isUnit hW_u
    · obtain ⟨c, hc_u, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced (P := Q)).mp hQ_u
      have hXdvd : (X j : MvPolynomial (Fin n) K) ∣ invertiblePoly K Mᵀ := by
        refine ⟨C ((hc_u.unit⁻¹ : Kˣ) : K), ?_⟩
        apply (uliftPolyAlgEquiv K n).injective
        rw [map_mul, uliftPolyAlgEquiv_X, ← algebraMap_eq, AlgEquiv.commutes, algebraMap_eq]
        change W' = X (ULift.up j) * C ((hc_u.unit⁻¹ : Kˣ) : K)
        have hinv : c * ((hc_u.unit⁻¹ : Kˣ) : K) = 1 := by
          simpa [IsUnit.unit_spec] using Units.mul_inv hc_u.unit
        rw [← mul_one W', ← map_one (C : K →+* _), ← hinv, map_mul, ← mul_assoc, ← hQ]
      exact not_X_dvd_invertiblePoly hn hM hirr j hXdvd
  have hndvd_prod : ¬ W' ∣ uliftPolyAlgEquiv K n (monomialOfTuple K fun _ : Fin n ↦ 1) := by
    rw [monomialOfTuple_eq_prod, map_prod]
    simp_rw [pow_one, uliftPolyAlgEquiv_X]
    rw [prime_dvd_finset_prod_iff hprime']
    rintro ⟨j, _, hj⟩
    exact hndvd_X j hj
  have hq_ne0 : coordProdQuotient K w (invertiblePoly K Mᵀ) hW ≠ 0 := by
    rw [coordProdQuotient_def, ne_eq, Ideal.Quotient.eq_zero_iff_mem,
      weightedHypersurfaceIdeal_toIdeal, Ideal.mem_span_singleton]
    exact hndvd_prod
  have hsum_pos : 0 < ∑ i : Fin n, w i :=
    Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
  have h_irr_ne_bot : HomogeneousIdeal.irrelevant A_W ≠ ⊥ := by
    intro hbot
    apply hq_ne0
    have hmem := HomogeneousIdeal.mem_irrelevant_of_mem A_W hsum_pos
      (coordProdQuotient_mem_piece K w (invertiblePoly K Mᵀ) hW)
    rwa [hbot] at hmem
  have hI_prime : (weightedHypersurfaceIdeal K w (invertiblePoly K Mᵀ) hW).toIdeal.IsPrime := by
    rw [weightedHypersurfaceIdeal_toIdeal, Ideal.span_singleton_prime hirr'.ne_zero]
    exact hprime'
  have : IsDomain (MvPolynomial (ULift.{u} (Fin n)) K ⧸
      (weightedHypersurfaceIdeal K w (invertiblePoly K Mᵀ) hW).toIdeal) :=
    Ideal.Quotient.isDomain _
  have : IsIntegral (Proj A_W) := Proj.isIntegral_of_isDomain A_W h_irr_ne_bot
  have : IrreducibleSpace (weightedHypersurface K w (invertiblePoly K Mᵀ) hW) :=
    AlgebraicGeometry.irreducibleSpace_of_isIntegral (Proj A_W)
  have hne : ((torusChartOpen K hw (invertiblePoly K Mᵀ) hW χ hχ).1 :
      Set (weightedHypersurface K w (invertiblePoly K Mᵀ) hW)).Nonempty := by
    let q := coordProdQuotient K w (invertiblePoly K Mᵀ) hW
    have hnt : Nontrivial (HomogeneousLocalization.Away A_W q) := by
      refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
      have hval := congrArg HomogeneousLocalization.val h01
      rw [HomogeneousLocalization.val_zero, HomogeneousLocalization.val_one,
        ← Localization.mk_zero (1 : Submonoid.powers q), ← Localization.mk_one,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
      obtain ⟨⟨_, k, rfl⟩, hk⟩ := hval
      simp only [mul_zero, OneMemClass.coe_one, mul_one] at hk
      exact hq_ne0 (eq_zero_of_pow_eq_zero hk.symm)
    obtain ⟨M_id, hM_id⟩ := Ideal.exists_maximal (HomogeneousLocalization.Away A_W q)
    let p : Spec ↧(HomogeneousLocalization.Away A_W q) := ⟨M_id, hM_id.isPrime⟩
    let iso := Proj.basicOpenIsoSpec A_W q (coordProdQuotient_mem_piece K w _ hW) hsum_pos
    let x := iso.inv.base p
    refine ⟨x.1, ?_⟩
    rw [torusChartOpen_fst]
    exact x.2
  exact (torusChartOpen K hw (invertiblePoly K Mᵀ) hW χ hχ).1.isOpen.dense hne

/-- Main theorem of Section 3 (`main.tex:333-401`): two Calabi--Yau orbifolds arising from
strict Calabi--Yau exponent matrices $M_1, M_2$ with the same rational weights, shared admissible
phase group $G$, irreducible dual invertible polynomials, and Krawitz dual groups of invertible
order are birational (`Scheme.Birational`). -/
theorem birational_calabiYauOrbifold_bhkMultipleMirrors (K : Type u) [Field K] {n : ℕ}
    [NeZero n] (hn : 2 ≤ n) (M₁ M₂ : Matrix (Fin n) (Fin n) ℕ)
    (hM₁ : M₁.IsStrictCalabiYauExponent) (hM₂ : M₂.IsStrictCalabiYauExponent)
    (hM₁T : M₁ᵀ.HasPositiveRationalWeights) (hM₂T : M₂ᵀ.HasPositiveRationalWeights)
    (hq : M₁.rationalWeight = M₂.rationalWeight)
    (hW₁ : (invertiblePoly K M₁ᵀ).IsWeightedHomogeneous
      (M₁ᵀ).clearedWeight (M₁ᵀ).clearedWeightDegree)
    (hW₂ : (invertiblePoly K M₂ᵀ).IsWeightedHomogeneous
      (M₂ᵀ).clearedWeight (M₂ᵀ).clearedWeightDegree)
    (hirr₁ : Irreducible (invertiblePoly K M₁ᵀ))
    (hirr₂ : Irreducible (invertiblePoly K M₂ᵀ))
    (G : AddSubgroup (Fin n → AddCircle (1 : ℚ)))
    (hG₁ : IsAdmissiblePhaseGroup M₁ G) (hG₂ : IsAdmissiblePhaseGroup M₂ G)
    (ε : AddChar (AddCircle (1 : ℚ)) Kˣ) (hε : Function.Injective ε)
    (hcard₁ : IsUnit (Nat.card (krawitzDualGroup M₁ G) : K))
    (hcard₂ : IsUnit (Nat.card (krawitzDualGroup M₂ G) : K)) :
    let hns₁ := ((Matrix.isStrictCalabiYauExponent_iff M₁).mp hM₁).1
    let hns₂ := ((Matrix.isStrictCalabiYauExponent_iff M₂).mp hM₂).1
    let _ : Finite (Multiplicative (krawitzDualGroup M₁ G)) := finite_krawitzDualGroup hns₁ G
    let _ : Finite (Multiplicative (krawitzDualGroup M₂ G)) := finite_krawitzDualGroup hns₂ G
    let χ₁ := krawitzDualDiagHom M₁ G ε
    let χ₂ := krawitzDualDiagHom M₂ G ε
    let hχ₁ : ∀ g, diagPolyAlgEquiv (χ₁ g) (invertiblePoly K M₁ᵀ) = invertiblePoly K M₁ᵀ :=
      krawitzDualDiagHom_mem_W hM₁T hG₁ ε
    let hχ₂ : ∀ g, diagPolyAlgEquiv (χ₂ g) (invertiblePoly K M₂ᵀ) = invertiblePoly K M₂ᵀ :=
      krawitzDualDiagHom_mem_W hM₂T hG₂ ε
    Scheme.Birational
      (calabiYauOrbifold K (M₁ᵀ).clearedWeight (invertiblePoly K M₁ᵀ) hW₁ χ₁ hχ₁)
      (calabiYauOrbifold K (M₂ᵀ).clearedWeight (invertiblePoly K M₂ᵀ) hW₂ χ₂ hχ₂) := by
  intro hns₁ hns₂ _ _ χ₁ χ₂ hχ₁ hχ₂
  have hdense₁ := dense_torusChartOpen_of_irreducible K hn M₁ hns₁ hM₁T hW₁ hirr₁ χ₁ hχ₁
  have hdense₂ := dense_torusChartOpen_of_irreducible K hn M₂ hns₂ hM₂T hW₂ hirr₂ χ₂ hχ₂
  exact birational_calabiYauOrbifold_of_dense_torusChart K
    (fun i ↦ hM₁T.clearedWeight_pos i) (fun i ↦ hM₂T.clearedWeight_pos i)
    hW₁ hW₂ χ₁ χ₂ hχ₁ hχ₂ hdense₁ hdense₂
    ⟨mirrorTorusInvariantRingEquiv K M₁ M₂ hM₁ hM₂ hM₁T hM₂T hq hW₁ hW₂ G hG₁ hG₂
      ε hε hcard₁ hcard₂⟩

end TorusChartDensityAndBirationality

section ComplexWitness

/-- Canonical faithful complex character $r \bmod \mathbb{Z} \mapsto e^{2\pi i r} \in
\mathbb{C}^\times$ on `AddCircle (1 : ℚ)`. -/
noncomputable def complexCircleAddChar : AddChar (AddCircle (1 : ℚ)) ℂˣ where
  toFun x := Units.mk0 (TauCeti.expCircle x) (by
    intro hx0
    have hnorm := TauCeti.norm_expCircle x
    rw [hx0, norm_zero] at hnorm
    norm_num at hnorm)
  map_zero_eq_one' := Units.ext (TauCeti.expCircle.map_zero_eq_one)
  map_add_eq_mul' x y := Units.ext (TauCeti.expCircle.map_add_eq_mul x y)

/-- Injectivity of `complexCircleAddChar`. -/
theorem injective_complexCircleAddChar : Function.Injective complexCircleAddChar := by
  rw [AddChar.injective_iff]
  intro x hx
  exact TauCeti.expCircle_eq_one_iff.mp (congrArg (Units.val : ℂˣ → ℂ) hx)

/-- Concrete Section 5 specialization of `mirrorTorusInvariantRingEquiv` over `ℂ` for the
Chain--Loop pair `(chainMatrix1, loopMatrix1)` with shared Gorenstein phase subgroup. -/
theorem ex1_mirror_torusInvariantRingEquiv :
    let hcy := chainMatrix1_and_loopMatrix1_calabiYau
    let hM₁ := hcy.1
    let hM₂ := hcy.2.1
    let hM₁T := chainMatrix1_transpose_clearedWeight.1
    let hM₂T := loopMatrix1_transpose_clearedWeight.1
    let hW₁ := hM₁T.isWeightedHomogeneous_invertiblePoly ℂ
    let hW₂ := hM₂T.isWeightedHomogeneous_invertiblePoly ℂ
    let G := AddSubgroup.zmultiples (fun j : Fin 5 ↦
      (QuotientAddGroup.mk (chainMatrix1.rationalWeight j) : AddCircle (1 : ℚ)))
    let hG₁ : IsAdmissiblePhaseGroup chainMatrix1 G :=
      isAdmissiblePhaseGroup_gorensteinSubgroup hM₁
    let hG₂ : IsAdmissiblePhaseGroup loopMatrix1 G := by
      dsimp [G]
      rw [hcy.2.2.2.2]
      exact isAdmissiblePhaseGroup_gorensteinSubgroup hM₂
    let χ₁ := krawitzDualDiagHom chainMatrix1 G complexCircleAddChar
    let χ₂ := krawitzDualDiagHom loopMatrix1 G complexCircleAddChar
    let hχ₁ : ∀ g, diagPolyAlgEquiv (χ₁ g) (invertiblePoly ℂ chainMatrix1ᵀ) =
        invertiblePoly ℂ chainMatrix1ᵀ :=
      krawitzDualDiagHom_mem_W hM₁T hG₁ complexCircleAddChar
    let hχ₂ : ∀ g, diagPolyAlgEquiv (χ₂ g) (invertiblePoly ℂ loopMatrix1ᵀ) =
        invertiblePoly ℂ loopMatrix1ᵀ :=
      krawitzDualDiagHom_mem_W hM₂T hG₂ complexCircleAddChar
    let U₁ := torusChartOpen ℂ (fun i ↦ hM₁T.clearedWeight_pos i)
      (invertiblePoly ℂ chainMatrix1ᵀ) hW₁ χ₁ hχ₁
    let U₂ := torusChartOpen ℂ (fun i ↦ hM₂T.clearedWeight_pos i)
      (invertiblePoly ℂ loopMatrix1ᵀ) hW₂ χ₂ hχ₂
    let := Scheme.sectionsMulSemiringAction (diagHypersurfaceAction ℂ _ _ hW₁ χ₁ hχ₁) U₁.2.2
    let := Scheme.sectionsMulSemiringAction (diagHypersurfaceAction ℂ _ _ hW₂ χ₂ hχ₂) U₂.2.2
    Nonempty (FixedPoints.subring Γ(_, U₁.1)
        (Multiplicative (krawitzDualGroup chainMatrix1 G)) ≃+*
      FixedPoints.subring Γ(_, U₂.1)
        (Multiplicative (krawitzDualGroup loopMatrix1 G))) := by
  intro hcy hM₁ hM₂ hM₁T hM₂T hW₁ hW₂ G hG₁ hG₂ χ₁ χ₂ hχ₁ hχ₂ U₁ U₂
  have hns₁ := ((Matrix.isStrictCalabiYauExponent_iff chainMatrix1).mp hM₁).1
  have hns₂ := ((Matrix.isStrictCalabiYauExponent_iff loopMatrix1).mp hM₂).1
  have : Finite (krawitzDualGroup chainMatrix1 G) :=
    @Finite.of_equiv _ _ (finite_krawitzDualGroup hns₁ G) Multiplicative.toAdd
  have : Finite (krawitzDualGroup loopMatrix1 G) :=
    @Finite.of_equiv _ _ (finite_krawitzDualGroup hns₂ G) Multiplicative.toAdd
  have hcard₁ : IsUnit (Nat.card (krawitzDualGroup chainMatrix1 G) : ℂ) :=
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit
  have hcard₂ : IsUnit (Nat.card (krawitzDualGroup loopMatrix1 G) : ℂ) :=
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit
  exact ⟨mirrorTorusInvariantRingEquiv ℂ chainMatrix1 loopMatrix1 hM₁ hM₂ hM₁T hM₂T
    hcy.2.2.2.2 hW₁ hW₂ G hG₁ hG₂ complexCircleAddChar injective_complexCircleAddChar
    hcard₁ hcard₂⟩

end ComplexWitness

end Papers.arxiv_2306_06667
