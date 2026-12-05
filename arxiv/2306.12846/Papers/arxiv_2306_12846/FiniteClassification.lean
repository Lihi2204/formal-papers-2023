module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongsheng Hu, "Reflection Representations
   of Coxeter Groups and Homology of Coxeter Graphs", arXiv:2306.12846v2,
   https://arxiv.org/abs/2306.12846v2, DOI: https://doi.org/10.1007/s10468-023-10242-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12846.FiniteGGR
public import PaperLib.RepresentationTheory.Rep.EquivariantEndomorphism
public import PaperLib.Combinatorics.SimpleGraph.IntegralHomology

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.GroupTheory.Coxeter.Graph

/-!
# Classification of Complex Generalized Geometric Representations

This module formalizes Subsection 3.3 of Hongsheng Hu, *"Reflection Representations of Coxeter
Groups and Homology of Coxeter Graphs"* (`arXiv:2306.12846`), assuming finite Coxeter matrix
entries `M r t ≠ 0` (`m_{rt} < ∞`):

* Isomorphism classes `GGRIsoClass cs` of generalized geometric representations on `B →₀ ℂ` and
  the canonical bridge `toGGRIsoClass` from any generalized geometric representation on an
  arbitrary complex vector space.
* **Lemma 3.8** (`ggrRep_equiv_angle_eq`) and **Lemma 3.9** (`ggrRep_equiv_assocChar_eq`):
  invariance of the angle datum `FiniteGGRAngle` and the homology character `assocChar` under
  representation equivalence.
* **Lemma 3.10** (`exists_ggrCoeff_of_angle_char`) and **Lemma 3.11**
  (`ggrRepEquivOfAssocCharEq`): surjectivity and injectivity of the map to `H₁(G̃)`-characters via
  cocycle realization and diagonal gauge equivalences.
* **Theorem 3.13** (`ggrClassificationEquiv` and `ggrRep_equiv_iff`): explicit bijection between
  `GGRIsoClass cs` and pairs `(ang, χ)` where `ang : FiniteGGRAngle M` and
  `χ : Multiplicative ang.assocGraph.FirstHomology →* ℂˣ`.
* **Example 3.15** (`stdGeomRepEquivGgrRep`): identification of `stdGeomRep cs` with
  `(oneAngle M hm, 1)`.
* **Example 3.16** (`affineACoxeterMatrix`, `affineAGGRIsoClassEquiv`): parameterization of
  generalized geometric representations of affine type `Ã_n` (`n ≥ 2`) by `ℂˣ`.
* **Corollary 3.17** (`ggrEndSubalgebraEquiv`, `isOfRealType_ggrRep_of_connected`): algebra
  isomorphism `End_W(V) ≃ₐ[ℂ] (c.assocGraph.ConnectedComponent → ℂ)` and scalar-endomorphism
  property (`Representation.IsOfRealType`) when `c.assocGraph` is connected.

All proofs use standard Lean axioms. (Remark 3.14 over `ℝ` is formalized in
`Papers.arxiv-2306.12846.FiniteClassificationReal`.)
-/

public section

namespace Papers.arxiv_2306_12846

/-! ### Isomorphism Classes `GGRIsoClass` and Arbitrary-Carrier Bridge -/

section IsoClasses

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Setoid of representation equivalence on generalized geometric representations on `B →₀ ℂ`. -/
@[expose] def ggrIsoClassSetoid :
    Setoid {ρ : Representation ℂ W (B →₀ ℂ) // IsGeneralizedGeometricRep cs ρ} where
  r ρ₁ ρ₂ := Nonempty (ρ₁.1.Equiv ρ₂.1)
  iseqv :=
    { refl := fun _ ↦ ⟨Representation.Equiv.refl _⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Isomorphism classes of generalized geometric representations of `(W, S)` on `B →₀ ℂ`. -/
@[expose] def GGRIsoClass : Type _ :=
  Quotient (ggrIsoClassSetoid cs)

/-- Canonical class in `GGRIsoClass cs` of a generalized geometric representation on `B →₀ ℂ`. -/
def GGRIsoClass.mk (ρ : Representation ℂ W (B →₀ ℂ))
    (hρ : IsGeneralizedGeometricRep cs ρ) : GGRIsoClass cs :=
  Quotient.mk (ggrIsoClassSetoid cs) ⟨ρ, hρ⟩

theorem GGRIsoClass.mk_eq_iff {ρ₁ ρ₂ : Representation ℂ W (B →₀ ℂ)}
    (h₁ : IsGeneralizedGeometricRep cs ρ₁) (h₂ : IsGeneralizedGeometricRep cs ρ₂) :
    GGRIsoClass.mk cs ρ₁ h₁ = GGRIsoClass.mk cs ρ₂ h₂ ↔ Nonempty (ρ₁.Equiv ρ₂) :=
  Quotient.eq (r := ggrIsoClassSetoid cs)

/-- Isomorphism class in `GGRIsoClass cs` determined by `c : FiniteGGRCoeff M`. -/
noncomputable def ggrRepIsoClass (c : FiniteGGRCoeff M) : GGRIsoClass cs :=
  GGRIsoClass.mk cs (ggrRep cs c) (isGeneralizedGeometricRep_ggrRep cs c)

private noncomputable def repOfLinearEquiv {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ W V) (e : V ≃ₗ[ℂ] (B →₀ ℂ)) : Representation ℂ W (B →₀ ℂ) where
  toFun w := e.toLinearMap ∘ₗ ρ w ∘ₗ e.symm.toLinearMap
  map_one' := by ext x; simp
  map_mul' w₁ w₂ := by
    ext x
    simp only [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]

private noncomputable def equivRepOfLinearEquiv {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ W V) (e : V ≃ₗ[ℂ] (B →₀ ℂ)) :
    ρ.Equiv (repOfLinearEquiv ρ e) :=
  Representation.Equiv.mk e fun w ↦ by
    ext x
    simp [repOfLinearEquiv]

/-- Canonical map sending any generalized geometric representation `(V, ρ)` to its isomorphism
class in `GGRIsoClass cs`. -/
noncomputable def toGGRIsoClass {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ W V} (hρ : IsGeneralizedGeometricRep cs ρ) : GGRIsoClass cs :=
  let b := (isGeneralizedGeometricRep_iff.mp hρ).choose
  let e := equivRepOfLinearEquiv ρ b.repr
  GGRIsoClass.mk cs (repOfLinearEquiv ρ b.repr) (hρ.of_equiv e)

theorem toGGRIsoClass_eq_iff {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] {ρ₁ : Representation ℂ W V₁}
    {ρ₂ : Representation ℂ W V₂} (h₁ : IsGeneralizedGeometricRep cs ρ₁)
    (h₂ : IsGeneralizedGeometricRep cs ρ₂) :
    toGGRIsoClass cs h₁ = toGGRIsoClass cs h₂ ↔ Nonempty (ρ₁.Equiv ρ₂) := by
  dsimp only [toGGRIsoClass]
  rw [GGRIsoClass.mk_eq_iff]
  let b₁ := (isGeneralizedGeometricRep_iff.mp h₁).choose
  let b₂ := (isGeneralizedGeometricRep_iff.mp h₂).choose
  let e₁ := equivRepOfLinearEquiv ρ₁ b₁.repr
  let e₂ := equivRepOfLinearEquiv ρ₂ b₂.repr
  exact ⟨fun ⟨f⟩ ↦ ⟨e₁.trans (f.trans e₂.symm)⟩, fun ⟨f⟩ ↦ ⟨e₁.symm.trans (f.trans e₂)⟩⟩

@[simp]
theorem toGGRIsoClass_mk {ρ : Representation ℂ W (B →₀ ℂ)}
    (hρ : IsGeneralizedGeometricRep cs ρ) :
    toGGRIsoClass cs hρ = GGRIsoClass.mk cs ρ hρ := by
  dsimp only [toGGRIsoClass]
  rw [GGRIsoClass.mk_eq_iff]
  let b := (isGeneralizedGeometricRep_iff.mp hρ).choose
  exact ⟨(equivRepOfLinearEquiv ρ b.repr).symm⟩

theorem toGGRIsoClass_ggrRep (c : FiniteGGRCoeff M) :
    toGGRIsoClass cs (isGeneralizedGeometricRep_ggrRep cs c) = ggrRepIsoClass cs c :=
  toGGRIsoClass_mk cs (isGeneralizedGeometricRep_ggrRep cs c)

theorem exists_ggrCoeff_toGGRIsoClass_eq (hm : ∀ r t, M r t ≠ 0) {V : Type*} [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ W V} (hρ : IsGeneralizedGeometricRep cs ρ) :
    ∃ c : FiniteGGRCoeff M, toGGRIsoClass cs hρ = ggrRepIsoClass cs c := by
  obtain ⟨c, hc⟩ := exists_ggrCoeff_equiv_of_isGeneralizedGeometricRep cs hm hρ
  exact ⟨c, by rw [← toGGRIsoClass_ggrRep, toGGRIsoClass_eq_iff]; exact hc⟩

end IsoClasses

/-! ### Diagonal Action of Intertwiners, Lemma 3.8, and Lemma 3.9 -/

section Uniqueness

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma intertwining_single_eq_smul {c₁ c₂ : FiniteGGRCoeff M}
    (φ : (ggrRep cs c₁).IntertwiningMap (ggrRep cs c₂)) (s : B) :
    φ (Finsupp.single s 1) = (φ (Finsupp.single s 1) s) • Finsupp.single s 1 := by
  have hact : ggrRep cs c₂ (cs.simple s) (φ (Finsupp.single s 1)) =
      -(φ (Finsupp.single s 1)) := by
    have h1 := LinearMap.congr_fun (φ.isIntertwining' (cs.simple s)) (Finsupp.single s 1)
    simp only [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap,
      ggrRep_simple_single_self, map_neg] at h1
    exact h1.symm
  have hmem : φ (Finsupp.single s 1) ∈ Submodule.span ℂ {Finsupp.single s (1 : ℂ)} := by
    have hs := (isReflectionAt_ggrRep_simple cs c₂ s).sub_apply_mem_span (φ (Finsupp.single s 1))
    rw [hact, sub_neg_eq_add, ← two_smul ℂ _] at hs
    simpa using (Submodule.span ℂ {Finsupp.single s (1 : ℂ)}).smul_mem (2⁻¹ : ℂ) hs
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp hmem
  have heval := congrArg (fun f : B →₀ ℂ ↦ f s) hμ
  simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at heval
  exact hμ.symm.trans (by rw [heval])

private lemma equiv_single_coeff_ne_zero {c₁ c₂ : FiniteGGRCoeff M}
    (e : (ggrRep cs c₁).Equiv (ggrRep cs c₂)) (s : B) :
    e (Finsupp.single s 1) s ≠ 0 := by
  intro hz
  have hs := intertwining_single_eq_smul cs e.toIntertwiningMap s
  change e (Finsupp.single s 1) = (e (Finsupp.single s 1) s) • Finsupp.single s 1 at hs
  rw [hz, zero_smul] at hs
  have h0 : (Finsupp.single s (1 : ℂ) : B →₀ ℂ) = 0 := e.injective (hs.trans (map_zero e).symm)
  simpa using congrArg (fun f : B →₀ ℂ ↦ f s) h0

private noncomputable def pairIntertwiningMap {c₁ c₂ : FiniteGGRCoeff M}
    (φ : (ggrRep cs c₁).IntertwiningMap (ggrRep cs c₂)) (r t : B) :
    (pairSubrepresentation cs (ggrRep cs c₁) (isReflectionAt_ggrRep_simple cs c₁ r)
        (isReflectionAt_ggrRep_simple cs c₁ t)).toRepresentation.IntertwiningMap
      (pairSubrepresentation cs (ggrRep cs c₂) (isReflectionAt_ggrRep_simple cs c₂ r)
        (isReflectionAt_ggrRep_simple cs c₂ t)).toRepresentation :=
  let P₁ := pairSubrepresentation cs (ggrRep cs c₁) (isReflectionAt_ggrRep_simple cs c₁ r)
    (isReflectionAt_ggrRep_simple cs c₁ t)
  let P₂ := pairSubrepresentation cs (ggrRep cs c₂) (isReflectionAt_ggrRep_simple cs c₂ r)
    (isReflectionAt_ggrRep_simple cs c₂ t)
  have hmem : ∀ x ∈ P₁.toSubmodule, φ x ∈ P₂.toSubmodule := fun x hx ↦ by
    dsimp only [P₁, P₂] at hx ⊢
    rw [pairSubrepresentation_toSubmodule] at hx ⊢
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    rw [map_add, map_smul, map_smul]
    rw [intertwining_single_eq_smul cs φ r, intertwining_single_eq_smul cs φ t]
    rw [smul_smul, smul_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  { toLinearMap := φ.toLinearMap.restrict hmem
    isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ Subtype.ext <| by
      simpa [Subrepresentation.toRepresentation_apply] using
        LinearMap.congr_fun (φ.isIntertwining' (dihedralPairHom cs r t g)) x.1 }

private noncomputable def pairEquivOfEquiv {c₁ c₂ : FiniteGGRCoeff M}
    (e : (ggrRep cs c₁).Equiv (ggrRep cs c₂)) (r t : B) :
    (pairSubrepresentation cs (ggrRep cs c₁) (isReflectionAt_ggrRep_simple cs c₁ r)
        (isReflectionAt_ggrRep_simple cs c₁ t)).toRepresentation.Equiv
      (pairSubrepresentation cs (ggrRep cs c₂) (isReflectionAt_ggrRep_simple cs c₂ r)
        (isReflectionAt_ggrRep_simple cs c₂ t)).toRepresentation :=
  let f := pairIntertwiningMap cs e.toIntertwiningMap r t
  let g := pairIntertwiningMap cs e.symm.toIntertwiningMap r t
  Representation.Equiv.mk
    (LinearEquiv.ofLinearMap f.toLinearMap g.toLinearMap
      (LinearMap.ext fun x ↦ Subtype.ext (e.apply_symm_apply x.1))
      (LinearMap.ext fun x ↦ Subtype.ext (e.symm_apply_apply x.1)))
    fun y ↦ LinearMap.ext fun x ↦ Subtype.ext <|
      Subtype.ext_iff.mp (LinearMap.congr_fun (f.isIntertwining' y) x)

/-- **Lemma 3.8**: Equivalent generalized geometric representations `ggrRep cs c₁` and
`ggrRep cs c₂` have the same angle parameters `c₁.toFiniteGGRAngle = c₂.toFiniteGGRAngle`. -/
theorem ggrRep_equiv_angle_eq {c₁ c₂ : FiniteGGRCoeff M}
    (e : (ggrRep cs c₁).Equiv (ggrRep cs c₂)) :
    c₁.toFiniteGGRAngle = c₂.toFiniteGGRAngle := by
  rw [FiniteGGRAngle.ext_iff']
  intro r t
  by_cases hrt : r = t
  · subst hrt; simp
  · have ePair := pairEquivOfEquiv cs e r t
    have eRho : (rhoK (M r t) (c₁.k r t) (c₁.one_le hrt) (c₁.two_mul_le hrt)).Equiv
        (rhoK (M r t) (c₂.k r t) (c₂.one_le hrt) (c₂.two_mul_le hrt)) :=
      (rhoKEquivGgrPair cs c₁ hrt).trans (ePair.trans (rhoKEquivGgrPair cs c₂ hrt).symm)
    exact (rhoK_equiv_rhoK_iff (c₁.one_le hrt) (c₁.two_mul_le hrt)
      (c₂.one_le hrt) (c₂.two_mul_le hrt)).mp ⟨eRho⟩

private lemma intertwining_adj_coeff_eq {ang : FiniteGGRAngle M} {a₁ a₂ : B → B → ℂˣ}
    {ha₁ : ∀ r, a₁ r r = 1} {ha₂ : ∀ r, a₂ r r = 1}
    (φ : (ggrRep cs ⟨ang, a₁, ha₁⟩).IntertwiningMap (ggrRep cs ⟨ang, a₂, ha₂⟩))
    {r t : B} (hadj : ang.assocGraph.Adj r t) :
    (φ (Finsupp.single r 1) r) * (a₁ r t : ℂ) * (a₂ r t : ℂ)⁻¹ =
      (φ (Finsupp.single t 1) t) * (a₁ t r : ℂ) * (a₂ t r : ℂ)⁻¹ := by
  let c₁ : FiniteGGRCoeff M := ⟨ang, a₁, ha₁⟩
  let c₂ : FiniteGGRCoeff M := ⟨ang, a₂, ha₂⟩
  have hrt : r ≠ t := (ang.assocGraph_adj_iff.mp hadj).1
  have h2k : 2 * ang.k r t < M r t := (ang.assocGraph_adj_iff.mp hadj).2
  let ψ₁ := rhoKEquivGgrPair cs c₁ hrt
  let ψ₂ := rhoKEquivGgrPair cs c₂ hrt
  let Φ : (rhoK (M r t) (ang.k r t) (ang.one_le hrt) (ang.two_mul_le hrt)).IntertwiningMap
      (rhoK (M r t) (ang.k r t) (ang.one_le hrt) (ang.two_mul_le hrt)) :=
    ψ₂.symm.toIntertwiningMap.comp ((pairIntertwiningMap cs φ r t).comp ψ₁.toIntertwiningMap)
  obtain ⟨μ, hμ⟩ := intertwiningMap_rhoK_eq_scalar (ang.one_le hrt) h2k Φ
  have hmemr : Finsupp.single r (1 : ℂ) ∈
      Submodule.span ℂ ({Finsupp.single r (1 : ℂ), Finsupp.single t 1} : Set (B →₀ ℂ)) :=
    Submodule.subset_span (by simp)
  have hmemt : Finsupp.single t (1 : ℂ) ∈
      Submodule.span ℂ ({Finsupp.single r (1 : ℂ), Finsupp.single t 1} : Set (B →₀ ℂ)) :=
    Submodule.subset_span (by simp)
  have hΦ0 : Φ (Pi.single 0 1) =
      (φ (Finsupp.single r 1) r * (a₁ r t : ℂ) * (a₂ r t : ℂ)⁻¹) • Pi.single 0 1 := by
    have hψ1 : (ψ₁ (Pi.single 0 1) : B →₀ ℂ) = (a₁ r t : ℂ) • Finsupp.single r 1 :=
      coe_rhoKEquivGgrPair_single_zero cs c₁ hrt
    have hpair : pairIntertwiningMap cs φ r t (ψ₁ (Pi.single 0 1)) =
        ((a₁ r t : ℂ) * φ (Finsupp.single r 1) r) • ⟨Finsupp.single r 1, hmemr⟩ := by
      apply Subtype.ext
      change φ (ψ₁ (Pi.single 0 1) : B →₀ ℂ) = _
      rw [hψ1, map_smul]
      conv_lhs => rw [intertwining_single_eq_smul cs φ r]
      rw [smul_smul, Submodule.coe_smul]
    change ψ₂.symm (pairIntertwiningMap cs φ r t (ψ₁ (Pi.single 0 1))) = _
    rw [hpair, map_smul, rhoKEquivGgrPair_symm_single_left cs c₂ hrt hmemr, smul_smul]
    congr 1; ring
  have hΦ1 : Φ (Pi.single 1 1) =
      (φ (Finsupp.single t 1) t * (a₁ t r : ℂ) * (a₂ t r : ℂ)⁻¹) • Pi.single 1 1 := by
    have hψ1 : (ψ₁ (Pi.single 1 1) : B →₀ ℂ) = (a₁ t r : ℂ) • Finsupp.single t 1 :=
      coe_rhoKEquivGgrPair_single_one cs c₁ hrt
    have hpair : pairIntertwiningMap cs φ r t (ψ₁ (Pi.single 1 1)) =
        ((a₁ t r : ℂ) * φ (Finsupp.single t 1) t) • ⟨Finsupp.single t 1, hmemt⟩ := by
      apply Subtype.ext
      change φ (ψ₁ (Pi.single 1 1) : B →₀ ℂ) = _
      rw [hψ1, map_smul]
      conv_lhs => rw [intertwining_single_eq_smul cs φ t]
      rw [smul_smul, Submodule.coe_smul]
    change ψ₂.symm (pairIntertwiningMap cs φ r t (ψ₁ (Pi.single 1 1))) = _
    rw [hpair, map_smul, rhoKEquivGgrPair_symm_single_right cs c₂ hrt hmemt, smul_smul]
    congr 1; ring
  have h0 : φ (Finsupp.single r 1) r * (a₁ r t : ℂ) * (a₂ r t : ℂ)⁻¹ = μ := by
    have h := congrFun ((hμ (Pi.single 0 1)).symm.trans hΦ0) 0
    simpa using h.symm
  have h1 : φ (Finsupp.single t 1) t * (a₁ t r : ℂ) * (a₂ t r : ℂ)⁻¹ = μ := by
    have h := congrFun ((hμ (Pi.single 1 1)).symm.trans hΦ1) 1
    simpa using h.symm
  exact h0.trans h1.symm

/-- **Lemma 3.9**: Equivalent generalized geometric representations with the same angle parameters
determine the same homology character `assocChar`. -/
theorem ggrRep_equiv_assocChar_eq {ang : FiniteGGRAngle M} {a₁ a₂ : B → B → ℂˣ}
    {ha₁ : ∀ r, a₁ r r = 1} {ha₂ : ∀ r, a₂ r r = 1}
    (e : (ggrRep cs ⟨ang, a₁, ha₁⟩).Equiv (ggrRep cs ⟨ang, a₂, ha₂⟩)) :
    (⟨ang, a₁, ha₁⟩ : FiniteGGRCoeff M).assocChar =
      (⟨ang, a₂, ha₂⟩ : FiniteGGRCoeff M).assocChar := by
  let c₁ : FiniteGGRCoeff M := ⟨ang, a₁, ha₁⟩
  let c₂ : FiniteGGRCoeff M := ⟨ang, a₂, ha₂⟩
  change c₁.assocOneCocycle.toHomologyChar = c₂.assocOneCocycle.toHomologyChar
  rw [SimpleGraph.OneCocycle.toHomologyChar_eq_iff_gauge]
  refine ⟨fun s ↦ Units.mk0 (e (Finsupp.single s 1) s) (equiv_single_coeff_ne_zero cs e s), ?_⟩
  intro d
  have hval := intertwining_adj_coeff_eq cs e.toIntertwiningMap d.adj
  have hu : Units.mk0 (e (Finsupp.single d.fst 1) d.fst) (equiv_single_coeff_ne_zero cs e d.fst) *
      a₁ d.fst d.snd * (a₂ d.fst d.snd)⁻¹ =
      Units.mk0 (e (Finsupp.single d.snd 1) d.snd) (equiv_single_coeff_ne_zero cs e d.snd) *
        a₁ d.snd d.fst * (a₂ d.snd d.fst)⁻¹ := by
    apply Units.val_inj.mp
    simpa using hval
  have hleft := congrArg (fun z : ℂˣ ↦ z * a₂ d.snd d.fst * (a₁ d.fst d.snd)⁻¹) hu
  simp only [FiniteGGRCoeff.assocOneCocycle_apply, c₁, c₂]
  calc Units.mk0 (e (Finsupp.single d.fst 1) d.fst) _ * (a₂ d.snd d.fst * (a₂ d.fst d.snd)⁻¹)
      = Units.mk0 (e (Finsupp.single d.fst 1) d.fst) _ * (a₂ d.snd d.fst * (a₂ d.fst d.snd)⁻¹) *
          (a₁ d.fst d.snd * (a₁ d.fst d.snd)⁻¹) := by rw [mul_inv_cancel, mul_one]
    _ = Units.mk0 (e (Finsupp.single d.fst 1) d.fst) _ * a₁ d.fst d.snd * (a₂ d.fst d.snd)⁻¹ *
          a₂ d.snd d.fst * (a₁ d.fst d.snd)⁻¹ := by ac_rfl
    _ = Units.mk0 (e (Finsupp.single d.snd 1) d.snd) _ * a₁ d.snd d.fst * (a₂ d.snd d.fst)⁻¹ *
          a₂ d.snd d.fst * (a₁ d.fst d.snd)⁻¹ := hleft
    _ = Units.mk0 (e (Finsupp.single d.snd 1) d.snd) _ * (a₁ d.snd d.fst * (a₁ d.fst d.snd)⁻¹) *
          ((a₂ d.snd d.fst)⁻¹ * a₂ d.snd d.fst) := by ac_rfl
    _ = Units.mk0 (e (Finsupp.single d.snd 1) d.snd) _ *
          (a₁ d.snd d.fst * (a₁ d.fst d.snd)⁻¹) := by rw [inv_mul_cancel, mul_one]

/-- Combined parameter invariance of **Lemmas 3.8 and 3.9** in the Sigma parameter space. -/
theorem ggrRep_equiv_sigma_eq {c₁ c₂ : FiniteGGRCoeff M}
    (e : (ggrRep cs c₁).Equiv (ggrRep cs c₂)) :
    (⟨c₁.toFiniteGGRAngle, c₁.assocChar⟩ :
        (ang : FiniteGGRAngle M) × (Multiplicative ang.assocGraph.FirstHomology →* ℂˣ)) =
      ⟨c₂.toFiniteGGRAngle, c₂.assocChar⟩ := by
  have hang : c₁.toFiniteGGRAngle = c₂.toFiniteGGRAngle := ggrRep_equiv_angle_eq cs e
  cases c₁ with | mk ang₁ a₁ ha₁ =>
  cases c₂ with | mk ang₂ a₂ ha₂ =>
  dsimp only at hang e
  subst hang
  exact Sigma.ext rfl (heq_of_eq (ggrRep_equiv_assocChar_eq cs e))

end Uniqueness

/-! ### Lemmas 3.10, 3.11, and Main Classification Theorem 3.13 -/

section Classification

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private noncomputable def diagLinearEquiv {R : Type*} [CommRing R] (f : B → Rˣ) :
    (B →₀ R) ≃ₗ[R] (B →₀ R) :=
  let toFun : (B →₀ R) →ₗ[R] (B →₀ R) :=
    Finsupp.linearCombination R fun s : B ↦ (f s : R) • Finsupp.single s 1
  let invFun : (B →₀ R) →ₗ[R] (B →₀ R) :=
    Finsupp.linearCombination R fun s : B ↦ (((f s)⁻¹ : Rˣ) : R) • Finsupp.single s 1
  have hleft : invFun.comp toFun = LinearMap.id := Finsupp.lhom_ext fun s r ↦ by
    simp only [LinearMap.comp_apply, LinearMap.id_apply, toFun, invFun,
      Finsupp.linearCombination_single, map_smul, smul_smul]
    simp [mul_assoc, Finsupp.smul_single]
  have hright : toFun.comp invFun = LinearMap.id := Finsupp.lhom_ext fun s r ↦ by
    simp only [LinearMap.comp_apply, LinearMap.id_apply, toFun, invFun,
      Finsupp.linearCombination_single, map_smul, smul_smul]
    simp [mul_assoc, Finsupp.smul_single]
  { toLinearMap := toFun
    invFun := invFun
    left_inv := fun v ↦ LinearMap.congr_fun hleft v
    right_inv := fun v ↦ LinearMap.congr_fun hright v }

private lemma diagLinearEquiv_single {R : Type*} [CommRing R] (f : B → Rˣ) (s : B) :
    diagLinearEquiv f (Finsupp.single s 1) = (f s : R) • Finsupp.single s 1 := by
  change (Finsupp.linearCombination R fun s ↦ (f s : R) • Finsupp.single s 1)
    (Finsupp.single s 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- **Lemma 3.10**: Every pair `(ang, χ)` of angle parameters and a homology character on
`ang.assocGraph` is realized by explicit GGR coefficients `(ang, a)`. -/
theorem exists_ggrCoeff_of_angle_char (ang : FiniteGGRAngle M)
    (χ : Multiplicative ang.assocGraph.FirstHomology →* ℂˣ) :
    ∃ (a : B → B → ℂˣ) (ha : ∀ r, a r r = 1),
      (⟨ang, a, ha⟩ : FiniteGGRCoeff M).assocChar = χ := by
  classical
  obtain ⟨w, hw⟩ :=
    SimpleGraph.OneCocycle.toHomologyChar_surjective (G := ang.assocGraph) (Γ := ℂˣ) χ
  let a : B → B → ℂˣ := fun r t ↦
    if h : ang.assocGraph.Adj r t ∧ WellOrderingRel t r then w ⟨(t, r), h.1.symm⟩ else 1
  have ha : ∀ r, a r r = 1 := fun r ↦ by
    have hirr : ¬ ang.assocGraph.Adj r r := SimpleGraph.irrefl (G := ang.assocGraph)
    simp only [a, hirr, false_and, ↓reduceDIte]
  refine ⟨a, ha, ?_⟩
  rw [← hw, FiniteGGRCoeff.assocChar_def]
  congr 1
  ext d
  rcases d with ⟨⟨r, t⟩, hadj⟩
  simp only [FiniteGGRCoeff.assocOneCocycle_apply]
  have hne : r ≠ t := hadj.ne
  rcases trichotomous_of WellOrderingRel r t with hrt | rfl | htr
  · have hnot : ¬ WellOrderingRel t r := asymm_of WellOrderingRel hrt
    have har : a r t = 1 := by
      dsimp only [a]; split_ifs with h
      · exact absurd h.2 hnot
      · rfl
    have hat : a t r = w ⟨(r, t), hadj⟩ := by
      dsimp only [a]; split_ifs with h
      · rfl
      · exact absurd ⟨hadj.symm, hrt⟩ h
    simp [har, hat]
  · exact absurd rfl hne
  · have hnot : ¬ WellOrderingRel r t := asymm_of WellOrderingRel htr
    have har : a r t = w ⟨(t, r), hadj.symm⟩ := by
      dsimp only [a]; split_ifs with h
      · rfl
      · exact absurd ⟨hadj, htr⟩ h
    have hat : a t r = 1 := by
      dsimp only [a]; split_ifs with h
      · exact absurd h.2 hnot
      · rfl
    have hsym : (⟨(t, r), hadj.symm⟩ : ang.assocGraph.Dart) =
        (⟨(r, t), hadj⟩ : ang.assocGraph.Dart).symm := rfl
    rw [har, hat, hsym, w.map_symm, one_mul, inv_inv]

/-- Sigma-type form of **Lemma 3.10**. -/
theorem exists_ggrCoeff_sigma_eq (ang : FiniteGGRAngle M)
    (χ : Multiplicative ang.assocGraph.FirstHomology →* ℂˣ) :
    ∃ c : FiniteGGRCoeff M,
      (⟨c.toFiniteGGRAngle, c.assocChar⟩ :
          (ang' : FiniteGGRAngle M) × (Multiplicative ang'.assocGraph.FirstHomology →* ℂˣ)) =
        ⟨ang, χ⟩ := by
  obtain ⟨a, ha, hχ⟩ := exists_ggrCoeff_of_angle_char ang χ
  exact ⟨⟨ang, a, ha⟩, Sigma.ext rfl (heq_of_eq hχ)⟩

/-- **Lemma 3.11**: Two GGR parameter tuples with the same angles and the same homology character
define equivalent generalized geometric representations via a diagonal basis rescaling. -/
noncomputable def ggrRepEquivOfAssocCharEq {ang : FiniteGGRAngle M} {a₁ a₂ : B → B → ℂˣ}
    {ha₁ : ∀ r, a₁ r r = 1} {ha₂ : ∀ r, a₂ r r = 1}
    (hχ : (⟨ang, a₁, ha₁⟩ : FiniteGGRCoeff M).assocChar =
      (⟨ang, a₂, ha₂⟩ : FiniteGGRCoeff M).assocChar) :
    (ggrRep cs ⟨ang, a₁, ha₁⟩).Equiv (ggrRep cs ⟨ang, a₂, ha₂⟩) := by
  let c₁ : FiniteGGRCoeff M := ⟨ang, a₁, ha₁⟩
  let c₂ : FiniteGGRCoeff M := ⟨ang, a₂, ha₂⟩
  have hgauge := (SimpleGraph.OneCocycle.toHomologyChar_eq_iff_gauge
    c₁.assocOneCocycle c₂.assocOneCocycle).mp hχ
  let f : B → ℂˣ := hgauge.choose
  have hf : ∀ d : ang.assocGraph.Dart,
      f d.fst * c₂.assocOneCocycle d = f d.snd * c₁.assocOneCocycle d := hgauge.choose_spec
  refine Representation.Equiv.mk (diagLinearEquiv f) fun w ↦ ?_
  refine cs.simple_induction
    (p := fun y ↦ (diagLinearEquiv f).toLinearMap ∘ₗ ggrRep cs c₁ y =
      ggrRep cs c₂ y ∘ₗ (diagLinearEquiv f).toLinearMap) w
    (fun r ↦ Finsupp.basisSingleOne.ext fun t ↦ ?_)
    (by simp [Module.End.one_eq_id])
    (fun w₁ w₂ h₁ h₂ ↦ by
      rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, h₁, LinearMap.comp_assoc, h₂, ← LinearMap.comp_assoc])
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.coe_basisSingleOne]
  by_cases hrt : r = t
  · subst hrt
    rw [diagLinearEquiv_single, ggrRep_simple_single_self, map_neg, diagLinearEquiv_single,
      map_smul, ggrRep_simple_single_self, smul_neg]
  · rw [ggrRep_simple_single_of_ne cs c₁ hrt, map_add, map_smul, diagLinearEquiv_single,
      diagLinearEquiv_single, map_smul, ggrRep_simple_single_of_ne cs c₂ hrt,
      smul_add, smul_smul, smul_smul]
    congr 2
    by_cases hadj : ang.assocGraph.Adj r t
    · have hd := congrArg Units.val (hf ⟨(r, t), hadj⟩)
      simp only [FiniteGGRCoeff.assocOneCocycle_apply, c₁, c₂, Units.val_mul,
        Units.val_inv_eq_inv_val] at hd
      have h10 : (a₁ r t : ℂ) ≠ 0 := Units.ne_zero _
      have h11 : (a₁ t r : ℂ) ≠ 0 := Units.ne_zero _
      have h20 : (a₂ r t : ℂ) ≠ 0 := Units.ne_zero _
      have h21 : (a₂ t r : ℂ) ≠ 0 := Units.ne_zero _
      have hc : (f r : ℂ) * ((a₁ r t : ℂ) / (a₁ t r : ℂ)) =
          (f t : ℂ) * ((a₂ r t : ℂ) / (a₂ t r : ℂ)) := by
        field_simp at hd ⊢
        linear_combination hd
      dsimp only [c₁, c₂]
      linear_combination 2 * (Real.cos ((ang.k r t : ℝ) * Real.pi / M r t) : ℂ) * hc
    · have h2le := ang.two_mul_le hrt
      have hnotlt : ¬ 2 * ang.k r t < M r t := fun hlt ↦
        hadj (ang.assocGraph_adj_iff.mpr ⟨hrt, hlt⟩)
      have h2eq : 2 * ang.k r t = M r t := by omega
      have hcos : Real.cos ((ang.k r t : ℝ) * Real.pi / M r t) = 0 := by
        have hm0 : (M r t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ang.matrix_ne_zero r t)
        have h2r : 2 * (ang.k r t : ℝ) = M r t := by exact_mod_cast h2eq
        have hang : (ang.k r t : ℝ) * Real.pi / M r t = Real.pi / 2 := by field_simp; linarith
        rw [hang, Real.cos_pi_div_two]
      dsimp only [c₁, c₂]
      rw [hcos, Complex.ofReal_zero]
      ring

/-- Unbundled equivalence characterization for `ggrRep cs c₁` and `ggrRep cs c₂`. -/
theorem ggrRep_equiv_iff {c₁ c₂ : FiniteGGRCoeff M} :
    Nonempty ((ggrRep cs c₁).Equiv (ggrRep cs c₂)) ↔
      (⟨c₁.toFiniteGGRAngle, c₁.assocChar⟩ :
          (ang : FiniteGGRAngle M) × (Multiplicative ang.assocGraph.FirstHomology →* ℂˣ)) =
        ⟨c₂.toFiniteGGRAngle, c₂.assocChar⟩ := by
  refine ⟨fun ⟨e⟩ ↦ ggrRep_equiv_sigma_eq cs e, fun h ↦ ?_⟩
  cases c₁ with | mk ang₁ a₁ ha₁ =>
  cases c₂ with | mk ang₂ a₂ ha₂ =>
  have hang : ang₁ = ang₂ := congrArg Sigma.fst h
  subst hang
  have hχ : (⟨ang₁, a₁, ha₁⟩ : FiniteGGRCoeff M).assocChar =
      (⟨ang₁, a₂, ha₂⟩ : FiniteGGRCoeff M).assocChar :=
    eq_of_heq ((Sigma.ext_iff.mp h).2)
  exact ⟨ggrRepEquivOfAssocCharEq cs hχ⟩

/-- **Theorem 3.13**: Explicit bijection between isomorphism classes of generalized geometric
representations `GGRIsoClass cs` and pairs `(ang, χ)` of angle data and homology characters on
`ang.assocGraph`. -/
noncomputable def ggrClassificationEquiv (hm : ∀ r t, M r t ≠ 0) :
    GGRIsoClass cs ≃
      (ang : FiniteGGRAngle M) × (Multiplicative ang.assocGraph.FirstHomology →* ℂˣ) where
  toFun := Quotient.lift
    (fun ρ ↦
      let c := (exists_ggrCoeff_equiv_of_isGeneralizedGeometricRep cs hm ρ.2).choose
      ⟨c.toFiniteGGRAngle, c.assocChar⟩)
    (fun ρ₁ ρ₂ ⟨e⟩ ↦ by
      obtain ⟨e₁⟩ := (exists_ggrCoeff_equiv_of_isGeneralizedGeometricRep cs hm ρ₁.2).choose_spec
      obtain ⟨e₂⟩ := (exists_ggrCoeff_equiv_of_isGeneralizedGeometricRep cs hm ρ₂.2).choose_spec
      exact ggrRep_equiv_sigma_eq cs (e₁.symm.trans (e.trans e₂)))
  invFun p := ggrRepIsoClass cs (exists_ggrCoeff_sigma_eq p.1 p.2).choose
  left_inv q := Quotient.inductionOn q fun ρ ↦ by
    dsimp only
    let c₁ := (exists_ggrCoeff_equiv_of_isGeneralizedGeometricRep cs hm ρ.2).choose
    obtain ⟨e₁⟩ := (exists_ggrCoeff_equiv_of_isGeneralizedGeometricRep cs hm ρ.2).choose_spec
    let c₂ := (exists_ggrCoeff_sigma_eq c₁.toFiniteGGRAngle c₁.assocChar).choose
    have hc₂ : (⟨c₂.toFiniteGGRAngle, c₂.assocChar⟩ :
        (ang : FiniteGGRAngle M) × (Multiplicative ang.assocGraph.FirstHomology →* ℂˣ)) =
        ⟨c₁.toFiniteGGRAngle, c₁.assocChar⟩ :=
      (exists_ggrCoeff_sigma_eq c₁.toFiniteGGRAngle c₁.assocChar).choose_spec
    obtain ⟨e₂⟩ := (ggrRep_equiv_iff cs).mpr hc₂
    exact (GGRIsoClass.mk_eq_iff cs _ _).mpr ⟨e₂.trans e₁.symm⟩
  right_inv p := by
    rcases p with ⟨ang, χ⟩
    dsimp only
    let c₁ := (exists_ggrCoeff_sigma_eq ang χ).choose
    have hc₁ : (⟨c₁.toFiniteGGRAngle, c₁.assocChar⟩ :
        (ang' : FiniteGGRAngle M) × (Multiplicative ang'.assocGraph.FirstHomology →* ℂˣ)) =
        ⟨ang, χ⟩ :=
      (exists_ggrCoeff_sigma_eq ang χ).choose_spec
    obtain ⟨e₂⟩ := (exists_ggrCoeff_equiv_of_isGeneralizedGeometricRep cs hm
      (isGeneralizedGeometricRep_ggrRep cs c₁)).choose_spec
    exact (ggrRep_equiv_sigma_eq cs e₂.symm).trans hc₁

@[simp]
theorem ggrClassificationEquiv_ggrRepIsoClass (hm : ∀ r t, M r t ≠ 0) (c : FiniteGGRCoeff M) :
    ggrClassificationEquiv cs hm (ggrRepIsoClass cs c) =
      ⟨c.toFiniteGGRAngle, c.assocChar⟩ := by
  dsimp only [ggrClassificationEquiv, ggrRepIsoClass, GGRIsoClass.mk]
  obtain ⟨e⟩ := (exists_ggrCoeff_equiv_of_isGeneralizedGeometricRep cs hm
    (isGeneralizedGeometricRep_ggrRep cs c)).choose_spec
  exact ggrRep_equiv_sigma_eq cs e.symm

theorem ggrClassificationEquiv_toGGRIsoClass_ggrRep (hm : ∀ r t, M r t ≠ 0)
    (c : FiniteGGRCoeff M) :
    ggrClassificationEquiv cs hm (toGGRIsoClass cs (isGeneralizedGeometricRep_ggrRep cs c)) =
      ⟨c.toFiniteGGRAngle, c.assocChar⟩ := by
  rw [toGGRIsoClass_ggrRep, ggrClassificationEquiv_ggrRepIsoClass]

@[simp]
theorem ggrClassificationEquiv_symm_apply_ggrCoeff (hm : ∀ r t, M r t ≠ 0)
    (c : FiniteGGRCoeff M) :
    (ggrClassificationEquiv cs hm).symm ⟨c.toFiniteGGRAngle, c.assocChar⟩ =
      ggrRepIsoClass cs c := by
  apply (ggrClassificationEquiv cs hm).injective
  rw [Equiv.apply_symm_apply, ggrClassificationEquiv_ggrRepIsoClass]

end Classification

/-! ### Examples 3.15 and 3.16 -/

section Examples

/-- The canonical angle datum `k_{rt} = 1` for all `r ≠ t` (when `M r t ≠ 0`). -/
@[expose] noncomputable def oneAngle {B : Type*} (M : CoxeterMatrix B) (hm : ∀ r t, M r t ≠ 0) :
    FiniteGGRAngle M where
  k r t := by classical exact if r = t then 0 else 1
  k_symm r t := by classical by_cases h : r = t <;> simp [h, eq_comm]
  k_diag r := by classical simp
  one_le {r t} hrt := by classical simp [hrt]
  two_mul_le {r t} hrt := by
    classical
    have h0 := hm r t
    have h1 := M.off_diagonal r t hrt
    simp only [hrt, ↓reduceIte]
    omega

@[simp]
theorem oneAngle_k_of_ne {B : Type*} {M : CoxeterMatrix B} (hm : ∀ r t, M r t ≠ 0)
    {r t : B} (hrt : r ≠ t) : (oneAngle M hm).k r t = 1 := by
  classical simp [oneAngle, hrt]

/-- The associated graph of `oneAngle M hm` coincides with the Coxeter graph `M.graph`. -/
@[simp]
theorem oneAngle_assocGraph {B : Type*} (M : CoxeterMatrix B) (hm : ∀ r t, M r t ≠ 0) :
    (oneAngle M hm).assocGraph = M.graph := by
  ext r t
  rw [FiniteGGRAngle.assocGraph_adj_iff, CoxeterMatrix.graph_adj]
  by_cases hrt : r = t
  · simp [hrt]
  · have h0 := hm r t
    have h1 := M.off_diagonal r t hrt
    simp only [oneAngle_k_of_ne hm hrt, mul_one]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨hrt, by omega⟩, fun ⟨_, h⟩ ↦ ⟨hrt, by omega⟩⟩

/-- The trivial-cocycle GGR parameters `(k = 1, a = 1)` corresponding to `stdGeomRep cs`. -/
@[expose] noncomputable def oneCoeff {B : Type*} (M : CoxeterMatrix B) (hm : ∀ r t, M r t ≠ 0) :
    FiniteGGRCoeff M where
  toFiniteGGRAngle := oneAngle M hm
  a _ _ := 1
  a_diag _ := rfl

@[simp]
theorem oneCoeff_assocChar {B : Type*} (M : CoxeterMatrix B) (hm : ∀ r t, M r t ≠ 0) :
    (oneCoeff M hm).assocChar = 1 := by
  have hc : (oneCoeff M hm).assocOneCocycle = 1 := by
    ext d : 2
    rw [FiniteGGRCoeff.assocOneCocycle_apply, SimpleGraph.OneCocycle.one_apply]
    simp [oneCoeff]
  rw [FiniteGGRCoeff.assocChar_def, hc, SimpleGraph.OneCocycle.toHomologyChar_one]

/-- **Example 3.15**: The complexified standard geometric representation `stdGeomRep cs` is
explicitly equivalent to `ggrRep cs (oneCoeff M hm)`. -/
noncomputable def stdGeomRepEquivGgrRep {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (hm : ∀ r t, M r t ≠ 0) :
    (stdGeomRep cs).Equiv (ggrRep cs (oneCoeff M hm)) :=
  Representation.Equiv.mk (stdGeomBasis B).repr fun w ↦ by
    refine cs.simple_induction
      (p := fun y ↦ (stdGeomBasis B).repr.toLinearMap ∘ₗ stdGeomRep cs y =
        ggrRep cs (oneCoeff M hm) y ∘ₗ (stdGeomBasis B).repr.toLinearMap) w
      (fun r ↦ (stdGeomBasis B).ext fun t ↦ ?_)
      (by simp [Module.End.one_eq_id])
      (fun w₁ w₂ h₁ h₂ ↦ by
        rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          ← LinearMap.comp_assoc, h₁, LinearMap.comp_assoc, h₂, ← LinearMap.comp_assoc])
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self]
    by_cases hrt : r = t
    · subst hrt
      rw [stdGeomRep_simple_basis_self, map_neg, Module.Basis.repr_self,
        ggrRep_simple_single_self]
    · rw [stdGeomRep_simple_basis, map_add, map_smul, Module.Basis.repr_self,
        Module.Basis.repr_self, ggrRep_simple_single_of_ne cs _ hrt]
      simp [oneCoeff, hrt]

/-- **Example 3.15 (classification image)**: `stdGeomRep cs` maps to `(oneAngle M hm, 1)` under
`ggrClassificationEquiv`. -/
theorem ggrClassificationEquiv_toGGRIsoClass_stdGeomRep {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hm : ∀ r t, M r t ≠ 0) :
    ggrClassificationEquiv cs hm (toGGRIsoClass cs (isGeneralizedGeometricRep_stdGeomRep cs)) =
      ⟨oneAngle M hm, 1⟩ := by
  have heq : toGGRIsoClass cs (isGeneralizedGeometricRep_stdGeomRep cs) =
      ggrRepIsoClass cs (oneCoeff M hm) := by
    rw [← toGGRIsoClass_ggrRep, toGGRIsoClass_eq_iff]
    exact ⟨stdGeomRepEquivGgrRep cs hm⟩
  rw [heq, ggrClassificationEquiv_ggrRepIsoClass, oneCoeff_assocChar]
  rfl

/-- Coxeter matrix of affine type `Ã_n` (`n ≥ 2`) on `Fin (n + 1)`, with entries `M i i = 1`,
cyclic neighbors `3`, and non-adjacent off-diagonal entries `2`. -/
@[expose] def affineACoxeterMatrix (n : ℕ) (_hn : 2 ≤ n) : CoxeterMatrix (Fin (n + 1)) where
  M := Matrix.of fun i j : Fin (n + 1) ↦
    if i = j then 1 else if i + 1 = j ∨ j + 1 = i then 3 else 2
  isSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, Ne.symm hij, ↓reduceIte, or_comm]
  diagonal i := by simp
  off_diagonal i j hij := by simp only [Matrix.of_apply, hij, ↓reduceIte]; split_ifs <;> decide

@[simp]
theorem affineACoxeterMatrix_apply (n : ℕ) (hn : 2 ≤ n) (i j : Fin (n + 1)) :
    affineACoxeterMatrix n hn i j =
      if i = j then 1 else if i + 1 = j ∨ j + 1 = i then 3 else 2 :=
  rfl

theorem affineACoxeterMatrix_ne_zero (n : ℕ) (hn : 2 ≤ n) (i j : Fin (n + 1)) :
    affineACoxeterMatrix n hn i j ≠ 0 := by
  rw [affineACoxeterMatrix_apply]
  split_ifs <;> omega

private lemma fin_one_ne_zero {n : ℕ} (hn : 2 ≤ n) : (1 : Fin (n + 1)) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)] at hv

private lemma fin_two_ne_zero {n : ℕ} (hn : 2 ≤ n) : (2 : Fin (n + 1)) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (by omega : 2 < n + 1)] at hv

private lemma fin_add_one_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin (n + 1)) : i + 1 ≠ i := by
  intro h
  exact fin_one_ne_zero hn (add_left_cancel (a := i) (by simpa using h))

private lemma fin_add_one_ne_sub {n : ℕ} (hn : 2 ≤ n) {i j : Fin (n + 1)}
    (h1 : i + 1 = j) (h2 : j + 1 = i) : False := by
  have h2eq : (2 : Fin (n + 1)) = 0 := by
    apply add_left_cancel (a := i)
    calc i + 2 = i + (1 + 1) := by
          congr 1
          exact Fin.ext (by
            rw [Fin.val_add]
            simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1),
              Nat.mod_eq_of_lt (by omega : 2 < n + 1)])
      _ = i + 1 + 1 := (add_assoc i 1 1).symm
      _ = j + 1 := by rw [h1]
      _ = i := h2
      _ = i + 0 := (add_zero i).symm
  exact fin_two_ne_zero hn h2eq

theorem affineAGraph_adj_iff (n : ℕ) (hn : 2 ≤ n) (i j : Fin (n + 1)) :
    (affineACoxeterMatrix n hn).graph.Adj i j ↔ i + 1 = j ∨ j + 1 = i := by
  rw [CoxeterMatrix.graph_adj, affineACoxeterMatrix_apply]
  constructor
  · rintro ⟨hij, hne2⟩
    simp only [hij, ↓reduceIte] at hne2
    by_contra hnot
    simp [hnot] at hne2
  · rintro (h | h)
    · have hij : i ≠ j := by rintro rfl; exact fin_add_one_ne_self hn i h
      refine ⟨hij, ?_⟩
      simp [hij, h]
    · have hij : i ≠ j := by rintro rfl; exact fin_add_one_ne_self hn i h
      refine ⟨hij, ?_⟩
      simp [hij, h]

/-- Every `FiniteGGRAngle` of affine type `Ã_n` (`n ≥ 2`) equals `oneAngle`. -/
theorem affineAAngle_eq_oneAngle (n : ℕ) (hn : 2 ≤ n)
    (ang : FiniteGGRAngle (affineACoxeterMatrix n hn)) :
    ang = oneAngle (affineACoxeterMatrix n hn) (affineACoxeterMatrix_ne_zero n hn) := by
  rw [FiniteGGRAngle.ext_iff']
  intro i j
  by_cases hij : i = j
  · subst hij; simp
  · have h1 := ang.one_le hij
    have h2 := ang.two_mul_le hij
    have hle : affineACoxeterMatrix n hn i j ≤ 3 := by
      rw [affineACoxeterMatrix_apply]; split_ifs <;> omega
    rw [oneAngle_k_of_ne _ hij]
    omega

theorem affineAAngle_assocGraph_eq (n : ℕ) (hn : 2 ≤ n)
    (ang : FiniteGGRAngle (affineACoxeterMatrix n hn)) :
    ang.assocGraph = (affineACoxeterMatrix n hn).graph := by
  rw [affineAAngle_eq_oneAngle n hn ang, oneAngle_assocGraph]

theorem affineAGraph_connected (n : ℕ) (hn : 2 ≤ n) :
    (affineACoxeterMatrix n hn).graph.Connected := by
  have hreach : ∀ (m : ℕ) (hm : m ≤ n),
      (affineACoxeterMatrix n hn).graph.Reachable 0 ⟨m, by omega⟩ := by
    intro m
    induction m with
    | zero => intro _; exact SimpleGraph.Reachable.refl 0
    | succ k ih =>
      intro hk
      have hadj : (affineACoxeterMatrix n hn).graph.Adj ⟨k, by omega⟩ ⟨k + 1, by omega⟩ :=
        (affineAGraph_adj_iff n hn _ _).mpr (Or.inl (Fin.ext (by
          rw [Fin.val_add]
          simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1),
            Nat.mod_eq_of_lt (by omega : k + 1 < n + 1)])))
      exact (ih (by omega)).trans hadj.reachable
  refine ⟨fun i j ↦ ?_⟩
  have hi := hreach i.val (Nat.lt_succ_iff.mp i.isLt)
  have hj := hreach j.val (Nat.lt_succ_iff.mp j.isLt)
  exact hi.symm.trans hj

theorem affineAGraph_card_edgeFinset (n : ℕ) (hn : 2 ≤ n)
    [Fintype (affineACoxeterMatrix n hn).graph.edgeSet] :
    (affineACoxeterMatrix n hn).graph.edgeFinset.card = n + 1 := by
  classical
  let G := (affineACoxeterMatrix n hn).graph
  have hadj : ∀ i : Fin (n + 1), G.Adj i (i + 1) := fun i ↦
    (affineAGraph_adj_iff n hn i (i + 1)).mpr (Or.inl rfl)
  let φ : Fin (n + 1) → G.edgeFinset := fun i ↦
    ⟨s(i, i + 1), SimpleGraph.mem_edgeFinset.mpr (hadj i)⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun i j hij ↦ ?_, ?_⟩
    · have hs := Sym2.eq_iff.mp (congrArg Subtype.val hij)
      rcases hs with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · exact absurd (fin_add_one_ne_sub hn h2 h1.symm) id
    · rintro ⟨e, he⟩
      have he' := SimpleGraph.mem_edgeFinset.mp he
      induction e using Sym2.ind with
      | _ u v =>
        rcases (affineAGraph_adj_iff n hn u v).mp he' with rfl | rfl
        · exact ⟨u, rfl⟩
        · exact ⟨v, Subtype.ext Sym2.eq_swap⟩
  have hcard := Fintype.card_of_bijective hbij
  rw [Fintype.card_fin, Fintype.card_coe] at hcard
  exact hcard.symm

theorem finrank_firstHomology_affineAGraph (n : ℕ) (hn : 2 ≤ n) :
    Module.finrank ℤ (affineACoxeterMatrix n hn).graph.FirstHomology = 1 := by
  classical
  have : Fintype (affineACoxeterMatrix n hn).graph.edgeSet := Fintype.ofFinite _
  have hconn := affineAGraph_connected n hn
  have hrank := SimpleGraph.finrank_firstHomology (affineACoxeterMatrix n hn).graph
  have hcyc := hconn.cyclomaticNumber_add_card_verts
  have hcard := affineAGraph_card_edgeFinset n hn
  rw [Fintype.card_fin, hcard] at hcyc
  have h1 : (affineACoxeterMatrix n hn).graph.cyclomaticNumber = 1 := by omega
  exact hrank.trans h1

private def affineATailWalk (n : ℕ) (hn : 2 ≤ n) :
    ∀ (m : ℕ) (_ : m ≤ n), (affineACoxeterMatrix n hn).graph.Walk ⟨n - m, by omega⟩ 0
  | 0, _ =>
    SimpleGraph.Walk.cons ((affineAGraph_adj_iff n hn _ 0).mpr (Or.inl (Fin.ext (by
      rw [Fin.val_add]
      simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)])))) SimpleGraph.Walk.nil
  | m + 1, hm =>
    have hstep : (affineACoxeterMatrix n hn).graph.Adj ⟨n - (m + 1), by omega⟩
        ⟨n - m, by omega⟩ :=
      (affineAGraph_adj_iff n hn _ _).mpr (Or.inl (Fin.ext (by
        have h1 : (1 : Fin (n + 1)).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
        rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega : n - (m + 1) + 1 < n + 1)]
        dsimp only
        omega)))
    SimpleGraph.Walk.cons hstep (affineATailWalk n hn m (by omega))

/-- The fundamental cycle `(s_0, s_1, ..., s_n, s_0)` in the Coxeter graph of type `Ã_n`. -/
def affineACycleWalk (n : ℕ) (hn : 2 ≤ n) :
    (affineACoxeterMatrix n hn).graph.Walk 0 0 :=
  have h01 : (affineACoxeterMatrix n hn).graph.Adj 0 ⟨1, by omega⟩ :=
    (affineAGraph_adj_iff n hn 0 ⟨1, by omega⟩).mpr (Or.inl (Fin.ext (by
      rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)])))
  SimpleGraph.Walk.cons h01
    ((affineATailWalk n hn (n - 1) (by omega)).copy (Fin.ext (by dsimp only; omega)) rfl)

private lemma affineATailWalk_toChainOne (n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm : m ≤ n) :
    let G := (affineACoxeterMatrix n hn).graph
    (affineATailWalk n hn m hm).toChainOne =
      ∑ k ∈ Finset.range (m + 1),
        G.orientedEdge ⟨(⟨n - k, by omega⟩, ⟨n - k, by omega⟩ + 1),
          (affineAGraph_adj_iff n hn _ _).mpr (Or.inl rfl)⟩ := by
  let G := (affineACoxeterMatrix n hn).graph
  induction m with
  | zero =>
    simp only [affineATailWalk, SimpleGraph.Walk.toChainOne_cons,
      SimpleGraph.Walk.toChainOne_nil, add_zero, zero_add, Finset.sum_range_one,
      SimpleGraph.orientedEdgeOfAdj_def]
    refine congrArg G.orientedEdge (SimpleGraph.Dart.ext _ _ (Prod.ext rfl (Fin.ext ?_)))
    rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
  | succ m ih =>
    simp only [affineATailWalk, SimpleGraph.Walk.toChainOne_cons, ih (by omega),
      Finset.sum_range_succ, SimpleGraph.orientedEdgeOfAdj_def]
    have hadd : ∀ a b : G.ChainOne, a + b = b + a := add_comm
    rw [hadd]
    congr 1
    refine congrArg G.orientedEdge (SimpleGraph.Dart.ext _ _ (Prod.ext rfl (Fin.ext ?_)))
    have h1 : (1 : Fin (n + 1)).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
    rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega : n - (m + 1) + 1 < n + 1)]
    dsimp only
    omega

private lemma affineACycleWalk_toChainOne (n : ℕ) (hn : 2 ≤ n) :
    let G := (affineACoxeterMatrix n hn).graph
    (affineACycleWalk n hn).toChainOne =
      ∑ i : Fin (n + 1),
        G.orientedEdge ⟨(i, i + 1), (affineAGraph_adj_iff n hn i (i + 1)).mpr (Or.inl rfl)⟩ := by
  let G := (affineACoxeterMatrix n hn).graph
  let d : Fin (n + 1) → G.Dart := fun i ↦
    ⟨(i, i + 1), (affineAGraph_adj_iff n hn i (i + 1)).mpr (Or.inl rfl)⟩
  have hsum : (affineACycleWalk n hn).toChainOne =
      ∑ k ∈ Finset.range (n + 1), G.orientedEdge (d ⟨n - k, by omega⟩) := by
    dsimp only [affineACycleWalk]
    rw [SimpleGraph.Walk.toChainOne_cons, SimpleGraph.Walk.toChainOne_copy,
      affineATailWalk_toChainOne]
    have hlen : n - 1 + 1 = n := by omega
    rw [hlen]
    conv_rhs => rw [Finset.sum_range_succ]
    have hadd : ∀ a b : G.ChainOne, a + b = b + a := add_comm
    rw [hadd]
    congr 1
    rw [SimpleGraph.orientedEdgeOfAdj_def]
    refine congrArg G.orientedEdge (SimpleGraph.Dart.ext _ _ (Prod.ext ?_ ?_))
    · exact Fin.ext (by dsimp [d]; omega)
    · exact Fin.ext (by
        dsimp [d]; rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)])
  rw [hsum]
  refine Finset.sum_bij (fun k _ ↦ (⟨n - k, by omega⟩ : Fin (n + 1)))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_range] at hk₁ hk₂
    have hv := congrArg Fin.val heq
    dsimp only at hv; omega
  · intro i _
    refine ⟨n - i.val, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
    dsimp only; omega

private lemma mem_support_affineATailWalk_lt (n : ℕ) (hn : 2 ≤ n) :
    ∀ (m : ℕ) (hm : m ≤ n) (v : Fin (n + 1)),
      0 < v.val → v.val < n - m → v ∉ (affineATailWalk n hn m hm).support := by
  intro m
  induction m with
  | zero =>
    intro _ v hv0 hvn hmem
    simp only [affineATailWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> simp at hv0 hvn
  | succ m ih =>
    intro hm v hv0 hvm hmem
    simp only [affineATailWalk, SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
    rcases hmem with rfl | htail
    · simp at hvm
    · exact ih (by omega) v hv0 (by omega) htail

private lemma affineATailWalk_isPath (n : ℕ) (hn : 2 ≤ n) :
    ∀ (m : ℕ) (hm : m < n), (affineATailWalk n hn m hm.le).IsPath := by
  intro m
  induction m with
  | zero =>
    intro _
    exact SimpleGraph.Walk.IsPath.of_adj _
  | succ m ih =>
    intro hm
    rw [affineATailWalk, SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨ih (by omega), ?_⟩
    exact mem_support_affineATailWalk_lt n hn m (by omega) ⟨n - (m + 1), by omega⟩
      (by dsimp; omega) (by dsimp; omega)

private lemma not_mem_edges_affineATailWalk (n : ℕ) (hn : 2 ≤ n) :
    ∀ (m : ℕ) (hm : m < n),
      s(0, (⟨1, by omega⟩ : Fin (n + 1))) ∉ (affineATailWalk n hn m hm.le).edges := by
  intro m
  induction m with
  | zero =>
    intro _ hmem
    simp only [affineATailWalk, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.mem_singleton, Sym2.eq_iff] at hmem
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hv := congrArg Fin.val h1; simp at hv; omega
    · have hv := congrArg Fin.val h2; simp at hv; omega
  | succ m ih =>
    intro hm hmem
    simp only [affineATailWalk, SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with heq | htail
    · have h0 : (0 : Fin (n + 1)) ∈ s((⟨n - (m + 1), by omega⟩ : Fin (n + 1)),
          ⟨n - m, by omega⟩) := by
        rw [← heq]; simp
      simp only [Sym2.mem_iff, Fin.ext_iff, Fin.val_zero] at h0
      omega
    · exact ih (by omega) htail

theorem affineACycleWalk_isCycle (n : ℕ) (hn : 2 ≤ n) :
    (affineACycleWalk n hn).IsCycle := by
  rw [affineACycleWalk, SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_copy]
    exact affineATailWalk_isPath n hn (n - 1) (by omega)
  · rw [SimpleGraph.Walk.edges_copy]
    exact not_mem_edges_affineATailWalk n hn (n - 1) (by omega)

/-- Explicit `ℤ`-linear isomorphism `ℤ ≃ₗ[ℤ] G.FirstHomology` for type `Ã_n` (`n ≥ 2`), sending
`1 ↦ affineACycleWalk.toFirstHomology`. -/
noncomputable def affineAFirstHomologyEquivInt (n : ℕ) (hn : 2 ≤ n) :
    ℤ ≃ₗ[ℤ] (affineACoxeterMatrix n hn).graph.FirstHomology := by
  let G := (affineACoxeterMatrix n hn).graph
  let O : Set G.Dart := {d : G.Dart | d.fst + 1 = d.snd}
  have hO : G.toSerreGraph.IsOrientation O :=
    (TauCeti.SerreGraph.isOrientation_iff G.toSerreGraph O).mpr fun d ↦ by
      change d.fst + 1 = d.snd ↔ ¬ d.snd + 1 = d.fst
      rcases (affineAGraph_adj_iff n hn d.fst d.snd).mp d.adj with h1 | h2
      · exact iff_of_true h1 fun h2 ↦ fin_add_one_ne_sub hn h1 h2
      · exact iff_of_false (fun h1 ↦ fin_add_one_ne_sub hn h1 h2) (not_not.mpr h2)
  let d : Fin (n + 1) → O := fun i ↦
    ⟨⟨(i, i + 1), (affineAGraph_adj_iff n hn i (i + 1)).mpr (Or.inl rfl)⟩, rfl⟩
  let toFun : G.FirstHomology →ₗ[ℤ] ℤ :=
    { toFun := fun z ↦ G.chainOneEquivFinsupp hO z.1 (d 0)
      map_add' := fun z₁ z₂ ↦ by simp
      map_smul' := fun k z ↦ by simp }
  let invFun : ℤ →ₗ[ℤ] G.FirstHomology :=
    { toFun := fun k ↦ k • (affineACycleWalk n hn).toFirstHomology
      map_add' := fun _ _ ↦ add_smul _ _ _
      map_smul' := fun _ _ ↦ smul_assoc _ _ _ }
  refine LinearEquiv.ofLinearMap invFun toFun ?_ ?_
  · refine LinearMap.ext fun z ↦ ?_
    let f := G.chainOneEquivFinsupp hO z.1
    let c : Fin (n + 1) → ℤ := fun i ↦ f (d i)
    have hf_eq : f = ∑ i : Fin (n + 1), c i • Finsupp.single (d i) 1 := by
      ext o
      have ho : o = d o.1.fst := Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext rfl o.2.symm))
      rw [Finset.sum_apply', Finset.sum_eq_single o.1.fst]
      · dsimp only [c]
        rw [← ho, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · intro j _ hne
        simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
        rw [ite_eq_right_iff.mpr (fun heq ↦ absurd (congrArg (fun x : O ↦ x.1.fst) heq) hne),
          mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hz1 : z.1 = ∑ i : Fin (n + 1), c i • G.orientedEdge (d i).1 := by
      have h := congrArg (G.chainOneEquivFinsupp hO).symm hf_eq
      rw [LinearEquiv.symm_apply_apply, map_sum] at h
      refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [map_zsmul, G.chainOneEquivFinsupp_symm_single, one_zsmul]
    have hbd : G.chainBoundary z.1 = 0 := (G.mem_firstHomology_iff z.1).mp z.2
    rw [hz1, map_sum] at hbd
    have hstep : ∀ j : Fin (n + 1), c j = c (j + 1) := fun j ↦ by
      have hev := congrArg (fun g : Fin (n + 1) →₀ ℤ ↦ g (j + 1)) hbd
      rw [Finsupp.zero_apply, Finset.sum_apply'] at hev
      have hterm : ∀ i : Fin (n + 1),
          (G.chainBoundary (c i • G.orientedEdge (d i).1)) (j + 1) =
            (if i = j then c j else 0) - (if i = j + 1 then c (j + 1) else 0) := fun i ↦ by
        rw [map_zsmul, Finsupp.smul_apply, G.chainBoundary_orientedEdge, Finsupp.sub_apply,
          Finsupp.single_apply, Finsupp.single_apply, smul_eq_mul]
        change c i * ((if i + 1 = j + 1 then (1 : ℤ) else 0) -
          (if i = j + 1 then 1 else 0)) = _
        by_cases hij : i = j <;> by_cases hij1 : i = j + 1
        · exact absurd (hij.symm.trans hij1) (fin_add_one_ne_self hn j).symm
        · subst hij
          simp only [↓reduceIte, hij1, sub_zero, mul_one]
        · have hne : i + 1 ≠ j + 1 := fun h ↦ hij (add_right_cancel h)
          subst hij1
          simp only [hij, hne, ↓reduceIte, zero_sub]
          ring
        · have hne : i + 1 ≠ j + 1 := fun h ↦ hij (add_right_cancel h)
          simp only [hij, hij1, hne, ↓reduceIte, sub_self, mul_zero]
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at hev
      linarith
    have hconst : ∀ i : Fin (n + 1), c i = c 0 := fun i ↦ by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        have hsucc : i.succ = i.castSucc + 1 := Fin.ext (by
          rw [Fin.val_add]
          simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1),
            Nat.mod_eq_of_lt (by omega : i.val + 1 < n + 1)])
        rw [hsucc, ← hstep i.castSucc, ih]
    apply Subtype.ext
    change (c 0) • ((affineACycleWalk n hn).toFirstHomology : G.ChainOne) = z.1
    rw [SimpleGraph.Walk.coe_toFirstHomology, affineACycleWalk_toChainOne,
      Finset.smul_sum, hz1]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hconst i]
  · refine LinearMap.ext fun k ↦ ?_
    change G.chainOneEquivFinsupp hO (k • (affineACycleWalk n hn).toChainOne) (d 0) = k
    rw [map_zsmul, Finsupp.smul_apply, affineACycleWalk_toChainOne, map_sum,
      Finset.sum_apply', smul_eq_mul]
    have h1 : (∑ i : Fin (n + 1), G.chainOneEquivFinsupp hO
        (G.orientedEdge (d i).1) (d 0)) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [G.chainOneEquivFinsupp_orientedEdge_of_mem hO (d 0).2]
      · intro i _ hi0
        rw [G.chainOneEquivFinsupp_orientedEdge_of_mem hO (d i).2, Finsupp.single_apply]
        exact ite_eq_right_iff.mpr fun heq ↦ absurd (congrArg (fun x : O ↦ x.1.fst) heq) hi0
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    change k * (∑ i : Fin (n + 1),
      G.chainOneEquivFinsupp hO (G.orientedEdge (d i).1) (d 0)) = k
    rw [h1, mul_one]

/-- Explicit GGR parameter realization of `x : ℂˣ` for affine type `Ã_n` (`n ≥ 2`), setting
`a 0 (Fin.last n) = x` and all other `a i j = 1`. -/
@[expose] noncomputable def affineACoeff (n : ℕ) (hn : 2 ≤ n) (x : ℂˣ) :
    FiniteGGRCoeff (affineACoxeterMatrix n hn) where
  toFiniteGGRAngle := oneAngle (affineACoxeterMatrix n hn) (affineACoxeterMatrix_ne_zero n hn)
  a i j := if i = 0 ∧ j = Fin.last n then x else 1
  a_diag i := by
    simp only [ite_eq_right_iff]
    rintro ⟨rfl, h⟩
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at hv
    omega

theorem affineACoeff_assocChar_cycle (n : ℕ) (hn : 2 ≤ n) (x : ℂˣ) :
    (affineACoeff n hn x).assocChar (Multiplicative.ofAdd
      ((affineACycleWalk n hn).map (SimpleGraph.Hom.ofLE
        (oneAngle_assocGraph (affineACoxeterMatrix n hn)
          (affineACoxeterMatrix_ne_zero n hn)).ge)).toFirstHomology) = x := by
  have hle : (affineACoxeterMatrix n hn).graph ≤ (affineACoeff n hn x).assocGraph :=
    (oneAngle_assocGraph (affineACoxeterMatrix n hn) (affineACoxeterMatrix_ne_zero n hn)).ge
  have hwalk_cons : ∀ {u v w : Fin (n + 1)} (h : (affineACoxeterMatrix n hn).graph.Adj u v)
      (p : (affineACoxeterMatrix n hn).graph.Walk v w),
      (affineACoeff n hn x).assocOneCocycle.walkProd
        ((SimpleGraph.Walk.cons h p).map (SimpleGraph.Hom.ofLE hle)) =
        ((affineACoeff n hn x).a v u * ((affineACoeff n hn x).a u v)⁻¹) *
          (affineACoeff n hn x).assocOneCocycle.walkProd (p.map (SimpleGraph.Hom.ofLE hle)) :=
    fun _ _ ↦ rfl
  have hwalk : ∀ (m : ℕ) (hm : m ≤ n),
      (affineACoeff n hn x).assocOneCocycle.walkProd
        ((affineATailWalk n hn m hm).map (SimpleGraph.Hom.ofLE hle)) = x := by
    intro m
    induction m with
    | zero =>
      intro _
      dsimp only [affineATailWalk]
      rw [hwalk_cons, SimpleGraph.Walk.map_nil, SimpleGraph.OneCocycle.walkProd_nil, mul_one]
      have hlast : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := rfl
      have hlast0 : Fin.last n ≠ (0 : Fin (n + 1)) := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [affineACoeff, hlast, hlast0]
    | succ m ih =>
      intro hm
      dsimp only [affineATailWalk]
      rw [hwalk_cons, ih (by omega)]
      have hsnd : (⟨n - m, by omega⟩ : Fin (n + 1)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hfst1 : (affineACoeff n hn x).a ⟨n - m, by omega⟩ ⟨n - (m + 1), by omega⟩ = 1 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h.1 hsnd
      have hsnd1 : (affineACoeff n hn x).a ⟨n - (m + 1), by omega⟩ ⟨n - m, by omega⟩ = 1 :=
        ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ by
          have hv1 := congrArg Fin.val h1
          have hv2 := congrArg Fin.val h2
          simp only [Fin.val_zero, Fin.val_last] at hv1 hv2
          omega
      rw [hfst1, hsnd1, inv_one, mul_one, one_mul]
  change (affineACoeff n hn x).assocChar (Multiplicative.ofAdd
    ((affineACycleWalk n hn).map (SimpleGraph.Hom.ofLE hle)).toFirstHomology) = x
  rw [(affineACoeff n hn x).assocChar_ofAdd_toFirstHomology]
  dsimp only [affineACycleWalk]
  rw [hwalk_cons, SimpleGraph.Walk.map_copy, SimpleGraph.OneCocycle.walkProd_copy,
    hwalk (n - 1) (by omega)]
  have h1ne : (⟨1, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have h1ne0 : (⟨1, by omega⟩ : Fin (n + 1)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this
  simp [affineACoeff, h1ne, h1ne0]

private noncomputable def affineAChar (n : ℕ) (hn : 2 ≤ n) (x : ℂˣ) :
    Multiplicative (oneAngle (affineACoxeterMatrix n hn)
      (affineACoxeterMatrix_ne_zero n hn)).assocGraph.FirstHomology →* ℂˣ :=
  (affineACoeff n hn x).assocChar

private lemma affineAChar_apply_cycle (n : ℕ) (hn : 2 ≤ n) (x : ℂˣ)
    (h : (affineACoxeterMatrix n hn).graph ≤
      (oneAngle (affineACoxeterMatrix n hn) (affineACoxeterMatrix_ne_zero n hn)).assocGraph) :
    affineAChar n hn x (Multiplicative.ofAdd
      ((affineACycleWalk n hn).map (SimpleGraph.Hom.ofLE h)).toFirstHomology) = x :=
  affineACoeff_assocChar_cycle n hn x

private lemma affineA_firstHomology_eq_zsmul (n : ℕ) (hn : 2 ≤ n)
    (G' : SimpleGraph (Fin (n + 1))) (hG : G' = (affineACoxeterMatrix n hn).graph)
    (h : (affineACoxeterMatrix n hn).graph ≤ G') (z : G'.FirstHomology) :
    ∃ k : ℤ, z = k • ((affineACycleWalk n hn).map (SimpleGraph.Hom.ofLE h)).toFirstHomology := by
  subst hG
  have hmap : (affineACycleWalk n hn).map (SimpleGraph.Hom.ofLE h) = affineACycleWalk n hn := by
    change (affineACycleWalk n hn).map SimpleGraph.Hom.id = _
    exact SimpleGraph.Walk.map_id _
  rw [hmap]
  refine ⟨(affineAFirstHomologyEquivInt n hn).symm z, ?_⟩
  exact ((affineAFirstHomologyEquivInt n hn).apply_symm_apply z).symm

private lemma affineAChar_left_inv (n : ℕ) (hn : 2 ≤ n)
    (h : (affineACoxeterMatrix n hn).graph ≤
      (oneAngle (affineACoxeterMatrix n hn) (affineACoxeterMatrix_ne_zero n hn)).assocGraph)
    (χ : Multiplicative (oneAngle (affineACoxeterMatrix n hn)
      (affineACoxeterMatrix_ne_zero n hn)).assocGraph.FirstHomology →* ℂˣ) :
    affineAChar n hn (χ (Multiplicative.ofAdd ((affineACycleWalk n hn).map
      (SimpleGraph.Hom.ofLE h)).toFirstHomology)) = χ := by
  refine MonoidHom.ext fun u ↦ ?_
  obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective u
  obtain ⟨k, rfl⟩ := affineA_firstHomology_eq_zsmul n hn _
    (oneAngle_assocGraph (affineACoxeterMatrix n hn) (affineACoxeterMatrix_ne_zero n hn)) h z
  rw [ofAdd_zsmul, map_zpow, map_zpow, affineAChar_apply_cycle]

private noncomputable def affineADataEquiv (n : ℕ) (hn : 2 ≤ n) :
    ((ang : FiniteGGRAngle (affineACoxeterMatrix n hn)) ×
      (Multiplicative ang.assocGraph.FirstHomology →* ℂˣ)) ≃ ℂˣ where
  toFun p := p.2 (Multiplicative.ofAdd ((affineACycleWalk n hn).map
    (SimpleGraph.Hom.ofLE (affineAAngle_assocGraph_eq n hn p.1).ge)).toFirstHomology)
  invFun x :=
    ⟨oneAngle (affineACoxeterMatrix n hn) (affineACoxeterMatrix_ne_zero n hn),
      affineAChar n hn x⟩
  left_inv p := by
    rcases p with ⟨ang, χ⟩
    have hang := affineAAngle_eq_oneAngle n hn ang
    subst hang
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact affineAChar_left_inv n hn _ χ
  right_inv x := affineAChar_apply_cycle n hn x _

/-- **Example 3.16**: All generalized geometric representations of a Coxeter system of affine
type `Ã_n` (`n ≥ 2`) are parameterized up to equivalence by `ℂˣ`. -/
noncomputable def affineAGGRIsoClassEquiv {W : Type*} [Group W] (n : ℕ) (hn : 2 ≤ n)
    (cs : CoxeterSystem (affineACoxeterMatrix n hn) W) : GGRIsoClass cs ≃ ℂˣ :=
  (ggrClassificationEquiv cs (affineACoxeterMatrix_ne_zero n hn)).trans (affineADataEquiv n hn)

theorem affineAGGRIsoClassEquiv_symm_apply {W : Type*} [Group W] (n : ℕ) (hn : 2 ≤ n)
    (cs : CoxeterSystem (affineACoxeterMatrix n hn) W) (x : ℂˣ) :
    (affineAGGRIsoClassEquiv n hn cs).symm x = ggrRepIsoClass cs (affineACoeff n hn x) := by
  dsimp only [affineAGGRIsoClassEquiv, affineADataEquiv]
  rw [Equiv.symm_trans_apply]
  exact ggrClassificationEquiv_symm_apply_ggrCoeff cs _ (affineACoeff n hn x)

end Examples

/-! ### Corollary 3.17: Equivariant Endomorphism Algebra and Real Type -/

section EndomorphismAlgebra

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma endSubalgebra_single_eq_smul (c : FiniteGGRCoeff M)
    (f : (ggrRep cs c).endSubalgebra) (s : B) :
    f.1 (Finsupp.single s 1) = (f.1 (Finsupp.single s 1) s) • Finsupp.single s 1 := by
  have h := intertwining_single_eq_smul cs
    ((ggrRep cs c).intertwiningAlgEquivEndSubalgebra.symm f) s
  simpa only [← Representation.IntertwiningMap.coe_toLinearMap,
    Representation.toLinearMap_intertwiningAlgEquivEndSubalgebra_symm_apply] using h

private lemma endSubalgebra_coeff_eq_of_reachable (c : FiniteGGRCoeff M)
    (f : (ggrRep cs c).endSubalgebra) {r t : B} (h : c.assocGraph.Reachable r t) :
    f.1 (Finsupp.single r 1) r = f.1 (Finsupp.single t 1) t := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons u v _ huv _ ih =>
    rw [← ih]
    let φ := (ggrRep cs c).intertwiningAlgEquivEndSubalgebra.symm f
    have hstep := intertwining_adj_coeff_eq cs (ang := c.toFiniteGGRAngle)
      (a₁ := c.a) (a₂ := c.a) (ha₁ := c.a_diag) (ha₂ := c.a_diag) φ huv
    have hu : (c.a u v : ℂ) * (c.a u v : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Units.ne_zero _)
    have hv : (c.a v u : ℂ) * (c.a v u : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Units.ne_zero _)
    simpa only [φ, ← Representation.IntertwiningMap.coe_toLinearMap,
      Representation.toLinearMap_intertwiningAlgEquivEndSubalgebra_symm_apply,
      mul_assoc, hu, hv, mul_one] using hstep

private noncomputable def diagConnectedEnd (c : FiniteGGRCoeff M)
    (φ : c.assocGraph.ConnectedComponent → ℂ) : (ggrRep cs c).endSubalgebra where
  val := Finsupp.linearCombination ℂ fun s : B ↦
    φ (c.assocGraph.connectedComponentMk s) • Finsupp.single s 1
  property := (Representation.mem_endSubalgebra_iff).mpr fun g ↦ by
    refine cs.simple_induction
      (p := fun y ↦
        (Finsupp.linearCombination ℂ fun s : B ↦
          φ (c.assocGraph.connectedComponentMk s) • Finsupp.single s 1) ∘ₗ ggrRep cs c y =
        ggrRep cs c y ∘ₗ (Finsupp.linearCombination ℂ fun s : B ↦
          φ (c.assocGraph.connectedComponentMk s) • Finsupp.single s 1)) g
      (fun r ↦ Finsupp.basisSingleOne.ext fun t ↦ ?_)
      (by simp [Module.End.one_eq_id])
      (fun w₁ w₂ h₁ h₂ ↦ by
        rw [map_mul, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, h₁,
          LinearMap.comp_assoc, h₂, ← LinearMap.comp_assoc])
    simp only [LinearMap.comp_apply, Finsupp.coe_basisSingleOne, Finsupp.linearCombination_single,
      one_smul]
    by_cases hrt : r = t
    · subst hrt
      rw [ggrRep_simple_single_self, map_neg, Finsupp.linearCombination_single, one_smul,
        map_smul, ggrRep_simple_single_self, smul_neg]
    · rw [ggrRep_simple_single_of_ne cs c hrt, map_add, map_smul, map_smul,
        Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul,
        ggrRep_simple_single_of_ne cs c hrt, smul_add, smul_smul, smul_smul]
      congr 2
      by_cases hadj : c.assocGraph.Adj r t
      · rw [SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable, mul_comm]
      · have h2le := c.two_mul_le hrt
        have hnotlt : ¬ 2 * c.k r t < M r t := fun hlt ↦
          hadj (c.assocGraph_adj_iff.mpr ⟨hrt, hlt⟩)
        have h2eq : 2 * c.k r t = M r t := by omega
        have hcos : Real.cos ((c.k r t : ℝ) * Real.pi / M r t) = 0 := by
          have hm0 : (M r t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (c.matrix_ne_zero r t)
          have h2r : 2 * (c.k r t : ℝ) = M r t := by exact_mod_cast h2eq
          have hang : (c.k r t : ℝ) * Real.pi / M r t = Real.pi / 2 := by field_simp; linarith
          rw [hang, Real.cos_pi_div_two]
        rw [hcos, Complex.ofReal_zero]
        ring

/-- **Corollary 3.17**: Explicit `ℂ`-algebra isomorphism identifying `(ggrRep cs c).endSubalgebra`
with `c.assocGraph.ConnectedComponent → ℂ`. -/
noncomputable def ggrEndSubalgebraEquiv (c : FiniteGGRCoeff M) :
    (ggrRep cs c).endSubalgebra ≃ₐ[ℂ] (c.assocGraph.ConnectedComponent → ℂ) where
  toFun f C := Quot.liftOn C (fun s ↦ f.1 (Finsupp.single s 1) s) fun _ _ h ↦
    endSubalgebra_coeff_eq_of_reachable cs c f (SimpleGraph.ConnectedComponent.exact
      (SimpleGraph.ConnectedComponent.sound h))
  invFun φ := diagConnectedEnd cs c φ
  left_inv f := Subtype.ext <| Finsupp.basisSingleOne.ext fun s ↦ by
    simp only [Finsupp.coe_basisSingleOne]
    change (Finsupp.linearCombination ℂ fun s' : B ↦
      f.1 (Finsupp.single s' 1) s' • Finsupp.single s' 1) (Finsupp.single s 1) =
        f.1 (Finsupp.single s 1)
    rw [Finsupp.linearCombination_single, one_smul]
    exact (endSubalgebra_single_eq_smul cs c f s).symm
  right_inv φ := funext fun C ↦ C.ind fun s ↦ by
    change (diagConnectedEnd cs c φ).1 (Finsupp.single s 1) s =
      φ (c.assocGraph.connectedComponentMk s)
    simp [diagConnectedEnd]
  map_mul' f₁ f₂ := funext fun C ↦ C.ind fun s ↦ by
    change (f₁.1 (f₂.1 (Finsupp.single s 1))) s =
      f₁.1 (Finsupp.single s 1) s * f₂.1 (Finsupp.single s 1) s
    nth_rw 1 [endSubalgebra_single_eq_smul cs c f₂ s]
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  map_add' f₁ f₂ := funext fun C ↦ C.ind fun s ↦ by
    change (f₁.1 + f₂.1) (Finsupp.single s 1) s =
      f₁.1 (Finsupp.single s 1) s + f₂.1 (Finsupp.single s 1) s
    simp
  commutes' a := funext fun C ↦ C.ind fun s ↦ by
    change (algebraMap ℂ (ggrRep cs c).endSubalgebra a : Module.End ℂ (B →₀ ℂ))
      (Finsupp.single s 1) s = a
    rw [Representation.coe_algebraMap_endSubalgebra_apply, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]

@[simp]
theorem ggrEndSubalgebraEquiv_apply (c : FiniteGGRCoeff M)
    (f : (ggrRep cs c).endSubalgebra) (s : B) :
    ggrEndSubalgebraEquiv cs c f (c.assocGraph.connectedComponentMk s) =
      f.1 (Finsupp.single s 1) s := by
  dsimp only [ggrEndSubalgebraEquiv]
  rfl

@[simp]
theorem ggrEndSubalgebraEquiv_symm_apply_single (c : FiniteGGRCoeff M)
    (φ : c.assocGraph.ConnectedComponent → ℂ) (s : B) :
    ((ggrEndSubalgebraEquiv cs c).symm φ : Module.End ℂ (B →₀ ℂ)) (Finsupp.single s 1) =
      φ (c.assocGraph.connectedComponentMk s) • Finsupp.single s 1 := by
  change (diagConnectedEnd cs c φ).1 (Finsupp.single s 1) = _
  simp [diagConnectedEnd]

/-- **Corollary 3.17 (finite-index form `End_W(V) ≃ₐ[ℂ] ℂ^{⊕ g}`)**: When `B` is finite,
`(ggrRep cs c).endSubalgebra` is `ℂ`-algebra isomorphic to
`Fin (Nat.card c.assocGraph.ConnectedComponent) → ℂ`. -/
noncomputable def endSubalgebraEquivFinOfFinite [Finite B] (c : FiniteGGRCoeff M) :
    (ggrRep cs c).endSubalgebra ≃ₐ[ℂ]
      (Fin (Nat.card c.assocGraph.ConnectedComponent) → ℂ) :=
  have : Finite c.assocGraph.ConnectedComponent :=
    Finite.of_surjective c.assocGraph.connectedComponentMk fun C ↦ C.ind fun v ↦ ⟨v, rfl⟩
  let eComp : c.assocGraph.ConnectedComponent ≃ Fin (Nat.card c.assocGraph.ConnectedComponent) :=
    Finite.equivFin c.assocGraph.ConnectedComponent
  (ggrEndSubalgebraEquiv cs c).trans
    { toFun := fun φ i ↦ φ (eComp.symm i)
      invFun := fun ψ C ↦ ψ (eComp C)
      left_inv := fun φ ↦ funext fun C ↦ by simp
      right_inv := fun ψ ↦ funext fun i ↦ by simp
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }

/-- **Corollary 3.17 (connected case)**: When `c.assocGraph` is connected, `ggrRep cs c` is of
real type (`Representation.IsOfRealType`), i.e., every equivariant endomorphism is scalar. -/
theorem isOfRealType_ggrRep_of_connected (c : FiniteGGRCoeff M) (hconn : c.assocGraph.Connected) :
    (ggrRep cs c).IsOfRealType := by
  have : Nonempty B := hconn.nonempty
  let pt : c.assocGraph.ConnectedComponent :=
    c.assocGraph.connectedComponentMk (Classical.arbitrary B)
  have hsub : ∀ C : c.assocGraph.ConnectedComponent, C = pt := fun C ↦
    C.ind fun u ↦ SimpleGraph.ConnectedComponent.sound (hconn u (Classical.arbitrary B))
  let eScalar : (c.assocGraph.ConnectedComponent → ℂ) ≃ₐ[ℂ] ℂ :=
    { toFun := fun φ ↦ φ pt
      invFun := fun z _ ↦ z
      left_inv := fun φ ↦ funext fun C ↦ by rw [hsub C]
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  exact (Representation.isOfRealType_iff_nonempty_algEquiv_self _).mpr
    ⟨((ggrEndSubalgebraEquiv cs c).trans eScalar).symm⟩

/-- Transfer of Corollary 3.17 to any representation `ρ` equipped with
`e : ρ.Equiv (ggrRep cs c)`. -/
noncomputable def endSubalgebraEquivOfEquivGgrRep {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ W V} {c : FiniteGGRCoeff M} (e : ρ.Equiv (ggrRep cs c)) :
    ρ.endSubalgebra ≃ₐ[ℂ] (c.assocGraph.ConnectedComponent → ℂ) :=
  (Representation.endSubalgebraAlgEquivOfEquiv e).trans (ggrEndSubalgebraEquiv cs c)

/-- Transfer of Corollary 3.17 (`End_W(V) ≃ₐ[ℂ] ℂ^{⊕ g}`) to any representation `ρ` equipped with
`e : ρ.Equiv (ggrRep cs c)` when `B` is finite. -/
noncomputable def endSubalgebraEquivFinOfEquivGgrRep [Finite B] {V : Type*} [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ W V} {c : FiniteGGRCoeff M} (e : ρ.Equiv (ggrRep cs c)) :
    ρ.endSubalgebra ≃ₐ[ℂ] (Fin (Nat.card c.assocGraph.ConnectedComponent) → ℂ) :=
  (Representation.endSubalgebraAlgEquivOfEquiv e).trans (endSubalgebraEquivFinOfFinite cs c)

theorem isOfRealType_of_equiv_ggrRep_of_connected {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ W V} {c : FiniteGGRCoeff M} (e : ρ.Equiv (ggrRep cs c))
    (hconn : c.assocGraph.Connected) : ρ.IsOfRealType :=
  (Representation.Equiv.isOfRealType_iff e).mpr (isOfRealType_ggrRep_of_connected cs c hconn)

/-- Application to Example 3.15: when `M.graph` is connected and all `M r t ≠ 0`, every
equivariant endomorphism of `stdGeomRep cs` is scalar multiplication. -/
theorem isOfRealType_stdGeomRep_of_connected (hm : ∀ r t, M r t ≠ 0)
    (hconn : M.graph.Connected) : (stdGeomRep cs).IsOfRealType :=
  isOfRealType_of_equiv_ggrRep_of_connected cs (stdGeomRepEquivGgrRep cs hm)
    (by simpa [oneCoeff, oneAngle_assocGraph] using hconn)

end EndomorphismAlgebra

end Papers.arxiv_2306_12846
