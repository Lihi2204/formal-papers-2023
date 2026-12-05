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

public import Papers.arxiv_2306_12846.GeneralGGR
public import Papers.arxiv_2306_12846.FiniteClassification
public import Mathlib.RepresentationTheory.Invariants

import TauCeti.RepresentationTheory.Subrepresentation

/-!
# General GGR Classification, R-Representations, and the Matrix `A` (`m_{rt} = ∞` Allowed)

Completes Subsections 5.1 and 5.2 of Hongsheng Hu, *"Reflection Representations of Coxeter Groups
and Homology of Coxeter Graphs"* (`arXiv:2306.12846`), permitting `M r t = 0` (`m_{rt} = ∞`):

* `GenGGRCoeff.assocOneCocycle`, `GenGGRCoeff.assocChar`, `GenGGRIsoClass`, `genGgrRepIsoClass`,
  and `toGenGGRIsoClass`.
* Theorem 5.2 (`\label{thm-IR-gen}`): `genGgrRep_equiv_iff` and `genGgrClassificationEquiv`,
  together with the endomorphism-algebra isomorphism `genGgrEndSubalgebraEquiv` and scalar
  endomorphism criterion `isOfRealType_genGGRRep_of_connected`.
* Theorem 5.3 (`\label{thm-R1-gen}`): `exists_genGgr_surj_of_isRRep`,
  `equiv_of_genGgr_surj_intertwiningMap`, `trivial_action_ker_of_surj_intertwiningMap`, and
  `existsUnique_genGgr_surj_of_isRRep`.
* Subsection 5.2 (`\label{eq-A-gen}`): `genGGRMatrix` (`A`) and the invariant-subspace
  characterization `mem_invariants_genGGRRep_iff_mulVec` (`V^W = \ker A`).

Source discrepancies: None. All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_12846

/-! ### Associated Character, `GenGGRIsoClass`, and Theorem 5.2 -/

section Classification

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Multiplicative `1`-cocycle on `c.assocGraph` sending `(r, t)` to `a_t^r / a_r^t`. -/
@[expose] noncomputable def GenGGRCoeff.assocOneCocycle (c : GenGGRCoeff M) :
    c.assocGraph.OneCocycle ℂˣ where
  toFun d := c.a d.snd d.fst * (c.a d.fst d.snd)⁻¹
  map_symm' d := by
    change c.a d.fst d.snd * (c.a d.snd d.fst)⁻¹ = (c.a d.snd d.fst * (c.a d.fst d.snd)⁻¹)⁻¹
    rw [mul_inv, inv_inv, mul_comm]
@[simp] theorem GenGGRCoeff.assocOneCocycle_apply (c : GenGGRCoeff M) (d : c.assocGraph.Dart) :
    c.assocOneCocycle d = c.a d.snd d.fst * (c.a d.fst d.snd)⁻¹ := rfl

/-- Associated character `χ : H₁(\widetilde{G}) → ℂˣ` of `c : GenGGRCoeff M`. -/
@[expose] noncomputable def GenGGRCoeff.assocChar (c : GenGGRCoeff M) :
    Multiplicative c.assocGraph.FirstHomology →* ℂˣ :=
  c.assocOneCocycle.toHomologyChar
theorem GenGGRCoeff.assocChar_def (c : GenGGRCoeff M) :
    c.assocChar = c.assocOneCocycle.toHomologyChar := rfl

variable (cs : CoxeterSystem M W)

/-- Isomorphism classes of generalized geometric representations of `(W, S)` on `B →₀ ℂ`. -/
abbrev GenGGRIsoClass : Type _ := GGRIsoClass cs

/-- Canonical class in `GenGGRIsoClass cs` determined by `c : GenGGRCoeff M`. -/
noncomputable def genGgrRepIsoClass (c : GenGGRCoeff M) : GenGGRIsoClass cs :=
  Quotient.mk (ggrIsoClassSetoid cs) ⟨genGGRRep cs c, isGeneralizedGeometricRep_genGGRRep cs c⟩
theorem genGgrRepIsoClass_eq_iff (c₁ c₂ : GenGGRCoeff M) :
    genGgrRepIsoClass cs c₁ = genGgrRepIsoClass cs c₂ ↔
      Nonempty ((genGGRRep cs c₁).Equiv (genGGRRep cs c₂)) :=
  Quotient.eq (r := ggrIsoClassSetoid cs)

/-- Canonical map sending any generalized geometric representation `(V, ρ)` to its isomorphism
class in `GenGGRIsoClass cs`. -/
noncomputable def toGenGGRIsoClass {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ W V} (hρ : IsGeneralizedGeometricRep cs ρ) : GenGGRIsoClass cs :=
  toGGRIsoClass cs hρ

private lemma genIntertwining_single_eq_smul {c₁ c₂ : GenGGRCoeff M}
    (φ : (genGGRRep cs c₁).IntertwiningMap (genGGRRep cs c₂)) (s : B) :
    φ (Finsupp.single s 1) = (φ (Finsupp.single s 1) s) • Finsupp.single s 1 := by
  have hact : genGGRRep cs c₂ (cs.simple s) (φ (Finsupp.single s 1)) =
      -(φ (Finsupp.single s 1)) := by
    have h1 := LinearMap.congr_fun (φ.isIntertwining' (cs.simple s)) (Finsupp.single s 1)
    simp only [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap,
      genGGRRep_simple, genSimpleEnd_single_self, map_neg] at h1
    rw [genGGRRep_simple]; exact h1.symm
  have hmem : φ (Finsupp.single s 1) ∈ Submodule.span ℂ {Finsupp.single s (1 : ℂ)} := by
    have hs :=
      (isReflectionAt_genGGRRep_simple cs c₂ s).sub_apply_mem_span (φ (Finsupp.single s 1))
    rw [hact, sub_neg_eq_add, ← two_smul ℂ _] at hs
    simpa using (Submodule.span ℂ {Finsupp.single s (1 : ℂ)}).smul_mem (2⁻¹ : ℂ) hs
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp hmem
  have heval := congrArg (fun f : B →₀ ℂ ↦ f s) hμ
  simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at heval
  exact hμ.symm.trans (by rw [heval])

private lemma genEquiv_single_coeff_ne_zero {c₁ c₂ : GenGGRCoeff M}
    (e : (genGGRRep cs c₁).Equiv (genGGRRep cs c₂)) (s : B) : e (Finsupp.single s 1) s ≠ 0 := by
  intro hz; have hs := genIntertwining_single_eq_smul cs e.toIntertwiningMap s
  change e (Finsupp.single s 1) = (e (Finsupp.single s 1) s) • Finsupp.single s 1 at hs
  rw [hz, zero_smul] at hs
  simpa using congrArg (fun f : B →₀ ℂ ↦ f s) (e.injective (hs.trans (map_zero e).symm))

private noncomputable def genPairIntertwiningMap {c₁ c₂ : GenGGRCoeff M}
    (φ : (genGGRRep cs c₁).IntertwiningMap (genGGRRep cs c₂)) (r t : B) :
    (pairSubrepresentation cs (genGGRRep cs c₁) (isReflectionAt_genGGRRep_simple cs c₁ r)
        (isReflectionAt_genGGRRep_simple cs c₁ t)).toRepresentation.IntertwiningMap
      (pairSubrepresentation cs (genGGRRep cs c₂) (isReflectionAt_genGGRRep_simple cs c₂ r)
        (isReflectionAt_genGGRRep_simple cs c₂ t)).toRepresentation :=
  have hmem : ∀ x ∈ Submodule.span ℂ
      ({Finsupp.single r (1 : ℂ), Finsupp.single t 1} : Set (B →₀ ℂ)),
      φ x ∈ Submodule.span ℂ ({Finsupp.single r (1 : ℂ), Finsupp.single t 1} : Set (B →₀ ℂ)) := by
    intro x hx; obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    rw [map_add, map_smul, map_smul,
      genIntertwining_single_eq_smul cs φ r, genIntertwining_single_eq_smul cs φ t,
      smul_smul, smul_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  { toLinearMap := φ.toLinearMap.restrict fun x hx ↦ by
      rw [pairSubrepresentation_toSubmodule] at hx ⊢; exact hmem x hx
    isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ Subtype.ext <| by
      simpa [Subrepresentation.toRepresentation_apply] using
        LinearMap.congr_fun (φ.isIntertwining' (dihedralPairHom cs r t g)) x.1 }

private noncomputable def genPairEquivOfEquiv {c₁ c₂ : GenGGRCoeff M}
    (e : (genGGRRep cs c₁).Equiv (genGGRRep cs c₂)) (r t : B) :
    (pairSubrepresentation cs (genGGRRep cs c₁) (isReflectionAt_genGGRRep_simple cs c₁ r)
        (isReflectionAt_genGGRRep_simple cs c₁ t)).toRepresentation.Equiv
      (pairSubrepresentation cs (genGGRRep cs c₂) (isReflectionAt_genGGRRep_simple cs c₂ r)
        (isReflectionAt_genGGRRep_simple cs c₂ t)).toRepresentation :=
  let f := genPairIntertwiningMap cs e.toIntertwiningMap r t
  let g := genPairIntertwiningMap cs e.symm.toIntertwiningMap r t
  Representation.Equiv.mk
    (LinearEquiv.ofLinearMap f.toLinearMap g.toLinearMap
      (LinearMap.ext fun x ↦ Subtype.ext (e.apply_symm_apply x.1))
      (LinearMap.ext fun x ↦ Subtype.ext (e.symm_apply_apply x.1)))
    fun y ↦ LinearMap.ext fun x ↦ Subtype.ext <|
      Subtype.ext_iff.mp (LinearMap.congr_fun (f.isIntertwining' y) x)

/-- Equivalent generalized geometric representations `genGGRRep cs c₁` and `genGGRRep cs c₂` have
the same dihedral shape parameters `c₁.toGenGGRShape = c₂.toGenGGRShape`. -/
theorem genGgrRep_equiv_shape_eq {c₁ c₂ : GenGGRCoeff M}
    (e : (genGGRRep cs c₁).Equiv (genGGRRep cs c₂)) : c₁.toGenGGRShape = c₂.toGenGGRShape := by
  rw [GenGGRShape.ext_iff']; intro r t hrt
  exact repOfParam_equiv_iff.mp ⟨(repOfParamEquivGenGgrPair cs c₁ hrt).trans
    ((genPairEquivOfEquiv cs e r t).trans (repOfParamEquivGenGgrPair cs c₂ hrt).symm)⟩

private lemma genIntertwining_adj_coeff_eq {sh : GenGGRShape M} {a₁ a₂ : B → B → ℂˣ}
    {ha₁ : ∀ r, a₁ r r = 1} {ha₂ : ∀ r, a₂ r r = 1}
    (φ : (genGGRRep cs ⟨sh, a₁, ha₁⟩).IntertwiningMap (genGGRRep cs ⟨sh, a₂, ha₂⟩))
    {r t : B} (hadj : sh.assocGraph.Adj r t) :
    (φ (Finsupp.single r 1) r) * (a₁ r t : ℂ) * (a₂ r t : ℂ)⁻¹ =
      (φ (Finsupp.single t 1) t) * (a₁ t r : ℂ) * (a₂ t r : ℂ)⁻¹ := by
  let c₁ : GenGGRCoeff M := ⟨sh, a₁, ha₁⟩; let c₂ : GenGGRCoeff M := ⟨sh, a₂, ha₂⟩
  have hrt : r ≠ t := hadj.ne
  let ψ₁ := repOfParamEquivGenGgrPair cs c₁ hrt; let ψ₂ := repOfParamEquivGenGgrPair cs c₂ hrt
  let Φ : (repOfParam (sh.δ hrt)).IntertwiningMap (repOfParam (sh.δ hrt)) :=
    ψ₂.symm.toIntertwiningMap.comp ((genPairIntertwiningMap cs φ r t).comp ψ₁.toIntertwiningMap)
  obtain ⟨μ, hμ⟩ := (isOfRealType_repOfParam_of_adj sh hadj hrt).exists_smul_eq
    ((repOfParam (sh.δ hrt)).intertwiningAlgEquivEndSubalgebra Φ)
  have hΦ : ∀ (i : Fin 2) (s : B) (a₁_s a₂_s : ℂˣ)
      (hmem : Finsupp.single s (1 : ℂ) ∈ Submodule.span ℂ
        ({Finsupp.single r (1 : ℂ), Finsupp.single t 1} : Set (B →₀ ℂ))),
      (ψ₁ (Pi.single i 1) : B →₀ ℂ) = (a₁_s : ℂ) • Finsupp.single s 1 →
      ψ₂.symm ⟨Finsupp.single s 1, hmem⟩ = ((a₂_s)⁻¹ : ℂ) • Pi.single i 1 →
      φ (Finsupp.single s 1) s * (a₁_s : ℂ) * (a₂_s : ℂ)⁻¹ = μ := by
    intro i s a₁_s a₂_s hmem hψ₁_eq hψ₂_eq
    have hpair : genPairIntertwiningMap cs φ r t (ψ₁ (Pi.single i 1)) =
        ((a₁_s : ℂ) * φ (Finsupp.single s 1) s) • ⟨Finsupp.single s 1, hmem⟩ := by
      apply Subtype.ext; change φ (ψ₁ (Pi.single i 1) : B →₀ ℂ) = _
      rw [hψ₁_eq, map_smul]; conv_lhs => rw [genIntertwining_single_eq_smul cs φ s]
      rw [smul_smul, Submodule.coe_smul]
    have hΦi : Φ (Pi.single i 1) =
        (φ (Finsupp.single s 1) s * (a₁_s : ℂ) * (a₂_s : ℂ)⁻¹) • Pi.single i 1 := by
      change ψ₂.symm (genPairIntertwiningMap cs φ r t (ψ₁ (Pi.single i 1))) = _
      rw [hpair, map_smul, hψ₂_eq, smul_smul]; congr 1; ring
    have hμi : Φ (Pi.single i 1) = μ • Pi.single i 1 := by
      simpa [Representation.coe_intertwiningAlgEquivEndSubalgebra_apply] using
        hμ (Pi.single i 1)
    simpa using congrFun (hΦi.symm.trans hμi) i
  exact (hΦ 0 r (a₁ r t) (a₂ r t) (Submodule.subset_span (by simp))
      (coe_repOfParamEquivGenGgrPair_single_zero cs c₁ hrt)
      (repOfParamEquivGenGgrPair_symm_single_left cs c₂ hrt _)).trans
    (hΦ 1 t (a₁ t r) (a₂ t r) (Submodule.subset_span (by simp))
      (coe_repOfParamEquivGenGgrPair_single_one cs c₁ hrt)
      (repOfParamEquivGenGgrPair_symm_single_right cs c₂ hrt _)).symm

/-- Equivalent generalized geometric representations with the same shape parameters share the same
associated homology character `assocChar`. -/
theorem genGgrRep_equiv_assocChar_eq {sh : GenGGRShape M} {a₁ a₂ : B → B → ℂˣ}
    {ha₁ : ∀ r, a₁ r r = 1} {ha₂ : ∀ r, a₂ r r = 1}
    (e : (genGGRRep cs ⟨sh, a₁, ha₁⟩).Equiv (genGGRRep cs ⟨sh, a₂, ha₂⟩)) :
    (⟨sh, a₁, ha₁⟩ : GenGGRCoeff M).assocChar = (⟨sh, a₂, ha₂⟩ : GenGGRCoeff M).assocChar := by
  change (⟨sh, a₁, ha₁⟩ : GenGGRCoeff M).assocOneCocycle.toHomologyChar =
    (⟨sh, a₂, ha₂⟩ : GenGGRCoeff M).assocOneCocycle.toHomologyChar
  rw [SimpleGraph.OneCocycle.toHomologyChar_eq_iff_gauge]
  refine ⟨fun s ↦ Units.mk0 (e (Finsupp.single s 1) s) (genEquiv_single_coeff_ne_zero cs e s),
    fun d ↦ ?_⟩
  have hu := genIntertwining_adj_coeff_eq cs e.toIntertwiningMap d.adj
  simp only [GenGGRCoeff.assocOneCocycle_apply]
  apply Units.val_inj.mp; simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
  field_simp [Units.ne_zero] at hu ⊢; linear_combination hu

/-- Invariance of the Sigma pair `(c.toGenGGRShape, c.assocChar)` under equivalence of
`genGGRRep cs c`. -/
theorem genGgrRep_equiv_sigma_eq {c₁ c₂ : GenGGRCoeff M}
    (e : (genGGRRep cs c₁).Equiv (genGGRRep cs c₂)) : (⟨c₁.toGenGGRShape, c₁.assocChar⟩ :
        (sh : GenGGRShape M) × (Multiplicative sh.assocGraph.FirstHomology →* ℂˣ)) =
      ⟨c₂.toGenGGRShape, c₂.assocChar⟩ := by
  have hsh : c₁.toGenGGRShape = c₂.toGenGGRShape := genGgrRep_equiv_shape_eq cs e
  cases c₁ with | mk sh₁ a₁ ha₁ =>
  cases c₂ with | mk sh₂ a₂ ha₂ =>
  dsimp only at hsh e; subst hsh
  exact Sigma.ext rfl (heq_of_eq (genGgrRep_equiv_assocChar_eq cs e))

private noncomputable def diagLinearEquivGen {R : Type*} [CommRing R] (f : B → Rˣ) :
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

/-- Every pair `(sh, χ)` of a general dihedral shape and a homology character on `sh.assocGraph`
is realized by some gluing scalar family `(a, ha)`. -/
theorem exists_genGgrCoeff_of_shape_char (sh : GenGGRShape M)
    (χ : Multiplicative sh.assocGraph.FirstHomology →* ℂˣ) :
    ∃ (a : B → B → ℂˣ) (ha : ∀ r, a r r = 1), (⟨sh, a, ha⟩ : GenGGRCoeff M).assocChar = χ := by
  classical
  obtain ⟨w, hw⟩ :=
    SimpleGraph.OneCocycle.toHomologyChar_surjective (G := sh.assocGraph) (Γ := ℂˣ) χ
  let a : B → B → ℂˣ := fun r t ↦
    if h : sh.assocGraph.Adj r t ∧ WellOrderingRel t r then w ⟨(t, r), h.1.symm⟩ else 1
  refine ⟨a, fun r ↦ by simp [a], ?_⟩
  rw [← hw, GenGGRCoeff.assocChar_def]; congr 1; ext ⟨⟨r, t⟩, hadj⟩
  simp only [GenGGRCoeff.assocOneCocycle_apply, a]
  rcases trichotomous_of WellOrderingRel r t with hrt | rfl | htr
  · have hnot := asymm_of WellOrderingRel hrt
    simp [hadj, hadj.symm, hrt, hnot]
  · exact absurd rfl hadj.ne
  · have hnot := asymm_of WellOrderingRel htr
    simp only [hadj, hadj.symm, htr, hnot, and_self, and_false, ↓reduceDIte, one_mul]
    rw [show (⟨(t, r), hadj.symm⟩ : sh.assocGraph.Dart) =
      (⟨(r, t), hadj⟩ : sh.assocGraph.Dart).symm from rfl, w.map_symm, inv_inv]

/-- Sigma-type existence of `GenGGRCoeff M` realizing `(sh, χ)`. -/
theorem exists_genGgrCoeff_sigma_eq (sh : GenGGRShape M)
    (χ : Multiplicative sh.assocGraph.FirstHomology →* ℂˣ) : ∃ c : GenGGRCoeff M,
      (⟨c.toGenGGRShape, c.assocChar⟩ :
          (sh' : GenGGRShape M) × (Multiplicative sh'.assocGraph.FirstHomology →* ℂˣ)) =
        ⟨sh, χ⟩ := by
  obtain ⟨a, ha, hχ⟩ := exists_genGgrCoeff_of_shape_char sh χ
  exact ⟨⟨sh, a, ha⟩, Sigma.ext rfl (heq_of_eq hχ)⟩

/-- Diagonal basis rescaling equivalence between two general GGR representations sharing the same
shape `sh` and homology character `assocChar`. -/
noncomputable def genGgrRepEquivOfAssocCharEq {sh : GenGGRShape M} {a₁ a₂ : B → B → ℂˣ}
    {ha₁ : ∀ r, a₁ r r = 1} {ha₂ : ∀ r, a₂ r r = 1}
    (hχ : (⟨sh, a₁, ha₁⟩ : GenGGRCoeff M).assocChar =
      (⟨sh, a₂, ha₂⟩ : GenGGRCoeff M).assocChar) :
    (genGGRRep cs ⟨sh, a₁, ha₁⟩).Equiv (genGGRRep cs ⟨sh, a₂, ha₂⟩) := by
  let c₁ : GenGGRCoeff M := ⟨sh, a₁, ha₁⟩; let c₂ : GenGGRCoeff M := ⟨sh, a₂, ha₂⟩
  have hgauge := (SimpleGraph.OneCocycle.toHomologyChar_eq_iff_gauge
    c₁.assocOneCocycle c₂.assocOneCocycle).mp hχ
  let f : B → ℂˣ := hgauge.choose
  have hf : ∀ d : sh.assocGraph.Dart,
      f d.fst * c₂.assocOneCocycle d = f d.snd * c₁.assocOneCocycle d := hgauge.choose_spec
  have hdiag : ∀ s : B,
      diagLinearEquivGen f (Finsupp.single s 1) = (f s : ℂ) • Finsupp.single s 1 := fun s ↦ by
    change (Finsupp.linearCombination ℂ fun s ↦ (f s : ℂ) • Finsupp.single s 1)
      (Finsupp.single s 1) = _; rw [Finsupp.linearCombination_single, one_smul]
  refine Representation.Equiv.mk (diagLinearEquivGen f) fun w ↦
    cs.simple_induction (p := fun y ↦ (diagLinearEquivGen f).toLinearMap ∘ₗ genGGRRep cs c₁ y =
      genGGRRep cs c₂ y ∘ₗ (diagLinearEquivGen f).toLinearMap) w
      (fun r ↦ Finsupp.basisSingleOne.ext fun t ↦ ?_) (by simp [Module.End.one_eq_id])
      (fun w₁ w₂ h₁ h₂ ↦ by
        rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          ← LinearMap.comp_assoc, h₁, LinearMap.comp_assoc, h₂, ← LinearMap.comp_assoc])
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.coe_basisSingleOne,
    genGGRRep_simple]
  by_cases hrt : r = t
  · subst hrt
    rw [hdiag, genSimpleEnd_single_self, map_neg, hdiag, map_smul, genSimpleEnd_single_self,
      smul_neg]
  · simp only [genSimpleEnd_single_of_ne c₁ hrt, genSimpleEnd_single_of_ne c₂ hrt, map_add,
      map_smul, hdiag, smul_add, smul_smul]; congr 2
    by_cases hadj : sh.assocGraph.Adj r t
    · have hd := congrArg Units.val (hf ⟨(r, t), hadj⟩)
      simp only [GenGGRCoeff.assocOneCocycle_apply, c₁, c₂, Units.val_mul,
        Units.val_inv_eq_inv_val] at hd
      have hc : (f r : ℂ) * ((a₁ r t : ℂ) / (a₁ t r : ℂ)) =
          (f t : ℂ) * ((a₂ r t : ℂ) / (a₂ t r : ℂ)) := by
        field_simp [Units.ne_zero] at hd ⊢; linear_combination hd
      dsimp only [c₁, c₂]; linear_combination dihedralCoeff (sh.δ hrt) * hc
    · dsimp only [c₁, c₂]; rw [sh.dihedralCoeff_eq_zero_of_not_adj hrt hadj]; ring

/-- Unbundled equivalence criterion for general generalized geometric representations. -/
theorem genGgrRep_equiv_iff {c₁ c₂ : GenGGRCoeff M} :
    Nonempty ((genGGRRep cs c₁).Equiv (genGGRRep cs c₂)) ↔ (⟨c₁.toGenGGRShape, c₁.assocChar⟩ :
          (sh : GenGGRShape M) × (Multiplicative sh.assocGraph.FirstHomology →* ℂˣ)) =
        ⟨c₂.toGenGGRShape, c₂.assocChar⟩ := by
  refine ⟨fun ⟨e⟩ ↦ genGgrRep_equiv_sigma_eq cs e, fun h ↦ ?_⟩
  cases c₁ with | mk sh₁ a₁ ha₁ =>
  cases c₂ with | mk sh₂ a₂ ha₂ =>
  have hsh : sh₁ = sh₂ := congrArg Sigma.fst h; subst hsh
  exact ⟨genGgrRepEquivOfAssocCharEq cs (eq_of_heq ((Sigma.ext_iff.mp h).2))⟩

/-- Explicit bijection between isomorphism classes of general generalized geometric
representations `GenGGRIsoClass cs` (allowing `M r t = 0`) and pairs `(sh, χ)` of dihedral shape
parameters and homology characters on `sh.assocGraph`. -/
noncomputable def genGgrClassificationEquiv : GenGGRIsoClass cs ≃
    (sh : GenGGRShape M) × (Multiplicative sh.assocGraph.FirstHomology →* ℂˣ) where
  toFun := Quotient.lift
    (fun ρ ↦ let c := (exists_genGgrCoeff_equiv_of_isGeneralizedGeometricRep cs ρ.2).choose
      ⟨c.toGenGGRShape, c.assocChar⟩)
    (fun ρ₁ ρ₂ ⟨e⟩ ↦ by
      obtain ⟨e₁⟩ := (exists_genGgrCoeff_equiv_of_isGeneralizedGeometricRep cs ρ₁.2).choose_spec
      obtain ⟨e₂⟩ := (exists_genGgrCoeff_equiv_of_isGeneralizedGeometricRep cs ρ₂.2).choose_spec
      exact genGgrRep_equiv_sigma_eq cs (e₁.symm.trans (e.trans e₂)))
  invFun p := genGgrRepIsoClass cs (exists_genGgrCoeff_sigma_eq p.1 p.2).choose
  left_inv q := Quotient.inductionOn q fun ρ ↦ by
    let c₁ := (exists_genGgrCoeff_equiv_of_isGeneralizedGeometricRep cs ρ.2).choose
    obtain ⟨e₁⟩ := (exists_genGgrCoeff_equiv_of_isGeneralizedGeometricRep cs ρ.2).choose_spec
    obtain ⟨e₂⟩ := (genGgrRep_equiv_iff cs).mpr
      (exists_genGgrCoeff_sigma_eq c₁.toGenGGRShape c₁.assocChar).choose_spec
    exact Quotient.sound ⟨e₂.trans e₁.symm⟩
  right_inv := fun ⟨sh, χ⟩ ↦ by
    let c₁ := (exists_genGgrCoeff_sigma_eq sh χ).choose
    obtain ⟨e₂⟩ := (exists_genGgrCoeff_equiv_of_isGeneralizedGeometricRep cs
      (isGeneralizedGeometricRep_genGGRRep cs c₁)).choose_spec
    exact (genGgrRep_equiv_sigma_eq cs e₂.symm).trans
      (exists_genGgrCoeff_sigma_eq sh χ).choose_spec

@[simp] theorem genGgrClassificationEquiv_genGgrRepIsoClass (c : GenGGRCoeff M) :
    genGgrClassificationEquiv cs (genGgrRepIsoClass cs c) = ⟨c.toGenGGRShape, c.assocChar⟩ := by
  dsimp only [genGgrClassificationEquiv, genGgrRepIsoClass]
  obtain ⟨e⟩ := (exists_genGgrCoeff_equiv_of_isGeneralizedGeometricRep cs
    (isGeneralizedGeometricRep_genGGRRep cs c)).choose_spec
  exact genGgrRep_equiv_sigma_eq cs e.symm

@[simp] theorem genGgrClassificationEquiv_symm_apply_coeff (c : GenGGRCoeff M) :
    (genGgrClassificationEquiv cs).symm ⟨c.toGenGGRShape, c.assocChar⟩ =
      genGgrRepIsoClass cs c := by
  apply (genGgrClassificationEquiv cs).injective
  rw [Equiv.apply_symm_apply, genGgrClassificationEquiv_genGgrRepIsoClass]

private lemma genEndSubalgebra_single_eq_smul (c : GenGGRCoeff M)
    (f : (genGGRRep cs c).endSubalgebra) (s : B) :
    f.1 (Finsupp.single s 1) = (f.1 (Finsupp.single s 1) s) • Finsupp.single s 1 := by
  have h := genIntertwining_single_eq_smul cs
    ((genGGRRep cs c).intertwiningAlgEquivEndSubalgebra.symm f) s
  simpa only [← Representation.IntertwiningMap.coe_toLinearMap,
    Representation.toLinearMap_intertwiningAlgEquivEndSubalgebra_symm_apply] using h

private lemma genEndSubalgebra_coeff_eq_of_reachable (c : GenGGRCoeff M)
    (f : (genGGRRep cs c).endSubalgebra) {r t : B} (h : c.assocGraph.Reachable r t) :
    f.1 (Finsupp.single r 1) r = f.1 (Finsupp.single t 1) t := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons u v _ huv _ ih =>
    rw [← ih]
    let φ := (genGGRRep cs c).intertwiningAlgEquivEndSubalgebra.symm f
    have hstep := genIntertwining_adj_coeff_eq cs (sh := c.toGenGGRShape)
      (a₁ := c.a) (a₂ := c.a) (ha₁ := c.a_diag) (ha₂ := c.a_diag) φ huv
    have hu : (c.a u v : ℂ) * (c.a u v : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Units.ne_zero _)
    have hv : (c.a v u : ℂ) * (c.a v u : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Units.ne_zero _)
    simpa only [φ, ← Representation.IntertwiningMap.coe_toLinearMap,
      Representation.toLinearMap_intertwiningAlgEquivEndSubalgebra_symm_apply,
      mul_assoc, hu, hv, mul_one] using hstep

private noncomputable def diagConnectedEndGen (c : GenGGRCoeff M)
    (φ : c.assocGraph.ConnectedComponent → ℂ) : (genGGRRep cs c).endSubalgebra where
  val := Finsupp.linearCombination ℂ fun s : B ↦
    φ (c.assocGraph.connectedComponentMk s) • Finsupp.single s 1
  property := (Representation.mem_endSubalgebra_iff).mpr fun g ↦
    cs.simple_induction
      (p := fun y ↦
        (Finsupp.linearCombination ℂ fun s : B ↦
          φ (c.assocGraph.connectedComponentMk s) • Finsupp.single s 1) ∘ₗ genGGRRep cs c y =
        genGGRRep cs c y ∘ₗ (Finsupp.linearCombination ℂ fun s : B ↦
          φ (c.assocGraph.connectedComponentMk s) • Finsupp.single s 1)) g
      (fun r ↦ Finsupp.basisSingleOne.ext fun t ↦ by
        simp only [LinearMap.comp_apply, Finsupp.coe_basisSingleOne,
          Finsupp.linearCombination_single, one_smul, genGGRRep_simple]
        by_cases hrt : r = t
        · subst hrt
          rw [genSimpleEnd_single_self, map_neg, Finsupp.linearCombination_single, one_smul,
            map_smul, genSimpleEnd_single_self, smul_neg]
        · rw [genSimpleEnd_single_of_ne c hrt, map_add, map_smul, map_smul,
            Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
            one_smul, genSimpleEnd_single_of_ne c hrt, smul_add, smul_smul, smul_smul]
          congr 2
          by_cases hadj : c.assocGraph.Adj r t
          · rw [SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable, mul_comm]
          · rw [c.dihedralCoeff_eq_zero_of_not_adj hrt hadj]; ring)
      (by simp [Module.End.one_eq_id])
      (fun w₁ w₂ h₁ h₂ ↦ by
        rw [map_mul, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, h₁,
          LinearMap.comp_assoc, h₂, ← LinearMap.comp_assoc])

/-- Explicit `ℂ`-algebra isomorphism identifying `(genGGRRep cs c).endSubalgebra` with
`c.assocGraph.ConnectedComponent → ℂ` (allowing `M r t = 0`). -/
noncomputable def genGgrEndSubalgebraEquiv (c : GenGGRCoeff M) :
    (genGGRRep cs c).endSubalgebra ≃ₐ[ℂ] (c.assocGraph.ConnectedComponent → ℂ) where
  toFun f C := Quot.liftOn C (fun s ↦ f.1 (Finsupp.single s 1) s) fun _ _ h ↦
    genEndSubalgebra_coeff_eq_of_reachable cs c f (SimpleGraph.ConnectedComponent.exact
      (SimpleGraph.ConnectedComponent.sound h))
  invFun φ := diagConnectedEndGen cs c φ
  left_inv f := Subtype.ext <| Finsupp.basisSingleOne.ext fun s ↦ by
    simp only [Finsupp.coe_basisSingleOne]
    change (Finsupp.linearCombination ℂ fun s' : B ↦
      f.1 (Finsupp.single s' 1) s' • Finsupp.single s' 1) (Finsupp.single s 1) =
        f.1 (Finsupp.single s 1)
    rw [Finsupp.linearCombination_single, one_smul]
    exact (genEndSubalgebra_single_eq_smul cs c f s).symm
  right_inv φ := funext fun C ↦ C.ind fun s ↦ by
    change (diagConnectedEndGen cs c φ).1 (Finsupp.single s 1) s =
      φ (c.assocGraph.connectedComponentMk s)
    simp [diagConnectedEndGen]
  map_mul' f₁ f₂ := funext fun C ↦ C.ind fun s ↦ by
    change (f₁.1 (f₂.1 (Finsupp.single s 1))) s =
      f₁.1 (Finsupp.single s 1) s * f₂.1 (Finsupp.single s 1) s
    nth_rw 1 [genEndSubalgebra_single_eq_smul cs c f₂ s]
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  map_add' f₁ f₂ := funext fun C ↦ C.ind fun s ↦ by
    change (f₁.1 + f₂.1) (Finsupp.single s 1) s =
      f₁.1 (Finsupp.single s 1) s + f₂.1 (Finsupp.single s 1) s; simp
  commutes' a := funext fun C ↦ C.ind fun s ↦ by
    change (algebraMap ℂ (genGGRRep cs c).endSubalgebra a : Module.End ℂ (B →₀ ℂ))
      (Finsupp.single s 1) s = a
    rw [Representation.coe_algebraMap_endSubalgebra_apply, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]

@[simp] theorem genGgrEndSubalgebraEquiv_apply (c : GenGGRCoeff M)
    (f : (genGGRRep cs c).endSubalgebra) (s : B) :
    genGgrEndSubalgebraEquiv cs c f (c.assocGraph.connectedComponentMk s) =
      f.1 (Finsupp.single s 1) s := by
  dsimp only [genGgrEndSubalgebraEquiv]; rfl

/-- When `c.assocGraph` is connected, every `W`-equivariant endomorphism of `genGGRRep cs c` is
scalar (`Representation.IsOfRealType`). -/
theorem isOfRealType_genGGRRep_of_connected (c : GenGGRCoeff M) (hconn : c.assocGraph.Connected) :
    (genGGRRep cs c).IsOfRealType := by
  have : Nonempty B := hconn.nonempty
  let pt : c.assocGraph.ConnectedComponent :=
    c.assocGraph.connectedComponentMk (Classical.arbitrary B)
  have hsub : ∀ C : c.assocGraph.ConnectedComponent, C = pt := fun C ↦
    C.ind fun u ↦ SimpleGraph.ConnectedComponent.sound (hconn u (Classical.arbitrary B))
  let eScalar : (c.assocGraph.ConnectedComponent → ℂ) ≃ₐ[ℂ] ℂ :=
    { toFun := fun φ ↦ φ pt, invFun := fun z _ ↦ z,
      left_inv := fun φ ↦ funext fun C ↦ by rw [hsub C], right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  exact (Representation.isOfRealType_iff_nonempty_algEquiv_self _).mpr
    ⟨((genGgrEndSubalgebraEquiv cs c).trans eScalar).symm⟩

end Classification

/-! ### Theorem 5.3 (`thm-R1-gen`): General R-Representations -/

section RRepresentations

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma eq_infZ_four_of_pair_relations {p : GenDihedralParam 0}
    (c₀ c₁ : ℂ) (hne : c₀ ≠ 0 ∨ c₁ ≠ 0) (hsr0 : dihedralCoeff p * c₀ + c₁ = -c₁)
    (hsr1 : c₀ + dihedralCoeff p.swap * c₁ = -c₀) : p = .infZ rfl 4 := by
  have h0 : dihedralCoeff p * c₀ = -2 * c₁ := by linear_combination hsr0
  have h1 : dihedralCoeff p.swap * c₁ = -2 * c₀ := by linear_combination hsr1
  cases p with
  | fin hm _ _ _ => exact absurd rfl hm
  | infRT _ =>
    simp only [GenDihedralParam.swap_infRT, dihedralCoeff_infTR, dihedralCoeff_infRT,
      zero_mul, one_mul] at h0 h1
    rcases hne with h | h
    · exact absurd (by linear_combination h1 / 2) h
    · exact absurd (by linear_combination (h0 - h1 / 2) / 2) h
  | infTR _ =>
    simp only [GenDihedralParam.swap_infTR, dihedralCoeff_infTR, dihedralCoeff_infRT,
      zero_mul, one_mul] at h0 h1
    rcases hne with h | h
    · exact absurd (by linear_combination (h1 - h0 / 2) / 2) h
    · exact absurd (by linear_combination h0 / 2) h
  | infZ _ z =>
    simp only [GenDihedralParam.swap_infZ, dihedralCoeff_infZ] at h0 h1
    set u := canonicalSqrt z
    have hsq : ∀ a b : ℂ, u * a = -2 * b → u * b = -2 * a → (z - 4) * a = 0 := fun a b ha hb ↦ by
      calc (z - 4) * a = (u ^ 2 - 4) * a := by rw [canonicalSqrt_sq]
        _ = u * (u * a) - 4 * a := by ring
        _ = -2 * (u * b) - 4 * a := by rw [ha]; ring
        _ = 0 := by rw [hb]; ring
    have hz4 : z = 4 := by
      rcases hne with h0' | h1'
      · exact sub_eq_zero.mp ((mul_eq_zero.mp (hsq c₀ c₁ h0 h1)).resolve_right h0')
      · exact sub_eq_zero.mp ((mul_eq_zero.mp (hsq c₁ c₀ h1 h0)).resolve_right h1')
    subst hz4; rfl

/-- Among `p : GenDihedralParam 0`, only `.infZ rfl 4` admits a surjective intertwining map onto
the sign representation `signRepInf` of `DihedralGroup 0`. -/
theorem eq_infZ_four_of_surj_intertwiningMap_signRepInf {p : GenDihedralParam 0}
    (f : (repOfParam p).IntertwiningMap signRepInf) (hf : Function.Surjective f) :
    p = .infZ rfl 4 := by
  have hne : f (Pi.single 0 1) ≠ 0 ∨ f (Pi.single 1 1) ≠ 0 := by
    by_contra h0; push Not at h0; obtain ⟨v, hv⟩ := hf 1
    have hfv : f v = 0 := by
      rw [show v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 from
        funext_fin_two (by simp) (by simp)]; simp [h0.1, h0.2]
    exact one_ne_zero (hv.symm.trans hfv)
  have hsr0 : dihedralCoeff p * f (Pi.single 0 1) + f (Pi.single 1 1) = -f (Pi.single 1 1) := by
    have h := LinearMap.congr_fun (f.isIntertwining' (.sr 0)) (Pi.single 1 1)
    simp only [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap,
      repOfParam_sr_zero_single_one, map_add, map_smul, smul_eq_mul, signRepInf_sr_zero] at h
    simpa using h
  have hsr1 : f (Pi.single 0 1) + dihedralCoeff p.swap * f (Pi.single 1 1) =
      -f (Pi.single 0 1) := by
    have h := LinearMap.congr_fun (f.isIntertwining' (.sr 1)) (Pi.single 0 1)
    simp only [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap,
      repOfParam_sr_one_single_zero, map_add, map_smul, smul_eq_mul, signRepInf_sr_one] at h
    simpa using h
  exact eq_infZ_four_of_pair_relations _ _ hne hsr0 hsr1

private lemma surj_intertwining_single_eq_units_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ W V} {α : B → V} (hα : ∀ s, IsReflectionAt (ρ (cs.simple s)) (α s))
    {c : GenGGRCoeff M} (π : (genGGRRep cs c).IntertwiningMap ρ) (hπ : Function.Surjective π)
    (s : B) : ∃ u : ℂˣ, π (Finsupp.single s 1) = (u : ℂ) • α s := by
  have hact : ρ (cs.simple s) (π (Finsupp.single s 1)) = -(π (Finsupp.single s 1)) := by
    have h1 := LinearMap.congr_fun (π.isIntertwining' (cs.simple s)) (Finsupp.single s 1)
    simp only [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap,
      genGGRRep_simple, genSimpleEnd_single_self, map_neg] at h1; exact h1.symm
  have hmem : π (Finsupp.single s 1) ∈ Submodule.span ℂ {α s} := by
    have hs := (hα s).sub_apply_mem_span (π (Finsupp.single s 1))
    rw [hact, sub_neg_eq_add, ← two_smul ℂ _] at hs
    simpa using (Submodule.span ℂ {α s}).smul_mem (2⁻¹ : ℂ) hs
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp hmem
  have hu0 : u ≠ 0 := by
    rintro rfl; rw [zero_smul] at hu
    have hfix_single : ∀ t : B, ρ (cs.simple s) (π (Finsupp.single t 1)) =
        π (Finsupp.single t 1) := fun t ↦ by
      by_cases hst : s = t
      · subst hst; rw [← hu, map_zero]
      · have h1 := LinearMap.congr_fun (π.isIntertwining' (cs.simple s)) (Finsupp.single t 1)
        simp only [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap,
          genGGRRep_simple, genSimpleEnd_single_of_ne c hst, map_add, map_smul, ← hu, smul_zero,
          add_zero] at h1; exact h1.symm
    have hfix_all : ∀ v : V, ρ (cs.simple s) v = v := fun v ↦ by
      obtain ⟨w, rfl⟩ := hπ v
      induction w using Finsupp.induction with
      | zero => simp
      | single_add t b w' _ _ ih =>
        rw [map_add, map_add, ih, ← Finsupp.smul_single_one, map_smul, map_smul, hfix_single t]
    have hneg := (hα s).apply_self; rw [hfix_all (α s)] at hneg
    have h2 : (2 : ℂ) • α s = 0 := by rw [two_smul]; nth_rw 2 [hneg]; exact add_neg_cancel _
    exact (hα s).ne_zero ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
  exact ⟨Units.mk0 u hu0, hu.symm⟩

/-- For any surjective intertwining map `π : genGGRRep cs c → ρ` onto an R-representation `ρ`,
the group `W` acts trivially on `π.ker`. -/
theorem trivial_action_ker_of_surj_intertwiningMap {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ W V} (hρ : IsRRep cs ρ) {c : GenGGRCoeff M}
    (π : (genGGRRep cs c).IntertwiningMap ρ) (hπ : Function.Surjective π)
    (w : W) {v : B →₀ ℂ} (hv : v ∈ π.ker) : genGGRRep cs c w v = v := by
  obtain ⟨α, hα, -, -⟩ := isRRep_iff.mp hρ
  have hsingle_ne : ∀ s : B, π (Finsupp.single s 1) ≠ 0 := fun s hz ↦ by
    obtain ⟨u, hu⟩ := surj_intertwining_single_eq_units_smul cs hα π hπ s
    exact (hα s).ne_zero ((smul_eq_zero.mp (hu.symm.trans hz)).resolve_left (Units.ne_zero u))
  have hsimple : ∀ s : B, genGGRRep cs c (cs.simple s) v = v := fun s ↦ by
    by_contra hne
    obtain ⟨c₀, hc₀, hvc⟩ :=
      ((isReflectionAt_genGGRRep_simple cs c s).ne_self_iff_apply_sub_ne_zero v).mp hne
    have hmem : v - genGGRRep cs c (cs.simple s) v ∈ π.ker :=
      π.ker.toSubmodule.sub_mem hv (π.ker.apply_mem_toSubmodule (cs.simple s) hv)
    rw [hvc, Representation.IntertwiningMap.mem_ker, map_smul, smul_eq_zero] at hmem
    exact hsingle_ne s (hmem.resolve_left hc₀)
  exact cs.simple_induction (p := fun y ↦ genGGRRep cs c y v = v) w
    hsimple (by simp) (fun w₁ w₂ h₁ h₂ ↦ by rw [map_mul, mul_apply_eq_comp, h₂, h₁])

private lemma not_linearIndependent_pair_exists_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) (hli : ¬ LinearIndependent ℂ ![u, v]) :
    ∃ q : ℂˣ, v = (q : ℂ) • u := by
  have hprop : v ∈ Submodule.span ℂ {u} := by
    by_contra hnot; apply hli; rw [Fintype.linearIndependent_iff]; intro f hf
    have hf' : f 0 • u + f 1 • v = 0 := by simpa [Fin.sum_univ_two] using hf
    have hf1 : f 1 = 0 := by
      by_contra h1; apply hnot; rw [Submodule.mem_span_singleton]
      refine ⟨-(f 1)⁻¹ * f 0, ?_⟩
      have := congrArg ((f 1)⁻¹ • ·) hf'
      simp only [smul_add, smul_smul, inv_mul_cancel₀ h1, one_smul, smul_zero] at this
      rw [eq_neg_of_add_eq_zero_right this]; module
    have hf0 : f 0 = 0 := by
      rw [hf1, zero_smul, add_zero] at hf'; exact (smul_eq_zero.mp hf').resolve_right hu
    intro i; fin_cases i <;> assumption
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hprop
  have hq0 : q ≠ 0 := by rintro rfl; rw [zero_smul] at hq; exact hv hq.symm
  exact ⟨Units.mk0 q hq0, hq.symm⟩

private lemma exists_rrep_pair_coeff {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ W V} {r t : B} (hrt : r ≠ t)
    {α : B → V} (hα : ∀ s, IsReflectionAt (ρ (cs.simple s)) (α s))
    (hli_cond : M r t ≠ 0 → LinearIndependent ℂ ![α r, α t]) :
    ∃ (p : GenDihedralParam (M r t)) (a_r a_t : ℂˣ),
      ρ (cs.simple r) (α t) = α t + (((a_r : ℂ) / (a_t : ℂ)) * dihedralCoeff p) • α r ∧
      ρ (cs.simple t) (α r) = α r + (((a_t : ℂ) / (a_r : ℂ)) * dihedralCoeff p.swap) • α t := by
  by_cases hli : LinearIndependent ℂ ![α r, α t]
  · obtain ⟨p, a_r, a_t, ψ, hψr, hψt⟩ :=
      exists_repOfParam_equiv_pairSubrepresentation cs hrt (hα r) (hα t) hli
    exact ⟨p, a_r, a_t, pair_action_of_equiv_repOfParam cs ψ hψr hψt⟩
  · have hm : M r t = 0 := by_contra fun hm0 ↦ hli (hli_cond hm0)
    obtain ⟨q, hq⟩ := not_linearIndependent_pair_exists_smul (hα r).ne_zero (hα t).ne_zero hli
    have h4 : canonicalSqrt (4 : ℂ) = 2 := by
      rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, canonicalSqrt_of_nonneg (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    set q' : ℂ := (q : ℂ); have hq0 : q' ≠ 0 := Units.ne_zero q
    refine ⟨.infZ hm 4, Units.mk0 (-q') (neg_ne_zero.mpr hq0), 1, ?_, ?_⟩
    · conv_lhs => rw [hq, map_smul, (hα r).apply_self]
      rw [hq, Units.val_mk0, Units.val_one, div_one, dihedralCoeff_infZ, h4]; module
    · have hαr_eq : α r = q'⁻¹ • α t := by rw [hq, smul_smul, inv_mul_cancel₀ hq0, one_smul]
      conv_lhs => rw [hαr_eq, map_smul, (hα t).apply_self]
      rw [Units.val_mk0, Units.val_one, GenDihedralParam.swap_infZ, dihedralCoeff_infZ, h4]
      have hsc : -q'⁻¹ = q'⁻¹ + (1 / -q' * 2) := by field_simp; ring
      rw [smul_neg, ← neg_smul, hsc, add_smul, hαr_eq]

/-- Every R-representation `ρ` is a quotient of `genGGRRep cs c` for some `c : GenGGRCoeff M`
via a surjective `W`-intertwining map. -/
theorem exists_genGgr_surj_of_isRRep {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ W V} (hρ : IsRRep cs ρ) :
    ∃ (c : GenGGRCoeff M) (π : (genGGRRep cs c).IntertwiningMap ρ), Function.Surjective π := by
  obtain ⟨α, hα, hspan, hli⟩ := isRRep_iff.mp hρ
  obtain ⟨c, hint⟩ := exists_genGgrCoeff_intertwine_linearCombination cs hα fun {r t} hrt ↦
    exists_rrep_pair_coeff cs hrt hα (hli r t hrt)
  refine ⟨c, ⟨Finsupp.linearCombination ℂ α, hint⟩, ?_⟩
  change Function.Surjective (Finsupp.linearCombination ℂ α)
  rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
  rintro _ ⟨s, rfl⟩; exact ⟨Finsupp.single s 1, by simp⟩

private noncomputable def surjPairEquivOfLinearIndependent {V : Type*} [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ W V} {α : B → V}
    (hα : ∀ s, IsReflectionAt (ρ (cs.simple s)) (α s)) {r t : B} (hrt : r ≠ t)
    (hli_rt : LinearIndependent ℂ ![α r, α t]) (c₀ : GenGGRCoeff M)
    (π₀ : (genGGRRep cs c₀).IntertwiningMap ρ) (u₀ : B → ℂˣ)
    (hu₀ : ∀ s : B, π₀ (Finsupp.single s 1) = (u₀ s : ℂ) • α s) : (repOfParam (c₀.δ hrt)).Equiv
      (pairSubrepresentation cs ρ (hα r) (hα t)).toRepresentation :=
  let P₀ := pairSubrepresentation cs (genGGRRep cs c₀)
    (isReflectionAt_genGGRRep_simple cs c₀ r) (isReflectionAt_genGGRRep_simple cs c₀ t)
  let P := pairSubrepresentation cs ρ (hα r) (hα t)
  have hmem : ∀ x ∈ P₀.toSubmodule, π₀ x ∈ P.toSubmodule := fun x hx ↦ by
    dsimp only [P₀, P] at hx ⊢; rw [pairSubrepresentation_toSubmodule] at hx ⊢
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    rw [map_add, map_smul, map_smul, hu₀ r, hu₀ t, smul_smul, smul_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  let φ : P₀.toRepresentation.IntertwiningMap P.toRepresentation :=
    { toLinearMap := π₀.toLinearMap.restrict hmem
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ Subtype.ext <| by
        simpa [Subrepresentation.toRepresentation_apply] using
          LinearMap.congr_fun (π₀.isIntertwining' (dihedralPairHom cs r t g)) x.1 }
  have hbij : Function.Bijective φ := by
    refine ⟨fun x y hxy ↦ ?_, ?_⟩
    · obtain ⟨a₁, b₁, hx⟩ := Submodule.mem_span_pair.mp x.2
      obtain ⟨a₂, b₂, hy⟩ := Submodule.mem_span_pair.mp y.2
      have heq : (π₀ (x : B →₀ ℂ) : V) = π₀ (y : B →₀ ℂ) := congrArg Subtype.val hxy
      rw [← hx, ← hy, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        hu₀ r, hu₀ t, smul_smul, smul_smul, smul_smul, smul_smul] at heq
      have hlin := Fintype.linearIndependent_iff.mp hli_rt
        ![(a₁ - a₂) * (u₀ r : ℂ), (b₁ - b₂) * (u₀ t : ℂ)] (by simpa [Fin.sum_univ_two] using
          (calc ((a₁ - a₂) * (u₀ r : ℂ)) • α r + ((b₁ - b₂) * (u₀ t : ℂ)) • α t
              = ((a₁ * (u₀ r : ℂ)) • α r + (b₁ * (u₀ t : ℂ)) • α t) -
                  ((a₂ * (u₀ r : ℂ)) • α r + (b₂ * (u₀ t : ℂ)) • α t) := by module
            _ = 0 := sub_eq_zero.mpr heq))
      exact Subtype.ext (by
        rw [← hx, ← hy,
          sub_eq_zero.mp ((mul_eq_zero.mp (hlin 0)).resolve_right (Units.ne_zero _)),
          sub_eq_zero.mp ((mul_eq_zero.mp (hlin 1)).resolve_right (Units.ne_zero _))])
    · rintro ⟨y, hy⟩; obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
      refine ⟨⟨(a * ((u₀ r)⁻¹ : ℂ)) • Finsupp.single r 1 +
          (b * ((u₀ t)⁻¹ : ℂ)) • Finsupp.single t 1,
        Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩, Subtype.ext ?_⟩
      change π₀ ((a * ((u₀ r)⁻¹ : ℂ)) • Finsupp.single r 1 +
        (b * ((u₀ t)⁻¹ : ℂ)) • Finsupp.single t 1) = a • α r + b • α t
      rw [map_add, map_smul, map_smul, hu₀ r, hu₀ t, smul_smul, smul_smul,
        mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), mul_one,
        mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), mul_one]
  (repOfParamEquivGenGgrPair cs c₀ hrt).trans (φ.ofBijective hbij)

/-- If `π : genGGRRep cs c → ρ` and `π' : genGGRRep cs c' → ρ` are surjective intertwining maps
onto an R-representation `ρ`, then `genGGRRep cs c'` and `genGGRRep cs c` are equivalent. -/
theorem equiv_of_genGgr_surj_intertwiningMap {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ W V} (hρ : IsRRep cs ρ) {c c' : GenGGRCoeff M}
    (π : (genGGRRep cs c).IntertwiningMap ρ) (hπ : Function.Surjective π)
    (π' : (genGGRRep cs c').IntertwiningMap ρ) (hπ' : Function.Surjective π') :
    Nonempty ((genGGRRep cs c').Equiv (genGGRRep cs c)) := by
  obtain ⟨α, hα, -, hli⟩ := isRRep_iff.mp hρ
  choose u hu using surj_intertwining_single_eq_units_smul cs hα π hπ
  choose u' hu' using surj_intertwining_single_eq_units_smul cs hα π' hπ'
  have step_eq : ∀ (c₀ : GenGGRCoeff M) (π₀ : (genGGRRep cs c₀).IntertwiningMap ρ)
      (u₀ : B → ℂˣ) (hu₀ : ∀ s, π₀ (Finsupp.single s 1) = (u₀ s : ℂ) • α s)
      {r t : B} (hrt : r ≠ t),
      ρ (cs.simple r) (α t) = α t + (((u₀ r : ℂ) / (u₀ t : ℂ)) *
        ((c₀.a r t : ℂ) / (c₀.a t r : ℂ)) * dihedralCoeff (c₀.δ hrt)) • α r := by
    intro c₀ π₀ u₀ hu₀ r t hrt
    have hi := LinearMap.congr_fun (π₀.isIntertwining' (cs.simple r)) (Finsupp.single t 1)
    simp only [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap,
      genGGRRep_simple, genSimpleEnd_single_of_ne c₀ hrt, map_add, map_smul, hu₀ r, hu₀ t,
      smul_smul] at hi
    have hi' := congrArg (fun z : V ↦ ((u₀ t)⁻¹ : ℂ) • z) hi
    simp only [smul_add, smul_smul, inv_mul_cancel₀ (Units.ne_zero (u₀ t)), one_smul] at hi'
    rw [← hi']; congr 2; field_simp
  have hsh : c'.toGenGGRShape = c.toGenGGRShape := by
    rw [GenGGRShape.ext_iff']; intro r t hrt
    by_cases hli_rt : LinearIndependent ℂ ![α r, α t]
    · exact repOfParam_equiv_iff.mp
        ⟨(surjPairEquivOfLinearIndependent cs hα hrt hli_rt c' π' u' hu').trans
          (surjPairEquivOfLinearIndependent cs hα hrt hli_rt c π u hu).symm⟩
    · have hm : M r t = 0 := by_contra fun hm0 ↦ hli_rt (hli r t hrt hm0)
      obtain ⟨q, hq⟩ :=
        not_linearIndependent_pair_exists_smul (hα r).ne_zero (hα t).ne_zero hli_rt
      have hsign : ∀ (c₀ : GenGGRCoeff M) (u₀ : B → ℂˣ),
          (ρ (cs.simple r) (α t) = α t + (((u₀ r : ℂ) / (u₀ t : ℂ)) *
            ((c₀.a r t : ℂ) / (c₀.a t r : ℂ)) * dihedralCoeff (c₀.δ hrt)) • α r) →
          (ρ (cs.simple t) (α r) = α r + (((u₀ t : ℂ) / (u₀ r : ℂ)) *
            ((c₀.a t r : ℂ) / (c₀.a r t : ℂ)) * dihedralCoeff (c₀.δ hrt.symm)) • α t) →
          c₀.δ hrt = .infZ hm 4 := fun c₀ u₀ hstep_r hstep_t ↦ by
        let x₀ : ℂ := (u₀ r : ℂ) * (c₀.a r t : ℂ) * (c₀.a t r : ℂ)⁻¹
        let y₀ : ℂ := (u₀ t : ℂ) * (q : ℂ)
        have h0 : dihedralCoeff (c₀.δ hrt) * x₀ + y₀ = -y₀ := by
          have hr' := hstep_r; conv_lhs at hr' => rw [hq, map_smul, (hα r).apply_self]
          rw [hq] at hr'; have hsub := congrArg (fun z : V ↦ z - (q : ℂ) • α r) hr'
          simp only [add_sub_cancel_left] at hsub
          have hsc := smul_left_injective ℂ (hα r).ne_zero
            ((show (-2 * (q : ℂ)) • α r = (q : ℂ) • -α r - (q : ℂ) • α r by module).trans hsub)
          dsimp only [x₀, y₀]; field_simp [Units.ne_zero] at hsc ⊢; linear_combination -hsc
        have h1 : x₀ + dihedralCoeff (c₀.δ hrt).swap * y₀ = -x₀ := by
          have hαr_eq : α r = ((q : ℂ)⁻¹) • α t := by
            rw [hq, smul_smul, inv_mul_cancel₀ (Units.ne_zero q), one_smul]
          have ht' := hstep_t; conv_lhs at ht' => rw [hαr_eq, map_smul, (hα t).apply_self]
          rw [hq, smul_smul] at ht'; have hsub := congrArg (fun z : V ↦ z - α r) ht'
          simp only [add_sub_cancel_left] at hsub
          have hneg2 : (-2 : ℂ) • α r = ((q : ℂ)⁻¹) • -α t - α r := by rw [hαr_eq]; module
          rw [hq] at hneg2; have hsc := smul_left_injective ℂ (hα r).ne_zero (hneg2.trans hsub)
          rw [dihedralCoeff_δ_symm c₀.toGenGGRShape hrt] at hsc
          dsimp only [x₀, y₀]; field_simp [Units.ne_zero] at hsc ⊢; linear_combination -hsc
        have haux : ∀ {m : ℕ} (hm' : m = 0) (p : GenDihedralParam m),
            dihedralCoeff p * x₀ + y₀ = -y₀ → x₀ + dihedralCoeff p.swap * y₀ = -x₀ →
            p = .infZ hm' 4 := by
          rintro _ rfl p hp0 hp1
          exact eq_infZ_four_of_pair_relations _ _
            (Or.inr (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))) hp0 hp1
        exact haux hm (c₀.δ hrt) h0 h1
      exact (hsign c' u' (step_eq c' π' u' hu' hrt) (step_eq c' π' u' hu' hrt.symm)).trans
        (hsign c u (step_eq c π u hu hrt) (step_eq c π u hu hrt.symm)).symm
  cases c with | mk sh a ha =>
  cases c' with | mk sh' a' ha' =>
  have hsh' : sh' = sh := hsh; subst hsh'
  have hχ : (⟨sh', a', ha'⟩ : GenGGRCoeff M).assocChar =
      (⟨sh', a, ha⟩ : GenGGRCoeff M).assocChar := by
    change (⟨sh', a', ha'⟩ : GenGGRCoeff M).assocOneCocycle.toHomologyChar =
      (⟨sh', a, ha⟩ : GenGGRCoeff M).assocOneCocycle.toHomologyChar
    rw [SimpleGraph.OneCocycle.toHomologyChar_eq_iff_gauge]
    refine ⟨fun s ↦ u' s * (u s)⁻¹, fun ⟨⟨r, t⟩, hadj⟩ ↦ ?_⟩
    have hcoeff_u : ∀ {s₁ s₂ : B} (hs : s₁ ≠ s₂), dihedralCoeff (sh'.δ hs) ≠ 0 →
        u' s₁ * (u' s₂)⁻¹ * (a' s₁ s₂ * (a' s₂ s₁)⁻¹) =
          u s₁ * (u s₂)⁻¹ * (a s₁ s₂ * (a s₂ s₁)⁻¹) := by
      intro s₁ s₂ hs hd0
      have hsub := congrArg (fun z : V ↦ z - α s₂)
        ((step_eq ⟨sh', a', ha'⟩ π' u' hu' hs).symm.trans (step_eq ⟨sh', a, ha⟩ π u hu hs))
      simp only [add_sub_cancel_left] at hsub
      have hc := mul_right_cancel₀ hd0 (smul_left_injective ℂ (hα s₁).ne_zero hsub)
      apply Units.val_inj.mp; simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      simpa only [div_eq_mul_inv] using hc
    simp only [GenGGRCoeff.assocOneCocycle_apply]
    apply Units.val_inj.mp; simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    rcases sh'.dihedralCoeff_ne_zero_or_swap_ne_zero_of_adj hadj with hd1 | hd2
    · have hc := congrArg Units.val (hcoeff_u hadj.ne hd1)
      simp only [Units.val_mul, Units.val_inv_eq_inv_val] at hc
      field_simp [Units.ne_zero] at hc ⊢; linear_combination hc
    · have hc := congrArg Units.val (hcoeff_u hadj.ne.symm hd2)
      simp only [Units.val_mul, Units.val_inv_eq_inv_val] at hc
      field_simp [Units.ne_zero] at hc ⊢; linear_combination -hc
  exact ⟨genGgrRepEquivOfAssocCharEq cs hχ⟩

/-- Every R-representation `ρ` (even with `M r t = 0`) is a quotient of a generalized geometric
representation `genGGRRep cs c` whose kernel has trivial `W`-action, and `genGGRRep cs c` is
unique up to representation equivalence. -/
theorem existsUnique_genGgr_surj_of_isRRep {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ W V} (hρ : IsRRep cs ρ) :
    ∃ (c : GenGGRCoeff M) (π : (genGGRRep cs c).IntertwiningMap ρ),
      Function.Surjective π ∧ (∀ w : W, ∀ v ∈ π.ker, genGGRRep cs c w v = v) ∧
      (∀ (c' : GenGGRCoeff M) (π' : (genGGRRep cs c').IntertwiningMap ρ),
        Function.Surjective π' → Nonempty ((genGGRRep cs c').Equiv (genGGRRep cs c))) := by
  obtain ⟨c, π, hπ⟩ := exists_genGgr_surj_of_isRRep cs hρ
  exact ⟨c, π, hπ, fun w v hv ↦ trivial_action_ker_of_surj_intertwiningMap cs hρ π hπ w hv,
    fun c' π' hπ' ↦ equiv_of_genGgr_surj_intertwiningMap cs hρ π hπ π' hπ'⟩

end RRepresentations

/-! ### Section 5.2: The General Matrix `A` (`genGGRMatrix`) -/

section GeneralMatrix

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-- General reducibility matrix `A` associated to `c : GenGGRCoeff M`:
`A_{ii} = 1` and `A_{ij} = -(1/2) (a_i^j / a_j^i) dihedralCoeff(δ_{ij})` for `i ≠ j`. -/
@[expose] noncomputable def genGGRMatrix (c : GenGGRCoeff M) : Matrix B B ℂ := by
  classical exact Matrix.of fun i j : B ↦
    if hij : i = j then 1
    else -((1 / 2 : ℂ) * ((c.a i j : ℂ) / (c.a j i : ℂ)) * dihedralCoeff (c.δ hij))

@[simp] theorem genGGRMatrix_apply_self (c : GenGGRCoeff M) (i : B) :
    genGGRMatrix c i i = 1 := by classical simp [genGGRMatrix]

theorem genGGRMatrix_apply_of_ne (c : GenGGRCoeff M) {i j : B} (hij : i ≠ j) :
    genGGRMatrix c i j =
      -((1 / 2 : ℂ) * ((c.a i j : ℂ) / (c.a j i : ℂ)) * dihedralCoeff (c.δ hij)) := by
  classical simp [genGGRMatrix, hij]

/-- Off-diagonal entry of `genGGRMatrix` when `M i j ≠ 0` and `δ_{ij} = .fin hm k hk hkm`:
`A_{ij} = -(a_i^j / a_j^i) cos(k π / m_{ij})`. -/
theorem genGGRMatrix_apply_fin (c : GenGGRCoeff M) {i j : B} (hij : i ≠ j)
    {hm : M i j ≠ 0} {k : ℕ} {hk : 1 ≤ k} {hkm : 2 * k ≤ M i j}
    (hδ : c.δ hij = .fin hm k hk hkm) : genGGRMatrix c i j =
      -((c.a i j : ℂ) / (c.a j i : ℂ)) * (Real.cos ((k : ℝ) * Real.pi / M i j) : ℂ) := by
  rw [genGGRMatrix_apply_of_ne c hij, hδ, dihedralCoeff_fin]; ring

/-- Off-diagonal entry of `genGGRMatrix` when `M i j = 0` and `δ_{ij} = .infTR hm`:
`A_{ij} = 0`. -/
theorem genGGRMatrix_apply_infTR (c : GenGGRCoeff M) {i j : B} (hij : i ≠ j)
    {hm : M i j = 0} (hδ : c.δ hij = .infTR hm) : genGGRMatrix c i j = 0 := by
  rw [genGGRMatrix_apply_of_ne c hij, hδ, dihedralCoeff_infTR]; ring

/-- Off-diagonal entry of `genGGRMatrix` when `M i j = 0` and `δ_{ij} = .infRT hm`:
`A_{ij} = -(a_i^j / (2 a_j^i))`. -/
theorem genGGRMatrix_apply_infRT (c : GenGGRCoeff M) {i j : B} (hij : i ≠ j)
    {hm : M i j = 0} (hδ : c.δ hij = .infRT hm) :
    genGGRMatrix c i j = -((c.a i j : ℂ) / (2 * (c.a j i : ℂ))) := by
  rw [genGGRMatrix_apply_of_ne c hij, hδ, dihedralCoeff_infRT]; ring

/-- Off-diagonal entry of `genGGRMatrix` when `M i j = 0` and `δ_{ij} = .infZ hm z`:
`A_{ij} = -(canonicalSqrt z * a_i^j / (2 a_j^i))`. -/
theorem genGGRMatrix_apply_infZ (c : GenGGRCoeff M) {i j : B} (hij : i ≠ j)
    {hm : M i j = 0} {z : ℂ} (hδ : c.δ hij = .infZ hm z) :
    genGGRMatrix c i j = -(canonicalSqrt z * (c.a i j : ℂ) / (2 * (c.a j i : ℂ))) := by
  rw [genGGRMatrix_apply_of_ne c hij, hδ, dihedralCoeff_infZ]; ring

/-- Characterization of the `W`-invariant subspace `(genGGRRep cs c).invariants` as the kernel of
`Matrix.mulVec (genGGRMatrix c)` when `B` is finite. -/
theorem mem_invariants_genGGRRep_iff_mulVec [Fintype B] (cs : CoxeterSystem M W)
    (c : GenGGRCoeff M) (v : B →₀ ℂ) :
    v ∈ (genGGRRep cs c).invariants ↔ Matrix.mulVec (genGGRMatrix c) ⇑v = 0 := by
  classical
  have hsum : ∀ i : B, (v.sum fun j x ↦ x *
      if hij : i = j then (2 : ℂ)
      else -(((c.a i j : ℂ) / (c.a j i : ℂ)) * dihedralCoeff (c.δ hij))) =
      2 * (Matrix.mulVec (genGGRMatrix c) ⇑v) i := fun i ↦ by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [genGGRMatrix_apply_self]; ring
    · simp only [hij, ↓reduceDIte, genGGRMatrix_apply_of_ne c hij]; ring
  have hsimple : ∀ i : B, genGGRRep cs c (cs.simple i) v = v ↔
      (Matrix.mulVec (genGGRMatrix c) ⇑v) i = 0 := fun i ↦ by
    rw [genGGRRep_simple, genSimpleEnd_apply, hsum i, sub_eq_self, smul_eq_zero, mul_eq_zero]
    simp [Finsupp.single_eq_zero]
  rw [Representation.mem_invariants]
  refine ⟨fun hw ↦ funext fun i ↦ (hsimple i).mp (hw (cs.simple i)), fun hA w ↦
    cs.simple_induction (p := fun y ↦ genGGRRep cs c y v = v) w
      (fun i ↦ (hsimple i).mpr (by rw [hA, Pi.zero_apply])) (by simp)
      (fun w₁ w₂ h₁ h₂ ↦ by rw [map_mul, mul_apply_eq_comp, h₂, h₁])⟩

end GeneralMatrix

end Papers.arxiv_2306_12846
