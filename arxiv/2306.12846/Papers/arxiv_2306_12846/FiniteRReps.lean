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

public import Papers.arxiv_2306_12846.FiniteReducibility

import PaperLib.RepresentationTheory.Character.Filtration
import PaperLib.RepresentationTheory.Rep.DirectSum
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# R-Representations of Coxeter Groups

Formalization of Subsection 4.2 of Hongsheng Hu, *"Reflection Representations of Coxeter Groups
and Homology of Coxeter Graphs"* (`arXiv:2306.12846`), assuming finite Coxeter matrix entries
`M r t ≠ 0`:

* **Theorem 4.10(1)** (`image_reflectionVector_ne_zero`, `isReflectionAt_image_of_surj`,
  `ker_le_invariants_of_surj_rRep`, `exists_ggr_surj_of_isRRep`, `equiv_of_ggr_surj_rRep`,
  `toGGRIsoClass_eq_of_surj_rRep`): every R-representation is a quotient of a unique (up to
  isomorphism) generalized geometric representation by a subspace with trivial `W`-action.
* **Remark 4.11** (`subrepOfLeInvariants`, `isRRep_quotient_of_le_invariants`,
  `isRRep_quotient_invariants_ggrRep`): for any subspace `K ≤ V₀` of invariants of a generalized
  geometric representation, `V / K` is an R-representation.
* **Theorem 4.10(2)** (`isSemisimpleRepresentation_iff_ker_eq_invariants`,
  `isSemisimpleRepresentation_iff_ker_eq_invariants_of_ggr`): an R-representation quotient
  `π : V' ↠ V` is semisimple if and only if `ker π = V'₀`.
* **Theorem 4.10(3)** (`SemisimpleRRepIsoClass`, `toSemisimpleRRepIsoClass`,
  `semisimpleRRepEquivGGRIsoClass`, `semisimpleRRepClassificationEquiv`,
  `isIrreducible_quotient_invariants_ggrRep_iff_connected`, `isIrreducible_rRep_iff`):
  classification of semisimple and simple R-representations via `(ang, χ)`.
* **Corollary 4.12** (`existsUnique_smul_intertwiningMap_of_surj_connected`,
  `isOfRealType_rRep_of_surj_connected`, `rRep_equiv_iff_ker_eq_of_connected`,
  `quotient_le_invariants_equiv_iff_eq_of_connected`): when `c.assocGraph` is connected, two
  R-representation quotients of `ggrRep cs c` are isomorphic if and only if their kernels agree.
* **Example 4.13** (`affineA2ProdMatrix`, `invariants_ggrRep_affineA2ProdMatrix`,
  `nonempty_equiv_quotient_affineA2ProdK₁_affineA2ProdK₂`,
  `isEmpty_equiv_quotient_span_affineA2ProdV₁_V₂`): counterexample in type `Ã₂ × Ã₂` when
  `c.assocGraph` is disconnected.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2306_12846

open scoped MonoidAlgebra

private lemma cos_k_pi_div_m_ne_zero {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k < m) :
    (Real.cos ((k : ℝ) * Real.pi / m) : ℂ) ≠ 0 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hθ0 : 0 < (k : ℝ) * Real.pi / m := by positivity
  have hθpi2 : (k : ℝ) * Real.pi / m < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hm0 zero_lt_two]
    have : (2 * k : ℝ) < m := by exact_mod_cast hkm
    nlinarith [Real.pi_pos]
  exact Complex.ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo
    ⟨(neg_lt_zero.mpr (div_pos Real.pi_pos two_pos)).trans hθ0, hθpi2⟩).ne'

private noncomputable def quotKerRepEquiv {k G V₁ V₂ : Type*} [Ring k] [Monoid G]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (π : ρ₁.IntertwiningMap ρ₂) (hπ : Function.Surjective π) : π.ker.quotient.Equiv ρ₂ :=
  Representation.Equiv.mk (π.toLinearMap.quotKerEquivOfSurjective hπ) fun g ↦
    LinearMap.ext fun q ↦
      let ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ q
      hv ▸ LinearMap.congr_fun (π.isIntertwining' g) v

private lemma isSemisimpleRepresentation_iff_of_equiv {k G V₁ V₂ : Type*} [Field k] [Monoid G]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂} (e : ρ₁.Equiv ρ₂) :
    ρ₁.IsSemisimpleRepresentation ↔ ρ₂.IsSemisimpleRepresentation := by
  let iso := subrepOrderIsoOfEquiv e
  refine ⟨fun h ↦ ⟨fun T ↦ ?_⟩, fun h ↦ ⟨fun S ↦ ?_⟩⟩
  · obtain ⟨C, hC⟩ := h.exists_isCompl (iso.symm T)
    exact ⟨iso C, by simpa [iso] using iso.isCompl_iff.mp hC⟩
  · obtain ⟨C, hC⟩ := h.exists_isCompl (iso S)
    exact ⟨iso.symm C, by simpa [iso] using iso.symm.isCompl_iff.mp hC⟩

private lemma isSemisimpleRepresentation_of_isIrreducible {k G V : Type*} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} (h : ρ.IsIrreducible) :
    ρ.IsSemisimpleRepresentation :=
  ⟨fun U ↦ (h.eq_bot_or_eq_top U).elim (fun h' ↦ ⟨⊤, h' ▸ isCompl_bot_top⟩)
    (fun h' ↦ ⟨⊥, h' ▸ isCompl_top_bot⟩)⟩

private noncomputable def conjRepOfLinearEquiv {W V U : Type*} [Group W] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ W V) (e : V ≃ₗ[ℂ] U) :
    Representation ℂ W U where
  toFun w := e.toLinearMap ∘ₗ ρ w ∘ₗ e.symm.toLinearMap
  map_one' := by ext x; simp
  map_mul' _ _ := by ext x; simp [Module.End.mul_eq_comp]

private noncomputable def equivConjRepOfLinearEquiv {W V U : Type*} [Group W] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ W V) (e : V ≃ₗ[ℂ] U) :
    ρ.Equiv (conjRepOfLinearEquiv ρ e) :=
  Representation.Equiv.mk e fun _ ↦ by ext x; simp [conjRepOfLinearEquiv]

/-! ### Theorem 4.10(1): Existence and Uniqueness of the Generalized Geometric Cover -/

section Theorem49Part1

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Under a surjective intertwining map onto a reflection representation, the image of any
reflection vector of `cs.simple s` is nonzero. -/
theorem image_reflectionVector_ne_zero {V' V : Type*} [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup V] [Module ℂ V] {ρ' : Representation ℂ W V'} {ρ : Representation ℂ W V}
    {s : B} {v' : V'} (hv' : IsReflectionAt (ρ' (cs.simple s)) v')
    (hs : IsReflection (ρ (cs.simple s))) (π : ρ'.IntertwiningMap ρ)
    (hπ : Function.Surjective π) : π v' ≠ 0 := by
  intro hz
  obtain ⟨α, hα⟩ := isReflection_iff_exists_isReflectionAt.mp hs
  obtain ⟨y', rfl⟩ := hπ α
  obtain ⟨a, ha⟩ := hv'.exists_sub_apply_eq_smul y'
  have hsub := congrArg π ha
  have hint := LinearMap.congr_fun (π.isIntertwining' (cs.simple s)) y'
  simp only [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap] at hint
  rw [map_sub, map_smul, hz, smul_zero, hint, hα.apply_self, sub_neg_eq_add,
    ← two_smul ℂ (π y')] at hsub
  exact hα.ne_zero ((smul_eq_zero.mp hsub).resolve_left two_ne_zero)

/-- Under a surjective intertwining map onto a reflection representation, the image of any
reflection vector of `cs.simple s` is a reflection vector of `ρ (cs.simple s)`. -/
theorem isReflectionAt_image_of_surj {V' V : Type*} [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup V] [Module ℂ V] {ρ' : Representation ℂ W V'} {ρ : Representation ℂ W V}
    {s : B} {v' : V'} (hv' : IsReflectionAt (ρ' (cs.simple s)) v')
    (hs : IsReflection (ρ (cs.simple s))) (π : ρ'.IntertwiningMap ρ)
    (hπ : Function.Surjective π) : IsReflectionAt (ρ (cs.simple s)) (π v') := by
  have hne := image_reflectionVector_ne_zero cs hv' hs π hπ
  obtain ⟨α, hα⟩ := isReflection_iff_exists_isReflectionAt.mp hs
  have hint := LinearMap.congr_fun (π.isIntertwining' (cs.simple s)) v'
  simp only [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap,
    hv'.apply_self, map_neg] at hint
  have hmem : π v' ∈ Submodule.span ℂ {α} := by
    have hsub := hα.sub_apply_mem_span (π v')
    rw [hint.symm, sub_neg_eq_add, ← two_smul ℂ _] at hsub
    simpa using (Submodule.span ℂ {α}).smul_mem (2⁻¹ : ℂ) hsub
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact hne hc.symm
  exact hc ▸ hα.smul hc0

/-- If `π : ρ' ↠ ρ` is a surjective intertwining map from a generalized geometric representation
onto an R-representation, then `W` acts trivially on `ker π`. -/
theorem ker_le_invariants_of_surj_rRep {V' V : Type*} [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup V] [Module ℂ V] {ρ' : Representation ℂ W V'} {ρ : Representation ℂ W V}
    (hV' : IsGeneralizedGeometricRep cs ρ') (hV : IsRRep cs ρ) (π : ρ'.IntertwiningMap ρ)
    (hπ : Function.Surjective π) : π.ker ≤ invariantsSubrepresentation ρ' := by
  obtain ⟨b, hb⟩ := isGeneralizedGeometricRep_iff.mp hV'
  have hrefl := isReflectionRep_iff.mp hV.isReflectionRep
  rw [← Subrepresentation.toSubmodule_le_toSubmodule, invariantsSubrepresentation_toSubmodule]
  intro v hv
  rw [Representation.mem_invariants_iff_of_closure_eq_top _ cs.subgroupClosure_range_simple]
  rintro _ ⟨s, rfl⟩; by_contra hne
  exact image_reflectionVector_ne_zero cs (hb s) (hrefl s) π hπ
    ((hb s).alpha_mem_of_not_fixed (π.ker.apply_mem_toSubmodule (cs.simple s)) hv hne)

/-- Specialization of `ker_le_invariants_of_surj_rRep` to `ggrRep cs c`. -/
theorem ker_le_invariants_ggrRep_of_surj_rRep {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : FiniteGGRCoeff M) {ρ : Representation ℂ W V} (hV : IsRRep cs ρ)
    (π : (ggrRep cs c).IntertwiningMap ρ) (hπ : Function.Surjective π) :
    π.ker ≤ invariantsSubrepresentation (ggrRep cs c) :=
  ker_le_invariants_of_surj_rRep cs (isGeneralizedGeometricRep_ggrRep cs c) hV π hπ

/-- Every R-representation `(V, ρ)` (when all `M r t ≠ 0`) is a quotient of `ggrRep cs c` for
some `c : FiniteGGRCoeff M`, with kernel contained in `invariantsSubrepresentation (ggrRep cs c)`.
-/
theorem exists_ggr_surj_of_isRRep (hm : ∀ r t, M r t ≠ 0) {V : Type*} [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ W V} (hρ : IsRRep cs ρ) :
    ∃ (c : FiniteGGRCoeff M) (π : (ggrRep cs c).IntertwiningMap ρ),
      Function.Surjective π ∧ π.ker ≤ invariantsSubrepresentation (ggrRep cs c) := by
  classical
  obtain ⟨α, hα, hspan, hli⟩ := isRRep_iff.mp hρ
  have pair_data : ∀ {r t : B} (_ : r ≠ t),
      ∃ (k : ℕ) (_ : 1 ≤ k) (_ : 2 * k ≤ M r t) (a_r a_t : ℂˣ),
        ρ (cs.simple r) (α t) = α t +
          (2 * ((a_r : ℂ) / (a_t : ℂ)) * (Real.cos ((k : ℝ) * Real.pi / M r t) : ℂ)) • α r ∧
        ρ (cs.simple t) (α r) = α r +
          (2 * ((a_t : ℂ) / (a_r : ℂ)) * (Real.cos ((k : ℝ) * Real.pi / M r t) : ℂ)) • α t := by
    intro r t hrt
    obtain ⟨k, hk, hkm, a_r, a_t, ψ, hψr, hψt⟩ :=
      exists_rhoK_equiv_pairSubrepresentation cs hrt (hm r t) (hα r) (hα t) (hli r t hrt (hm r t))
    have step : ∀ (g : DihedralGroup (M r t)) (e_in e_out : Fin 2 → ℂ) (s : B) (x y : V)
        (u v : ℂˣ), dihedralPairHom cs r t g = cs.simple s →
        rhoK (M r t) k hk hkm g e_in =
          e_in + (2 * (Real.cos ((k : ℝ) * Real.pi / M r t) : ℂ)) • e_out →
        (ψ e_in : V) = (u : ℂ) • x → (ψ e_out : V) = (v : ℂ) • y →
        ρ (cs.simple s) x = x +
          (2 * ((v : ℂ) / (u : ℂ)) * (Real.cos ((k : ℝ) * Real.pi / M r t) : ℂ)) • y := by
      intro g e_in e_out s x y u v hg hrho hin hout
      have hi := LinearMap.congr_fun (ψ.toIntertwiningMap.isIntertwining' g) e_in
      simp only [LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap, hrho, map_add,
        map_smul] at hi
      have hi' := congrArg (fun z ↦ (u⁻¹ : ℂ) • z.1) hi
      simp only [Subrepresentation.toRepresentation_apply, LinearMap.restrict_apply,
        MonoidHom.comp_apply, hg, Submodule.coe_add, Submodule.coe_smul, hin, hout, map_smul,
        smul_add, smul_smul, inv_mul_cancel₀ (Units.ne_zero u), one_smul] at hi'
      rw [← hi']; congr 2; field_simp
    exact ⟨k, hk, hkm, a_r, a_t,
      step (.sr 0) (Pi.single 1 1) (Pi.single 0 1) r (α t) (α r) a_t a_r
        (dihedralPairHom_sr_zero cs r t)
        ((rhoK_sr_zero_single_one hk hkm).trans (add_comm _ _)) hψt hψr,
      step (.sr 1) (Pi.single 0 1) (Pi.single 1 1) t (α r) (α t) a_r a_t
        (dihedralPairHom_sr_one cs r t) (rhoK_sr_one_single_zero hk hkm) hψr hψt⟩
  have hne : ∀ {x y : B}, WellOrderingRel x y → x ≠ y :=
    fun h heq ↦ irrefl_of WellOrderingRel _ (heq ▸ h)
  let kfn : B → B → ℕ := fun r t ↦
    if h : WellOrderingRel r t then (pair_data (hne h)).choose
    else if h' : WellOrderingRel t r then (pair_data (hne h')).choose else 0
  let afn : B → B → ℂˣ := fun r t ↦
    if h : WellOrderingRel r t then (pair_data (hne h)).choose_spec.2.2.choose
    else if h' : WellOrderingRel t r then
      (pair_data (hne h')).choose_spec.2.2.choose_spec.choose else 1
  have hsym : ∀ r t, kfn r t = kfn t r := fun r t ↦ by
    rcases trichotomous_of WellOrderingRel r t with h | rfl | h
    · simp [kfn, h, asymm_of WellOrderingRel h]
    · rfl
    · simp [kfn, h, asymm_of WellOrderingRel h]
  have hone : ∀ {r t}, r ≠ t → 1 ≤ kfn r t := fun {r t} hrt ↦ by
    rcases trichotomous_of WellOrderingRel r t with h | heq | h
    · simp only [kfn, h, ↓reduceDIte]; exact (pair_data (hne h)).choose_spec.1
    · exact absurd heq hrt
    · simp only [kfn, asymm_of WellOrderingRel h, h, ↓reduceDIte]
      exact (pair_data (hne h)).choose_spec.1
  have htwo : ∀ {r t}, r ≠ t → 2 * kfn r t ≤ M r t := fun {r t} hrt ↦ by
    rcases trichotomous_of WellOrderingRel r t with h | heq | h
    · simp only [kfn, h, ↓reduceDIte]; exact (pair_data (hne h)).choose_spec.2.1
    · exact absurd heq hrt
    · simp only [kfn, asymm_of WellOrderingRel h, h, ↓reduceDIte]
      exact (pair_data (hne h)).choose_spec.2.1.trans_eq (M.symmetric t r)
  let c : FiniteGGRCoeff M :=
    ⟨⟨kfn, hsym, fun r ↦ by simp [kfn, irrefl_of WellOrderingRel r], hone, htwo⟩,
      afn, fun r ↦ by simp [afn, irrefl_of WellOrderingRel r]⟩
  let L : (B →₀ ℂ) →ₗ[ℂ] V := Finsupp.linearCombination ℂ α
  have hL_inter : ∀ g : W, L ∘ₗ ggrRep cs c g = ρ g ∘ₗ L := fun g ↦
    cs.simple_induction (p := fun y ↦ L ∘ₗ ggrRep cs c y = ρ y ∘ₗ L) g
      (fun r ↦ Finsupp.basisSingleOne.ext fun t ↦ by
        simp only [LinearMap.comp_apply, Finsupp.coe_basisSingleOne, L,
          Finsupp.linearCombination_single, one_smul]
        by_cases hrt : r = t
        · subst hrt; rw [ggrRep_simple_single_self, map_neg, Finsupp.linearCombination_single,
            one_smul, (hα r).apply_self]
        · rw [ggrRep_simple_single_of_ne cs c hrt, map_add, map_smul,
            Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
            one_smul]
          rcases trichotomous_of WellOrderingRel r t with h | heq | h
          · rw [(pair_data (hne h)).choose_spec.2.2.choose_spec.choose_spec.1]
            simp [c, kfn, afn, h, asymm_of WellOrderingRel h]
          · exact absurd heq hrt
          · rw [(pair_data (hne h)).choose_spec.2.2.choose_spec.choose_spec.2, M.symmetric r t]
            simp [c, kfn, afn, h, asymm_of WellOrderingRel h])
      (by simp [Module.End.one_eq_id])
      (fun w₁ w₂ h₁ h₂ ↦ by
        rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          ← LinearMap.comp_assoc, h₁, LinearMap.comp_assoc, h₂, ← LinearMap.comp_assoc])
  let π : (ggrRep cs c).IntertwiningMap ρ := ⟨L, hL_inter⟩
  have hsurj : Function.Surjective π := LinearMap.range_eq_top.mp
    (by change LinearMap.range L = ⊤; rw [Finsupp.range_linearCombination, hspan])
  exact ⟨c, π, hsurj, ker_le_invariants_ggrRep_of_surj_rRep cs c hρ π hsurj⟩

private noncomputable def pairEquivOfSurjRRep {V : Type*} [AddCommGroup V] [Module ℂ V]
    {c : FiniteGGRCoeff M} {ρ : Representation ℂ W V} {α : B → V}
    (hα : ∀ s : B, IsReflectionAt (ρ (cs.simple s)) (α s)) {r t : B}
    (hli : LinearIndependent ℂ ![α r, α t]) (π : (ggrRep cs c).IntertwiningMap ρ)
    (u : B → ℂˣ) (hu : ∀ s : B, π (Finsupp.single s 1) = (u s : ℂ) • α s) :
    (pairSubrepresentation cs (ggrRep cs c) (isReflectionAt_ggrRep_simple cs c r)
        (isReflectionAt_ggrRep_simple cs c t)).toRepresentation.Equiv
      (pairSubrepresentation cs ρ (hα r) (hα t)).toRepresentation := by
  let P_c := pairSubrepresentation cs (ggrRep cs c) (isReflectionAt_ggrRep_simple cs c r)
    (isReflectionAt_ggrRep_simple cs c t)
  let P_α := pairSubrepresentation cs ρ (hα r) (hα t)
  have hmem : ∀ x ∈ P_c.toSubmodule, π x ∈ P_α.toSubmodule := fun x hx ↦ by
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    rw [map_add, map_smul, map_smul, hu r, hu t, smul_smul, smul_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  let f : P_c.toSubmodule →ₗ[ℂ] P_α.toSubmodule := π.toLinearMap.restrict hmem
  have hbij : Function.Bijective f := by
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · have hz : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (x - y).2
      have hval : π (a • Finsupp.single r 1 + b • Finsupp.single t 1) = 0 :=
        hab.symm ▸ congrArg Subtype.val hz
      rw [map_add, map_smul, map_smul, hu r, hu t, smul_smul, smul_smul] at hval
      have hcoeff := Fintype.linearIndependent_iff.mp hli ![a * (u r : ℂ), b * (u t : ℂ)]
        (by simpa [Fin.sum_univ_two] using hval)
      have ha0 : a = 0 := by simpa using hcoeff 0
      have hb0 : b = 0 := by simpa using hcoeff 1
      exact sub_eq_zero.mp (Subtype.ext (by simp [← hab, ha0, hb0]))
    · obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp y.2
      let x₀ : B →₀ ℂ :=
        (a * (u r : ℂ)⁻¹) • Finsupp.single r 1 + (b * (u t : ℂ)⁻¹) • Finsupp.single t 1
      have hx₀ : x₀ ∈ P_c.toSubmodule :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      refine ⟨⟨x₀, hx₀⟩, Subtype.ext ?_⟩
      change π x₀ = y.1; rw [← hab]
      simp only [x₀, map_add, map_smul, hu r, hu t, smul_smul, mul_assoc,
        inv_mul_cancel₀ (Units.ne_zero _), mul_one]
  exact Representation.Equiv.mk (LinearEquiv.ofBijective f hbij) fun g ↦
    LinearMap.ext fun x ↦ Subtype.ext <| by
      simpa [Subrepresentation.toRepresentation_apply, f] using
        LinearMap.congr_fun (π.isIntertwining' (dihedralPairHom cs r t g)) x.1

/-- Two `ggrRep` models admitting surjective intertwining maps onto the same R-representation are
equivalent. -/
theorem ggrRep_equiv_of_surj_rRep {V : Type*} [AddCommGroup V] [Module ℂ V]
    {c₁ c₂ : FiniteGGRCoeff M} {ρ : Representation ℂ W V} (hρ : IsRRep cs ρ)
    (π₁ : (ggrRep cs c₁).IntertwiningMap ρ) (hπ₁ : Function.Surjective π₁)
    (π₂ : (ggrRep cs c₂).IntertwiningMap ρ) (hπ₂ : Function.Surjective π₂) :
    Nonempty ((ggrRep cs c₁).Equiv (ggrRep cs c₂)) := by
  obtain ⟨α, hα, _, hli⟩ := isRRep_iff.mp hρ
  have hβ₁ : ∀ s : B, IsReflectionAt (ρ (cs.simple s)) (π₁ (Finsupp.single s 1)) := fun s ↦
    isReflectionAt_image_of_surj cs (isReflectionAt_ggrRep_simple cs c₁ s)
      (hα s).isReflection π₁ hπ₁
  have hβ₂ : ∀ s : B, IsReflectionAt (ρ (cs.simple s)) (π₂ (Finsupp.single s 1)) := fun s ↦
    isReflectionAt_image_of_surj cs (isReflectionAt_ggrRep_simple cs c₂ s)
      (hα s).isReflection π₂ hπ₂
  let u₁ : B → ℂˣ := fun s ↦ ((hα s).unique_vector (hβ₁ s)).choose
  have hu₁ : ∀ s : B, π₁ (Finsupp.single s 1) = (u₁ s : ℂ) • α s := fun s ↦
    ((hα s).unique_vector (hβ₁ s)).choose_spec
  let u₂ : B → ℂˣ := fun s ↦ ((hα s).unique_vector (hβ₂ s)).choose
  have hu₂ : ∀ s : B, π₂ (Finsupp.single s 1) = (u₂ s : ℂ) • α s := fun s ↦
    ((hα s).unique_vector (hβ₂ s)).choose_spec
  have hang : c₁.toFiniteGGRAngle = c₂.toFiniteGGRAngle := by
    rw [FiniteGGRAngle.ext_iff']; intro r t
    by_cases hrt : r = t
    · subst hrt; simp
    · have hmrt := c₁.matrix_ne_zero r t
      exact eq_of_rhoK_equiv_pairSubrepresentation cs (hα r) (hα t)
        ((rhoKEquivGgrPair cs c₁ hrt).trans
          (pairEquivOfSurjRRep cs hα (hli r t hrt hmrt) π₁ u₁ hu₁))
        ((rhoKEquivGgrPair cs c₂ hrt).trans
          (pairEquivOfSurjRRep cs hα (hli r t hrt hmrt) π₂ u₂ hu₂))
  cases c₁ with | mk ang₁ a₁ ha₁ =>
  cases c₂ with | mk ang₂ a₂ ha₂ =>
  dsimp only at hang; subst hang
  have hact_eq : ∀ (c : FiniteGGRCoeff M) (π : (ggrRep cs c).IntertwiningMap ρ)
      (u : B → ℂˣ) (_ : ∀ s : B, π (Finsupp.single s 1) = (u s : ℂ) • α s) {r t : B} (_ : r ≠ t),
      ρ (cs.simple r) (α t) = α t +
        (2 * ((c.a r t : ℂ) / (c.a t r : ℂ)) * ((u r : ℂ) / (u t : ℂ)) *
          (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ)) • α r := by
    intro c π u hu r t hrt
    have hint := LinearMap.congr_fun (π.isIntertwining' (cs.simple r)) (Finsupp.single t 1)
    simp only [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap,
      ggrRep_simple_single_of_ne cs c hrt, map_add, map_smul, hu r, hu t, smul_smul] at hint
    have hmul := congrArg (fun z : V ↦ (u t : ℂ)⁻¹ • z) hint.symm
    simp only [smul_add, smul_smul, inv_mul_cancel₀ (Units.ne_zero (u t)), one_smul] at hmul
    rw [hmul]; congr 2; rw [div_eq_mul_inv (u r : ℂ)]; ring
  have hχ : (⟨ang₁, a₁, ha₁⟩ : FiniteGGRCoeff M).assocChar =
      (⟨ang₁, a₂, ha₂⟩ : FiniteGGRCoeff M).assocChar := by
    let c₁' : FiniteGGRCoeff M := ⟨ang₁, a₁, ha₁⟩
    let c₂' : FiniteGGRCoeff M := ⟨ang₁, a₂, ha₂⟩
    change c₁'.assocOneCocycle.toHomologyChar = c₂'.assocOneCocycle.toHomologyChar
    rw [SimpleGraph.OneCocycle.toHomologyChar_eq_iff_gauge]
    refine ⟨fun s ↦ u₁ s * (u₂ s)⁻¹, fun d ↦ ?_⟩
    rcases d with ⟨⟨r, t⟩, hadj⟩
    obtain ⟨hrt, h2k⟩ := ang₁.assocGraph_adj_iff.mp hadj
    have heq := (hact_eq c₁' π₁ u₁ hu₁ hrt).symm.trans (hact_eq c₂' π₂ u₂ hu₂ hrt)
    have hsub : ((2 * ((a₁ r t : ℂ) / (a₁ t r : ℂ)) * ((u₁ r : ℂ) / (u₁ t : ℂ)) *
          (Real.cos ((ang₁.k r t : ℝ) * Real.pi / M r t) : ℂ)) -
        (2 * ((a₂ r t : ℂ) / (a₂ t r : ℂ)) * ((u₂ r : ℂ) / (u₂ t : ℂ)) *
          (Real.cos ((ang₁.k r t : ℝ) * Real.pi / M r t) : ℂ))) • α r = 0 := by
      rw [sub_smul, sub_eq_zero]; exact add_left_cancel heq
    have hsc := (smul_eq_zero.mp hsub).resolve_right (hα r).ne_zero
    have hcos0 := cos_k_pi_div_m_ne_zero (ang₁.one_le hrt) h2k
    have hrat : ((a₁ r t : ℂ) / (a₁ t r : ℂ)) * ((u₁ r : ℂ) / (u₁ t : ℂ)) =
        ((a₂ r t : ℂ) / (a₂ t r : ℂ)) * ((u₂ r : ℂ) / (u₂ t : ℂ)) :=
      mul_right_cancel₀ hcos0
        (mul_left_cancel₀ (two_ne_zero (α := ℂ)) (by linear_combination hsc))
    apply Units.val_inj.mp
    simp only [FiniteGGRCoeff.assocOneCocycle_apply, c₁', c₂', Units.val_mul,
      Units.val_inv_eq_inv_val]
    field_simp at hrat ⊢; linear_combination hrat
  exact ⟨ggrRepEquivOfAssocCharEq cs hχ⟩

/-- Uniqueness up to equivalence of the generalized geometric representation covering a given
R-representation (when all `M r t ≠ 0`). -/
theorem equiv_of_ggr_surj_rRep (hm : ∀ r t, M r t ≠ 0) {V V₁ V₂ : Type*} [AddCommGroup V]
    [Module ℂ V] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {ρ : Representation ℂ W V} {ρ₁ : Representation ℂ W V₁} {ρ₂ : Representation ℂ W V₂}
    (hρ : IsRRep cs ρ) (h₁ : IsGeneralizedGeometricRep cs ρ₁)
    (h₂ : IsGeneralizedGeometricRep cs ρ₂) (π₁ : ρ₁.IntertwiningMap ρ)
    (hπ₁ : Function.Surjective π₁) (π₂ : ρ₂.IntertwiningMap ρ) (hπ₂ : Function.Surjective π₂) :
    Nonempty (ρ₁.Equiv ρ₂) := by
  obtain ⟨c₁, ⟨e₁⟩⟩ := exists_ggrCoeff_equiv_of_isGeneralizedGeometricRep cs hm h₁
  obtain ⟨c₂, ⟨e₂⟩⟩ := exists_ggrCoeff_equiv_of_isGeneralizedGeometricRep cs hm h₂
  obtain ⟨e₁₂⟩ := ggrRep_equiv_of_surj_rRep cs hρ
    (π₁.comp e₁.symm.toIntertwiningMap) (hπ₁.comp e₁.symm.surjective)
    (π₂.comp e₂.symm.toIntertwiningMap) (hπ₂.comp e₂.symm.surjective)
  exact ⟨e₁.trans (e₁₂.trans e₂.symm)⟩

/-- Isomorphism-class form of uniqueness: any two generalized geometric representations mapping
surjectively onto the same R-representation have equal classes in `GGRIsoClass cs`. -/
theorem toGGRIsoClass_eq_of_surj_rRep (hm : ∀ r t, M r t ≠ 0) {V V₁ V₂ : Type*} [AddCommGroup V]
    [Module ℂ V] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {ρ : Representation ℂ W V} {ρ₁ : Representation ℂ W V₁} {ρ₂ : Representation ℂ W V₂}
    (hρ : IsRRep cs ρ) (h₁ : IsGeneralizedGeometricRep cs ρ₁)
    (h₂ : IsGeneralizedGeometricRep cs ρ₂) (π₁ : ρ₁.IntertwiningMap ρ)
    (hπ₁ : Function.Surjective π₁) (π₂ : ρ₂.IntertwiningMap ρ) (hπ₂ : Function.Surjective π₂) :
    toGGRIsoClass cs h₁ = toGGRIsoClass cs h₂ :=
  (toGGRIsoClass_eq_iff cs h₁ h₂).mpr (equiv_of_ggr_surj_rRep cs hm hρ h₁ h₂ π₁ hπ₁ π₂ hπ₂)

end Theorem49Part1

/-! ### Remark 4.11: Quotients by Subspaces of Invariants -/

section QuotientByInvariants

/-- Any `ℂ`-subspace `K ≤ ρ.invariants` forms a `W`-subrepresentation with trivial `W`-action. -/
@[expose] def subrepOfLeInvariants {W V : Type*} [Group W] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ W V} (K : Submodule ℂ V) (hK : K ≤ ρ.invariants) :
    Subrepresentation ρ where
  toSubmodule := K
  apply_mem_toSubmodule g v hv := by
    rw [(Representation.mem_invariants ρ v).mp (hK hv) g]; exact hv

@[simp] theorem subrepOfLeInvariants_toSubmodule {W V : Type*} [Group W] [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ W V} (K : Submodule ℂ V) (hK : K ≤ ρ.invariants) :
    (subrepOfLeInvariants K hK).toSubmodule = K := rfl

@[simp] theorem mem_subrepOfLeInvariants {W V : Type*} [Group W] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ W V} (K : Submodule ℂ V) (hK : K ≤ ρ.invariants) (v : V) :
    v ∈ subrepOfLeInvariants K hK ↔ v ∈ K := Iff.rfl

/-- For any `c : FiniteGGRCoeff M` and any subspace `K ≤ (ggrRep cs c).invariants`, the quotient
representation `(subrepOfLeInvariants K hK).quotient` is an R-representation of `cs`. -/
theorem isRRep_quotient_of_le_invariants {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M)
    (K : Submodule ℂ (B →₀ ℂ)) (hK : K ≤ (ggrRep cs c).invariants) :
    IsRRep cs (subrepOfLeInvariants K hK).quotient := by
  let S := subrepOfLeInvariants K hK
  let τ := S.quotient
  let α : B → (B →₀ ℂ) ⧸ S.toSubmodule := fun s ↦ S.toSubmodule.mkQ (Finsupp.single s 1)
  refine isRRep_iff.mpr ⟨α, fun s ↦ ?_, ?_, fun r t hrt _ ↦ ?_⟩
  · obtain ⟨f, hf, hT⟩ := (isReflectionAt_ggrRep_simple cs c s).exists_dual_eq_reflection
    have hKf : S.toSubmodule ≤ LinearMap.ker (f : (B →₀ ℂ) →ₗ[ℂ] ℂ) := fun v hv ↦ by
      have hfix := (Representation.mem_invariants _ v).mp (hK hv) (cs.simple s)
      rw [hT, LinearEquiv.coe_toLinearMap, Module.reflection_apply] at hfix
      exact LinearMap.mem_ker.mpr ((smul_eq_zero.mp (sub_eq_self.mp hfix)).resolve_right
        (isReflectionAt_ggrRep_simple cs c s).ne_zero)
    let fQ : Module.Dual ℂ ((B →₀ ℂ) ⧸ S.toSubmodule) :=
      S.toSubmodule.liftQ (f : (B →₀ ℂ) →ₗ[ℂ] ℂ) hKf
    have hfQ : fQ (α s) = 2 := by simpa [fQ, α] using hf
    have hτ : τ (cs.simple s) = (Module.reflection hfQ).toLinearMap := LinearMap.ext fun q ↦ by
      obtain ⟨v, rfl⟩ := S.toSubmodule.mkQ_surjective q
      have lhs : τ (cs.simple s) (S.toSubmodule.mkQ v) = S.toSubmodule.mkQ v - f v • α s := by
        change S.toSubmodule.mkQ (ggrRep cs c (cs.simple s) v) = _
        rw [hT, LinearEquiv.coe_toLinearMap, Module.reflection_apply, map_sub, map_smul]
      have rhs : (Module.reflection hfQ).toLinearMap (S.toSubmodule.mkQ v) =
          S.toSubmodule.mkQ v - f v • α s := by
        rw [LinearEquiv.coe_toLinearMap, Module.reflection_apply]; rfl
      exact lhs.trans rhs.symm
    exact hτ ▸ isReflectionAt_reflection hfQ
  · have hrng : Set.range α =
        S.toSubmodule.mkQ '' Set.range (Finsupp.basisSingleOne : Module.Basis B ℂ (B →₀ ℂ)) := by
      ext x; simp [α]
    rw [hrng, ← Submodule.map_span, Finsupp.basisSingleOne.span_eq, Submodule.map_top,
      LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective S.toSubmodule)]
  · rw [Fintype.linearIndependent_iff]; intro f hf
    let v : B →₀ ℂ := f 0 • Finsupp.single r 1 + f 1 • Finsupp.single t 1
    have hvk : v ∈ K := (Submodule.Quotient.mk_eq_zero K).mp <| by
      change S.toSubmodule.mkQ v = 0
      rw [map_add, map_smul, map_smul]
      rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hf
      exact hf
    have hvinv : v ∈ (ggrRep cs c).invariants := hK hvk
    have hvmem : v ∈ Submodule.span ℂ ({Finsupp.single r (1 : ℂ), Finsupp.single t 1} :
        Set (B →₀ ℂ)) :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    let ψ := rhoKEquivGgrPair cs c hrt
    let w : Fin 2 → ℂ := ψ.symm ⟨v, hvmem⟩
    have hw_fix : ∀ g : DihedralGroup (M r t),
        rhoK (M r t) (c.k r t) (c.one_le hrt) (c.two_mul_le hrt) g w = w := fun g ↦ by
      have hint := LinearMap.congr_fun (ψ.symm.toIntertwiningMap.isIntertwining' g) ⟨v, hvmem⟩
      simp only [LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap] at hint
      have hvg : (pairSubrepresentation cs (ggrRep cs c) (isReflectionAt_ggrRep_simple cs c r)
          (isReflectionAt_ggrRep_simple cs c t)).toRepresentation g ⟨v, hvmem⟩ = ⟨v, hvmem⟩ :=
        Subtype.ext ((Representation.mem_invariants _ v).mp hvinv (dihedralPairHom cs r t g))
      change ψ.symm _ = _ at hint; rw [hvg] at hint; exact hint.symm
    have hw0 := eq_zero_of_rhoK_sr_fixed (c.one_le hrt) (c.two_mul_le hrt)
      (hw_fix (.sr 0)) (hw_fix (.sr 1))
    have hv0 : v = 0 := by simpa [w] using congrArg (fun z ↦ (ψ z : B →₀ ℂ)) hw0
    intro i; fin_cases i
    · simpa [v, hrt.symm] using congrArg (fun z : B →₀ ℂ ↦ z r) hv0
    · simpa [v, hrt] using congrArg (fun z : B →₀ ℂ ↦ z t) hv0

/-- In particular, `(invariantsSubrepresentation (ggrRep cs c)).quotient` is an R-representation.
-/
theorem isRRep_quotient_invariants_ggrRep {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : FiniteGGRCoeff M) :
    IsRRep cs (invariantsSubrepresentation (ggrRep cs c)).quotient := by
  have heq : subrepOfLeInvariants (ggrRep cs c).invariants le_rfl =
      invariantsSubrepresentation (ggrRep cs c) :=
    Subrepresentation.toSubmodule_injective (invariantsSubrepresentation_toSubmodule _).symm
  exact heq ▸ isRRep_quotient_of_le_invariants cs c (ggrRep cs c).invariants le_rfl

end QuotientByInvariants

/-! ### Theorem 4.10(2): Semisimplicity Criterion for R-Representations -/

section Theorem49Part2

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Given a surjective intertwining map `π : ggrRep cs c ↠ ρ` onto an R-representation `ρ`,
`ρ` is semisimple if and only if `π.ker = invariantsSubrepresentation (ggrRep cs c)`. -/
theorem isSemisimpleRepresentation_iff_ker_eq_invariants {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : FiniteGGRCoeff M) {ρ : Representation ℂ W V} (hρ : IsRRep cs ρ)
    (π : (ggrRep cs c).IntertwiningMap ρ) (hπ : Function.Surjective π) :
    ρ.IsSemisimpleRepresentation ↔ π.ker = invariantsSubrepresentation (ggrRep cs c) := by
  classical
  let V₀ := invariantsSubrepresentation (ggrRep cs c)
  refine ⟨fun hss ↦ ?_, fun hker ↦
    (isSemisimpleRepresentation_iff_of_equiv (quotKerRepEquiv π hπ)).mp
      (hker ▸ isSemisimpleRepresentation_quotient_invariants_ggrRep cs c)⟩
  have hle := ker_le_invariants_ggrRep_of_surj_rRep cs c hρ π hπ
  by_contra hne
  have hnot_ge : ¬ V₀.toSubmodule ≤ π.ker.toSubmodule := fun hge ↦
    hne (Subrepresentation.toSubmodule_injective (le_antisymm hle hge))
  rw [IsConcreteLE.not_le_iff_exists] at hnot_ge
  obtain ⟨v, hv₀, hv_nker⟩ := hnot_ge
  let e := compDirectSumEquiv cs c
  have hv_sum : v = ∑ i ∈ (e v).support,
      ((e v i : (compSubrepresentation cs c i).toSubmodule) : B →₀ ℂ) := by
    have hsym := compDirectSumEquiv_symm_apply cs c (e v)
    rwa [e.symm_apply_apply, DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum] at hsym
  have hex_j : ∃ j ∈ (e v).support,
      π ((e v j : (compSubrepresentation cs c j).toSubmodule) : B →₀ ℂ) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hv_nker (by rw [Representation.IntertwiningMap.ker_toSubmodule, LinearMap.mem_ker,
      Representation.IntertwiningMap.coe_toLinearMap, hv_sum, map_sum, Finset.sum_eq_zero hall])
  obtain ⟨j, _, hj_ne⟩ := hex_j
  let V'ⱼ := compSubrepresentation cs c j
  let V'ⱼ₀ := invariantsSubrepresentation V'ⱼ.toRepresentation
  have hevj_inv : e v j ∈ V'ⱼ₀.toSubmodule := by
    rw [invariantsSubrepresentation_toSubmodule] at hv₀ ⊢
    exact (Representation.mem_directSum_invariants_iff _ (e v)).mp
      (e.apply_mem_invariants_iff.mpr hv₀) j
  let πⱼ : V'ⱼ.toRepresentation.IntertwiningMap ρ := π.comp V'ⱼ.subtype
  let Wⱼ : Subrepresentation ρ := πⱼ.range
  have hWⱼ_ss : Wⱼ.toRepresentation.IsSemisimpleRepresentation :=
    Wⱼ.toRepresentation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.mpr
      (Wⱼ.asModuleEquivAsSubmodule.isSemisimpleModule_iff.mpr
        (@IsSemisimpleModule.submodule _ _ _ _ _
          (ρ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.mp hss) Wⱼ.asSubmodule))
  have hmemWⱼ : ∀ x, πⱼ x ∈ Wⱼ.toSubmodule := fun x ↦ by
    rw [Representation.IntertwiningMap.range_toSubmodule]; exact LinearMap.mem_range_self _ x
  let qⱼ : V'ⱼ.toRepresentation.IntertwiningMap Wⱼ.toRepresentation :=
    ⟨LinearMap.codRestrict Wⱼ.toSubmodule πⱼ.toLinearMap hmemWⱼ, fun g ↦
      LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun (πⱼ.isIntertwining' g) x)⟩
  have hqⱼ_coe : ∀ x, (qⱼ x : V) = π x.1 := fun x ↦ by simp [qⱼ, πⱼ]
  have hqⱼ_surj : Function.Surjective qⱼ := fun y ↦ by
    let y₀ : V := y.1
    have hy : y₀ ∈ LinearMap.range πⱼ.toLinearMap := by
      have hy' : y₀ ∈ πⱼ.range.toSubmodule := y.2
      rwa [Representation.IntertwiningMap.range_toSubmodule _ _ πⱼ] at hy'
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  let I₀ : Subrepresentation Wⱼ.toRepresentation := (qⱼ.comp V'ⱼ₀.subtype).range
  have hI₀_bot : I₀ ≠ ⊥ := fun hbot ↦ by
    have hmem : qⱼ (e v j) ∈ I₀.toSubmodule := by
      change qⱼ (e v j) ∈ (qⱼ.comp V'ⱼ₀.subtype).range.toSubmodule
      rw [Representation.IntertwiningMap.range_toSubmodule _ _ (qⱼ.comp V'ⱼ₀.subtype)]
      exact ⟨⟨e v j, hevj_inv⟩, by simp⟩
    rw [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hmem
    exact hj_ne (by simpa [hqⱼ_coe] using congrArg Subtype.val hmem)
  obtain ⟨s, hs⟩ := j.nonempty_supp
  have hs_mem : Finsupp.single s (1 : ℂ) ∈ V'ⱼ.toSubmodule := by
    rw [compSubrepresentation_toSubmodule]; exact Finsupp.single_mem_supported ℂ (1 : ℂ) hs
  let es : V'ⱼ.toSubmodule := ⟨Finsupp.single s 1, hs_mem⟩
  have hI₀_top : I₀ ≠ ⊤ := fun htop ↦ by
    have hes_mem : qⱼ es ∈ LinearMap.range (qⱼ.comp V'ⱼ₀.subtype).toLinearMap := by
      rw [← Representation.IntertwiningMap.range_toSubmodule _ _ (qⱼ.comp V'ⱼ₀.subtype)]
      change qⱼ es ∈ I₀.toSubmodule
      rw [htop, Subrepresentation.toSubmodule_top]; exact Submodule.mem_top
    obtain ⟨⟨u, hu⟩, hu_eq⟩ := hes_mem
    have hu_fix : V'ⱼ.toRepresentation (cs.simple s) u = u :=
      (mem_invariantsSubrepresentation _ _).mp hu (cs.simple s)
    have hq_fix : Wⱼ.toRepresentation (cs.simple s) (qⱼ es) = qⱼ es := by
      have h1 : qⱼ u = qⱼ es := by simpa using hu_eq
      rw [← h1]
      simpa using (LinearMap.congr_fun (qⱼ.isIntertwining' (cs.simple s)) u).symm.trans
        (congrArg qⱼ hu_fix)
    have hval_fix : ρ (cs.simple s) (π (Finsupp.single s 1)) = π (Finsupp.single s 1) := by
      simpa [Subrepresentation.toRepresentation_apply, hqⱼ_coe, es] using
        congrArg Subtype.val hq_fix
    have hrefl_s := isReflectionAt_image_of_surj cs (isReflectionAt_ggrRep_simple cs c s)
      (isReflectionRep_iff.mp hρ.isReflectionRep s) π hπ
    have h2 : (2 : ℂ) • π (Finsupp.single s 1) = 0 := by
      rw [two_smul]; nth_rw 1 [← hval_fix, hrefl_s.apply_self]; exact neg_add_cancel _
    exact hrefl_s.ne_zero ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
  obtain ⟨C, hC⟩ := hWⱼ_ss.exists_isCompl I₀
  have hC_top : C ≠ ⊤ := fun htop ↦ hI₀_bot (eq_bot_of_isCompl_top (htop ▸ hC))
  have hC_bot : C ≠ ⊥ := fun hbot ↦ hI₀_top (eq_top_of_isCompl_bot (hbot ▸ hC))
  let U : Subrepresentation V'ⱼ.toRepresentation :=
    { toSubmodule := C.toSubmodule.comap qⱼ.toLinearMap
      apply_mem_toSubmodule := fun g x hx ↦ by
        rw [Submodule.mem_comap] at hx ⊢
        have hint := LinearMap.congr_fun (qⱼ.isIntertwining' g) x
        simp only [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap] at hint
        change qⱼ (V'ⱼ.toRepresentation g x) ∈ C.toSubmodule
        rw [hint]; exact C.apply_mem_toSubmodule g hx }
  have hU_lt : U < ⊤ := lt_top_iff_ne_top.mpr fun hUtop ↦ hC_top <|
    Subrepresentation.toSubmodule_injective <| eq_top_iff.mpr fun y _ ↦ by
      obtain ⟨x, rfl⟩ := hqⱼ_surj y
      change x ∈ U.toSubmodule; rw [hUtop, Subrepresentation.toSubmodule_top]
      exact Submodule.mem_top
  have hU_le := compSubrep_subrep_le_invariants cs c j hU_lt
  have hC_le_I₀ : C ≤ I₀ := by
    rw [← Subrepresentation.toSubmodule_le_toSubmodule]
    change C.toSubmodule ≤ (qⱼ.comp V'ⱼ₀.subtype).range.toSubmodule
    rw [Representation.IntertwiningMap.range_toSubmodule _ _ (qⱼ.comp V'ⱼ₀.subtype)]
    intro y hy; obtain ⟨x, rfl⟩ := hqⱼ_surj y; exact ⟨⟨x, hU_le hy⟩, by simp⟩
  exact hC_bot (le_bot_iff.mp (hC.inf_eq_bot ▸ le_inf hC_le_I₀ le_rfl))

/-- Version of `isSemisimpleRepresentation_iff_ker_eq_invariants` for an arbitrary generalized
geometric representation `(V', ρ')` when `∀ r t, M r t ≠ 0`. -/
theorem isSemisimpleRepresentation_iff_ker_eq_invariants_of_ggr (hm : ∀ r t, M r t ≠ 0)
    {V' V : Type*} [AddCommGroup V'] [Module ℂ V'] [AddCommGroup V] [Module ℂ V]
    {ρ' : Representation ℂ W V'} {ρ : Representation ℂ W V}
    (hV' : IsGeneralizedGeometricRep cs ρ') (hρ : IsRRep cs ρ)
    (π : ρ'.IntertwiningMap ρ) (hπ : Function.Surjective π) :
    ρ.IsSemisimpleRepresentation ↔ π.ker = invariantsSubrepresentation ρ' := by
  obtain ⟨c, ⟨e⟩⟩ := exists_ggrCoeff_equiv_of_isGeneralizedGeometricRep cs hm hV'
  let π' := π.comp e.symm.toIntertwiningMap
  rw [isSemisimpleRepresentation_iff_ker_eq_invariants cs c hρ π' (hπ.comp e.symm.surjective)]
  let iso := subrepOrderIsoOfEquiv e
  have hker_iso : iso π.ker = π'.ker := Subrepresentation.toSubmodule_injective <| by
    ext x
    simp only [iso, subrepOrderIsoOfEquiv_toSubmodule, Submodule.mem_map,
      Representation.IntertwiningMap.ker_toSubmodule, LinearMap.mem_ker,
      Representation.IntertwiningMap.coe_toLinearMap]
    exact ⟨by rintro ⟨v, hv, rfl⟩; simp [π', hv],
      fun hx ↦ ⟨e.symm x, by simpa [π'] using hx, e.apply_symm_apply x⟩⟩
  rw [← hker_iso, ← map_invariantsSubrepresentation_of_equiv e, iso.injective.eq_iff]

end Theorem49Part2

/-! ### Theorem 4.10(3): Classification of Semisimple and Simple R-Representations -/

section Theorem49Part3

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Setoid of representation equivalence on semisimple R-representations on `(B →₀ ℂ) ⧸ K`. -/
@[expose] def semisimpleRRepIsoClassSetoid :
    Setoid ((K : Submodule ℂ (B →₀ ℂ)) ×
      {ρ : Representation ℂ W ((B →₀ ℂ) ⧸ K) // IsRRep cs ρ ∧ ρ.IsSemisimpleRepresentation}) where
  r x y := Nonempty (x.2.1.Equiv y.2.1)
  iseqv := { refl := fun _ ↦ ⟨.refl _⟩, symm := fun ⟨e⟩ ↦ ⟨e.symm⟩,
             trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Isomorphism classes of semisimple R-representations of `(W, S)`. -/
@[expose] def SemisimpleRRepIsoClass : Type _ := Quotient (semisimpleRRepIsoClassSetoid cs)

/-- Canonical class in `SemisimpleRRepIsoClass cs` of a semisimple R-representation on
`(B →₀ ℂ) ⧸ K`. -/
def SemisimpleRRepIsoClass.mk (K : Submodule ℂ (B →₀ ℂ))
    (ρ : Representation ℂ W ((B →₀ ℂ) ⧸ K)) (hρ : IsRRep cs ρ)
    (hss : ρ.IsSemisimpleRepresentation) : SemisimpleRRepIsoClass cs :=
  Quotient.mk (semisimpleRRepIsoClassSetoid cs) ⟨K, ⟨ρ, hρ, hss⟩⟩

theorem SemisimpleRRepIsoClass.mk_eq_iff {K₁ K₂ : Submodule ℂ (B →₀ ℂ)}
    {ρ₁ : Representation ℂ W ((B →₀ ℂ) ⧸ K₁)} {ρ₂ : Representation ℂ W ((B →₀ ℂ) ⧸ K₂)}
    (hρ₁ : IsRRep cs ρ₁) (hss₁ : ρ₁.IsSemisimpleRepresentation)
    (hρ₂ : IsRRep cs ρ₂) (hss₂ : ρ₂.IsSemisimpleRepresentation) :
    SemisimpleRRepIsoClass.mk cs K₁ ρ₁ hρ₁ hss₁ =
      SemisimpleRRepIsoClass.mk cs K₂ ρ₂ hρ₂ hss₂ ↔ Nonempty (ρ₁.Equiv ρ₂) :=
  Quotient.eq (r := semisimpleRRepIsoClassSetoid cs)

/-- Canonical map sending any semisimple R-representation `(V, ρ)` on an arbitrary complex vector
space `V` to its isomorphism class in `SemisimpleRRepIsoClass cs`. -/
noncomputable def toSemisimpleRRepIsoClass {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ W V} (hρ : IsRRep cs ρ) (hss : ρ.IsSemisimpleRepresentation) :
    SemisimpleRRepIsoClass cs :=
  let L : (B →₀ ℂ) →ₗ[ℂ] V := Finsupp.linearCombination ℂ (isRRep_iff.mp hρ).choose
  have hsurj : Function.Surjective L := LinearMap.range_eq_top.mp
    (by rw [Finsupp.range_linearCombination, (isRRep_iff.mp hρ).choose_spec.2.1])
  let e : V ≃ₗ[ℂ] ((B →₀ ℂ) ⧸ LinearMap.ker L) := (L.quotKerEquivOfSurjective hsurj).symm
  let eqv := equivConjRepOfLinearEquiv ρ e
  SemisimpleRRepIsoClass.mk cs (LinearMap.ker L) (conjRepOfLinearEquiv ρ e)
    (hρ.of_equiv eqv) ((isSemisimpleRepresentation_iff_of_equiv eqv).mp hss)

theorem toSemisimpleRRepIsoClass_eq_iff {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] {ρ₁ : Representation ℂ W V₁} {ρ₂ : Representation ℂ W V₂}
    (hρ₁ : IsRRep cs ρ₁) (hss₁ : ρ₁.IsSemisimpleRepresentation)
    (hρ₂ : IsRRep cs ρ₂) (hss₂ : ρ₂.IsSemisimpleRepresentation) :
    toSemisimpleRRepIsoClass cs hρ₁ hss₁ = toSemisimpleRRepIsoClass cs hρ₂ hss₂ ↔
      Nonempty (ρ₁.Equiv ρ₂) := by
  dsimp only [toSemisimpleRRepIsoClass]; rw [SemisimpleRRepIsoClass.mk_eq_iff]
  let L₁ : (B →₀ ℂ) →ₗ[ℂ] V₁ := Finsupp.linearCombination ℂ (isRRep_iff.mp hρ₁).choose
  have hsurj₁ : Function.Surjective L₁ := LinearMap.range_eq_top.mp
    (by rw [Finsupp.range_linearCombination, (isRRep_iff.mp hρ₁).choose_spec.2.1])
  let eqv₁ := equivConjRepOfLinearEquiv ρ₁ (L₁.quotKerEquivOfSurjective hsurj₁).symm
  let L₂ : (B →₀ ℂ) →ₗ[ℂ] V₂ := Finsupp.linearCombination ℂ (isRRep_iff.mp hρ₂).choose
  have hsurj₂ : Function.Surjective L₂ := LinearMap.range_eq_top.mp
    (by rw [Finsupp.range_linearCombination, (isRRep_iff.mp hρ₂).choose_spec.2.1])
  let eqv₂ := equivConjRepOfLinearEquiv ρ₂ (L₂.quotKerEquivOfSurjective hsurj₂).symm
  exact ⟨fun ⟨f⟩ ↦ ⟨eqv₁.trans (f.trans eqv₂.symm)⟩, fun ⟨f⟩ ↦ ⟨eqv₁.symm.trans (f.trans eqv₂)⟩⟩

@[simp] theorem toSemisimpleRRepIsoClass_mk {K : Submodule ℂ (B →₀ ℂ)}
    {ρ : Representation ℂ W ((B →₀ ℂ) ⧸ K)} (hρ : IsRRep cs ρ)
    (hss : ρ.IsSemisimpleRepresentation) :
    toSemisimpleRRepIsoClass cs hρ hss = SemisimpleRRepIsoClass.mk cs K ρ hρ hss := by
  dsimp only [toSemisimpleRRepIsoClass]; rw [SemisimpleRRepIsoClass.mk_eq_iff]
  let L : (B →₀ ℂ) →ₗ[ℂ] ((B →₀ ℂ) ⧸ K) := Finsupp.linearCombination ℂ (isRRep_iff.mp hρ).choose
  have hsurj : Function.Surjective L := LinearMap.range_eq_top.mp
    (by rw [Finsupp.range_linearCombination, (isRRep_iff.mp hρ).choose_spec.2.1])
  exact ⟨(equivConjRepOfLinearEquiv ρ (L.quotKerEquivOfSurjective hsurj).symm).symm⟩

/-- Isomorphism class in `SemisimpleRRepIsoClass cs` of
`(invariantsSubrepresentation (ggrRep cs c)).quotient`. -/
noncomputable def quotientInvariantsIsoClass (c : FiniteGGRCoeff M) :
    SemisimpleRRepIsoClass cs :=
  SemisimpleRRepIsoClass.mk cs (invariantsSubrepresentation (ggrRep cs c)).toSubmodule
    (invariantsSubrepresentation (ggrRep cs c)).quotient
    (isRRep_quotient_invariants_ggrRep cs c)
    (isSemisimpleRepresentation_quotient_invariants_ggrRep cs c)

private noncomputable def quotientInvariantsFromGGR (hm : ∀ r t, M r t ≠ 0) (q : GGRIsoClass cs) :
    SemisimpleRRepIsoClass cs :=
  let p := ggrClassificationEquiv cs hm q
  quotientInvariantsIsoClass cs (exists_ggrCoeff_sigma_eq p.1 p.2).choose

private theorem quotientInvariantsFromGGR_ggrRepIsoClass (hm : ∀ r t, M r t ≠ 0)
    (c : FiniteGGRCoeff M) :
    quotientInvariantsFromGGR cs hm (ggrRepIsoClass cs c) = quotientInvariantsIsoClass cs c := by
  dsimp only [quotientInvariantsFromGGR]
  have hcl : ggrClassificationEquiv cs hm (ggrRepIsoClass cs c) =
      ⟨c.toFiniteGGRAngle, c.assocChar⟩ :=
    ggrClassificationEquiv_ggrRepIsoClass cs hm c
  have hcongr : ∀ {p₁ p₂ : (ang : FiniteGGRAngle M) ×
        (Multiplicative ang.assocGraph.FirstHomology →* ℂˣ)}, p₁ = p₂ →
      quotientInvariantsIsoClass cs (exists_ggrCoeff_sigma_eq p₁.1 p₁.2).choose =
        quotientInvariantsIsoClass cs (exists_ggrCoeff_sigma_eq p₂.1 p₂.2).choose := by
    rintro p₁ _ rfl; rfl
  rw [hcongr hcl]
  have hc := (exists_ggrCoeff_sigma_eq c.toFiniteGGRAngle c.assocChar).choose_spec
  obtain ⟨e⟩ := (ggrRep_equiv_iff cs).mpr hc
  have hsub := map_invariantsSubrepresentation_of_equiv e
  have eqv := quotientEquivOfEquiv e (invariantsSubrepresentation _)
  let hquot : (subrepOrderIsoOfEquiv e (invariantsSubrepresentation _)).quotient.Equiv
      (invariantsSubrepresentation (ggrRep cs c)).quotient :=
    hsub ▸ Representation.Equiv.refl _
  exact Quotient.sound ⟨eqv.trans hquot⟩

private theorem quotientInvariantsFromGGR_bijective (hm : ∀ r t, M r t ≠ 0) :
    Function.Bijective (quotientInvariantsFromGGR cs hm) := by
  refine ⟨fun q₁ q₂ h ↦ ?_, fun s ↦ Quotient.inductionOn s fun x ↦ ?_⟩
  · have hex_cls : ∀ q : GGRIsoClass cs, ∃ c : FiniteGGRCoeff M, q = ggrRepIsoClass cs c := by
      intro q
      obtain ⟨c, hc⟩ := exists_ggrCoeff_sigma_eq
        (ggrClassificationEquiv cs hm q).1 (ggrClassificationEquiv cs hm q).2
      refine ⟨c, (ggrClassificationEquiv cs hm).injective ?_⟩
      rw [ggrClassificationEquiv_ggrRepIsoClass]; exact hc.symm
    obtain ⟨c₁, rfl⟩ := hex_cls q₁
    obtain ⟨c₂, rfl⟩ := hex_cls q₂
    rw [quotientInvariantsFromGGR_ggrRepIsoClass, quotientInvariantsFromGGR_ggrRepIsoClass] at h
    dsimp only [quotientInvariantsIsoClass] at h
    rw [SemisimpleRRepIsoClass.mk_eq_iff] at h
    obtain ⟨e⟩ := h
    let V₀₁ := invariantsSubrepresentation (ggrRep cs c₁)
    let V₀₂ := invariantsSubrepresentation (ggrRep cs c₂)
    rw [← toGGRIsoClass_ggrRep, ← toGGRIsoClass_ggrRep, toGGRIsoClass_eq_iff]
    exact ggrRep_equiv_of_surj_rRep cs (isRRep_quotient_invariants_ggrRep cs c₂)
      (e.toIntertwiningMap.comp V₀₁.quotientMk)
      (e.surjective.comp V₀₁.quotientMk_surjective) V₀₂.quotientMk V₀₂.quotientMk_surjective
  · let c := (exists_ggr_surj_of_isRRep cs hm x.2.2.1).choose
    obtain ⟨π, hπ, _⟩ := (exists_ggr_surj_of_isRRep cs hm x.2.2.1).choose_spec
    refine ⟨ggrRepIsoClass cs c, ?_⟩
    rw [quotientInvariantsFromGGR_ggrRepIsoClass]
    have hker := (isSemisimpleRepresentation_iff_ker_eq_invariants cs c x.2.2.1 π hπ).mp x.2.2.2
    let hq : (invariantsSubrepresentation (ggrRep cs c)).quotient.Equiv π.ker.quotient :=
      hker.symm ▸ Representation.Equiv.refl _
    exact Quotient.sound ⟨hq.trans (quotKerRepEquiv π hπ)⟩

/-- Explicit bijection between isomorphism classes of semisimple R-representations and isomorphism
classes of generalized geometric representations (`∀ r t, M r t ≠ 0`). -/
noncomputable def semisimpleRRepEquivGGRIsoClass (hm : ∀ r t, M r t ≠ 0) :
    SemisimpleRRepIsoClass cs ≃ GGRIsoClass cs :=
  (Equiv.ofBijective (quotientInvariantsFromGGR cs hm)
    (quotientInvariantsFromGGR_bijective cs hm)).symm

@[simp] theorem semisimpleRRepEquivGGRIsoClass_symm_ggrRepIsoClass (hm : ∀ r t, M r t ≠ 0)
    (c : FiniteGGRCoeff M) :
    (semisimpleRRepEquivGGRIsoClass cs hm).symm (ggrRepIsoClass cs c) =
      quotientInvariantsIsoClass cs c :=
  quotientInvariantsFromGGR_ggrRepIsoClass cs hm c

@[simp] theorem semisimpleRRepEquivGGRIsoClass_quotientInvariants (hm : ∀ r t, M r t ≠ 0)
    (c : FiniteGGRCoeff M) :
    semisimpleRRepEquivGGRIsoClass cs hm (quotientInvariantsIsoClass cs c) =
      ggrRepIsoClass cs c :=
  (semisimpleRRepEquivGGRIsoClass cs hm).symm.injective
    (by rw [Equiv.symm_apply_apply, semisimpleRRepEquivGGRIsoClass_symm_ggrRepIsoClass])

/-- Explicit classification bijection between isomorphism classes of semisimple R-representations
and pairs `(ang, χ)` of angle parameters and homology characters on `ang.assocGraph`. -/
noncomputable def semisimpleRRepClassificationEquiv (hm : ∀ r t, M r t ≠ 0) :
    SemisimpleRRepIsoClass cs ≃
      (ang : FiniteGGRAngle M) × (Multiplicative ang.assocGraph.FirstHomology →* ℂˣ) :=
  (semisimpleRRepEquivGGRIsoClass cs hm).trans (ggrClassificationEquiv cs hm)

@[simp] theorem semisimpleRRepClassificationEquiv_quotientInvariants (hm : ∀ r t, M r t ≠ 0)
    (c : FiniteGGRCoeff M) :
    semisimpleRRepClassificationEquiv cs hm (quotientInvariantsIsoClass cs c) =
      ⟨c.toFiniteGGRAngle, c.assocChar⟩ := by simp [semisimpleRRepClassificationEquiv]

@[simp] theorem semisimpleRRepClassificationEquiv_symm_apply_ggrCoeff (hm : ∀ r t, M r t ≠ 0)
    (c : FiniteGGRCoeff M) :
    (semisimpleRRepClassificationEquiv cs hm).symm ⟨c.toFiniteGGRAngle, c.assocChar⟩ =
      quotientInvariantsIsoClass cs c := by simp [semisimpleRRepClassificationEquiv]

/-- If `π : ggrRep cs c ↠ ρ` is surjective onto a semisimple R-representation, then
`semisimpleRRepClassificationEquiv` maps `(V, ρ)` to `⟨c.toFiniteGGRAngle, c.assocChar⟩`. -/
theorem semisimpleRRepClassificationEquiv_of_surj (hm : ∀ r t, M r t ≠ 0)
    {V : Type*} [AddCommGroup V] [Module ℂ V] {c : FiniteGGRCoeff M}
    {ρ : Representation ℂ W V} (hρ : IsRRep cs ρ) (hss : ρ.IsSemisimpleRepresentation)
    (π : (ggrRep cs c).IntertwiningMap ρ) (hπ : Function.Surjective π) :
    semisimpleRRepClassificationEquiv cs hm (toSemisimpleRRepIsoClass cs hρ hss) =
      ⟨c.toFiniteGGRAngle, c.assocChar⟩ := by
  have hker := (isSemisimpleRepresentation_iff_ker_eq_invariants cs c hρ π hπ).mp hss
  have eqv : ρ.Equiv (invariantsSubrepresentation (ggrRep cs c)).quotient :=
    (hker ▸ quotKerRepEquiv π hπ).symm
  have hcls : toSemisimpleRRepIsoClass cs hρ hss = quotientInvariantsIsoClass cs c := by
    rw [quotientInvariantsIsoClass, ← toSemisimpleRRepIsoClass_mk,
      toSemisimpleRRepIsoClass_eq_iff]
    exact ⟨eqv⟩
  rw [hcls, semisimpleRRepClassificationEquiv_quotientInvariants]

/-- The quotient `(invariantsSubrepresentation (ggrRep cs c)).quotient` is irreducible if and only
if the associated graph `c.assocGraph` is connected. -/
theorem isIrreducible_quotient_invariants_ggrRep_iff_connected (c : FiniteGGRCoeff M) :
    (invariantsSubrepresentation (ggrRep cs c)).quotient.IsIrreducible ↔
      c.assocGraph.Connected := by
  let V₀ := invariantsSubrepresentation (ggrRep cs c)
  refine ⟨fun hirr ↦ ?_, isIrreducible_quotient_invariants_ggrRep_of_connected cs c⟩
  have : Nonempty B := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have : Subsingleton ((B →₀ ℂ) ⧸ V₀.toSubmodule) := ⟨fun x y ↦ by
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      congr 1; ext b; exact hemp.elim b⟩
    exact hirr.bot_ne_top (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  refine ⟨fun s₀ t₀ ↦ ?_⟩; by_contra hnot_reach
  let i₀ := c.assocGraph.connectedComponentMk s₀
  let j₀ := c.assocGraph.connectedComponentMk t₀
  have hji : j₀ ≠ i₀ := fun h ↦ hnot_reach (SimpleGraph.ConnectedComponent.eq.mp h.symm)
  let U : Subrepresentation V₀.quotient :=
    (V₀.quotientMk.comp (compSubrepresentation cs c i₀).subtype).range
  have hs₀_mem : Finsupp.single s₀ (1 : ℂ) ∈ (compSubrepresentation cs c i₀).toSubmodule := by
    rw [compSubrepresentation_toSubmodule]
    exact Finsupp.single_mem_supported ℂ (1 : ℂ) (by rfl : s₀ ∈ i₀.supp)
  have hU_bot : U ≠ ⊥ := fun hbot ↦ by
    have hmem : V₀.quotientMk (Finsupp.single s₀ 1) ∈ U.toSubmodule :=
      ⟨⟨Finsupp.single s₀ 1, hs₀_mem⟩, by simp⟩
    rw [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot,
      Subrepresentation.coe_quotientMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      invariantsSubrepresentation_toSubmodule] at hmem
    exact not_fixed_ggrRep_simple_single cs c s₀
      ((Representation.mem_invariants _ _).mp hmem (cs.simple s₀))
  have ht₀_mem : V₀.quotientMk (Finsupp.single t₀ 1) ∈ U.toSubmodule := by
    rw [(hirr.eq_bot_or_eq_top U).resolve_left hU_bot, Subrepresentation.toSubmodule_top]
    exact Submodule.mem_top
  obtain ⟨⟨u, hu⟩, hu_eq⟩ := ht₀_mem
  have hdiff_inv : u - Finsupp.single t₀ (1 : ℂ) ∈ (ggrRep cs c).invariants := by
    have hmk : V₀.quotientMk u = V₀.quotientMk (Finsupp.single t₀ 1) := by simpa using hu_eq
    rwa [Subrepresentation.coe_quotientMk, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.eq, invariantsSubrepresentation_toSubmodule] at hmk
  have hfix := (Representation.mem_invariants _ _).mp hdiff_inv (cs.simple t₀)
  have hu_fix : ggrRep cs c (cs.simple t₀) u = u :=
    ggrRep_parabolic_apply_eq_self_of_ne cs c hji
      (cs.simple_mem_parabolic (by rfl : t₀ ∈ j₀.supp)) hu
  rw [map_sub, hu_fix, ggrRep_simple_single_self, sub_neg_eq_add] at hfix
  have heval := congrArg (fun f : B →₀ ℂ ↦ f t₀) hfix
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_eq_same] at heval
  exact two_ne_zero (by linear_combination heval : (2 : ℂ) = 0)

/-- A semisimple R-representation is irreducible if and only if its classifying associated graph
is connected. -/
theorem isIrreducible_semisimpleRRep_iff (hm : ∀ r t, M r t ≠ 0)
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ W V}
    (hρ : IsRRep cs ρ) (hss : ρ.IsSemisimpleRepresentation) :
    ρ.IsIrreducible ↔
      (semisimpleRRepClassificationEquiv cs hm
        (toSemisimpleRRepIsoClass cs hρ hss)).1.assocGraph.Connected := by
  obtain ⟨c, π, hπ, _⟩ := exists_ggr_surj_of_isRRep cs hm hρ
  rw [semisimpleRRepClassificationEquiv_of_surj cs hm hρ hss π hπ]
  have hker := (isSemisimpleRepresentation_iff_ker_eq_invariants cs c hρ π hπ).mp hss
  exact (isIrreducible_iff_of_equiv (hker ▸ quotKerRepEquiv π hπ)).symm.trans
    (isIrreducible_quotient_invariants_ggrRep_iff_connected cs c)

/-- An R-representation `(V, ρ)` (`∀ r t, M r t ≠ 0`) is irreducible if and only if it is
semisimple and its classifying associated graph is connected. -/
theorem isIrreducible_rRep_iff (hm : ∀ r t, M r t ≠ 0)
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ W V} (hρ : IsRRep cs ρ) :
    ρ.IsIrreducible ↔
      ∃ hss : ρ.IsSemisimpleRepresentation,
        (semisimpleRRepClassificationEquiv cs hm
          (toSemisimpleRRepIsoClass cs hρ hss)).1.assocGraph.Connected :=
  ⟨fun hirr ↦
    let hss := isSemisimpleRepresentation_of_isIrreducible hirr
    ⟨hss, (isIrreducible_semisimpleRRep_iff cs hm hρ hss).mp hirr⟩,
    fun ⟨hss, hconn⟩ ↦ (isIrreducible_semisimpleRRep_iff cs hm hρ hss).mpr hconn⟩

end Theorem49Part3

/-! ### Corollary 4.12: Kernel Parameterization of R-Representation Quotients -/

section Corollary411

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma exists_component_smul_of_surj_reflectionRep {V : Type*} [AddCommGroup V]
    [Module ℂ V] (c : FiniteGGRCoeff M) {ρ : Representation ℂ W V} (hρ : IsReflectionRep cs ρ)
    (π : (ggrRep cs c).IntertwiningMap ρ) (hπ : Function.Surjective π)
    (ψ : (ggrRep cs c).IntertwiningMap ρ) :
    ∃ μ : c.assocGraph.ConnectedComponent → ℂ,
      ∀ s : B, ψ (Finsupp.single s 1) =
        μ (c.assocGraph.connectedComponentMk s) • π (Finsupp.single s 1) := by
  have hrefl : ∀ s : B, IsReflectionAt (ρ (cs.simple s)) (π (Finsupp.single s 1)) := fun s ↦
    isReflectionAt_image_of_surj cs (isReflectionAt_ggrRep_simple cs c s)
      (isReflectionRep_iff.mp hρ s) π hπ
  have hex_sc : ∀ s : B, ∃ a : ℂ, ψ (Finsupp.single s 1) = a • π (Finsupp.single s 1) :=
    fun s ↦ by
      have hint := LinearMap.congr_fun (ψ.isIntertwining' (cs.simple s)) (Finsupp.single s 1)
      simp only [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap,
        ggrRep_simple_single_self, map_neg] at hint
      have hsub := (hrefl s).sub_apply_mem_span (ψ (Finsupp.single s 1))
      rw [hint.symm, sub_neg_eq_add, ← two_smul ℂ _] at hsub
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
        (by simpa using (Submodule.span ℂ {π (Finsupp.single s 1)}).smul_mem (2⁻¹ : ℂ) hsub)
      exact ⟨a, ha.symm⟩
  let sc : B → ℂ := fun s ↦ (hex_sc s).choose
  have hsc : ∀ s : B, ψ (Finsupp.single s 1) = sc s • π (Finsupp.single s 1) := fun s ↦
    (hex_sc s).choose_spec
  have hadj_eq : ∀ {r t : B}, c.assocGraph.Adj r t → sc r = sc t := fun {r t} hadj ↦ by
    obtain ⟨hrt, h2k⟩ := c.assocGraph_adj_iff.mp hadj
    set γ : ℂ := 2 * ((c.a r t : ℂ) / (c.a t r : ℂ)) *
      (Real.cos ((c.k r t : ℝ) * Real.pi / M r t) : ℂ)
    have h1 : ψ (ggrRep cs c (cs.simple r) (Finsupp.single t 1)) =
        sc t • π (Finsupp.single t 1) + (γ * sc r) • π (Finsupp.single r 1) := by
      rw [ggrRep_simple_single_of_ne cs c hrt, map_add, map_smul, hsc t, hsc r, smul_smul]
    have h2 : ψ (ggrRep cs c (cs.simple r) (Finsupp.single t 1)) =
        sc t • π (Finsupp.single t 1) + (γ * sc t) • π (Finsupp.single r 1) := by
      have hintψ := LinearMap.congr_fun (ψ.isIntertwining' (cs.simple r)) (Finsupp.single t 1)
      have hintπ := LinearMap.congr_fun (π.isIntertwining' (cs.simple r)) (Finsupp.single t 1)
      simp only [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap]
        at hintψ hintπ
      rw [hintψ, hsc t, map_smul, ← hintπ, ggrRep_simple_single_of_ne cs c hrt,
        map_add, map_smul, smul_add, smul_smul, mul_comm (sc t) γ]
    have hsub : (γ * (sc r - sc t)) • π (Finsupp.single r 1) = 0 := by
      rw [mul_sub, sub_smul, sub_eq_zero]; exact add_left_cancel (h1.symm.trans h2)
    have hγ0 : γ ≠ 0 := mul_ne_zero
      (mul_ne_zero two_ne_zero (div_ne_zero (Units.ne_zero _) (Units.ne_zero _)))
      (cos_k_pi_div_m_ne_zero (c.one_le hrt) h2k)
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hrefl r).ne_zero)).resolve_left hγ0)
  have hwalk : ∀ {r t : B} (_ : c.assocGraph.Walk r t), sc r = sc t := fun p ↦ by
    induction p with
    | nil => rfl
    | cons huv _ ih => exact (hadj_eq huv).trans ih
  exact ⟨fun C ↦ Quot.liftOn C sc fun _ _ h ↦
    (SimpleGraph.ConnectedComponent.exact (SimpleGraph.ConnectedComponent.sound h)).elim hwalk,
    fun s ↦ hsc s⟩

/-- When `c.assocGraph` is connected and `π : ggrRep cs c ↠ ρ` is surjective onto an
R-representation, every intertwining map `ψ : ggrRep cs c → ρ` is a unique scalar multiple of `π`.
-/
theorem existsUnique_smul_intertwiningMap_of_surj_connected {V : Type*} [AddCommGroup V]
    [Module ℂ V] (c : FiniteGGRCoeff M) (hconn : c.assocGraph.Connected)
    {ρ : Representation ℂ W V} (hρ : IsRRep cs ρ)
    (π : (ggrRep cs c).IntertwiningMap ρ) (hπ : Function.Surjective π)
    (ψ : (ggrRep cs c).IntertwiningMap ρ) : ∃! a : ℂ, ψ = a • π := by
  obtain ⟨s₀⟩ := hconn.nonempty
  obtain ⟨μ, hμ⟩ := exists_component_smul_of_surj_reflectionRep cs c hρ.isReflectionRep π hπ ψ
  let a₀ : ℂ := μ (c.assocGraph.connectedComponentMk s₀)
  have hψ : ψ = a₀ • π := Representation.IntertwiningMap.ext <|
    Finsupp.basisSingleOne.ext fun s ↦ by
      simp only [Finsupp.coe_basisSingleOne]
      change ψ (Finsupp.single s 1) = a₀ • π (Finsupp.single s 1)
      rw [hμ s, SimpleGraph.ConnectedComponent.eq.mpr (hconn s s₀)]
  refine ⟨a₀, hψ, fun b hb ↦ ?_⟩
  have hne := image_reflectionVector_ne_zero cs (isReflectionAt_ggrRep_simple cs c s₀)
    (isReflectionRep_iff.mp hρ.isReflectionRep s₀) π hπ
  have heval : (b - a₀) • π (Finsupp.single s₀ 1) = 0 := by
    rw [sub_smul, sub_eq_zero]
    simpa using DFunLike.congr_fun (hb.symm.trans hψ) (Finsupp.single s₀ 1)
  exact sub_eq_zero.mp ((smul_eq_zero.mp heval).resolve_right hne)

/-- Any R-representation quotient of `ggrRep cs c` with connected `c.assocGraph` has scalar
endomorphism algebra (`Representation.IsOfRealType`). -/
theorem isOfRealType_rRep_of_surj_connected {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : FiniteGGRCoeff M) (hconn : c.assocGraph.Connected) {ρ : Representation ℂ W V}
    (hρ : IsRRep cs ρ) (π : (ggrRep cs c).IntertwiningMap ρ) (hπ : Function.Surjective π) :
    ρ.IsOfRealType := by
  obtain ⟨s₀⟩ := hconn.nonempty
  have hne := image_reflectionVector_ne_zero cs (isReflectionAt_ggrRep_simple cs c s₀)
    (isReflectionRep_iff.mp hρ.isReflectionRep s₀) π hπ
  have : Nontrivial V := ⟨⟨π (Finsupp.single s₀ 1), 0, hne⟩⟩
  rw [Representation.isOfRealType_iff]; refine ⟨inferInstance, fun f ↦ ?_⟩
  let fInt := ρ.intertwiningAlgEquivEndSubalgebra.symm f
  obtain ⟨a, ha, _⟩ :=
    existsUnique_smul_intertwiningMap_of_surj_connected cs c hconn hρ π hπ (fInt.comp π)
  refine ⟨a, Subtype.ext <| LinearMap.ext fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hπ y
  have hx := DFunLike.congr_fun ha x
  simp only [Representation.IntertwiningMap.comp_apply, Representation.IntertwiningMap.smul_apply,
    fInt, ← Representation.IntertwiningMap.coe_toLinearMap,
    Representation.toLinearMap_intertwiningAlgEquivEndSubalgebra_symm_apply] at hx
  simpa [Representation.coe_algebraMap_endSubalgebra_apply] using hx.symm

/-- When `c.assocGraph` is connected, two R-representation quotients `π₁ : ggrRep cs c ↠ ρ₁` and
`π₂ : ggrRep cs c ↠ ρ₂` are isomorphic if and only if `π₁.ker = π₂.ker`. -/
theorem rRep_equiv_iff_ker_eq_of_connected {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] (c : FiniteGGRCoeff M) (hconn : c.assocGraph.Connected)
    {ρ₁ : Representation ℂ W V₁} {ρ₂ : Representation ℂ W V₂}
    (hρ₁ : IsRRep cs ρ₁) (hρ₂ : IsRRep cs ρ₂)
    (π₁ : (ggrRep cs c).IntertwiningMap ρ₁) (hπ₁ : Function.Surjective π₁)
    (π₂ : (ggrRep cs c).IntertwiningMap ρ₂) (hπ₂ : Function.Surjective π₂) :
    Nonempty (ρ₁.Equiv ρ₂) ↔ π₁.ker = π₂.ker := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun hker ↦
    ⟨(quotKerRepEquiv π₁ hπ₁).symm.trans (hker ▸ quotKerRepEquiv π₂ hπ₂)⟩⟩
  obtain ⟨s₀⟩ := hconn.nonempty
  obtain ⟨a, ha, _⟩ := existsUnique_smul_intertwiningMap_of_surj_connected cs c hconn hρ₂ π₂ hπ₂
    (φ.toIntertwiningMap.comp π₁)
  have hne₁ := image_reflectionVector_ne_zero cs (isReflectionAt_ggrRep_simple cs c s₀)
    (isReflectionRep_iff.mp hρ₁.isReflectionRep s₀) π₁ hπ₁
  have ha0 : a ≠ 0 := by
    rintro rfl
    have hs₀ := DFunLike.congr_fun ha (Finsupp.single s₀ 1)
    simp only [Representation.IntertwiningMap.comp_apply,
      Representation.Equiv.coe_toIntertwiningMap, zero_smul,
      Representation.IntertwiningMap.coe_zero, Pi.zero_apply] at hs₀
    exact hne₁ (φ.injective (hs₀.trans (map_zero φ).symm))
  apply Subrepresentation.toSubmodule_injective; ext v
  simp only [Representation.IntertwiningMap.ker_toSubmodule, LinearMap.mem_ker,
    Representation.IntertwiningMap.coe_toLinearMap]
  have hv : φ (π₁ v) = a • π₂ v := DFunLike.congr_fun ha v
  exact ⟨fun h1 ↦ (smul_eq_zero.mp (hv.symm.trans (by rw [h1, map_zero]))).resolve_left ha0,
    fun h2 ↦ φ.injective (show φ (π₁ v) = φ 0 by rw [hv, h2, smul_zero, map_zero])⟩

/-- Subspace-quotient form: when `c.assocGraph` is connected, for any subspaces
`K₁, K₂ ≤ (ggrRep cs c).invariants`, the quotients by `K₁` and `K₂` are isomorphic as
`W`-representations if and only if `K₁ = K₂`. -/
theorem quotient_le_invariants_equiv_iff_eq_of_connected (c : FiniteGGRCoeff M)
    (hconn : c.assocGraph.Connected) (K₁ K₂ : Submodule ℂ (B →₀ ℂ))
    (h₁ : K₁ ≤ (ggrRep cs c).invariants) (h₂ : K₂ ≤ (ggrRep cs c).invariants) :
    Nonempty ((subrepOfLeInvariants K₁ h₁).quotient.Equiv
      (subrepOfLeInvariants K₂ h₂).quotient) ↔ K₁ = K₂ := by
  let S₁ := subrepOfLeInvariants K₁ h₁; let S₂ := subrepOfLeInvariants K₂ h₂
  rw [rRep_equiv_iff_ker_eq_of_connected cs c hconn
    (isRRep_quotient_of_le_invariants cs c K₁ h₁) (isRRep_quotient_of_le_invariants cs c K₂ h₂)
    S₁.quotientMk S₁.quotientMk_surjective S₂.quotientMk S₂.quotientMk_surjective,
    S₁.ker_quotientMk, S₂.ker_quotientMk, ← Subrepresentation.toSubmodule_injective.eq_iff]
  rfl

end Corollary411

/-! ### Example 4.13: Counterexample in Disconnected Type `Ã₂ × Ã₂` -/

section Example412

private lemma oneCoeff_a {B : Type*} (M : CoxeterMatrix B) (hm : ∀ r t, M r t ≠ 0) (r t : B) :
    (oneCoeff M hm).a r t = 1 := rfl

private lemma oneCoeff_k_of_ne {B : Type*} {M : CoxeterMatrix B} (hm : ∀ r t, M r t ≠ 0)
    {r t : B} (hrt : r ≠ t) : (oneCoeff M hm).k r t = 1 := oneAngle_k_of_ne hm hrt

/-- Coxeter matrix of type `Ã₂ × Ã₂` on `Fin 3 ⊕ Fin 3`: two disjoint copies of
`affineACoxeterMatrix 2` with off-component entries `2`. -/
def affineA2ProdMatrix : CoxeterMatrix (Fin 3 ⊕ Fin 3) where
  M := Matrix.of fun x y : Fin 3 ⊕ Fin 3 ↦
    match x, y with
    | Sum.inl i, Sum.inl j => affineACoxeterMatrix 2 (by decide) i j
    | Sum.inr i, Sum.inr j => affineACoxeterMatrix 2 (by decide) i j
    | Sum.inl _, Sum.inr _ => 2
    | Sum.inr _, Sum.inl _ => 2
  isSymm := by
    ext (i | i) (j | j)
    · exact congrFun (congrFun (affineACoxeterMatrix 2 (by decide)).isSymm i) j
    · rfl
    · rfl
    · exact congrFun (congrFun (affineACoxeterMatrix 2 (by decide)).isSymm i) j
  diagonal := by rintro (i | i) <;> exact (affineACoxeterMatrix 2 (by decide)).diagonal i
  off_diagonal := by
    rintro (i | i) (j | j) hij
    · exact (affineACoxeterMatrix 2 (by decide)).off_diagonal i j (fun h ↦ hij (congrArg _ h))
    · simp
    · simp
    · exact (affineACoxeterMatrix 2 (by decide)).off_diagonal i j (fun h ↦ hij (congrArg _ h))

@[simp] theorem affineA2ProdMatrix_inl_inl (i j : Fin 3) :
    affineA2ProdMatrix (Sum.inl i) (Sum.inl j) = affineACoxeterMatrix 2 (by decide) i j := by rfl

@[simp] theorem affineA2ProdMatrix_inr_inr (i j : Fin 3) :
    affineA2ProdMatrix (Sum.inr i) (Sum.inr j) = affineACoxeterMatrix 2 (by decide) i j := by rfl

@[simp] theorem affineA2ProdMatrix_inl_inr (i j : Fin 3) :
    affineA2ProdMatrix (Sum.inl i) (Sum.inr j) = 2 := by rfl

@[simp] theorem affineA2ProdMatrix_inr_inl (i j : Fin 3) :
    affineA2ProdMatrix (Sum.inr i) (Sum.inl j) = 2 := by rfl

theorem affineA2ProdMatrix_ne_zero (x y : Fin 3 ⊕ Fin 3) : affineA2ProdMatrix x y ≠ 0 := by
  cases x <;> cases y <;>
    first | exact affineACoxeterMatrix_ne_zero 2 (by decide) _ _ | simp

/-- First invariant basis vector `v₁ = α₁ + α₂ + α₃` in `Fin 3 ⊕ Fin 3 →₀ ℂ`. -/
noncomputable def affineA2ProdV₁ : (Fin 3 ⊕ Fin 3) →₀ ℂ :=
  ∑ i : Fin 3, Finsupp.single (Sum.inl i) (1 : ℂ)

/-- Second invariant basis vector `v₂ = α₄ + α₅ + α₆` in `Fin 3 ⊕ Fin 3 →₀ ℂ`. -/
noncomputable def affineA2ProdV₂ : (Fin 3 ⊕ Fin 3) →₀ ℂ :=
  ∑ j : Fin 3, Finsupp.single (Sum.inr j) (1 : ℂ)

@[simp] theorem affineA2ProdV₁_apply_inl (i : Fin 3) : affineA2ProdV₁ (Sum.inl i) = 1 := by
  fin_cases i <;> simp [affineA2ProdV₁, Fin.sum_univ_three]

@[simp] theorem affineA2ProdV₁_apply_inr (j : Fin 3) : affineA2ProdV₁ (Sum.inr j) = 0 := by
  simp [affineA2ProdV₁, Fin.sum_univ_three]

@[simp] theorem affineA2ProdV₂_apply_inl (i : Fin 3) : affineA2ProdV₂ (Sum.inl i) = 0 := by
  simp [affineA2ProdV₂, Fin.sum_univ_three]

@[simp] theorem affineA2ProdV₂_apply_inr (j : Fin 3) : affineA2ProdV₂ (Sum.inr j) = 1 := by
  fin_cases j <;> simp [affineA2ProdV₂, Fin.sum_univ_three]

private lemma affineA2_matrix_of_ne {i j : Fin 3} (hij : i ≠ j) :
    affineACoxeterMatrix 2 (by decide) i j = 3 := by
  fin_cases i <;> fin_cases j <;> simp_all [affineACoxeterMatrix_apply]

private lemma ggrMatrix_oneCoeff_affineA2Prod (x y : Fin 3 ⊕ Fin 3) :
    ggrMatrix (oneCoeff affineA2ProdMatrix affineA2ProdMatrix_ne_zero) x y =
      match x, y with
      | Sum.inl i, Sum.inl j => if i = j then 1 else -(1 / 2 : ℂ)
      | Sum.inr i, Sum.inr j => if i = j then 1 else -(1 / 2 : ℂ)
      | Sum.inl _, Sum.inr _ => 0
      | Sum.inr _, Sum.inl _ => 0 := by
  rcases x with i | i <;> rcases y with j | j <;> dsimp only
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : (Sum.inl i : Fin 3 ⊕ Fin 3) ≠ Sum.inl j := fun h ↦ hij (Sum.inl.inj h)
      rw [ggrMatrix_apply_of_ne _ hne, oneCoeff_a, oneCoeff_a,
        oneCoeff_k_of_ne affineA2ProdMatrix_ne_zero hne, affineA2ProdMatrix_inl_inl,
        affineA2_matrix_of_ne hij, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      norm_num [Real.cos_pi_div_three]
  · have hne : (Sum.inl i : Fin 3 ⊕ Fin 3) ≠ Sum.inr j := Sum.inl_ne_inr
    rw [ggrMatrix_apply_of_ne _ hne, oneCoeff_a, oneCoeff_a,
      oneCoeff_k_of_ne affineA2ProdMatrix_ne_zero hne, affineA2ProdMatrix_inl_inr]
    norm_num [Real.cos_pi_div_two]
  · have hne : (Sum.inr i : Fin 3 ⊕ Fin 3) ≠ Sum.inl j := Sum.inr_ne_inl
    rw [ggrMatrix_apply_of_ne _ hne, oneCoeff_a, oneCoeff_a,
      oneCoeff_k_of_ne affineA2ProdMatrix_ne_zero hne, affineA2ProdMatrix_inr_inl]
    norm_num [Real.cos_pi_div_two]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : (Sum.inr i : Fin 3 ⊕ Fin 3) ≠ Sum.inr j := fun h ↦ hij (Sum.inr.inj h)
      rw [ggrMatrix_apply_of_ne _ hne, oneCoeff_a, oneCoeff_a,
        oneCoeff_k_of_ne affineA2ProdMatrix_ne_zero hne, affineA2ProdMatrix_inr_inr,
        affineA2_matrix_of_ne hij, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      norm_num [Real.cos_pi_div_three]

/-- In type `Ã₂ × Ã₂`, the `W`-invariant subspace of the geometric representation is
`span ℂ {affineA2ProdV₁, affineA2ProdV₂}`. -/
theorem invariants_ggrRep_affineA2ProdMatrix {W : Type*} [Group W]
    (cs : CoxeterSystem affineA2ProdMatrix W) :
    (ggrRep cs (oneCoeff affineA2ProdMatrix affineA2ProdMatrix_ne_zero)).invariants =
      Submodule.span ℂ {affineA2ProdV₁, affineA2ProdV₂} := by
  let c := oneCoeff affineA2ProdMatrix affineA2ProdMatrix_ne_zero
  ext v; rw [mem_invariants_ggrRep_iff_mulVec cs c v, Submodule.mem_span_pair]
  have mulVec_inl : ∀ i : Fin 3,
      Matrix.mulVec (ggrMatrix c) (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 3 ⊕ Fin 3) v)
        (Sum.inl i) =
      ∑ j : Fin 3, (if i = j then (1 : ℂ) else -(1 / 2 : ℂ)) * v (Sum.inl j) := fun i ↦ by
    change ∑ y : Fin 3 ⊕ Fin 3, ggrMatrix c (Sum.inl i) y * v y = _
    rw [Fintype.sum_sum_type]
    simp only [c, ggrMatrix_oneCoeff_affineA2Prod, zero_mul, Finset.sum_const_zero, add_zero]
  have mulVec_inr : ∀ i : Fin 3,
      Matrix.mulVec (ggrMatrix c) (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin 3 ⊕ Fin 3) v)
        (Sum.inr i) =
      ∑ j : Fin 3, (if i = j then (1 : ℂ) else -(1 / 2 : ℂ)) * v (Sum.inr j) := fun i ↦ by
    change ∑ y : Fin 3 ⊕ Fin 3, ggrMatrix c (Sum.inr i) y * v y = _
    rw [Fintype.sum_sum_type]
    simp only [c, ggrMatrix_oneCoeff_affineA2Prod, zero_mul, Finset.sum_const_zero, zero_add]
  refine ⟨fun h ↦ ⟨v (Sum.inl 0), v (Sum.inr 0), ?_⟩, ?_⟩
  · have hl0 := congrFun h (Sum.inl 0); have hl1 := congrFun h (Sum.inl 1)
    have hl2 := congrFun h (Sum.inl 2); have hr0 := congrFun h (Sum.inr 0)
    have hr1 := congrFun h (Sum.inr 1); have hr2 := congrFun h (Sum.inr 2)
    rw [mulVec_inl, Fin.sum_univ_three, Pi.zero_apply] at hl0 hl1 hl2
    rw [mulVec_inr, Fin.sum_univ_three, Pi.zero_apply] at hr0 hr1 hr2
    norm_num at hl0 hl1 hl2 hr0 hr1 hr2
    have hvl1 : v (Sum.inl 1) = v (Sum.inl 0) := by linear_combination (2 / 3 : ℂ) * (hl1 - hl0)
    have hvl2 : v (Sum.inl 2) = v (Sum.inl 0) := by linear_combination (2 / 3 : ℂ) * (hl2 - hl0)
    have hvr1 : v (Sum.inr 1) = v (Sum.inr 0) := by linear_combination (2 / 3 : ℂ) * (hr1 - hr0)
    have hvr2 : v (Sum.inr 2) = v (Sum.inr 0) := by linear_combination (2 / 3 : ℂ) * (hr2 - hr0)
    ext (i | j)
    · fin_cases i <;> simp [hvl1, hvl2]
    · fin_cases j <;> simp [hvr1, hvr2]
  · rintro ⟨a, b, rfl⟩; ext (i | i)
    · rw [mulVec_inl, Fin.sum_univ_three, Pi.zero_apply]; fin_cases i <;> simp <;> ring
    · rw [mulVec_inr, Fin.sum_univ_three, Pi.zero_apply]; fin_cases i <;> simp <;> ring

/-- First diagonal subspace `K₁ = ℂ (v₁ + v₂)` in type `Ã₂ × Ã₂`. -/
noncomputable def affineA2ProdK₁ : Submodule ℂ ((Fin 3 ⊕ Fin 3) →₀ ℂ) :=
  Submodule.span ℂ {affineA2ProdV₁ + affineA2ProdV₂}

/-- Second diagonal subspace `K₂ = ℂ (v₁ + 2 v₂)` in type `Ã₂ × Ã₂`. -/
noncomputable def affineA2ProdK₂ : Submodule ℂ ((Fin 3 ⊕ Fin 3) →₀ ℂ) :=
  Submodule.span ℂ {affineA2ProdV₁ + (2 : ℂ) • affineA2ProdV₂}

theorem affineA2ProdK₁_ne_affineA2ProdK₂ : affineA2ProdK₁ ≠ affineA2ProdK₂ := by
  intro heq
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
    (heq ▸ Submodule.subset_span (Set.mem_singleton _) :
      affineA2ProdV₁ + affineA2ProdV₂ ∈ affineA2ProdK₂)
  have hl := congrArg (fun f : (Fin 3 ⊕ Fin 3) →₀ ℂ ↦ f (Sum.inl 0)) ha
  have hr := congrArg (fun f : (Fin 3 ⊕ Fin 3) →₀ ℂ ↦ f (Sum.inr 0)) ha
  simp only [Finsupp.smul_apply, Finsupp.add_apply, affineA2ProdV₁_apply_inl,
    affineA2ProdV₂_apply_inl, affineA2ProdV₁_apply_inr, affineA2ProdV₂_apply_inr,
    smul_eq_mul] at hl hr
  norm_num at hl hr; rw [hl] at hr; norm_num at hr

theorem affineA2ProdK₁_le_invariants {W : Type*} [Group W]
    (cs : CoxeterSystem affineA2ProdMatrix W) :
    affineA2ProdK₁ ≤
      (ggrRep cs (oneCoeff affineA2ProdMatrix affineA2ProdMatrix_ne_zero)).invariants := by
  rw [invariants_ggrRep_affineA2ProdMatrix cs, affineA2ProdK₁,
    Submodule.span_singleton_le_iff_mem]
  exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))

theorem affineA2ProdK₂_le_invariants {W : Type*} [Group W]
    (cs : CoxeterSystem affineA2ProdMatrix W) :
    affineA2ProdK₂ ≤
      (ggrRep cs (oneCoeff affineA2ProdMatrix affineA2ProdMatrix_ne_zero)).invariants := by
  rw [invariants_ggrRep_affineA2ProdMatrix cs, affineA2ProdK₂,
    Submodule.span_singleton_le_iff_mem]
  exact Submodule.add_mem _ (Submodule.subset_span (by simp))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private noncomputable def scaleInrGgrEquiv {W : Type*} [Group W]
    (cs : CoxeterSystem affineA2ProdMatrix W) :
    (ggrRep cs (oneCoeff affineA2ProdMatrix affineA2ProdMatrix_ne_zero)).Equiv
      (ggrRep cs (oneCoeff affineA2ProdMatrix affineA2ProdMatrix_ne_zero)) := by
  let c := oneCoeff affineA2ProdMatrix affineA2ProdMatrix_ne_zero
  let sc : Fin 3 ⊕ Fin 3 → ℂ := fun x ↦ match x with | Sum.inl _ => 1 | Sum.inr _ => 2
  let invSc : Fin 3 ⊕ Fin 3 → ℂ := fun x ↦ match x with | Sum.inl _ => 1 | Sum.inr _ => 2⁻¹
  let toF : ((Fin 3 ⊕ Fin 3) →₀ ℂ) →ₗ[ℂ] ((Fin 3 ⊕ Fin 3) →₀ ℂ) :=
    Finsupp.linearCombination ℂ fun x ↦ sc x • Finsupp.single x 1
  let invF : ((Fin 3 ⊕ Fin 3) →₀ ℂ) →ₗ[ℂ] ((Fin 3 ⊕ Fin 3) →₀ ℂ) :=
    Finsupp.linearCombination ℂ fun x ↦ invSc x • Finsupp.single x 1
  let eL : ((Fin 3 ⊕ Fin 3) →₀ ℂ) ≃ₗ[ℂ] ((Fin 3 ⊕ Fin 3) →₀ ℂ) :=
    LinearEquiv.ofLinearMap toF invF
      (Finsupp.basisSingleOne.ext fun x ↦ by rcases x with i | j <;> simp [toF, invF, sc, invSc])
      (Finsupp.basisSingleOne.ext fun x ↦ by rcases x with i | j <;> simp [toF, invF, sc, invSc])
  refine Representation.Equiv.mk eL fun w ↦
    cs.simple_induction
      (p := fun y ↦ eL.toLinearMap ∘ₗ ggrRep cs c y = ggrRep cs c y ∘ₗ eL.toLinearMap) w
      (fun r ↦ Finsupp.basisSingleOne.ext fun t ↦ ?_) (by simp [Module.End.one_eq_id])
      (fun w₁ w₂ h₁ h₂ ↦ by
        simp only [map_mul, Module.End.mul_eq_comp]
        rw [← LinearMap.comp_assoc, h₁, LinearMap.comp_assoc, h₂, ← LinearMap.comp_assoc])
  have heL_apply : ∀ v, eL v = toF v := fun _ ↦ rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.coe_basisSingleOne, heL_apply,
    toF]
  by_cases hrt : r = t
  · subst hrt; rw [ggrRep_simple_single_self, map_neg, Finsupp.linearCombination_single, one_smul,
      map_smul, ggrRep_simple_single_self, smul_neg]
  · rw [ggrRep_simple_single_of_ne cs c hrt, map_add, map_smul,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul,
      map_smul, ggrRep_simple_single_of_ne cs c hrt, smul_add, smul_smul, smul_smul]
    congr 2; rcases r with i | i <;> rcases t with j | j
    · simp [sc]
    · rw [show c.k (Sum.inl i) (Sum.inr j) = 1 from
        oneCoeff_k_of_ne affineA2ProdMatrix_ne_zero hrt]; simp [Real.cos_pi_div_two]
    · rw [show c.k (Sum.inr i) (Sum.inl j) = 1 from
        oneCoeff_k_of_ne affineA2ProdMatrix_ne_zero hrt]; simp [Real.cos_pi_div_two]
    · simp [sc]; ring

/-- Although `affineA2ProdK₁ ≠ affineA2ProdK₂`, scaling the second `Ã₂` summand by `2` induces a
`W`-representation equivalence between the quotients by `affineA2ProdK₁` and `affineA2ProdK₂`. -/
theorem nonempty_equiv_quotient_affineA2ProdK₁_affineA2ProdK₂ {W : Type*} [Group W]
    (cs : CoxeterSystem affineA2ProdMatrix W) :
    Nonempty
      ((subrepOfLeInvariants affineA2ProdK₁ (affineA2ProdK₁_le_invariants cs)).quotient.Equiv
        (subrepOfLeInvariants affineA2ProdK₂ (affineA2ProdK₂_le_invariants cs)).quotient) := by
  let e := scaleInrGgrEquiv cs
  have he_v₁ : e affineA2ProdV₁ = affineA2ProdV₁ := by
    simp only [affineA2ProdV₁, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (Finsupp.linearCombination ℂ _) (Finsupp.single (Sum.inl i) 1) = _; simp
  have he_v₂ : e affineA2ProdV₂ = (2 : ℂ) • affineA2ProdV₂ := by
    simp only [affineA2ProdV₂, map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (Finsupp.linearCombination ℂ _) (Finsupp.single (Sum.inr j) 1) = _; simp
  have hsub : subrepOrderIsoOfEquiv e
      (subrepOfLeInvariants affineA2ProdK₁ (affineA2ProdK₁_le_invariants cs)) =
      subrepOfLeInvariants affineA2ProdK₂ (affineA2ProdK₂_le_invariants cs) := by
    apply Subrepresentation.toSubmodule_injective
    rw [subrepOrderIsoOfEquiv_toSubmodule, subrepOfLeInvariants_toSubmodule,
      subrepOfLeInvariants_toSubmodule, affineA2ProdK₁, affineA2ProdK₂, Submodule.map_span,
      Set.image_singleton]
    change Submodule.span ℂ {e (affineA2ProdV₁ + affineA2ProdV₂)} = _; rw [map_add, he_v₁, he_v₂]
  exact ⟨hsub ▸ quotientEquivOfEquiv e
    (subrepOfLeInvariants affineA2ProdK₁ (affineA2ProdK₁_le_invariants cs))⟩

theorem span_affineA2ProdV₁_le_invariants {W : Type*} [Group W]
    (cs : CoxeterSystem affineA2ProdMatrix W) :
    Submodule.span ℂ {affineA2ProdV₁} ≤
      (ggrRep cs (oneCoeff affineA2ProdMatrix affineA2ProdMatrix_ne_zero)).invariants := by
  rw [invariants_ggrRep_affineA2ProdMatrix cs, Submodule.span_singleton_le_iff_mem]
  exact Submodule.subset_span (by simp)

theorem span_affineA2ProdV₂_le_invariants {W : Type*} [Group W]
    (cs : CoxeterSystem affineA2ProdMatrix W) :
    Submodule.span ℂ {affineA2ProdV₂} ≤
      (ggrRep cs (oneCoeff affineA2ProdMatrix affineA2ProdMatrix_ne_zero)).invariants := by
  rw [invariants_ggrRep_affineA2ProdMatrix cs, Submodule.span_singleton_le_iff_mem]
  exact Submodule.subset_span (by simp)

/-- The quotients of the geometric representation of `Ã₂ × Ã₂` by `ℂ v₁` and by `ℂ v₂` are not
isomorphic as `W`-representations. -/
theorem isEmpty_equiv_quotient_span_affineA2ProdV₁_V₂ {W : Type*} [Group W]
    (cs : CoxeterSystem affineA2ProdMatrix W) :
    IsEmpty
      ((subrepOfLeInvariants (Submodule.span ℂ {affineA2ProdV₁})
          (span_affineA2ProdV₁_le_invariants cs)).quotient.Equiv
        (subrepOfLeInvariants (Submodule.span ℂ {affineA2ProdV₂})
          (span_affineA2ProdV₂_le_invariants cs)).quotient) := by
  refine ⟨fun φ ↦ ?_⟩
  let c := oneCoeff affineA2ProdMatrix affineA2ProdMatrix_ne_zero
  let S₁ := subrepOfLeInvariants (Submodule.span ℂ {affineA2ProdV₁})
    (span_affineA2ProdV₁_le_invariants cs)
  let S₂ := subrepOfLeInvariants (Submodule.span ℂ {affineA2ProdV₂})
    (span_affineA2ProdV₂_le_invariants cs)
  have hR₁ := isRRep_quotient_of_le_invariants cs c _ (span_affineA2ProdV₁_le_invariants cs)
  have hR₂ := isRRep_quotient_of_le_invariants cs c _ (span_affineA2ProdV₂_le_invariants cs)
  obtain ⟨μ, hμ⟩ := exists_component_smul_of_surj_reflectionRep cs c hR₂.isReflectionRep
    S₂.quotientMk S₂.quotientMk_surjective (φ.toIntertwiningMap.comp S₁.quotientMk)
  have hcomp_inl : ∀ i : Fin 3,
      c.assocGraph.connectedComponentMk (Sum.inl i) =
        c.assocGraph.connectedComponentMk (Sum.inl 0) := fun i ↦ by
    by_cases hi0 : i = 0
    · subst hi0; rfl
    · have hne : (Sum.inl i : Fin 3 ⊕ Fin 3) ≠ Sum.inl 0 := fun h ↦ hi0 (Sum.inl.inj h)
      have hadj : c.assocGraph.Adj (Sum.inl i) (Sum.inl 0) := by
        rw [c.assocGraph_adj_iff]; refine ⟨hne, ?_⟩
        rw [show c.k (Sum.inl i) (Sum.inl 0) = 1 from
          oneCoeff_k_of_ne affineA2ProdMatrix_ne_zero hne,
          affineA2ProdMatrix_inl_inl, affineA2_matrix_of_ne hi0]; decide
      exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
  let a := μ (c.assocGraph.connectedComponentMk (Sum.inl 0))
  have ha0 : a ≠ 0 := by
    intro ha_z
    have h0 := hμ (Sum.inl 0)
    change φ (S₁.quotientMk (Finsupp.single (Sum.inl 0) 1)) =
      a • S₂.quotientMk (Finsupp.single (Sum.inl 0) 1) at h0
    rw [ha_z, zero_smul] at h0
    have hne₁ := image_reflectionVector_ne_zero cs
      (isReflectionAt_ggrRep_simple cs c (Sum.inl 0))
      (isReflectionRep_iff.mp hR₁.isReflectionRep (Sum.inl 0))
      S₁.quotientMk S₁.quotientMk_surjective
    exact hne₁ (φ.injective (h0.trans (map_zero φ).symm))
  have hv₁ : affineA2ProdV₁ = ∑ i : Fin 3, Finsupp.single (Sum.inl i) (1 : ℂ) := rfl
  have hsum : (φ.toIntertwiningMap.comp S₁.quotientMk) affineA2ProdV₁ =
      a • S₂.quotientMk affineA2ProdV₁ :=
    (congrArg (φ.toIntertwiningMap.comp S₁.quotientMk) hv₁).trans <| by
      rw [map_sum, congrArg (fun v ↦ a • S₂.quotientMk v) hv₁, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hμ (Sum.inl i), hcomp_inl i]
  have hker₁ : S₁.quotientMk affineA2ProdV₁ = 0 := by
    rw [Subrepresentation.coe_quotientMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hzero₂ : S₂.quotientMk affineA2ProdV₁ = 0 := by
    have h1 : a • S₂.quotientMk affineA2ProdV₁ = 0 := by
      rw [← hsum]; change φ (S₁.quotientMk affineA2ProdV₁) = 0; rw [hker₁, map_zero]
    exact (smul_eq_zero.mp h1).resolve_left ha0
  rw [Subrepresentation.coe_quotientMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    at hzero₂
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hzero₂
  have heval := congrArg (fun f : (Fin 3 ⊕ Fin 3) →₀ ℂ ↦ f (Sum.inl 0)) hb
  simp at heval

end Example412

end Papers.arxiv_2306_12846
