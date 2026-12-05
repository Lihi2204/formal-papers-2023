module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Riad Youmbai and Gang Chen,
"On the number of primitive and quasi-primitive irreducible characters in finite groups",
arXiv:2305.18574 (v1), https://arxiv.org/abs/2305.18574v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2305_18574.DerivedRestriction
public import Papers.arxiv_2305_18574.SymmetricWitnesses

import TauCeti.RepresentationTheory.CharacterTable.Determined

/-!
# Metabelian $M$-Groups, Divisibility of Character Counts, and Final Remarks

Building on `Papers.arxiv_2305_18574.DerivedRestriction` and
`Papers.arxiv_2305_18574.SymmetricWitnesses`, this module formalizes the remaining results of
Section 2 (Corollary 2.7 and Theorem 2.8) and Section 3 (Final Remarks) of `arXiv:2305.18574v1`:

1. **Corollary 2.7 (Metabelian groups are $M$-groups)**: every finite metabelian group is an
   $M$-group, both in character form over $\mathbb{C}$
   (`Papers.arxiv_2305_18574.isMonomialCharacter_of_isMetabelian`) and in module form
   `FDRep.IsMGroup` over $\mathbb{C}$
   (`Papers.arxiv_2305_18574.isMGroup_complex_of_isMetabelian`) and over any algebraically closed
   field $k$ of characteristic zero (`Papers.arxiv_2305_18574.isMGroup_of_isMetabelian`).
2. **Theorem 2.8 (Divisibility by $|G : G'|$)**: the abelianization index $|G : G'|$ divides both
   $|\mathrm{Irr}_{\mathrm{pri}}(G)|$ and $|\mathrm{Irr}_{\mathrm{qua}}(G)|$, and hence divides
   $\gcd(|\mathrm{Irr}_{\mathrm{pri}}(G)|, |\mathrm{Irr}_{\mathrm{qua}}(G)|) > 0$.
3. **Section 3 (Final Remarks and joint intended-domain witnesses)**: defining
   $\mathrm{Irr}_{G'}(G) = \{\chi \in \mathrm{Irr}_{\mathbb{C}}(G) \mid \mathbf{V}(\chi) G' =
   G\}$ (`Papers.arxiv_2305_18574.derivedVanishingOffCharacters`), establishes the inclusion chain
   $\mathrm{Irr}_{\mathrm{pri}}(G) \subseteq \mathrm{Irr}_{\mathrm{qua}}(G) \subseteq
   \mathrm{Irr}_{G'}(G)$, strictness $\mathrm{Irr}_{\mathrm{qua}}(S_4) \subsetneq
   \mathrm{Irr}_{S_4'}(S_4)$ via the standard degree-$3$ character of $S_4$, and non-degenerate
   intended-domain witnesses on $S_5$ and $D_3$.

## Main declarations

* `Papers.arxiv_2305_18574.isMonomialCharacter_of_isMetabelian`,
  `Papers.arxiv_2305_18574.isMGroup_of_isMetabelian`,
  `Papers.arxiv_2305_18574.isMGroup_complex_of_isMetabelian`.
* `Papers.arxiv_2305_18574.card_dvd_card_of_forall_stabilizer_eq_bot`,
  `Papers.arxiv_2305_18574.card_primitiveCharacters_pos`,
  `Papers.arxiv_2305_18574.card_quasiPrimitiveCharacters_pos`,
  `Papers.arxiv_2305_18574.index_commutator_dvd_card_primitiveCharacters`,
  `Papers.arxiv_2305_18574.index_commutator_dvd_card_quasiPrimitiveCharacters`,
  `Papers.arxiv_2305_18574.
    index_commutator_dvd_gcd_card_primitiveCharacters_quasiPrimitiveCharacters`,
  `Papers.arxiv_2305_18574.gcd_card_primitiveCharacters_quasiPrimitiveCharacters_pos`.
* `Papers.arxiv_2305_18574.derivedVanishingOffCharacters`,
  `Papers.arxiv_2305_18574.derivedVanishingOffCharacters_def`,
  `Papers.arxiv_2305_18574.mem_derivedVanishingOffCharacters_iff`,
  `Papers.arxiv_2305_18574.mem_derivedVanishingOffCharacters_iff_mul_coe`,
  `Papers.arxiv_2305_18574.mem_derivedVanishingOffCharacters_iff_res_commutator`,
  `Papers.arxiv_2305_18574.quasiPrimitiveCharacters_subset_derivedVanishingOffCharacters`,
  `Papers.arxiv_2305_18574.primitive_subset_quasiPrimitive_subset_derivedVanishingOffCharacters`,
  `Papers.arxiv_2305_18574.symFourStandardChar_mem_derivedVanishingOffCharacters`,
  `Papers.arxiv_2305_18574.
    quasiPrimitiveCharacters_ssubset_derivedVanishingOffCharacters_perm_fin_four`,
  `Papers.arxiv_2305_18574.symFive_joint_witness`,
  `Papers.arxiv_2305_18574.dihedralThree_metabelian_mGroup_witness`.

## Source correspondence

* `On_number_of_primitive_and_quasi-primitive_characters.tex`:
  - Section 2, Corollary 2.7 (lines 171–176):
    `Papers.arxiv_2305_18574.isMonomialCharacter_of_isMetabelian`,
    `Papers.arxiv_2305_18574.isMGroup_of_isMetabelian`,
    `Papers.arxiv_2305_18574.isMGroup_complex_of_isMetabelian`.
  - Section 2, Theorem 2.8 (lines 185–190):
    `Papers.arxiv_2305_18574.card_dvd_card_of_forall_stabilizer_eq_bot`,
    `Papers.arxiv_2305_18574.card_primitiveCharacters_pos`,
    `Papers.arxiv_2305_18574.card_quasiPrimitiveCharacters_pos`,
    `Papers.arxiv_2305_18574.index_commutator_dvd_card_primitiveCharacters`,
    `Papers.arxiv_2305_18574.index_commutator_dvd_card_quasiPrimitiveCharacters`,
    `Papers.arxiv_2305_18574.
      index_commutator_dvd_gcd_card_primitiveCharacters_quasiPrimitiveCharacters`,
    `Papers.arxiv_2305_18574.gcd_card_primitiveCharacters_quasiPrimitiveCharacters_pos`.
  - Section 3, Final Remarks (lines 194–200):
    `Papers.arxiv_2305_18574.derivedVanishingOffCharacters`,
    `Papers.arxiv_2305_18574.mem_derivedVanishingOffCharacters_iff_mul_coe`,
    `Papers.arxiv_2305_18574.mem_derivedVanishingOffCharacters_iff_res_commutator`,
    `Papers.arxiv_2305_18574.quasiPrimitiveCharacters_subset_derivedVanishingOffCharacters`,
    `Papers.arxiv_2305_18574.
      primitive_subset_quasiPrimitive_subset_derivedVanishingOffCharacters`,
    `Papers.arxiv_2305_18574.symFourStandardChar_mem_derivedVanishingOffCharacters`,
    `Papers.arxiv_2305_18574.
      quasiPrimitiveCharacters_ssubset_derivedVanishingOffCharacters_perm_fin_four`,
    `Papers.arxiv_2305_18574.symFive_joint_witness`,
    `Papers.arxiv_2305_18574.dihedralThree_metabelian_mGroup_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_18574

open CategoryTheory TauCeti PaperLib.RepresentationTheory
open scoped commutatorElement Pointwise

universe u v

/-! ### 1. Metabelian Groups Are $M$-Groups -/

section MetabelianMGroup

private theorem apply_one_eq_one_of_isMulCommutative {k : Type u} {A : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group A] [Finite A] [IsMulCommutative A]
    {φ : A → k} (hφ : φ ∈ irreducibleCharacters k A) : φ 1 = 1 := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Invertible (Nat.card A : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨i, rfl⟩ := exists_irreducibleCharacter_eq k hφ
  rw [irreducibleCharacter_one, characterDegree_eq_one_of_isMulCommutative, Nat.cast_one]

/-- Minimal-subgroup induction decomposition: over an algebraically closed field of characteristic
zero, every simple representation `W : FDRep k G` of a finite group `G` is induced from a primitive
representation of some subgroup `H ≤ G`. -/
private theorem exists_subgroup_isPrimitiveRep_indFDRep_iso {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] (W : FDRep k G) [Simple W] :
    ∃ (H : Subgroup G) (B : FDRep k H), B.IsPrimitiveRep ∧ Nonempty (W ≅ indFDRep B) := by
  let S : Set (Subgroup G) :=
    {H : Subgroup G | ∃ B : FDRep k H, Simple B ∧ Nonempty (W ≅ indFDRep B)}
  have htop_mem : (⊤ : Subgroup G) ∈ S := by
    let Btop : FDRep k (⊤ : Subgroup G) := (⊤ : Subgroup G).resFDRep W
    have hsurj : Function.Surjective (⊤ : Subgroup G).subtype :=
      fun g ↦ ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩
    have hSimpleTop : Simple Btop := by
      rw [FDRep.simple_iff_isIrreducible]
      change Representation.IsIrreducible (W.ρ.comp (⊤ : Subgroup G).subtype)
      rw [MonoidHom.isIrreducible_comp_surjective_iff _ hsurj]
      exact FDRep.isIrreducible_of_simple W
    exact ⟨Btop, hSimpleTop, ⟨FDRep.indFDRepTopResIso W⟩⟩
  obtain ⟨H, ⟨B, hSimpleB, ⟨eW⟩⟩, hH_min⟩ := S.toFinite.exists_minimal ⟨⊤, htop_mem⟩
  refine ⟨H, B, ?_, ⟨eW⟩⟩
  by_contra hnotPrim
  have hB_char_irr : B.character ∈ irreducibleCharacters k H :=
    FDRep.character_mem_irreducibleCharacters B
  have hnotChar : ¬ IsPrimitiveCharacter k B.character :=
    fun hc ↦ hnotPrim ((PaperLib.FDRep.isPrimitiveCharacter_character_iff B).mp hc)
  rw [isPrimitiveCharacter_iff_not_exists_indClassFun_irreducibleCharacters,
    not_and, not_not] at hnotChar
  obtain ⟨K₀, hK₀_ne_top, θ, hθ, hInd_θ⟩ := hnotChar hB_char_irr
  obtain ⟨_, σ, hσ, hθ_eq⟩ := mem_irreducibleCharacters_iff.mp hθ
  let C₀ : FDRep k K₀ := FDRep.of σ
  have hSimpleC₀ : Simple C₀ := (FDRep.simple_iff_isIrreducible C₀).mpr hσ
  have hC₀_ind : (indFDRep C₀).character = B.character := by
    rw [← Subgroup.indClassFun_ofFDRep_character K₀ C₀, FDRep.character_of, hθ_eq, hInd_θ]
  obtain ⟨eBC⟩ := FDRep.nonempty_iso_of_character_eq B (indFDRep C₀) hC₀_ind.symm
  let K : Subgroup G := K₀.map H.subtype
  have hKH : K ≤ H := H.map_subtype_le K₀
  have hKsub : K.subgroupOf H = K₀ :=
    Subgroup.comap_map_eq_self_of_injective H.subtype_injective K₀
  let eSub : K₀ ≃* K :=
    (MulEquiv.subgroupCongr hKsub.symm).trans (Subgroup.subgroupOfEquivOfLe hKH)
  let C : FDRep k K := (Action.res (FGModuleCat k) eSub.symm.toMonoidHom).obj C₀
  have hSimpleC : Simple C := by
    rw [FDRep.simple_iff_isIrreducible]
    change Representation.IsIrreducible (C₀.ρ.comp eSub.symm.toMonoidHom)
    rw [MonoidHom.isIrreducible_comp_surjective_iff _ eSub.symm.surjective]
    exact FDRep.isIrreducible_of_simple C₀
  have hResC : (Action.res (FGModuleCat k) (Subgroup.subgroupOfEquivOfLe hKH).toMonoidHom).obj C =
      (Action.res (FGModuleCat k) (MulEquiv.subgroupCongr hKsub).toMonoidHom).obj C₀ := by
    change ((Action.res (FGModuleCat k) eSub.symm.toMonoidHom ⋙
      Action.res (FGModuleCat k) (Subgroup.subgroupOfEquivOfLe hKH).toMonoidHom).obj C₀) = _
    rw [← MonoidHom.actionRes_comp]
    congr 1
  have hindCongr : ∀ (L₁ L₂ : Subgroup H) (hL : L₁ = L₂) (A : FDRep k L₂),
      Nonempty (indFDRep A ≅
        indFDRep ((Action.res (FGModuleCat k) (MulEquiv.subgroupCongr hL).toMonoidHom).obj A)) := by
    rintro L₁ _ rfl A
    have hid : (Action.res (FGModuleCat k) (MulEquiv.subgroupCongr rfl).toMonoidHom).obj A = A :=
      rfl
    exact ⟨(eqToIso (congrArg indFDRep hid)).symm⟩
  obtain ⟨eCongr⟩ := hindCongr (K.subgroupOf H) K₀ hKsub C₀
  obtain ⟨eRes⟩ := nonempty_iso_indFDRep (eqToIso hResC).symm
  obtain ⟨eOuter⟩ := nonempty_iso_indFDRep (S := H) (eBC ≪≫ eCongr ≪≫ eRes)
  have hK_in_S : K ∈ S := ⟨C, hSimpleC, ⟨eW ≪≫ eOuter ≪≫ FDRep.indFDRepSubgroupOfIso hKH C⟩⟩
  have hHK : H ≤ K := hH_min hK_in_S hKH
  have hK₀_top : K₀ = ⊤ := by
    rw [← hKsub, eq_top_iff]
    exact fun h _ ↦ Subgroup.mem_subgroupOf.mpr (hHK h.2)
  exact hK₀_ne_top hK₀_top

/-- Every complex irreducible character of a finite metabelian group is monomial. -/
theorem isMonomialCharacter_of_isMetabelian {G : Type*} [Group G] [Finite G] [Group.IsMetabelian G]
    {χ : G → ℂ} (hχ : χ ∈ irreducibleCharacters ℂ G) :
    IsMonomialCharacter ℂ χ := by
  obtain ⟨_, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
  let W : FDRep ℂ G := FDRep.of ρ
  have : Simple W := (FDRep.simple_iff_isIrreducible W).mpr hρ
  obtain ⟨H, B, hPrimB, ⟨eW⟩⟩ := exists_subgroup_isPrimitiveRep_indFDRep_iso W
  have hB_prim : B.character ∈ primitiveCharacters ℂ H :=
    mem_primitiveCharacters_iff.mpr
      ((PaperLib.FDRep.isPrimitiveCharacter_character_iff B).mpr hPrimB)
  have hB_res : (B.character ∘ (commutator H).subtype) ∈ irreducibleCharacters ℂ (commutator H) :=
    res_commutator_mem_irreducibleCharacters_of_mem_primitiveCharacters hB_prim
  have hB_one : B.character 1 = 1 := by
    simpa using apply_one_eq_one_of_isMulCommutative hB_res
  refine isMonomialCharacter_iff.mpr
    ⟨H, inferInstance, B.character, (mem_primitiveCharacters_iff.mp hB_prim).1, hB_one, ?_⟩
  exact (Subgroup.indClassFun_ofFDRep_character H B).trans (FDRep.char_iso eW).symm

private theorem comm_commutator_le_ker_of_isPrimitiveRep_of_isMetabelian {k : Type u} {H : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group H] [Finite H] [Group.IsMetabelian H]
    {B : FDRep k H} (hPrim : B.IsPrimitiveRep) :
    ⁅(⊤ : Subgroup H), commutator H⁆ ≤ B.ρ.ker := by
  have hQua : IsQuasiPrimitiveCharacter k B.character :=
    (PaperLib.FDRep.isQuasiPrimitiveCharacter_character_iff B).mpr
      (PaperLib.FDRep.IsPrimitiveRep.isQuasiPrimitiveRep hPrim)
  obtain ⟨e, φ, _, hφ, hres_eq⟩ :=
    (isQuasiPrimitiveCharacter_iff.mp hQua).2 (commutator H) inferInstance
  have hφ_one : φ 1 = 1 := apply_one_eq_one_of_isMulCommutative hφ
  obtain ⟨m, σ, _, rfl⟩ := mem_irreducibleCharacters_iff.mp hφ
  have hdim1 : Module.finrank k (Fin m → k) = 1 := Nat.cast_injective
    (by simpa [Representation.char_one] using hφ_one :
      (Module.finrank k (Fin m → k) : k) = (1 : ℕ))
  obtain ⟨lam, ⟨eqv⟩⟩ :=
    (Representation.finrank_eq_one_iff_exists_equiv_ofLinearCharacter σ).mp hdim1
  have hσ_lam (n : commutator H) : σ.character n = (lam n : k) :=
    Representation.character_eq_of_equiv_ofLinearCharacter eqv n
  have he_rank : (e : k) = (Module.finrank k B : k) := by
    have hev := congrFun hres_eq 1
    rw [Function.comp_apply, map_one, FDRep.char_one, Pi.smul_apply, nsmul_eq_mul, hφ_one,
      mul_one] at hev
    exact hev.symm
  let S : Representation k (commutator H) B :=
    { toFun n := (lam n : k) • LinearMap.id
      map_one' := by ext v; simp
      map_mul' x y := LinearMap.ext fun v ↦ by
        rw [mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
          LinearMap.id_apply, LinearMap.id_apply, map_mul, Units.val_mul, mul_smul] }
  have hS_char : ((commutator H).resFDRep B).character = (FDRep.of S).character := funext fun n ↦ by
    have hn := congrFun hres_eq n
    rw [Function.comp_apply, Pi.smul_apply, nsmul_eq_mul, hσ_lam n, he_rank] at hn
    rw [B.character_actionRes (commutator H).subtype n, hn, FDRep.character_of]
    change (Module.finrank k B : k) * (lam n : k) =
      LinearMap.trace k B ((lam n : k) • LinearMap.id)
    rw [map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm]
  obtain ⟨eIso⟩ := FDRep.nonempty_iso_of_character_eq ((commutator H).resFDRep B) (FDRep.of S)
    hS_char
  have hscalar (n : commutator H) : B.ρ (n : H) = (lam n : k) • (1 : B →ₗ[k] B) := by
    ext v
    let f := FDRep.isoToLinearEquiv eIso
    have hcomm : f (((commutator H).resFDRep B).ρ n v) = S n (f v) :=
      LinearMap.congr_fun (FDRep.hom_hom_hom_comm eIso.hom n) v
    have hsmul : S n (f v) = f ((lam n : k) • v) := (f.map_smul (lam n : k) v).symm
    exact f.injective (hcomm.trans hsmul)
  rw [Subgroup.commutator_le]
  rintro h - c hc
  rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul,
    show c⁻¹ = ((⟨c, hc⟩⁻¹ : commutator H) : H) from rfl,
    hscalar ⟨c, hc⟩, hscalar ⟨c, hc⟩⁻¹]
  ext v
  have hmul_inv : B.ρ h (B.ρ h⁻¹ v) = v := by
    have h1 := LinearMap.congr_fun (B.ρ.map_mul h h⁻¹) v
    rw [mul_inv_cancel, map_one] at h1
    exact h1.symm
  change B.ρ h ((lam ⟨c, hc⟩ : k) • B.ρ h⁻¹ ((lam (⟨c, hc⟩⁻¹) : k) • v)) = v
  rw [map_smul, map_smul, map_smul, hmul_inv, smul_smul, ← Units.val_mul, ← map_mul,
    mul_inv_cancel, map_one, Units.val_one, one_smul]

/-- Over an algebraically closed field of characteristic zero, every finite metabelian group (in
any universe) is an $M$-group. -/
theorem isMGroup_of_isMetabelian {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [CharZero k]
    [Group G] [Finite G] [Group.IsMetabelian G] : FDRep.IsMGroup k G := by
  intro W hSimpleW
  obtain ⟨H, B, hPrimB, ⟨eW⟩⟩ := exists_subgroup_isPrimitiveRep_indFDRep_iso W
  have : Simple B := hPrimB.simple
  have hker : ⁅commutator H, (⊤ : Subgroup H)⁆ ≤ B.ρ.ker := by
    rw [Subgroup.commutator_comm]
    exact comm_commutator_le_ker_of_isPrimitiveRep_of_isMetabelian hPrimB
  let N : Subgroup H := B.ρ.ker
  let π := QuotientGroup.mk' N
  have hNilQ : Group.IsNilpotent (H ⧸ N) := by
    rw [Subgroup.nilpotent_iff_lowerCentralSeries]
    refine ⟨2, ?_⟩
    have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective N
    have h1 : Subgroup.lowerCentralSeries (⊤ : Subgroup (H ⧸ N)) 1 = (commutator H).map π := by
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero, ← commutator_def]
      simpa only [Subgroup.derivedSeries_one] using (Subgroup.map_derivedSeries_eq hsurj 1).symm
    rw [Subgroup.lowerCentralSeries_succ, h1,
      ← Subgroup.map_top_of_surjective π hsurj,
      ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact hker
  let ρQ : Representation k (H ⧸ N) B := QuotientGroup.lift N B.ρ le_rfl
  let BQ : FDRep k (H ⧸ N) := FDRep.of ρQ
  have hcomp : BQ.ρ.comp π = B.ρ := by ext h v; rfl
  have hSimpleBQ : Simple BQ := by
    rw [FDRep.simple_iff_isIrreducible,
      ← MonoidHom.isIrreducible_comp_surjective_iff π (QuotientGroup.mk'_surjective N), hcomp]
    exact FDRep.isIrreducible_of_simple B
  have hMonBQ : BQ.IsMonomial :=
    @FDRep.isMGroup_of_isNilpotent k (H ⧸ N) _ _ _ _ _ hNilQ BQ hSimpleBQ
  have hResBQ : (Action.res (FGModuleCat k) π).obj BQ = B := by
    cases B with | mk V ρ =>
    cases V
    congr
  have hMonB : B.IsMonomial := hResBQ ▸ hMonBQ.actionRes_quotientMk
  exact hMonB.indFDRep.of_iso eW.symm

/-- Every finite metabelian group is an $M$-group over `ℂ`. -/
theorem isMGroup_complex_of_isMetabelian {G : Type*} [Group G] [Finite G] [Group.IsMetabelian G] :
    FDRep.IsMGroup ℂ G :=
  PaperLib.FDRep.isMGroup_iff_forall_isMonomialCharacter.mpr fun _ hχ ↦
    isMonomialCharacter_of_isMetabelian hχ

end MetabelianMGroup

/-! ### 2. Semiregular Quotient-Character Action and Divisibility by $|G : G'|$ -/

section Divisibility

private instance instFinitePrimitiveCharacters {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] :
    Finite ↥(primitiveCharacters k G) := by
  let _ : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact ((Set.toFinite (irreducibleCharacters k G)).subset
    fun _ h ↦ (mem_primitiveCharacters_iff.mp h).1).to_subtype

private instance instFiniteQuasiPrimitiveCharacters {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] :
    Finite ↥(quasiPrimitiveCharacters k G) := by
  let _ : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact ((Set.toFinite (irreducibleCharacters k G)).subset
    fun _ h ↦ (mem_quasiPrimitiveCharacters_iff.mp h).1).to_subtype

/-- If a finite group `A` acts semiregularly (`MulAction.stabilizer A x = ⊥` for all `x`) on a
finite type `X`, then `Nat.card A` divides `Nat.card X`. -/
theorem card_dvd_card_of_forall_stabilizer_eq_bot {A X : Type*} [Group A] [Finite A] [Finite X]
    [MulAction A X] (hfree : ∀ x : X, MulAction.stabilizer A x = ⊥) :
    Nat.card A ∣ Nat.card X := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype X := Fintype.ofFinite X
  let Q := Quotient (MulAction.orbitRel A X)
  let _ : Fintype Q := Quotient.fintype (MulAction.orbitRel A X)
  let f : Q × A → X := fun p ↦ p.2 • p.1.out
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨q₁, a₁⟩ ⟨q₂, a₂⟩ h ↦ ?_, fun x ↦ ?_⟩
    · dsimp only [f] at h
      have hq₁ : Quotient.mk (MulAction.orbitRel A X) (a₁ • q₁.out) = q₁ :=
        (Quotient.sound (MulAction.mem_orbit q₁.out a₁)).trans (Quotient.out_eq q₁)
      have hq₂ : Quotient.mk (MulAction.orbitRel A X) (a₂ • q₂.out) = q₂ :=
        (Quotient.sound (MulAction.mem_orbit q₂.out a₂)).trans (Quotient.out_eq q₂)
      have hq : q₁ = q₂ := hq₁.symm.trans ((congrArg _ h).trans hq₂)
      subst hq
      have hstab : a₂⁻¹ * a₁ ∈ MulAction.stabilizer A q₁.out :=
        MulAction.mem_stabilizer_iff.mpr (by rw [mul_smul, h, inv_smul_smul])
      rw [hfree q₁.out, Subgroup.mem_bot, inv_mul_eq_one] at hstab
      exact Prod.ext rfl hstab.symm
    · let q : Q := Quotient.mk (MulAction.orbitRel A X) x
      have hrel : MulAction.orbitRel A X x q.out :=
        Quotient.exact (Quotient.out_eq q).symm
      obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp hrel
      exact ⟨(q, a), ha⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← Fintype.card_congr (Equiv.ofBijective f hbij), Fintype.card_prod]
  exact dvd_mul_left (Fintype.card A) (Fintype.card Q)

/-- Every finite group `G` has strictly positive number of complex primitive characters. -/
theorem card_primitiveCharacters_pos (G : Type*) [Group G] [Finite G] :
    0 < Nat.card (primitiveCharacters ℂ G) := by
  have : Nonempty ↥(primitiveCharacters ℂ G) := ⟨⟨1, one_mem_primitiveCharacters⟩⟩
  exact Nat.card_pos

/-- Every finite group `G` has strictly positive number of complex quasi-primitive characters. -/
theorem card_quasiPrimitiveCharacters_pos (G : Type*) [Group G] [Finite G] :
    0 < Nat.card (quasiPrimitiveCharacters ℂ G) := by
  have : Nonempty ↥(quasiPrimitiveCharacters ℂ G) := ⟨⟨1, one_mem_quasiPrimitiveCharacters⟩⟩
  exact Nat.card_pos

/-- For any finite group `G`, the index `(commutator G).index` divides the number of complex
primitive irreducible characters `Nat.card (primitiveCharacters ℂ G)`. -/
theorem index_commutator_dvd_card_primitiveCharacters (G : Type*) [Group G] [Finite G] :
    (commutator G).index ∣ Nat.card (primitiveCharacters ℂ G) := by
  rw [← card_quotientIrr (k := ℂ) (le_refl (commutator G))]
  exact card_dvd_card_of_forall_stabilizer_eq_bot
    stabilizer_commutator_eq_bot_of_mem_primitiveCharacters

/-- For any finite group `G`, the index `(commutator G).index` divides the number of complex
quasi-primitive irreducible characters `Nat.card (quasiPrimitiveCharacters ℂ G)`. -/
theorem index_commutator_dvd_card_quasiPrimitiveCharacters (G : Type*) [Group G] [Finite G] :
    (commutator G).index ∣ Nat.card (quasiPrimitiveCharacters ℂ G) := by
  rw [← card_quotientIrr (k := ℂ) (le_refl (commutator G))]
  exact card_dvd_card_of_forall_stabilizer_eq_bot
    stabilizer_commutator_eq_bot_of_mem_quasiPrimitiveCharacters

/-- For any finite group `G`, `(commutator G).index` divides
`Nat.gcd (Nat.card (primitiveCharacters ℂ G)) (Nat.card (quasiPrimitiveCharacters ℂ G))`. -/
theorem index_commutator_dvd_gcd_card_primitiveCharacters_quasiPrimitiveCharacters
    (G : Type*) [Group G] [Finite G] :
    (commutator G).index ∣
      Nat.gcd (Nat.card (primitiveCharacters ℂ G)) (Nat.card (quasiPrimitiveCharacters ℂ G)) :=
  Nat.dvd_gcd (index_commutator_dvd_card_primitiveCharacters G)
    (index_commutator_dvd_card_quasiPrimitiveCharacters G)

/-- For any finite group `G`, the greatest common divisor of `Nat.card (primitiveCharacters ℂ G)`
and `Nat.card (quasiPrimitiveCharacters ℂ G)` is strictly positive. -/
theorem gcd_card_primitiveCharacters_quasiPrimitiveCharacters_pos
    (G : Type*) [Group G] [Finite G] :
    0 < Nat.gcd (Nat.card (primitiveCharacters ℂ G)) (Nat.card (quasiPrimitiveCharacters ℂ G)) :=
  Nat.gcd_pos_of_pos_left _ (card_primitiveCharacters_pos G)

end Divisibility

/-! ### 3. Derived Vanishing-Off Character Set, Strictness on $S_4$, and Joint Witnesses -/

section FinalRemarksAndWitnesses

/-- The set $\mathrm{Irr}_{G'}(G) = \{\chi \in \mathrm{Irr}_{\mathbb{C}}(G) \mid
\mathbf{V}(\chi) G' = G\}$ of complex irreducible characters of `G` whose vanishing-off subgroup
together with `commutator G` generates `G`. -/
@[expose] def derivedVanishingOffCharacters (G : Type*) [Group G] : Set (G → ℂ) :=
  {χ ∈ irreducibleCharacters ℂ G | vanishingOffSubgroup χ ⊔ commutator G = ⊤}

/-- Definitional unfolding of `Papers.arxiv_2305_18574.derivedVanishingOffCharacters`. -/
theorem derivedVanishingOffCharacters_def (G : Type*) [Group G] :
    derivedVanishingOffCharacters G =
      {χ ∈ irreducibleCharacters ℂ G | vanishingOffSubgroup χ ⊔ commutator G = ⊤} := rfl

/-- Membership characterization for `Papers.arxiv_2305_18574.derivedVanishingOffCharacters`. -/
@[simp, grind =] theorem mem_derivedVanishingOffCharacters_iff {G : Type*} [Group G] {χ : G → ℂ} :
    χ ∈ derivedVanishingOffCharacters G ↔
      χ ∈ irreducibleCharacters ℂ G ∧ vanishingOffSubgroup χ ⊔ commutator G = ⊤ := Iff.rfl

/-- Pointwise-product membership characterization for
`Papers.arxiv_2305_18574.derivedVanishingOffCharacters`. -/
theorem mem_derivedVanishingOffCharacters_iff_mul_coe {G : Type*} [Group G] {χ : G → ℂ} :
    χ ∈ derivedVanishingOffCharacters G ↔
      χ ∈ irreducibleCharacters ℂ G ∧
        (vanishingOffSubgroup χ : Set G) * (commutator G : Set G) = Set.univ := by
  rw [mem_derivedVanishingOffCharacters_iff, ← Subgroup.mul_normal, Subgroup.coe_eq_univ]

/-- For a finite group `G`, `χ ∈ derivedVanishingOffCharacters G` holds if and only if `χ` is a
complex irreducible character of `G` whose restriction to `commutator G` is irreducible. -/
theorem mem_derivedVanishingOffCharacters_iff_res_commutator {G : Type*} [Group G] [Finite G]
    {χ : G → ℂ} :
    χ ∈ derivedVanishingOffCharacters G ↔
      χ ∈ irreducibleCharacters ℂ G ∧
        (χ ∘ (commutator G).subtype) ∈ irreducibleCharacters ℂ (commutator G) := by
  rw [mem_derivedVanishingOffCharacters_iff]
  refine and_congr_right fun hχ ↦ ?_
  rw [sup_comm]
  exact sup_vanishingOffSubgroup_eq_top_iff_res_mem_irreducibleCharacters
    (le_refl (commutator G)) ⟨χ, hχ⟩

/-- Every complex quasi-primitive character of a finite group `G` belongs to
`Papers.arxiv_2305_18574.derivedVanishingOffCharacters G`. -/
theorem quasiPrimitiveCharacters_subset_derivedVanishingOffCharacters
    (G : Type*) [Group G] [Finite G] :
    quasiPrimitiveCharacters ℂ G ⊆ derivedVanishingOffCharacters G :=
  fun _ hχ ↦ mem_derivedVanishingOffCharacters_iff.mpr
    ⟨(mem_quasiPrimitiveCharacters_iff.mp hχ).1,
      vanishingOffSubgroup_sup_commutator_eq_top_of_mem_quasiPrimitiveCharacters hχ⟩

/-- Full inclusion chain $\mathrm{Irr}_{\mathrm{pri}}(G) \subseteq \mathrm{Irr}_{\mathrm{qua}}(G)
\subseteq \mathrm{Irr}_{G'}(G)$ for any finite group `G`. -/
theorem primitive_subset_quasiPrimitive_subset_derivedVanishingOffCharacters
    (G : Type*) [Group G] [Finite G] :
    primitiveCharacters ℂ G ⊆ quasiPrimitiveCharacters ℂ G ∧
      quasiPrimitiveCharacters ℂ G ⊆ derivedVanishingOffCharacters G :=
  ⟨primitiveCharacters_subset_quasiPrimitiveCharacters ℂ G,
    quasiPrimitiveCharacters_subset_derivedVanishingOffCharacters G⟩

/-- The `3`-dimensional standard character `Papers.arxiv_2305_18574.symFourStandardChar` of $S_4$
belongs to `Papers.arxiv_2305_18574.derivedVanishingOffCharacters (Equiv.Perm (Fin 4))`. -/
theorem symFourStandardChar_mem_derivedVanishingOffCharacters :
    symFourStandardChar ∈ derivedVanishingOffCharacters (Equiv.Perm (Fin 4)) :=
  mem_derivedVanishingOffCharacters_iff.mpr
    ⟨symFourStandardChar_mem_irreducibleCharacters,
      vanishingOffSubgroup_symFourStandardChar_sup_commutator⟩

/-- Strict inclusion $\mathrm{Irr}_{\mathrm{qua}}(S_4) \subsetneq \mathrm{Irr}_{S_4'}(S_4)$
refuting the converse of the derived-subgroup restriction theorem for quasi-primitive characters. -/
theorem quasiPrimitiveCharacters_ssubset_derivedVanishingOffCharacters_perm_fin_four :
    quasiPrimitiveCharacters ℂ (Equiv.Perm (Fin 4)) ⊂
      derivedVanishingOffCharacters (Equiv.Perm (Fin 4)) :=
  Set.ssubset_iff_subset_ne.mpr
    ⟨quasiPrimitiveCharacters_subset_derivedVanishingOffCharacters (Equiv.Perm (Fin 4)),
      fun heq ↦ symFourStandardChar_notMem_quasiPrimitiveCharacters
        (heq ▸ symFourStandardChar_mem_derivedVanishingOffCharacters)⟩

/-- Non-solvable nonlinear intended-domain witness on $S_5 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,5)$,
jointly instantiating the derived-restriction and character-count divisibility theorems on a group
with non-abelian derived subgroup $A_5$ of index `2` and a degree-`4` primitive character. -/
theorem symFive_joint_witness :
    symFiveStandardChar 1 = 4 ∧
      ¬ IsMulCommutative (commutator (Equiv.Perm (Fin 5))) ∧
      (commutator (Equiv.Perm (Fin 5))).index = 2 ∧
      symFiveStandardChar ∈ primitiveCharacters ℂ (Equiv.Perm (Fin 5)) ∧
      symFiveStandardChar ∈ quasiPrimitiveCharacters ℂ (Equiv.Perm (Fin 5)) ∧
      (symFiveStandardChar ∘ (commutator (Equiv.Perm (Fin 5))).subtype) ∈
        irreducibleCharacters ℂ (commutator (Equiv.Perm (Fin 5))) ∧
      2 ∣ Nat.gcd (Nat.card (primitiveCharacters ℂ (Equiv.Perm (Fin 5))))
        (Nat.card (quasiPrimitiveCharacters ℂ (Equiv.Perm (Fin 5)))) :=
  ⟨symFiveStandardChar_apply_one,
    not_isMulCommutative_commutator_perm_fin_five,
    index_commutator_perm_fin_five,
    symFiveStandardChar_mem_primitiveCharacters,
    symFiveStandardChar_mem_quasiPrimitiveCharacters,
    res_commutator_mem_irreducibleCharacters_of_mem_quasiPrimitiveCharacters
      symFiveStandardChar_mem_quasiPrimitiveCharacters,
    index_commutator_perm_fin_five ▸
      index_commutator_dvd_gcd_card_primitiveCharacters_quasiPrimitiveCharacters
        (Equiv.Perm (Fin 5))⟩

/-- Non-abelian non-nilpotent metabelian witness on `DihedralGroup 3`, jointly instantiating the
metabelian $M$-group theorem and the abelianization-index divisibility theorem. -/
theorem dihedralThree_metabelian_mGroup_witness :
    Group.IsMetabelian (DihedralGroup 3) ∧
      ¬ IsMulCommutative (DihedralGroup 3) ∧
      ¬ Group.IsNilpotent (DihedralGroup 3) ∧
      FDRep.IsMGroup ℂ (DihedralGroup 3) ∧
      2 ∣ Nat.gcd (Nat.card (primitiveCharacters ℂ (DihedralGroup 3)))
        (Nat.card (quasiPrimitiveCharacters ℂ (DihedralGroup 3))) := by
  have : Group.IsMetabelian (DihedralGroup 3) := DihedralGroup.isMetabelian_three
  exact ⟨this,
    DihedralGroup.not_isMulCommutative_three,
    not_isNilpotent_dihedralGroup_three,
    isMGroup_complex_of_isMetabelian,
    index_commutator_dihedralGroup_three ▸
      index_commutator_dvd_gcd_card_primitiveCharacters_quasiPrimitiveCharacters
        (DihedralGroup 3)⟩

end FinalRemarksAndWitnesses

end Papers.arxiv_2305_18574
