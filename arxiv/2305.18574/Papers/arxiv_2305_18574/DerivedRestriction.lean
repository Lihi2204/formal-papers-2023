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

public import Papers.arxiv_2305_18574.OrbitVanishing
import TauCeti.RepresentationTheory.CharacterTable.Determined

/-!
# Character Extendibility and Derived Restrictions of Quasi-Primitive Characters

For a finite group $G$ with derived subgroup $G' = [G, G]$, this module formalizes
Section 2 Lemma 2.4, Theorem 2.5, and Corollary 2.6
of `arXiv:2305.18574v1`:

1. **Lemma 2.4 (Cyclic-quotient character extension and multiplicity identity)**: over an
   algebraically closed field of characteristic zero (and over $\mathbb{C}$), every
   $G$-conjugation-invariant irreducible character of a normal subgroup $H \trianglelefteq G$ with
   cyclic quotient $G / H$ extends to an irreducible character of $G$, and any induction relation
   $a \cdot \chi = \xi^G$ forces $a = 1$, $\chi_K = \xi$, and $\chi(1) = |G : K|\,\xi(1)$.
2. **Theorem 2.5 (`\label{1149b}`, Derived restriction of quasi-primitive characters)**: for every
   complex quasi-primitive character $\chi$ of $G$, one has $\mathbf{V}(\chi) G' = G$ (both as a
   subgroup join and as a pointwise product), $\chi_{G'} \in \mathrm{Irr}(G')$, and
   $\mathrm{Stab}_{\mathrm{Irr}(G / G')}(\chi) = 1$.
3. **Corollary 2.6 (`\label{1148a}`, Derived restriction of primitive characters)**: every complex
   primitive character $\chi$ of $G$ satisfies $\mathbf{V}(\chi) G' = G$,
   $\chi_{G'} \in \mathrm{Irr}(G')$, and $\mathrm{Stab}_{\mathrm{Irr}(G / G')}(\chi) = 1$,
   complemented by the finite-group characteristic-zero characterization of primitive characters via
   proper subgroup induction.

## Main declarations

* `Papers.arxiv_2305_18574.IsExtendibleCharacter`,
  `Papers.arxiv_2305_18574.isExtendibleCharacter_def`,
  `Papers.arxiv_2305_18574.isExtendibleCharacter_iff`,
  `Papers.arxiv_2305_18574.isExtendibleCharacter_of_isCyclic_of_isAlgClosed`,
  `Papers.arxiv_2305_18574.isExtendibleCharacter_of_isCyclic`,
  `Papers.arxiv_2305_18574.eq_one_and_comp_subtype_eq_of_nsmul_eq_indClassFun_of_isAlgClosed`,
  `Papers.arxiv_2305_18574.eq_one_and_comp_subtype_eq_of_nsmul_eq_indClassFun`.
* `Papers.arxiv_2305_18574.isPrimitiveCharacter_iff_not_exists_proper_indClassFun`.
* `Papers.arxiv_2305_18574.
    vanishingOffSubgroup_sup_commutator_eq_top_of_mem_quasiPrimitiveCharacters`,
  `Papers.arxiv_2305_18574.
    coe_vanishingOffSubgroup_mul_commutator_eq_univ_of_mem_quasiPrimitiveCharacters`,
  `Papers.arxiv_2305_18574.
    res_commutator_mem_irreducibleCharacters_of_mem_quasiPrimitiveCharacters`,
  `Papers.arxiv_2305_18574.stabilizer_commutator_eq_bot_of_mem_quasiPrimitiveCharacters`.
* `Papers.arxiv_2305_18574.vanishingOffSubgroup_sup_commutator_eq_top_of_mem_primitiveCharacters`,
  `Papers.arxiv_2305_18574.
    coe_vanishingOffSubgroup_mul_commutator_eq_univ_of_mem_primitiveCharacters`,
  `Papers.arxiv_2305_18574.res_commutator_mem_irreducibleCharacters_of_mem_primitiveCharacters`,
  `Papers.arxiv_2305_18574.stabilizer_commutator_eq_bot_of_mem_primitiveCharacters`.

## Source correspondence

* `On_number_of_primitive_and_quasi-primitive_characters.tex`:
  - Section 2, Lemma 2.4 (lines 134–136; I. M. Isaacs, *Character Theory of Finite Groups*,
    Corollary 11.22): `Papers.arxiv_2305_18574.IsExtendibleCharacter`,
    `Papers.arxiv_2305_18574.isExtendibleCharacter_def`,
    `Papers.arxiv_2305_18574.isExtendibleCharacter_iff`,
    `Papers.arxiv_2305_18574.isExtendibleCharacter_of_isCyclic_of_isAlgClosed`,
    `Papers.arxiv_2305_18574.isExtendibleCharacter_of_isCyclic`,
    `Papers.arxiv_2305_18574.eq_one_and_comp_subtype_eq_of_nsmul_eq_indClassFun_of_isAlgClosed`,
    `Papers.arxiv_2305_18574.eq_one_and_comp_subtype_eq_of_nsmul_eq_indClassFun`.
  - Section 2, Theorem 2.5 (`\label{1149b}`, lines 143–162; note line 157 refers typographically to
    Lemma 2.4 as "Lemma 2.6"):
    `Papers.arxiv_2305_18574.
      vanishingOffSubgroup_sup_commutator_eq_top_of_mem_quasiPrimitiveCharacters`,
    `Papers.arxiv_2305_18574.
      coe_vanishingOffSubgroup_mul_commutator_eq_univ_of_mem_quasiPrimitiveCharacters`,
    `Papers.arxiv_2305_18574.
      res_commutator_mem_irreducibleCharacters_of_mem_quasiPrimitiveCharacters`,
    `Papers.arxiv_2305_18574.stabilizer_commutator_eq_bot_of_mem_quasiPrimitiveCharacters`.
  - Section 2, Corollary 2.6 (`\label{1148a}`, lines 167–169):
    `Papers.arxiv_2305_18574.
      vanishingOffSubgroup_sup_commutator_eq_top_of_mem_primitiveCharacters`,
    `Papers.arxiv_2305_18574.
      coe_vanishingOffSubgroup_mul_commutator_eq_univ_of_mem_primitiveCharacters`,
    `Papers.arxiv_2305_18574.res_commutator_mem_irreducibleCharacters_of_mem_primitiveCharacters`,
    `Papers.arxiv_2305_18574.stabilizer_commutator_eq_bot_of_mem_primitiveCharacters`,
    `Papers.arxiv_2305_18574.isPrimitiveCharacter_iff_not_exists_proper_indClassFun`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_18574

open CategoryTheory TauCeti PaperLib.RepresentationTheory
open scoped commutatorElement Pointwise

universe u v

/-! ### 1. Character Extendibility across Cyclic Normal Quotients -/

section ExtendibleCharacter

/-- A function `φ : H → k` on a subgroup `H ≤ G` is an *extendible character* over `k` if `φ` is
the restriction `χ ∘ H.subtype` of some irreducible character `χ ∈ irreducibleCharacters k G`. -/
@[expose] def IsExtendibleCharacter (k : Type u) {G : Type v} [Field k] [Group G]
    {H : Subgroup G} (φ : H → k) : Prop :=
  ∃ χ ∈ irreducibleCharacters k G, (χ ∘ H.subtype) = φ

/-- Definitional unfolding of `Papers.arxiv_2305_18574.IsExtendibleCharacter`. -/
theorem isExtendibleCharacter_def (k : Type u) {G : Type v} [Field k] [Group G]
    {H : Subgroup G} (φ : H → k) :
    IsExtendibleCharacter k φ = ∃ χ ∈ irreducibleCharacters k G, (χ ∘ H.subtype) = φ := rfl

/-- Characterization of `Papers.arxiv_2305_18574.IsExtendibleCharacter`. -/
@[simp, grind =] theorem isExtendibleCharacter_iff {k : Type u} {G : Type v} [Field k] [Group G]
    {H : Subgroup G} {φ : H → k} :
    IsExtendibleCharacter k φ ↔ ∃ χ ∈ irreducibleCharacters k G, (χ ∘ H.subtype) = φ := Iff.rfl

/-- Over an algebraically closed field of characteristic zero, every $G$-conjugation-invariant
irreducible character of a normal subgroup `H ⊴ G` with cyclic quotient `G ⧸ H` extends to an
irreducible character of `G` (Isaacs, Corollary 11.22). -/
theorem isExtendibleCharacter_of_isCyclic_of_isAlgClosed {k : Type u} {G : Type v}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
    {H : Subgroup G} [H.Normal] [IsCyclic (G ⧸ H)] {φ : H → k}
    (hφ : φ ∈ irreducibleCharacters k H) (hinv : IsConjInvariant φ) :
    IsExtendibleCharacter k φ :=
  isExtendibleCharacter_iff.mpr
    (exists_mem_irreducibleCharacters_comp_subtype_eq_of_isCyclic hφ hinv)

/-- Over `ℂ`, every $G$-conjugation-invariant irreducible character of a normal subgroup `H ⊴ G`
with cyclic quotient `G ⧸ H` extends to an irreducible character of `G` (Isaacs,
Corollary 11.22). -/
theorem isExtendibleCharacter_of_isCyclic {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} [H.Normal] [IsCyclic (G ⧸ H)] {φ : H → ℂ}
    (hφ : φ ∈ irreducibleCharacters ℂ H) (hinv : IsConjInvariant φ) :
    IsExtendibleCharacter ℂ φ :=
  isExtendibleCharacter_of_isCyclic_of_isAlgClosed hφ hinv

/-- Frobenius reciprocity multiplicity identity for extendible characters over an algebraically
closed field of characteristic zero: if `ξ ∈ irreducibleCharacters k K` extends to `G` and
`a • χ = Subgroup.indClassFun K ξ` for `χ ∈ irreducibleCharacters k G`, then `a = 1`,
`χ ∘ K.subtype = ξ`, and `χ 1 = (K.index : k) * ξ 1`. -/
theorem eq_one_and_comp_subtype_eq_of_nsmul_eq_indClassFun_of_isAlgClosed
    {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
    {K : Subgroup G} {ξ : K → k} {χ : G → k} {a : ℕ}
    (hξ : ξ ∈ irreducibleCharacters k K) (hext : IsExtendibleCharacter k ξ)
    (hχ : χ ∈ irreducibleCharacters k G) (hind : a • χ = Subgroup.indClassFun K ξ) :
    a = 1 ∧ (χ ∘ K.subtype) = ξ ∧ χ 1 = (K.index : k) * ξ 1 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Invertible (Nat.card K : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := K)).ne')
  obtain ⟨ψ, hψ, hψ_res⟩ := isExtendibleCharacter_iff.mp hext
  obtain ⟨_, σ, hσ, hξ_eq⟩ := mem_irreducibleCharacters_iff.mp hξ
  let U : FDRep k K := FDRep.of σ
  have : Simple U := (FDRep.simple_iff_isIrreducible U).mpr hσ
  have hU_char : U.character = ξ := (FDRep.character_of σ).trans hξ_eq
  obtain ⟨_, τ, hτ, hψ_eq⟩ := mem_irreducibleCharacters_iff.mp hψ
  let P : FDRep k G := FDRep.of τ
  have : Simple P := (FDRep.simple_iff_isIrreducible P).mpr hτ
  have hP_char : P.character = ψ := (FDRep.character_of τ).trans hψ_eq
  obtain ⟨_, ρ, hρ, hχ_eq⟩ := mem_irreducibleCharacters_iff.mp hχ
  let W : FDRep k G := FDRep.of ρ
  have : Simple W := (FDRep.simple_iff_isIrreducible W).mpr hρ
  have hW_char : W.character = χ := (FDRep.character_of ρ).trans hχ_eq
  have hresP_char : (K.resFDRep P).character = U.character := funext fun s ↦ by
    rw [P.character_actionRes K.subtype s, hP_char, ← Function.comp_apply (f := ψ), hψ_res,
      hU_char]
  obtain ⟨ePU⟩ := FDRep.nonempty_iso_of_character_eq (K.resFDRep P) U hresP_char
  have hEndU : Module.finrank k (U ⟶ U) = 1 := by
    have hp := ClassFunction.characterPairing_ofFDRep_self U
    rw [ClassFunction.characterPairing_ofFDRep_eq_finrank] at hp
    exact_mod_cast hp
  have hHomPU : Module.finrank k (K.resFDRep P ⟶ U) = 1 := by
    let eqvHom : (K.resFDRep P ⟶ U) ≃ₗ[k] (U ⟶ U) :=
      { toFun f := ePU.inv ≫ f
        invFun g := ePU.hom ≫ g
        left_inv f := by simp
        right_inv g := by simp
        map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _
        map_smul' _ _ := by simp }
    exact eqvHom.finrank_eq.trans hEndU
  have hHomInd : Module.finrank k (P ⟶ indFDRep U) = 1 := by
    rw [← FDRep.finrank_hom_resFDRep]
    exact hHomPU
  have hind_char : (indFDRep U).character = a • W.character := by
    rw [← Subgroup.indClassFun_ofFDRep_character K U, hU_char, ← hind, hW_char]
  have hcf : ClassFunction.ofFDRep (indFDRep U) = a • ClassFunction.ofFDRep W := by
    ext g; simpa [ClassFunction.ofFDRep_apply] using congrFun hind_char g
  have hpair := ClassFunction.characterPairing_ofFDRep_eq_finrank (indFDRep U) P
  rw [hHomInd, Nat.cast_one, hcf, map_nsmul, LinearMap.smul_apply,
    ClassFunction.characterPairing_ofFDRep_orthonormal W P] at hpair
  have hWP : Nonempty (W ≅ P) := by
    by_contra hnot
    rw [ite_eq_right hnot, smul_zero] at hpair
    exact zero_ne_one hpair
  rw [ite_eq_left hWP, nsmul_eq_mul, mul_one] at hpair
  have ha1 : a = 1 := by exact_mod_cast hpair
  obtain ⟨eWP⟩ := hWP
  have hχψ : χ = ψ := hW_char.symm.trans ((FDRep.char_iso eWP).trans hP_char)
  have hdeg : χ 1 = (K.index : k) * ξ 1 := by
    have hev := congrFun hind_char 1
    rw [ha1, one_smul, hW_char, FDRep.char_one, finrank_indFDRep, Nat.cast_mul, ← FDRep.char_one,
      hU_char] at hev
    exact hev.symm
  exact ⟨ha1, hχψ ▸ hψ_res, hdeg⟩

/-- Frobenius reciprocity multiplicity identity over `ℂ`: if `ξ ∈ irreducibleCharacters ℂ K`
extends to `G` and `a • χ = Subgroup.indClassFun K ξ` for `χ ∈ irreducibleCharacters ℂ G`, then
`a = 1`, `χ ∘ K.subtype = ξ`, and `χ 1 = (K.index : ℂ) * ξ 1`. -/
theorem eq_one_and_comp_subtype_eq_of_nsmul_eq_indClassFun {G : Type*} [Group G] [Finite G]
    {K : Subgroup G} {ξ : K → ℂ} {χ : G → ℂ} {a : ℕ}
    (hξ : ξ ∈ irreducibleCharacters ℂ K) (hext : IsExtendibleCharacter ℂ ξ)
    (hχ : χ ∈ irreducibleCharacters ℂ G) (hind : a • χ = Subgroup.indClassFun K ξ) :
    a = 1 ∧ (χ ∘ K.subtype) = ξ ∧ χ 1 = (K.index : ℂ) * ξ 1 :=
  eq_one_and_comp_subtype_eq_of_nsmul_eq_indClassFun_of_isAlgClosed hξ hext hχ hind

end ExtendibleCharacter

/-! ### 2. Restriction of Quasi-Primitive and Primitive Characters to the Derived Subgroup -/

section DerivedRestriction

private theorem apply_one_ne_zero_of_mem_irreducibleCharacters {k : Type u} {G : Type v}
    [Field k] [CharZero k] [Group G] {χ : G → k} (hχ : χ ∈ irreducibleCharacters k G) :
    χ 1 ≠ 0 := by
  obtain ⟨_, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
  let W : FDRep k G := FDRep.of ρ
  have : Nontrivial W := hρ.nontrivial
  have hpos : 0 < Module.finrank k W := Module.finrank_pos
  change W.character 1 ≠ 0
  rw [FDRep.char_one]
  exact Nat.cast_ne_zero.mpr hpos.ne'

/-- Over a field of characteristic zero and a finite group `G`, `χ` is primitive iff
`χ ∈ irreducibleCharacters k G` and `χ` is not induced from any finite-dimensional representation
of a proper subgroup of `G`. -/
theorem isPrimitiveCharacter_iff_not_exists_proper_indClassFun
    {k : Type u} {G : Type v} [Field k] [CharZero k] [Group G] [Finite G] {χ : G → k} :
    IsPrimitiveCharacter k χ ↔ χ ∈ irreducibleCharacters k G ∧
      ¬ ∃ H : Subgroup G, H ≠ ⊤ ∧ ∃ W : FDRep k H, Subgroup.indClassFun H W.character = χ := by
  rw [isPrimitiveCharacter_iff]
  refine and_congr_right fun hχ ↦ not_congr ⟨?_, ?_⟩
  · rintro ⟨H, _, hHtop, W, _, hInd⟩
    exact ⟨H, hHtop, W, hInd⟩
  · rintro ⟨H, hHtop, W, hInd⟩
    have hW_nontriv : Nontrivial W := by
      by_contra hnot
      rw [not_nontrivial_iff_subsingleton] at hnot
      have hrank0 : Module.finrank k W = 0 := Module.finrank_zero_of_subsingleton
      have hχ1 : χ 1 = 0 := by
        have hev := congrFun hInd 1
        rw [Subgroup.indClassFun_ofFDRep_character H W, FDRep.char_one, finrank_indFDRep,
          hrank0, mul_zero, Nat.cast_zero] at hev
        exact hev.symm
      exact apply_one_ne_zero_of_mem_irreducibleCharacters hχ hχ1
    exact ⟨H, inferInstance, hHtop, W, hW_nontriv, hInd⟩

private theorem exists_normal_maximal_and_isCyclic_quotient {G : Type*} [Group G] [Finite G]
    {L : Subgroup G} (hcomm : commutator G ≤ L) (hL : L ≠ ⊤) :
    ∃ K : Subgroup G, L ≤ K ∧ K ≠ ⊤ ∧ 1 < K.index ∧
      ∃ (_ : K.Normal), IsCyclic (G ⧸ K) := by
  let S : Set (Subgroup G) := {K : Subgroup G | L ≤ K ∧ K ≠ ⊤}
  obtain ⟨K, ⟨hLK, hK_ne_top⟩, hK_max⟩ := S.toFinite.exists_maximal ⟨L, le_rfl, hL⟩
  let _ : K.Normal := .of_commutator_le G (hcomm.trans hLK)
  have hQ_nontriv : Nontrivial (G ⧸ K) := by
    have hex : ∃ g : G, g ∉ K := by
      by_contra hall; push Not at hall
      exact hK_ne_top (eq_top_iff.mpr fun g _ ↦ hall g)
    obtain ⟨g, hg⟩ := hex
    exact ⟨⟨QuotientGroup.mk g, 1, fun h1 ↦ hg ((QuotientGroup.eq_one_iff g).mp h1)⟩⟩
  have hidx_gt : 1 < K.index := by
    rw [K.index_eq_card]
    exact Finite.one_lt_card
  obtain ⟨q, hq1⟩ := exists_ne (1 : G ⧸ K)
  have hzpow_top : Subgroup.zpowers q = ⊤ := by
    by_contra hQ_ne_top
    let π := QuotientGroup.mk' K
    let M : Subgroup G := (Subgroup.zpowers q).comap π
    have hKM : K ≤ M := fun k hk ↦ by
      change π k ∈ Subgroup.zpowers q
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff k).mpr hk]
      exact Subgroup.one_mem _
    have hM_ne_top : M ≠ ⊤ := fun htop ↦ hQ_ne_top <| eq_top_iff.mpr fun x _ ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K x
      have hgM : g ∈ M := htop ▸ Subgroup.mem_top g
      exact hgM
    have hMK : M ≤ K := hK_max ⟨hLK.trans hKM, hM_ne_top⟩ hKM
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K q
    have hgM : g ∈ M := Subgroup.mem_zpowers (π g)
    exact hq1 ((QuotientGroup.eq_one_iff g).mpr (hMK hgM))
  have hcyc : IsCyclic (G ⧸ K) :=
    ⟨⟨q, fun x ↦ Subgroup.mem_zpowers_iff.mp (hzpow_top ▸ Subgroup.mem_top x)⟩⟩
  exact ⟨K, hLK, hK_ne_top, hidx_gt, inferInstance, hcyc⟩

/-- For every complex quasi-primitive character `χ` of a finite group `G`, the vanishing-off
subgroup `vanishingOffSubgroup χ` and the derived subgroup `commutator G` generate `G`. -/
theorem vanishingOffSubgroup_sup_commutator_eq_top_of_mem_quasiPrimitiveCharacters
    {G : Type*} [Group G] [Finite G] {χ : G → ℂ} (hχ : χ ∈ quasiPrimitiveCharacters ℂ G) :
    vanishingOffSubgroup χ ⊔ commutator G = ⊤ := by
  by_contra hne_top
  have hχ_irr : χ ∈ irreducibleCharacters ℂ G := (mem_quasiPrimitiveCharacters_iff.mp hχ).1
  let L : Subgroup G := commutator G ⊔ vanishingOffSubgroup χ
  have hL_ne : L ≠ ⊤ := fun htop ↦ hne_top (sup_comm (commutator G) _ ▸ htop)
  obtain ⟨K, hLK, _, hidx_gt, hK_norm, hK_cyc⟩ :=
    exists_normal_maximal_and_isCyclic_quotient le_sup_left hL_ne
  have hK_comm : commutator G ≤ K := le_sup_left.trans hLK
  have hV_le_K : vanishingOffSubgroup χ ≤ K := le_sup_right.trans hLK
  let χ' : irreducibleCharacters ℂ G := ⟨χ, hχ_irr⟩
  have horb : MulAction.orbit (quotientIrr ℂ hK_comm) χ' = {χ'} :=
    orbit_eq_singleton_of_vanishingOffSubgroup_le hV_le_K
  obtain ⟨e, ξ, _, hξ, hres_eq⟩ := (mem_quasiPrimitiveCharacters_iff.mp hχ).2 K hK_norm
  have hχ1_ne : χ 1 ≠ 0 := apply_one_ne_zero_of_mem_irreducibleCharacters hχ_irr
  have he_ne_zero : (e : ℂ) ≠ 0 := by
    intro he0
    have hev := congrFun hres_eq 1
    rw [Function.comp_apply, map_one, Pi.smul_apply, nsmul_eq_mul, he0, zero_mul] at hev
    exact hχ1_ne hev
  have hξ_inv : IsConjInvariant ξ := isConjInvariant_iff.mpr fun g k ↦ by
    have hcf := ClassFunction.mem_iff.mp (mem_classFunction_of_mem_irreducibleCharacters hχ_irr)
      (k : G) g
    have h1 := congrFun hres_eq (MulAut.conjNormal g k)
    have h2 := congrFun hres_eq k
    simp only [Function.comp_apply, Subgroup.coe_subtype, MulAut.conjNormal_apply, Pi.smul_apply,
      nsmul_eq_mul] at h1 h2
    exact mul_left_cancel₀ he_ne_zero (h1.symm.trans (hcf.trans h2))
  have hξ_const : IsIrreducibleConstituent ℂ ξ (χ ∘ K.subtype) := by
    let _ : Fintype K := Fintype.ofFinite K
    let _ : Invertible (Nat.card K : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := K)).ne')
    rw [isIrreducibleConstituent_iff, finsum_eq_sum_of_fintype]
    refine ⟨hξ, ?_⟩
    obtain ⟨i, rfl⟩ := exists_irreducibleCharacter_eq ℂ hξ
    have horth := card_inv_mul_sum_characterTable_mul_characterTable_inv (k := ℂ) i i
    simp only [characterTable_apply, ↓reduceIte] at horth
    have hscale : (Nat.card K : ℂ)⁻¹ * ∑ s : K, (χ ∘ K.subtype) s * irreducibleCharacter ℂ i s⁻¹ =
        (e : ℂ) * ((Nat.card K : ℂ)⁻¹ *
          ∑ s : K, irreducibleCharacter ℂ i s * irreducibleCharacter ℂ i s⁻¹) := by
      rw [hres_eq]
      simp only [Pi.smul_apply, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
      exact mul_left_comm (Nat.card K : ℂ)⁻¹ (e : ℂ) _
    rw [hscale, horth, mul_one]
    exact he_ne_zero
  obtain ⟨a, _, hind_orb⟩ := exists_pos_nsmul_finsum_orbit_eq_indClassFun hK_comm χ' hξ_const
  rw [horb, finsum_mem_singleton] at hind_orb
  have hext : IsExtendibleCharacter ℂ ξ := isExtendibleCharacter_of_isCyclic hξ hξ_inv
  obtain ⟨_, hχK_eq, hdeg_eq⟩ :=
    eq_one_and_comp_subtype_eq_of_nsmul_eq_indClassFun hξ hext hχ_irr hind_orb
  have hξ1_eq : ξ 1 = χ 1 := by
    simpa using (congrFun hχK_eq 1).symm
  rw [hξ1_eq] at hdeg_eq
  have hidx_cast : (1 : ℂ) = (K.index : ℂ) :=
    mul_right_cancel₀ hχ1_ne (by simpa only [one_mul] using hdeg_eq)
  have hidx_one : 1 = K.index := by exact_mod_cast hidx_cast
  omega

/-- Pointwise-product form of derived generation for complex quasi-primitive characters:
`(vanishingOffSubgroup χ : Set G) * (commutator G : Set G) = Set.univ`. -/
theorem coe_vanishingOffSubgroup_mul_commutator_eq_univ_of_mem_quasiPrimitiveCharacters
    {G : Type*} [Group G] [Finite G] {χ : G → ℂ} (hχ : χ ∈ quasiPrimitiveCharacters ℂ G) :
    (vanishingOffSubgroup χ : Set G) * (commutator G : Set G) = Set.univ := by
  rw [← Subgroup.mul_normal (vanishingOffSubgroup χ) (commutator G), Subgroup.coe_eq_univ]
  exact vanishingOffSubgroup_sup_commutator_eq_top_of_mem_quasiPrimitiveCharacters hχ

/-- The restriction of any complex quasi-primitive irreducible character of a finite group `G` to
the derived subgroup `commutator G` is irreducible. -/
theorem res_commutator_mem_irreducibleCharacters_of_mem_quasiPrimitiveCharacters
    {G : Type*} [Group G] [Finite G] {χ : G → ℂ} (hχ : χ ∈ quasiPrimitiveCharacters ℂ G) :
    (χ ∘ (commutator G).subtype) ∈ irreducibleCharacters ℂ (commutator G) := by
  have hχ_irr : χ ∈ irreducibleCharacters ℂ G := (mem_quasiPrimitiveCharacters_iff.mp hχ).1
  have hsup : commutator G ⊔ vanishingOffSubgroup χ = ⊤ :=
    sup_comm (vanishingOffSubgroup χ) (commutator G) ▸
      vanishingOffSubgroup_sup_commutator_eq_top_of_mem_quasiPrimitiveCharacters hχ
  exact (sup_vanishingOffSubgroup_eq_top_iff_res_mem_irreducibleCharacters
    (le_refl (commutator G)) ⟨χ, hχ_irr⟩).mp hsup

/-- Every complex quasi-primitive character of a finite group `G` has trivial stabilizer under the
action of `quotientIrr ℂ (le_refl (commutator G))`. -/
theorem stabilizer_commutator_eq_bot_of_mem_quasiPrimitiveCharacters
    {G : Type*} [Group G] [Finite G] (χ : quasiPrimitiveCharacters ℂ G) :
    MulAction.stabilizer (quotientIrr ℂ (le_refl (commutator G))) χ = ⊥ := by
  rw [stabilizer_quasiPrimitiveCharacters]
  refine stabilizer_eq_bot_of_sup_vanishingOffSubgroup_eq_top (le_refl (commutator G)) _ ?_
  rw [sup_comm]
  exact vanishingOffSubgroup_sup_commutator_eq_top_of_mem_quasiPrimitiveCharacters χ.2

/-- For every complex primitive character `χ` of a finite group `G`, the vanishing-off subgroup
`vanishingOffSubgroup χ` and the derived subgroup `commutator G` generate `G`. -/
theorem vanishingOffSubgroup_sup_commutator_eq_top_of_mem_primitiveCharacters
    {G : Type*} [Group G] [Finite G] {χ : G → ℂ} (hχ : χ ∈ primitiveCharacters ℂ G) :
    vanishingOffSubgroup χ ⊔ commutator G = ⊤ :=
  vanishingOffSubgroup_sup_commutator_eq_top_of_mem_quasiPrimitiveCharacters
    (primitiveCharacters_subset_quasiPrimitiveCharacters ℂ G hχ)

/-- Pointwise-product form of derived generation for complex primitive characters:
`(vanishingOffSubgroup χ : Set G) * (commutator G : Set G) = Set.univ`. -/
theorem coe_vanishingOffSubgroup_mul_commutator_eq_univ_of_mem_primitiveCharacters
    {G : Type*} [Group G] [Finite G] {χ : G → ℂ} (hχ : χ ∈ primitiveCharacters ℂ G) :
    (vanishingOffSubgroup χ : Set G) * (commutator G : Set G) = Set.univ :=
  coe_vanishingOffSubgroup_mul_commutator_eq_univ_of_mem_quasiPrimitiveCharacters
    (primitiveCharacters_subset_quasiPrimitiveCharacters ℂ G hχ)

/-- The restriction of any complex primitive irreducible character of a finite group `G` to the
derived subgroup `commutator G` is irreducible. -/
theorem res_commutator_mem_irreducibleCharacters_of_mem_primitiveCharacters
    {G : Type*} [Group G] [Finite G] {χ : G → ℂ} (hχ : χ ∈ primitiveCharacters ℂ G) :
    (χ ∘ (commutator G).subtype) ∈ irreducibleCharacters ℂ (commutator G) :=
  res_commutator_mem_irreducibleCharacters_of_mem_quasiPrimitiveCharacters
    (primitiveCharacters_subset_quasiPrimitiveCharacters ℂ G hχ)

/-- Every complex primitive character of a finite group `G` has trivial stabilizer under the action
of `quotientIrr ℂ (le_refl (commutator G))`. -/
theorem stabilizer_commutator_eq_bot_of_mem_primitiveCharacters
    {G : Type*} [Group G] [Finite G] (χ : primitiveCharacters ℂ G) :
    MulAction.stabilizer (quotientIrr ℂ (le_refl (commutator G))) χ = ⊥ := by
  rw [stabilizer_primitiveCharacters]
  refine stabilizer_eq_bot_of_sup_vanishingOffSubgroup_eq_top (le_refl (commutator G)) _ ?_
  rw [sup_comm]
  exact vanishingOffSubgroup_sup_commutator_eq_top_of_mem_primitiveCharacters χ.2

end DerivedRestriction

end Papers.arxiv_2305_18574
