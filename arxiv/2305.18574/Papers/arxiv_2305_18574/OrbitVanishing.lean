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

public import Papers.arxiv_2305_18574.QuotientAction
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter

/-!
# Orbit-Sum Induction Formula, Induced Constituent Orbits, and Vanishing-Off Criteria

For a finite group $G$ and a subgroup $H \le G$ containing $G' = [G, G]$, this module formalizes
Section 2 Lemma 2.1, Corollary 2.2, and Theorem 2.3 of `arXiv:2305.18574v1`:

1. **Lemma 2.1 (Orbit-sum induction and off-subgroup vanishing)**: for $\chi \in \mathrm{Irr}(G)$
   and any irreducible constituent $\xi$ of $\chi_H$, the sum of the
   `Papers.arxiv_2305_18574.quotientIrr`-orbit $\mathrm{Orb}_H(\chi)$ equals $\xi^G$ up to the
   positive integer multiplicity $e = [\chi_H, \xi]$ and vanishes identically on $G \setminus H$.
2. **Corollary 2.2 (Induced constituent orbits)**: for every $\xi \in \mathrm{Irr}(H)$, the set of
   irreducible constituents of $\xi^G$ forms a single `Papers.arxiv_2305_18574.quotientIrr`-orbit.
3. **Theorem 2.3 (`\label{1150c}`, Vanishing-off subgroup criterion)**: $H \mathbf{V}(\chi) = G$
   holds if and only if $\chi_H \in \mathrm{Irr}(H)$, and in either case $\mathrm{Stab}_H(\chi) =
   1$.

## Main declarations

* `Papers.arxiv_2305_18574.finsum_quotientIrr_apply_mk`,
  `Papers.arxiv_2305_18574.finsum_quotientIrr_apply_mk_of_mem`,
  `Papers.arxiv_2305_18574.finsum_quotientIrr_apply_mk_of_notMem`,
  `Papers.arxiv_2305_18574.finsum_orbit_eq_zero_of_notMem_of_isAlgClosed`,
  `Papers.arxiv_2305_18574.nsmul_finsum_orbit_eq_indClassFun_of_pairing_eq`,
  `Papers.arxiv_2305_18574.exists_pos_nsmul_finsum_orbit_eq_indClassFun_of_isAlgClosed`,
  `Papers.arxiv_2305_18574.nsmul_finsum_orbit_eq_indClassFun`,
  `Papers.arxiv_2305_18574.exists_pos_nsmul_finsum_orbit_eq_indClassFun`,
  `Papers.arxiv_2305_18574.finsum_orbit_eq_zero_of_notMem`,
  `Papers.arxiv_2305_18574.exists_pos_nsmul_finsum_orbit_eq_indClassFun_and_eq_zero_of_notMem`,
  `Papers.arxiv_2305_18574.exists_pos_nsmul_sum_orbit_eq_indClassFun`,
  `Papers.arxiv_2305_18574.sum_orbit_eq_zero_of_notMem`,
  `Papers.arxiv_2305_18574.exists_pos_nsmul_sum_orbit_eq_indClassFun_and_eq_zero_of_notMem`.
* `Papers.arxiv_2305_18574.exists_orbit_eq_constituents_indClassFun`,
  `Papers.arxiv_2305_18574.exists_orbit_eq_irreducibleConstituents_indClassFun`,
  `Papers.arxiv_2305_18574.exists_orbit_eq_irreducibleCharacters_constituents_indClassFun`.
* `Papers.arxiv_2305_18574.mul_coe_vanishingOffSubgroup_eq_univ_iff`,
  `Papers.arxiv_2305_18574.stabilizer_eq_bot_of_sup_vanishingOffSubgroup_eq_top`,
  `Papers.arxiv_2305_18574.sup_vanishingOffSubgroup_eq_top_iff_res_mem_irreducibleCharacters`,
`Papers.arxiv_2305_18574.mul_coe_vanishingOffSubgroup_eq_univ_iff_res_mem_irreducibleCharacters`,
  `Papers.arxiv_2305_18574.stabilizer_eq_bot_of_res_mem_irreducibleCharacters`,
  `Papers.arxiv_2305_18574.smul_eq_self_iff_inflate_eq_one_of_sup_vanishingOffSubgroup_eq_top`,
  `Papers.arxiv_2305_18574.smul_eq_self_iff_inflate_eq_one_of_res_mem_irreducibleCharacters`,
  `Papers.arxiv_2305_18574.sup_vanishingOffSubgroup_eq_top_iff_and_stabilizer_eq_bot`,
  `Papers.arxiv_2305_18574.mul_coe_vanishingOffSubgroup_eq_univ_iff_and_stabilizer_eq_bot`.

## Source correspondence

* `On_number_of_primitive_and_quasi-primitive_characters.tex`:
  - Section 2, Lemma 2.1 (lines 81–87; I. M. Isaacs, *Character Theory of Finite Groups*,
    Problem 6.2): `Papers.arxiv_2305_18574.nsmul_finsum_orbit_eq_indClassFun`,
    `Papers.arxiv_2305_18574.exists_pos_nsmul_finsum_orbit_eq_indClassFun`,
    `Papers.arxiv_2305_18574.finsum_orbit_eq_zero_of_notMem`,
    `Papers.arxiv_2305_18574.exists_pos_nsmul_finsum_orbit_eq_indClassFun_and_eq_zero_of_notMem`,
    `Papers.arxiv_2305_18574.exists_pos_nsmul_sum_orbit_eq_indClassFun`,
    `Papers.arxiv_2305_18574.sum_orbit_eq_zero_of_notMem`,
    `Papers.arxiv_2305_18574.exists_pos_nsmul_sum_orbit_eq_indClassFun_and_eq_zero_of_notMem`.
  - Section 2, Corollary 2.2 (lines 91–95):
    `Papers.arxiv_2305_18574.exists_orbit_eq_constituents_indClassFun`,
    `Papers.arxiv_2305_18574.exists_orbit_eq_irreducibleConstituents_indClassFun`,
    `Papers.arxiv_2305_18574.exists_orbit_eq_irreducibleCharacters_constituents_indClassFun`.
  - Section 2, Theorem 2.3 (`\label{1150c}`, lines 99–130; I. M. Isaacs, *Characters of Solvable
    Groups*, Lemma 7.1(c)): `Papers.arxiv_2305_18574.mul_coe_vanishingOffSubgroup_eq_univ_iff`,
    `Papers.arxiv_2305_18574.sup_vanishingOffSubgroup_eq_top_iff_res_mem_irreducibleCharacters`,
`Papers.arxiv_2305_18574.mul_coe_vanishingOffSubgroup_eq_univ_iff_res_mem_irreducibleCharacters`,
    `Papers.arxiv_2305_18574.stabilizer_eq_bot_of_sup_vanishingOffSubgroup_eq_top`,
    `Papers.arxiv_2305_18574.stabilizer_eq_bot_of_res_mem_irreducibleCharacters`,
    `Papers.arxiv_2305_18574.smul_eq_self_iff_inflate_eq_one_of_sup_vanishingOffSubgroup_eq_top`,
    `Papers.arxiv_2305_18574.smul_eq_self_iff_inflate_eq_one_of_res_mem_irreducibleCharacters`,
    `Papers.arxiv_2305_18574.sup_vanishingOffSubgroup_eq_top_iff_and_stabilizer_eq_bot`,
    `Papers.arxiv_2305_18574.mul_coe_vanishingOffSubgroup_eq_univ_iff_and_stabilizer_eq_bot`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_18574

open CategoryTheory TauCeti PaperLib.RepresentationTheory
open scoped Pointwise

universe u v

/-! ### 1. Orthogonality Sum, Orbit-Sum Formula, and Induced Constituent Orbits -/

section OrbitSumHelpers

private theorem finsum_apply_of_finite {α G R : Type*} [Finite α] [AddCommMonoid R]
    (f : α → G → R) (g : G) : (∑ᶠ a : α, f a) g = ∑ᶠ a : α, f a g := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_apply]

private theorem finsum_smul_eq_card_stabilizer_nsmul_finsum_orbit
    {M X A : Type*} [Group M] [Finite M] [MulAction M X] [AddCommMonoid A] (x : X) (f : X → A) :
    (∑ᶠ m : M, f (m • x)) =
      Nat.card (MulAction.stabilizer M x) • ∑ᶠ y ∈ MulAction.orbit M x, f y := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  have hs : (MulAction.orbit M x).Finite := Set.finite_range (fun m : M ↦ m • x)
  rw [finsum_eq_sum_of_fintype, finsum_mem_eq_finite_toFinset_sum _ hs, Finset.smul_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := fun m : M ↦ m • x)
      (fun m _ ↦ hs.mem_toFinset.mpr ⟨m, rfl⟩)]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  obtain ⟨m₀, rfl⟩ := hs.mem_toFinset.mp hy
  rw [(Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2]).trans
    (Finset.sum_const _)]
  congr 1
  let e : MulAction.stabilizer M x ≃ {m : M // m • x = m₀ • x} :=
    { toFun s := ⟨m₀ * s.1, by rw [mul_smul, MulAction.mem_stabilizer_iff.mp s.2]⟩
      invFun m := ⟨m₀⁻¹ * m.1, MulAction.mem_stabilizer_iff.mpr
        (by rw [mul_smul, m.2, inv_smul_smul])⟩
      left_inv s := Subtype.ext (inv_mul_cancel_left m₀ s.1)
      right_inv m := Subtype.ext (mul_inv_cancel_left m₀ m.1) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem sum_orbit_eq_finsum_orbit {M X A : Type*} [Group M] [MulAction M X]
    [AddCommMonoid A] {x : X} {m : ℕ} (lam : Fin m → M)
    (hinj : Function.Injective (fun i : Fin m ↦ lam i • x))
    (horb : Set.range (fun i : Fin m ↦ lam i • x) = MulAction.orbit M x) (f : X → A) :
    (∑ i : Fin m, f (lam i • x)) = ∑ᶠ y ∈ MulAction.orbit M x, f y := by
  classical
  have hs : (MulAction.orbit M x).Finite := horb ▸ Set.finite_range (fun i : Fin m ↦ lam i • x)
  rw [finsum_mem_eq_finite_toFinset_sum _ hs]
  let e : Fin m ≃ hs.toFinset := Equiv.ofBijective
    (fun i ↦ ⟨lam i • x, hs.mem_toFinset.mpr (horb ▸ Set.mem_range_self i)⟩)
    ⟨fun i j hij ↦ hinj (congrArg Subtype.val hij), fun ⟨y, hy⟩ ↦ by
      obtain ⟨i, rfl⟩ := horb.symm ▸ hs.mem_toFinset.mp hy; exact ⟨i, rfl⟩⟩
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).trans (Finset.sum_coe_sort hs.toFinset f)

private theorem finrank_intertwiningMap_irreducible_eq_hom
    {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
    [Invertible (Nat.card G : k)] (X : FDRep k G) (i : Fin (Nat.card (ConjClasses G))) :
    Module.finrank k (Representation.IntertwiningMap X.ρ (irreducibleRepresentation k i)) =
      Module.finrank k (FDRep.of (irreducibleRepresentation k i) ⟶ X) := by
  let _ : Fintype G := Fintype.ofFinite G
  have hcf : ClassFunction.ofCharacter (irreducibleRepresentation k i) =
      ClassFunction.ofFDRep (FDRep.of (irreducibleRepresentation k i)) := by
    ext g; simp [ClassFunction.ofCharacter_apply, ClassFunction.ofFDRep_apply, FDRep.character_of]
  apply Nat.cast_injective (R := k)
  rw [← ClassFunction.characterPairing_ofCharacter_eq_finrank (irreducibleRepresentation k i) X.ρ,
    hcf, ← ClassFunction.ofFDRep_eq_ofCharacter, ClassFunction.characterPairing_symm,
    ClassFunction.characterPairing_ofFDRep_eq_finrank]

private def homToIntertwining {k : Type u} {G : Type v} [Field k] [Group G] {X Y : FDRep k G}
    (f : X ⟶ Y) : Representation.IntertwiningMap X.ρ Y.ρ :=
  ⟨f.hom.hom.hom, fun g ↦ LinearMap.ext fun x ↦ by
    simpa only [LinearMap.comp_apply] using LinearMap.congr_fun (FDRep.hom_hom_hom_comm f g) x⟩

private theorem injective_of_ne_zero_simple {k : Type u} {G : Type v} [Field k] [Group G]
    {X Y : FDRep k G} [Simple X] {f : X ⟶ Y} (hf : f ≠ 0) :
    Function.Injective (homToIntertwining f).toLinearMap :=
  ((FDRep.isIrreducible_of_simple X).injective_or_eq_zero (homToIntertwining f)).resolve_right
    fun h0 ↦ hf (Action.Hom.ext (FGModuleCat.hom_ext
      (LinearMap.ext fun x ↦ DFunLike.congr_fun h0 x)))

end OrbitSumHelpers

section OrbitSumGeneral

variable {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]

/-- Character orthogonality sum for `Papers.arxiv_2305_18574.quotientIrr k hH`: summing
`lam.1 (QuotientGroup.mk g)` over `lam : quotientIrr k hH` yields `(H.index : k)` when `g ∈ H`
and `0` when `g ∉ H`. -/
theorem finsum_quotientIrr_apply_mk {H : Subgroup G} (hH : commutator G ≤ H) (g : G) :
    (∑ᶠ lam : quotientIrr k hH, lam.1 (QuotientGroup.mk g)) =
      @ite _ (g ∈ H) (Classical.propDecidable _) (H.index : k) 0 := by
  classical
  let _ : H.Normal := .of_commutator_le G hH; let q : G ⧸ H := QuotientGroup.mk g
  have : IsMulCommutative (G ⧸ H) := Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hH
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let _ : Invertible (Nat.card (G ⧸ H) : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hcol := card_conjClass_mul_sum_characterTable_mul_characterTable_inv (k := k) (1 : G ⧸ H) q⁻¹
  have hcard1 : Nat.card (ConjClasses.mk (1 : G ⧸ H)).carrier = 1 := by
    rw [show (ConjClasses.mk (1 : G ⧸ H)).carrier = {1} by ext x; simp]; exact Nat.card_unique
  have hconj1 : IsConj (1 : G ⧸ H) q⁻¹ ↔ g ∈ H := by
    rw [isConj_one_right, inv_eq_one]; exact QuotientGroup.eq_one_iff g
  have hdeg (i : Fin (Nat.card (ConjClasses (G ⧸ H)))) :
      characterTable k (G ⧸ H) i (ConjClasses.mk (1 : G ⧸ H)) = 1 := by
    rw [characterTable_one, characterDegree_eq_one_of_isMulCommutative, Nat.cast_one]
  simp only [hcard1, Nat.cast_one, one_mul, inv_inv, hdeg, characterTable_apply,
    hconj1, ← Subgroup.index_eq_card] at hcol
  let fq : Fintype (quotientIrr k hH) := Fintype.ofFinite (quotientIrr k hH)
  let _ : Fintype ↥(irreducibleCharacters k (G ⧸ H)) := fq
  rw [finsum_eq_sum_of_fintype, ← hcol]
  exact (Fintype.sum_equiv (finEquivIrreducibleCharacters k (G ⧸ H))
    (fun i ↦ irreducibleCharacter k i q) (fun lam : quotientIrr k hH ↦ lam.1 q)
    fun i ↦ by rw [coe_finEquivIrreducibleCharacters_apply]).symm

theorem finsum_quotientIrr_apply_mk_of_mem {H : Subgroup G} (hH : commutator G ≤ H)
    {g : G} (hg : g ∈ H) :
    (∑ᶠ lam : quotientIrr k hH, lam.1 (QuotientGroup.mk g)) = (H.index : k) := by
  rw [finsum_quotientIrr_apply_mk hH g, ite_eq_left hg]

theorem finsum_quotientIrr_apply_mk_of_notMem {H : Subgroup G} (hH : commutator G ≤ H)
    {g : G} (hg : g ∉ H) : (∑ᶠ lam : quotientIrr k hH, lam.1 (QuotientGroup.mk g)) = 0 := by
  rw [finsum_quotientIrr_apply_mk hH g, ite_eq_right hg]

private theorem indClassFun_res_eq_finsum_smul {H : Subgroup G} (hH : commutator G ≤ H)
    (χ : irreducibleCharacters k G) :
    Subgroup.indClassFun H ((χ : G → k) ∘ H.subtype) =
      ∑ᶠ lam : quotientIrr k hH, ((lam • χ : irreducibleCharacters k G) : G → k) := by
  classical
  let _ : H.Normal := .of_commutator_le G hH
  obtain ⟨_, ρ, _, hχ_eq⟩ := mem_irreducibleCharacters_iff.mp χ.2; let W : FDRep k G := FDRep.of ρ
  have hW_char : W.character = (χ : G → k) := (FDRep.character_of ρ).trans hχ_eq
  have hres : (H.resFDRep W).character = (χ : G → k) ∘ H.subtype :=
    funext fun s ↦ (W.character_actionRes H.subtype s).trans (congrFun hW_char s)
  funext g; rw [← hres, Subgroup.indClassFun_ofFDRep_character, character_indFDRep_resFDRep,
    character_indFDRep_trivial_of_normal, finsum_apply_of_finite]
  have hmul : (∑ᶠ lam : quotientIrr k hH,
      ((lam • χ : irreducibleCharacters k G) : G → k) g) =
      (∑ᶠ lam : quotientIrr k hH, lam.1 (QuotientGroup.mk g)) * (χ : G → k) g := by
    let _ : Fintype (quotientIrr k hH) := Fintype.ofFinite (quotientIrr k hH)
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    simp only [coe_smul_irreducibleCharacters_apply, ← Finset.sum_mul]
  rw [hmul, finsum_quotientIrr_apply_mk hH g, hW_char, mul_comm]

/-- Over an algebraically closed field of characteristic zero, the sum of a `quotientIrr k hH`-orbit
vanishes outside `H`. -/
theorem finsum_orbit_eq_zero_of_notMem_of_isAlgClosed {H : Subgroup G} (hH : commutator G ≤ H)
    (χ : irreducibleCharacters k G) (g : G) (hg : g ∉ H) :
    (∑ᶠ ψ ∈ MulAction.orbit (quotientIrr k hH) χ, (ψ : G → k)) g = 0 := by
  have hind := congrFun (indClassFun_res_eq_finsum_smul hH χ) g
  rw [finsum_smul_eq_card_stabilizer_nsmul_finsum_orbit χ Subtype.val, Pi.smul_apply,
    nsmul_eq_mul] at hind
  have hg0 : Subgroup.indClassFun H ((χ : G → k) ∘ H.subtype) g = 0 := by
    classical
    let _ : H.Normal := .of_commutator_le G hH; rw [Subgroup.indClassFun_apply]
    refine Finset.sum_eq_zero fun t _ ↦ dite_eq_right fun hmem ↦ hg ?_
    simpa [mul_assoc] using (inferInstance : H.Normal).conj_mem _ hmem (Quotient.out t)
  rw [hg0] at hind
  exact (mul_eq_zero.mp hind.symm).resolve_left (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

/-- Over an algebraically closed field of characteristic zero, if `ξ` is an irreducible constituent
of `(χ : G → k) ∘ H.subtype` with multiplicity `e` given by the normalized character pairing on `H`,
then `0 < e` and `e` times the `quotientIrr k hH`-orbit sum of `χ` equals `Ind_H^G ξ`. -/
theorem nsmul_finsum_orbit_eq_indClassFun_of_pairing_eq {H : Subgroup G} (hH : commutator G ≤ H)
    (χ : irreducibleCharacters k G) {ξ : H → k}
    (hξ : IsIrreducibleConstituent k ξ ((χ : G → k) ∘ H.subtype)) {e : ℕ}
    (he : (Nat.card H : k)⁻¹ * (∑ᶠ s : H, (χ : G → k) s * ξ s⁻¹) = (e : k)) :
    0 < e ∧ e • (∑ᶠ ψ ∈ MulAction.orbit (quotientIrr k hH) χ, (ψ : G → k)) =
      Subgroup.indClassFun H ξ := by
  classical
  let _ : H.Normal := .of_commutator_le G hH; let _ : Fintype G := Fintype.ofFinite G
  have hG_unit : IsUnit (Nat.card G : k) := Ne.isUnit (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Invertible (Nat.card G : k) := hG_unit.invertible
  let _ : Invertible (Nat.card H : k) := (isUnit_natCard_subgroup H hG_unit).invertible
  have he_pos : 0 < e :=
    Nat.pos_of_ne_zero fun h0 ↦ (isIrreducibleConstituent_iff.mp hξ).2 (by simpa [h0] using he)
  refine ⟨he_pos, ?_⟩
  obtain ⟨_, ρ, _, hχ_eq⟩ := mem_irreducibleCharacters_iff.mp χ.2; let W : FDRep k G := FDRep.of ρ
  have hW_char : W.character = (χ : G → k) := (FDRep.character_of ρ).trans hχ_eq
  have hresW_apply (s : H) : (H.resFDRep W).character s = (χ : G → k) s :=
    (W.character_actionRes H.subtype s).trans (congrFun hW_char s)
  have hresW_char : (H.resFDRep W).character = (χ : G → k) ∘ H.subtype := funext hresW_apply
  obtain ⟨_, σ, hσ, hξ_eq⟩ := mem_irreducibleCharacters_iff.mp hξ.mem_irreducibleCharacters
  let U : FDRep k H := FDRep.of σ; have : Simple U := (FDRep.simple_iff_isIrreducible U).mpr hσ
  have hU_char : U.character = ξ := (FDRep.character_of σ).trans hξ_eq
  have he_finrank : Module.finrank k (U ⟶ H.resFDRep W) = e := by
    have hpair := ClassFunction.characterPairing_ofFDRep_eq_finrank (H.resFDRep W) U
    rw [ClassFunction.characterPairing_ofFDRep] at hpair; rw [finsum_eq_sum_of_fintype] at he
    exact Nat.cast_injective (hpair.symm.trans (by simpa only [hresW_apply, hU_char] using he))
  let V : Fin (Nat.card (ConjClasses G)) → FDRep k G :=
    fun i ↦ FDRep.of (irreducibleRepresentation k i)
  have hV_simple (i : Fin (Nat.card (ConjClasses G))) : Simple (V i) := by
    rw [FDRep.simple_iff_isIrreducible]
    change (irreducibleRepresentation k i).IsIrreducible; infer_instance
  let c : Fin (Nat.card (ConjClasses G)) → ℕ := fun i ↦
    Module.finrank k (Representation.IntertwiningMap (indFDRep U).ρ (irreducibleRepresentation k i))
  have hc_orbit (i : Fin (Nat.card (ConjClasses G)))
      (hi : finEquivIrreducibleCharacters k G i ∈ MulAction.orbit (quotientIrr k hH) χ) :
      c i = e := by
    obtain ⟨lam, hlam⟩ := MulAction.mem_orbit_iff.mp hi
    have hVi_res : (V i).character ∘ H.subtype = (H.resFDRep W).character := by
      have hVi_char : (V i).character = ((lam • χ : irreducibleCharacters k G) : G → k) := by
        rw [FDRep.character_of, character_irreducibleRepresentation,
          ← coe_finEquivIrreducibleCharacters_apply, ← hlam]
      rw [hVi_char, coe_smul_irreducibleCharacters_comp_subtype, hresW_char]
    have hcf_eq : ClassFunction.ofFDRep (H.resFDRep (V i)) =
        ClassFunction.ofFDRep (H.resFDRep W) := by
      ext s; simpa [ClassFunction.ofFDRep_apply] using congrFun hVi_res s
    apply Nat.cast_injective (R := k); dsimp only [c]
    rw [finrank_intertwiningMap_irreducible_eq_hom (indFDRep U) i,
      ← ClassFunction.characterPairing_ofFDRep_eq_finrank,
      characterPairing_indFDRep hG_unit U (V i), hcf_eq, ClassFunction.characterPairing_symm,
      ClassFunction.characterPairing_ofFDRep_eq_finrank, he_finrank]
  have hs_fin : (MulAction.orbit (quotientIrr k hH) χ).Finite :=
    Set.finite_range (fun lam : quotientIrr k hH ↦ lam • χ)
  have hc_not_orbit (i : Fin (Nat.card (ConjClasses G)))
      (hi : finEquivIrreducibleCharacters k G i ∉ MulAction.orbit (quotientIrr k hH) χ) :
      c i = 0 := by
    by_contra hci; dsimp only [c] at hci
    rw [finrank_intertwiningMap_irreducible_eq_hom (indFDRep U) i,
      ← FDRep.finrank_hom_resFDRep] at hci
    obtain ⟨gHom, hgHom⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero hci)
    obtain ⟨fHom, hfHom⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (he_finrank.symm ▸ he_pos)
    have hcomp_ne : gHom ≫ fHom ≠ 0 := fun h0 ↦ hgHom <| Action.Hom.ext <| FGModuleCat.hom_ext <|
      LinearMap.ext fun x ↦ injective_of_ne_zero_simple hfHom <|
        (congrArg (fun h : H.resFDRep (V i) ⟶ H.resFDRep W ↦ h.hom.hom.hom x) h0).trans
          (map_zero (homToIntertwining fHom).toLinearMap).symm
    have hHomPos : 0 < Module.finrank k (V i ⟶ indFDRep (H.resFDRep W)) := by
      rw [← FDRep.finrank_hom_resFDRep]
      exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨gHom ≫ fHom, hcomp_ne⟩
    have hs_orb := (Subgroup.indClassFun_ofFDRep_character H (H.resFDRep W)).symm.trans
      (hresW_char ▸ indClassFun_res_eq_finsum_smul hH χ)
    rw [finsum_smul_eq_card_stabilizer_nsmul_finsum_orbit χ Subtype.val,
      finsum_mem_eq_finite_toFinset_sum _ hs_fin] at hs_orb
    let s := Nat.card (MulAction.stabilizer (quotientIrr k hH) χ)
    have hOrbExp : (indFDRep (H.resFDRep W)).character = ∑ θ : hs_fin.toFinset,
        s • (V ((finEquivIrreducibleCharacters k G).symm θ.1)).character := by
      rw [hs_orb, Finset.smul_sum, ← Finset.sum_coe_sort hs_fin.toFinset]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      congr 1; rw [FDRep.character_of, character_irreducibleRepresentation,
        ← coe_finEquivIrreducibleCharacters_apply, Equiv.apply_symm_apply]
    have hHomOrb : Module.finrank k (V i ⟶ indFDRep (H.resFDRep W)) = 0 := by
      rw [FDRep.finrank_hom_eq_sum_of_character_eq (V i) hOrbExp]
      refine Finset.sum_eq_zero fun θ _ ↦ ?_
      have hpair0 := ClassFunction.characterPairing_ofFDRep_orthonormal
        (V ((finEquivIrreducibleCharacters k G).symm θ.1)) (V i)
      rw [ClassFunction.characterPairing_ofFDRep_eq_finrank] at hpair0
      have hnotIso : ¬ Nonempty (V ((finEquivIrreducibleCharacters k G).symm θ.1) ≅ V i) := by
        rintro ⟨eIso⟩; apply hi
        have heq : i = (finEquivIrreducibleCharacters k G).symm θ.1 :=
          irreducibleCharacter_injective (G := G) k <| by
            rw [← character_irreducibleRepresentation, ← character_irreducibleRepresentation,
              ← FDRep.character_of, ← FDRep.character_of]
            exact (FDRep.char_iso eIso).symm
        rw [heq, Equiv.apply_symm_apply]; exact hs_fin.mem_toFinset.mp θ.2
      rw [ite_eq_right hnotIso] at hpair0; rw [Nat.cast_eq_zero.mp hpair0, mul_zero]
    exact hHomPos.ne' hHomOrb
  rw [← hU_char, Subgroup.indClassFun_ofFDRep_character,
    character_eq_sum_nsmul_irreducibleCharacter (indFDRep U),
    finsum_mem_eq_finite_toFinset_sum _ hs_fin, Finset.smul_sum]
  let S_idx := Finset.univ.filter fun i ↦ finEquivIrreducibleCharacters k G i ∈ hs_fin.toFinset
  have hfilter : (∑ i : Fin (Nat.card (ConjClasses G)), c i • irreducibleCharacter k i) =
      ∑ i ∈ S_idx, e • irreducibleCharacter k i := by
    rw [← Finset.sum_subset (Finset.subset_univ S_idx) fun i _ hi ↦ by
      have hnot : finEquivIrreducibleCharacters k G i ∉ MulAction.orbit (quotientIrr k hH) χ :=
        fun hm ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hs_fin.mem_toFinset.mpr hm⟩)
      change c i • irreducibleCharacter k i = 0; rw [hc_not_orbit i hnot, zero_smul]]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [hc_orbit i (hs_fin.mem_toFinset.mp (Finset.mem_filter.mp hi).2)]
  rw [hfilter]
  refine Finset.sum_bij (fun ψ _ ↦ (finEquivIrreducibleCharacters k G).symm ψ)
    (fun ψ hψ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hψ⟩)
    (fun _ _ _ _ h ↦ (finEquivIrreducibleCharacters k G).symm.injective h)
    (fun i hi ↦ ⟨finEquivIrreducibleCharacters k G i, (Finset.mem_filter.mp hi).2,
      (finEquivIrreducibleCharacters k G).symm_apply_apply i⟩)
    fun ψ _ ↦ ?_
  rw [← coe_finEquivIrreducibleCharacters_apply, Equiv.apply_symm_apply]

/-- Over an algebraically closed field of characteristic zero, for any irreducible constituent `ξ`
of `(χ : G → k) ∘ H.subtype`, some `e > 0` satisfies `e • ∑ᶠ ψ ∈ Orb_H(χ), ψ = Ind_H^G ξ`. -/
theorem exists_pos_nsmul_finsum_orbit_eq_indClassFun_of_isAlgClosed {H : Subgroup G}
    (hH : commutator G ≤ H) (χ : irreducibleCharacters k G) {ξ : H → k}
    (hξ : IsIrreducibleConstituent k ξ ((χ : G → k) ∘ H.subtype)) :
    ∃ e : ℕ, 0 < e ∧ e • (∑ᶠ ψ ∈ MulAction.orbit (quotientIrr k hH) χ, (ψ : G → k)) =
      Subgroup.indClassFun H ξ := by
  obtain ⟨_, ρ, _, hχ_eq⟩ := mem_irreducibleCharacters_iff.mp χ.2; let W : FDRep k G := FDRep.of ρ
  have hW_char : W.character = (χ : G → k) := (FDRep.character_of ρ).trans hχ_eq
  have hresW_apply (s : H) : (H.resFDRep W).character s = (χ : G → k) s :=
    (W.character_actionRes H.subtype s).trans (congrFun hW_char s)
  have hresW : (H.resFDRep W).character = (χ : G → k) ∘ H.subtype := funext hresW_apply
  obtain ⟨_, e, he_pos, he_eq⟩ :=
    (isIrreducibleConstituent_character_iff (H.resFDRep W)).mp (hresW.symm ▸ hξ)
  exact ⟨e, he_pos, (nsmul_finsum_orbit_eq_indClassFun_of_pairing_eq hH χ hξ
    (by simpa only [hresW_apply] using he_eq)).2⟩

end OrbitSumGeneral

section OrbitSumComplex

/-- Over `ℂ`, if `ξ` is an irreducible constituent of `(χ : G → ℂ) ∘ H.subtype` with multiplicity
`e` given by the normalized character pairing on `H`, then `0 < e` and
`e • ∑ᶠ ψ ∈ Orb_H(χ), ψ = Ind_H^G ξ`. -/
theorem nsmul_finsum_orbit_eq_indClassFun {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hH : commutator G ≤ H) (χ : irreducibleCharacters ℂ G) {ξ : H → ℂ}
    (hξ : IsIrreducibleConstituent ℂ ξ ((χ : G → ℂ) ∘ H.subtype)) {e : ℕ}
    (he : (Nat.card H : ℂ)⁻¹ * (∑ᶠ s : H, (χ : G → ℂ) s * ξ s⁻¹) = (e : ℂ)) :
    0 < e ∧ e • (∑ᶠ ψ ∈ MulAction.orbit (quotientIrr ℂ hH) χ, (ψ : G → ℂ)) =
      Subgroup.indClassFun H ξ := nsmul_finsum_orbit_eq_indClassFun_of_pairing_eq hH χ hξ he

/-- Over `ℂ`, for any irreducible constituent `ξ` of `(χ : G → ℂ) ∘ H.subtype`, some `e > 0`
satisfies `e • ∑ᶠ ψ ∈ Orb_H(χ), ψ = Ind_H^G ξ` (Isaacs, Problem 6.2). -/
theorem exists_pos_nsmul_finsum_orbit_eq_indClassFun {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hH : commutator G ≤ H) (χ : irreducibleCharacters ℂ G) {ξ : H → ℂ}
    (hξ : IsIrreducibleConstituent ℂ ξ ((χ : G → ℂ) ∘ H.subtype)) :
    ∃ e : ℕ, 0 < e ∧ e • (∑ᶠ ψ ∈ MulAction.orbit (quotientIrr ℂ hH) χ, (ψ : G → ℂ)) =
      Subgroup.indClassFun H ξ :=
  exists_pos_nsmul_finsum_orbit_eq_indClassFun_of_isAlgClosed hH χ hξ

/-- Over `ℂ`, the sum of the `quotientIrr ℂ hH`-orbit of `χ` vanishes outside `H`. -/
theorem finsum_orbit_eq_zero_of_notMem {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hH : commutator G ≤ H) (χ : irreducibleCharacters ℂ G) :
    ∀ g : G, g ∉ H → (∑ᶠ ψ ∈ MulAction.orbit (quotientIrr ℂ hH) χ, (ψ : G → ℂ)) g = 0 :=
  finsum_orbit_eq_zero_of_notMem_of_isAlgClosed hH χ

/-- Combined coordinate-free form of the orbit-sum induction formula and off-subgroup vanishing
over `ℂ` (Lemma 2.1). -/
theorem exists_pos_nsmul_finsum_orbit_eq_indClassFun_and_eq_zero_of_notMem
    {G : Type*} [Group G] [Finite G] {H : Subgroup G} (hH : commutator G ≤ H)
    (χ : irreducibleCharacters ℂ G) {ξ : H → ℂ}
    (hξ : IsIrreducibleConstituent ℂ ξ ((χ : G → ℂ) ∘ H.subtype)) :
    (∃ e : ℕ, 0 < e ∧
      e • (∑ᶠ ψ ∈ MulAction.orbit (quotientIrr ℂ hH) χ, (ψ : G → ℂ)) =
        Subgroup.indClassFun H ξ) ∧
    (∀ g : G, g ∉ H →
      (∑ᶠ ψ ∈ MulAction.orbit (quotientIrr ℂ hH) χ, (ψ : G → ℂ)) g = 0) :=
  ⟨exists_pos_nsmul_finsum_orbit_eq_indClassFun hH χ hξ,
    finsum_orbit_eq_zero_of_notMem hH χ⟩

/-- Indexed enumeration form of the orbit-sum induction formula over `ℂ`. -/
theorem exists_pos_nsmul_sum_orbit_eq_indClassFun {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hH : commutator G ≤ H) (χ : irreducibleCharacters ℂ G)
    {m : ℕ} (lam : Fin m → quotientIrr ℂ hH) (hinj : Function.Injective (fun i ↦ lam i • χ))
    (horb : Set.range (fun i ↦ lam i • χ) = MulAction.orbit (quotientIrr ℂ hH) χ)
    {ξ : H → ℂ} (hξ : IsIrreducibleConstituent ℂ ξ ((χ : G → ℂ) ∘ H.subtype)) :
    ∃ e : ℕ, 0 < e ∧ e • (∑ i : Fin m, ((lam i • χ : irreducibleCharacters ℂ G) : G → ℂ)) =
      Subgroup.indClassFun H ξ := by
  rw [sum_orbit_eq_finsum_orbit lam hinj horb Subtype.val]
  exact exists_pos_nsmul_finsum_orbit_eq_indClassFun hH χ hξ

/-- Indexed enumeration form of the off-subgroup vanishing of the `quotientIrr ℂ hH`-orbit sum. -/
theorem sum_orbit_eq_zero_of_notMem {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hH : commutator G ≤ H) (χ : irreducibleCharacters ℂ G)
    {m : ℕ} (lam : Fin m → quotientIrr ℂ hH) (hinj : Function.Injective (fun i ↦ lam i • χ))
    (horb : Set.range (fun i ↦ lam i • χ) = MulAction.orbit (quotientIrr ℂ hH) χ) :
    ∀ g : G, g ∉ H → (∑ i : Fin m, ((lam i • χ : irreducibleCharacters ℂ G) : G → ℂ)) g = 0 := by
  rw [sum_orbit_eq_finsum_orbit lam hinj horb Subtype.val]
  exact finsum_orbit_eq_zero_of_notMem hH χ

/-- Combined indexed enumeration form of the orbit-sum induction formula and off-subgroup
vanishing over `ℂ` (Lemma 2.1). -/
theorem exists_pos_nsmul_sum_orbit_eq_indClassFun_and_eq_zero_of_notMem
    {G : Type*} [Group G] [Finite G] {H : Subgroup G} (hH : commutator G ≤ H)
    (χ : irreducibleCharacters ℂ G) {m : ℕ} (lam : Fin m → quotientIrr ℂ hH)
    (hinj : Function.Injective (fun i ↦ lam i • χ))
    (horb : Set.range (fun i ↦ lam i • χ) = MulAction.orbit (quotientIrr ℂ hH) χ)
    {ξ : H → ℂ} (hξ : IsIrreducibleConstituent ℂ ξ ((χ : G → ℂ) ∘ H.subtype)) :
    (∃ e : ℕ, 0 < e ∧
      e • (∑ i : Fin m, ((lam i • χ : irreducibleCharacters ℂ G) : G → ℂ)) =
        Subgroup.indClassFun H ξ) ∧
    (∀ g : G, g ∉ H →
      (∑ i : Fin m, ((lam i • χ : irreducibleCharacters ℂ G) : G → ℂ)) g = 0) :=
  ⟨exists_pos_nsmul_sum_orbit_eq_indClassFun hH χ lam hinj horb hξ,
    sum_orbit_eq_zero_of_notMem hH χ lam hinj horb⟩

/-- Over `ℂ`, when `commutator G ≤ H` and `ξ ∈ irreducibleCharacters ℂ H`, the irreducible
constituents of `Subgroup.indClassFun H ξ` form a single `quotientIrr ℂ hH`-orbit. -/
theorem exists_orbit_eq_constituents_indClassFun {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hH : commutator G ≤ H) {ξ : H → ℂ} (hξ : ξ ∈ irreducibleCharacters ℂ H) :
    ∃ χ : irreducibleCharacters ℂ G,
      {ψ : G → ℂ | IsIrreducibleConstituent ℂ ψ (Subgroup.indClassFun H ξ)} =
        Subtype.val '' MulAction.orbit (quotientIrr ℂ hH) χ := by
  classical
  let _ : H.Normal := .of_commutator_le G hH; let _ : Fintype G := Fintype.ofFinite G
  have hG_unit : IsUnit (Nat.card G : ℂ) := Ne.isUnit (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Invertible (Nat.card G : ℂ) := hG_unit.invertible
  obtain ⟨_, σ, hσ, hξ_eq⟩ := mem_irreducibleCharacters_iff.mp hξ; let U : FDRep ℂ H := FDRep.of σ
  have hU_char : U.character = ξ := (FDRep.character_of σ).trans hξ_eq
  have : Simple U := (FDRep.simple_iff_isIrreducible U).mpr hσ; have : Nontrivial U := hσ.nontrivial
  have hIdxPos : 0 < H.index := Subgroup.index_eq_card H ▸ Nat.card_pos
  have : Nontrivial (indFDRep U) := Module.nontrivial_of_finrank_pos
    (by rw [finrank_indFDRep]; exact Nat.mul_pos hIdxPos Module.finrank_pos)
  obtain ⟨χ₀, hχ₀⟩ := exists_isIrreducibleConstituent_character (indFDRep U)
  let χ : irreducibleCharacters ℂ G := ⟨χ₀, hχ₀.mem_irreducibleCharacters⟩
  obtain ⟨_, ρ, _, hχ_eq⟩ := mem_irreducibleCharacters_iff.mp χ.2; let W : FDRep ℂ G := FDRep.of ρ
  have hW_char : W.character = (χ : G → ℂ) := (FDRep.character_of ρ).trans hχ_eq
  have hξ_const : IsIrreducibleConstituent ℂ ξ ((χ : G → ℂ) ∘ H.subtype) := by
    rw [isIrreducibleConstituent_iff]; refine ⟨hξ, ?_⟩; rw [finsum_eq_sum_of_fintype]
    have hsymm : (Nat.card H : ℂ)⁻¹ * ∑ s : H, ((χ : G → ℂ) ∘ H.subtype) s * ξ s⁻¹ =
        (Nat.card G : ℂ)⁻¹ * ∑ g : G, (indFDRep U).character g * W.character g⁻¹ := by
      have h1 := ClassFunction.characterPairing_symm
        (ClassFunction.ofFDRep (H.resFDRep W)) (ClassFunction.ofFDRep U)
      rw [ClassFunction.characterPairing_ofFDRep, ClassFunction.characterPairing_ofFDRep] at h1
      have hresW : ∀ s : H, (H.resFDRep W).character s = (χ : G → ℂ) s := fun s ↦
        (W.character_actionRes H.subtype s).trans (congrFun hW_char s)
      have h2 := frobenius_reciprocity hG_unit U W
      simp only [Function.comp_apply, Subgroup.coe_subtype, Subgroup.coe_inv, hresW,
        hU_char] at h1 ⊢
      simp only [hU_char, hW_char] at h2 ⊢; exact h1.trans h2.symm
    rw [hsymm]; have hχ₀' := (isIrreducibleConstituent_iff.mp hχ₀).2
    rw [finsum_eq_sum_of_fintype] at hχ₀'; simpa only [hW_char] using hχ₀'
  obtain ⟨e, he_pos, horb_eq⟩ := exists_pos_nsmul_finsum_orbit_eq_indClassFun hH χ hξ_const
  have hs_fin : (MulAction.orbit (quotientIrr ℂ hH) χ).Finite :=
    Set.finite_range (fun lam : quotientIrr ℂ hH ↦ lam • χ)
  have hsum_const : irreducibleConstituents ℂ (∑ θ ∈ hs_fin.toFinset, (θ : G → ℂ)) =
      Subtype.val '' MulAction.orbit (quotientIrr ℂ hH) χ := by
    rw [irreducibleConstituents_sum_of_exists_fdRep hs_fin.toFinset Subtype.val fun θ _ ↦ by
      obtain ⟨_, τ, _, hτ⟩ := mem_irreducibleCharacters_iff.mp θ.2
      exact ⟨FDRep.of τ, ((FDRep.character_of τ).trans hτ).symm⟩]
    ext ψ; simp only [Set.mem_iUnion, exists_prop, hs_fin.mem_toFinset, Set.mem_image]
    exact ⟨fun ⟨θ, hθ, hm⟩ ↦
        ⟨θ, hθ, ((irreducibleConstituents_eq_singleton_of_mem θ.2) ▸ hm).symm⟩,
      fun ⟨θ, hθ, hψ⟩ ↦ ⟨θ, hθ,
        hψ ▸ ((irreducibleConstituents_eq_singleton_of_mem θ.2).symm ▸ Set.mem_singleton _)⟩⟩
  refine ⟨χ, ?_⟩; rw [← hsum_const, ← horb_eq, finsum_mem_eq_finite_toFinset_sum _ hs_fin]; ext ψ
  rw [Set.mem_ofPred_eq, isIrreducibleConstituent_iff_mem_irreducibleConstituents,
    mem_irreducibleConstituents_iff, mem_irreducibleConstituents_iff]
  refine and_congr_right fun _ ↦ ?_
  have hscale : (Nat.card G : ℂ)⁻¹ * ∑ g : G,
      (e • ∑ θ ∈ hs_fin.toFinset, (θ : G → ℂ)) g * ψ g⁻¹ =
      (e : ℂ) * ((Nat.card G : ℂ)⁻¹ * ∑ g : G,
        (∑ θ ∈ hs_fin.toFinset, (θ : G → ℂ)) g * ψ g⁻¹) := by
    simp only [Pi.smul_apply, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring
  rw [hscale]; exact mul_ne_zero_iff_left (Nat.cast_ne_zero.mpr he_pos.ne')

/-- `[Fintype G]` form of `Papers.arxiv_2305_18574.exists_orbit_eq_constituents_indClassFun`
phrased on `TauCeti.irreducibleConstituents ℂ (Subgroup.indClassFun H ξ)`. -/
theorem exists_orbit_eq_irreducibleConstituents_indClassFun {G : Type*} [Group G] [Fintype G]
    {H : Subgroup G} (hH : commutator G ≤ H) {ξ : H → ℂ} (hξ : ξ ∈ irreducibleCharacters ℂ H) :
    ∃ χ : irreducibleCharacters ℂ G,
      irreducibleConstituents ℂ (Subgroup.indClassFun H ξ) =
        Subtype.val '' MulAction.orbit (quotientIrr ℂ hH) χ := by
  obtain ⟨χ, hχ⟩ := exists_orbit_eq_constituents_indClassFun hH hξ
  refine ⟨χ, ?_⟩; rw [← hχ]; ext ψ
  exact isIrreducibleConstituent_iff_mem_irreducibleConstituents.symm

/-- Subtype form of `Papers.arxiv_2305_18574.exists_orbit_eq_constituents_indClassFun` on
`irreducibleCharacters ℂ G` (Corollary 2.2). -/
theorem exists_orbit_eq_irreducibleCharacters_constituents_indClassFun
    {G : Type*} [Group G] [Finite G] {H : Subgroup G} (hH : commutator G ≤ H)
    {ξ : H → ℂ} (hξ : ξ ∈ irreducibleCharacters ℂ H) :
    ∃ χ : irreducibleCharacters ℂ G,
      {ψ : irreducibleCharacters ℂ G |
        IsIrreducibleConstituent ℂ (ψ : G → ℂ) (Subgroup.indClassFun H ξ)} =
        MulAction.orbit (quotientIrr ℂ hH) χ := by
  obtain ⟨χ, hχ⟩ := exists_orbit_eq_constituents_indClassFun hH hξ
  refine ⟨χ, Set.ext fun ψ ↦ ?_⟩
  have hmem := Set.ext_iff.mp hχ (ψ : G → ℂ)
  rw [Set.mem_ofPred_eq, Set.mem_image] at hmem
  rw [Set.mem_ofPred_eq, hmem]
  exact ⟨fun ⟨θ, hθ, heq⟩ ↦ Subtype.ext heq ▸ hθ, fun hψ ↦ ⟨ψ, hψ, rfl⟩⟩

end OrbitSumComplex

/-! ### 2. Vanishing-Off Subgroup Product Criterion and Semiregularity -/

section VanishingOff

private def inflateUnitsHom {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [Group G]
    {H : Subgroup G} {hH : commutator G ≤ H} (lam : quotientIrr k hH) : G →* kˣ where
  toFun g := Units.mk0 (lam.1 (QuotientGroup.mk g)) (quotientIrr_apply_ne_zero lam _)
  map_one' := Units.ext (quotientIrr_apply_mk_one lam)
  map_mul' g₁ g₂ := Units.ext (quotientIrr_apply_mk_mul lam g₁ g₂)

@[simp] private theorem coe_inflateUnitsHom_apply {k : Type u} {G : Type v} [Field k]
    [IsAlgClosed k] [Group G] {H : Subgroup G} {hH : commutator G ≤ H}
    (lam : quotientIrr k hH) (g : G) :
    ((inflateUnitsHom lam g : kˣ) : k) = lam.1 (QuotientGroup.mk g) := rfl

/-- When `commutator G ≤ H`, `(H : Set G) * (vanishingOffSubgroup f : Set G) = Set.univ` holds if
and only if `H ⊔ vanishingOffSubgroup f = ⊤`. -/
theorem mul_coe_vanishingOffSubgroup_eq_univ_iff {G : Type*} [Group G] {H : Subgroup G}
    (hH : commutator G ≤ H) (f : G → ℂ) :
    (H : Set G) * (vanishingOffSubgroup f : Set G) = Set.univ ↔
      H ⊔ vanishingOffSubgroup f = ⊤ := by
  let _ : H.Normal := .of_commutator_le G hH; rw [← Subgroup.normal_mul, Subgroup.coe_eq_univ]

/-- Over `ℂ`, if `H ⊔ vanishingOffSubgroup (χ : G → ℂ) = ⊤`, then
`MulAction.stabilizer (quotientIrr ℂ hH) χ = ⊥`. -/
theorem stabilizer_eq_bot_of_sup_vanishingOffSubgroup_eq_top
    {G : Type*} [Group G] {H : Subgroup G} (hH : commutator G ≤ H)
    (χ : irreducibleCharacters ℂ G) (hsup : H ⊔ vanishingOffSubgroup (χ : G → ℂ) = ⊤) :
    MulAction.stabilizer (quotientIrr ℂ hH) χ = ⊥ := by
  rw [eq_bot_iff]; intro lam hlam; rw [MulAction.mem_stabilizer_iff] at hlam
  rw [Subgroup.mem_bot, ← inflate_quotientIrr_eq_one_iff]
  let K : Subgroup G := (inflateUnitsHom lam).ker
  have hHK : H ≤ K := fun g hg ↦ MonoidHom.mem_ker.mpr <| Units.ext <| by
    simpa using quotientIrr_apply_mk_of_mem lam hg
  have hVK : vanishingOffSubgroup (χ : G → ℂ) ≤ K := by
    rw [vanishingOffSubgroup_def, Subgroup.closure_le]; intro x hx; rw [Set.mem_ofPred_eq] at hx
    have hfix : lam.1 (QuotientGroup.mk x) * (χ : G → ℂ) x = 1 * (χ : G → ℂ) x := by
      simpa using congrFun (congrArg Subtype.val hlam) x
    exact MonoidHom.mem_ker.mpr <| Units.ext <| by simpa using mul_right_cancel₀ hx hfix
  have htop : K = ⊤ := top_unique (hsup ▸ sup_le hHK hVK)
  funext g
  have hg1 := congrArg Units.val (MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top g))
  rwa [coe_inflateUnitsHom_apply, Units.val_one] at hg1

private theorem isIrreducible_comp_of_le {G : Type v} [Group G] {H K : Subgroup G} (hle : H ≤ K)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (hH : Representation.IsIrreducible (ρ.comp H.subtype : Representation ℂ H V)) :
    Representation.IsIrreducible (ρ.comp K.subtype : Representation ℂ K V) := by
  let ρH : Representation ℂ H V := ρ.comp H.subtype
  let ρK : Representation ℂ K V := ρ.comp K.subtype
  have : Nontrivial V := hH.nontrivial
  refine { exists_pair_ne := ?_, eq_bot_or_eq_top := fun S ↦ ?_ }
  · obtain ⟨v, hv⟩ := exists_ne (0 : V); refine ⟨⊥, ⊤, fun hbt ↦ hv ?_⟩
    have hv' : v ∈ (⊤ : Subrepresentation ρK).toSubmodule := by
      rw [Subrepresentation.toSubmodule_top]; exact Submodule.mem_top
    rwa [← hbt, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hv'
  · let S' : Subrepresentation ρH :=
      ⟨S.toSubmodule, fun s _ hv ↦ S.apply_mem_toSubmodule ⟨s.1, hle s.2⟩ hv⟩
    rcases hH.eq_bot_or_eq_top S' with hS | hS
    · exact Or.inl (Subrepresentation.toSubmodule_injective
        (by simpa [S'] using congrArg Subrepresentation.toSubmodule hS))
    · exact Or.inr (Subrepresentation.toSubmodule_injective
        (by simpa [S'] using congrArg Subrepresentation.toSubmodule hS))

/-- Over `ℂ`, `H ⊔ vanishingOffSubgroup (χ : G → ℂ) = ⊤` holds if and only if
`(χ : G → ℂ) ∘ H.subtype ∈ irreducibleCharacters ℂ H`. -/
theorem sup_vanishingOffSubgroup_eq_top_iff_res_mem_irreducibleCharacters
    {G : Type*} [Group G] [Finite G] {H : Subgroup G} (hH : commutator G ≤ H)
    (χ : irreducibleCharacters ℂ G) :
    H ⊔ vanishingOffSubgroup (χ : G → ℂ) = ⊤ ↔
      ((χ : G → ℂ) ∘ H.subtype) ∈ irreducibleCharacters ℂ H := by
  classical
  let _ : H.Normal := .of_commutator_le G hH
  obtain ⟨n, ρ, hρ, hχ_eq⟩ := mem_irreducibleCharacters_iff.mp χ.2; let W : FDRep ℂ G := FDRep.of ρ
  have hW_char : W.character = (χ : G → ℂ) := (FDRep.character_of ρ).trans hχ_eq
  have hresW_apply (s : H) : (H.resFDRep W).character s = (χ : G → ℂ) s :=
    (W.character_actionRes H.subtype s).trans (congrFun hW_char s)
  have hresW : (H.resFDRep W).character = (χ : G → ℂ) ∘ H.subtype := funext hresW_apply
  constructor
  · intro hsup; let _ : Fintype H := Fintype.ofFinite H
    let _ : Invertible (Nat.card H : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    have hcard_stab : Nat.card (MulAction.stabilizer (quotientIrr ℂ hH) χ) = 1 :=
      (stabilizer_eq_bot_of_sup_vanishingOffSubgroup_eq_top hH χ hsup) ▸ Subgroup.card_bot
    obtain ⟨ξ, hξ⟩ := exists_isIrreducibleConstituent_comp_subtype H χ.2
    obtain ⟨_, e, he_pos, he_pair⟩ :=
      (isIrreducibleConstituent_character_iff (H.resFDRep W)).mp (hresW.symm ▸ hξ)
    have he_pair' : (Nat.card H : ℂ)⁻¹ * (∑ᶠ s : H, (χ : G → ℂ) s * ξ s⁻¹) = (e : ℂ) := by
      simpa only [hresW_apply] using he_pair
    have horb_ind := (nsmul_finsum_orbit_eq_indClassFun hH χ hξ he_pair').2
    have horb_sum : (∑ᶠ ψ ∈ MulAction.orbit (quotientIrr ℂ hH) χ, (ψ : G → ℂ)) =
        Subgroup.indClassFun H ((χ : G → ℂ) ∘ H.subtype) := by
      have h := finsum_smul_eq_card_stabilizer_nsmul_finsum_orbit
        (M := quotientIrr ℂ hH) χ Subtype.val
      rw [hcard_stab, one_smul] at h; exact h.symm.trans (indClassFun_res_eq_finsum_smul hH χ).symm
    obtain ⟨_, σ, hσ, hξ_eq⟩ := mem_irreducibleCharacters_iff.mp hξ.mem_irreducibleCharacters
    let U : FDRep ℂ H := FDRep.of σ; have : Simple U := (FDRep.simple_iff_isIrreducible U).mpr hσ
    have hU_char : U.character = ξ := (FDRep.character_of σ).trans hξ_eq
    have he_hom : Module.finrank ℂ (U ⟶ H.resFDRep W) = e := by
      have hp := ClassFunction.characterPairing_ofFDRep_eq_finrank (H.resFDRep W) U
      rw [ClassFunction.characterPairing_ofFDRep] at hp; rw [finsum_eq_sum_of_fintype] at he_pair'
      exact Nat.cast_injective (hp.symm.trans (by simpa only [hresW_apply, hU_char] using he_pair'))
    have hdeg_eq : e * H.index * Module.finrank ℂ W = H.index * Module.finrank ℂ U := by
      have hev := congrFun horb_ind 1
      rw [horb_sum, ← hresW, Subgroup.indClassFun_ofFDRep_character, ← hU_char,
        Subgroup.indClassFun_ofFDRep_character, Pi.smul_apply, nsmul_eq_mul, FDRep.char_one,
        FDRep.char_one, finrank_indFDRep, finrank_indFDRep] at hev
      have hres_rank : Module.finrank ℂ (H.resFDRep W) = Module.finrank ℂ W := rfl
      rw [hres_rank, ← Nat.cast_mul, ← mul_assoc] at hev; exact Nat.cast_injective hev
    have hIdxPos : 0 < H.index := Subgroup.index_eq_card H ▸ Nat.card_pos
    have hdeg_eq' : e * Module.finrank ℂ W = Module.finrank ℂ U :=
      Nat.eq_of_mul_eq_mul_left hIdxPos (by linarith)
    obtain ⟨fHom, hfHom⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (he_hom.symm ▸ he_pos)
    have hinj := injective_of_ne_zero_simple hfHom
    have hle : Module.finrank ℂ U ≤ Module.finrank ℂ (H.resFDRep W) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    have hres_rank : Module.finrank ℂ (H.resFDRep W) = Module.finrank ℂ W := rfl
    have hrank_eq : Module.finrank ℂ U = Module.finrank ℂ (H.resFDRep W) := by
      rw [hres_rank] at hle ⊢; nlinarith
    have hbij : Function.Bijective (homToIntertwining fHom).toLinearMap :=
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank_eq).mp hinj⟩
    let eIso : U ≅ H.resFDRep W := (LinearEquiv.ofBijective _ hbij).toFDRepIso fun s x ↦
      Representation.IntertwiningMap.isIntertwining _ _ (homToIntertwining fHom) s x
    rw [← hresW, ← FDRep.char_iso eIso, hU_char]; exact hξ.mem_irreducibleCharacters
  · intro hres_irr; by_contra hne_top
    let K : Subgroup G := H ⊔ vanishingOffSubgroup (χ : G → ℂ)
    have hK : commutator G ≤ K := hH.trans le_sup_left
    let _ : K.Normal := .of_commutator_le G hK; let _ : Fintype K := Fintype.ofFinite K
    let _ : Invertible (Nat.card K : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    have horb_K : MulAction.orbit (quotientIrr ℂ hK) χ = {χ} :=
      orbit_eq_singleton_of_vanishingOffSubgroup_le le_sup_right
    let AH : FDRep ℂ H := FDRep.of (ρ.comp H.subtype : Representation ℂ H (Fin n → ℂ))
    have hAH_char : AH.character = (χ : G → ℂ) ∘ H.subtype :=
      funext fun s ↦ by rw [FDRep.character_of]; exact congrFun hχ_eq s
    have hH_irr : Representation.IsIrreducible (ρ.comp H.subtype : Representation ℂ H _) := by
      obtain ⟨_, τ, hτ, hτ_eq⟩ := mem_irreducibleCharacters_iff.mp (hAH_char ▸ hres_irr)
      have : Simple (FDRep.of τ) := (FDRep.simple_iff_isIrreducible _).mpr hτ
      have hτ' : (FDRep.of τ).character = AH.character := (FDRep.character_of τ).trans hτ_eq
      have : Simple AH :=
        Simple.of_iso (FDRep.nonempty_iso_of_character_eq (FDRep.of τ) AH hτ').some.symm
      have hirr := FDRep.isIrreducible_of_simple AH; rwa [FDRep.of_ρ'] at hirr
    have hK_irr : Representation.IsIrreducible (ρ.comp K.subtype : Representation ℂ K _) :=
      isIrreducible_comp_of_le (H := H) (K := K) le_sup_left ρ hH_irr
    let UK : FDRep ℂ K := FDRep.of (ρ.comp K.subtype : Representation ℂ K _)
    have : Simple UK := (FDRep.simple_iff_isIrreducible UK).mpr (by rwa [FDRep.of_ρ'])
    have hUK_apply (s : K) : UK.character s = (χ : G → ℂ) s := by
      rw [FDRep.character_of]; exact congrFun hχ_eq s
    have hUK_char : UK.character = (χ : G → ℂ) ∘ K.subtype := funext hUK_apply
    have hξK_mem : UK.character ∈ irreducibleCharacters ℂ K :=
      FDRep.character_mem_irreducibleCharacters UK
    have hξK_const : IsIrreducibleConstituent ℂ UK.character ((χ : G → ℂ) ∘ K.subtype) := by
      rw [← hUK_char, isIrreducibleConstituent_iff_mem_irreducibleConstituents,
        irreducibleConstituents_eq_singleton_of_mem hξK_mem]; exact Set.mem_singleton UK.character
    have hpair1 : (Nat.card K : ℂ)⁻¹ *
        (∑ᶠ s : K, (χ : G → ℂ) s * UK.character s⁻¹) = ((1 : ℕ) : ℂ) := by
      rw [finsum_eq_sum_of_fintype]; obtain ⟨j, hj⟩ := exists_irreducibleCharacter_eq ℂ hξK_mem
      have horth := card_inv_mul_sum_characterTable_mul_characterTable_inv (k := ℂ) j j
      simp only [characterTable_apply, ↓reduceIte] at horth
      simpa only [← hUK_apply, hj, Nat.cast_one] using horth
    have hind1 := (nsmul_finsum_orbit_eq_indClassFun hK χ hξK_const hpair1).2
    rw [horb_K, finsum_mem_singleton, one_smul] at hind1; have hev := congrFun hind1 1
    rw [Subgroup.indClassFun_ofFDRep_character, ← hW_char] at hev
    change W.character 1 = (indFDRep UK).character 1 at hev
    rw [FDRep.char_one, FDRep.char_one, finrank_indFDRep] at hev
    have hUK_rank : Module.finrank ℂ UK = Module.finrank ℂ W := rfl; rw [hUK_rank] at hev
    have hrank_eq : Module.finrank ℂ W = K.index * Module.finrank ℂ W := Nat.cast_injective hev
    have : Nontrivial W := hρ.nontrivial; have hW_pos : 0 < Module.finrank ℂ W := Module.finrank_pos
    exact hne_top (Subgroup.index_eq_one.mp (by nlinarith))

/-- Pointwise-product form: `(H : Set G) * (vanishingOffSubgroup (χ : G → ℂ) : Set G) = Set.univ`
holds if and only if `(χ : G → ℂ) ∘ H.subtype ∈ irreducibleCharacters ℂ H`. -/
theorem mul_coe_vanishingOffSubgroup_eq_univ_iff_res_mem_irreducibleCharacters
    {G : Type*} [Group G] [Finite G] {H : Subgroup G} (hH : commutator G ≤ H)
    (χ : irreducibleCharacters ℂ G) :
    (H : Set G) * (vanishingOffSubgroup (χ : G → ℂ) : Set G) = Set.univ ↔
      ((χ : G → ℂ) ∘ H.subtype) ∈ irreducibleCharacters ℂ H :=
  (mul_coe_vanishingOffSubgroup_eq_univ_iff hH (χ : G → ℂ)).trans
    (sup_vanishingOffSubgroup_eq_top_iff_res_mem_irreducibleCharacters hH χ)

/-- Over `ℂ`, if `(χ : G → ℂ) ∘ H.subtype ∈ irreducibleCharacters ℂ H`, then
`MulAction.stabilizer (quotientIrr ℂ hH) χ = ⊥`. -/
theorem stabilizer_eq_bot_of_res_mem_irreducibleCharacters
    {G : Type*} [Group G] [Finite G] {H : Subgroup G} (hH : commutator G ≤ H)
    (χ : irreducibleCharacters ℂ G) (hres : ((χ : G → ℂ) ∘ H.subtype) ∈ irreducibleCharacters ℂ H) :
    MulAction.stabilizer (quotientIrr ℂ hH) χ = ⊥ :=
  stabilizer_eq_bot_of_sup_vanishingOffSubgroup_eq_top hH χ
    ((sup_vanishingOffSubgroup_eq_top_iff_res_mem_irreducibleCharacters hH χ).mpr hres)

/-- Inflated-character form of stabilizer triviality when `H ⊔ vanishingOffSubgroup χ = ⊤`. -/
theorem smul_eq_self_iff_inflate_eq_one_of_sup_vanishingOffSubgroup_eq_top
    {G : Type*} [Group G] {H : Subgroup G} (hH : commutator G ≤ H)
    (χ : irreducibleCharacters ℂ G) (hsup : H ⊔ vanishingOffSubgroup (χ : G → ℂ) = ⊤)
    (lam : quotientIrr ℂ hH) : lam • χ = χ ↔ (fun g : G ↦ lam.1 (QuotientGroup.mk g)) = 1 := by
  rw [← MulAction.mem_stabilizer_iff,
    stabilizer_eq_bot_of_sup_vanishingOffSubgroup_eq_top hH χ hsup, Subgroup.mem_bot,
    inflate_quotientIrr_eq_one_iff]

/-- Inflated-character form of stabilizer triviality when `(χ ∘ H.subtype) ∈ Irr_ℂ(H)`. -/
theorem smul_eq_self_iff_inflate_eq_one_of_res_mem_irreducibleCharacters
    {G : Type*} [Group G] [Finite G] {H : Subgroup G} (hH : commutator G ≤ H)
    (χ : irreducibleCharacters ℂ G) (hres : ((χ : G → ℂ) ∘ H.subtype) ∈ irreducibleCharacters ℂ H)
    (lam : quotientIrr ℂ hH) : lam • χ = χ ↔ (fun g : G ↦ lam.1 (QuotientGroup.mk g)) = 1 := by
  rw [← MulAction.mem_stabilizer_iff, stabilizer_eq_bot_of_res_mem_irreducibleCharacters hH χ hres,
    Subgroup.mem_bot, inflate_quotientIrr_eq_one_iff]

/-- Combined vanishing-off irreducibility criterion and stabilizer triviality over `ℂ`. -/
theorem sup_vanishingOffSubgroup_eq_top_iff_and_stabilizer_eq_bot
    {G : Type*} [Group G] [Finite G] {H : Subgroup G} (hH : commutator G ≤ H)
    (χ : irreducibleCharacters ℂ G) :
    (H ⊔ vanishingOffSubgroup (χ : G → ℂ) = ⊤ ↔
      ((χ : G → ℂ) ∘ H.subtype) ∈ irreducibleCharacters ℂ H) ∧
    ((H ⊔ vanishingOffSubgroup (χ : G → ℂ) = ⊤ ∨
        ((χ : G → ℂ) ∘ H.subtype) ∈ irreducibleCharacters ℂ H) →
      MulAction.stabilizer (quotientIrr ℂ hH) χ = ⊥) :=
  ⟨sup_vanishingOffSubgroup_eq_top_iff_res_mem_irreducibleCharacters hH χ,
    fun h ↦ h.elim (stabilizer_eq_bot_of_sup_vanishingOffSubgroup_eq_top hH χ)
      (stabilizer_eq_bot_of_res_mem_irreducibleCharacters hH χ)⟩

/-- Pointwise-product combined vanishing-off irreducibility criterion and stabilizer triviality
over `ℂ` (Theorem 2.3). -/
theorem mul_coe_vanishingOffSubgroup_eq_univ_iff_and_stabilizer_eq_bot
    {G : Type*} [Group G] [Finite G] {H : Subgroup G} (hH : commutator G ≤ H)
    (χ : irreducibleCharacters ℂ G) :
    ((H : Set G) * (vanishingOffSubgroup (χ : G → ℂ) : Set G) = Set.univ ↔
      ((χ : G → ℂ) ∘ H.subtype) ∈ irreducibleCharacters ℂ H) ∧
    (((H : Set G) * (vanishingOffSubgroup (χ : G → ℂ) : Set G) = Set.univ ∨
        ((χ : G → ℂ) ∘ H.subtype) ∈ irreducibleCharacters ℂ H) →
      MulAction.stabilizer (quotientIrr ℂ hH) χ = ⊥) :=
  ⟨mul_coe_vanishingOffSubgroup_eq_univ_iff_res_mem_irreducibleCharacters hH χ,
    fun h ↦ h.elim
      (fun hmul ↦ stabilizer_eq_bot_of_sup_vanishingOffSubgroup_eq_top hH χ
        ((mul_coe_vanishingOffSubgroup_eq_univ_iff hH (χ : G → ℂ)).mp hmul))
      (stabilizer_eq_bot_of_res_mem_irreducibleCharacters hH χ)⟩

end VanishingOff

end Papers.arxiv_2305_18574
