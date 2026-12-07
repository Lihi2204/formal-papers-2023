module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Koymans, Jesse Thorner, "Bounds for
   moments of $\ell$-torsion in class groups", arXiv:2309.07204v1,
   https://arxiv.org/abs/2309.07204v1, DOI: https://doi.org/10.1007/s00208-024-02839-3. Original
   paper copyright © 2023–2024 Peter Koymans, Jesse Thorner, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Chebotarev.ExtensionFamily
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import PaperLib.NumberTheory.NumberField.RootDiscriminant
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.NumberTheory.NumberField.Discriminant.FixedField
import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup

/-!
# Dihedral Galois Closures and Discriminant Factorizations

This module establishes the group-theoretic, ramification, and discriminant prerequisites for
the dihedral field-counting corollary (Corollary 1.2) of Koymans and Thorner, *Bounds for
moments of $\ell$-torsion in class groups* (`TorsionV7.tex`,
lines 268–283), following Klüners (2006):

1. **Permutation representations and subgroup lattice of $D_p$ (`p` odd prime)**:
   - `Papers.arxiv_2309_07204.dihedralPermSubgroup p` realizes $D_p \le S_p$ via the faithful
     transitive action of `DihedralGroup p` on `ZMod p ≃ Fin p`.
   - `Papers.arxiv_2309_07204.dihedralRegularSubgroup p` realizes $D_p(2p) \le S_{2p}$ via the
     left regular action of `DihedralGroup p` on itself.
   - Uniqueness of the index-2 rotation subgroup, classification of order-2 reflection subgroups,
     and absence of nontrivial normal $q$-subgroups for $q \ne p$.
2. **Discriminant factorization for Galois $D_p$-extensions**:
   For a Galois $D_p$-extension $L / \mathbb{Q}$ (`p` odd prime), quadratic fixed field $F$, and
   degree-$p$ fixed field $K$,
   $$|d_L| = |d_F| \cdot |d_K|^2,$$
   proved prime-by-prime (including wild ramification at $2$ and $p$) via the double-coset
   relative discriminant formula `TauCeti.NumberField.multiplicity_relDiscr_fixedField_eq_sum`.

## Main declarations

- `Papers.arxiv_2309_07204.dihedralPermSubgroup`,
  `Papers.arxiv_2309_07204.dihedralRegularSubgroup`,
  `Papers.arxiv_2309_07204.isPretransitive_dihedralPermSubgroup`,
  `Papers.arxiv_2309_07204.isPretransitive_dihedralRegularSubgroup`,
  `Papers.arxiv_2309_07204.dihedralGroupMulEquivPerm`,
  `Papers.arxiv_2309_07204.dihedralGroupMulEquivRegular`,
  `Papers.arxiv_2309_07204.dihedralPermSubgroup_three_eq_top`.
- `Papers.arxiv_2309_07204.eq_dihedralRotations_of_index_two`,
  `Papers.arxiv_2309_07204.ncard_subgroup_card_eq_two_le`,
  `Papers.arxiv_2309_07204.eq_bot_of_normal_isPGroup_of_ne`.
- `Papers.arxiv_2309_07204.natAbs_discr_eq_mul_sq_of_dihedral`.

## Source correspondence

- `TorsionV7.tex`, Section 1, lines 268–283 (Corollary 1.2,
  citing Klüners [Kluners], *J. Théor. Nombres Bordeaux*, 2006).

## Formalization notes

None.
-/

public section

open IntermediateField IsDedekindDomain Module NumberField TauCeti
open scoped NumberField Pointwise

namespace Papers.arxiv_2309_07204

/-! ### 1. Dihedral Permutation Groups and Subgroup Classification -/

section DihedralGroupAction

private def dihedralZModPermHom (p : ℕ) : DihedralGroup p →* Equiv.Perm (ZMod p) where
  toFun g := match g with
    | DihedralGroup.r i => Equiv.subRight i
    | DihedralGroup.sr i => Equiv.subLeft i
  map_one' := by
    ext x
    change x - 0 = x
    ring
  map_mul' g₁ g₂ := by
    ext x
    cases g₁ with
    | r i => cases g₂ with
      | r j => change x - (i + j) = (x - j) - i; ring
      | sr j => change (j - i) - x = (j - x) - i; ring
    | sr i => cases g₂ with
      | r j => change (i + j) - x = i - (x - j); ring
      | sr j => change x - (j - i) = i - (j - x); ring

private lemma dihedralZModPermHom_r (p : ℕ) (i x : ZMod p) :
    dihedralZModPermHom p (DihedralGroup.r i) x = x - i := rfl

private lemma dihedralZModPermHom_sr (p : ℕ) (i x : ZMod p) :
    dihedralZModPermHom p (DihedralGroup.sr i) x = i - x := rfl

private lemma dihedralZModPermHom_injective {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Function.Injective (dihedralZModPermHom p) := by
  intro g₁ g₂ h
  suffices h1 : g₁⁻¹ * g₂ = 1 from eq_of_inv_mul_eq_one h1
  have hmap1 : dihedralZModPermHom p (g₁⁻¹ * g₂) = 1 := by
    rw [map_mul, map_inv, h, inv_mul_cancel]
  have hfix : ∀ x : ZMod p, dihedralZModPermHom p (g₁⁻¹ * g₂) x = x := fun x ↦ by
    rw [hmap1, Equiv.Perm.one_apply]
  cases hg : g₁⁻¹ * g₂ with
  | r i =>
    have h0 := hfix 0
    rw [hg, dihedralZModPermHom_r, zero_sub, neg_eq_zero] at h0
    subst h0; rfl
  | sr i =>
    have h0 := hfix 0
    rw [hg, dihedralZModPermHom_sr, sub_zero] at h0
    have h1 := hfix 1
    rw [hg, dihedralZModPermHom_sr, h0, zero_sub] at h1
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      calc ((2 : ℕ) : ZMod p) = 1 - (-1 : ZMod p) := by norm_num
        _ = 1 - 1 := by rw [h1]
        _ = 0 := sub_self 1
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hpeq : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one
    exact absurd hpeq hp2

/-- Canonical bijection `ZMod p ≃ Fin p` for `[NeZero p]`. -/
def zmodEquivFin (p : ℕ) [NeZero p] : ZMod p ≃ Fin p where
  toFun x := ⟨x.val, ZMod.val_lt x⟩
  invFun i := (i : ZMod p)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv i := by ext; exact ZMod.val_natCast_of_lt i.2

/-- The standard degree-`p` permutation subgroup `D_p ≤ S_p` acting on `Fin p` via `ZMod p`. -/
def dihedralPermSubgroup (p : ℕ) [NeZero p] : Subgroup (Equiv.Perm (Fin p)) :=
  ((zmodEquivFin p).permCongrHom.toMonoidHom.comp (dihedralZModPermHom p)).range

/-- `dihedralPermSubgroup p` acts pretransitively on `Fin p`. -/
theorem isPretransitive_dihedralPermSubgroup (p : ℕ) [NeZero p] :
    MulAction.IsPretransitive (dihedralPermSubgroup p) (Fin p) := by
  refine ⟨fun a b ↦ ?_⟩
  let ia : ZMod p := (zmodEquivFin p).symm a
  let ib : ZMod p := (zmodEquivFin p).symm b
  let g : DihedralGroup p := DihedralGroup.r (ia - ib)
  let f : Equiv.Perm (Fin p) := (zmodEquivFin p).permCongrHom (dihedralZModPermHom p g)
  refine ⟨⟨f, by rw [dihedralPermSubgroup]; exact ⟨g, rfl⟩⟩, ?_⟩
  change f a = b
  dsimp only [f]
  rw [Equiv.permCongrHom_coe, Equiv.permCongr_apply]
  change zmodEquivFin p (dihedralZModPermHom p g ia) = b
  have hsmul : dihedralZModPermHom p g ia = ib := by
    dsimp only [g]
    rw [dihedralZModPermHom_r]
    ring
  rw [hsmul]
  exact (zmodEquivFin p).apply_symm_apply b

/-- For an odd prime `p`, `DihedralGroup p` is isomorphic to `dihedralPermSubgroup p`. -/
noncomputable def dihedralGroupMulEquivPerm {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) :
    DihedralGroup p ≃* dihedralPermSubgroup p := by
  let hom := (zmodEquivFin p).permCongrHom.toMonoidHom.comp (dihedralZModPermHom p)
  have hinj : Function.Injective hom :=
    (zmodEquivFin p).permCongrHom.injective.comp (dihedralZModPermHom_injective hp hp2)
  have heq : hom.range = dihedralPermSubgroup p := by rw [dihedralPermSubgroup]
  exact (MulEquiv.ofBijective hom.rangeRestrict
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), hom.rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr heq)

/-- When `p = 3`, `dihedralPermSubgroup 3 = ⊤` (since `D_3 = S_3`). -/
theorem dihedralPermSubgroup_three_eq_top : dihedralPermSubgroup 3 = ⊤ := by
  have hcard : Nat.card (dihedralPermSubgroup 3) = 6 := by
    rw [← Nat.card_congr (dihedralGroupMulEquivPerm (p := 3) (by decide) (by decide)).toEquiv,
      DihedralGroup.nat_card]
  have htop : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  exact Subgroup.eq_top_of_card_eq _ (hcard.trans htop.symm)

/-- Fixed bijection `DihedralGroup p ≃ Fin (2 * p)` for the regular representation `D_p(2p)`. -/
noncomputable def dihedralRegularEquiv (p : ℕ) [NeZero p] : DihedralGroup p ≃ Fin (2 * p) :=
  Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans DihedralGroup.nat_card)

/-- The regular permutation subgroup `D_p(2p) ≤ S_{2p}` of `DihedralGroup p`. -/
noncomputable def dihedralRegularSubgroup (p : ℕ) [NeZero p] :
    Subgroup (Equiv.Perm (Fin (2 * p))) :=
  ((dihedralRegularEquiv p).permCongrHom.toMonoidHom.comp
    (MulAction.toPermHom (DihedralGroup p) (DihedralGroup p))).range

/-- `dihedralRegularSubgroup p` acts pretransitively on `Fin (2 * p)`. -/
theorem isPretransitive_dihedralRegularSubgroup (p : ℕ) [NeZero p] :
    MulAction.IsPretransitive (dihedralRegularSubgroup p) (Fin (2 * p)) := by
  refine ⟨fun a b ↦ ?_⟩
  let ga := (dihedralRegularEquiv p).symm a
  let gb := (dihedralRegularEquiv p).symm b
  let g : DihedralGroup p := gb * ga⁻¹
  let f := (dihedralRegularEquiv p).permCongrHom
    (MulAction.toPermHom (DihedralGroup p) (DihedralGroup p) g)
  refine ⟨⟨f, by rw [dihedralRegularSubgroup]; exact ⟨g, rfl⟩⟩, ?_⟩
  change f a = b
  dsimp only [f]
  rw [Equiv.permCongrHom_coe, Equiv.permCongr_apply, MulAction.toPermHom_apply,
    MulAction.toPerm_apply]
  change dihedralRegularEquiv p (g * ga) = b
  rw [show g * ga = gb from inv_mul_cancel_right gb ga]
  exact (dihedralRegularEquiv p).apply_symm_apply b

/-- `DihedralGroup p` is isomorphic to its regular permutation subgroup `dihedralRegularSubgroup p`.
-/
noncomputable def dihedralGroupMulEquivRegular (p : ℕ) [NeZero p] :
    DihedralGroup p ≃* dihedralRegularSubgroup p := by
  let hom := (dihedralRegularEquiv p).permCongrHom.toMonoidHom.comp
    (MulAction.toPermHom (DihedralGroup p) (DihedralGroup p))
  have hinj : Function.Injective hom :=
    (dihedralRegularEquiv p).permCongrHom.injective.comp MulAction.toPerm_injective
  have heq : hom.range = dihedralRegularSubgroup p := by rw [dihedralRegularSubgroup]
  exact (MulEquiv.ofBijective hom.rangeRestrict
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), hom.rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr heq)

/-- Action of `dihedralGroupMulEquivRegular p g` on `Fin (2 * p)` via left multiplication on
`DihedralGroup p`. -/
theorem dihedralGroupMulEquivRegular_coe_apply (p : ℕ) [NeZero p]
    (g : DihedralGroup p) (x : Fin (2 * p)) :
    ((dihedralGroupMulEquivRegular p g : Equiv.Perm (Fin (2 * p))) x) =
      dihedralRegularEquiv p (g * (dihedralRegularEquiv p).symm x) := by
  change ((dihedralRegularEquiv p).permCongrHom
    (MulAction.toPermHom (DihedralGroup p) (DihedralGroup p) g)) x = _
  rw [Equiv.permCongrHom_coe, Equiv.permCongr_apply, MulAction.toPermHom_apply,
    MulAction.toPerm_apply]
  rfl

/-- For an odd prime `p`, every index-`2` subgroup of `DihedralGroup p` equals
`TauCeti.dihedralRotations p`. -/
theorem eq_dihedralRotations_of_index_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {H : Subgroup (DihedralGroup p)} (hH : H.index = 2) :
    H = TauCeti.dihedralRotations p := by
  classical
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := Fintype.ofFinite (TauCeti.dihedralRotations p)
  let _ := Fintype.ofFinite (DihedralGroup p ⧸ H)
  have _ : H.Normal := Subgroup.normal_of_index_eq_two hH
  have hle : TauCeti.dihedralRotations p ≤ H := by
    intro g hg
    have hgp : g ^ p = 1 := by
      have hmem : (⟨g, hg⟩ : TauCeti.dihedralRotations p) ^
          Fintype.card (TauCeti.dihedralRotations p) = 1 := pow_card_eq_one
      rw [Fintype.card_eq_nat_card, TauCeti.card_dihedralRotations] at hmem
      exact congrArg Subtype.val hmem
    have hq_pow_p : (QuotientGroup.mk' H g) ^ p = 1 := by
      rw [← map_pow, hgp, map_one]
    have hq_pow_2 : (QuotientGroup.mk' H g) ^ 2 = 1 := by
      have hmem : (QuotientGroup.mk' H g) ^ Fintype.card (DihedralGroup p ⧸ H) = 1 :=
        pow_card_eq_one
      rwa [Fintype.card_eq_nat_card, ← Subgroup.index_eq_card, hH] at hmem
    have hcop : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun hdvd ↦
      hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)
    have hq1 : QuotientGroup.mk' H g = 1 := by
      rw [← pow_one (QuotientGroup.mk' H g), ← hcop.gcd_eq_one]
      exact (pow_gcd_eq_one (a := QuotientGroup.mk' H g) (m := p) (n := 2)).mpr
        ⟨hq_pow_p, hq_pow_2⟩
    exact (QuotientGroup.eq_one_iff g).mp hq1
  have hcard : Nat.card (TauCeti.dihedralRotations p) = Nat.card H := by
    have hidx := H.card_mul_index
    rw [hH, DihedralGroup.nat_card] at hidx
    rw [TauCeti.card_dihedralRotations]
    omega
  exact (Subgroup.eq_of_le_of_card_ge hle hcard.ge).symm

/-- Every subgroup of `DihedralGroup p` (`p` odd prime) of order `2` is generated by a reflection
`DihedralGroup.sr i`. -/
theorem exists_sr_of_card_eq_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {H : Subgroup (DihedralGroup p)} (hH : Nat.card H = 2) :
    ∃ i : ZMod p, H = Subgroup.zpowers (DihedralGroup.sr i) := by
  classical
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hnt : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by rw [hH]; norm_num)
  obtain ⟨⟨g, hgH⟩, hne1⟩ := exists_ne (1 : H)
  have hg1 : g ≠ 1 := fun h ↦ hne1 (Subtype.ext h)
  have hg_not_rot : g ∉ TauCeti.dihedralRotations p := by
    intro hgrot
    have hord_dvd : orderOf g ∣ p := by
      have h1 : (⟨g, hgrot⟩ : TauCeti.dihedralRotations p) ^
          Fintype.card (TauCeti.dihedralRotations p) = 1 := pow_card_eq_one
      rw [Fintype.card_eq_nat_card, TauCeti.card_dihedralRotations] at h1
      exact orderOf_dvd_of_pow_eq_one (congrArg Subtype.val h1)
    have hord_dvd2 : orderOf g ∣ 2 := by
      have h1 : (⟨g, hgH⟩ : H) ^ Fintype.card H = 1 := pow_card_eq_one
      rw [Fintype.card_eq_nat_card, hH] at h1
      exact orderOf_dvd_of_pow_eq_one (congrArg Subtype.val h1)
    have hcop : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun hdvd ↦
      hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)
    have hord1 : orderOf g = 1 := Nat.eq_one_of_dvd_coprimes hcop hord_dvd hord_dvd2
    exact hg1 (orderOf_eq_one_iff.mp hord1)
  cases hg : g with
  | r i => exact absurd (hg ▸ TauCeti.r_mem_dihedralRotations i) hg_not_rot
  | sr i =>
    refine ⟨i, (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (hg ▸ hgH)) ?_).symm⟩
    rw [Nat.card_zpowers, DihedralGroup.orderOf_sr, hH]

/-- For an odd prime `p`, no normal subgroup of `DihedralGroup p` has cardinality `2`. -/
theorem card_ne_two_of_normal {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {N : Subgroup (DihedralGroup p)} [hN : N.Normal] : Nat.card N ≠ 2 := by
  intro h2
  obtain ⟨i, rfl⟩ := exists_sr_of_card_eq_two hp hp2 h2
  have hmem : DihedralGroup.r 1 * DihedralGroup.sr i * (DihedralGroup.r 1)⁻¹ ∈
      Subgroup.zpowers (DihedralGroup.sr i) :=
    hN.conj_mem _ (Subgroup.mem_zpowers _) _
  rw [DihedralGroup.r_mul_sr, DihedralGroup.inv_r, DihedralGroup.sr_mul_r] at hmem
  rcases TauCeti.mem_zpowers_dihedralSr_iff.mp hmem with h1 | hsr
  · exact TauCeti.dihedralSr_ne_one _ h1
  · have heq : i - 1 + (-1 : ZMod p) = i := DihedralGroup.sr.inj hsr
    have h20 : ((2 : ℕ) : ZMod p) = 0 := by
      calc ((2 : ℕ) : ZMod p) = i - (i - 1 + (-1 : ZMod p)) := by ring
        _ = i - i := by rw [heq]
        _ = 0 := sub_self i
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)

/-- For an odd prime `p`, `DihedralGroup p` has at most `p` subgroups of cardinality `2`. -/
theorem ncard_subgroup_card_eq_two_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ({H : Subgroup (DihedralGroup p) | Nat.card H = 2}).ncard ≤ p := by
  classical
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let f : ZMod p → Subgroup (DihedralGroup p) := fun i ↦ Subgroup.zpowers (DihedralGroup.sr i)
  have hsub : {H : Subgroup (DihedralGroup p) | Nat.card H = 2} ⊆ Set.range f := fun H hH ↦ by
    obtain ⟨i, hi⟩ := exists_sr_of_card_eq_two hp hp2 hH
    exact ⟨i, hi.symm⟩
  have hfin : (Set.range f).Finite := Set.finite_range f
  have hr : Set.range f = ↑(Finset.univ.image f) := by ext; simp
  calc ({H : Subgroup (DihedralGroup p) | Nat.card H = 2}).ncard
      ≤ (Set.range f).ncard := Set.ncard_le_ncard hsub hfin
    _ = (Finset.univ.image f).card := by rw [hr, Set.ncard_coe_finset]
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = p := by rw [Finset.card_univ, ZMod.card p]

/-- For an odd prime `p` and any prime `q ≠ p`, any normal `q`-subgroup of `DihedralGroup p` is
trivial. -/
theorem eq_bot_of_normal_isPGroup_of_ne {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hqp : q ≠ p) {N : Subgroup (DihedralGroup p)} [N.Normal]
    (hN : IsPGroup q N) : N = ⊥ := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨k, hk⟩ := (isPGroup_iff_card_dvd_pow.mp hN)
  have hdvd_2p : Nat.card N ∣ 2 * p := by
    rw [← DihedralGroup.nat_card (n := p)]
    exact Subgroup.card_subgroup_dvd_card N
  have hcop : Nat.Coprime (q ^ k) p := (hq.coprime_iff_not_dvd.mpr fun h ↦
    hqp ((Nat.dvd_prime hp).mp h |>.resolve_left hq.ne_one)).pow_left k
  have hdvd_2 : Nat.card N ∣ 2 :=
    (Nat.Coprime.coprime_dvd_left hk hcop).dvd_of_dvd_mul_right hdvd_2p
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd_2 with h1 | h2
  · exact Subgroup.card_eq_one.mp h1
  · exact absurd h2 (card_ne_two_of_normal hp hp2)

end DihedralGroupAction

/-! ### 2. Discriminant Factorization $|d_L| = |d_F| \cdot |d_K|^2$ for Galois $D_p$-Extensions -/

section DiscriminantFactorization

/-- Subgroup-intersection counting identity in `DihedralGroup p` (`p` odd prime):
for any subgroup `J ≤ D_p`, reflection subgroup `H_K = ⟨sr i⟩`, and rotation subgroup `H_F`,
$$p \cdot S(J, \bot) = S(J, H_F) + p \cdot S(J, H_K)$$
where $S(J, H) = |D_p| \cdot |J| - \sum_{g \in D_p} |g J g^{-1} \cap H|$. -/
private lemma dihedral_subgroup_double_sum_identity {p : ℕ} [NeZero p] (hp : p.Prime)
    (hp2 : p ≠ 2) (i : ZMod p) (J : Subgroup (DihedralGroup p)) :
    let G := DihedralGroup p
    let H_F := TauCeti.dihedralRotations p
    let H_K := Subgroup.zpowers (DihedralGroup.sr i)
    let S := fun (H : Subgroup G) ↦
      Nat.card G * Nat.card J - ∑ g : G, Nat.card ((MulAut.conj g • J) ⊓ H : Subgroup G)
    p * S ⊥ = S H_F + p * S H_K := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  intro G H_F H_K S
  have hGcard : Nat.card G = 2 * p := DihedralGroup.nat_card
  have hGFcard : Fintype.card G = 2 * p :=
    (Nat.card_eq_fintype_card (α := G)).symm.trans hGcard
  have hFcard : Nat.card H_F = p := TauCeti.card_dihedralRotations p
  have hKcard : Nat.card H_K = 2 := by
    rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]
  have hbot : ∑ _g : G, Nat.card ((MulAut.conj _g • J) ⊓ ⊥ : Subgroup G) = 2 * p := by
    simp [hGFcard]
  have hdvd_2p : Nat.card J ∣ 2 * p := by
    rw [← hGcard]; exact Subgroup.card_subgroup_dvd_card J
  have hsum_le : ∀ H : Subgroup G,
      ∑ g : G, Nat.card ((MulAut.conj g • J) ⊓ H : Subgroup G) ≤ Nat.card G * Nat.card J := by
    intro H
    calc ∑ g : G, Nat.card ((MulAut.conj g • J) ⊓ H : Subgroup G)
        ≤ ∑ g : G, Nat.card (MulAut.conj g • J : Subgroup G) := Finset.sum_le_sum fun g _ ↦
          Subgroup.card_le_of_le inf_le_left
      _ = ∑ _g : G, Nat.card J := Finset.sum_congr rfl fun g _ ↦ by
          rw [← TauCeti.map_conj_eq_conj_smul]
          exact Subgroup.card_mapSubgroup J (MulAut.conj g)
      _ = Nat.card G * Nat.card J := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hGFcard, hGcard]
  -- Determine the order of `J` from `|J| ∣ 2 * p`.
  have hJ_cases : Nat.card J = 1 ∨ Nat.card J = 2 ∨ Nat.card J = p ∨ Nat.card J = 2 * p := by
    have hp_cases : Nat.gcd (Nat.card J) p = 1 ∨ Nat.gcd (Nat.card J) p = p :=
      (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right _ _)
    rcases hp_cases with hcop | hp_dvd
    · have hdvd2 : Nat.card J ∣ 2 :=
        (Nat.Coprime.dvd_of_dvd_mul_right hcop hdvd_2p)
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · have hp_dvd' : p ∣ Nat.card J := by
        simpa only [hp_dvd] using Nat.gcd_dvd_left (Nat.card J) p
      obtain ⟨m, hm⟩ := hp_dvd'
      rw [hm, mul_comm p m, Nat.mul_dvd_mul_iff_right hp.pos] at hdvd_2p
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd_2p with hm1 | hm2
      · exact Or.inr (Or.inr (Or.inl (by rw [hm, hm1, mul_one])))
      · exact Or.inr (Or.inr (Or.inr (by rw [hm, hm2, mul_comm])))
  rcases hJ_cases with hJ1 | hJ2 | hJp | hJ2p
  · -- Case `|J| = 1`: `J = ⊥`, all `S = 0`.
    have hJbot : J = ⊥ := Subgroup.card_eq_one.mp hJ1
    subst hJbot
    have hS0 : ∀ H : Subgroup G, S H = 0 := fun H ↦ by
      dsimp only [S]
      have hsum : ∑ _g : G, Nat.card ((MulAut.conj _g • (⊥ : Subgroup G)) ⊓ H : Subgroup G) =
          2 * p := by
        simp [hGFcard]
      rw [hsum, hGcard, Subgroup.card_bot, mul_one, Nat.sub_self]
    rw [hS0 ⊥, hS0 H_F, hS0 H_K]
    ring
  · -- Case `|J| = 2`: `J = ⟨sr j⟩`.
    obtain ⟨j, rfl⟩ := exists_sr_of_card_eq_two hp hp2 hJ2
    have hsum_F : ∑ g : G, Nat.card ((MulAut.conj g • Subgroup.zpowers (DihedralGroup.sr j)) ⊓ H_F :
        Subgroup G) = 2 * p := by
      calc ∑ g : G, Nat.card ((MulAut.conj g • Subgroup.zpowers (DihedralGroup.sr j)) ⊓ H_F :
            Subgroup G)
          = ∑ _g : G, 1 := Finset.sum_congr rfl fun g _ ↦ by
              apply Subgroup.card_eq_one.mpr
              rw [eq_bot_iff]
              rintro x ⟨hxJ, hxF⟩
              have hx2 : Nat.card (MulAut.conj g • Subgroup.zpowers (DihedralGroup.sr j) :
                  Subgroup G) = 2 := by
                rw [← TauCeti.map_conj_eq_conj_smul]
                exact (Subgroup.card_mapSubgroup (Subgroup.zpowers (DihedralGroup.sr j))
                  (MulAut.conj g)).trans hJ2
              have hord2 : orderOf x ∣ 2 := by
                have hxpow : (⟨x, hxJ⟩ : ↥(MulAut.conj g •
                    Subgroup.zpowers (DihedralGroup.sr j))) ^
                    Fintype.card ↥(MulAut.conj g • Subgroup.zpowers (DihedralGroup.sr j)) = 1 :=
                  pow_card_eq_one
                rw [Fintype.card_eq_nat_card, hx2] at hxpow
                exact orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hxpow)
              have hordp : orderOf x ∣ p := by
                have hxpow : (⟨x, hxF⟩ : H_F) ^ Fintype.card H_F = 1 := pow_card_eq_one
                rw [Fintype.card_eq_nat_card, hFcard] at hxpow
                exact orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hxpow)
              have hcop : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
                hp2 ((Nat.dvd_prime hp).mp h |>.resolve_left Nat.prime_two.ne_one).symm)
              exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp
                (Nat.eq_one_of_dvd_coprimes hcop hord2 hordp))
        _ = 2 * p := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hGFcard]
    -- Compute `∑ g, |conj g • ⟨sr j⟩ ∩ ⟨sr i⟩|`.
    have hcount_eq : ({g : G | MulAut.conj g • Subgroup.zpowers (DihedralGroup.sr j) = H_K}).ncard =
        2 := by
      have heq_set : {g : G | MulAut.conj g • Subgroup.zpowers (DihedralGroup.sr j) = H_K} =
          {DihedralGroup.r ((j - i) * (2 : ZMod p)⁻¹),
           DihedralGroup.sr ((i + j) * (2 : ZMod p)⁻¹)} := by
        ext g
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        have h2_ne : (2 : ZMod p) ≠ 0 := by
          intro h
          have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
          exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)
        have hm2 : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2_ne
        have hs_mem : ∀ {a b : ZMod p},
            MulAut.conj (DihedralGroup.sr a) • Subgroup.zpowers (DihedralGroup.sr b) =
              Subgroup.zpowers (DihedralGroup.sr (2 * a - b)) := fun {a b} ↦ by
          rw [← TauCeti.map_conj_eq_conj_smul]
          apply le_antisymm
          · rintro _ ⟨x, hx, rfl⟩
            rcases TauCeti.mem_zpowers_dihedralSr_iff.mp hx with rfl | rfl
            · simp
            · change DihedralGroup.sr a * DihedralGroup.sr b * (DihedralGroup.sr a)⁻¹ ∈ _
              rw [DihedralGroup.sr_mul_sr, DihedralGroup.inv_sr, DihedralGroup.r_mul_sr]
              convert Subgroup.mem_zpowers (DihedralGroup.sr (2 * a - b)) using 2; ring
          · rw [Subgroup.zpowers_le, Subgroup.mem_map]
            refine ⟨DihedralGroup.sr b, Subgroup.mem_zpowers _, ?_⟩
            change DihedralGroup.sr a * DihedralGroup.sr b * (DihedralGroup.sr a)⁻¹ = _
            rw [DihedralGroup.sr_mul_sr, DihedralGroup.inv_sr, DihedralGroup.r_mul_sr]
            congr 1; ring
        have hr_mem : ∀ {a b : ZMod p},
            MulAut.conj (DihedralGroup.r a) • Subgroup.zpowers (DihedralGroup.sr b) =
              Subgroup.zpowers (DihedralGroup.sr (b - 2 * a)) := fun {a b} ↦ by
          rw [← TauCeti.map_conj_eq_conj_smul]
          apply le_antisymm
          · rintro _ ⟨x, hx, rfl⟩
            rcases TauCeti.mem_zpowers_dihedralSr_iff.mp hx with rfl | rfl
            · simp
            · change DihedralGroup.r a * DihedralGroup.sr b * (DihedralGroup.r a)⁻¹ ∈ _
              rw [DihedralGroup.r_mul_sr, DihedralGroup.inv_r, DihedralGroup.sr_mul_r]
              convert Subgroup.mem_zpowers (DihedralGroup.sr (b - 2 * a)) using 2; ring
          · rw [Subgroup.zpowers_le, Subgroup.mem_map]
            refine ⟨DihedralGroup.sr b, Subgroup.mem_zpowers _, ?_⟩
            change DihedralGroup.r a * DihedralGroup.sr b * (DihedralGroup.r a)⁻¹ = _
            rw [DihedralGroup.r_mul_sr, DihedralGroup.inv_r, DihedralGroup.sr_mul_r]
            congr 1; ring
        have hsr_eq : ∀ {a b : ZMod p},
            Subgroup.zpowers (DihedralGroup.sr a) = Subgroup.zpowers (DihedralGroup.sr b) ↔
              a = b := fun {a b} ↦ by
          refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
          have ha : DihedralGroup.sr a ∈ Subgroup.zpowers (DihedralGroup.sr b) :=
            h ▸ Subgroup.mem_zpowers _
          rcases TauCeti.mem_zpowers_dihedralSr_iff.mp ha with h1 | hsr
          · exact absurd h1 (TauCeti.dihedralSr_ne_one a)
          · exact DihedralGroup.sr.inj hsr
        cases g with
        | r a =>
          rw [hr_mem]
          change Subgroup.zpowers (DihedralGroup.sr (j - 2 * a)) =
              Subgroup.zpowers (DihedralGroup.sr i) ↔
            DihedralGroup.r a = DihedralGroup.r ((j - i) * (2 : ZMod p)⁻¹) ∨
              DihedralGroup.r a = DihedralGroup.sr ((i + j) * (2 : ZMod p)⁻¹)
          rw [hsr_eq]
          simp only [DihedralGroup.r.injEq, reduceCtorEq, or_false]
          constructor
          · intro h
            calc a = (2 : ZMod p) * a * (2 : ZMod p)⁻¹ := by
                    rw [mul_comm (2 : ZMod p) a, mul_assoc, hm2, mul_one]
              _ = (j - i) * (2 : ZMod p)⁻¹ := by congr 1; linear_combination -h
          · intro h
            rw [h, ← mul_assoc, mul_comm (2 : ZMod p) (j - i), mul_assoc, hm2, mul_one]
            ring
        | sr a =>
          rw [hs_mem]
          change Subgroup.zpowers (DihedralGroup.sr (2 * a - j)) =
              Subgroup.zpowers (DihedralGroup.sr i) ↔
            DihedralGroup.sr a = DihedralGroup.r ((j - i) * (2 : ZMod p)⁻¹) ∨
              DihedralGroup.sr a = DihedralGroup.sr ((i + j) * (2 : ZMod p)⁻¹)
          rw [hsr_eq]
          simp only [reduceCtorEq, DihedralGroup.sr.injEq, false_or]
          constructor
          · intro h
            calc a = (2 : ZMod p) * a * (2 : ZMod p)⁻¹ := by
                    rw [mul_comm (2 : ZMod p) a, mul_assoc, hm2, mul_one]
              _ = (i + j) * (2 : ZMod p)⁻¹ := by congr 1; linear_combination h
          · intro h
            rw [h, ← mul_assoc, mul_comm (2 : ZMod p) (i + j), mul_assoc, hm2, mul_one]
            ring
      rw [heq_set, Set.ncard_pair (by simp)]
    have hsum_K : ∑ g : G, Nat.card ((MulAut.conj g • Subgroup.zpowers (DihedralGroup.sr j)) ⊓
        H_K : Subgroup G) = 2 * p + 2 := by
      have hterm : ∀ g : G,
          Nat.card ((MulAut.conj g • Subgroup.zpowers (DihedralGroup.sr j)) ⊓ H_K : Subgroup G) =
            if MulAut.conj g • Subgroup.zpowers (DihedralGroup.sr j) = H_K then 2 else 1 := by
        intro g
        by_cases h : MulAut.conj g • Subgroup.zpowers (DihedralGroup.sr j) = H_K
        · simp only [h, ↓reduceIte, inf_idem]
          exact hKcard
        · simp only [h, ↓reduceIte]
          apply Subgroup.card_eq_one.mpr
          rw [eq_bot_iff]
          intro x ⟨hx1, hx2⟩
          have hdvd2 : Nat.card ((MulAut.conj g • Subgroup.zpowers (DihedralGroup.sr j)) ⊓ H_K :
              Subgroup G) ∣ 2 := by
            rw [← hKcard]; exact Subgroup.card_dvd_of_le inf_le_right
          rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with hcard1 | hcard2
          · have hbot' : (MulAut.conj g • Subgroup.zpowers (DihedralGroup.sr j)) ⊓ H_K = ⊥ :=
              Subgroup.card_eq_one.mp hcard1
            have hxbot : x ∈ (⊥ : Subgroup G) := hbot' ▸ Subgroup.mem_inf.mpr ⟨hx1, hx2⟩
            exact hxbot
          · -- If intersection has order 2, both subgroups of order 2 must coincide.
            have hle1 : (MulAut.conj g • Subgroup.zpowers (DihedralGroup.sr j)) ⊓ H_K ≤
                MulAut.conj g • Subgroup.zpowers (DihedralGroup.sr j) := inf_le_left
            have hle2 : (MulAut.conj g • Subgroup.zpowers (DihedralGroup.sr j)) ⊓ H_K ≤ H_K :=
              inf_le_right
            have hc1 : Nat.card (MulAut.conj g • Subgroup.zpowers (DihedralGroup.sr j) :
                Subgroup G) = 2 := by
              rw [← TauCeti.map_conj_eq_conj_smul]
              exact (Subgroup.card_mapSubgroup (Subgroup.zpowers (DihedralGroup.sr j))
                (MulAut.conj g)).trans hJ2
            have heq1 := Subgroup.eq_of_le_of_card_ge hle1 (hcard2.symm ▸ hc1.le)
            have heq2 := Subgroup.eq_of_le_of_card_ge hle2 (hcard2.symm ▸ hKcard.le)
            exact absurd (heq1.symm.trans heq2) h
      have hsum_ite : (∑ g : G, if MulAut.conj g • Subgroup.zpowers (DihedralGroup.sr j) = H_K
          then (2 : ℕ) else 1) =
          2 * ({g : G | MulAut.conj g • Subgroup.zpowers (DihedralGroup.sr j) = H_K}).ncard +
            (Nat.card G -
              ({g : G | MulAut.conj g • Subgroup.zpowers (DihedralGroup.sr j) = H_K}).ncard) := by
        let s : Finset G := Finset.univ.filter fun g ↦
          MulAut.conj g • Subgroup.zpowers (DihedralGroup.sr j) = H_K
        have hs_ncard : s.card =
            ({g : G | MulAut.conj g • Subgroup.zpowers (DihedralGroup.sr j) = H_K}).ncard := by
          rw [← Set.ncard_coe_finset s]; congr 1; ext g; simp [s]
        have hcompl : (Finset.univ \ s).card + s.card = Nat.card G := by
          rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
            Finset.sdiff_union_self_eq_union, Finset.union_eq_left.mpr (Finset.subset_univ s),
            Finset.card_univ, Nat.card_eq_fintype_card]
        rw [← hs_ncard, ← hcompl]
        calc (∑ g : G, if MulAut.conj g • Subgroup.zpowers (DihedralGroup.sr j) = H_K
                then (2 : ℕ) else 1)
            = (∑ _g ∈ s, 2) +
                (∑ _g ∈ Finset.univ.filter (fun g ↦
                  ¬ MulAut.conj g • Subgroup.zpowers (DihedralGroup.sr j) = H_K), 1) := by
                rw [Finset.sum_ite]
          _ = 2 * s.card + (Finset.univ \ s).card := by
                rw [Finset.filter_not]
                simp [s, mul_comm]
          _ = 2 * s.card + ((Finset.univ \ s).card + s.card - s.card) := by omega
      rw [Finset.sum_congr rfl fun g _ ↦ hterm g, hsum_ite, hcount_eq, hGcard]
      have := hp.two_le; omega
    dsimp only [S]
    rw [hbot, hsum_F, hsum_K, hGcard, hJ2]
    have := hp.two_le
    zify [show 2 * p ≤ 2 * p * 2 by nlinarith, show 2 * p + 2 ≤ 2 * p * 2 by omega]
    ring
  · -- Case `|J| = p`: `J = H_F` (normal!).
    have hJH : J = H_F := by
      have hle : J ≤ H_F := fun (x : G) hx ↦ by
        have hxrot : x ∈ TauCeti.dihedralRotations p := by
          cases hx' : x with
          | r a => exact TauCeti.r_mem_dihedralRotations a
          | sr a =>
            exfalso
            have h2dvd : 2 ∣ Nat.card J := by
              have hord : orderOf x = 2 := hx'.symm ▸ DihedralGroup.orderOf_sr a
              rw [← hord, Subgroup.orderOf_coe (⟨x, hx⟩ : J)]
              exact orderOf_dvd_natCard (⟨x, hx⟩ : J)
            rw [hJp] at h2dvd
            exact hp2 ((Nat.dvd_prime hp).mp h2dvd |>.resolve_left Nat.prime_two.ne_one).symm
        exact hxrot
      exact Subgroup.eq_of_le_of_card_ge hle (hFcard.symm ▸ hJp.ge)
    subst hJH
    have hconj_eq : ∀ g : G, MulAut.conj g • H_F = H_F := fun g ↦ by
      rw [← TauCeti.map_conj_eq_conj_smul]
      ext x
      simp only [Subgroup.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (TauCeti.dihedralRotations_normal p).conj_mem y hy g
      · intro hx
        refine ⟨g⁻¹ * x * g, ?_, ?_⟩
        · have hm := (TauCeti.dihedralRotations_normal p).conj_mem x hx g⁻¹
          simpa using hm
        · change g * (g⁻¹ * x * g) * g⁻¹ = x
          group
    have hsum_F : ∑ g : G, Nat.card ((MulAut.conj g • H_F) ⊓ H_F : Subgroup G) = 2 * p * p := by
      calc ∑ g : G, Nat.card ((MulAut.conj g • H_F) ⊓ H_F : Subgroup G)
          = ∑ _g : G, p := Finset.sum_congr rfl fun g _ ↦ by
              rw [hconj_eq g, inf_idem, hFcard]
        _ = 2 * p * p := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hGFcard]
    have hsum_K : ∑ g : G, Nat.card ((MulAut.conj g • H_F) ⊓ H_K : Subgroup G) = 2 * p := by
      calc ∑ g : G, Nat.card ((MulAut.conj g • H_F) ⊓ H_K : Subgroup G)
          = ∑ _g : G, 1 := Finset.sum_congr rfl fun g _ ↦ by
              rw [hconj_eq g]
              apply Subgroup.card_eq_one.mpr
              rw [eq_bot_iff]
              rintro x ⟨hxF, hxK⟩
              exact Subgroup.mem_bot.mpr
                (TauCeti.eq_one_of_mem_dihedralRotations_of_mem_zpowers_sr hxF hxK)
        _ = 2 * p := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hGFcard]
    dsimp only [S]
    rw [hbot, hsum_F, hsum_K, hGcard, hFcard]
    have := hp.two_le
    zify [show 2 * p ≤ 2 * p * p by nlinarith, show 2 * p * p ≤ 2 * p * p from le_rfl]
    ring
  · -- Case `|J| = 2 * p`: `J = ⊤`.
    have hJtop : J = ⊤ := Subgroup.eq_top_of_card_eq J (hJ2p.trans hGcard.symm)
    subst hJtop
    have hconj_top : ∀ g : G, (MulAut.conj g • (⊤ : Subgroup G)) = ⊤ := fun g ↦ by
      rw [← TauCeti.map_conj_eq_conj_smul]
      ext x
      simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]
      refine ⟨g⁻¹ * x * g, ?_⟩
      change g * (g⁻¹ * x * g) * g⁻¹ = x
      group
    have hsum_F : ∑ g : G, Nat.card ((MulAut.conj g • (⊤ : Subgroup G)) ⊓ H_F : Subgroup G) =
        2 * p * p := by
      calc ∑ g : G, Nat.card ((MulAut.conj g • (⊤ : Subgroup G)) ⊓ H_F : Subgroup G)
          = ∑ _g : G, p := Finset.sum_congr rfl fun g _ ↦ by rw [hconj_top g, top_inf_eq, hFcard]
        _ = 2 * p * p := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hGFcard]
    have hsum_K : ∑ g : G, Nat.card ((MulAut.conj g • (⊤ : Subgroup G)) ⊓ H_K : Subgroup G) =
        2 * p * 2 := by
      calc ∑ g : G, Nat.card ((MulAut.conj g • (⊤ : Subgroup G)) ⊓ H_K : Subgroup G)
          = ∑ _g : G, 2 := Finset.sum_congr rfl fun g _ ↦ by rw [hconj_top g, top_inf_eq, hKcard]
        _ = 2 * p * 2 := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hGFcard]
    dsimp only [S]
    rw [hbot, hsum_F, hsum_K, hGcard, Subgroup.card_top, hGcard]
    have := hp.two_le
    zify [show 2 * p ≤ 2 * p * (2 * p) by nlinarith,
          show 2 * p * p ≤ 2 * p * (2 * p) by nlinarith,
          show 2 * p * 2 ≤ 2 * p * (2 * p) by nlinarith]
    ring

/-- Double-coset-to-group-sum expansion for `multiplicity_relDiscr_fixedField_eq_sum`:
`|H| * |I| * v_q(d_{L^H / ℚ}) = ∑_{i : ℕ} (|G| * |G_i| - ∑_{g ∈ G} |g G_i g⁻¹ ∩ H|)`. -/
private lemma card_mul_inertia_mul_multiplicity_relDiscr_fixedField
    {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
    (H : Subgroup (L ≃ₐ[ℚ] L)) :
    let G := L ≃ₐ[ℚ] L
    let I := w.asIdeal.inertia G
    Nat.card H * Nat.card I *
        multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 ℚ) (𝓞 ↥(fixedField H))) =
      ∑ᶠ k : ℕ, (Nat.card G * Nat.card (w.asIdeal.ramificationGroup G k) -
        ∑ g : G,
          Nat.card ((MulAut.conj g • w.asIdeal.ramificationGroup G k) ⊓ H : Subgroup G)) := by
  classical
  intro G I
  let D := MulAction.stabilizer G w.asIdeal
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (H : Set G) (D : Set G))
  let r : DoubleCoset.Quotient (H : Set G) (D : Set G) → G := Quotient.out
  have hr : ∀ q, DoubleCoset.mk H D (r q) = q := DoubleCoset.out_eq'
  rw [TauCeti.NumberField.multiplicity_relDiscr_fixedField_eq_sum ℚ L v w H r hr,
    finsum_eq_sum_of_fintype, Finset.mul_sum]
  let _ : FaithfulSMul G (𝓞 L) := IsGaloisGroup.faithful (𝓞 ℚ)
  obtain ⟨N, hN⟩ := Ideal.exists_forall_ramificationGroup_eq_bot (G := G) w.isPrime.ne_top
  let dcSet : DoubleCoset.Quotient (H : Set G) (D : Set G) → Finset G :=
    fun q ↦ Finset.univ.filter (fun g ↦ g ∈ DoubleCoset.quotToDoubleCoset H D q)
  have hterm_eq : ∀ q : DoubleCoset.Quotient (H : Set G) (D : Set G),
      Nat.card H * Nat.card I *
          ((H.relIndex (MulAut.conj (r q) • D) / H.relIndex (MulAut.conj (r q) • I)) *
            ((∑ᶠ k : ℕ, (Nat.card (w.asIdeal.ramificationGroup G k) -
              Nat.card (MulAut.conj (r q) • w.asIdeal.ramificationGroup G k ⊓ H :
                Subgroup G))) /
              Nat.card (MulAut.conj (r q) • I ⊓ H : Subgroup G))) =
        ∑ g ∈ dcSet q,
          ∑ k ∈ Finset.range N, (Nat.card (w.asIdeal.ramificationGroup G k) -
            Nat.card (MulAut.conj g • w.asIdeal.ramificationGroup G k ⊓ H : Subgroup G)) := by
    intro q
    let σ := r q
    let wσ : HeightOneSpectrum (𝓞 L) :=
      ⟨σ • w.asIdeal, inferInstance, fun h ↦
        w.ne_bot ((smul_left_cancel_iff σ).mp (h.trans (Ideal.smul_bot σ).symm))⟩
    have _ : wσ.asIdeal.LiesOver v.asIdeal :=
      ⟨(inferInstance : (σ • w.asIdeal).LiesOver v.asIdeal).over⟩
    let E := fixedField H
    let _ : IsScalarTower ℚ ↥E L := E.isScalarTower_mid'
    let _ : IsGalois ↥E L := IsGalois.of_fixed_field L H
    have hD_rel : H.relIndex (MulAut.conj σ • D) =
        (wσ.asIdeal.under (𝓞 ↥E)).ramificationIdx (𝓞 ℚ) *
          (wσ.asIdeal.under (𝓞 ↥E)).inertiaDeg (𝓞 ℚ) := by
      rw [← Ideal.ramificationIdx_mul_inertiaDeg_under_smul_eq_relIndex
        (A := 𝓞 ℚ) (B := 𝓞 L) w.asIdeal H (𝓞 ↥E) σ]
    have hI_rel : H.relIndex (MulAut.conj σ • I) =
        (wσ.asIdeal.under (𝓞 ↥E)).ramificationIdx (𝓞 ℚ) :=
      (Ideal.ramificationIdx_under_fixedField_smul_eq_relIndex w.asIdeal H σ).symm
    have hI_card : Nat.card (MulAut.conj σ • I ⊓ H : Subgroup G) =
        wσ.asIdeal.ramificationIdx (𝓞 ↥E) := by
      have hc : Nat.card (MulAut.conj σ • I ⊓ H : Subgroup G) =
          Nat.card (wσ.asIdeal.inertia G ⊓ H : Subgroup G) := by
        rw [show wσ.asIdeal.inertia G = MulAut.conj σ • I by
          change (σ • w.asIdeal).inertia G = MulAut.conj σ • w.asIdeal.inertia G
          rw [Ideal.inertia_smul, TauCeti.map_conj_eq_conj_smul]]
      rw [hc, ← Ideal.card_inertia_fixedField_eq_card_inf,
        Ideal.card_inertia_eq_ramificationIdx (𝓞 ↥E) (L ≃ₐ[↥E] L)]
    have h_ind_div : H.relIndex (MulAut.conj σ • D) / H.relIndex (MulAut.conj σ • I) =
        (wσ.asIdeal.under (𝓞 ↥E)).inertiaDeg (𝓞 ℚ) := by
      rw [hD_rel, hI_rel, Nat.mul_div_cancel_left _ (Ideal.ramificationIdx_pos (𝓞 ℚ) _)]
    have hdiff_eq : ∑ᶠ k : ℕ, (Nat.card (w.asIdeal.ramificationGroup G k) -
          Nat.card (MulAut.conj σ • w.asIdeal.ramificationGroup G k ⊓ H : Subgroup G)) =
        wσ.asIdeal.ramificationIdx (𝓞 ↥E) *
          multiplicity (wσ.under (𝓞 ↥E)).asIdeal (differentIdeal (𝓞 ℚ) (𝓞 ↥E)) := by
      rw [wσ.ramificationIdx_mul_multiplicity_differentIdeal_fixedField H]
      apply finsum_congr fun k ↦ ?_
      have hc1 : Nat.card (wσ.asIdeal.ramificationGroup G k) =
          Nat.card (w.asIdeal.ramificationGroup G k) := by
        change Nat.card ((σ • w.asIdeal).ramificationGroup G k) = _
        rw [Ideal.ramificationGroup_smul]
        exact Subgroup.card_mapSubgroup _ (MulAut.conj σ)
      have hc2 : (wσ.asIdeal.ramificationGroup G k ⊓ H : Subgroup G) =
          (MulAut.conj σ • w.asIdeal.ramificationGroup G k ⊓ H : Subgroup G) := by
        change ((σ • w.asIdeal).ramificationGroup G k ⊓ H : Subgroup G) = _
        rw [Ideal.ramificationGroup_smul, TauCeti.map_conj_eq_conj_smul]
      rw [hc1, hc2]
    have hdiv2 : (∑ᶠ k : ℕ, (Nat.card (w.asIdeal.ramificationGroup G k) -
          Nat.card (MulAut.conj σ • w.asIdeal.ramificationGroup G k ⊓ H : Subgroup G))) /
            Nat.card (MulAut.conj σ • I ⊓ H : Subgroup G) =
        multiplicity (wσ.under (𝓞 ↥E)).asIdeal (differentIdeal (𝓞 ℚ) (𝓞 ↥E)) := by
      rw [hdiff_eq, hI_card, Nat.mul_div_cancel_left _ (Ideal.ramificationIdx_pos (𝓞 ↥E) _)]
    have hI_prod : Nat.card (MulAut.conj σ • I ⊓ H : Subgroup G) *
        H.relIndex (MulAut.conj σ • I) = Nat.card I := by
      rw [inf_comm, mul_comm, H.relIndex_mul_card (MulAut.conj σ • I),
        ← TauCeti.map_conj_eq_conj_smul]
      exact Subgroup.card_mapSubgroup I (MulAut.conj σ)
    have hs_dc : DoubleCoset.quotToDoubleCoset H D q = DoubleCoset.doubleCoset σ H D := rfl
    have hD_prod : Nat.card H * H.relIndex (MulAut.conj σ • D) =
        Nat.card (DoubleCoset.quotToDoubleCoset H D q) := by
      rw [hs_dc]
      exact (TauCeti.card_doubleCoset_eq_card_mul_relIndex σ D H).symm
    have hLHS_mul : Nat.card H * Nat.card I *
        ((H.relIndex (MulAut.conj σ • D) / H.relIndex (MulAut.conj σ • I)) *
          ((∑ᶠ k : ℕ, (Nat.card (w.asIdeal.ramificationGroup G k) -
            Nat.card (MulAut.conj σ • w.asIdeal.ramificationGroup G k ⊓ H : Subgroup G))) /
              Nat.card (MulAut.conj σ • I ⊓ H : Subgroup G))) =
        Nat.card (DoubleCoset.quotToDoubleCoset H D q) *
          (∑ᶠ k : ℕ, (Nat.card (w.asIdeal.ramificationGroup G k) -
            Nat.card (MulAut.conj σ • w.asIdeal.ramificationGroup G k ⊓ H : Subgroup G))) := by
      have h1 : H.relIndex (MulAut.conj σ • I) *
          (H.relIndex (MulAut.conj σ • D) / H.relIndex (MulAut.conj σ • I)) =
          H.relIndex (MulAut.conj σ • D) := by
        rw [h_ind_div, hI_rel]
        exact hD_rel.symm
      have h2 : Nat.card (MulAut.conj σ • I ⊓ H : Subgroup G) *
          ((∑ᶠ k : ℕ, (Nat.card (w.asIdeal.ramificationGroup G k) -
            Nat.card (MulAut.conj σ • w.asIdeal.ramificationGroup G k ⊓ H : Subgroup G))) /
              Nat.card (MulAut.conj σ • I ⊓ H : Subgroup G)) =
          (∑ᶠ k : ℕ, (Nat.card (w.asIdeal.ramificationGroup G k) -
            Nat.card (MulAut.conj σ • w.asIdeal.ramificationGroup G k ⊓ H : Subgroup G))) := by
        rw [hdiv2, hdiff_eq, hI_card]
      calc Nat.card H * Nat.card I *
            ((H.relIndex (MulAut.conj σ • D) / H.relIndex (MulAut.conj σ • I)) *
              ((∑ᶠ k : ℕ, (Nat.card (w.asIdeal.ramificationGroup G k) -
                Nat.card (MulAut.conj σ • w.asIdeal.ramificationGroup G k ⊓ H : Subgroup G))) /
                  Nat.card (MulAut.conj σ • I ⊓ H : Subgroup G)))
          = Nat.card H * (Nat.card (MulAut.conj σ • I ⊓ H : Subgroup G) *
              H.relIndex (MulAut.conj σ • I)) *
              ((H.relIndex (MulAut.conj σ • D) / H.relIndex (MulAut.conj σ • I)) *
                ((∑ᶠ k : ℕ, (Nat.card (w.asIdeal.ramificationGroup G k) -
                  Nat.card (MulAut.conj σ • w.asIdeal.ramificationGroup G k ⊓ H : Subgroup G))) /
                    Nat.card (MulAut.conj σ • I ⊓ H : Subgroup G))) := by rw [hI_prod]
        _ = Nat.card H * (H.relIndex (MulAut.conj σ • I) *
              (H.relIndex (MulAut.conj σ • D) / H.relIndex (MulAut.conj σ • I))) *
              (Nat.card (MulAut.conj σ • I ⊓ H : Subgroup G) *
                ((∑ᶠ k : ℕ, (Nat.card (w.asIdeal.ramificationGroup G k) -
                  Nat.card (MulAut.conj σ • w.asIdeal.ramificationGroup G k ⊓ H : Subgroup G))) /
                    Nat.card (MulAut.conj σ • I ⊓ H : Subgroup G))) := by ring
        _ = (Nat.card H * H.relIndex (MulAut.conj σ • D)) *
              (∑ᶠ k : ℕ, (Nat.card (w.asIdeal.ramificationGroup G k) -
                Nat.card (MulAut.conj σ • w.asIdeal.ramificationGroup G k ⊓ H : Subgroup G))) := by
            rw [h1, h2]
        _ = Nat.card (DoubleCoset.quotToDoubleCoset H D q) *
              (∑ᶠ k : ℕ, (Nat.card (w.asIdeal.ramificationGroup G k) -
                Nat.card (MulAut.conj σ • w.asIdeal.ramificationGroup G k ⊓ H : Subgroup G))) := by
            rw [hD_prod]
    rw [hLHS_mul]
    have hcb : ∀ g : G, (MulAut.conj g • (⊥ : Subgroup G)) = ⊥ := fun g ↦ by
      rw [← TauCeti.map_conj_eq_conj_smul, Subgroup.map_bot]
    have hsupp : Function.support (fun k : ℕ ↦
        Nat.card (w.asIdeal.ramificationGroup G k) -
          Nat.card (MulAut.conj σ • w.asIdeal.ramificationGroup G k ⊓ H : Subgroup G)) ⊆
        (Finset.range N : Set ℕ) := fun k hk ↦ by
      by_contra hlt
      simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hlt
      apply hk
      dsimp only
      rw [hN k hlt, Subgroup.card_bot, hcb σ, bot_inf_eq, Subgroup.card_bot, Nat.sub_self]
    have hfinsum_eq : ∑ᶠ k : ℕ, (Nat.card (w.asIdeal.ramificationGroup G k) -
          Nat.card (MulAut.conj σ • w.asIdeal.ramificationGroup G k ⊓ H : Subgroup G)) =
        ∑ k ∈ Finset.range N, (Nat.card (w.asIdeal.ramificationGroup G k) -
          Nat.card (MulAut.conj σ • w.asIdeal.ramificationGroup G k ⊓ H : Subgroup G)) :=
      finsum_eq_sum_of_support_subset _ hsupp
    have hconst_g : ∀ g ∈ dcSet q,
        ∑ k ∈ Finset.range N, (Nat.card (w.asIdeal.ramificationGroup G k) -
          Nat.card (MulAut.conj g • w.asIdeal.ramificationGroup G k ⊓ H : Subgroup G)) =
        ∑ k ∈ Finset.range N, (Nat.card (w.asIdeal.ramificationGroup G k) -
          Nat.card (MulAut.conj σ • w.asIdeal.ramificationGroup G k ⊓ H : Subgroup G)) := by
      intro g hg
      simp only [dcSet, Finset.mem_filter, Finset.mem_univ, true_and, hs_dc] at hg
      obtain ⟨h, hh, d, hd, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
      refine Finset.sum_congr rfl fun k _ ↦
        congrArg (Nat.card (w.asIdeal.ramificationGroup G k) - ·) ?_
      have hd_norm : MulAut.conj d • w.asIdeal.ramificationGroup G k =
          w.asIdeal.ramificationGroup G k := by
        rw [← TauCeti.map_conj_eq_conj_smul, ← Ideal.ramificationGroup_smul]
        exact congrArg (fun I ↦ Ideal.ramificationGroup G I k) (hd : d • w.asIdeal = w.asIdeal)
      have hconj_prod : MulAut.conj (h * σ * d) • w.asIdeal.ramificationGroup G k =
          MulAut.conj h • (MulAut.conj σ • w.asIdeal.ramificationGroup G k) := by
        rw [mul_assoc, map_mul, mul_smul, map_mul, mul_smul, hd_norm]
      rw [hconj_prod]
      have hH_mem_conj : (MulAut.conj h • (MulAut.conj σ • w.asIdeal.ramificationGroup G k)) ⊓ H =
          MulAut.conj h • ((MulAut.conj σ • w.asIdeal.ramificationGroup G k) ⊓ H) := by
        ext x
        simp only [Subgroup.mem_inf, Subgroup.mem_smul_pointwise_iff_exists]
        constructor
        · rintro ⟨⟨y, hy, rfl⟩, hxH⟩
          refine ⟨y, ⟨hy, ?_⟩, rfl⟩
          have hh' : h⁻¹ * (h * y * h⁻¹) * h ∈ H := H.mul_mem (H.mul_mem (H.inv_mem hh) hxH) hh
          simpa [mul_assoc] using hh'
        · rintro ⟨y, ⟨hy, hyH⟩, rfl⟩
          exact ⟨⟨y, hy, rfl⟩, H.mul_mem (H.mul_mem hh hyH) (H.inv_mem hh)⟩
      rw [hH_mem_conj, ← TauCeti.map_conj_eq_conj_smul]
      exact Subgroup.card_mapSubgroup _ (MulAut.conj h)
    have hcard_dc : Nat.card (DoubleCoset.quotToDoubleCoset H D q) = (dcSet q).card := by
      have hset_eq : (DoubleCoset.quotToDoubleCoset H D q : Set G) = (dcSet q : Set G) := by
        ext g
        simp [dcSet]
      rw [hset_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hfinsum_eq, Finset.sum_congr rfl hconst_g, Finset.sum_const, smul_eq_mul, hcard_dc]
  have hpart_disj : Set.PairwiseDisjoint
      (↑(Finset.univ : Finset (DoubleCoset.Quotient (H : Set G) D))) dcSet := by
    intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro g hg₁ hg₂
    simp only [dcSet, Finset.mem_filter, Finset.mem_univ, true_and,
      DoubleCoset.mem_quotToDoubleCoset_iff] at hg₁ hg₂
    exact hne (hg₁.symm.trans hg₂)
  have hpart_univ : Finset.biUnion (Finset.univ : Finset (DoubleCoset.Quotient (H : Set G) D))
      dcSet = Finset.univ := by
    ext g
    simp only [dcSet, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter,
      DoubleCoset.mem_quotToDoubleCoset_iff, true_and, iff_true]
    exact ⟨DoubleCoset.mk H D g, rfl⟩
  have hcb_fin : ∀ g : G, (MulAut.conj g • (⊥ : Subgroup G)) = ⊥ := fun g ↦ by
    rw [← TauCeti.map_conj_eq_conj_smul, Subgroup.map_bot]
  have hfin_supp_fin : Function.support (fun k : ℕ ↦
      Nat.card G * Nat.card (w.asIdeal.ramificationGroup G k) -
        ∑ g : G, Nat.card ((MulAut.conj g • w.asIdeal.ramificationGroup G k) ⊓ H :
          Subgroup G)) ⊆ (Finset.range N : Set ℕ) := fun k hk ↦ by
    by_contra hlt
    simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hlt
    apply hk
    dsimp only
    rw [hN k hlt, Subgroup.card_bot, mul_one]
    simp [hcb_fin, ← Nat.card_eq_fintype_card]
  calc ∑ q : DoubleCoset.Quotient (H : Set G) D,
        Nat.card H * Nat.card I *
          ((H.relIndex (MulAut.conj (r q) • D) / H.relIndex (MulAut.conj (r q) • I)) *
            ((∑ᶠ k : ℕ, (Nat.card (w.asIdeal.ramificationGroup G k) -
              Nat.card (MulAut.conj (r q) • w.asIdeal.ramificationGroup G k ⊓ H : Subgroup G))) /
                Nat.card (MulAut.conj (r q) • I ⊓ H : Subgroup G)))
      = ∑ q : DoubleCoset.Quotient (H : Set G) D,
          ∑ g ∈ dcSet q,
            ∑ k ∈ Finset.range N, (Nat.card (w.asIdeal.ramificationGroup G k) -
              Nat.card (MulAut.conj g • w.asIdeal.ramificationGroup G k ⊓ H : Subgroup G)) :=
        Finset.sum_congr rfl fun q _ ↦ hterm_eq q
    _ = ∑ g : G, ∑ k ∈ Finset.range N, (Nat.card (w.asIdeal.ramificationGroup G k) -
          Nat.card (MulAut.conj g • w.asIdeal.ramificationGroup G k ⊓ H : Subgroup G)) := by
        rw [← Finset.sum_biUnion hpart_disj, hpart_univ]
    _ = ∑ k ∈ Finset.range N, ∑ g : G, (Nat.card (w.asIdeal.ramificationGroup G k) -
          Nat.card (MulAut.conj g • w.asIdeal.ramificationGroup G k ⊓ H : Subgroup G)) :=
        Finset.sum_comm
    _ = ∑ k ∈ Finset.range N, (Nat.card G * Nat.card (w.asIdeal.ramificationGroup G k) -
          ∑ g : G, Nat.card ((MulAut.conj g • w.asIdeal.ramificationGroup G k) ⊓ H :
            Subgroup G)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hle : ∀ g : G, Nat.card ((MulAut.conj g • w.asIdeal.ramificationGroup G k) ⊓ H :
            Subgroup G) ≤ Nat.card (w.asIdeal.ramificationGroup G k) := fun g ↦ by
          calc Nat.card ((MulAut.conj g • w.asIdeal.ramificationGroup G k) ⊓ H : Subgroup G)
              ≤ Nat.card (MulAut.conj g • w.asIdeal.ramificationGroup G k : Subgroup G) :=
                Subgroup.card_le_of_le inf_le_left
            _ = Nat.card (w.asIdeal.ramificationGroup G k) := by
                rw [← TauCeti.map_conj_eq_conj_smul]
                exact Subgroup.card_mapSubgroup _ (MulAut.conj g)
        have hz := Finset.sum_tsub_distrib (s := (Finset.univ : Finset G))
          (f := fun _ ↦ Nat.card (w.asIdeal.ramificationGroup G k))
          (g := fun g ↦ Nat.card ((MulAut.conj g • w.asIdeal.ramificationGroup G k) ⊓ H :
            Subgroup G))
          (fun g _ ↦ hle g)
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at hz
        exact hz
    _ = ∑ᶠ k : ℕ, (Nat.card G * Nat.card (w.asIdeal.ramificationGroup G k) -
          ∑ g : G, Nat.card ((MulAut.conj g • w.asIdeal.ramificationGroup G k) ⊓ H :
            Subgroup G)) :=
        (finsum_eq_sum_of_support_subset _ hfin_supp_fin).symm

private lemma multiplicity_relDiscr_fixedField_bot_eq_dihedral
    {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (φ : (L ≃ₐ[ℚ] L) ≃* DihedralGroup p) (i : ZMod p)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    let H_F := (TauCeti.dihedralRotations p).comap φ.toMonoidHom
    let H_K := (Subgroup.zpowers (DihedralGroup.sr i)).comap φ.toMonoidHom
    multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 ℚ) (𝓞 ↥(fixedField (⊥ : Subgroup (L ≃ₐ[ℚ] L))))) =
      multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 ℚ) (𝓞 ↥(fixedField H_F))) +
        2 * multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 ℚ) (𝓞 ↥(fixedField H_K))) := by
  classical
  let _ : NeZero p := ⟨hp.ne_zero⟩
  intro H_F H_K
  obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 ℚ) (𝓞 L) v
  have _ : w.asIdeal.LiesOver v.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal hw).symm⟩
  let G := L ≃ₐ[ℚ] L
  let I := w.asIdeal.inertia G
  have hI_pos : 0 < Nat.card I := Nat.card_pos
  have hcard_F : Nat.card H_F = p := by
    have hsub : H_F ≃* TauCeti.dihedralRotations p :=
      { toFun := fun ⟨g, hg⟩ ↦ ⟨φ g, hg⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨φ.symm x, by simpa [H_F] using hx⟩
        left_inv := fun ⟨g, _⟩ ↦ by simp
        right_inv := fun ⟨x, _⟩ ↦ by simp
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul φ _ _) }
    rw [Nat.card_congr hsub.toEquiv, TauCeti.card_dihedralRotations]
  have hcard_K : Nat.card H_K = 2 := by
    have hsub : H_K ≃* Subgroup.zpowers (DihedralGroup.sr i) :=
      { toFun := fun ⟨g, hg⟩ ↦ ⟨φ g, hg⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨φ.symm x, by simpa [H_K] using hx⟩
        left_inv := fun ⟨g, _⟩ ↦ by simp
        right_inv := fun ⟨x, _⟩ ↦ by simp
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul φ _ _) }
    rw [Nat.card_congr hsub.toEquiv, Nat.card_zpowers, DihedralGroup.orderOf_sr]
  have h_bot := card_mul_inertia_mul_multiplicity_relDiscr_fixedField v w (⊥ : Subgroup G)
  have h_F := card_mul_inertia_mul_multiplicity_relDiscr_fixedField v w H_F
  have h_K := card_mul_inertia_mul_multiplicity_relDiscr_fixedField v w H_K
  have hterm_id : ∀ k : ℕ,
      p * (Nat.card G * Nat.card (w.asIdeal.ramificationGroup G k) -
        ∑ g : G, Nat.card ((MulAut.conj g • w.asIdeal.ramificationGroup G k) ⊓
          (⊥ : Subgroup G) : Subgroup G)) =
        (Nat.card G * Nat.card (w.asIdeal.ramificationGroup G k) -
          ∑ g : G, Nat.card ((MulAut.conj g • w.asIdeal.ramificationGroup G k) ⊓ H_F :
            Subgroup G)) +
        p * (Nat.card G * Nat.card (w.asIdeal.ramificationGroup G k) -
          ∑ g : G, Nat.card ((MulAut.conj g • w.asIdeal.ramificationGroup G k) ⊓ H_K :
            Subgroup G)) := fun k ↦ by
    let J := φ.mapSubgroup (w.asIdeal.ramificationGroup G k)
    have hG_eq : Nat.card G = Nat.card (DihedralGroup p) := Nat.card_congr φ.toEquiv
    have hJ_eq : Nat.card (w.asIdeal.ramificationGroup G k) = Nat.card J :=
      (Subgroup.card_mapSubgroup (w.asIdeal.ramificationGroup G k) φ).symm
    have hinf_eq : ∀ (A : Subgroup (DihedralGroup p)) (H : Subgroup G),
        (H = A.comap φ.toMonoidHom) →
        ∑ g : G, Nat.card ((MulAut.conj g • w.asIdeal.ramificationGroup G k) ⊓ H : Subgroup G) =
          ∑ d : DihedralGroup p,
            Nat.card ((MulAut.conj d • J) ⊓ A : Subgroup (DihedralGroup p)) := by
      intro A H hHA
      subst hHA
      rw [← φ.toEquiv.sum_comp (fun d : DihedralGroup p ↦
        Nat.card ((MulAut.conj d • J) ⊓ A : Subgroup (DihedralGroup p)))]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hmap_inf :
          φ.mapSubgroup
            ((MulAut.conj g • w.asIdeal.ramificationGroup G k) ⊓ A.comap φ.toMonoidHom) =
              (MulAut.conj (φ g) • J) ⊓ A := by
        ext x
        simp only [MulEquiv.coe_mapSubgroup, Subgroup.mem_map, Subgroup.mem_inf,
          Subgroup.mem_comap, Subgroup.mem_smul_pointwise_iff_exists, J]
        constructor
        · rintro ⟨y, ⟨⟨z, hz, hyz⟩, hyA⟩, rfl⟩
          refine ⟨⟨φ z, ⟨z, hz, rfl⟩, ?_⟩, hyA⟩
          rw [← hyz]; simp [map_mul, map_inv]
        · rintro ⟨⟨d, ⟨z, hz, rfl⟩, hdx⟩, hxA⟩
          rw [MulAut.smul_def, MulAut.conj_apply] at hdx
          change φ.toMonoidHom g * φ.toMonoidHom z * (φ.toMonoidHom g)⁻¹ = x at hdx
          refine ⟨g * z * g⁻¹, ⟨⟨z, hz, rfl⟩, ?_⟩, ?_⟩
          · rw [map_mul, map_mul, map_inv, hdx]; exact hxA
          · rw [map_mul, map_mul, map_inv]; exact hdx
      have hcard_lhs := Subgroup.card_mapSubgroup
        ((MulAut.conj g • w.asIdeal.ramificationGroup G k) ⊓ A.comap φ.toMonoidHom) φ
      rw [hmap_inf] at hcard_lhs
      exact hcard_lhs.symm
    have hb0 : (⊥ : Subgroup G) = (⊥ : Subgroup (DihedralGroup p)).comap φ.toMonoidHom := by
      ext g; simp
    rw [hG_eq, hJ_eq, hinf_eq ⊥ (⊥ : Subgroup G) hb0, hinf_eq _ H_F rfl, hinf_eq _ H_K rfl]
    exact dihedral_subgroup_double_sum_identity hp hp2 i J
  let _ : FaithfulSMul G (𝓞 L) := IsGaloisGroup.faithful (𝓞 ℚ)
  obtain ⟨N, hN⟩ := Ideal.exists_forall_ramificationGroup_eq_bot (G := G) w.isPrime.ne_top
  have hcb_sup : ∀ g : G, (MulAut.conj g • (⊥ : Subgroup G)) = ⊥ := fun g ↦ by
    rw [← TauCeti.map_conj_eq_conj_smul, Subgroup.map_bot]
  have hfin_supp : ∀ H : Subgroup G,
      Function.support (fun k : ℕ ↦
        Nat.card G * Nat.card (w.asIdeal.ramificationGroup G k) -
          ∑ g : G, Nat.card ((MulAut.conj g • w.asIdeal.ramificationGroup G k) ⊓ H :
            Subgroup G)) ⊆ (Finset.range N : Set ℕ) := fun H k hk ↦ by
    by_contra hlt
    simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hlt
    apply hk
    dsimp only
    rw [hN k hlt, Subgroup.card_bot, mul_one]
    simp [hcb_sup, ← Nat.card_eq_fintype_card]
  have hsum_id : p * (Nat.card (⊥ : Subgroup G) * Nat.card I *
        multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 ℚ) (𝓞 ↥(fixedField (⊥ : Subgroup G))))) =
      Nat.card H_F * Nat.card I *
        multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 ℚ) (𝓞 ↥(fixedField H_F))) +
      p * (Nat.card H_K * Nat.card I *
        multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 ℚ) (𝓞 ↥(fixedField H_K)))) := by
    rw [h_bot, h_F, h_K,
      finsum_eq_sum_of_support_subset _ (hfin_supp ⊥),
      finsum_eq_sum_of_support_subset _ (hfin_supp H_F),
      finsum_eq_sum_of_support_subset _ (hfin_supp H_K),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hterm_id k
  rw [Subgroup.card_bot, one_mul, hcard_F, hcard_K] at hsum_id
  have hcancel : (p * Nat.card I) *
      multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 ℚ) (𝓞 ↥(fixedField (⊥ : Subgroup G)))) =
      (p * Nat.card I) *
        (multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 ℚ) (𝓞 ↥(fixedField H_F))) +
          2 * multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 ℚ) (𝓞 ↥(fixedField H_K)))) := by
    nlinarith
  exact Nat.mul_left_cancel (mul_pos hp.pos hI_pos) hcancel

/-- **Dihedral discriminant factorization**: for an odd prime `p`, a Galois `D_p`-extension
`L / ℚ` with `φ : Gal(L/ℚ) ≃* DihedralGroup p`, quadratic subfield `F = L^{C_p}`, and
degree-`p` subfield `K = L^{⟨sr i⟩}`,
$$|d_L| = |d_F| \cdot |d_K|^2.$$ -/
theorem natAbs_discr_eq_mul_sq_of_dihedral {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (φ : (L ≃ₐ[ℚ] L) ≃* DihedralGroup p) (i : ZMod p) :
    let H_F := (TauCeti.dihedralRotations p).comap φ.toMonoidHom
    let H_K := (Subgroup.zpowers (DihedralGroup.sr i)).comap φ.toMonoidHom
    (NumberField.discr L).natAbs =
      (NumberField.discr (fixedField H_F)).natAbs *
        (NumberField.discr (fixedField H_K)).natAbs ^ 2 := by
  intro H_F H_K
  let F := fixedField H_F
  let K := fixedField H_K
  let E_bot := fixedField (⊥ : Subgroup (L ≃ₐ[ℚ] L))
  have hrel_eq : TauCeti.relDiscr (𝓞 ℚ) (𝓞 ↥E_bot) =
      TauCeti.relDiscr (𝓞 ℚ) (𝓞 F) * TauCeti.relDiscr (𝓞 ℚ) (𝓞 K) ^ 2 := by
    rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity (TauCeti.relDiscr_ne_bot (A := 𝓞 ℚ)),
      ← Ideal.finprod_heightOneSpectrum_pow_multiplicity
        (mul_ne_zero (TauCeti.relDiscr_ne_bot (A := 𝓞 ℚ))
          (pow_ne_zero 2 (TauCeti.relDiscr_ne_bot (A := 𝓞 ℚ))))]
    refine finprod_congr fun v ↦ congrArg (v.asIdeal ^ ·) ?_
    have hv_prime : Prime v.asIdeal := v.prime
    have hfin_prod :
        FiniteMultiplicity v.asIdeal (TauCeti.relDiscr (𝓞 ℚ) (𝓞 F) *
          TauCeti.relDiscr (𝓞 ℚ) (𝓞 K) ^ 2) :=
      .of_prime_left hv_prime (mul_ne_zero (TauCeti.relDiscr_ne_bot (A := 𝓞 ℚ))
        (pow_ne_zero 2 (TauCeti.relDiscr_ne_bot (A := 𝓞 ℚ))))
    have hfin_F : FiniteMultiplicity v.asIdeal (TauCeti.relDiscr (𝓞 ℚ) (𝓞 F)) :=
      .of_prime_left hv_prime (TauCeti.relDiscr_ne_bot (A := 𝓞 ℚ))
    have hfin_K : FiniteMultiplicity v.asIdeal (TauCeti.relDiscr (𝓞 ℚ) (𝓞 K)) :=
      .of_prime_left hv_prime (TauCeti.relDiscr_ne_bot (A := 𝓞 ℚ))
    have hmul_v :
        multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 ℚ) (𝓞 F) *
          TauCeti.relDiscr (𝓞 ℚ) (𝓞 K) ^ 2) =
          multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 ℚ) (𝓞 F)) +
            2 * multiplicity v.asIdeal (TauCeti.relDiscr (𝓞 ℚ) (𝓞 K)) := by
      rw [← Nat.cast_inj (R := ℕ∞), ← hfin_prod.emultiplicity_eq_multiplicity,
        emultiplicity_mul hv_prime, emultiplicity_pow hv_prime, Nat.cast_add, Nat.cast_mul,
        hfin_F.emultiplicity_eq_multiplicity, hfin_K.emultiplicity_eq_multiplicity,
        Nat.cast_ofNat]
    rw [hmul_v]
    exact multiplicity_relDiscr_fixedField_bot_eq_dihedral hp hp2 φ i v
  have he_bot : ↥E_bot ≃+* L :=
    ((IntermediateField.equivOfEq
      (IntermediateField.fixedField_bot (F := ℚ) (E := L))).trans
      IntermediateField.topEquiv).toRingEquiv
  have hL_eq : (NumberField.discr L).natAbs = (NumberField.discr ↥E_bot).natAbs :=
    congrArg Int.natAbs (NumberField.discr_eq_discr_of_ringEquiv (K := ↥E_bot) (L := L) he_bot).symm
  have hnorm_bot : Ideal.absNorm (TauCeti.relDiscr (𝓞 ℚ) (𝓞 ↥E_bot)) =
      (NumberField.discr ↥E_bot).natAbs := by
    have h := NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr ℚ ↥E_bot
    rw [Rat.numberField_discr] at h
    simpa only [Int.natAbs_one, one_pow, one_mul] using h.symm
  have hnorm_F : Ideal.absNorm (TauCeti.relDiscr (𝓞 ℚ) (𝓞 F)) = (NumberField.discr F).natAbs := by
    have h := NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr ℚ F
    rw [Rat.numberField_discr] at h
    simpa only [Int.natAbs_one, one_pow, one_mul] using h.symm
  have hnorm_K : Ideal.absNorm (TauCeti.relDiscr (𝓞 ℚ) (𝓞 K)) = (NumberField.discr K).natAbs := by
    have h := NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr ℚ K
    rw [Rat.numberField_discr] at h
    simpa only [Int.natAbs_one, one_pow, one_mul] using h.symm
  have hN := congrArg Ideal.absNorm hrel_eq
  rw [map_mul, map_pow, hnorm_bot, hnorm_F, hnorm_K] at hN
  exact hL_eq.trans hN

end DiscriminantFactorization

end Papers.arxiv_2309_07204
