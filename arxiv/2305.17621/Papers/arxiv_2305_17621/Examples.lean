module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sekhar Jyoti Baishya, "On groups with same
   number of centralizers", arXiv:2305.17621, https://arxiv.org/abs/2305.17621, DOI:
   https://doi.org/10.1080/00927872.2023.2210666. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Centralizer.Counting
public import PaperLib.GroupTheory.Centralizer.PrimeQuotient
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

import PaperLib.GroupTheory.Centralizer.SmallCount
import PaperLib.GroupTheory.Centralizer.SmallCountNine
import PaperLib.GroupTheory.SpecificGroups.Affine
import Papers.arxiv_2305_17621.SmallCentralizer

/-!
# Section 3 (Sharpness Remarks): Concrete Counterexamples and Witnesses

Formalization of the concrete sharpness examples accompanying Theorem `\label{c1}` and Proposition
`\label{ppp1}` in Section 3 of S. J. Baishya, *On groups with same number of centralizers*
(`arXiv:2305.17621`), `main.tex` (lines 384 and 401).

All declarations live inside `namespace Papers.arxiv_2305_17621` and are stated directly on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Group.HasCentralizerCount`,
`Group.IsIsoclinic`, `QuaternionGroup`, `TauCeti.AffineGroup`, `DihedralGroup`,
`alternatingGroup`).

## Main declarations

* `rem_small_centralizer_subgroup_sharpness`:
  - `QuaternionGroup 4` ($Q_{16}$, $6$-centralizer) has a $4$-centralizer subgroup ($\cong Q_8$)
    not isoclinic to it;
  - `TauCeti.AffineGroup (ZMod 5)` ($(C_4, C_5)$, $7$-centralizer) has a $7$-centralizer subgroup
    of order $10$ not isoclinic to it;
  - `QuaternionGroup 6` ($Q_{24}$, $8$-centralizer) has a $4$-centralizer subgroup ($\cong Q_8$);
  - `TauCeti.AffineGroup (ZMod 7)` ($(C_6, C_7)$, $9$-centralizer) has a $9$-centralizer subgroup
    of order $21$ not isoclinic to it.
* `rem_six_centralizer_nonisomorphic_commutators`: `DihedralGroup 8` ($D_{16}$) and
  `alternatingGroup (Fin 4)` ($A_4$) are both $6$-centralizer groups with
  $[D_{16}, D_{16}] \cong C_4$, $[A_4, A_4] \cong C_2 \times C_2$, and non-isomorphic derived
  subgroups.

## Source correspondence

`main.tex` (`arXiv:2305.17621`):

* Section 3 sharpness remarks (line 384): `rem_small_centralizer_subgroup_sharpness`.
* Section 3 derived-subgroup sharpness remark (line 401):
  `rem_six_centralizer_nonisomorphic_commutators`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_17621

open scoped commutatorElement IsMulCommutative

/-! ### 1. Private Concrete Embeddings and Centralizer-Count Lemmas -/

section ConcreteHelpers

private def quaternionTwoToFour : QuaternionGroup 2 →* QuaternionGroup 4 where
  toFun
    | .a i => .a (2 * i.val)
    | .xa i => .xa (2 * i.val)
  map_one' := by decide
  map_mul' := by decide

private lemma quaternionTwoToFour_injective : Function.Injective quaternionTwoToFour := by
  decide

private def quaternionTwoToSix : QuaternionGroup 2 →* QuaternionGroup 6 where
  toFun
    | .a i => .a (3 * i.val)
    | .xa i => .xa (3 * i.val)
  map_one' := by decide
  map_mul' := by decide

private lemma quaternionTwoToSix_injective : Function.Injective quaternionTwoToSix := by
  decide

private lemma natCard_comap_rightHom_affineGroup {p : ℕ} (hp : p.Prime)
    (U : Subgroup (ZMod p)ˣ) :
    Nat.card ↥(U.comap (SemidirectProduct.rightHom :
      TauCeti.AffineGroup (ZMod p) →* (ZMod p)ˣ)) = p * Nat.card ↥U := by
  have : Fact p.Prime := ⟨hp⟩
  let π : TauCeti.AffineGroup (ZMod p) →* (ZMod p)ˣ := SemidirectProduct.rightHom
  let M : Subgroup (TauCeti.AffineGroup (ZMod p)) := U.comap π
  let f : M ≃ Multiplicative (ZMod p) × U :=
    { toFun := fun ⟨g, hg⟩ ↦ (g.left, ⟨g.right, hg⟩)
      invFun := fun ⟨b, ⟨u, hu⟩⟩ ↦ ⟨⟨b, u⟩, hu⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr f, Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma center_comap_rightHom_affineGroup_eq_bot {p : ℕ} (hp : p.Prime)
    (U : Subgroup (ZMod p)ˣ) (hU : Nontrivial U) :
    Subgroup.center (U.comap (SemidirectProduct.rightHom :
      TauCeti.AffineGroup (ZMod p) →* (ZMod p)ˣ)) = ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  let π : TauCeti.AffineGroup (ZMod p) →* (ZMod p)ˣ := SemidirectProduct.rightHom
  let M : Subgroup (TauCeti.AffineGroup (ZMod p)) := U.comap π
  obtain ⟨⟨u, huU⟩, hu1⟩ := exists_ne (1 : U)
  have hu_ne : (u : ZMod p) ≠ 1 := fun h1 ↦ hu1 (Subtype.ext (Units.ext h1))
  rw [eq_bot_iff]
  rintro ⟨⟨b, a⟩, haU⟩ hZ
  have hcomm_tr :
      (⟨b, a⟩ : TauCeti.AffineGroup (ZMod p)) * ⟨Multiplicative.ofAdd 1, 1⟩ =
      ⟨Multiplicative.ofAdd 1, 1⟩ * ⟨b, a⟩ := by
    have hxM : (⟨Multiplicative.ofAdd 1, 1⟩ : TauCeti.AffineGroup (ZMod p)) ∈ M := by
      change (1 : (ZMod p)ˣ) ∈ U; exact U.one_mem
    exact congrArg Subtype.val
      (Subgroup.mem_center_iff.mp hZ ⟨⟨Multiplicative.ofAdd 1, 1⟩, hxM⟩).symm
  have ha1 : a = 1 := by
    have h1 := congrArg (fun g : TauCeti.AffineGroup (ZMod p) ↦ g.left.toAdd) hcomm_tr
    simp only [SemidirectProduct.mul_left, toAdd_mul, TauCeti.affineAction_apply_toAdd,
      toAdd_ofAdd, mul_one, Units.val_one, one_mul] at h1
    have h1' : (a : ZMod p) = 1 :=
      add_left_cancel (a := b.toAdd) (by simpa [add_comm] using h1)
    exact Units.ext h1'
  have hcomm_u :
      (⟨b, a⟩ : TauCeti.AffineGroup (ZMod p)) * ⟨1, u⟩ = ⟨1, u⟩ * ⟨b, a⟩ := by
    have huM : (⟨1, u⟩ : TauCeti.AffineGroup (ZMod p)) ∈ M := huU
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hZ ⟨⟨1, u⟩, huM⟩).symm
  have hb0 : b.toAdd = 0 := by
    have h2 := congrArg (fun g : TauCeti.AffineGroup (ZMod p) ↦ g.left.toAdd) hcomm_u
    simp only [SemidirectProduct.mul_left, toAdd_mul, TauCeti.affineAction_apply_toAdd,
      toAdd_one, mul_zero, add_zero, zero_add] at h2
    have hsub : ((u : ZMod p) - 1) * b.toAdd = 0 := by
      rw [sub_mul, one_mul, sub_eq_zero]; exact h2.symm
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hu_ne)
  exact Subgroup.mem_bot.mpr (Subtype.ext (SemidirectProduct.ext (Multiplicative.ext hb0) ha1))

private lemma hasCentralizerCount_dihedralGroup_eight :
    Group.HasCentralizerCount (DihedralGroup 8) 6 := by
  let φ : DihedralGroup 8 →* DihedralGroup 4 :=
    { toFun := fun
        | .r i => .r (ZMod.castHom (show 4 ∣ 8 by decide) (ZMod 4) i)
        | .sr i => .sr (ZMod.castHom (show 4 ∣ 8 by decide) (ZMod 4) i)
      map_one' := by change DihedralGroup.r (ZMod.castHom _ _ 0) = DihedralGroup.r 0; simp
      map_mul' := fun x y ↦ by cases x <;> cases y <;> simp [map_add, map_sub] }
  have hsurj : Function.Surjective φ := fun y ↦ by
    cases y with
    | r j =>
      refine ⟨.r (j.val : ZMod 8), ?_⟩
      change DihedralGroup.r (ZMod.castHom (show 4 ∣ 8 by decide) (ZMod 4) (j.val : ZMod 8)) = _
      simp
    | sr j =>
      refine ⟨.sr (j.val : ZMod 8), ?_⟩
      change DihedralGroup.sr (ZMod.castHom (show 4 ∣ 8 by decide) (ZMod 4) (j.val : ZMod 8)) = _
      simp
  have hker : φ.ker = Subgroup.center (DihedralGroup 8) := by
    ext x
    constructor
    · intro hx
      rw [Subgroup.mem_center_iff]
      intro y
      cases x with
      | r i =>
        have hi : ZMod.castHom (show 4 ∣ 8 by decide) (ZMod 4) i = 0 :=
          DihedralGroup.r.inj (MonoidHom.mem_ker.mp hx)
        have h2i : i + i = 0 := by revert i hi; decide
        cases y with
        | r j => simp [add_comm]
        | sr j =>
          change DihedralGroup.sr (j + i) = DihedralGroup.sr (j - i)
          congr 1; rw [eq_sub_iff_add_eq, add_assoc, h2i, add_zero]
      | sr i =>
        have hsr : DihedralGroup.sr (ZMod.castHom (show 4 ∣ 8 by decide) (ZMod 4) i) =
            DihedralGroup.r 0 := MonoidHom.mem_ker.mp hx
        exact nomatch hsr
    · intro hx
      rw [MonoidHom.mem_ker]
      have hcomm := Subgroup.mem_center_iff.mp hx
      cases x with
      | r i =>
        have h2i : i = -i := by simpa using DihedralGroup.sr.inj (hcomm (.sr 0))
        have hi : ZMod.castHom (show 4 ∣ 8 by decide) (ZMod 4) i = 0 := by revert i h2i; decide
        exact congrArg DihedralGroup.r hi
      | sr i =>
        have h' : i - 1 = i + 1 := DihedralGroup.sr.inj (hcomm (.r 1))
        have h1 : (-1 : ZMod 8) = 1 :=
          add_left_cancel (a := i) (by simpa [sub_eq_add_neg] using h')
        exact absurd h1 (by decide)
  let eQ : DihedralGroup 8 ⧸ Subgroup.center (DihedralGroup 8) ≃* DihedralGroup 4 :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
  exact (Group.isCAGroup_and_hasCentralizerCount_of_quotient_center_dihedral (by decide) eQ).2

private def kleinSubgroupA4 : Subgroup (alternatingGroup (Fin 4)) where
  carrier := {g | g ^ 2 = 1}
  mul_mem' := by decide
  one_mem' := by decide
  inv_mem' := by decide

private instance : DecidablePred (· ∈ kleinSubgroupA4) :=
  fun g ↦ inferInstanceAs (Decidable (g ^ 2 = 1))

private lemma card_kleinSubgroupA4 : Nat.card ↥kleinSubgroupA4 = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

private lemma hasCentralizerCount_alternatingGroup_fin_four :
    Group.HasCentralizerCount (alternatingGroup (Fin 4)) 6 := by
  have hZ : Subgroup.center (alternatingGroup (Fin 4)) = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    have hcomm : ∀ x : alternatingGroup (Fin 4), x * g = g * x := Subgroup.mem_center_iff.mp hg
    exact Subgroup.mem_bot.mpr ((by decide :
      ∀ a : alternatingGroup (Fin 4), (∀ x, x * a = a * x) → a = 1) g hcomm)
  have hK_norm : kleinSubgroupA4.Normal := ⟨fun g hg x ↦ by
    change (x * g * x⁻¹) ^ 2 = 1
    rw [conj_pow, show g ^ 2 = 1 from hg, mul_one, mul_inv_cancel]⟩
  have hK_comm : IsMulCommutative kleinSubgroupA4 := ⟨⟨fun a b ↦ Subtype.ext <|
    (by decide : ∀ x y : alternatingGroup (Fin 4), x ^ 2 = 1 → y ^ 2 = 1 → x * y = y * x)
      a.1 b.1 a.2 b.2⟩⟩
  have hA4_card : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hK_idx : kleinSubgroupA4.index = 3 := by
    have hm := kleinSubgroupA4.card_mul_index
    rw [card_kleinSubgroupA4, hA4_card] at hm; omega
  have hZK : Subgroup.center (alternatingGroup (Fin 4)) < kleinSubgroupA4 := by
    rw [hZ, bot_lt_iff_ne_bot]
    intro hbot
    have h1 : Nat.card ↥kleinSubgroupA4 = 1 := by rw [hbot]; exact Subgroup.card_bot
    have h4 := card_kleinSubgroupA4; omega
  have hdisj : ∀ x : alternatingGroup (Fin 4), x ∉ kleinSubgroupA4 →
      Subgroup.centralizer ({x} : Set (alternatingGroup (Fin 4))) ⊓ kleinSubgroupA4 =
        Subgroup.center (alternatingGroup (Fin 4)) := by
    intro x hx
    rw [hZ, eq_bot_iff]
    intro y ⟨hyC, hyK⟩
    have hxy : x * y = y * x := (Subgroup.mem_centralizer_singleton_iff.mp hyC).symm
    by_contra hy1
    have hxC : x ∈ Subgroup.centralizer ({y} : Set (alternatingGroup (Fin 4))) :=
      Subgroup.mem_centralizer_singleton_iff.mpr hxy
    have hK_le : kleinSubgroupA4 ≤ Subgroup.centralizer ({y} : Set (alternatingGroup (Fin 4))) :=
      fun z hz ↦ Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg Subtype.val (@mul_comm' _ _ hK_comm ⟨z, hz⟩ ⟨y, hyK⟩))
    have hlt : kleinSubgroupA4 < Subgroup.centralizer ({y} : Set (alternatingGroup (Fin 4))) :=
      lt_of_le_of_ne hK_le fun heq ↦ hx (heq ▸ hxC)
    have hgt4 : 4 < Nat.card ↥(Subgroup.centralizer ({y} : Set (alternatingGroup (Fin 4)))) := by
      have hle4 : Nat.card ↥kleinSubgroupA4 ≤
          Nat.card ↥(Subgroup.centralizer ({y} : Set (alternatingGroup (Fin 4)))) :=
        Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hK_le)
      have hne4 : Nat.card ↥(Subgroup.centralizer ({y} : Set (alternatingGroup (Fin 4)))) ≠
          Nat.card ↥kleinSubgroupA4 := fun hcard ↦
        hlt.ne (Subgroup.eq_of_le_of_card_ge hK_le hcard.le)
      rw [card_kleinSubgroupA4] at hle4 hne4
      omega
    have hdvd : Nat.card ↥(Subgroup.centralizer ({y} : Set (alternatingGroup (Fin 4)))) ∣ 12 :=
      hA4_card ▸ Subgroup.card_subgroup_dvd_card _
    have htop : Subgroup.centralizer ({y} : Set (alternatingGroup (Fin 4))) = ⊤ := by
      have h6_or_12 :
          Nat.card ↥(Subgroup.centralizer ({y} : Set (alternatingGroup (Fin 4)))) = 6 ∨
          Nat.card ↥(Subgroup.centralizer ({y} : Set (alternatingGroup (Fin 4)))) = 12 := by
        have hpos : 0 < Nat.card ↥(Subgroup.centralizer ({y} : Set (alternatingGroup (Fin 4)))) :=
          Nat.card_pos
        have hle : Nat.card ↥(Subgroup.centralizer ({y} : Set (alternatingGroup (Fin 4)))) ≤ 12 :=
          Nat.le_of_dvd (by decide) hdvd
        set m := Nat.card ↥(Subgroup.centralizer ({y} : Set (alternatingGroup (Fin 4))))
        interval_cases m <;> simp_all
      rcases h6_or_12 with h6 | h12
      · exfalso
        have h4d : Nat.card ↥kleinSubgroupA4 ∣
            Nat.card ↥(Subgroup.centralizer ({y} : Set (alternatingGroup (Fin 4)))) :=
          Subgroup.card_dvd_of_le hK_le
        rw [card_kleinSubgroupA4, h6] at h4d
        exact absurd h4d (by decide)
      · exact Subgroup.eq_top_of_card_eq _ (h12.trans hA4_card.symm)
    have hyZ : y ∈ Subgroup.center (alternatingGroup (Fin 4)) :=
      Subgroup.mem_center_iff.mpr fun g ↦
        Subgroup.mem_centralizer_singleton_iff.mp (by rw [htop]; exact Subgroup.mem_top g)
    rw [hZ, Subgroup.mem_bot] at hyZ
    exact hy1 hyZ
  have h := Group.isCAGroup_and_hasCentralizerCount_of_abelian_normal_prime_index
    kleinSubgroupA4 hK_comm Nat.prime_three hK_idx hZK inferInstance hdisj
  have hq4 : Nat.card (kleinSubgroupA4 ⧸
      (Subgroup.center (alternatingGroup (Fin 4))).subgroupOf kleinSubgroupA4) = 4 := by
    have hbotK : (Subgroup.center (alternatingGroup (Fin 4))).subgroupOf kleinSubgroupA4 = ⊥ := by
      rw [hZ]; ext x; simp
    rw [Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hbotK).trans
      QuotientGroup.quotientBot).toEquiv, card_kleinSubgroupA4]
  simpa [hq4] using h.2

private lemma nonempty_mulEquiv_zmod_four_of_isCyclic {K : Type*} [Group K]
    [IsCyclic K] (hcard : Nat.card K = 4) :
    Nonempty (K ≃* Multiplicative (ZMod 4)) := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := K)
  have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
  have hord : orderOf g = 4 := by
    rw [← Nat.card_zpowers, htop, Subgroup.card_top, hcard]
  let f : ℤ →+ Additive K :=
    { toFun := fun k ↦ Additive.ofMul (g ^ k)
      map_zero' := by simp
      map_add' := fun a b ↦ by simp [zpow_add] }
  have hf4 : f 4 = 0 := by
    change Additive.ofMul (g ^ (4 : ℤ)) = Additive.ofMul 1
    rw [show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast, ← hord, pow_orderOf_eq_one]
  let φ : Multiplicative (ZMod 4) →* K := (ZMod.lift 4 ⟨f, hf4⟩).toMultiplicative
  have hsurj : Function.Surjective φ := fun x ↦ by
    obtain ⟨k, rfl⟩ := hg x
    refine ⟨Multiplicative.ofAdd (k : ZMod 4), ?_⟩
    change Additive.toMul (ZMod.lift 4 ⟨f, hf4⟩ (k : ZMod 4)) = g ^ k
    rw [ZMod.lift_coe]; rfl
  have hbij : Function.Bijective φ := by
    let _ := Fintype.ofFinite K
    have hc : Fintype.card (Multiplicative (ZMod 4)) = Fintype.card K := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard]
      exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 4)
    exact (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hsurj, hc⟩
  exact ⟨(MulEquiv.ofBijective φ hbij).symm⟩

end ConcreteHelpers

/-! ### 2. Concrete Sharpness Remarks from Section 3 -/

section SharpnessRemarks

/-- Sharpness of subgroup isoclinism for `n ∈ {6, 7, 8, 9}`:
1. `QuaternionGroup 4` ($Q_{16}$) is `6`-centralizer with a `4`-centralizer subgroup not isoclinic
   to it;
2. `TauCeti.AffineGroup (ZMod 5)` is `7`-centralizer with a `7`-centralizer subgroup of order `10`
   not isoclinic to it;
3. `QuaternionGroup 6` ($Q_{24}$) is `8`-centralizer with a `4`-centralizer subgroup;
4. `TauCeti.AffineGroup (ZMod 7)` is `9`-centralizer with a `9`-centralizer subgroup of order `21`
   not isoclinic to it. -/
theorem rem_small_centralizer_subgroup_sharpness :
    (Group.HasCentralizerCount (QuaternionGroup 4) 6 ∧
      ∃ H : Subgroup (QuaternionGroup 4),
        Group.HasCentralizerCount H 4 ∧ ¬ Group.IsIsoclinic (QuaternionGroup 4) H) ∧
    (Group.HasCentralizerCount (TauCeti.AffineGroup (ZMod 5)) 7 ∧
      ∃ H : Subgroup (TauCeti.AffineGroup (ZMod 5)),
        Nat.card ↥H = 10 ∧ Group.HasCentralizerCount H 7 ∧
          ¬ Group.IsIsoclinic (TauCeti.AffineGroup (ZMod 5)) H) ∧
    (Group.HasCentralizerCount (QuaternionGroup 6) 8 ∧
      ∃ H : Subgroup (QuaternionGroup 6), Group.HasCentralizerCount H 4) ∧
    (Group.HasCentralizerCount (TauCeti.AffineGroup (ZMod 7)) 9 ∧
      ∃ H : Subgroup (TauCeti.AffineGroup (ZMod 7)),
        Nat.card ↥H = 21 ∧ Group.HasCentralizerCount H 9 ∧
          ¬ Group.IsIsoclinic (TauCeti.AffineGroup (ZMod 7)) H) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨(QuaternionGroup.isCAGroup_and_hasCentralizerCount (n := 6) (by decide)).2,
      quaternionTwoToFour.range, ?_, ?_⟩
    · let e : QuaternionGroup 2 ≃* quaternionTwoToFour.range :=
        MonoidHom.ofInjective quaternionTwoToFour_injective
      exact (Group.IsIsoclinic.of_mulEquiv e).hasCentralizerCount_iff.mp
        QuaternionGroup.hasCentralizerCount_two
    · intro hiso
      have h6 := (QuaternionGroup.isCAGroup_and_hasCentralizerCount (n := 6) (by decide)).2
      let e : QuaternionGroup 2 ≃* quaternionTwoToFour.range :=
        MonoidHom.ofInjective quaternionTwoToFour_injective
      have h4 := (Group.IsIsoclinic.of_mulEquiv e).hasCentralizerCount_iff.mp
        QuaternionGroup.hasCentralizerCount_two
      have h6' := hiso.hasCentralizerCount_iff.mp h6
      have := h6'.ncard_centSet.symm.trans h4.ncard_centSet
      omega
  · refine ⟨Group.hasCentralizerCount_affineGroup_zmod_five, ?_⟩
    let U : Subgroup (ZMod 5)ˣ := Subgroup.zpowers (-1 : (ZMod 5)ˣ)
    let M : Subgroup (TauCeti.AffineGroup (ZMod 5)) := U.comap SemidirectProduct.rightHom
    have hU2 : Nat.card ↥U = 2 := by
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (by decide : (-1 : (ZMod 5)ˣ) ^ 2 = 1) (by decide)
    have hM10 : Nat.card ↥M = 10 := by
      rw [natCard_comap_rightHom_affineGroup Nat.prime_five U, hU2]
    have hU_nontriv : Nontrivial U := Finite.one_lt_card_iff_nontrivial.mp (by rw [hU2]; decide)
    have hZM : Subgroup.center M = ⊥ :=
      center_comap_rightHom_affineGroup_eq_bot Nat.prime_five U hU_nontriv
    have hMQ10 : Nat.card (M ⧸ Subgroup.center M) = 2 * 5 := by
      rw [Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hZM).trans
        QuotientGroup.quotientBot).toEquiv, hM10]
    refine ⟨M, hM10,
      (Group.isCAGroup_and_hasCentralizerCount_of_natCard_quotient_center_eq_prime_mul_prime
        Nat.prime_two Nat.prime_five (by decide) hMQ10).2.1, fun hiso ↦ ?_⟩
    obtain ⟨eIso⟩ := (Group.isIsoclinic_iff _ _).mp hiso
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have : Nontrivial (ZMod 5)ˣ := Finite.one_lt_card_iff_nontrivial.mp
      (by rw [Nat.card_units, Nat.card_zmod]; decide)
    have hZ5 : Subgroup.center (TauCeti.AffineGroup (ZMod 5)) = ⊥ :=
      TauCeti.AffineGroup.center_eq_bot_of_nontrivial_units (ZMod 5)
    have hQ20 : Nat.card (TauCeti.AffineGroup (ZMod 5) ⧸
        Subgroup.center (TauCeti.AffineGroup (ZMod 5))) = 20 := by
      rw [Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hZ5).trans
        QuotientGroup.quotientBot).toEquiv, TauCeti.card_affineGroup, Nat.card_zmod]
    have hEq := hQ20.symm.trans ((Nat.card_congr eIso.quotCenterEquiv.toEquiv).trans hMQ10)
    change 20 = 10 at hEq
    omega
  · refine ⟨(QuaternionGroup.isCAGroup_and_hasCentralizerCount (n := 8) (by decide)).2,
      quaternionTwoToSix.range, ?_⟩
    let e : QuaternionGroup 2 ≃* quaternionTwoToSix.range :=
      MonoidHom.ofInjective quaternionTwoToSix_injective
    exact (Group.IsIsoclinic.of_mulEquiv e).hasCentralizerCount_iff.mp
      QuaternionGroup.hasCentralizerCount_two
  · refine ⟨Group.hasCentralizerCount_affineGroup_zmod_seven, ?_⟩
    have hp7 : Nat.Prime 7 := by decide
    let u2 : (ZMod 7)ˣ := Units.mkOfMulEqOne (2 : ZMod 7) (4 : ZMod 7) (by decide)
    let U : Subgroup (ZMod 7)ˣ := Subgroup.zpowers u2
    let M : Subgroup (TauCeti.AffineGroup (ZMod 7)) := U.comap SemidirectProduct.rightHom
    have hU3 : Nat.card ↥U = 3 := by
      rw [Nat.card_zpowers]
      have h3 : u2 ^ 3 = 1 := Units.ext (by decide : (2 : ZMod 7) ^ 3 = 1)
      have h1 : u2 ≠ 1 := fun h ↦ absurd (congrArg Units.val h) (by decide : (2 : ZMod 7) ≠ 1)
      exact orderOf_eq_prime h3 h1
    have : Fact (Nat.Prime 7) := ⟨hp7⟩
    have hM21 : Nat.card ↥M = 21 := by
      rw [natCard_comap_rightHom_affineGroup hp7 U, hU3]
    have hU_nontriv : Nontrivial U := Finite.one_lt_card_iff_nontrivial.mp (by rw [hU3]; decide)
    have hZM : Subgroup.center M = ⊥ := center_comap_rightHom_affineGroup_eq_bot hp7 U hU_nontriv
    have hMQ21 : Nat.card (M ⧸ Subgroup.center M) = 3 * 7 := by
      rw [Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hZM).trans
        QuotientGroup.quotientBot).toEquiv, hM21]
    refine ⟨M, hM21,
      (Group.isCAGroup_and_hasCentralizerCount_of_natCard_quotient_center_eq_prime_mul_prime
        Nat.prime_three hp7 (by decide) hMQ21).2.1, fun hiso ↦ ?_⟩
    obtain ⟨eIso⟩ := (Group.isIsoclinic_iff _ _).mp hiso
    have : Nontrivial (ZMod 7)ˣ := Finite.one_lt_card_iff_nontrivial.mp
      (by rw [Nat.card_units, Nat.card_zmod]; decide)
    have hZ7 : Subgroup.center (TauCeti.AffineGroup (ZMod 7)) = ⊥ :=
      TauCeti.AffineGroup.center_eq_bot_of_nontrivial_units (ZMod 7)
    have hQ42 : Nat.card (TauCeti.AffineGroup (ZMod 7) ⧸
        Subgroup.center (TauCeti.AffineGroup (ZMod 7))) = 42 := by
      rw [Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hZ7).trans
        QuotientGroup.quotientBot).toEquiv, TauCeti.card_affineGroup, Nat.card_zmod]
    have hEq := hQ42.symm.trans ((Nat.card_congr eIso.quotCenterEquiv.toEquiv).trans hMQ21)
    change 42 = 21 at hEq
    omega

/-- Sharpness for `n = 6` derived subgroups: `DihedralGroup 8` ($D_{16}$) and
`alternatingGroup (Fin 4)` ($A_4$) are both `6`-centralizer groups with
`[D_{16}, D_{16}] ≃* C_4`, `[A_4, A_4] ≃* C_2 × C_2`, and non-isomorphic derived subgroups. -/
theorem rem_six_centralizer_nonisomorphic_commutators :
    Group.HasCentralizerCount (DihedralGroup 8) 6 ∧
      Group.HasCentralizerCount (alternatingGroup (Fin 4)) 6 ∧
      Nonempty (_root_.commutator (DihedralGroup 8) ≃* Multiplicative (ZMod 4)) ∧
      Nonempty (_root_.commutator (alternatingGroup (Fin 4)) ≃*
        Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
      ¬ Nonempty (_root_.commutator (DihedralGroup 8) ≃*
        _root_.commutator (alternatingGroup (Fin 4))) := by
  have hD8 : Group.HasCentralizerCount (DihedralGroup 8) 6 :=
    hasCentralizerCount_dihedralGroup_eight
  have hA4 : Group.HasCentralizerCount (alternatingGroup (Fin 4)) 6 :=
    hasCentralizerCount_alternatingGroup_fin_four
  have hD8_card : Nat.card (_root_.commutator (DihedralGroup 8)) = 4 :=
    prop_small_centralizer_commutator_card (Or.inr (Or.inr (Or.inl rfl))) hD8
  have hA4_card : Nat.card (_root_.commutator (alternatingGroup (Fin 4))) = 4 :=
    prop_small_centralizer_commutator_card (Or.inr (Or.inr (Or.inl rfl))) hA4
  have hmem_r6 : (DihedralGroup.r 6 : DihedralGroup 8) ∈ _root_.commutator (DihedralGroup 8) := by
    have heq : (DihedralGroup.r 6 : DihedralGroup 8) =
        ⁅(DihedralGroup.sr 0 : DihedralGroup 8), DihedralGroup.r 1⁆ := by decide
    rw [heq]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hord_r6 :
      orderOf (⟨DihedralGroup.r 6, hmem_r6⟩ : _root_.commutator (DihedralGroup 8)) = 4 := by
    rw [← Subgroup.orderOf_coe]
    have h4 : (DihedralGroup.r 6 : DihedralGroup 8) ^ 4 = 1 := by decide
    have h1 : (DihedralGroup.r 6 : DihedralGroup 8) ^ 1 ≠ 1 := by decide
    have h2 : (DihedralGroup.r 6 : DihedralGroup 8) ^ 2 ≠ 1 := by decide
    have hdvd : orderOf (DihedralGroup.r 6 : DihedralGroup 8) ∣ 4 :=
      orderOf_dvd_iff_pow_eq_one.mpr h4
    have hpos : 0 < orderOf (DihedralGroup.r 6 : DihedralGroup 8) := orderOf_pos _
    have hle : orderOf (DihedralGroup.r 6 : DihedralGroup 8) ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    rcases (show orderOf (DihedralGroup.r 6 : DihedralGroup 8) = 1 ∨
        orderOf (DihedralGroup.r 6 : DihedralGroup 8) = 2 ∨
        orderOf (DihedralGroup.r 6 : DihedralGroup 8) = 3 ∨
        orderOf (DihedralGroup.r 6 : DihedralGroup 8) = 4 by omega) with
        hd | hd | hd | hd
    · exact absurd (hd ▸ pow_orderOf_eq_one (DihedralGroup.r 6 : DihedralGroup 8)) h1
    · exact absurd (hd ▸ pow_orderOf_eq_one (DihedralGroup.r 6 : DihedralGroup 8)) h2
    · exact absurd (hd ▸ hdvd) (by decide)
    · exact hd
  have hD8_cyc : IsCyclic (_root_.commutator (DihedralGroup 8)) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨⟨DihedralGroup.r 6, hmem_r6⟩,
        Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord_r6, hD8_card])⟩
  obtain ⟨eD8⟩ := nonempty_mulEquiv_zmod_four_of_isCyclic hD8_card
  have hA4_sq : ∀ x : _root_.commutator (alternatingGroup (Fin 4)), x ^ 2 = 1 := by
    have hK_norm : kleinSubgroupA4.Normal := ⟨fun g hg x ↦ by
      change (x * g * x⁻¹) ^ 2 = 1
      rw [conj_pow, show g ^ 2 = 1 from hg, mul_one, mul_inv_cancel]⟩
    have hA4_12 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      rw [Nat.card_eq_fintype_card]; decide
    have hQ3 : Nat.card (alternatingGroup (Fin 4) ⧸ kleinSubgroupA4) = 3 := by
      have hm := kleinSubgroupA4.card_mul_index
      rw [Subgroup.index_eq_card, card_kleinSubgroupA4, hA4_12] at hm; omega
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : IsCyclic (alternatingGroup (Fin 4) ⧸ kleinSubgroupA4) := isCyclic_of_prime_card hQ3
    have : IsMulCommutative (alternatingGroup (Fin 4) ⧸ kleinSubgroupA4) := inferInstance
    have hle : _root_.commutator (alternatingGroup (Fin 4)) ≤ kleinSubgroupA4 := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      have hq : (QuotientGroup.mk' kleinSubgroupA4) ⁅a, b⁆ = 1 := by
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact mul_comm' _ _
      exact (QuotientGroup.eq_one_iff _).mp hq
    intro x
    exact Subtype.ext (hle x.2)
  have hA4_comm : IsMulCommutative (_root_.commutator (alternatingGroup (Fin 4))) := ⟨⟨fun a b ↦ by
    have hinv : ∀ x : _root_.commutator (alternatingGroup (Fin 4)), x⁻¹ = x := fun x ↦
      inv_eq_of_mul_eq_one_right (by simpa [sq] using hA4_sq x)
    calc a * b = (a * b)⁻¹ := (hinv (a * b)).symm
      _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
      _ = b * a := by rw [hinv b, hinv a]⟩⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨eFin⟩ := Group.nonempty_mulEquiv_fin_zmod_of_pow_prime_eq_one (p := 2) (d := 2)
    hA4_card hA4_sq
  let e2 : Multiplicative (Fin 2 → ZMod 2) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
    { toFun := fun v ↦ (Multiplicative.ofAdd (v.toAdd 0), Multiplicative.ofAdd (v.toAdd 1))
      invFun := fun ab ↦ Multiplicative.ofAdd ![ab.1.toAdd, ab.2.toAdd]
      left_inv := fun v ↦ Multiplicative.toAdd.injective (funext fun i ↦ by fin_cases i <;> rfl)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl rfl
      map_mul' := fun _ _ ↦ Prod.ext rfl rfl }
  refine ⟨hD8, hA4, ⟨eD8⟩, ⟨eFin.trans e2⟩, fun ⟨e⟩ ↦ ?_⟩
  have hsq1 : (e ⟨DihedralGroup.r 6, hmem_r6⟩) ^ 2 = 1 := hA4_sq _
  have hdvd2 : orderOf (e ⟨DihedralGroup.r 6, hmem_r6⟩) ∣ 2 :=
    orderOf_dvd_iff_pow_eq_one.mpr hsq1
  rw [MulEquiv.orderOf_eq, hord_r6] at hdvd2
  exact absurd hdvd2 (by decide)

end SharpnessRemarks

end Papers.arxiv_2305_17621
