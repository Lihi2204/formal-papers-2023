/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. Burkhart, "Fixed point
   conditions for non-coprime actions", arXiv:2308.12286, https://arxiv.org/abs/2308.12286, DOI:
   https://doi.org/10.1017/prm.2023.96. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.ElementOrderSum.Basic
public import PaperLib.GroupTheory.Finite.Hall.Basic
public import PaperLib.GroupTheory.Finite.Hall.PiGroup
public import PaperLib.GroupTheory.Finite.Hall.Solvable
public import Mathlib.GroupTheory.Solvable
public import Papers.arxiv_2308_12286.Defs
public import TauCeti.GroupTheory.GroupAction.FixedPoints
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Inflation

import Mathlib.Tactic.Group

/-!
# Coprime Solvable Cohomology and Primary Decomposition (`arxiv-2308.12286`, Section 3)

Preliminary results for Section 3 (`s:nil`) of Michael C. Burkhart,
*Fixed point conditions for non-coprime actions* (`arXiv:2308.12286`,
DOI `10.1017/prm.2023.96`):
- Solvable Schur–Zassenhaus conjugacy of coprime complements
  (`exists_mem_conjAct_smul_eq_of_isSolvable_of_coprime`) and vanishing of `NonabelianH1` in the
  coprime solvable case (`subsingleton_nonabelianH1_of_isSolvable_of_coprime`).
- Characteristicity of Sylow subgroups in finite nilpotent groups
  (`sylow_characteristic_of_isNilpotent`), the primary product decomposition `\eqref{eq:prod}`
  (`prodEquiv`, `prodEquiv_one`, `prodEquiv_res`, `mem_invJNonabelian_iff_prodEquiv`), and the
  inflation–restriction exact sequence `\eqref{eq:inf_res}` (`eq_inf_res`).

## Main declarations

- `exists_mem_conjAct_smul_eq_of_isSolvable_of_coprime`
- `subsingleton_nonabelianH1_of_isSolvable_of_coprime`
- `sylow_eq_piCore_of_isNilpotent`, `sylow_characteristic_of_isNilpotent`
- `prodEquiv`, `prodEquiv_one`, `prodEquiv_res`, `mem_invJNonabelian_iff_prodEquiv`
- `eq_inf_res`

## Source correspondence

`cohomol_decomp.tex` (`s:nil`, lines 264–305, `\eqref{eq:prod}`,
`\eqref{eq:inf_res}`).

## Formalization Notes

None (all results in this module hold unconditionally; see `README.md#formalization-notes` for
downstream results in Section 3).
-/

public section

namespace Papers.arxiv_2308_12286

open scoped Pointwise
open TauCeti

/-! ### 1. Solvable Schur–Zassenhaus and Coprime `NonabelianH1` -/

section SolvableCoprime

private theorem isHallPiSubgroup_of_isComplement'_of_coprime
    {G : Type*} [Group G] [Finite G] {N J : Subgroup G}
    (hJ : N.IsComplement' J) (hcop : Nat.Coprime (Nat.card J) (Nat.card N)) :
    J.IsHallPiSubgroup {p : ℕ | p ∣ Nat.card J} := by
  refine Subgroup.IsHallSubgroup.isHallPiSubgroup_setOf_dvd ?_
  rw [Subgroup.isHallSubgroup_iff_of_finite]
  have hmul : J.index * Nat.card J = Nat.card N * Nat.card J := by
    rw [J.index_mul_card, hJ.card_mul_card]
  have hidx : J.index = Nat.card N := Nat.mul_right_cancel Nat.card_pos hmul
  rwa [hidx]

/-- **Solvable Schur–Zassenhaus conjugacy**: in a finite solvable group `G`, any two complements
`J`, `J'` of a subgroup `N` with `Nat.Coprime (Nat.card J) (Nat.card N)` are
`N`-conjugate. -/
theorem exists_mem_conjAct_smul_eq_of_isSolvable_of_coprime
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {N J J' : Subgroup G}
    (hJ : N.IsComplement' J) (hJ' : N.IsComplement' J')
    (hcop : Nat.Coprime (Nat.card J) (Nat.card N)) :
    ∃ n : N, ConjAct.toConjAct (n : G) • J = J' := by
  have hcard_eq : Nat.card J' = Nat.card J := by
    have hmul : Nat.card N * Nat.card J' = Nat.card N * Nat.card J :=
      hJ'.card_mul_card.trans hJ.card_mul_card.symm
    exact Nat.mul_left_cancel Nat.card_pos hmul
  have hhallJ : J.IsHallPiSubgroup {p : ℕ | p ∣ Nat.card J} :=
    isHallPiSubgroup_of_isComplement'_of_coprime hJ hcop
  have hhallJ' : J'.IsHallPiSubgroup {p : ℕ | p ∣ Nat.card J} := by
    have h := isHallPiSubgroup_of_isComplement'_of_coprime hJ' (hcard_eq ▸ hcop)
    simpa [hcard_eq] using h
  obtain ⟨g, hg⟩ := hhallJ.exists_conj_eq hhallJ'
  have hg' : ∃ g' : G, ConjAct.toConjAct g' • J = J' := ⟨g, hg⟩
  obtain ⟨n, hn, hconj⟩ := hJ.exists_conjAct_smul_eq_iff.mp hg'
  exact ⟨⟨n, hn⟩, hconj⟩

/-- When `N ⋊ J` is finite solvable and `Nat.Coprime (Nat.card J) (Nat.card N)`, the nonabelian
cohomology pointed set `NonabelianH1 J N` is a subsingleton. -/
theorem subsingleton_nonabelianH1_of_isSolvable_of_coprime
    {J N : Type*} [Group J] [Finite J] [TopologicalSpace J]
    [Group N] [Finite N] [TopologicalSpace N] [MulDistribMulAction J N]
    [Group.IsSolvable (N ⋊[MulDistribMulAction.toMulAut J N] J)]
    (hcop : Nat.Coprime (Nat.card J) (Nat.card N)) :
    Subsingleton (NonabelianH1 J N) := by
  constructor
  intro c₁ c₂
  induction c₁ using NonabelianH1.induction_on with | mk φ₁ =>
  induction c₂ using NonabelianH1.induction_on with | mk φ₂ =>
  rw [mk_eq_mk_iff_exists_conjAct_inl_smul_twistedGraph]
  let G := N ⋊[MulDistribMulAction.toMulAut J N] J
  let inlH : N →* G := SemidirectProduct.inl
  let N₀ : Subgroup G := inlH.range
  have _ : N₀.Normal := by
    rw [show N₀ = (SemidirectProduct.rightHom : G →* J).ker from
      SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  have h1 := isComplement'_twistedGraphOfCocycle φ₁
  have h2 := isComplement'_twistedGraphOfCocycle φ₂
  have hcardN₀ : Nat.card N₀ = Nat.card N :=
    (Nat.card_congr (Equiv.ofInjective inlH SemidirectProduct.inl_injective)).symm
  have hcardG : Nat.card G = Nat.card N * Nat.card J := by
    rw [Nat.card_congr (SemidirectProduct.equivProd : G ≃ N × J), Nat.card_prod]
  have hcard1 : Nat.card (twistedGraphOfCocycle φ₁) = Nat.card J := by
    have hmul : Nat.card N₀ * Nat.card (twistedGraphOfCocycle φ₁) = Nat.card G :=
      h1.card_mul_card
    rw [hcardN₀, hcardG] at hmul
    exact Nat.mul_left_cancel Nat.card_pos hmul
  have _ : Finite G := Finite.of_equiv (N × J) SemidirectProduct.equivProd.symm
  have hcop' : Nat.Coprime (Nat.card (twistedGraphOfCocycle φ₁)) (Nat.card N₀) := by
    rwa [hcard1, hcardN₀]
  obtain ⟨⟨x, hx⟩, hconj⟩ :=
    exists_mem_conjAct_smul_eq_of_isSolvable_of_coprime h1 h2 hcop'
  change x ∈ inlH.range at hx
  obtain ⟨n, rfl⟩ := hx
  exact ⟨n, hconj⟩

end SolvableCoprime

/-! ### 2. Characteristic Sylow Action and Primary Product `\eqref{eq:prod}` -/

section PrimaryDecomposition

private lemma isPiGroup_primeDivs_of_isPGroup {p : ℕ} (hp : 1 < p) {H : Type*} [Group H]
    (hH : IsPGroup p H) : IsPiGroup {q : ℕ | q.Prime ∧ q ∣ p} H := by
  rw [isPiGroup_iff]
  intro g
  obtain ⟨k, hk⟩ := hH g
  have hpow_ne : p ^ k ≠ 0 := pow_ne_zero k (by omega)
  have hfin : IsOfFinOrder g :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ k, Nat.pos_of_ne_zero hpow_ne, hk⟩
  refine ⟨hfin, fun q hq hdvd ↦ ⟨hq, ?_⟩⟩
  have hord : orderOf g ∣ p ^ k := orderOf_dvd_of_pow_eq_one hk
  exact hq.dvd_of_dvd_pow (hdvd.trans hord)

private lemma isPGroup_of_isPiGroup_primeDivs {p : ℕ} (hp : 1 < p) {H : Type*} [Group H]
    [Finite H] (hH : IsPiGroup {q : ℕ | q.Prime ∧ q ∣ p} H) : IsPGroup p H := by
  intro g
  refine ⟨orderOf g, orderOf_dvd_iff_pow_eq_one.mp ?_⟩
  have hord_pos : 0 < orderOf g := orderOf_pos g
  rw [← Nat.factorization_le_iff_dvd hord_pos.ne' (pow_ne_zero _ (by omega))]
  intro q
  by_cases hq_mem : q ∈ (orderOf g).primeFactors
  · have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hdvd : q ∣ orderOf g := Nat.dvd_of_mem_primeFactors hq_mem
    have hqp : q ∣ p := ((isPiGroup_iff.mp hH g).2 q hq hdvd).2
    have hfp : 1 ≤ p.factorization q := hq.factorization_pos_of_dvd (by omega) hqp
    have hle1 : (orderOf g).factorization q ≤ orderOf g := by
      have hlt : (orderOf g).factorization q < 2 ^ (orderOf g).factorization q :=
        Nat.lt_two_pow_self
      have hpow : 2 ^ (orderOf g).factorization q ≤ q ^ (orderOf g).factorization q :=
        Nat.pow_le_pow_left hq.two_le _
      have hdvd_ord : q ^ (orderOf g).factorization q ≤ orderOf g :=
        Nat.le_of_dvd hord_pos (Nat.ordProj_dvd (orderOf g) q)
      exact hlt.le.trans (hpow.trans hdvd_ord)
    rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact hle1.trans (Nat.le_mul_of_pos_right (orderOf g) hfp)
  · have hndvd : ¬ q ∣ orderOf g ∨ ¬ q.Prime := by
      rw [Nat.mem_primeFactors] at hq_mem
      push Not at hq_mem
      by_cases hqp : q.Prime
      · exact Or.inl fun hd ↦ hord_pos.ne' (hq_mem hqp hd)
      · exact Or.inr hqp
    rcases hndvd with hndvd | hnqp
    · rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
      exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime (orderOf g) hnqp]
      exact Nat.zero_le _

/-- In a finite nilpotent group `N`, for any prime `p`, every Sylow `p`-subgroup equals
`Subgroup.piCore {p} N`. -/
theorem sylow_eq_piCore_of_isNilpotent {N : Type*} [Group N] [Finite N] [Group.IsNilpotent N]
    {p : ℕ} [Fact p.Prime] (P : Sylow p N) :
    (P : Subgroup N) = Subgroup.piCore {p} N :=
  (Subgroup.isHallPiSubgroup_iff_eq_piCore_of_isNilpotent).mp
    (Subgroup.isHallPiSubgroup_singleton_iff.mpr ⟨P, rfl⟩)

/-- Every Sylow `p`-subgroup of a finite nilpotent group `N` is characteristic in `N`. -/
theorem sylow_characteristic_of_isNilpotent {N : Type*} [Group N] [Finite N] [Group.IsNilpotent N]
    {p : ℕ} (P : Sylow p N) :
    (P : Subgroup N).Characteristic := by
  by_cases hp0 : p = 0
  · subst hp0
    have htop : (P : Subgroup N) = ⊤ := top_le_iff.mp <| P.2.le_of_ge
      (fun x ↦ ⟨1, by simp⟩ : IsPGroup 0 (⊤ : Subgroup N)) le_top
    rw [htop]
    infer_instance
  · by_cases hp1 : p = 1
    · subst hp1
      have hbot : (P : Subgroup N) = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
        obtain ⟨k, hk⟩ := P.isPGroup ⟨x, hx⟩
        simpa [one_pow, pow_one] using congrArg Subtype.val hk
      rw [hbot]
      infer_instance
    · have hp : 1 < p := by omega
      let π : Set ℕ := {q : ℕ | q.Prime ∧ q ∣ p}
      have hle1 : (P : Subgroup N) ≤ Subgroup.piCore π N := fun x hx ↦
        (Subgroup.mem_piCore_iff_isPiGroup_zpowers_of_isNilpotent).mpr
          (isPiGroup_primeDivs_of_isPGroup hp
            (P.isPGroup.to_le (Subgroup.zpowers_le.mpr hx)))
      have hle2 : Subgroup.piCore π N ≤ (P : Subgroup N) :=
        IsPGroup.le_sylow_of_normal
          (isPGroup_of_isPiGroup_primeDivs hp (Subgroup.isPiGroup_piCore π N)) P
      rw [le_antisymm hle1 hle2]
      infer_instance

/-- Canonical `J`-action on a Sylow subgroup `P` of a finite nilpotent `J`-group `N`, induced
from characteristicity of `P` in `N`. -/
scoped instance (priority := low) instMulDistribMulActionSylow
    {J N : Type*} [Group J] [Group N] [MulDistribMulAction J N]
    [Finite N] [Group.IsNilpotent N] {p : ℕ} (P : Sylow p N) :
    MulDistribMulAction J ↥(P : Subgroup N) where
  smul j x :=
    let _ : (P : Subgroup N).Characteristic := sylow_characteristic_of_isNilpotent P
    MulAut.characteristic (P : Subgroup N) (MulDistribMulAction.toMulAut J N j) x
  one_smul x := Subtype.ext (one_smul J (x : N))
  mul_smul j₁ j₂ x := Subtype.ext (mul_smul j₁ j₂ (x : N))
  smul_mul j x y := Subtype.ext (smul_mul' j (x : N) (y : N))
  smul_one j := Subtype.ext (smul_one j)

/-- Coercion of the canonical action on a Sylow subgroup `P` to `N`. -/
@[simp]
theorem coe_smul_sylow {J N : Type*} [Group J] [Group N] [MulDistribMulAction J N]
    [Finite N] [Group.IsNilpotent N] {p : ℕ} (P : Sylow p N) (j : J)
    (x : ↥(P : Subgroup N)) : ((j • x : ↥(P : Subgroup N)) : N) = j • (x : N) := rfl

private theorem pairwise_commute_sylow {N : Type*} [Group N] [Group.IsNilpotent N]
    (P : (p : (Nat.card N).primeFactors) → Sylow p.1 N) :
    Pairwise fun p q ↦ ∀ x y : N, x ∈ (P p : Subgroup N) → y ∈ (P q : Subgroup N) →
      Commute x y := by
  intro p q hpq x y hx hy
  refine Group.IsNilpotent.commute_of_orderOf_coprime ?_
  have hp : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have hq : Fact q.1.Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
  obtain ⟨a, ha⟩ := (IsPGroup.iff_orderOf.mp (P p).isPGroup) ⟨x, hx⟩
  obtain ⟨b, hb⟩ := (IsPGroup.iff_orderOf.mp (P q).isPGroup) ⟨y, hy⟩
  rw [Subgroup.orderOf_mk] at ha hb
  rw [ha, hb]
  have hne : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
  exact (hp.out.coprime_iff_not_dvd.mpr fun h ↦
    hne ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h)).pow a b

private noncomputable def sylowPiMulEquiv {N : Type*} [Group N] [Finite N] [Group.IsNilpotent N]
    (P : (p : (Nat.card N).primeFactors) → Sylow p.1 N) :
    (∀ p : (Nat.card N).primeFactors, ↥(P p : Subgroup N)) ≃* N := by
  classical
  let hcomm := pairwise_commute_sylow P
  let f : (∀ p : (Nat.card N).primeFactors, ↥(P p : Subgroup N)) →* N :=
    Subgroup.noncommPiCoprod hcomm
  have hf_inj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_bot]
    ext p
    have hsplit : f x = (x p : N) * f (Function.update x p 1) := by
      have hx_eq : x = Pi.mulSingle p (x p) * Function.update x p 1 := by
        ext q
        by_cases hqp : q = p
        · subst hqp; simp
        · simp [hqp]
      conv_lhs => rw [hx_eq, map_mul, Subgroup.noncommPiCoprod_mulSingle]
    rw [MonoidHom.mem_ker] at hx
    rw [hx] at hsplit
    have hcop_prod : Nat.Coprime (orderOf (x p : N)) (orderOf (f (Function.update x p 1))) := by
      have hp : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
      obtain ⟨a, ha⟩ := (IsPGroup.iff_orderOf.mp (P p).isPGroup) (x p)
      rw [Subgroup.orderOf_mk] at ha
      rw [ha]
      refine Nat.Coprime.pow_left a ?_
      refine hp.out.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
      have hcard_f : ¬ p.1 ∣ Nat.card (↥(Subgroup.piCore ({p.1}ᶜ) N)) := by
        intro h
        exact (isPiGroup_iff_prime_dvd_card.mp (Subgroup.isPiGroup_piCore ({p.1}ᶜ) N) p.1
          hp.out h) rfl
      have hmem_pi : f (Function.update x p 1) ∈ Subgroup.piCore ({p.1}ᶜ) N := by
        have hsup : ∀ q : (Nat.card N).primeFactors,
            (Function.update x p 1 q : N) ∈ Subgroup.piCore ({p.1}ᶜ) N := fun q ↦ by
          by_cases hqp : q = p
          · subst hqp; simp
          · have hq : Fact q.1.Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
            have hq_mem : q.1 ∈ ({p.1}ᶜ : Set ℕ) := fun h ↦ hqp (Subtype.ext h)
            have hle : (P q : Subgroup N) ≤ Subgroup.piCore ({p.1}ᶜ) N := by
              rw [sylow_eq_piCore_of_isNilpotent]
              exact Subgroup.le_piCore_of_isPiGroup
                ((Subgroup.isPiGroup_piCore {q.1} N).mono (Set.singleton_subset_iff.mpr hq_mem))
            have hval : Function.update x p 1 q = x q := Function.update_of_ne hqp 1 x
            rw [hval]
            exact hle (x q).2
        rw [show f (Function.update x p 1) =
          Finset.noncommProd Finset.univ (fun q ↦ (Function.update x p 1 q : N))
            (fun a _ b _ hab ↦ hcomm hab _ _
              (Function.update x p 1 a).2 (Function.update x p 1 b).2) from
          Subgroup.noncommPiCoprod_apply hcomm _]
        refine Finset.noncommProd_induction Finset.univ
          (fun q ↦ (Function.update x p 1 q : N)) _ (· ∈ Subgroup.piCore ({p.1}ᶜ) N)
          (fun a b ha hb ↦ (Subgroup.piCore ({p.1}ᶜ) N).mul_mem ha hb)
          (Subgroup.piCore ({p.1}ᶜ) N).one_mem fun q _ ↦ hsup q
      have hord_dvd : orderOf (f (Function.update x p 1)) ∣
          Nat.card (↥(Subgroup.piCore ({p.1}ᶜ) N)) := by
        simpa [Subgroup.orderOf_mk] using
          orderOf_dvd_natCard (⟨f (Function.update x p 1), hmem_pi⟩ : Subgroup.piCore ({p.1}ᶜ) N)
      exact hcard_f (hdvd.trans hord_dvd)
    have hinv : (x p : N) = (f (Function.update x p 1))⁻¹ := eq_inv_of_mul_eq_one_left hsplit.symm
    have hord1 : orderOf (x p : N) = 1 := by
      have heq : orderOf (x p : N) = orderOf (f (Function.update x p 1)) := by
        rw [hinv, orderOf_inv]
      rw [← Nat.coprime_self (orderOf (x p : N))]
      nth_rw 2 [heq]
      exact hcop_prod
    rw [Pi.one_apply]
    exact orderOf_eq_one_iff.mp hord1
  have hbij : Function.Bijective f := by
    have _ := Fintype.ofFinite N
    have _ (p : (Nat.card N).primeFactors) := Fintype.ofFinite ↥(P p : Subgroup N)
    have _ := Fintype.ofFinite ((p : (Nat.card N).primeFactors) → ↥(P p : Subgroup N))
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Group.IsNilpotent.sylowChoiceDirectProductEquiv P).toEquiv
  exact MulEquiv.ofBijective f hbij

private theorem sylowPiMulEquiv_smul {J N : Type*} [Group J] [Group N] [MulDistribMulAction J N]
    [Finite N] [Group.IsNilpotent N] (P : (p : (Nat.card N).primeFactors) → Sylow p.1 N)
    (j : J) (x : ∀ p : (Nat.card N).primeFactors, ↥(P p : Subgroup N)) :
    sylowPiMulEquiv P (j • x) = j • sylowPiMulEquiv P x := by
  classical
  let φ₁ : (∀ p : (Nat.card N).primeFactors, ↥(P p : Subgroup N)) →* N :=
    (sylowPiMulEquiv P).toMonoidHom.comp (MulDistribMulAction.toMulAut J _ j).toMonoidHom
  let φ₂ : (∀ p : (Nat.card N).primeFactors, ↥(P p : Subgroup N)) →* N :=
    (MulDistribMulAction.toMulAut J N j).toMonoidHom.comp (sylowPiMulEquiv P).toMonoidHom
  change φ₁ x = φ₂ x
  have heq : φ₁ = φ₂ := by
    refine MonoidHom.pi_ext fun p (y : ↥(P p : Subgroup N)) ↦ ?_
    let s : ∀ q : (Nat.card N).primeFactors, ↥(P q : Subgroup N) := Pi.mulSingle p y
    let s' : ∀ q : (Nat.card N).primeFactors, ↥(P q : Subgroup N) := Pi.mulSingle p (j • y)
    change sylowPiMulEquiv P (j • s) = j • sylowPiMulEquiv P s
    have hsm : j • s = s' := by
      ext q
      by_cases hqp : q = p
      · subst hqp; simp [s, s']
      · simp [s, s', hqp]
    rw [hsm]
    simp only [s, s', sylowPiMulEquiv]
    change (Subgroup.noncommPiCoprod (pairwise_commute_sylow P)) (Pi.mulSingle p (j • y)) =
      j • (Subgroup.noncommPiCoprod (pairwise_commute_sylow P)) (Pi.mulSingle p y)
    rw [Subgroup.noncommPiCoprod_mulSingle, Subgroup.noncommPiCoprod_mulSingle, coe_smul_sylow]
  rw [heq]

private noncomputable def sylowProjHom {N : Type*} [Group N] [Finite N] [Group.IsNilpotent N]
    [TopologicalSpace N] [DiscreteTopology N]
    (P : (p : (Nat.card N).primeFactors) → Sylow p.1 N)
    (p : (Nat.card N).primeFactors) : N →ₜ* ↥(P p : Subgroup N) where
  toMonoidHom := (Pi.evalMonoidHom (fun q ↦ ↥(P q : Subgroup N)) p).comp
    (sylowPiMulEquiv P).symm.toMonoidHom
  continuous_toFun := continuous_of_discreteTopology

private theorem sylowPiMulEquiv_symm_smul
    {J N : Type*} [Group J] [Group N] [MulDistribMulAction J N]
    [Finite N] [Group.IsNilpotent N] (P : (p : (Nat.card N).primeFactors) → Sylow p.1 N)
    (j : J) (n : N) :
    (sylowPiMulEquiv P).symm (j • n) = j • (sylowPiMulEquiv P).symm n := by
  apply (sylowPiMulEquiv P).injective
  rw [MulEquiv.apply_symm_apply, sylowPiMulEquiv_smul, MulEquiv.apply_symm_apply]

private theorem sylowProjHom_smul
    {J N : Type*} [Group J] [Group N] [MulDistribMulAction J N]
    [Finite N] [Group.IsNilpotent N] [TopologicalSpace N] [DiscreteTopology N]
    (P : (p : (Nat.card N).primeFactors) → Sylow p.1 N)
    (p : (Nat.card N).primeFactors) (j : J) (n : N) :
    sylowProjHom P p (j • n) = j • sylowProjHom P p n := by
  change ((sylowPiMulEquiv P).symm (j • n)) p = j • ((sylowPiMulEquiv P).symm n) p
  rw [sylowPiMulEquiv_symm_smul]
  rfl

private def piEvalContHom {ι : Type*} [Finite ι] (A : ι → Type*) [∀ i, Group (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, DiscreteTopology (A i)] (i : ι) :
    (∀ k, A k) →ₜ* A i where
  toMonoidHom := Pi.evalMonoidHom A i
  continuous_toFun := continuous_of_discreteTopology

private theorem piEvalContHom_smul {J : Type*} [Group J] [TopologicalSpace J]
    {ι : Type*} [Finite ι] (A : ι → Type*)
    [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)] [∀ i, DiscreteTopology (A i)]
    [∀ i, MulDistribMulAction J (A i)] (i : ι) (g : J) (a : ∀ k, A k) :
    piEvalContHom A i (ContinuousMonoidHom.id J g • a) = g • piEvalContHom A i a := rfl

private noncomputable def piNonabelianH1Equiv
    {J : Type*} [Group J] [TopologicalSpace J] [DiscreteTopology J]
    {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, DiscreteTopology (A i)] [∀ i, MulDistribMulAction J (A i)] :
    NonabelianH1 J (∀ i, A i) ≃ ∀ i, NonabelianH1 J (A i) where
  toFun c i := NonabelianH1.map (ContinuousMonoidHom.id J) (piEvalContHom A i)
    (piEvalContHom_smul A i) c
  invFun f :=
    let rep : ∀ i, NonabelianH1.Cocycle J (A i) :=
      fun i ↦ Classical.choose (NonabelianH1.mk_surjective (f i))
    NonabelianH1.mk
      ⟨fun j i ↦ rep i j, continuous_of_discreteTopology, fun g h ↦ by
        ext i; exact (rep i).apply_mul g h⟩
  left_inv c := by
    induction c using NonabelianH1.induction_on with | mk φ =>
    rw [NonabelianH1.mk_eq_mk_iff]
    let hex : ∀ i, ∃ f : NonabelianH1.Cocycle J (A i),
        NonabelianH1.mk f = NonabelianH1.map (ContinuousMonoidHom.id J) (piEvalContHom A i)
          (piEvalContHom_smul A i) (NonabelianH1.mk φ) :=
      fun i ↦ NonabelianH1.mk_surjective _
    let rep : ∀ i, NonabelianH1.Cocycle J (A i) := fun i ↦ Classical.choose (hex i)
    have hrep : ∀ i, ∃ a : A i, ∀ g : J,
        φ g i = a⁻¹ * rep i g * g • a := fun i ↦ by
      have hspec : NonabelianH1.mk (rep i) = NonabelianH1.map (ContinuousMonoidHom.id J)
          (piEvalContHom A i) (piEvalContHom_smul A i) (NonabelianH1.mk φ) :=
        Classical.choose_spec (hex i)
      rw [NonabelianH1.map_mk, NonabelianH1.mk_eq_mk_iff] at hspec
      simpa [NonabelianH1.Cocycle.map_apply, piEvalContHom] using hspec
    refine ⟨fun i ↦ Classical.choose (hrep i), fun g ↦ ?_⟩
    ext i
    exact Classical.choose_spec (hrep i) g
  right_inv f := by
    ext i
    dsimp only
    let hex : ∀ k, ∃ φ : NonabelianH1.Cocycle J (A k), NonabelianH1.mk φ = f k :=
      fun k ↦ NonabelianH1.mk_surjective (f k)
    let rep : ∀ k, NonabelianH1.Cocycle J (A k) := fun k ↦ Classical.choose (hex k)
    have hspec : NonabelianH1.mk (rep i) = f i := Classical.choose_spec (hex i)
    rw [NonabelianH1.map_mk, ← hspec, NonabelianH1.mk_eq_mk_iff]
    exact ⟨1, fun g ↦ by simp [NonabelianH1.Cocycle.map_apply, piEvalContHom]; rfl⟩

private noncomputable def sylowPiContTo
    {N : Type*} [Group N] [TopologicalSpace N] [DiscreteTopology N]
    [Finite N] [Group.IsNilpotent N]
    (P : (p : (Nat.card N).primeFactors) → Sylow p.1 N) :
    (∀ p : (Nat.card N).primeFactors, ↥(P p : Subgroup N)) →ₜ* N :=
  ⟨(sylowPiMulEquiv P).toMonoidHom, continuous_of_discreteTopology⟩

private theorem sylowPiContTo_smul
    {J N : Type*} [Group J] [TopologicalSpace J]
    [Group N] [TopologicalSpace N] [DiscreteTopology N]
    [Finite N] [Group.IsNilpotent N] [MulDistribMulAction J N]
    (P : (p : (Nat.card N).primeFactors) → Sylow p.1 N)
    (g : J) (a : ∀ p : (Nat.card N).primeFactors, ↥(P p : Subgroup N)) :
    sylowPiContTo P (ContinuousMonoidHom.id J g • a) =
      g • sylowPiContTo P a :=
  sylowPiMulEquiv_smul P g a

private noncomputable def sylowPiContInv
    {N : Type*} [Group N] [TopologicalSpace N] [DiscreteTopology N]
    [Finite N] [Group.IsNilpotent N]
    (P : (p : (Nat.card N).primeFactors) → Sylow p.1 N) :
    N →ₜ* (∀ p : (Nat.card N).primeFactors, ↥(P p : Subgroup N)) :=
  ⟨(sylowPiMulEquiv P).symm.toMonoidHom, continuous_of_discreteTopology⟩

private theorem sylowPiContInv_smul
    {J N : Type*} [Group J] [TopologicalSpace J]
    [Group N] [TopologicalSpace N] [DiscreteTopology N]
    [Finite N] [Group.IsNilpotent N] [MulDistribMulAction J N]
    (P : (p : (Nat.card N).primeFactors) → Sylow p.1 N) (g : J) (n : N) :
    sylowPiContInv P (ContinuousMonoidHom.id J g • n) =
      g • sylowPiContInv P n :=
  sylowPiMulEquiv_symm_smul P g n

private noncomputable def nonabelianH1EquivPiSylow
    {J N : Type*} [Group J] [TopologicalSpace J]
    [Group N] [Finite N] [TopologicalSpace N] [DiscreteTopology N]
    [Group.IsNilpotent N] [MulDistribMulAction J N]
    (P : (p : (Nat.card N).primeFactors) → Sylow p.1 N) :
    NonabelianH1 J N ≃ NonabelianH1 J (∀ p : (Nat.card N).primeFactors, ↥(P p : Subgroup N)) where
  toFun := NonabelianH1.map (ContinuousMonoidHom.id J) (sylowPiContInv P)
    (sylowPiContInv_smul P)
  invFun := NonabelianH1.map (ContinuousMonoidHom.id J) (sylowPiContTo P)
    (sylowPiContTo_smul P)
  left_inv c := by
    induction c using NonabelianH1.induction_on with | mk φ =>
    rw [NonabelianH1.map_mk, NonabelianH1.map_mk]
    congr 1
    ext j
    simp [NonabelianH1.Cocycle.map_apply, sylowPiContTo, sylowPiContInv]
  right_inv c := by
    induction c using NonabelianH1.induction_on with | mk φ =>
    rw [NonabelianH1.map_mk, NonabelianH1.map_mk]
    congr 1
    ext j p
    simp [NonabelianH1.Cocycle.map_apply, sylowPiContTo, sylowPiContInv]

/-- For a finite nilpotent `J`-group `N` and a family of Sylow subgroups `P p` over the prime
divisors `p` of `|N|`, the canonical projections `N → P p` induce an equivalence of pointed sets
`H¹(J, N) ≃ ∀ p : (Nat.card N).primeFactors, H¹(J, P p)`. -/
noncomputable def prodEquiv
    {J N : Type*} [Group J] [TopologicalSpace J] [DiscreteTopology J]
    [Group N] [Finite N] [TopologicalSpace N] [DiscreteTopology N]
    [Group.IsNilpotent N] [MulDistribMulAction J N]
    (P : (p : (Nat.card N).primeFactors) → Sylow p.1 N) :
    NonabelianH1 J N ≃ ∀ p : (Nat.card N).primeFactors, NonabelianH1 J ↥(P p : Subgroup N) :=
  (nonabelianH1EquivPiSylow P).trans piNonabelianH1Equiv

private theorem sylowProjHom_id_smul
    {J N : Type*} [Group J] [TopologicalSpace J] [Group N] [MulDistribMulAction J N]
    [Finite N] [Group.IsNilpotent N] [TopologicalSpace N] [DiscreteTopology N]
    (P : (p : (Nat.card N).primeFactors) → Sylow p.1 N)
    (p : (Nat.card N).primeFactors) (g : J) (n : N) :
    sylowProjHom P p (ContinuousMonoidHom.id J g • n) = g • sylowProjHom P p n :=
  sylowProjHom_smul P p g n

private theorem prodEquiv_apply_mk
    {J N : Type*} [Group J] [TopologicalSpace J] [DiscreteTopology J]
    [Group N] [Finite N] [TopologicalSpace N] [DiscreteTopology N]
    [Group.IsNilpotent N] [MulDistribMulAction J N]
    (P : (p : (Nat.card N).primeFactors) → Sylow p.1 N)
    (φ : NonabelianH1.Cocycle J N) (p : (Nat.card N).primeFactors) :
    prodEquiv P (NonabelianH1.mk φ) p =
      NonabelianH1.mk (φ.map (ContinuousMonoidHom.id J) (sylowProjHom P p)
        (sylowProjHom_id_smul P p)) := by
  simp only [prodEquiv, Equiv.trans_apply, nonabelianH1EquivPiSylow, Equiv.coe_fn_mk,
    piNonabelianH1Equiv]
  rw [NonabelianH1.map_mk, NonabelianH1.map_mk]
  refine congrArg NonabelianH1.mk ?_
  ext g
  simp [NonabelianH1.Cocycle.map_apply, piEvalContHom, sylowPiContInv, sylowProjHom]

/-- `prodEquiv` sends the trivial class `1` to `1`. -/
@[simp]
theorem prodEquiv_one
    {J N : Type*} [Group J] [TopologicalSpace J] [DiscreteTopology J]
    [Group N] [Finite N] [TopologicalSpace N] [DiscreteTopology N]
    [Group.IsNilpotent N] [MulDistribMulAction J N]
    (P : (p : (Nat.card N).primeFactors) → Sylow p.1 N) :
    prodEquiv P (1 : NonabelianH1 J N) = 1 := by
  ext p
  rw [← NonabelianH1.mk_one, prodEquiv_apply_mk, NonabelianH1.Cocycle.map_one,
    NonabelianH1.mk_one]
  rfl

/-- `prodEquiv` commutes with restriction `NonabelianH1.res K` to any subgroup `K ≤ J`. -/
theorem prodEquiv_res
    {J N : Type*} [Group J] [TopologicalSpace J] [DiscreteTopology J]
    [Group N] [Finite N] [TopologicalSpace N] [DiscreteTopology N]
    [Group.IsNilpotent N] [MulDistribMulAction J N]
    (P : (p : (Nat.card N).primeFactors) → Sylow p.1 N)
    (K : Subgroup J) (c : NonabelianH1 J N) (p : (Nat.card N).primeFactors) :
    prodEquiv P (NonabelianH1.res K c) p = NonabelianH1.res K (prodEquiv P c p) := by
  induction c using NonabelianH1.induction_on with | mk φ =>
  rw [NonabelianH1.res_mk, prodEquiv_apply_mk, prodEquiv_apply_mk, NonabelianH1.res_mk]
  refine congrArg NonabelianH1.mk ?_
  ext x
  erw [NonabelianH1.Cocycle.map_apply, NonabelianH1.Cocycle.map_apply,
    NonabelianH1.Cocycle.map_apply, NonabelianH1.Cocycle.map_apply]
  rfl

private theorem prodEquiv_resInclusion
    {J N : Type*} [Group J] [TopologicalSpace J] [DiscreteTopology J]
    [Group N] [Finite N] [TopologicalSpace N] [DiscreteTopology N]
    [Group.IsNilpotent N] [MulDistribMulAction J N]
    (P : (p : (Nat.card N).primeFactors) → Sylow p.1 N)
    (K L : Subgroup J) (hKL : K ≤ L) (c : NonabelianH1 L N) (p : (Nat.card N).primeFactors) :
    prodEquiv P (resInclusion K L hKL c) p = resInclusion K L hKL (prodEquiv P c p) := by
  induction c using NonabelianH1.induction_on with | mk φ =>
  rw [resInclusion_mk, prodEquiv_apply_mk, prodEquiv_apply_mk]
  erw [resInclusion_mk K L hKL]
  refine congrArg NonabelianH1.mk ?_
  ext x
  erw [NonabelianH1.Cocycle.map_apply, resCocycle_apply, resCocycle_apply,
    NonabelianH1.Cocycle.map_apply]
  rfl

private theorem prodEquiv_cohomConj
    {J N : Type*} [Group J] [TopologicalSpace J] [DiscreteTopology J]
    [Group N] [Finite N] [TopologicalSpace N] [DiscreteTopology N]
    [Group.IsNilpotent N] [MulDistribMulAction J N]
    (P : (p : (Nat.card N).primeFactors) → Sylow p.1 N)
    (K : Subgroup J) (j : J) (c : NonabelianH1 K N) (p : (Nat.card N).primeFactors) :
    prodEquiv P (cohomConj K j c) p = cohomConj K j (prodEquiv P c p) := by
  induction c using NonabelianH1.induction_on with | mk φ =>
  rw [cohomConj_mk, prodEquiv_apply_mk, prodEquiv_apply_mk]
  erw [cohomConj_mk K j]
  refine congrArg NonabelianH1.mk ?_
  ext x
  erw [NonabelianH1.Cocycle.map_apply, cocycleConj_apply, cocycleConj_apply,
    NonabelianH1.Cocycle.map_apply]
  simp only [ContinuousMonoidHom.coe_id, id_eq]
  exact congrArg Subtype.val (sylowProjHom_smul P p j⁻¹ _)

/-- A class in `H¹(K, N)` is `J`-invariant if and only if each primary component under
`prodEquiv` is `J`-invariant in `H¹(K, P p)`. -/
theorem mem_invJNonabelian_iff_prodEquiv
    {J N : Type*} [Group J] [TopologicalSpace J] [DiscreteTopology J]
    [Group N] [Finite N] [TopologicalSpace N] [DiscreteTopology N]
    [Group.IsNilpotent N] [MulDistribMulAction J N]
    (P : (p : (Nat.card N).primeFactors) → Sylow p.1 N)
    (K : Subgroup J) (c : NonabelianH1 K N) :
    c ∈ invJNonabelian J N K ↔
      ∀ p : (Nat.card N).primeFactors,
        prodEquiv P c p ∈ invJNonabelian J ↥(P p : Subgroup N) K := by
  rw [mem_invJNonabelian_iff]
  constructor
  · intro hc p
    erw [mem_invJNonabelian_iff]
    intro j
    rw [← prodEquiv_resInclusion P, ← prodEquiv_cohomConj P, ← prodEquiv_resInclusion P]
    exact congrArg (fun z ↦ prodEquiv P z p) (hc j)
  · intro hc j
    apply (prodEquiv (J := ↥(K ⊓ ConjAct.toConjAct j⁻¹ • K)) P).injective
    ext p
    rw [prodEquiv_resInclusion P, prodEquiv_resInclusion P, prodEquiv_cohomConj P]
    have hp := hc p
    erw [mem_invJNonabelian_iff] at hp
    exact hp j

/-- Primary decomposition equivalence on `J`-invariant nonabelian cohomology subsets
`inv_J H¹(K, N) ≃ ∀ p, inv_J H¹(K, P p)`. -/
noncomputable def invJNonabelianProdEquiv
    {J N : Type*} [Group J] [TopologicalSpace J] [DiscreteTopology J]
    [Group N] [Finite N] [TopologicalSpace N] [DiscreteTopology N]
    [Group.IsNilpotent N] [MulDistribMulAction J N]
    (P : (p : (Nat.card N).primeFactors) → Sylow p.1 N) (K : Subgroup J) :
    invJNonabelian J N K ≃
      ∀ p : (Nat.card N).primeFactors, invJNonabelian J ↥(P p : Subgroup N) K where
  toFun c p := ⟨prodEquiv P c.1 p, (mem_invJNonabelian_iff_prodEquiv P K c.1).mp c.2 p⟩
  invFun f :=
    ⟨(prodEquiv (J := ↥K) P).symm (fun p ↦ (f p).1),
      (mem_invJNonabelian_iff_prodEquiv P K _).mpr fun p ↦ by
        have happ := congrFun
          ((prodEquiv (J := ↥K) P).apply_symm_apply (fun q ↦ (f q).1)) p
        rw [happ]
        exact (f p).2⟩
  left_inv c := Subtype.ext ((prodEquiv (J := ↥K) P).left_inv c.1)
  right_inv f := by
    ext p
    exact congrFun ((prodEquiv (J := ↥K) P).right_inv (fun q ↦ (f q).1)) p

/-- `invJNonabelianProdEquiv` sends the restricted class of `c` to the restricted primary
component `NonabelianH1.res K (prodEquiv P c p)`. -/
theorem invJNonabelianProdEquiv_res
    {J N : Type*} [Group J] [TopologicalSpace J] [DiscreteTopology J]
    [Group N] [Finite N] [TopologicalSpace N] [DiscreteTopology N]
    [Group.IsNilpotent N] [MulDistribMulAction J N]
    (P : (p : (Nat.card N).primeFactors) → Sylow p.1 N) (K : Subgroup J)
    (c : NonabelianH1 J N) (p : (Nat.card N).primeFactors) :
    (invJNonabelianProdEquiv P K
      ⟨NonabelianH1.res K c, res_mem_invJNonabelian K c⟩ p : NonabelianH1 K ↥(P p : Subgroup N)) =
      NonabelianH1.res K (prodEquiv P c p) :=
  prodEquiv_res P K c p

/-- `invJNonabelianProdEquiv` sends the trivial class `1` to `1`. -/
@[simp]
theorem invJNonabelianProdEquiv_one
    {J N : Type*} [Group J] [TopologicalSpace J] [DiscreteTopology J]
    [Group N] [Finite N] [TopologicalSpace N] [DiscreteTopology N]
    [Group.IsNilpotent N] [MulDistribMulAction J N]
    (P : (p : (Nat.card N).primeFactors) → Sylow p.1 N) (K : Subgroup J) :
    invJNonabelianProdEquiv P K ⟨1, one_mem_invJNonabelian K⟩ =
      fun _ ↦ ⟨1, one_mem_invJNonabelian K⟩ := by
  ext p
  change (prodEquiv (J := ↥K) P 1 p : NonabelianH1 K ↥(P p : Subgroup N)) = 1
  rw [prodEquiv_one]
  rfl

end PrimaryDecomposition

/-! ### 3. Inflation–Restriction Exact Sequence `\eqref{eq:inf_res}` -/

section InflationRestriction

/-- For a normal subgroup `Q ⊴ J` of a discrete group `J` acting continuously (discretely) on
`N`, the inflation–restriction sequence `1 → H¹(J/Q, N^Q) → H¹(J, N) → inv_J H¹(Q, N)` is
exact. -/
theorem eq_inf_res
    {J N : Type*} [Group J] [TopologicalSpace J] [DiscreteTopology J]
    [Group N] [TopologicalSpace N] [DiscreteTopology N] [MulDistribMulAction J N]
    (Q : Subgroup J) [Q.Normal] :
    NonabelianH1.infl (A := N) Q 1 = 1 ∧
      Function.Injective (NonabelianH1.infl (A := N) Q) ∧
      (∀ c : NonabelianH1 (J ⧸ Q) (FixedPoints.subgroup Q N),
        NonabelianH1.res Q (NonabelianH1.infl Q c) = 1) ∧
      (∀ c : NonabelianH1 J N,
        NonabelianH1.res Q c = 1 ↔ c ∈ Set.range (NonabelianH1.infl (A := N) Q)) ∧
      (∀ c : NonabelianH1 J N, NonabelianH1.res Q c ∈ invJNonabelian J N Q) := by
  let _ : ContinuousMul N := ⟨continuous_of_discreteTopology⟩
  let _ : ContinuousSMul J N := ⟨continuous_of_discreteTopology⟩
  refine ⟨NonabelianH1.infl_one Q, NonabelianH1.infl_injective Q,
    fun c ↦ NonabelianH1.res_infl Q c, fun c ↦ NonabelianH1.res_eq_one_iff Q,
    fun c ↦ res_mem_invJNonabelian Q c⟩

end InflationRestriction

end Papers.arxiv_2308_12286
