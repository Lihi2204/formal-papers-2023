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

public import PaperLib.GroupTheory.Nilpotent.Supersolvable
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2308_12286.Defs
public import Papers.arxiv_2308_12286.NilpotentPrimary
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic

import PaperLib.GroupTheory.Finite.Hall.Basic
import PaperLib.GroupTheory.Finite.Hall.PiGroup
import PaperLib.GroupTheory.Finite.Hall.Solvable
import PaperLib.GroupTheory.Nilpotent.SylowTower
import Mathlib.Data.Nat.MaxPrimeFac
import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Nonabelian Cohomology for Nilpotent Normal Subgroups (`arxiv-2308.12286`, Section 3)

Main cohomological results of Section 3 (`s:nil`) of Michael C. Burkhart,
*Fixed point conditions for non-coprime actions* (`arXiv:2308.12286`,
DOI `10.1017/prm.2023.96`):
- `prop_nilp`, `propNilpEquiv`: when `N` is a finite `p`-group and `N ⋊ J` is supersolvable,
  restriction induces a bijection `H¹(J, N) ≃ inv_J H¹(J_p, N)` for `J_p : Sylow p J`.
- `prop_nil`, `propNilEquiv`, `propNilEquiv_one`: when `N` is finite nilpotent and `N ⋊ J` is
  supersolvable, restriction induces a bijection of pointed sets
  `H¹(J, N) ≃ ∀ p : (Nat.card J).primeFactors, inv_J H¹(J_p, N)`.
- `lem_nil`: in a finite supersolvable group, two complements of a normal nilpotent subgroup are
  conjugate if and only if they are locally conjugate.

## Main declarations

- `prop_nilp`, `propNilpEquiv`
- `prop_nil`, `propNilEquiv`, `propNilEquiv_one`
- `lem_nil`

## Source correspondence

`cohomol_decomp.tex` (`s:nil`, lines 280–367; `lem:nil` at
lines 136–140).

## Formalization Notes

None (all declarations in this module hold unconditionally; see
`README.md#formalization-notes` for downstream results in Section 3).
-/

public section

namespace Papers.arxiv_2308_12286

open scoped Pointwise Papers.arxiv_2308_12286
open TauCeti

/-! ### 1. Group-Theoretic and Coprime Helpers -/

section Helpers

private theorem coprime_card_of_isPGroup_of_not_dvd
    {J N : Type*} [Group N] [Finite N]
    {p : ℕ} (hp : p.Prime) (hNp : IsPGroup p N) (hndvd : ¬ p ∣ Nat.card J) :
    Nat.Coprime (Nat.card J) (Nat.card N) := by
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hNp
  rw [hk]
  exact (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k

private theorem coprime_card_of_isPGroup_of_isPiGroup
    {M N : Type*} [Group M] [Finite M] [Group N] [Finite N]
    {p : ℕ} (hp : p.Prime) (hNp : IsPGroup p N) (hMp : IsPiGroup ({p}ᶜ) M) :
    Nat.Coprime (Nat.card M) (Nat.card N) := by
  refine coprime_card_of_isPGroup_of_not_dvd hp hNp fun hdvd ↦ ?_
  exact (isPiGroup_iff_prime_dvd_card.mp hMp p hp hdvd) rfl

private theorem isSolvable_semidirect_of_isPGroup_of_isSupersolvable
    {M N : Type*} [Group M] [Group.IsSupersolvable M]
    [Group N] [Finite N] [MulDistribMulAction M N] {p : ℕ} (hp : p.Prime) (hNp : IsPGroup p N) :
    Group.IsSolvable (N ⋊[MulDistribMulAction.toMulAut M N] M) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : Group.IsNilpotent N := hNp.isNilpotent
  have _ : Group.IsSupersolvable N := Group.IsSupersolvable.of_finite_of_isNilpotent
  exact Group.isSolvable_of_ker_le_range
    (SemidirectProduct.inl : N →* N ⋊[MulDistribMulAction.toMulAut M N] M)
    SemidirectProduct.rightHom SemidirectProduct.range_inl_eq_ker_rightHom.ge

private theorem isSupersolvable_semidirect_subgroup
    {J N : Type*} [Group J] [Group N] [MulDistribMulAction J N]
    [Group.IsSupersolvable (N ⋊[MulDistribMulAction.toMulAut J N] J)] (M : Subgroup J) :
    Group.IsSupersolvable (N ⋊[MulDistribMulAction.toMulAut ↥M N] ↥M) := by
  let f : (N ⋊[MulDistribMulAction.toMulAut ↥M N] ↥M) →*
      (N ⋊[MulDistribMulAction.toMulAut J N] J) :=
    { toFun := fun x ↦ ⟨x.left, (x.right : J)⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ by ext <;> rfl }
  have hfinj : Function.Injective f := fun x y h ↦
    SemidirectProduct.ext
      (by simpa [f] using congrArg SemidirectProduct.left h)
      (Subtype.ext (by simpa [f] using congrArg SemidirectProduct.right h))
  exact Group.IsSupersolvable.of_injective hfinj

private theorem isComplement'_of_normal_sylow_of_hallCompl
    {J : Type*} [Group J] [Finite J] {q : ℕ} (hq : q.Prime)
    (Q : Sylow q J) {M : Subgroup J} (hM : M.IsHallPiSubgroup ({q}ᶜ)) :
    (Q : Subgroup J).IsComplement' M := by
  classical
  have _ : Fact q.Prime := ⟨hq⟩
  have hQ : (Q : Subgroup J).IsHallPiSubgroup {q} :=
    Subgroup.isHallPiSubgroup_singleton_iff.mpr ⟨Q, rfl⟩
  have hdisj : Disjoint (Q : Subgroup J) M :=
    IsPiGroup.disjoint_of_disjoint disjoint_compl_right hQ.isPiGroup hM.isPiGroup
  refine Subgroup.isComplement'_of_card_mul_and_disjoint ?_ hdisj
  rw [hQ.natCard_eq_prod, hM.natCard_eq_prod]
  have hnot : (Nat.card J).primeFactors.filter (· ∈ ({q}ᶜ : Set ℕ)) =
      (Nat.card J).primeFactors.filter (fun r ↦ ¬ r ∈ ({q} : Set ℕ)) := by
    ext r
    simp [Set.mem_compl_iff]
  rw [hnot, Finset.prod_filter_mul_prod_filter_not]
  simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self Nat.card_pos.ne'

private theorem card_hallPiSubgroup_compl_eq
    {H J : Type*} [Group H] [Finite H] [Group J] [Finite J]
    {q : ℕ} (hq : q.Prime) (f : H →* J) (hf : Function.Surjective f)
    (hker : IsPGroup q f.ker) {M₀ : Subgroup H} (hM₀ : M₀.IsHallPiSubgroup ({q}ᶜ))
    {M : Subgroup J} (hM : M.IsHallPiSubgroup ({q}ᶜ)) :
    Nat.card M₀ = Nat.card M := by
  classical
  have _ : Fact q.Prime := ⟨hq⟩
  have hcard_H : Nat.card H = Nat.card f.ker * Nat.card J := by
    rw [← f.ker.index_mul_card, mul_comm, Subgroup.index_eq_card]
    congr 1
    exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hker
  refine Nat.eq_of_factorization_eq Nat.card_pos.ne' Nat.card_pos.ne' fun r ↦ ?_
  by_cases hr : r.Prime
  · have h1 := (Subgroup.isHallPiSubgroup_iff_factorization (H := M₀) (π := {q}ᶜ)).mp hM₀ r hr
    have h2 := (Subgroup.isHallPiSubgroup_iff_factorization (H := M) (π := {q}ᶜ)).mp hM r hr
    rw [h1, h2]
    by_cases hrq : r = q
    · subst hrq; simp
    · have hmem : r ∈ ({q}ᶜ : Set ℕ) := hrq
      simp only [hmem, ↓reduceIte, hcard_H, hk]
      rw [Nat.factorization_mul (pow_pos hq.pos k).ne' Nat.card_pos.ne', Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd]
      · simp
      · exact fun hd ↦ hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp hd)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hr]

end Helpers

/-! ### 2. Primary Case `prop:nilp` -/

section PropNilp

private theorem nonabelianH1_res_top_bijective
    {J N : Type*} [Group J] [TopologicalSpace J] [DiscreteTopology J]
    [Group N] [TopologicalSpace N] [MulDistribMulAction J N] :
    Function.Bijective (NonabelianH1.res (⊤ : Subgroup J) :
      NonabelianH1 J N → NonabelianH1 ↥(⊤ : Subgroup J) N) := by
  let invH : J →ₜ* ↥(⊤ : Subgroup J) :=
    ⟨(Subgroup.topEquiv : ↥(⊤ : Subgroup J) ≃* J).symm.toMonoidHom,
      continuous_of_discreteTopology⟩
  have hinv_smul : ∀ (g : J) (a : N),
      (ContinuousMonoidHom.id N) (invH g • a) = g • (ContinuousMonoidHom.id N) a := fun g a ↦ by
    simp [invH, Subgroup.smul_def]
  let invMap : NonabelianH1 ↥(⊤ : Subgroup J) N → NonabelianH1 J N :=
    NonabelianH1.map invH (ContinuousMonoidHom.id N) hinv_smul
  refine Function.bijective_iff_has_inverse.mpr ⟨invMap, ?_, ?_⟩
  · intro c
    induction c using NonabelianH1.induction_on with | mk φ =>
    dsimp only [invMap]
    rw [NonabelianH1.res_mk, NonabelianH1.map_mk]
    refine congrArg NonabelianH1.mk ?_
    ext j
    rw [NonabelianH1.Cocycle.map_apply, NonabelianH1.Cocycle.map_apply]
    rfl
  · intro c
    induction c using NonabelianH1.induction_on with | mk φ =>
    dsimp only [invMap]
    rw [NonabelianH1.map_mk, NonabelianH1.res_mk]
    refine congrArg NonabelianH1.mk ?_
    ext x
    rw [NonabelianH1.Cocycle.map_apply, NonabelianH1.Cocycle.map_apply]
    rfl

private theorem res_mem_invJNonabelian_bijective_of_res_bijective
    {J N : Type*} [Group J] [TopologicalSpace J] [DiscreteTopology J]
    [Group N] [TopologicalSpace N] [DiscreteTopology N] [MulDistribMulAction J N]
    {K : Subgroup J} (hbij : Function.Bijective (NonabelianH1.res (A := N) K)) :
    Function.Bijective (fun c : NonabelianH1 J N ↦
      (⟨NonabelianH1.res K c, res_mem_invJNonabelian K c⟩ : invJNonabelian J N K)) := by
  constructor
  · intro c₁ c₂ h
    exact hbij.1 (congrArg Subtype.val h)
  · rintro ⟨b, hb⟩
    obtain ⟨c, rfl⟩ := hbij.2 b
    exact ⟨c, rfl⟩

private theorem trivial_action_of_normal_sylow_ne_max_prime
    {J N : Type*} [Group J] [Finite J] [Group N] [Finite N] [MulDistribMulAction J N]
    {p q : ℕ} (hp : p.Prime) (hNp : IsPGroup p N) (hq : q.Prime) (hne : q ≠ p)
    (hpq : p ≤ q) [Group.IsSupersolvable (N ⋊[MulDistribMulAction.toMulAut J N] J)]
    (Q : Sylow q J) :
    ∀ (x : Q) (n : N), (x : J) • n = n := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : Fact q.Prime := ⟨hq⟩
  let G := N ⋊[MulDistribMulAction.toMulAut J N] J
  have _ : Finite G := Finite.of_equiv (N × J) SemidirectProduct.equivProd.symm
  let inlH : N →* G := SemidirectProduct.inl
  let inrH : J →* G := SemidirectProduct.inr
  let N₀ : Subgroup G := inlH.range
  let Q₀ : Subgroup G := (Q : Subgroup J).map inrH
  let NQ : Subgroup G := N₀ ⊔ Q₀
  have _ : N₀.Normal := by
    rw [show N₀ = (SemidirectProduct.rightHom : G →* J).ker from
      SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  have hdisj : N₀ ⊓ Q₀ = ⊥ := by
    rw [eq_bot_iff]
    rintro g ⟨⟨n, rfl⟩, ⟨y, _, hy⟩⟩
    have hy1 : y = 1 := by
      have hr := congrArg SemidirectProduct.right hy
      dsimp only [inlH, inrH] at hr
      rwa [SemidirectProduct.right_inr, SemidirectProduct.right_inl] at hr
    subst hy1
    simpa [inrH] using hy.symm
  have hloc : N₀.IsLocalComplement Q₀ NQ := ⟨hdisj, rfl⟩
  have hcardNQ : Nat.card NQ = Nat.card N * Nat.card Q := by
    rw [← hloc.card_mul_card]
    congr 1
    · exact (Nat.card_congr (Equiv.ofInjective inlH SemidirectProduct.inl_injective)).symm
    · exact (Nat.card_congr ((Q : Subgroup J).equivMapOfInjective inrH
        SemidirectProduct.inr_injective).toEquiv).symm
  let Q_NQ : Subgroup NQ := Q₀.subgroupOf NQ
  have hQ_iso : Q_NQ.map NQ.subtype = Q₀ := Subgroup.map_subgroupOf_eq_of_le le_sup_right
  have hcard_QNQ : Nat.card Q_NQ = Nat.card Q := by
    have h := Nat.card_congr (Q_NQ.equivMapOfInjective NQ.subtype NQ.subtype_injective).toEquiv
    rw [hQ_iso] at h
    rw [h]
    exact (Nat.card_congr ((Q : Subgroup J).equivMapOfInjective inrH
      SemidirectProduct.inr_injective).toEquiv).symm
  have hQ_pg : IsPGroup q Q_NQ := by
    rw [IsPGroup.iff_card]
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp Q.isPGroup
    exact ⟨k, hcard_QNQ.trans hk⟩
  have hidx_QNQ : Q_NQ.index = Nat.card N := by
    have hmul : Q_NQ.index * Nat.card Q_NQ = Nat.card NQ := Q_NQ.index_mul_card
    rw [hcard_QNQ, hcardNQ] at hmul
    exact Nat.mul_right_cancel Nat.card_pos hmul
  have hnot_dvd : ¬ q ∣ Q_NQ.index := by
    rw [hidx_QNQ]
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hNp
    rw [hk]
    intro hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd))
  let Qsyl : Sylow q NQ := hQ_pg.toSylow hnot_dvd
  have hmax : ∀ r : ℕ, r.Prime → r ∣ Nat.card NQ → r ≤ q := by
    intro r hr hrd
    rw [hcardNQ] at hrd
    rcases hr.dvd_mul.mp hrd with hdN | hdQ
    · obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hNp
      rw [hk] at hdN
      exact (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hdN) ▸ hpq
    · obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp Q.isPGroup
      rw [hk] at hdQ
      exact ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hdQ)).le
  have hQsyl_norm : (Qsyl : Subgroup NQ).Normal :=
    Group.IsSupersolvable.normal_sylow_of_max_prime hq hmax Qsyl
  intro x n
  let a : NQ := ⟨inlH n, Subgroup.mem_sup_left ⟨n, rfl⟩⟩
  let g : NQ := ⟨inrH (x : J), Subgroup.mem_sup_right ⟨x, x.2, rfl⟩⟩
  have hg_mem : g ∈ (Qsyl : Subgroup NQ) := by change inrH (x : J) ∈ Q₀; exact ⟨x, x.2, rfl⟩
  have hQ0_mem : ((a * g * a⁻¹ * g⁻¹ : NQ) : G) ∈ Q₀ :=
    (Qsyl : Subgroup NQ).mul_mem (hQsyl_norm.conj_mem g hg_mem a)
      ((Qsyl : Subgroup NQ).inv_mem hg_mem)
  have hN0_mem : ((a * g * a⁻¹ * g⁻¹ : NQ) : G) ∈ N₀ := by
    have h1 : ((a * g * a⁻¹ * g⁻¹ : NQ) : G) =
        (a : G) * ((g : G) * (a : G)⁻¹ * (g : G)⁻¹) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    rw [h1]
    exact N₀.mul_mem ⟨n, rfl⟩ (‹N₀.Normal›.conj_mem (inlH n)⁻¹ (N₀.inv_mem ⟨n, rfl⟩) (g : G))
  have hbot : (a : G) * (g : G) * (a : G)⁻¹ * (g : G)⁻¹ = 1 := by
    have hinf : ((a * g * a⁻¹ * g⁻¹ : NQ) : G) ∈ N₀ ⊓ Q₀ := ⟨hN0_mem, hQ0_mem⟩
    rw [hdisj] at hinf
    simpa [Subgroup.coe_mul, Subgroup.coe_inv] using hinf
  have hcomm0 : (a : G) * (g : G) = (g : G) * (a : G) := by
    calc (a : G) * (g : G)
        = ((a : G) * (g : G) * (a : G)⁻¹ * (g : G)⁻¹) * ((g : G) * (a : G)) := by group
      _ = (g : G) * (a : G) := by rw [hbot, one_mul]
  have hcomm : (g : G) * (a : G) * (g : G)⁻¹ = (a : G) := by
    rw [← hcomm0]; group
  have hsem : (g : G) * (a : G) * (g : G)⁻¹ = inlH ((x : J) • n) := by
    dsimp only [a, g, inlH, inrH]
    apply SemidirectProduct.ext
    · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left,
        SemidirectProduct.inv_left, SemidirectProduct.mul_right,
        SemidirectProduct.left_inr, SemidirectProduct.right_inr,
        SemidirectProduct.left_inl, SemidirectProduct.right_inl]
      simp
      rfl
    · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right,
        SemidirectProduct.inv_right, SemidirectProduct.right_inr,
        SemidirectProduct.right_inl, SemidirectProduct.right_inl]
      simp
  rw [hsem] at hcomm
  exact SemidirectProduct.inl_injective hcomm

private theorem res_hallCompl_bijective_of_trivial_action
    {J N : Type*} [Group J] [TopologicalSpace J] [DiscreteTopology J]
    [Group N] [TopologicalSpace N] [MulDistribMulAction J N]
    {Q M : Subgroup J} [Q.Normal] (hQM : Q.IsComplement' M)
    (hcop : Nat.Coprime (Nat.card Q) (Nat.card N))
    (htriv : ∀ (x : Q) (n : N), (x : J) • n = n) :
    Function.Bijective (NonabelianH1.res (A := N) M) := by
  have hQ_one : ∀ (φ : NonabelianH1.Cocycle J N) (x : Q), φ x = 1 := by
    intro φ x
    let f : Q →* N :=
      { toFun := fun y ↦ φ y
        map_one' := φ.apply_one
        map_mul' := fun y z ↦ by rw [Subgroup.coe_mul, φ.apply_mul, htriv y (φ z)] }
    have hord1 : orderOf (f x) = 1 :=
      Nat.eq_one_of_dvd_coprimes hcop
        ((orderOf_map_dvd f x).trans (orderOf_dvd_natCard x)) (orderOf_dvd_natCard (f x))
    exact orderOf_eq_one_iff.mp hord1
  constructor
  · intro c₁ c₂ hres
    induction c₁ using NonabelianH1.induction_on with | mk φ₁ =>
    induction c₂ using NonabelianH1.induction_on with | mk φ₂ =>
    rw [NonabelianH1.res_mk, NonabelianH1.res_mk, NonabelianH1.mk_eq_mk_iff] at hres
    rw [NonabelianH1.mk_eq_mk_iff]
    obtain ⟨a, ha⟩ := hres
    refine ⟨a, fun j ↦ ?_⟩
    obtain ⟨⟨q₀, m₀⟩, hj⟩ := (SemidirectProduct.mulEquivSubgroup hQM).surjective j
    subst hj
    rw [SemidirectProduct.mulEquivSubgroup_apply]
    have h1 : φ₁ ((q₀ : J) * (m₀ : J)) = φ₁ m₀ := by
      rw [φ₁.apply_mul, hQ_one φ₁ q₀, one_mul, htriv q₀ (φ₁ m₀)]
    have h2 : φ₂ ((q₀ : J) * (m₀ : J)) = φ₂ m₀ := by
      rw [φ₂.apply_mul, hQ_one φ₂ q₀, one_mul, htriv q₀ (φ₂ m₀)]
    have hact : ((q₀ : J) * (m₀ : J)) • a = (m₀ : J) • a := by
      rw [mul_smul, htriv q₀ ((m₀ : J) • a)]
    rw [h2, h1, hact]
    simpa [NonabelianH1.Cocycle.map_apply, Subgroup.smul_def] using ha m₀
  · intro c
    induction c using NonabelianH1.induction_on with | mk ψ =>
    let piM : J →ₜ* M :=
      ⟨SemidirectProduct.rightHom.comp
        (SemidirectProduct.mulEquivSubgroup hQM).symm.toMonoidHom,
        continuous_of_discreteTopology⟩
    have hsmul' : ∀ (g : J) (a : N),
        (ContinuousMonoidHom.id N) (piM g • a) = g • (ContinuousMonoidHom.id N) a := by
      intro g a
      obtain ⟨⟨q₀, m₀⟩, hg⟩ := (SemidirectProduct.mulEquivSubgroup hQM).surjective g
      subst hg
      have hpi : piM (SemidirectProduct.mulEquivSubgroup hQM ⟨q₀, m₀⟩) = m₀ := by
        change SemidirectProduct.rightHom
          ((SemidirectProduct.mulEquivSubgroup hQM).symm
            (SemidirectProduct.mulEquivSubgroup hQM ⟨q₀, m₀⟩)) = m₀
        rw [MulEquiv.symm_apply_apply]; rfl
      change (piM (SemidirectProduct.mulEquivSubgroup hQM ⟨q₀, m₀⟩) : J) • a =
        SemidirectProduct.mulEquivSubgroup hQM ⟨q₀, m₀⟩ • a
      rw [hpi, SemidirectProduct.mulEquivSubgroup_apply, mul_smul, htriv q₀ ((m₀ : J) • a)]
    refine ⟨NonabelianH1.mk (ψ.map piM (ContinuousMonoidHom.id N) hsmul'), ?_⟩
    rw [NonabelianH1.res_mk]
    refine congrArg NonabelianH1.mk ?_
    ext m
    rw [NonabelianH1.Cocycle.map_apply, NonabelianH1.Cocycle.map_apply]
    have hpi_m : piM (m : J) = m := by
      change SemidirectProduct.rightHom ((SemidirectProduct.mulEquivSubgroup hQM).symm (m : J)) = m
      rw [SemidirectProduct.mulEquivSubgroup_symm_coe_right]; rfl
    change ψ (piM (m : J)) = ψ m
    rw [hpi_m]

private theorem prop_nilp_case_ne
    {J N : Type*} [Group J] [Finite J] [TopologicalSpace J] [DiscreteTopology J]
    [Group N] [Finite N] [TopologicalSpace N] [DiscreteTopology N] [MulDistribMulAction J N]
    {p q : ℕ} (hp : p.Prime) (hNp : IsPGroup p N) (hq : q.Prime) (hne : q ≠ p)
    (hpq : p ≤ q) (hq_dvd : q ∣ Nat.card J)
    [Group.IsSupersolvable (N ⋊[MulDistribMulAction.toMulAut J N] J)]
    (Q : Sylow q J) [hQn : (Q : Subgroup J).Normal] (J_p : Sylow p J)
    (ih : ∀ (M : Subgroup J) (J_p' : Sylow p M), Nat.card M < Nat.card J →
      Function.Bijective (fun c : NonabelianH1 ↥M N ↦
        (⟨NonabelianH1.res (J_p' : Subgroup ↥M) c,
          res_mem_invJNonabelian (J_p' : Subgroup ↥M) c⟩ :
          invJNonabelian ↥M N (J_p' : Subgroup ↥M)))) :
    Function.Bijective (fun c : NonabelianH1 J N ↦
      (⟨NonabelianH1.res (J_p : Subgroup J) c,
        res_mem_invJNonabelian (J_p : Subgroup J) c⟩ :
        invJNonabelian J N (J_p : Subgroup J))) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : Fact q.Prime := ⟨hq⟩
  have _ : Group.IsSupersolvable J :=
    Group.IsSupersolvable.of_injective (SemidirectProduct.inr_injective :
      Function.Injective (SemidirectProduct.inr : J →*
        N ⋊[MulDistribMulAction.toMulAut J N] J))
  obtain ⟨M₀, hM₀⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := J) ({q}ᶜ)
  have hJp_pi : IsPiGroup ({q}ᶜ : Set ℕ) (J_p : Subgroup J) := by
    rw [isPiGroup_iff]
    intro x
    refine ⟨isOfFinOrder_of_finite x, fun r hr hd ↦ ?_⟩
    obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp J_p.isPGroup x
    rw [hk] at hd
    exact ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd)) ▸ hne.symm
  obtain ⟨g, hg⟩ := hM₀.exists_conj_le_of_isPiGroup hJp_pi
  let M : Subgroup J := MulAut.conj g⁻¹ • M₀
  have hM : M.IsHallPiSubgroup ({q}ᶜ) := hM₀.conj_smul g⁻¹
  have hJp_le : (J_p : Subgroup J) ≤ M := fun x hx ↦
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr <| by
      simpa [← map_inv] using hg (Subgroup.smul_mem_pointwise_smul x (MulAut.conj g) _ hx)
  have hQM : (Q : Subgroup J).IsComplement' M :=
    isComplement'_of_normal_sylow_of_hallCompl hq Q hM
  have hcop_QN : Nat.Coprime (Nat.card Q) (Nat.card N) := by
    refine coprime_card_of_isPGroup_of_not_dvd hp hNp fun hd ↦ ?_
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp Q.isPGroup
    rw [hk] at hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)).symm
  have hresM : Function.Bijective (NonabelianH1.res (A := N) M) :=
    res_hallCompl_bijective_of_trivial_action hQM hcop_QN
      (trivial_action_of_normal_sylow_ne_max_prime hp hNp hq hne hpq Q)
  let J_p' : Subgroup M := (J_p : Subgroup J).subgroupOf M
  have hcard_Jp' : Nat.card J_p' = Nat.card J_p := Nat.card_congr
    ((J_p'.equivMapOfInjective M.subtype M.subtype_injective).trans
      (MulEquiv.subgroupCongr (Subgroup.map_subgroupOf_eq_of_le hJp_le))).toEquiv
  have hJp'_pg : IsPGroup p J_p' := by
    rw [IsPGroup.iff_card]
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp J_p.isPGroup
    exact ⟨k, hcard_Jp'.trans hk⟩
  have hJp'_idx : ¬ p ∣ J_p'.index := by
    have hmul1 : J_p'.index * Nat.card J_p' = Nat.card M := J_p'.index_mul_card
    have hmul2 : (J_p : Subgroup J).index * Nat.card J_p = Nat.card J :=
      (J_p : Subgroup J).index_mul_card
    have hdiv : J_p'.index ∣ (J_p : Subgroup J).index := by
      have hdvd : Nat.card M ∣ Nat.card J := Subgroup.card_subgroup_dvd_card M
      rw [← hmul1, ← hmul2, hcard_Jp'] at hdvd
      exact Nat.dvd_of_mul_dvd_mul_right Nat.card_pos hdvd
    exact fun h ↦ J_p.not_dvd_index (h.trans hdiv)
  let J_p'_syl : Sylow p M := hJp'_pg.toSylow hJp'_idx
  let hJp'_iso : ↥(J_p'_syl : Subgroup M) ≃* ↥(J_p : Subgroup J) :=
    (MulEquiv.subgroupCongr rfl).trans
      ((J_p'.equivMapOfInjective M.subtype M.subtype_injective).trans
        (MulEquiv.subgroupCongr (Subgroup.map_subgroupOf_eq_of_le hJp_le)))
  have hcard_lt : Nat.card M < Nat.card J := by
    refine lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card M))
      fun heq ↦ ?_
    exact (isPiGroup_iff_prime_dvd_card.mp hM.isPiGroup q hq (heq ▸ hq_dvd)) rfl
  have hih := ih M J_p'_syl hcard_lt
  have hsm_to : ∀ (x : ↥(J_p'_syl : Subgroup M)) (a : N),
      (ContinuousMonoidHom.id N) (hJp'_iso.toMonoidHom x • a) =
        x • (ContinuousMonoidHom.id N) a := fun _ _ ↦ rfl
  have hsm_symm : ∀ (x : ↥(J_p : Subgroup J)) (a : N),
      (ContinuousMonoidHom.id N) (hJp'_iso.symm.toMonoidHom x • a) =
        x • (ContinuousMonoidHom.id N) a := fun x a ↦ by
    change (hJp'_iso.symm x : J) • a = (x : J) • a
    have happ : (hJp'_iso (hJp'_iso.symm x) : J) = (x : J) :=
      congrArg Subtype.val (hJp'_iso.apply_symm_apply x)
    have hval : (hJp'_iso (hJp'_iso.symm x) : J) = ((hJp'_iso.symm x : M) : J) := rfl
    rw [← hval, happ]
  let mapE : NonabelianH1 ↥(J_p : Subgroup J) N → NonabelianH1 ↥(J_p'_syl : Subgroup M) N :=
    NonabelianH1.map ⟨hJp'_iso.toMonoidHom, continuous_of_discreteTopology⟩
      (ContinuousMonoidHom.id N) hsm_to
  let invE : NonabelianH1 ↥(J_p'_syl : Subgroup M) N → NonabelianH1 ↥(J_p : Subgroup J) N :=
    NonabelianH1.map ⟨hJp'_iso.symm.toMonoidHom, continuous_of_discreteTopology⟩
      (ContinuousMonoidHom.id N) hsm_symm
  have hmapE_bij : Function.Bijective mapE := by
    refine Function.bijective_iff_has_inverse.mpr ⟨invE, ?_, ?_⟩
    · intro c
      induction c using NonabelianH1.induction_on with | mk φ =>
      dsimp only [mapE, invE]
      rw [NonabelianH1.map_mk, NonabelianH1.map_mk]
      refine congrArg NonabelianH1.mk ?_
      ext x
      rw [NonabelianH1.Cocycle.map_apply, NonabelianH1.Cocycle.map_apply]
      simp [hJp'_iso.apply_symm_apply]
    · intro c
      induction c using NonabelianH1.induction_on with | mk φ =>
      dsimp only [mapE, invE]
      rw [NonabelianH1.map_mk, NonabelianH1.map_mk]
      refine congrArg NonabelianH1.mk ?_
      ext x
      rw [NonabelianH1.Cocycle.map_apply, NonabelianH1.Cocycle.map_apply]
      simp [hJp'_iso.symm_apply_apply]
  have hres_comm : ∀ c : NonabelianH1 J N,
      mapE (NonabelianH1.res (J_p : Subgroup J) c) =
        NonabelianH1.res (J_p'_syl : Subgroup M) (NonabelianH1.res M c) := by
    intro c
    induction c using NonabelianH1.induction_on with | mk φ =>
    dsimp only [mapE]
    rw [NonabelianH1.res_mk, NonabelianH1.map_mk, NonabelianH1.res_mk, NonabelianH1.res_mk]
    refine congrArg NonabelianH1.mk ?_
    ext x
    rw [NonabelianH1.Cocycle.map_apply, NonabelianH1.Cocycle.map_apply,
      NonabelianH1.Cocycle.map_apply, NonabelianH1.Cocycle.map_apply]
    rfl
  constructor
  · intro c₁ c₂ heq
    have h1 : NonabelianH1.res (J_p'_syl : Subgroup M) (NonabelianH1.res M c₁) =
        NonabelianH1.res (J_p'_syl : Subgroup M) (NonabelianH1.res M c₂) := by
      rw [← hres_comm c₁, ← hres_comm c₂]
      exact congrArg (fun h ↦ mapE h.1) heq
    exact hresM.1 (hih.1 (Subtype.ext h1))
  · rintro ⟨c₀, hc₀⟩
    have hc₀' : mapE c₀ ∈ invJNonabelian ↥M N (J_p'_syl : Subgroup M) := by
      induction c₀ using NonabelianH1.induction_on with | mk φ₀ =>
      rw [mem_invJNonabelian_iff] at hc₀ ⊢
      intro m
      have hcm := hc₀ (m : J)
      rw [cohomConj_mk, resInclusion_mk, resInclusion_mk, NonabelianH1.mk_eq_mk_iff] at hcm
      dsimp only [mapE]
      rw [NonabelianH1.map_mk, cohomConj_mk, resInclusion_mk, resInclusion_mk,
        NonabelianH1.mk_eq_mk_iff]
      obtain ⟨a, ha⟩ := hcm
      refine ⟨a, fun y ↦ ?_⟩
      have hy_inf :
          (y : J) ∈ (J_p : Subgroup J) ⊓ ConjAct.toConjAct (m : J)⁻¹ • (J_p : Subgroup J) :=
        ⟨y.2.1, (mem_conjAct_inv_smul_iff (J_p : Subgroup J) (m : J) (y : J)).mpr
          ((mem_conjAct_inv_smul_iff (J_p'_syl : Subgroup M) m y).mp y.2.2)⟩
      have h1 := ha ⟨(y : J), hy_inf⟩
      simp only [resCocycle_apply, cocycleConj_apply, NonabelianH1.Cocycle.map_apply,
        ContinuousMonoidHom.coe_mk, ContinuousMonoidHom.coe_id, id_eq, Subgroup.smul_def]
        at h1 ⊢
      exact h1
    obtain ⟨d, hd⟩ := hih.2 ⟨mapE c₀, hc₀'⟩
    obtain ⟨c, rfl⟩ := hresM.2 d
    refine ⟨c, Subtype.ext (hmapE_bij.1 ?_)⟩
    rw [hres_comm]
    exact congrArg Subtype.val hd

section TwistedFix

private def twistFixSubgroup {J N : Type*} [Group J] [TopologicalSpace J] [Group N]
    [TopologicalSpace N] [MulDistribMulAction J N] (φ : NonabelianH1.Cocycle J N)
    (Q : Subgroup J) : Subgroup N where
  carrier := {a : N | ∀ x : Q, φ x * ((x : J) • a) * (φ x)⁻¹ = a}
  mul_mem' {a b} ha hb x := by
    rw [smul_mul']
    calc φ x * ((x : J) • a * (x : J) • b) * (φ x)⁻¹
        = (φ x * ((x : J) • a) * (φ x)⁻¹) * (φ x * ((x : J) • b) * (φ x)⁻¹) := by group
      _ = a * b := by rw [ha x, hb x]
  one_mem' x := by simp
  inv_mem' {a} ha x := by
    rw [smul_inv']
    calc φ x * ((x : J) • a)⁻¹ * (φ x)⁻¹
        = (φ x * ((x : J) • a) * (φ x)⁻¹)⁻¹ := by group
      _ = a⁻¹ := by rw [ha x]

private structure TwistedSub {J N : Type*} [Group J] [TopologicalSpace J] [Group N]
    [TopologicalSpace N] [MulDistribMulAction J N] (φ : NonabelianH1.Cocycle J N)
    (Q : Subgroup J) where
  val : ↥(twistFixSubgroup φ Q)

private instance instGroupTwistedSub {J N : Type*} [Group J] [TopologicalSpace J] [Group N]
    [TopologicalSpace N] [MulDistribMulAction J N] (φ : NonabelianH1.Cocycle J N)
    (Q : Subgroup J) : Group (TwistedSub φ Q) where
  mul a b := ⟨a.val * b.val⟩
  mul_assoc a b c := congrArg TwistedSub.mk (mul_assoc a.val b.val c.val)
  one := ⟨1⟩
  one_mul a := congrArg TwistedSub.mk (one_mul a.val)
  mul_one a := congrArg TwistedSub.mk (mul_one a.val)
  inv a := ⟨a.val⁻¹⟩
  inv_mul_cancel a := congrArg TwistedSub.mk (inv_mul_cancel a.val)

private instance instFiniteTwistedSub {J N : Type*} [Group J] [TopologicalSpace J] [Group N]
    [TopologicalSpace N] [Finite N] [MulDistribMulAction J N] (φ : NonabelianH1.Cocycle J N)
    (Q : Subgroup J) : Finite (TwistedSub φ Q) :=
  Finite.of_injective TwistedSub.val fun a b h ↦ by cases a; cases b; cases h; rfl

private instance instTopologicalSpaceTwistedSub {J N : Type*} [Group J] [TopologicalSpace J]
    [Group N] [TopologicalSpace N] [MulDistribMulAction J N] (φ : NonabelianH1.Cocycle J N)
    (Q : Subgroup J) : TopologicalSpace (TwistedSub φ Q) := ⊥

private instance instDiscreteTopologyTwistedSub {J N : Type*} [Group J] [TopologicalSpace J]
    [Group N] [TopologicalSpace N] [MulDistribMulAction J N] (φ : NonabelianH1.Cocycle J N)
    (Q : Subgroup J) : DiscreteTopology (TwistedSub φ Q) := ⟨rfl⟩

private lemma twistFix_smul_mem {J N : Type*} [Group J] [TopologicalSpace J] [Group N]
    [TopologicalSpace N] [MulDistribMulAction J N] (φ : NonabelianH1.Cocycle J N)
    (Q : Subgroup J) [hQn : Q.Normal] (j : J) {a : N} (ha : a ∈ twistFixSubgroup φ Q) :
    φ j * (j • a) * (φ j)⁻¹ ∈ twistFixSubgroup φ Q := by
  intro x
  let x' : Q := ⟨j⁻¹ * (x : J) * j, hQn.conj_mem' (x : J) x.2 j⟩
  have hx' : (x : J) * j = j * (x' : J) := by simp [x', mul_assoc]
  have hcoc : φ ((x : J) * j) = φ (j * (x' : J)) := congrArg φ hx'
  rw [φ.apply_mul, φ.apply_mul] at hcoc
  have hact : (x : J) • (φ j * (j • a) * (φ j)⁻¹) =
      ((x : J) • φ j) * (((x : J) * j) • a) * ((x : J) • φ j)⁻¹ := by
    simp [smul_mul', smul_inv', mul_smul]
  rw [hact, hx', mul_smul, ← mul_assoc, ← mul_assoc, hcoc]
  calc φ j * (j • φ x') * (j • ((x' : J) • a)) * ((x : J) • φ j)⁻¹ * (φ x)⁻¹
      = φ j * (j • (φ x' * ((x' : J) • a))) * (φ x * ((x : J) • φ j))⁻¹ := by
          rw [smul_mul']; group
    _ = φ j * (j • (φ x' * ((x' : J) • a))) * (φ j * (j • φ x'))⁻¹ := by rw [hcoc]
    _ = φ j * (j • (φ x' * ((x' : J) • a) * (φ x')⁻¹)) * (φ j)⁻¹ := by
          simp only [smul_mul', smul_inv', mul_inv_rev]; group
    _ = φ j * (j • a) * (φ j)⁻¹ := by rw [ha x']

private instance instMulDistribMulActionTwistedSub {J N : Type*} [Group J] [TopologicalSpace J]
    [Group N] [TopologicalSpace N] [MulDistribMulAction J N] (φ : NonabelianH1.Cocycle J N)
    (Q : Subgroup J) [hQn : Q.Normal] : MulDistribMulAction J (TwistedSub φ Q) where
  smul j a := ⟨⟨φ j * (j • (a.val : N)) * (φ j)⁻¹, twistFix_smul_mem φ Q j a.val.2⟩⟩
  one_smul a := by
    apply congrArg TwistedSub.mk; apply Subtype.ext
    change φ 1 * ((1 : J) • (a.val : N)) * (φ 1)⁻¹ = a.val
    simp [φ.apply_one]
  mul_smul j₁ j₂ a := by
    apply congrArg TwistedSub.mk; apply Subtype.ext
    change φ (j₁ * j₂) * ((j₁ * j₂) • (a.val : N)) * (φ (j₁ * j₂))⁻¹ =
      φ j₁ * (j₁ • (φ j₂ * (j₂ • (a.val : N)) * (φ j₂)⁻¹)) * (φ j₁)⁻¹
    rw [φ.apply_mul, mul_smul, smul_mul', smul_mul', smul_inv']
    group
  smul_mul j a b := by
    apply congrArg TwistedSub.mk; apply Subtype.ext
    change φ j * (j • ((a.val : N) * (b.val : N))) * (φ j)⁻¹ =
      (φ j * (j • (a.val : N)) * (φ j)⁻¹) * (φ j * (j • (b.val : N)) * (φ j)⁻¹)
    rw [smul_mul']
    group
  smul_one j := by
    apply congrArg TwistedSub.mk; apply Subtype.ext
    change φ j * (j • (1 : N)) * (φ j)⁻¹ = 1
    simp

private theorem prop_nilp_case_eq_inj
    {J N : Type*} [Group J] [Finite J] [TopologicalSpace J] [DiscreteTopology J]
    [Group N] [Finite N] [TopologicalSpace N] [DiscreteTopology N] [MulDistribMulAction J N]
    {p : ℕ} (hp : p.Prime) (hNp : IsPGroup p N)
    [Group.IsSupersolvable (N ⋊[MulDistribMulAction.toMulAut J N] J)]
    (Q : Sylow p J) [hQn : (Q : Subgroup J).Normal] {M : Subgroup J}
    (hQM : (Q : Subgroup J).IsComplement' M) (hM : M.IsHallPiSubgroup ({p}ᶜ)) :
    Function.Injective (NonabelianH1.res (A := N) (Q : Subgroup J)) := by
  have _ : ContinuousMul N := ⟨continuous_of_discreteTopology⟩
  have _ : ContinuousSMul J N := ⟨continuous_of_discreteTopology⟩
  intro c₁ c₂ heq
  induction c₁ using NonabelianH1.induction_on with | mk φ₁ =>
  induction c₂ using NonabelianH1.induction_on with | mk φ₂ =>
  rw [NonabelianH1.res_mk, NonabelianH1.res_mk, NonabelianH1.mk_eq_mk_iff] at heq
  obtain ⟨a₀, ha₀⟩ := heq
  let φ₁' : NonabelianH1.Cocycle J N := φ₁.twist a₀
  have hφ_eq : ∀ x : (Q : Subgroup J), φ₁' x = φ₂ x := fun x ↦ by
    simpa [φ₁', NonabelianH1.Cocycle.twist_apply, NonabelianH1.Cocycle.map_apply,
      Subgroup.smul_def] using (ha₀ x).symm
  have hmem_twist : ∀ j : J, φ₂ j * (φ₁' j)⁻¹ ∈ twistFixSubgroup φ₁' (Q : Subgroup J) := by
    intro j x
    let x' : (Q : Subgroup J) := ⟨j⁻¹ * (x : J) * j, hQn.conj_mem' (x : J) x.2 j⟩
    have hxj : (x : J) * j = j * (x' : J) := by simp [x', mul_assoc]
    have h1 : φ₁' ((x : J) * j) = φ₁' (j * (x' : J)) := congrArg φ₁' hxj
    have h2 : φ₂ ((x : J) * j) = φ₂ (j * (x' : J)) := congrArg φ₂ hxj
    rw [φ₁'.apply_mul, φ₁'.apply_mul] at h1
    rw [φ₂.apply_mul, φ₂.apply_mul, ← hφ_eq x, ← hφ_eq x'] at h2
    have h3 : (x : J) • φ₂ j = (φ₁' x)⁻¹ * φ₂ j * (j • φ₁' x') := by
      simpa [mul_assoc] using congrArg (fun z : N ↦ (φ₁' x)⁻¹ * z) h2
    have h4 : j • φ₁' x' = (φ₁' j)⁻¹ * φ₁' x * ((x : J) • φ₁' j) := by
      simpa [mul_assoc] using congrArg (fun z : N ↦ (φ₁' j)⁻¹ * z) h1.symm
    rw [smul_mul', smul_inv', h3, h4]
    group
  let ψM : NonabelianH1.Cocycle ↥M (TwistedSub φ₁' (Q : Subgroup J)) :=
    { toFun := fun m ↦ ⟨⟨φ₂ m * (φ₁' m)⁻¹, hmem_twist m⟩⟩
      continuous_toFun := continuous_of_discreteTopology
      map_mul' := fun m₁ m₂ ↦ by
        apply congrArg TwistedSub.mk; apply Subtype.ext
        change φ₂ (m₁ * m₂) * (φ₁' (m₁ * m₂))⁻¹ =
          (φ₂ m₁ * (φ₁' m₁)⁻¹) * (φ₁' m₁ * ((m₁ : J) • (φ₂ m₂ * (φ₁' m₂)⁻¹)) * (φ₁' m₁)⁻¹)
        rw [φ₂.apply_mul, φ₁'.apply_mul, smul_mul', smul_inv']
        group }
  have hTw_pg : IsPGroup p (TwistedSub φ₁' (Q : Subgroup J)) := by
    let f : TwistedSub φ₁' (Q : Subgroup J) →* N :=
      { toFun := fun a ↦ (a.val : N)
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    have hfinj : Function.Injective f := fun a b h ↦ by
      cases a; cases b; exact congrArg TwistedSub.mk (Subtype.ext h)
    intro a
    obtain ⟨k, hk⟩ := hNp (f a)
    exact ⟨k, hfinj (by rw [map_pow, map_one, hk])⟩
  have _ : Group.IsSupersolvable J :=
    Group.IsSupersolvable.of_injective (SemidirectProduct.inr_injective :
      Function.Injective (SemidirectProduct.inr : J →*
        N ⋊[MulDistribMulAction.toMulAut J N] J))
  have _ : Group.IsSolvable
      (TwistedSub φ₁' (Q : Subgroup J) ⋊[MulDistribMulAction.toMulAut ↥M _] ↥M) :=
    isSolvable_semidirect_of_isPGroup_of_isSupersolvable hp hTw_pg
  have hcop : Nat.Coprime (Nat.card ↥M) (Nat.card (TwistedSub φ₁' (Q : Subgroup J))) :=
    coprime_card_of_isPGroup_of_isPiGroup hp hTw_pg hM.isPiGroup
  have _ : Subsingleton (NonabelianH1 ↥M (TwistedSub φ₁' (Q : Subgroup J))) :=
    subsingleton_nonabelianH1_of_isSolvable_of_coprime hcop
  have htriv : NonabelianH1.mk ψM = 1 := Subsingleton.elim _ _
  rw [NonabelianH1.mk_eq_one_iff] at htriv
  obtain ⟨b, hb⟩ := htriv
  let bN : N := (b.val : N)
  have hbQ : ∀ x : (Q : Subgroup J), φ₁' x * ((x : J) • bN) * (φ₁' x)⁻¹ = bN := b.val.2
  have hcoc_all : ∀ j : J, φ₂ j = bN⁻¹ * φ₁' j * (j • bN) := by
    intro j
    obtain ⟨⟨q₀, m₀⟩, hj⟩ := (SemidirectProduct.mulEquivSubgroup hQM).surjective j
    subst hj
    rw [SemidirectProduct.mulEquivSubgroup_apply]
    dsimp only
    have hbm : φ₂ m₀ * (φ₁' m₀)⁻¹ = bN⁻¹ * (φ₁' m₀ * ((m₀ : J) • bN) * (φ₁' m₀)⁻¹) :=
      congrArg (fun z : TwistedSub φ₁' (Q : Subgroup J) ↦ (z.val : N)) (hb m₀)
    have hm_eq : φ₂ m₀ = bN⁻¹ * φ₁' m₀ * ((m₀ : J) • bN) := by
      simpa [mul_assoc] using congrArg (· * φ₁' m₀) hbm
    have hq_b : (q₀ : J) • bN = (φ₁' q₀)⁻¹ * bN * φ₁' q₀ := by
      simpa [mul_assoc] using congrArg (fun z : N ↦ (φ₁' q₀)⁻¹ * z * φ₁' q₀) (hbQ q₀)
    rw [φ₂.apply_mul, ← hφ_eq q₀, φ₁'.apply_mul, mul_smul, hm_eq, smul_mul', smul_mul',
      smul_inv', hq_b]
    group
  rw [← NonabelianH1.mk_twist φ₁ a₀]
  exact NonabelianH1.mk_eq_mk_iff.mpr ⟨bN, hcoc_all⟩

end TwistedFix

private theorem prop_nilp_case_eq_surj
    {J N : Type*} [Group J] [Finite J] [TopologicalSpace J] [DiscreteTopology J]
    [Group N] [Finite N] [TopologicalSpace N] [DiscreteTopology N] [MulDistribMulAction J N]
    {p : ℕ} (hp : p.Prime) (hNp : IsPGroup p N)
    [Group.IsSupersolvable (N ⋊[MulDistribMulAction.toMulAut J N] J)]
    (Q : Sylow p J) [hQn : (Q : Subgroup J).Normal] {M : Subgroup J}
    (hQM : (Q : Subgroup J).IsComplement' M) (hM : M.IsHallPiSubgroup ({p}ᶜ))
    (c₀ : invJNonabelian J N (Q : Subgroup J)) :
    ∃ c : NonabelianH1 J N, NonabelianH1.res (Q : Subgroup J) c = c₀.1 := by
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨φ, hφ⟩ := NonabelianH1.mk_surjective c₀.1
  have hc₀ := c₀.2
  rw [← hφ, mem_invJNonabelian_iff] at hc₀
  let G := N ⋊[MulDistribMulAction.toMulAut J N] J
  have _ : Finite G := Finite.of_equiv (N × J) SemidirectProduct.equivProd.symm
  let N₀ : Subgroup G := SemidirectProduct.inl.range
  have _ : N₀.Normal := by
    rw [show N₀ = (SemidirectProduct.rightHom : G →* J).ker from
      SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  let ι : (N ⋊[MulDistribMulAction.toMulAut ↥(Q : Subgroup J) N] ↥(Q : Subgroup J)) →* G :=
    { toFun := fun x ↦ ⟨x.left, (x.right : J)⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ by ext <;> rfl }
  have hι_inj : Function.Injective ι := fun x y h ↦
    SemidirectProduct.ext
      (by simpa [ι] using congrArg SemidirectProduct.left h)
      (Subtype.ext (by simpa [ι] using congrArg SemidirectProduct.right h))
  let Q' : Subgroup G := (twistedGraphOfCocycle φ).map ι
  have hQ'_card : Nat.card Q' = Nat.card Q := by
    rw [← Nat.card_congr ((twistedGraphOfCocycle φ).equivMapOfInjective ι hι_inj).toEquiv]
    exact Nat.card_congr
      { toFun := fun x ↦ x.1.right
        invFun := fun y ↦ ⟨⟨φ y, y⟩, (mem_twistedGraphOfCocycle_iff φ _).mpr rfl⟩
        left_inv := fun ⟨⟨a, y⟩, hy⟩ ↦ by
          have ha : a = φ y := (mem_twistedGraphOfCocycle_iff φ _).mp hy
          subst ha; rfl
        right_inv := fun _ ↦ rfl }
  have hQ'_pg : IsPGroup p Q' := by
    rw [IsPGroup.iff_card]
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp Q.isPGroup
    exact ⟨k, hQ'_card.trans hk⟩
  let H : Subgroup G := Subgroup.normalizer (Q' : Set G)
  have hex_norm : ∀ j : J, ∃ m : N, (⟨m, j⟩ : G) ∈ H := by
    intro j
    have hcj := hc₀ j
    rw [cohomConj_mk, resInclusion_mk, resInclusion_mk, NonabelianH1.mk_eq_mk_iff] at hcj
    obtain ⟨n, hn⟩ := hcj
    refine ⟨(j • n)⁻¹, ?_⟩
    have hle : ConjAct.toConjAct (⟨(j • n)⁻¹, j⟩ : G) • Q' ≤ Q' := by
      rintro z ⟨w, ⟨⟨a, y⟩, hy, rfl⟩, rfl⟩
      have ha : a = φ y := (mem_twistedGraphOfCocycle_iff φ _).mp hy
      subst ha
      have hy_inf : (y : J) ∈ (Q : Subgroup J) ⊓ ConjAct.toConjAct j⁻¹ • (Q : Subgroup J) :=
        ⟨y.2, (mem_conjAct_inv_smul_iff (Q : Subgroup J) j (y : J)).mpr
          (hQn.conj_mem (y : J) y.2 j)⟩
      have hny := hn ⟨(y : J), hy_inf⟩
      simp only [resCocycle_apply, cocycleConj_apply, Subgroup.smul_def] at hny
      let x : (Q : Subgroup J) := ⟨j * (y : J) * j⁻¹, hQn.conj_mem (y : J) y.2 j⟩
      have hxj : φ x = (j • n)⁻¹ * (j • φ y) * ((x : J) • (j • n)) := by
        have h2 := congrArg (j • ·) hny
        rw [smul_inv_smul, smul_mul', smul_mul', smul_inv'] at h2
        have hact : j • ((y : J) • n) = (x : J) • (j • n) := by
          rw [← mul_smul, show j * (y : J) = (x : J) * j by simp [x, mul_assoc], mul_smul]
        rwa [hact] at h2
      refine ⟨⟨φ x, x⟩, (mem_twistedGraphOfCocycle_iff φ _).mpr rfl, ?_⟩
      change ι ⟨φ x, x⟩ = ConjAct.toConjAct (⟨(j • n)⁻¹, j⟩ : G) • ι ⟨φ y, y⟩
      rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct]
      have hι_mk : ∀ (a : N) (b : ↥(Q : Subgroup J)), ι ⟨a, b⟩ = ⟨a, (b : J)⟩ := fun _ _ ↦ rfl
      rw [hι_mk, hι_mk]
      apply SemidirectProduct.ext
      · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left,
          SemidirectProduct.inv_left, SemidirectProduct.mul_right]
        simp only [inv_inv]
        change φ x = (j • n)⁻¹ * (j • φ y) * (j * (y : J)) • (j⁻¹ • (j • n))
        rw [inv_smul_smul, show j * (y : J) = (x : J) * j by simp [x, mul_assoc], mul_smul]
        exact hxj
      · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, SemidirectProduct.inv_right]
    have hcard_eq : Nat.card ↥(ConjAct.toConjAct (⟨(j • n)⁻¹, j⟩ : G) • Q') = Nat.card Q' :=
      Nat.card_congr
        { toFun := fun ⟨z, hz⟩ ↦ ⟨(ConjAct.toConjAct (⟨(j • n)⁻¹, j⟩ : G))⁻¹ • z,
            Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hz⟩
          invFun := fun ⟨z, hz⟩ ↦ ⟨ConjAct.toConjAct (⟨(j • n)⁻¹, j⟩ : G) • z,
            Subgroup.smul_mem_pointwise_smul z _ _ hz⟩
          left_inv := fun ⟨z, _⟩ ↦
            Subtype.ext (smul_inv_smul (ConjAct.toConjAct (⟨(j • n)⁻¹, j⟩ : G)) z)
          right_inv := fun ⟨z, _⟩ ↦
            Subtype.ext (inv_smul_smul (ConjAct.toConjAct (⟨(j • n)⁻¹, j⟩ : G)) z) }
    have hsmul_eq : ConjAct.toConjAct (⟨(j • n)⁻¹, j⟩ : G) • Q' = Q' := by
      have hle_sub : (ConjAct.toConjAct (⟨(j • n)⁻¹, j⟩ : G) • Q').subgroupOf Q' = ⊤ := by
        apply Subgroup.eq_top_of_card_eq
        have hc := Nat.card_congr (((ConjAct.toConjAct (⟨(j • n)⁻¹, j⟩ : G) • Q').subgroupOf
          Q').equivMapOfInjective Q'.subtype Q'.subtype_injective).toEquiv
        rw [Subgroup.map_subgroupOf_eq_of_le hle] at hc
        exact hc.trans hcard_eq
      refine le_antisymm hle fun z hz ↦ ?_
      have htop : (⟨z, hz⟩ : Q') ∈
          (ConjAct.toConjAct (⟨(j • n)⁻¹, j⟩ : G) • Q').subgroupOf Q' := by
        rw [hle_sub]; trivial
      exact htop
    rw [Subgroup.mem_normalizer_iff]
    intro h
    constructor
    · intro hh
      have hm : ConjAct.toConjAct (⟨(j • n)⁻¹, j⟩ : G) • h ∈
          ConjAct.toConjAct (⟨(j • n)⁻¹, j⟩ : G) • Q' :=
        Subgroup.smul_mem_pointwise_smul h _ Q' hh
      rw [hsmul_eq] at hm
      simpa [ConjAct.smul_def, mul_assoc] using hm
    · intro hh
      have hm : ConjAct.toConjAct (⟨(j • n)⁻¹, j⟩ : G) • h ∈ Q' := by
        simpa [ConjAct.smul_def, mul_assoc] using hh
      rw [← hsmul_eq] at hm
      exact Subgroup.smul_mem_pointwise_smul_iff.mp hm
  let rH : ↥H →* J := SemidirectProduct.rightHom.comp H.subtype
  have hrH_surj : Function.Surjective rH := fun j ↦ by
    obtain ⟨m, hm⟩ := hex_norm j
    exact ⟨⟨⟨m, j⟩, hm⟩, rfl⟩
  have hrH_ker : IsPGroup p rH.ker := by
    intro ⟨⟨h, hh⟩, hker⟩
    have hh_ker : h ∈ (SemidirectProduct.rightHom : G →* J).ker := hker
    rw [← SemidirectProduct.range_inl_eq_ker_rightHom] at hh_ker
    obtain ⟨n, hn⟩ := hh_ker
    obtain ⟨k, hk⟩ := hNp n
    refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
    simpa [← hn, map_pow] using congrArg (SemidirectProduct.inl : N →* G) hk
  have _ : Group.IsSolvable ↥H := Group.IsSupersolvable.toIsPolycyclic.isSolvable
  obtain ⟨M₀', hM₀'⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := ↥H) ({p}ᶜ)
  let M' : Subgroup G := M₀'.map H.subtype
  have hM'_card : Nat.card M' = Nat.card M := by
    rw [← Nat.card_congr (M₀'.equivMapOfInjective H.subtype H.subtype_injective).toEquiv]
    exact card_hallPiSubgroup_compl_eq hp rH hrH_surj hrH_ker hM₀' hM
  have hM'_pi : IsPiGroup ({p}ᶜ : Set ℕ) M' := by
    rw [isPiGroup_iff]
    intro g
    obtain ⟨m, hm, hmg⟩ := g.2
    have hord : orderOf g = orderOf (⟨m, hm⟩ : M₀') := by
      have hm_eq : M'.subtype g = H.subtype (M₀'.subtype ⟨m, hm⟩) := hmg.symm
      calc orderOf g
          = orderOf (M'.subtype g) :=
              (orderOf_injective M'.subtype M'.subtype_injective g).symm
        _ = orderOf (H.subtype (M₀'.subtype ⟨m, hm⟩)) := congrArg orderOf hm_eq
        _ = orderOf (⟨m, hm⟩ : M₀') := by
              rw [orderOf_injective H.subtype H.subtype_injective,
                orderOf_injective M₀'.subtype M₀'.subtype_injective]
    have hm_pi := isPiGroup_iff.mp hM₀'.isPiGroup ⟨m, hm⟩
    refine ⟨isOfFinOrder_of_finite g, fun q hq hd ↦ hm_pi.2 q hq ?_⟩
    exact hord ▸ hd
  let K : Subgroup G := Q' ⊔ M'
  have hK_le_H : K ≤ H := sup_le Subgroup.le_normalizer fun x ⟨y, _, hy⟩ ↦ hy ▸ y.2
  have hQ'_norm_K : (Q'.subgroupOf K).Normal := by
    refine ⟨fun ⟨q, hqK⟩ hq ⟨k, hkK⟩ ↦ ?_⟩
    exact ((Subgroup.mem_normalizer_iff).mp (hK_le_H hkK) q).mp hq
  have hQM'_disj : Q' ⊓ M' = ⊥ :=
    (IsPiGroup.disjoint_of_disjoint disjoint_compl_right
      (isPiGroup_singleton_iff_isPGroup.mpr hQ'_pg) hM'_pi).eq_bot
  have hsup_K : Q'.subgroupOf K ⊔ M'.subgroupOf K = ⊤ := by
    rw [eq_top_iff]
    intro ⟨x, hxK⟩ _
    have heq : (Q'.subgroupOf K ⊔ M'.subgroupOf K).map K.subtype = K := by
      rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le le_sup_left,
        Subgroup.map_subgroupOf_eq_of_le le_sup_right]
    have hx' : x ∈ (Q'.subgroupOf K ⊔ M'.subgroupOf K).map K.subtype := heq.symm ▸ hxK
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx'
    exact (Subtype.ext hyx : y = ⟨x, hxK⟩) ▸ hy
  have hK_mul_sub : ∀ k : K, ∃ q' : Q', ∃ m' : M', (k : G) = (q' : G) * (m' : G) := by
    intro k
    have hk_top : k ∈ (Q'.subgroupOf K ⊔ M'.subgroupOf K : Subgroup K) := hsup_K ▸ trivial
    have hmul := Subgroup.normal_mul (Q'.subgroupOf K) (M'.subgroupOf K)
    rw [← SetLike.mem_coe, hmul] at hk_top
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp hk_top
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, congrArg Subtype.val hab.symm⟩
  have hsub_comp : (Q'.subgroupOf K).IsComplement' (M'.subgroupOf K) := by
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · rw [disjoint_iff_inf_le]
      rintro ⟨x, hxK⟩ ⟨hxQ, hxM⟩
      have hxbot : x ∈ Q' ⊓ M' := ⟨hxQ, hxM⟩
      rw [hQM'_disj] at hxbot
      exact Subtype.ext hxbot
    · have hmul := Subgroup.normal_mul (Q'.subgroupOf K) (M'.subgroupOf K)
      rw [hsup_K] at hmul
      exact hmul.symm
  have hK_card : Nat.card K = Nat.card J := by
    have h1 := hsub_comp.card_mul_card
    have hQK : Nat.card (Q'.subgroupOf K) = Nat.card Q' :=
      (Nat.card_congr ((Q'.subgroupOf K).equivMapOfInjective K.subtype
        K.subtype_injective).toEquiv).trans
        (by rw [Subgroup.map_subgroupOf_eq_of_le le_sup_left])
    have hMK : Nat.card (M'.subgroupOf K) = Nat.card M' :=
      (Nat.card_congr ((M'.subgroupOf K).equivMapOfInjective K.subtype
        K.subtype_injective).toEquiv).trans
        (by rw [Subgroup.map_subgroupOf_eq_of_le le_sup_right])
    rw [hQK, hMK, hQ'_card, hM'_card, hQM.card_mul_card] at h1
    exact h1.symm
  have hN₀K_disj : N₀ ⊓ K = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxN, hxK⟩
    obtain ⟨q', m', hqm⟩ := hK_mul_sub ⟨x, hxK⟩
    have hr1 : SemidirectProduct.rightHom x = 1 := by
      have hxker : x ∈ (SemidirectProduct.rightHom : G →* J).ker := by
        rwa [← SemidirectProduct.range_inl_eq_ker_rightHom]
      exact hxker
    have hr_prod :
        SemidirectProduct.rightHom (q' : G) * SemidirectProduct.rightHom (m' : G) = 1 := by
      rw [← map_mul, ← hqm]
      exact hr1
    have hrm_eq : SemidirectProduct.rightHom (m' : G) = (SemidirectProduct.rightHom (q' : G))⁻¹ :=
      eq_inv_of_mul_eq_one_right hr_prod
    have hrm_Q : SemidirectProduct.rightHom (m' : G) ∈ (Q : Subgroup J) := by
      rw [hrm_eq]
      obtain ⟨w, hw, hwe⟩ := q'.2
      have hw_r : (ι w).right = (w.right : J) := rfl
      rw [← hwe]
      change (ι w).right⁻¹ ∈ (Q : Subgroup J)
      rw [hw_r]
      exact (Q : Subgroup J).inv_mem w.right.2
    have hrm_ndvd : ¬ p ∣ orderOf (SemidirectProduct.rightHom (m' : G)) := fun hd ↦ by
      have hdp : p ∣ orderOf (m' : G) :=
        hd.trans (orderOf_map_dvd SemidirectProduct.rightHom (m' : G))
      have hdm : p ∣ orderOf m' := by simpa [Subgroup.orderOf_mk] using hdp
      exact (isPiGroup_iff.mp hM'_pi m').2 p hp hdm rfl
    obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp Q.isPGroup ⟨_, hrm_Q⟩
    have hk_ord : orderOf (SemidirectProduct.rightHom (m' : G)) = p ^ k := by
      simpa [Subgroup.orderOf_mk] using hk
    have hrm1 : SemidirectProduct.rightHom (m' : G) = 1 := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simpa using orderOf_eq_one_iff.mp hk_ord
      · exfalso
        exact hrm_ndvd (hk_ord ▸ dvd_pow_self p hkpos.ne')
    have hrq1 : SemidirectProduct.rightHom (q' : G) = 1 :=
      inv_eq_one.mp (hrm_eq.symm.trans hrm1)
    have hq'1 : (q' : G) = 1 := by
      obtain ⟨⟨a, y⟩, hy, hwe⟩ := q'.2
      have ha : a = φ y := (mem_twistedGraphOfCocycle_iff φ _).mp hy
      have hy1 : (y : J) = 1 := by simpa [← hwe, ι] using hrq1
      have hy_sub : y = 1 := Subtype.ext hy1
      subst hy_sub ha
      simp [← hwe, ι, φ.apply_one]
    have hx_m' : x = m' := by
      change (⟨x, hxK⟩ : K).1 = (m' : G)
      rw [hqm, hq'1, one_mul]
    have hN₀_pg : IsPGroup p N₀ := by
      rw [IsPGroup.iff_card]
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hNp
      have hcardN₀ : Nat.card N₀ = Nat.card N :=
        (Nat.card_congr (Equiv.ofInjective (SemidirectProduct.inl : N →* G)
          SemidirectProduct.inl_injective)).symm
      exact ⟨k, hcardN₀.trans hk⟩
    have hN₀M'_disj : N₀ ⊓ M' = ⊥ :=
      (IsPiGroup.disjoint_of_disjoint disjoint_compl_right
        (isPiGroup_singleton_iff_isPGroup.mpr hN₀_pg) hM'_pi).eq_bot
    have hx_inf : x ∈ N₀ ⊓ M' := ⟨hxN, hx_m' ▸ m'.2⟩
    rwa [hN₀M'_disj] at hx_inf
  have hK_comp : N₀.IsComplement' K := by
    refine Subgroup.isComplement'_of_card_mul_and_disjoint ?_ (disjoint_iff.mpr hN₀K_disj)
    have hcardN₀ : Nat.card N₀ = Nat.card N :=
      (Nat.card_congr (Equiv.ofInjective (SemidirectProduct.inl : N →* G)
        SemidirectProduct.inl_injective)).symm
    have hcardG : Nat.card G = Nat.card N * Nat.card J := by
      rw [Nat.card_congr (SemidirectProduct.equivProd : G ≃ N × J), Nat.card_prod]
    rw [hcardN₀, hK_card, hcardG]
  obtain ⟨ψ, hψ, -⟩ := exists_twistedGraphOfCocycle_eq_of_isComplement' hK_comp
  refine ⟨NonabelianH1.mk ψ, ?_⟩
  rw [← hφ, res_mk_eq_resTopCocycle]
  refine congrArg NonabelianH1.mk ?_
  ext y
  rw [resTopCocycle_apply]
  have h1 : (⟨ψ (y : J), (y : J)⟩ : G) ∈ K := by
    rw [← hψ, mem_twistedGraphOfCocycle_iff]
  have h2 : (⟨φ y, (y : J)⟩ : G) ∈ K :=
    Subgroup.mem_sup_left ⟨⟨φ y, y⟩, (mem_twistedGraphOfCocycle_iff φ _).mpr rfl, rfl⟩
  have hdiff_K : (⟨ψ (y : J), (y : J)⟩ : G)⁻¹ * ⟨φ y, (y : J)⟩ ∈ K :=
    K.mul_mem (K.inv_mem h1) h2
  have hdiff_N₀ : (⟨ψ (y : J), (y : J)⟩ : G)⁻¹ * ⟨φ y, (y : J)⟩ ∈ N₀ := by
    rw [show N₀ = (SemidirectProduct.rightHom : G →* J).ker from
      SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv]
    simp
  have hdiff_1 : (⟨ψ (y : J), (y : J)⟩ : G)⁻¹ * ⟨φ y, (y : J)⟩ = 1 := by
    have hinf : (⟨ψ (y : J), (y : J)⟩ : G)⁻¹ * ⟨φ y, (y : J)⟩ ∈ N₀ ⊓ K := ⟨hdiff_N₀, hdiff_K⟩
    rwa [hN₀K_disj] at hinf
  have heq_g : (⟨ψ (y : J), (y : J)⟩ : G) = ⟨φ y, (y : J)⟩ := eq_of_inv_mul_eq_one hdiff_1
  exact congrArg SemidirectProduct.left heq_g

private theorem prop_nilp_aux
    {N : Type*} [Group N] [Finite N] [TopologicalSpace N] [DiscreteTopology N]
    {p : ℕ} (hp : p.Prime) (hNp : IsPGroup p N) :
    ∀ (n : ℕ) {J : Type*} [Group J] [Finite J] [TopologicalSpace J] [DiscreteTopology J]
      [MulDistribMulAction J N] [Group.IsSupersolvable (N ⋊[MulDistribMulAction.toMulAut J N] J)]
      (J_p : Sylow p J), Nat.card J ≤ n →
      Function.Bijective (fun c : NonabelianH1 J N ↦
        (⟨NonabelianH1.res (J_p : Subgroup J) c,
          res_mem_invJNonabelian (J_p : Subgroup J) c⟩ :
          invJNonabelian J N (J_p : Subgroup J))) := by
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
  intro J _ _ _ _ _ _ J_p hJn
  have _ : Fact p.Prime := ⟨hp⟩
  by_cases hJpg : IsPGroup p J
  · have htop : (J_p : Subgroup J) = ⊤ :=
      top_le_iff.mp (J_p.2.le_of_ge (fun x ↦ let ⟨k, hk⟩ := hJpg (x : J); ⟨k, Subtype.ext hk⟩)
        le_top)
    rw [htop]
    exact res_mem_invJNonabelian_bijective_of_res_bijective nonabelianH1_res_top_bijective
  · by_cases hpdvd : p ∣ Nat.card J
    · have hcard_gt_one : 1 < Nat.card J :=
        lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd Nat.card_pos hpdvd)
      let q := (Nat.card J).maxPrimeFac
      have hq : q.Prime := Nat.prime_maxPrimeFac_of_one_lt hcard_gt_one
      have hq_dvd : q ∣ Nat.card J := Nat.maxPrimeFac_dvd
      have hq_max : ∀ r : ℕ, r.Prime → r ∣ Nat.card J → r ≤ q := fun r hr hrd ↦
        Nat.le_maxPrimeFac Nat.card_pos.ne' hr hrd
      have _ : Fact q.Prime := ⟨hq⟩
      have _ : Group.IsSupersolvable J :=
        Group.IsSupersolvable.of_injective (SemidirectProduct.inr_injective :
          Function.Injective (SemidirectProduct.inr : J →*
            N ⋊[MulDistribMulAction.toMulAut J N] J))
      by_cases hqp : q = p
      · subst hqp
        have _ : (J_p : Subgroup J).Normal :=
          Group.IsSupersolvable.normal_sylow_of_max_prime hq hq_max J_p
        obtain ⟨M, hM⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := J) ({q}ᶜ)
        have hQM := isComplement'_of_normal_sylow_of_hallCompl hq J_p hM
        constructor
        · intro c₁ c₂ h
          exact prop_nilp_case_eq_inj hq hNp J_p hQM hM (congrArg Subtype.val h)
        · intro c₀
          obtain ⟨c, hc⟩ := prop_nilp_case_eq_surj hq hNp J_p hQM hM c₀
          exact ⟨c, Subtype.ext hc⟩
      · let Q : Sylow q J := default
        have _ : (Q : Subgroup J).Normal :=
          Group.IsSupersolvable.normal_sylow_of_max_prime hq hq_max Q
        refine prop_nilp_case_ne hp hNp hq hqp (hq_max p hp hpdvd) hq_dvd Q J_p ?_
        intro M J_p' hMlt
        have _ : Group.IsSupersolvable (N ⋊[MulDistribMulAction.toMulAut ↥M N] ↥M) :=
          isSupersolvable_semidirect_subgroup M
        exact ih (Nat.card M) (lt_of_lt_of_le hMlt hJn) J_p' le_rfl
    · have _ : Group.IsSupersolvable J :=
        Group.IsSupersolvable.of_injective (SemidirectProduct.inr_injective :
          Function.Injective (SemidirectProduct.inr : J →*
            N ⋊[MulDistribMulAction.toMulAut J N] J))
      have _ : Group.IsSolvable (N ⋊[MulDistribMulAction.toMulAut J N] J) :=
        Group.IsSupersolvable.toIsPolycyclic.isSolvable
      have _ : Group.IsSolvable
          (N ⋊[MulDistribMulAction.toMulAut ↥(J_p : Subgroup J) N] ↥(J_p : Subgroup J)) := by
        have _ := isSupersolvable_semidirect_subgroup (N := N) (J_p : Subgroup J)
        exact Group.IsSupersolvable.toIsPolycyclic.isSolvable
      have hcopJ : Nat.Coprime (Nat.card J) (Nat.card N) :=
        coprime_card_of_isPGroup_of_not_dvd hp hNp hpdvd
      have hndvd_Jp : ¬ p ∣ Nat.card ↥(J_p : Subgroup J) := fun hd ↦
        hpdvd (hd.trans (Subgroup.card_subgroup_dvd_card _))
      have hcopJp : Nat.Coprime (Nat.card ↥(J_p : Subgroup J)) (Nat.card N) :=
        coprime_card_of_isPGroup_of_not_dvd hp hNp hndvd_Jp
      have _ : Subsingleton (NonabelianH1 J N) :=
        subsingleton_nonabelianH1_of_isSolvable_of_coprime hcopJ
      have _ : Subsingleton (NonabelianH1 ↥(J_p : Subgroup J) N) :=
        subsingleton_nonabelianH1_of_isSolvable_of_coprime hcopJp
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨1, Subsingleton.elim _ _⟩⟩

/-- If a finite group `J` acts on a finite `p`-group `N` such that `N ⋊ J` is supersolvable, then
restriction to any Sylow `p`-subgroup `J_p` of `J` induces a bijection
`H¹(J, N) ≃ inv_J H¹(J_p, N)`. -/
theorem prop_nilp
    {J N : Type*} [Group J] [Finite J] [TopologicalSpace J] [DiscreteTopology J]
    [Group N] [Finite N] [TopologicalSpace N] [DiscreteTopology N] [MulDistribMulAction J N]
    {p : ℕ} (hp : p.Prime) (hNp : IsPGroup p N)
    [Group.IsSupersolvable (N ⋊[MulDistribMulAction.toMulAut J N] J)] (J_p : Sylow p J) :
    Function.Bijective (fun c : NonabelianH1 J N ↦
      (⟨NonabelianH1.res (J_p : Subgroup J) c,
        res_mem_invJNonabelian (J_p : Subgroup J) c⟩ :
        invJNonabelian J N (J_p : Subgroup J))) :=
  prop_nilp_aux hp hNp (Nat.card J) J_p le_rfl

/-- Explicit equivalence of pointed sets `H¹(J, N) ≃ inv_J H¹(J_p, N)` from `prop_nilp`. -/
noncomputable def propNilpEquiv
    {J N : Type*} [Group J] [Finite J] [TopologicalSpace J] [DiscreteTopology J]
    [Group N] [Finite N] [TopologicalSpace N] [DiscreteTopology N] [MulDistribMulAction J N]
    {p : ℕ} (hp : p.Prime) (hNp : IsPGroup p N)
    [Group.IsSupersolvable (N ⋊[MulDistribMulAction.toMulAut J N] J)] (J_p : Sylow p J) :
    NonabelianH1 J N ≃ invJNonabelian J N (J_p : Subgroup J) :=
  Equiv.ofBijective _ (prop_nilp hp hNp J_p)

end PropNilp

/-! ### 3. General Nilpotent Case and Local Conjugacy -/

section PropNilAndLemNil

/-- If a finite group `J` acts on a finite nilpotent group `N` such that `N ⋊ J` is
supersolvable, then restriction to Sylow `p`-subgroups `J_p` over all prime divisors `p` of `|J|`
induces a bijection `H¹(J, N) ≃ ∀ p : (Nat.card J).primeFactors, inv_J H¹(J_p, N)`. -/
theorem prop_nil
    {J N : Type*} [Group J] [Finite J] [TopologicalSpace J] [DiscreteTopology J]
    [Group N] [Finite N] [TopologicalSpace N] [DiscreteTopology N] [Group.IsNilpotent N]
    [MulDistribMulAction J N]
    [Group.IsSupersolvable (N ⋊[MulDistribMulAction.toMulAut J N] J)]
    (J_p : ∀ p : (Nat.card J).primeFactors, Sylow p.1 J) :
    Function.Bijective (fun c : NonabelianH1 J N ↦ fun p : (Nat.card J).primeFactors ↦
      (⟨NonabelianH1.res (J_p p : Subgroup J) c,
        res_mem_invJNonabelian (J_p p : Subgroup J) c⟩ :
        invJNonabelian J N (J_p p : Subgroup J))) := by
  classical
  let P : (q : (Nat.card N).primeFactors) → Sylow q.1 N := fun q ↦ by
    have _ : Fact q.1.Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
    exact default
  let eTop := prodEquiv (J := J) P
  let eBot : (∀ p : (Nat.card J).primeFactors, invJNonabelian J N (J_p p : Subgroup J)) ≃
      ∀ q : (Nat.card N).primeFactors, ∀ p : (Nat.card J).primeFactors,
        invJNonabelian J ↥(P q : Subgroup N) (J_p p : Subgroup J) :=
    (Equiv.piCongrRight fun p ↦ invJNonabelianProdEquiv P (J_p p : Subgroup J)).trans
      (Equiv.piComm _)
  let g : (∀ q : (Nat.card N).primeFactors, NonabelianH1 J ↥(P q : Subgroup N)) →
      ∀ q : (Nat.card N).primeFactors, ∀ p : (Nat.card J).primeFactors,
        invJNonabelian J ↥(P q : Subgroup N) (J_p p : Subgroup J) :=
    fun c q p ↦ ⟨NonabelianH1.res (J_p p : Subgroup J) (c q),
      res_mem_invJNonabelian (J_p p : Subgroup J) (c q)⟩
  have hcomm : ∀ c : NonabelianH1 J N,
      eBot (fun p ↦ ⟨NonabelianH1.res (J_p p : Subgroup J) c,
        res_mem_invJNonabelian (J_p p : Subgroup J) c⟩) = g (eTop c) := fun c ↦ by
    ext q p
    exact invJNonabelianProdEquiv_res P (J_p p : Subgroup J) c q
  have hcomp : (fun c ↦ eBot (fun p ↦ ⟨NonabelianH1.res (J_p p : Subgroup J) c,
      res_mem_invJNonabelian (J_p p : Subgroup J) c⟩)) = g ∘ eTop := funext hcomm
  suffices hg_bij : Function.Bijective g by
    have h1 : Function.Bijective (g ∘ eTop) := hg_bij.comp eTop.bijective
    rw [← hcomp] at h1
    exact (eBot.bijective.of_comp_iff' _).mp h1
  have hcoord : ∀ q : (Nat.card N).primeFactors,
      Function.Bijective (fun c : NonabelianH1 J ↥(P q : Subgroup N) ↦
        fun p : (Nat.card J).primeFactors ↦
          (⟨NonabelianH1.res (J_p p : Subgroup J) c,
            res_mem_invJNonabelian (J_p p : Subgroup J) c⟩ :
            invJNonabelian J ↥(P q : Subgroup N) (J_p p : Subgroup J))) := by
    intro q
    have hq : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
    have _ : Fact q.1.Prime := ⟨hq⟩
    have hPq_pg : IsPGroup q.1 ↥(P q : Subgroup N) := (P q).isPGroup
    have _ : Group.IsSupersolvable
        (↥(P q : Subgroup N) ⋊[MulDistribMulAction.toMulAut J ↥(P q : Subgroup N)] J) := by
      let emb : (↥(P q : Subgroup N) ⋊[MulDistribMulAction.toMulAut J ↥(P q : Subgroup N)] J) →*
          (N ⋊[MulDistribMulAction.toMulAut J N] J) :=
        { toFun := fun x ↦ ⟨(x.left : N), x.right⟩
          map_one' := rfl
          map_mul' := fun x y ↦ SemidirectProduct.ext
            (by simp [SemidirectProduct.mul_left, coe_smul_sylow]) rfl }
      have hinj : Function.Injective emb := fun x y h ↦
        SemidirectProduct.ext
          (Subtype.ext (by simpa [emb] using congrArg SemidirectProduct.left h))
          (by simpa [emb] using congrArg SemidirectProduct.right h)
      exact Group.IsSupersolvable.of_injective hinj
    have hsub_p : ∀ p : (Nat.card J).primeFactors, p.1 ≠ q.1 →
        Subsingleton (invJNonabelian J ↥(P q : Subgroup N) (J_p p : Subgroup J)) := by
      intro p hpq
      have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
      have _ : Fact p.1.Prime := ⟨hp⟩
      have hndvd : ¬ q.1 ∣ Nat.card ↥(J_p p : Subgroup J) := by
        intro hd
        obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (J_p p).isPGroup
        rw [hk] at hd
        exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)).symm
      have _ : Group.IsSupersolvable
          (↥(P q : Subgroup N) ⋊[MulDistribMulAction.toMulAut ↥(J_p p : Subgroup J)
            ↥(P q : Subgroup N)] ↥(J_p p : Subgroup J)) :=
        isSupersolvable_semidirect_subgroup (J_p p : Subgroup J)
      have _ : Group.IsSolvable
          (↥(P q : Subgroup N) ⋊[MulDistribMulAction.toMulAut ↥(J_p p : Subgroup J)
            ↥(P q : Subgroup N)] ↥(J_p p : Subgroup J)) :=
        Group.IsSupersolvable.toIsPolycyclic.isSolvable
      have _ : Subsingleton (NonabelianH1 ↥(J_p p : Subgroup J) ↥(P q : Subgroup N)) :=
        subsingleton_nonabelianH1_of_isSolvable_of_coprime
          (coprime_card_of_isPGroup_of_not_dvd hq hPq_pg hndvd)
      exact ⟨fun ⟨a, _⟩ ⟨b, _⟩ ↦ Subtype.ext (Subsingleton.elim a b)⟩
    by_cases hqJ : q.1 ∈ (Nat.card J).primeFactors
    · let p₀ : (Nat.card J).primeFactors := ⟨q.1, hqJ⟩
      have hbij₀ := prop_nilp hq hPq_pg (J_p p₀)
      constructor
      · intro c₁ c₂ h
        exact hbij₀.1 (congrFun h p₀)
      · intro y
        obtain ⟨c, hc⟩ := hbij₀.2 (y p₀)
        refine ⟨c, funext fun p ↦ ?_⟩
        by_cases hpp : p = p₀
        · subst hpp; exact hc
        · exact @Subsingleton.elim _ (hsub_p p (fun h ↦ hpp (Subtype.ext h))) _ _
    · have hndvdJ : ¬ q.1 ∣ Nat.card J := fun hd ↦
        hqJ (Nat.mem_primeFactors.mpr ⟨hq, hd, Nat.card_pos.ne'⟩)
      have _ : Group.IsSolvable
          (↥(P q : Subgroup N) ⋊[MulDistribMulAction.toMulAut J ↥(P q : Subgroup N)] J) :=
        Group.IsSupersolvable.toIsPolycyclic.isSolvable
      have _ : Subsingleton (NonabelianH1 J ↥(P q : Subgroup N)) :=
        subsingleton_nonabelianH1_of_isSolvable_of_coprime
          (coprime_card_of_isPGroup_of_not_dvd hq hPq_pg hndvdJ)
      have _ : ∀ p : (Nat.card J).primeFactors,
          Subsingleton (invJNonabelian J ↥(P q : Subgroup N) (J_p p : Subgroup J)) := fun p ↦
        hsub_p p fun hpq ↦ hqJ (hpq ▸ p.2)
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨1, Subsingleton.elim _ _⟩⟩
  refine ⟨fun c₁ c₂ h ↦ funext fun q ↦ (hcoord q).1 (congrFun h q), fun y ↦ ?_⟩
  refine ⟨fun q ↦ Classical.choose ((hcoord q).2 (y q)), funext fun q ↦ ?_⟩
  exact Classical.choose_spec ((hcoord q).2 (y q))

/-- Explicit equivalence of pointed sets
`H¹(J, N) ≃ ∀ p : (Nat.card J).primeFactors, inv_J H¹(J_p, N)` from `prop_nil`. -/
noncomputable def propNilEquiv
    {J N : Type*} [Group J] [Finite J] [TopologicalSpace J] [DiscreteTopology J]
    [Group N] [Finite N] [TopologicalSpace N] [DiscreteTopology N] [Group.IsNilpotent N]
    [MulDistribMulAction J N]
    [Group.IsSupersolvable (N ⋊[MulDistribMulAction.toMulAut J N] J)]
    (J_p : ∀ p : (Nat.card J).primeFactors, Sylow p.1 J) :
    NonabelianH1 J N ≃ ∀ p : (Nat.card J).primeFactors, invJNonabelian J N (J_p p : Subgroup J) :=
  Equiv.ofBijective _ (prop_nil J_p)

@[simp]
theorem propNilEquiv_one
    {J N : Type*} [Group J] [Finite J] [TopologicalSpace J] [DiscreteTopology J]
    [Group N] [Finite N] [TopologicalSpace N] [DiscreteTopology N] [Group.IsNilpotent N]
    [MulDistribMulAction J N]
    [Group.IsSupersolvable (N ⋊[MulDistribMulAction.toMulAut J N] J)]
    (J_p : ∀ p : (Nat.card J).primeFactors, Sylow p.1 J) :
    propNilEquiv J_p (1 : NonabelianH1 J N) = fun _ ↦ ⟨1, one_mem_invJNonabelian _⟩ := by
  ext p
  exact congrArg Subtype.val (Subtype.ext (NonabelianH1.res_one (J_p p : Subgroup J)))

/-- In a finite supersolvable group `G`, two complements `J` and `J'` of a normal nilpotent
subgroup `N` are `G`-conjugate if and only if they are locally conjugate. -/
theorem lem_nil
    {G : Type*} [Group G] [Finite G] [Group.IsSupersolvable G]
    {N J J' : Subgroup G} [N.Normal] [Group.IsNilpotent N]
    (hJ : N.IsComplement' J) (hJ' : N.IsComplement' J') :
    (∃ g : G, ConjAct.toConjAct g • J = J') ↔ LocallyConjugate G J J' := by
  constructor
  · rintro ⟨g, hg⟩
    exact LocallyConjugate.of_conj g hg
  · intro hloc
    let _ : TopologicalSpace ↥J := ⊥
    let _ : DiscreteTopology ↥J := ⟨rfl⟩
    let _ : TopologicalSpace ↥N := ⊥
    let _ : DiscreteTopology ↥N := ⟨rfl⟩
    let φ : ↥J →* MulAut ↥N :=
      N.normalizerMonoidHom.comp (Subgroup.inclusion (N.normalizer_eq_top ▸ le_top))
    let _ : MulDistribMulAction ↥J ↥N := MulDistribMulAction.compHom ↥N φ
    let e₀ : (↥N ⋊[MulDistribMulAction.toMulAut ↥J ↥N] ↥J) ≃* (↥N ⋊[φ] ↥J) :=
      { toFun := fun x ↦ ⟨x.left, x.right⟩
        invFun := fun x ↦ ⟨x.left, x.right⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_mul' := fun _ _ ↦ by ext <;> rfl }
    let e := e₀.trans (SemidirectProduct.mulEquivSubgroup hJ)
    have he_apply : ∀ x, e x = (x.left : G) * x.right := fun x ↦
      SemidirectProduct.mulEquivSubgroup_apply hJ (e₀ x)
    have _ : Finite (↥N ⋊[MulDistribMulAction.toMulAut ↥J ↥N] ↥J) :=
      Finite.of_equiv (↥N × ↥J) SemidirectProduct.equivProd.symm
    have _ : Group.IsSupersolvable (↥N ⋊[MulDistribMulAction.toMulAut ↥J ↥N] ↥J) :=
      (e.isSupersolvable_iff).mpr inferInstance
    let K' : Subgroup (↥N ⋊[MulDistribMulAction.toMulAut ↥J ↥N] ↥J) :=
      J'.comap e.toMonoidHom
    have hK'_comp : (SemidirectProduct.inl :
        ↥N →* ↥N ⋊[MulDistribMulAction.toMulAut ↥J ↥N] ↥J).range.IsComplement' K' := by
      refine Subgroup.isComplement'_of_card_mul_and_disjoint ?_ ?_
      · have hcardN₀ : Nat.card (SemidirectProduct.inl :
            ↥N →* ↥N ⋊[MulDistribMulAction.toMulAut ↥J ↥N] ↥J).range = Nat.card ↥N :=
          (Nat.card_congr (Equiv.ofInjective SemidirectProduct.inl
            SemidirectProduct.inl_injective)).symm
        have hcardK' : Nat.card K' = Nat.card ↥J' := by
          have heq : K' = J'.map e.symm.toMonoidHom := by
            ext x
            simp only [K', Subgroup.mem_comap, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
            exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
              fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa using hy⟩
          rw [heq]
          exact (Nat.card_congr (J'.equivMapOfInjective e.symm.toMonoidHom
            e.symm.injective).toEquiv).symm
        have hcardG : Nat.card (↥N ⋊[MulDistribMulAction.toMulAut ↥J ↥N] ↥J) = Nat.card G :=
          Nat.card_congr e.toEquiv
        rw [hcardN₀, hcardK', hcardG, hJ'.card_mul_card]
      · rw [disjoint_iff_inf_le]
        rintro x ⟨⟨n, rfl⟩, hxK⟩
        have hxN : (n : G) ∈ N := n.2
        have hxJ' : (n : G) ∈ J' := by
          have : e (SemidirectProduct.inl n) ∈ J' := hxK
          simpa [he_apply] using this
        have hbot : (n : G) ∈ N ⊓ J' := ⟨hxN, hxJ'⟩
        rw [hJ'.disjoint.eq_bot] at hbot
        exact SemidirectProduct.ext (Subtype.ext hbot) rfl
    obtain ⟨φ', hφ', -⟩ := exists_twistedGraphOfCocycle_eq_of_isComplement' hK'_comp
    let J_p : (p : (Nat.card ↥J).primeFactors) → Sylow p.1 ↥J := fun p ↦ by
      have _ : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
      exact default
    have hres_one : ∀ p : (Nat.card ↥J).primeFactors,
        NonabelianH1.res (J_p p : Subgroup ↥J) (NonabelianH1.mk φ') = 1 := by
      intro p
      have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
      obtain ⟨P', n, hconj⟩ :=
        LocallyConjugate.exists_mem_conj_of_isComplement' hJ hJ' hloc hp (J_p p)
      rw [NonabelianH1.res_mk, ← NonabelianH1.mk_one, NonabelianH1.mk_eq_mk_iff]
      refine ⟨n, fun x ↦ ?_⟩
      have hx_conj : (n : G) * (x : G) * (n : G)⁻¹ ∈ J' := by
        have hmem : (x : G) ∈ ((J_p p : Subgroup ↥J)).map J.subtype :=
          Subgroup.mem_map_of_mem J.subtype x.2
        have hsm := Subgroup.smul_mem_pointwise_smul (x : G) (ConjAct.toConjAct (n : G)) _ hmem
        rw [hconj] at hsm
        have hsm' := Subgroup.map_subtype_le (P' : Subgroup ↥J') hsm
        simpa [ConjAct.smul_def, mul_assoc] using hsm'
      have hin_K' : (SemidirectProduct.inl n * SemidirectProduct.inr (x : ↥J) *
          (SemidirectProduct.inl n)⁻¹ :
          ↥N ⋊[MulDistribMulAction.toMulAut ↥J ↥N] ↥J) ∈ K' := by
        change e (SemidirectProduct.inl n * SemidirectProduct.inr (x : ↥J) *
          (SemidirectProduct.inl n)⁻¹) ∈ J'
        rw [map_mul, map_mul, map_inv]
        simpa [he_apply] using hx_conj
      rw [← hφ', mem_twistedGraphOfCocycle_iff] at hin_K'
      have hleft : (SemidirectProduct.inl n * SemidirectProduct.inr (x : ↥J) *
          (SemidirectProduct.inl n)⁻¹ :
          ↥N ⋊[MulDistribMulAction.toMulAut ↥J ↥N] ↥J).left = n * ((x : ↥J) • n⁻¹) := by
        rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left,
          SemidirectProduct.inv_left, SemidirectProduct.mul_right,
          SemidirectProduct.left_inl, SemidirectProduct.right_inl,
          SemidirectProduct.left_inr, SemidirectProduct.right_inr]
        simp
      have hright : (SemidirectProduct.inl n * SemidirectProduct.inr (x : ↥J) *
          (SemidirectProduct.inl n)⁻¹ :
          ↥N ⋊[MulDistribMulAction.toMulAut ↥J ↥N] ↥J).right = (x : ↥J) := by
        rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right,
          SemidirectProduct.inv_right, SemidirectProduct.right_inl,
          SemidirectProduct.right_inr]
        simp
      rw [hleft, hright] at hin_K'
      have hcoc_x : φ' (x : ↥J) = n * ((x : ↥J) • n⁻¹) := hin_K'.symm
      rw [NonabelianH1.Cocycle.one_apply, NonabelianH1.Cocycle.map_apply, Subgroup.smul_def]
      change 1 = n⁻¹ * φ' (x : ↥J) * (x : ↥J) • n
      rw [hcoc_x, smul_inv']
      group
    have hφ'_one : NonabelianH1.mk φ' = (1 : NonabelianH1 ↥J ↥N) := by
      apply (prop_nil J_p).1
      ext p
      exact (hres_one p).trans (NonabelianH1.res_one (J_p p : Subgroup ↥J)).symm
    rw [← NonabelianH1.mk_one, mk_eq_mk_iff_exists_conjAct_inl_smul_twistedGraph] at hφ'_one
    obtain ⟨n₀, hn₀⟩ := hφ'_one
    refine ⟨(n₀ : G)⁻¹, ?_⟩
    have he_one :
        (twistedGraphOfCocycle (1 : NonabelianH1.Cocycle ↥J ↥N)).map e.toMonoidHom = J := by
      ext y
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, mem_twistedGraphOfCocycle_iff,
        NonabelianH1.Cocycle.one_apply]
      constructor
      · rintro ⟨⟨a, j⟩, ha, rfl⟩
        have ha1 : a = 1 := ha
        subst ha1
        simp [he_apply]
      · intro hy
        refine ⟨⟨1, ⟨y, hy⟩⟩, rfl, ?_⟩
        simp [he_apply]
    have he_K' : K'.map e.toMonoidHom = J' := by
      ext y
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, K', Subgroup.mem_comap]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨e.symm y, by simpa using hy, by simp⟩⟩
    have he_inl : e (SemidirectProduct.inl n₀) = (n₀ : G) := by
      simp [he_apply]
    have hJ_eq : J = ConjAct.toConjAct (n₀ : G) • J' := by
      rw [← he_one, ← hn₀, ← he_K', ← hφ']
      ext y
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
        Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
        ConjAct.ofConjAct_toConjAct, map_inv, inv_inv]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨(SemidirectProduct.inl n₀)⁻¹ * x * SemidirectProduct.inl n₀, hx, ?_⟩
        rw [map_mul, map_mul, map_inv, he_inl]
      · rintro ⟨x, hx, hxy⟩
        refine ⟨SemidirectProduct.inl n₀ * x * (SemidirectProduct.inl n₀)⁻¹, ?_, ?_⟩
        · have hx' : (SemidirectProduct.inl n₀)⁻¹ * (SemidirectProduct.inl n₀ * x *
              (SemidirectProduct.inl n₀)⁻¹) * SemidirectProduct.inl n₀ = x := by group
          rwa [hx']
        · rw [map_mul, map_mul, map_inv, he_inl, hxy]
          group
    rw [hJ_eq, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]

end PropNilAndLemNil

end Papers.arxiv_2308_12286
